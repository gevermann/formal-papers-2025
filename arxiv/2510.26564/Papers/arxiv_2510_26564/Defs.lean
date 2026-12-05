module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sejal Babel, Martha Łącka, "On the closedness
   of ergodic measures in a characteristic class", arXiv:2510.26564v1,
   https://arxiv.org/abs/2510.26564, DOI: https://doi.org/10.4064/cm9572-4-2025. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.AverageShadowing.QuasiGeneric
public import PaperLib.Dynamics.Ergodic.FactorJoining

import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Characteristic Classes, Factor–Joining Characterization, and Dynamical Metric Carriers

This module formalizes the foundational definitions, preliminary characterizations,
metric/pseudometric carrier spaces, and benchmark examples for *On the Closedness of Ergodic
Measures in a Characteristic Class* by Sejal Babel and Martha Łącka (`arXiv:2510.26564v1`):

1. **Repaired factor–joining characterization and pointwise-intertwining counterexample**:
   `Papers.«arxiv-2510.26564».isMeasureFactor_iff_exists_joining_isSubsigmaModZero_of_invariant`
   characterizes almost-everywhere measurable factors `MeasureTheory.IsMeasureFactor` of invariant
   Borel probability measures via joinings satisfying `MeasureTheory.IsSubsigmaModZero`, while
   `Papers.«arxiv-2510.26564».exists_joining_isSubsigmaModZero_not_exists_semiconj` disproves
   literal everywhere intertwining `π ∘ T = S ∘ π` on compact metric homeomorphisms
   `Fin 3 ≃ₜ Fin 3` and `Bool ≃ₜ Bool`.
2. **Characteristic classes and canonical invariant/ergodic/generic sets**:
   universe-polymorphic `Papers.«arxiv-2510.26564».IsCharacteristicClass`, its `ℕ`-indexed
   characterization `Papers.«arxiv-2510.26564».isCharacteristicClass_iff_nat`, pairwise joining
   and product closure, and the canonical subsets
   `Papers.«arxiv-2510.26564».characteristicMeasures`,
   `Papers.«arxiv-2510.26564».ergodicCharacteristicMeasures`,
   `Papers.«arxiv-2510.26564».genericCharacteristicPoints`, and
   `Papers.«arxiv-2510.26564».quasiGenericCharacteristicPoints`.
3. **Topological/metric carrier wrappers for $D_B$, $D_B^{\mathbf{n}}$, and $\bar{\rho}$**:
   `Papers.«arxiv-2510.26564».BesicovitchOrbitSpace`,
   `Papers.«arxiv-2510.26564».BesicovitchOrbitSpaceAlong`, and
   `Papers.«arxiv-2510.26564».JoiningMetricSpace` with genuine `PseudoMetricSpace` / `MetricSpace`
   instances, `dist_eq` evaluation lemmas, sequential-convergence characterizations
   `tendsto_nhds_iff`, and continuity of the canonical weak* inclusion
   `Papers.«arxiv-2510.26564».JoiningMetricSpace.continuous_val`.
4. **Rigidity along a sequence (`IsRigidAlong`) and non-closure of ergodicity**:
   `Papers.«arxiv-2510.26564».IsRigidAlong` as a concrete nontrivial characteristic class
   (`Papers.«arxiv-2510.26564».isCharacteristicClass_isRigidAlong`), positive and negative parity
   witnesses on `(Bool, uniformBoolMeasure, Bool.not)`, and
   `Papers.«arxiv-2510.26564».not_isCharacteristicClass_ergodic`.

## Main declarations

- `Papers.«arxiv-2510.26564».isMeasureFactor_iff_exists_joining_isSubsigmaModZero_of_invariant`,
  `Papers.«arxiv-2510.26564».exists_joining_isSubsigmaModZero_not_exists_semiconj`.
- `Papers.«arxiv-2510.26564».IsCharacteristicClass`,
  `Papers.«arxiv-2510.26564».isCharacteristicClass_iff_nat`,
  `Papers.«arxiv-2510.26564».IsCharacteristicClass.of_isJoining`,
  `Papers.«arxiv-2510.26564».IsCharacteristicClass.of_mem_joinings`,
  `Papers.«arxiv-2510.26564».IsCharacteristicClass.prod`.
- `Papers.«arxiv-2510.26564».characteristicMeasures`,
  `Papers.«arxiv-2510.26564».ergodicCharacteristicMeasures`,
  `Papers.«arxiv-2510.26564».genericCharacteristicPoints`,
  `Papers.«arxiv-2510.26564».quasiGenericCharacteristicPoints`.
- `Papers.«arxiv-2510.26564».BesicovitchOrbitSpace`,
  `Papers.«arxiv-2510.26564».BesicovitchOrbitSpaceAlong`,
  `Papers.«arxiv-2510.26564».JoiningMetricSpace`.
- `Papers.«arxiv-2510.26564».IsRigidAlong`,
  `Papers.«arxiv-2510.26564».isCharacteristicClass_isRigidAlong`,
  `Papers.«arxiv-2510.26564».isRigidAlong_even_not_uniformBoolMeasure`,
  `Papers.«arxiv-2510.26564».not_isRigidAlong_odd_not_uniformBoolMeasure`,
  `Papers.«arxiv-2510.26564».not_isCharacteristicClass_ergodic`.

## Source correspondence

Corresponds to `main.tex`:

- `\label{thm:Factor}`:
  `Papers.«arxiv-2510.26564».isMeasureFactor_iff_exists_joining_isSubsigmaModZero_of_invariant`,
  `Papers.«arxiv-2510.26564».exists_joining_isSubsigmaModZero_not_exists_semiconj`.
- `\label{Characteristic class}`:
  `Papers.«arxiv-2510.26564».IsCharacteristicClass`,
  `Papers.«arxiv-2510.26564».isCharacteristicClass_iff_nat`,
  `Papers.«arxiv-2510.26564».IsCharacteristicClass.of_isJoining`,
  `Papers.«arxiv-2510.26564».characteristicMeasures`,
  `Papers.«arxiv-2510.26564».ergodicCharacteristicMeasures`,
  `Papers.«arxiv-2510.26564».genericCharacteristicPoints`,
  `Papers.«arxiv-2510.26564».quasiGenericCharacteristicPoints`,
  `Papers.«arxiv-2510.26564».IsRigidAlong`,
  `Papers.«arxiv-2510.26564».isCharacteristicClass_isRigidAlong`,
  `Papers.«arxiv-2510.26564».not_isCharacteristicClass_ergodic`.
- `\label{def:D_B-along}`:
  `Papers.«arxiv-2510.26564».BesicovitchOrbitSpace`,
  `Papers.«arxiv-2510.26564».BesicovitchOrbitSpaceAlong`,
  `Papers.«arxiv-2510.26564».BesicovitchOrbitSpace.dist_eq`,
  `Papers.«arxiv-2510.26564».BesicovitchOrbitSpace.tendsto_nhds_iff`,
  `Papers.«arxiv-2510.26564».BesicovitchOrbitSpaceAlong.dist_eq`,
  `Papers.«arxiv-2510.26564».BesicovitchOrbitSpaceAlong.tendsto_nhds_iff`.
- `\label{defn:rho_bar_metric}`:
  `Papers.«arxiv-2510.26564».JoiningMetricSpace`,
  `Papers.«arxiv-2510.26564».JoiningMetricSpace.dist_eq`,
  `Papers.«arxiv-2510.26564».JoiningMetricSpace.tendsto_nhds_iff`,
  `Papers.«arxiv-2510.26564».JoiningMetricSpace.continuous_val`.

## Formalization notes

In Section 2.2 (`main.tex`, line 167), the authors define a factor
of `(X, μ, T)` via a measurable map `π : X → Y` satisfying literal everywhere intertwining
`π ∘ T = S ∘ π` and `π_* μ = ν`, and then state in `\label{thm:Factor}` that `(Y, ν, S)` is a
factor of `(X, μ, T)` if and only if there exists a joining `λ ∈ J(μ, ν)` with
`{X, ∅} ⊗ ℬ(Y) ⊂ ℬ(X) ⊗ {Y, ∅} mod λ`. Under literal everywhere intertwining `π ∘ T = S ∘ π`, the
backward implication of `\label{thm:Factor}` does not hold for topological dynamical systems: on the
compact metric spaces `Fin 3` (`T` swapping `0` and `1` and fixing `2`, with ergodic invariant
measure `2⁻¹ • (δ₀ + δ₁)`) and `Bool` (`S = Bool.not`, with `uniformBoolMeasure`), a mod-`0`
graph joining exists, yet `T 2 = 2` forces `π 2 = !(π 2)` for any `π` satisfying `π ∘ T = S ∘ π`,
a contradiction (`Papers.«arxiv-2510.26564».exists_joining_isSubsigmaModZero_not_exists_semiconj`).
Replacing pointwise intertwining with `μ`-almost-everywhere intertwining
(`MeasureTheory.IsMeasureFactor`) restores equivalence
(`Papers.«arxiv-2510.26564».isMeasureFactor_iff_exists_joining_isSubsigmaModZero_of_invariant`).
-/

public section

universe u v

namespace Papers.arxiv_2510_26564

open Filter Function MeasurableSpace MeasureTheory Dynamics Set
open scoped ENNReal symmDiff Topology

/-! ### 1. Repaired factor–joining characterization and pointwise-intertwining counterexample -/

/-- **Factor–joining characterization for invariant Borel probability measures.**
Let `(X, T)` be a measurable dynamical system with `μ ∈ Dynamics.invariantProbMeasures T` and let
`(Y, S)` be a dynamical system on a compact metric Borel space with
`ν ∈ Dynamics.invariantProbMeasures S`. Then `(S, ν)` is an almost-everywhere measurable factor of
`(T, μ)` if and only if there exists a joining `lam ∈ joinings T S μ ν` for which the vertical
sub-$\sigma$-algebra `⊥.prod ‹MeasurableSpace Y›` is contained modulo `lam` in the horizontal
sub-$\sigma$-algebra `‹MeasurableSpace X›.prod ⊥`. -/
theorem isMeasureFactor_iff_exists_joining_isSubsigmaModZero_of_invariant
    {X : Type u} {Y : Type v} [MeasurableSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {T : X → X} {S : Y → Y} {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    (hμ : μ ∈ Dynamics.invariantProbMeasures T)
    (hν : ν ∈ Dynamics.invariantProbMeasures S) :
    IsMeasureFactor T (μ : Measure X) S (ν : Measure Y) ↔
      ∃ lam ∈ joinings T S (μ : Measure X) (ν : Measure Y),
        IsSubsigmaModZero ((⊥ : MeasurableSpace X).prod ‹MeasurableSpace Y›)
          (‹MeasurableSpace X›.prod (⊥ : MeasurableSpace Y)) lam :=
  isMeasureFactor_iff_exists_isJoining_isSubsigmaModZero hμ hν.measurable

private def finThreeSwapHomeomorph : Fin 3 ≃ₜ Fin 3 where
  toEquiv := Equiv.swap 0 1
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

private def boolNotHomeomorph : Bool ≃ₜ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- **Disproof of literal everywhere intertwining in the factor–joining characterization.**
On the compact metric Borel spaces `Fin 3` and `Bool` (equipped with
`Dynamics.boolDiscreteMetricSpace`), there exist homeomorphisms `T : Fin 3 ≃ₜ Fin 3` (swapping `0`
and `1` and fixing `2`) and `S : Bool ≃ₜ Bool` (`Bool.not`), ergodic invariant Borel probability
measures `μ ∈ Dynamics.ergodicProbMeasures T` (`2⁻¹ • (δ₀ + δ₁)`) and
`ν ∈ Dynamics.ergodicProbMeasures S` (`uniformBoolMeasure`), and a joining
`lam ∈ joinings T S (μ : Measure (Fin 3)) (ν : Measure Bool)` satisfying
`IsSubsigmaModZero ((⊥ : MeasurableSpace (Fin 3)).prod (inferInstance : MeasurableSpace Bool))
  ((inferInstance : MeasurableSpace (Fin 3)).prod (⊥ : MeasurableSpace Bool)) lam` and
`IsMeasureFactor T (μ : Measure (Fin 3)) S (ν : Measure Bool)`, yet no map `π : Fin 3 → Bool`
satisfies literal everywhere intertwining `π ∘ T = S ∘ π` (and in particular no measurable
measure-preserving map satisfies `π ∘ T = S ∘ π`). -/
theorem exists_joining_isSubsigmaModZero_not_exists_semiconj :
    let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
    ∃ (T : Fin 3 ≃ₜ Fin 3) (S : Bool ≃ₜ Bool)
      (μ : ProbabilityMeasure (Fin 3)) (ν : ProbabilityMeasure Bool)
      (lam : Measure (Fin 3 × Bool)),
      (μ : Measure (Fin 3)) = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1) ∧
      (ν : Measure Bool) = uniformBoolMeasure ∧
      μ ∈ Dynamics.ergodicProbMeasures T ∧
      ν ∈ Dynamics.ergodicProbMeasures S ∧
      μ ∈ Dynamics.invariantProbMeasures T ∧
      ν ∈ Dynamics.invariantProbMeasures S ∧
      lam ∈ joinings T S (μ : Measure (Fin 3)) (ν : Measure Bool) ∧
      IsSubsigmaModZero
        ((⊥ : MeasurableSpace (Fin 3)).prod (inferInstance : MeasurableSpace Bool))
        ((inferInstance : MeasurableSpace (Fin 3)).prod (⊥ : MeasurableSpace Bool)) lam ∧
      IsMeasureFactor T (μ : Measure (Fin 3)) S (ν : Measure Bool) ∧
      (¬ ∃ π : Fin 3 → Bool, π ∘ ⇑T = ⇑S ∘ π) ∧
      (¬ ∃ π : Fin 3 → Bool,
        Measurable π ∧ Measure.map π (μ : Measure (Fin 3)) = (ν : Measure Bool) ∧
          π ∘ ⇑T = ⇑S ∘ π) := by
  let _ : MetricSpace Bool := Dynamics.boolDiscreteMetricSpace
  let T : Fin 3 ≃ₜ Fin 3 := finThreeSwapHomeomorph
  let S : Bool ≃ₜ Bool := boolNotHomeomorph
  let ι : Bool → Fin 3 := fun b ↦ if b then 1 else 0
  have hι_meas : Measurable ι := measurable_of_finite ι
  let μ_meas : Measure (Fin 3) := uniformBoolMeasure.map ι
  have hμ_prob : IsProbabilityMeasure μ_meas :=
    (Measure.isProbabilityMeasure_map_iff hι_meas.aemeasurable).mpr inferInstance
  let μ : ProbabilityMeasure (Fin 3) := ⟨μ_meas, hμ_prob⟩
  let ν : ProbabilityMeasure Bool := ⟨uniformBoolMeasure, inferInstance⟩
  have hμ_eq : (μ : Measure (Fin 3)) = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1) := by
    change uniformBoolMeasure.map ι = _
    rw [uniformBoolMeasure_def, Measure.map_smul _ hι_meas.aemeasurable,
      Measure.map_add _ _ hι_meas, Measure.map_dirac' hι_meas, Measure.map_dirac' hι_meas]
    rfl
  have hι_mp : MeasurePreserving ι uniformBoolMeasure (μ : Measure (Fin 3)) := ⟨hι_meas, rfl⟩
  have hι_semi : ι ∘ ⇑S = ⇑T ∘ ι := by
    funext b
    cases b <;> decide
  have hT_mp : MeasurePreserving T (μ : Measure (Fin 3)) (μ : Measure (Fin 3)) := by
    refine ⟨T.continuous.measurable, ?_⟩
    change (uniformBoolMeasure.map ι).map T = uniformBoolMeasure.map ι
    rw [Measure.map_map T.continuous.measurable hι_meas, ← hι_semi,
      ← Measure.map_map hι_meas S.continuous.measurable]
    exact congrArg (Measure.map ι) measurePreserving_not_uniformBoolMeasure.map_eq
  have hμ_erg : μ ∈ Dynamics.ergodicProbMeasures T :=
    Dynamics.mem_ergodicProbMeasures_iff.mpr
      (hι_mp.ergodic_of_ae_semiconj ergodic_not_uniformBoolMeasure hT_mp
        (EventuallyEq.of_eq hι_semi))
  have hν_erg : ν ∈ Dynamics.ergodicProbMeasures S :=
    Dynamics.mem_ergodicProbMeasures_iff.mpr ergodic_not_uniformBoolMeasure
  have hμ_inv : μ ∈ Dynamics.invariantProbMeasures T :=
    Dynamics.ergodicProbMeasures_subset_invariantProbMeasures T hμ_erg
  have hν_inv : ν ∈ Dynamics.invariantProbMeasures S :=
    Dynamics.ergodicProbMeasures_subset_invariantProbMeasures S hν_erg
  let π₀ : Fin 3 → Bool := fun i ↦ decide (i = 1)
  have hπ₀_meas : Measurable π₀ := measurable_of_finite π₀
  have hπ₀_ι : π₀ ∘ ι = id := by funext b; cases b <;> rfl
  have hπ₀_mp : MeasurePreserving π₀ (μ : Measure (Fin 3)) (ν : Measure Bool) := by
    refine ⟨hπ₀_meas, ?_⟩
    change (uniformBoolMeasure.map ι).map π₀ = uniformBoolMeasure
    rw [Measure.map_map hπ₀_meas hι_meas, hπ₀_ι, Measure.map_id]
  have hμ2 : (μ : Measure (Fin 3)) {2} = 0 := by
    rw [hμ_eq]
    simp
  have hπ₀_ae : π₀ ∘ ⇑T =ᵐ[(μ : Measure (Fin 3))] ⇑S ∘ π₀ := by
    refine ae_iff.mpr (measure_mono_null ?_ hμ2)
    intro i hi
    fin_cases i
    · exact False.elim (hi (by decide))
    · exact False.elim (hi (by decide))
    · exact Set.mem_singleton 2
  have hfac : IsMeasureFactor T (μ : Measure (Fin 3)) S (ν : Measure Bool) :=
    isMeasureFactor_iff.mpr ⟨π₀, hπ₀_mp, hπ₀_ae⟩
  obtain ⟨lam, hlam_mem, hlam_sub⟩ :=
    (isMeasureFactor_iff_exists_joining_isSubsigmaModZero_of_invariant hμ_inv hν_inv).mp hfac
  have hno_semi : ¬ ∃ π : Fin 3 → Bool, π ∘ ⇑T = ⇑S ∘ π := by
    rintro ⟨π, hπ⟩
    have h2 := congrFun hπ 2
    have hT2 : T 2 = 2 := by decide
    change π (T 2) = !(π 2) at h2
    rw [hT2] at h2
    cases π 2 <;> simp at h2
  refine ⟨T, S, μ, ν, lam, hμ_eq, rfl, hμ_erg, hν_erg, hμ_inv, hν_inv, hlam_mem, hlam_sub, hfac,
    hno_semi, fun ⟨π, _, _, hπ⟩ ↦ hno_semi ⟨π, hπ⟩⟩

/-! ### 2. Characteristic classes and closure properties -/

/-- A universe-polymorphic collection `C` of measure-preserving dynamical systems is a
**characteristic class** if it is closed under almost-everywhere measurable factors between
probability measure-preserving systems and under indexed joinings over nonempty countable index
types. -/
class IsCharacteristicClass
    (C : ∀ {X : Type u} [MeasurableSpace X], (X → X) → Measure X → Prop) : Prop where
  /-- Closure of `C` under almost-everywhere measurable factors between probability
  measure-preserving systems. -/
  of_isMeasureFactor :
    ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
      {T : X → X} {μ : Measure X} {S : Y → Y} {ν : Measure Y}
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      MeasurePreserving T μ μ → MeasurePreserving S ν ν →
      IsMeasureFactor T μ S ν → C T μ → C S ν
  /-- Closure of `C` under indexed joinings over nonempty countable index types. -/
  of_indexedJoining :
    ∀ {I : Type} [Countable I] [Nonempty I]
      {X : I → Type u} [∀ i, MeasurableSpace (X i)]
      {T : ∀ i, X i → X i} {μ : ∀ i, Measure (X i)} {ν : Measure (∀ i, X i)}
      [∀ i, IsProbabilityMeasure (μ i)],
      (∀ i, MeasurePreserving (T i) (μ i) (μ i)) →
      (∀ i, C (T i) (μ i)) →
      ν ∈ indexedJoinings T μ →
      C (fun ω i ↦ T i (ω i)) ν

/-- **Equivalence with `ℕ`-indexed joining closure.** A property `C` is a characteristic class
if and only if it is closed under almost-everywhere measurable factors and `ℕ`-indexed joinings. -/
theorem isCharacteristicClass_iff_nat
    {C : ∀ {X : Type u} [MeasurableSpace X], (X → X) → Measure X → Prop} :
    IsCharacteristicClass C ↔
      (∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
          {T : X → X} {μ : Measure X} {S : Y → Y} {ν : Measure Y}
          [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        MeasurePreserving T μ μ → MeasurePreserving S ν ν →
        IsMeasureFactor T μ S ν → C T μ → C S ν) ∧
      (∀ {X : ℕ → Type u} [∀ n, MeasurableSpace (X n)]
          {T : ∀ n, X n → X n} {μ : ∀ n, Measure (X n)} {ν : Measure (∀ n, X n)}
          [∀ n, IsProbabilityMeasure (μ n)],
        (∀ n, MeasurePreserving (T n) (μ n) (μ n)) →
        (∀ n, C (T n) (μ n)) →
        ν ∈ indexedJoinings T μ →
        C (fun ω n ↦ T n (ω n)) ν) := by
  refine ⟨fun h ↦ ⟨fun hT hS hf hC ↦ h.of_isMeasureFactor hT hS hf hC,
    fun hT hC hν ↦ h.of_indexedJoining hT hC hν⟩, ?_⟩
  rintro ⟨hfac, hnat⟩
  refine ⟨fun hT hS hf hC ↦ hfac hT hS hf hC, fun {I} _ _ {X} _ {T μ ν} _ hT hC hν ↦ ?_⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat I
  have hνJ : IsIndexedJoining T μ ν := mem_indexedJoinings_iff.mp hν
  obtain ⟨hν_nat, hfac_ν⟩ := hνJ.exists_indexedJoining_and_isMeasureFactor_of_surjective
    (fun i ↦ (hT i).measurable) hf
  have hν_natJ : IsIndexedJoining (fun n ↦ T (f n)) (fun n ↦ μ (f n))
      (ν.map fun ω n ↦ ω (f n)) := mem_indexedJoinings_iff.mp hν_nat
  have : IsProbabilityMeasure ν := hνJ.isProbabilityMeasure
  have : IsProbabilityMeasure (ν.map fun ω n ↦ ω (f n)) := hν_natJ.isProbabilityMeasure
  exact hfac (hν_natJ.measurePreserving_pi fun n ↦ (hT (f n)).measurable)
    (hνJ.measurePreserving_pi fun i ↦ (hT i).measurable) hfac_ν
    (hnat (fun n ↦ hT (f n)) (fun n ↦ hC (f n)) hν_nat)

private abbrev boolPairSpace (X Y : Type u) : Bool → Type u :=
  fun b ↦ Bool.rec X Y b

private instance instMeasurableSpaceBoolPairSpace (X Y : Type u)
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y] (b : Bool) :
    MeasurableSpace (boolPairSpace X Y b) :=
  Bool.rec mX mY b

private def boolPairMap {X Y : Type u} (T : X → X) (S : Y → Y) :
    ∀ b, boolPairSpace X Y b → boolPairSpace X Y b :=
  fun b ↦ Bool.rec T S b

private def boolPairMeasure {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) : ∀ b, Measure (boolPairSpace X Y b) :=
  fun b ↦ Bool.rec μ ν b

private instance instIsProbabilityMeasureBoolPairMeasure {X Y : Type u}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y)
    [hμ : IsProbabilityMeasure μ] [hν : IsProbabilityMeasure ν] (b : Bool) :
    IsProbabilityMeasure (boolPairMeasure μ ν b) :=
  Bool.rec hμ hν b

namespace IsCharacteristicClass

/-- **Pairwise joining closure of a characteristic class.** Any pairwise joining
`lam` of two probability measure-preserving systems in a characteristic class `C` belongs to `C`. -/
theorem of_isJoining
    {C : ∀ {X : Type u} [MeasurableSpace X], (X → X) → Measure X → Prop}
    [hC_cls : IsCharacteristicClass C]
    {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    {T : X → X} {μ : Measure X} {S : Y → Y} {ν : Measure Y} {lam : Measure (X × Y)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (hCT : C T μ) (hCS : C S ν) (hlam : IsJoining T S μ ν lam) :
    C (Prod.map T S) lam := by
  let e : (∀ b : Bool, boolPairSpace X Y b) ≃ᵐ X × Y :=
    piBoolMeasurableEquiv (boolPairSpace X Y)
  let νB : Measure (∀ b : Bool, boolPairSpace X Y b) := lam.map e.symm
  have hmap_e : νB.map e = lam := by
    change (lam.map e.symm).map e = lam
    rw [Measure.map_map e.measurable e.symm.measurable]
    have hid : (⇑e ∘ ⇑e.symm : X × Y → X × Y) = id := funext e.right_inv
    rw [hid, Measure.map_id]
  have hTB_mp : ∀ b, MeasurePreserving (boolPairMap T S b)
      (boolPairMeasure μ ν b) (boolPairMeasure μ ν b) :=
    fun b ↦ Bool.rec hT hS b
  have hCB : ∀ b, C (boolPairMap T S b) (boolPairMeasure μ ν b) :=
    fun b ↦ Bool.rec hCT hCS b
  have hνB_join : IsIndexedJoining (boolPairMap T S) (boolPairMeasure μ ν) νB :=
    (isIndexedJoining_bool_iff (X := boolPairSpace X Y)
      (T := boolPairMap T S) (μ := boolPairMeasure μ ν) (ν := νB)
      (fun b ↦ (hTB_mp b).measurable)).mpr (hmap_e.symm ▸ hlam)
  have hC_νB : C (fun ω b ↦ boolPairMap T S b (ω b)) νB :=
    hC_cls.of_indexedJoining hTB_mp hCB (mem_indexedJoinings_iff.mpr hνB_join)
  have : IsProbabilityMeasure lam := hlam.isProbabilityMeasure
  have : IsProbabilityMeasure νB := hνB_join.isProbabilityMeasure
  have he_mp : MeasurePreserving e νB lam := ⟨e.measurable, hmap_e⟩
  have hfac : IsMeasureFactor (fun ω b ↦ boolPairMap T S b (ω b)) νB (Prod.map T S) lam :=
    isMeasureFactor_iff.mpr ⟨e, he_mp, EventuallyEq.rfl⟩
  exact hC_cls.of_isMeasureFactor
    (hνB_join.measurePreserving_pi fun b ↦ (hTB_mp b).measurable)
    (hlam.measurePreserving_prodMap hT.measurable hS.measurable) hfac hC_νB

/-- Membership-set form of `IsCharacteristicClass.of_isJoining` for `lam ∈ joinings T S μ ν`. -/
theorem of_mem_joinings
    {C : ∀ {X : Type u} [MeasurableSpace X], (X → X) → Measure X → Prop}
    [IsCharacteristicClass C]
    {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    {T : X → X} {μ : Measure X} {S : Y → Y} {ν : Measure Y} {lam : Measure (X × Y)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (hCT : C T μ) (hCS : C S ν) (hlam : lam ∈ joinings T S μ ν) :
    C (Prod.map T S) lam :=
  of_isJoining hT hS hCT hCS (mem_joinings_iff.mp hlam)

/-- Product-measure closure of a characteristic class `C`. -/
theorem prod
    {C : ∀ {X : Type u} [MeasurableSpace X], (X → X) → Measure X → Prop}
    [IsCharacteristicClass C]
    {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    {T : X → X} {μ : Measure X} {S : Y → Y} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (hCT : C T μ) (hCS : C S ν) :
    C (Prod.map T S) (μ.prod ν) :=
  of_isJoining hT hS hCT hCS (hT.isJoining_prod hS)

end IsCharacteristicClass

/-! ### 3. Canonical invariant, ergodic, generic, and quasi-generic subsets -/

section CharacteristicSubsets

/-- For a class `C` of measure-preserving systems and `T : X → X`,
`characteristicMeasures C T` (`\mathscr{C}_T(X)`) is the set of `T`-invariant probability measures
`μ` on `X` satisfying `C T μ`. -/
def characteristicMeasures {X : Type u} [MeasurableSpace X]
    (C : ∀ {Y : Type u} [MeasurableSpace Y], (Y → Y) → Measure Y → Prop)
    (T : X → X) : Set (ProbabilityMeasure X) :=
  {μ : ProbabilityMeasure X | μ ∈ invariantProbMeasures T ∧ C T (μ : Measure X)}

/-- Definitional unfolding of `Papers.«arxiv-2510.26564».characteristicMeasures`. -/
theorem characteristicMeasures_def {X : Type u} [MeasurableSpace X]
    (C : ∀ {Y : Type u} [MeasurableSpace Y], (Y → Y) → Measure Y → Prop) (T : X → X) :
    characteristicMeasures C T =
      {μ : ProbabilityMeasure X | μ ∈ invariantProbMeasures T ∧ C T (μ : Measure X)} := by rfl

/-- Membership characterization for `Papers.«arxiv-2510.26564».characteristicMeasures`. -/
@[simp, grind =]
theorem mem_characteristicMeasures_iff {X : Type u} [MeasurableSpace X]
    {C : ∀ {Y : Type u} [MeasurableSpace Y], (Y → Y) → Measure Y → Prop}
    {T : X → X} {μ : ProbabilityMeasure X} :
    μ ∈ characteristicMeasures C T ↔ μ ∈ invariantProbMeasures T ∧ C T (μ : Measure X) := by rfl

/-- For a class `C` of measure-preserving systems and `T : X → X`,
`ergodicCharacteristicMeasures C T` (`\mathscr{C}_T^e(X)`) is the set of `T`-ergodic probability
measures `μ` on `X` satisfying `C T μ`. -/
def ergodicCharacteristicMeasures {X : Type u} [MeasurableSpace X]
    (C : ∀ {Y : Type u} [MeasurableSpace Y], (Y → Y) → Measure Y → Prop)
    (T : X → X) : Set (ProbabilityMeasure X) :=
  {μ : ProbabilityMeasure X | μ ∈ ergodicProbMeasures T ∧ C T (μ : Measure X)}

/-- Definitional unfolding of `Papers.«arxiv-2510.26564».ergodicCharacteristicMeasures`. -/
theorem ergodicCharacteristicMeasures_def {X : Type u} [MeasurableSpace X]
    (C : ∀ {Y : Type u} [MeasurableSpace Y], (Y → Y) → Measure Y → Prop) (T : X → X) :
    ergodicCharacteristicMeasures C T =
      {μ : ProbabilityMeasure X | μ ∈ ergodicProbMeasures T ∧ C T (μ : Measure X)} := by rfl

/-- Membership characterization for `Papers.«arxiv-2510.26564».ergodicCharacteristicMeasures`. -/
@[simp, grind =]
theorem mem_ergodicCharacteristicMeasures_iff {X : Type u} [MeasurableSpace X]
    {C : ∀ {Y : Type u} [MeasurableSpace Y], (Y → Y) → Measure Y → Prop}
    {T : X → X} {μ : ProbabilityMeasure X} :
    μ ∈ ergodicCharacteristicMeasures C T ↔ μ ∈ ergodicProbMeasures T ∧ C T (μ : Measure X) := by
  rfl

/-- `ergodicCharacteristicMeasures C T` equals the intersection of `ergodicProbMeasures T` with
`characteristicMeasures C T`. -/
theorem ergodicCharacteristicMeasures_eq_inter {X : Type u} [MeasurableSpace X]
    (C : ∀ {Y : Type u} [MeasurableSpace Y], (Y → Y) → Measure Y → Prop) (T : X → X) :
    ergodicCharacteristicMeasures C T = ergodicProbMeasures T ∩ characteristicMeasures C T := by
  ext μ; simp only [mem_ergodicCharacteristicMeasures_iff, Set.mem_inter_iff,
    mem_characteristicMeasures_iff]
  exact ⟨fun ⟨he, hC⟩ ↦ ⟨he, ⟨ergodicProbMeasures_subset_invariantProbMeasures T he, hC⟩⟩,
    fun ⟨he, _, hC⟩ ↦ ⟨he, hC⟩⟩

/-- Every ergodic measure in `C` belongs to `characteristicMeasures C T`. -/
theorem ergodicCharacteristicMeasures_subset_characteristicMeasures
    {X : Type u} [MeasurableSpace X]
    (C : ∀ {Y : Type u} [MeasurableSpace Y], (Y → Y) → Measure Y → Prop) (T : X → X) :
    ergodicCharacteristicMeasures C T ⊆ characteristicMeasures C T := by
  rw [ergodicCharacteristicMeasures_eq_inter]; exact Set.inter_subset_right

/-- The set `\mathrm{Gen}(\mathscr{C})` of points `x : X` that are generic under `T` for some
invariant probability measure `μ ∈ characteristicMeasures C T`. -/
def genericCharacteristicPoints
    {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (C : ∀ {Y : Type u} [MeasurableSpace Y], (Y → Y) → Measure Y → Prop) (T : X → X) : Set X :=
  {x : X | ∃ μ ∈ characteristicMeasures C T, x ∈ genericPoints T μ}

/-- Definitional unfolding of `Papers.«arxiv-2510.26564».genericCharacteristicPoints`. -/
theorem genericCharacteristicPoints_def
    {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (C : ∀ {Y : Type u} [MeasurableSpace Y], (Y → Y) → Measure Y → Prop) (T : X → X) :
    genericCharacteristicPoints C T =
      {x : X | ∃ μ ∈ characteristicMeasures C T, x ∈ genericPoints T μ} := by rfl

/-- Membership characterization for `Papers.«arxiv-2510.26564».genericCharacteristicPoints`. -/
@[simp, grind =]
theorem mem_genericCharacteristicPoints_iff
    {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {C : ∀ {Y : Type u} [MeasurableSpace Y], (Y → Y) → Measure Y → Prop} {T : X → X} {x : X} :
    x ∈ genericCharacteristicPoints C T ↔
      ∃ μ ∈ characteristicMeasures C T, x ∈ genericPoints T μ := by rfl

/-- The set of points `x : X` that are quasi-generic along `n : ℕ → ℕ` under `T` for some
invariant probability measure `μ ∈ characteristicMeasures C T`. -/
def quasiGenericCharacteristicPoints {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    (C : ∀ {Y : Type u} [MeasurableSpace Y], (Y → Y) → Measure Y → Prop)
    (n : ℕ → ℕ) (T : X → X) : Set X :=
  {x : X | ∃ μ ∈ characteristicMeasures C T, IsQuasiGenericPoint n T x μ}

/-- Definitional unfolding of `Papers.«arxiv-2510.26564».quasiGenericCharacteristicPoints`. -/
theorem quasiGenericCharacteristicPoints_def {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    (C : ∀ {Y : Type u} [MeasurableSpace Y], (Y → Y) → Measure Y → Prop)
    (n : ℕ → ℕ) (T : X → X) :
    quasiGenericCharacteristicPoints C n T =
      {x : X | ∃ μ ∈ characteristicMeasures C T, IsQuasiGenericPoint n T x μ} := by rfl

/-- Membership characterization for `Papers.«arxiv-2510.26564».quasiGenericCharacteristicPoints`. -/
@[simp, grind =]
theorem mem_quasiGenericCharacteristicPoints_iff
    {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    {C : ∀ {Y : Type u} [MeasurableSpace Y], (Y → Y) → Measure Y → Prop}
    {n : ℕ → ℕ} {T : X → X} {x : X} :
    x ∈ quasiGenericCharacteristicPoints C n T ↔
      ∃ μ ∈ characteristicMeasures C T, IsQuasiGenericPoint n T x μ := by rfl

/-- Along `fun k ↦ k + 1` on a compact space, `quasiGenericCharacteristicPoints` coincides with
`genericCharacteristicPoints`. -/
@[simp]
theorem quasiGenericCharacteristicPoints_add_one
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (C : ∀ {Y : Type u} [MeasurableSpace Y], (Y → Y) → Measure Y → Prop) (T : X → X) :
    quasiGenericCharacteristicPoints C (fun k ↦ k + 1) T = genericCharacteristicPoints C T := by
  ext x; simp only [mem_quasiGenericCharacteristicPoints_iff, isQuasiGenericPoint_add_one_iff,
    mem_genericCharacteristicPoints_iff, mem_genericPoints_iff]

/-- Along `id` on a compact space, `quasiGenericCharacteristicPoints` coincides with
`genericCharacteristicPoints`. -/
@[simp]
theorem quasiGenericCharacteristicPoints_id
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (C : ∀ {Y : Type u} [MeasurableSpace Y], (Y → Y) → Measure Y → Prop) (T : X → X) :
    quasiGenericCharacteristicPoints C id T = genericCharacteristicPoints C T := by
  ext x; simp only [mem_quasiGenericCharacteristicPoints_iff, isQuasiGenericPoint_id_iff,
    mem_genericCharacteristicPoints_iff, mem_genericPoints_iff]

/-- If every coordinate measure `μ_seq m` belongs to `characteristicMeasures C T`, `ν` is an
`ℕ`-indexed joining of `(T, μ_seq m)`, and `(T, μ)` is an almost-everywhere measurable factor of
`((fun ω m ↦ T (ω m)), ν)` with `μ ∈ invariantProbMeasures T`, then
`μ ∈ characteristicMeasures C T`. -/
theorem mem_characteristicMeasures_of_indexedJoining_and_isMeasureFactor
    {X : Type u} [MeasurableSpace X]
    {C : ∀ {Y : Type u} [MeasurableSpace Y], (Y → Y) → Measure Y → Prop}
    [hC_cls : IsCharacteristicClass C]
    {T : X → X} {μ_seq : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    {ν : Measure (ℕ → X)}
    (hμ_seq : ∀ m, μ_seq m ∈ characteristicMeasures C T)
    (hμ : μ ∈ invariantProbMeasures T)
    (hν : ν ∈ indexedJoinings (fun _ : ℕ ↦ T) (fun m ↦ (μ_seq m : Measure X)))
    (hfac : IsMeasureFactor (fun (ω : ℕ → X) m ↦ T (ω m)) ν T (μ : Measure X)) :
    μ ∈ characteristicMeasures C T := by
  have hνJ : IsIndexedJoining (fun _ : ℕ ↦ T) (fun m ↦ (μ_seq m : Measure X)) ν :=
    mem_indexedJoinings_iff.mp hν
  have : IsProbabilityMeasure ν := hνJ.isProbabilityMeasure
  refine mem_characteristicMeasures_iff.mpr ⟨hμ, ?_⟩
  exact hC_cls.of_isMeasureFactor
    (hνJ.measurePreserving_pi fun _ ↦ hμ.measurable) hμ hfac
    (hC_cls.of_indexedJoining (fun m ↦ (hμ_seq m).1) (fun m ↦ (hμ_seq m).2) hν)

/-- Ergodic counterpart of `mem_characteristicMeasures_of_indexedJoining_and_isMeasureFactor`:
if every `μ_seq m ∈ ergodicCharacteristicMeasures C T`, `μ ∈ ergodicProbMeasures T`, `ν` is an
`ℕ`-indexed joining of `(T, μ_seq m)`, and `(T, μ)` is an almost-everywhere measurable factor of
`((fun ω m ↦ T (ω m)), ν)`, then `μ ∈ ergodicCharacteristicMeasures C T`. -/
theorem mem_ergodicCharacteristicMeasures_of_indexedJoining_and_isMeasureFactor
    {X : Type u} [MeasurableSpace X]
    {C : ∀ {Y : Type u} [MeasurableSpace Y], (Y → Y) → Measure Y → Prop}
    [IsCharacteristicClass C]
    {T : X → X} {μ_seq : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    {ν : Measure (ℕ → X)}
    (hμ_seq : ∀ m, μ_seq m ∈ ergodicCharacteristicMeasures C T)
    (hμ : μ ∈ ergodicProbMeasures T)
    (hν : ν ∈ indexedJoinings (fun _ : ℕ ↦ T) (fun m ↦ (μ_seq m : Measure X)))
    (hfac : IsMeasureFactor (fun (ω : ℕ → X) m ↦ T (ω m)) ν T (μ : Measure X)) :
    μ ∈ ergodicCharacteristicMeasures C T := by
  rw [ergodicCharacteristicMeasures_eq_inter]
  exact ⟨hμ, mem_characteristicMeasures_of_indexedJoining_and_isMeasureFactor
    (fun m ↦ ergodicCharacteristicMeasures_subset_characteristicMeasures C T (hμ_seq m))
    (ergodicProbMeasures_subset_invariantProbMeasures T hμ) hν hfac⟩

end CharacteristicSubsets

/-! ### 4. Pseudometric and metric carriers for $D_B$, $D_B^{\mathbf{n}}$, and $\bar{\rho}$ -/

section BesicovitchCarriers

/-- Point-level carrier of a dynamical system `(X, T)` equipped on bounded pseudometric spaces with
the orbit Besicovitch pseudometric `orbitBesicovitchDist T`. -/
@[ext]
structure BesicovitchOrbitSpace {X : Type*} (T : X → X) where
  /-- Underlying point in `X`. -/
  ofOrbit : X

namespace BesicovitchOrbitSpace

/-- Canonical equivalence between `X` and `BesicovitchOrbitSpace T`. -/
def toOrbit {X : Type*} (T : X → X) : X ≃ BesicovitchOrbitSpace T where
  toFun x := ⟨x⟩
  invFun x := x.ofOrbit
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluating `ofOrbit` on `toOrbit T x` recovers `x`. -/
@[simp, grind =]
theorem ofOrbit_toOrbit {X : Type*} (T : X → X) (x : X) : (toOrbit T x).ofOrbit = x := by rfl

/-- Evaluating `(toOrbit T).symm` recovers `ofOrbit`. -/
@[simp, grind =]
theorem toOrbit_symm_apply {X : Type*} (T : X → X) (x : BesicovitchOrbitSpace T) :
    (toOrbit T).symm x = x.ofOrbit := by rfl

/-- `PseudoMetricSpace` structure on `BesicovitchOrbitSpace T` induced by `orbitBesicovitchDist T`
when `X` is a bounded pseudometric space. -/
noncomputable instance instPseudoMetricSpace
    {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] (T : X → X) :
    PseudoMetricSpace (BesicovitchOrbitSpace T) where
  dist x y := orbitBesicovitchDist T x.ofOrbit y.ofOrbit
  dist_self x := orbitBesicovitchDist_self T x.ofOrbit
  dist_comm x y := orbitBesicovitchDist_comm T x.ofOrbit y.ofOrbit
  dist_triangle x y z := orbitBesicovitchDist_triangle T x.ofOrbit y.ofOrbit z.ofOrbit

/-- Distance in `BesicovitchOrbitSpace T` equals `orbitBesicovitchDist T`. -/
@[simp, grind =]
theorem dist_eq {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] {T : X → X}
    (x y : BesicovitchOrbitSpace T) :
    dist x y = orbitBesicovitchDist T x.ofOrbit y.ofOrbit := by rfl

/-- Filter convergence in `BesicovitchOrbitSpace T` is convergence of `orbitBesicovitchDist T`
to `0`. -/
theorem tendsto_nhds_iff {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] {T : X → X}
    {α : Type*} {l : Filter α} {u : α → BesicovitchOrbitSpace T} {x : BesicovitchOrbitSpace T} :
    Tendsto u l (𝓝 x) ↔
      Tendsto (fun m ↦ orbitBesicovitchDist T (u m).ofOrbit x.ofOrbit) l (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]; simp only [dist_eq]

end BesicovitchOrbitSpace

/-- Point-level carrier of a dynamical system `(X, T)` equipped on bounded pseudometric spaces with
the subsequence orbit Besicovitch pseudometric `orbitBesicovitchDistAlong n T`. -/
@[ext]
structure BesicovitchOrbitSpaceAlong {X : Type*} (n : ℕ → ℕ) (T : X → X) where
  /-- Underlying point in `X`. -/
  ofOrbit : X

namespace BesicovitchOrbitSpaceAlong

/-- Canonical equivalence between `X` and `BesicovitchOrbitSpaceAlong n T`. -/
def toOrbit {X : Type*} (n : ℕ → ℕ) (T : X → X) : X ≃ BesicovitchOrbitSpaceAlong n T where
  toFun x := ⟨x⟩
  invFun x := x.ofOrbit
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluating `ofOrbit` on `toOrbit n T x` recovers `x`. -/
@[simp, grind =]
theorem ofOrbit_toOrbit {X : Type*} (n : ℕ → ℕ) (T : X → X) (x : X) :
    (toOrbit n T x).ofOrbit = x := by rfl

/-- Evaluating `(toOrbit n T).symm` recovers `ofOrbit`. -/
@[simp, grind =]
theorem toOrbit_symm_apply {X : Type*} (n : ℕ → ℕ) (T : X → X)
    (x : BesicovitchOrbitSpaceAlong n T) : (toOrbit n T).symm x = x.ofOrbit := by rfl

/-- `PseudoMetricSpace` structure on `BesicovitchOrbitSpaceAlong n T` induced by
`orbitBesicovitchDistAlong n T` when `X` is a bounded pseudometric space. -/
noncomputable instance instPseudoMetricSpace
    {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] (n : ℕ → ℕ) (T : X → X) :
    PseudoMetricSpace (BesicovitchOrbitSpaceAlong n T) where
  dist x y := orbitBesicovitchDistAlong n T x.ofOrbit y.ofOrbit
  dist_self x := orbitBesicovitchDistAlong_self n T x.ofOrbit
  dist_comm x y := orbitBesicovitchDistAlong_comm n T x.ofOrbit y.ofOrbit
  dist_triangle x y z := orbitBesicovitchDistAlong_triangle n T x.ofOrbit y.ofOrbit z.ofOrbit

/-- Distance in `BesicovitchOrbitSpaceAlong n T` equals `orbitBesicovitchDistAlong n T`. -/
@[simp, grind =]
theorem dist_eq {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] {n : ℕ → ℕ} {T : X → X}
    (x y : BesicovitchOrbitSpaceAlong n T) :
    dist x y = orbitBesicovitchDistAlong n T x.ofOrbit y.ofOrbit := by rfl

/-- Filter convergence in `BesicovitchOrbitSpaceAlong n T` is convergence of
`orbitBesicovitchDistAlong n T` to `0`. -/
theorem tendsto_nhds_iff {X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    {n : ℕ → ℕ} {T : X → X} {α : Type*} {l : Filter α}
    {u : α → BesicovitchOrbitSpaceAlong n T} {x : BesicovitchOrbitSpaceAlong n T} :
    Tendsto u l (𝓝 x) ↔
      Tendsto (fun m ↦ orbitBesicovitchDistAlong n T (u m).ofOrbit x.ofOrbit) l (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]; simp only [dist_eq]

end BesicovitchOrbitSpaceAlong

end BesicovitchCarriers

section JoiningMetricCarrier

/-- Carrier of `T`-invariant probability measures `μ ∈ Dynamics.invariantProbMeasures T` for a
continuous self-map `T : C(X, X)`, equipped on compact metric Borel spaces with the $\bar{\rho}$
joining metric `joiningDist T`. -/
@[ext]
structure JoiningMetricSpace {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (T : C(X, X)) where
  /-- Underlying Borel probability measure on `X`. -/
  val : ProbabilityMeasure X
  /-- Proof that `val` is `T`-invariant. -/
  mem_invariant : val ∈ Dynamics.invariantProbMeasures T

namespace JoiningMetricSpace

/-- Canonical equivalence between `JoiningMetricSpace T` and the subtype
`Dynamics.invariantProbMeasures T`. -/
def equivSubtype {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (T : C(X, X)) :
    JoiningMetricSpace T ≃ Dynamics.invariantProbMeasures T where
  toFun μ := ⟨μ.val, μ.mem_invariant⟩
  invFun μ := ⟨μ.1, μ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Coercing `equivSubtype T μ` to `ProbabilityMeasure X` yields `μ.val`. -/
@[simp, grind =]
theorem coe_equivSubtype {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (T : C(X, X))
    (μ : JoiningMetricSpace T) :
    ((equivSubtype T μ : Dynamics.invariantProbMeasures T) : ProbabilityMeasure X) = μ.val := by
  rfl

/-- Evaluating `val` on `(equivSubtype T).symm μ` yields `μ.1`. -/
@[simp, grind =]
theorem val_equivSubtype_symm {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (T : C(X, X))
    (μ : Dynamics.invariantProbMeasures T) : ((equivSubtype T).symm μ).val = μ.1 := by rfl

/-- Genuine `MetricSpace` structure on `JoiningMetricSpace T` induced by `joiningDist T` when `X`
is a compact metric Borel space. -/
noncomputable instance instMetricSpace
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : C(X, X)) : MetricSpace (JoiningMetricSpace T) where
  dist μ ν := joiningDist T (μ.val : Measure X) (ν.val : Measure X)
  dist_self μ := joiningDist_self μ.mem_invariant
  dist_comm μ ν := joiningDist_symm T.continuous.measurable _ _
  dist_triangle μ₁ μ₂ μ₃ :=
    joiningDist_triangle T.continuous μ₁.mem_invariant μ₂.mem_invariant μ₃.mem_invariant
  eq_of_dist_eq_zero {μ ν} h :=
    JoiningMetricSpace.ext <| ProbabilityMeasure.toMeasure_injective <|
      (joiningDist_eq_zero_iff μ.mem_invariant ν.mem_invariant).mp h

/-- Distance in `JoiningMetricSpace T` equals `joiningDist T` on the underlying measures. -/
@[simp, grind =]
theorem dist_eq {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : C(X, X)} (μ ν : JoiningMetricSpace T) :
    dist μ ν = joiningDist T (μ.val : Measure X) (ν.val : Measure X) := by rfl

/-- Filter convergence in `JoiningMetricSpace T` is convergence of `joiningDist T` to `0`. -/
theorem tendsto_nhds_iff
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : C(X, X)} {α : Type*} {l : Filter α}
    {u : α → JoiningMetricSpace T} {μ : JoiningMetricSpace T} :
    Tendsto u l (𝓝 μ) ↔
      Tendsto (fun m ↦ joiningDist T ((u m).val : Measure X) (μ.val : Measure X)) l (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]; simp only [dist_eq]

/-- The $\bar{\rho}$-metric topology on `JoiningMetricSpace T` is stronger than the weak* topology:
the forgetful projection `val : JoiningMetricSpace T → ProbabilityMeasure X` is continuous. -/
theorem continuous_val
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : C(X, X)) :
    Continuous (JoiningMetricSpace.val : JoiningMetricSpace T → ProbabilityMeasure X) :=
  continuous_iff_seqContinuous.mpr fun u μ hu ↦
    tendsto_probabilityMeasure_of_tendsto_joiningDist_zero
      (fun m ↦ (u m).mem_invariant) μ.mem_invariant (tendsto_nhds_iff.mp hu)

end JoiningMetricSpace

end JoiningMetricCarrier

/-! ### 5. Benchmark characteristic class (`IsRigidAlong`) and non-characteristic `Ergodic` -/

section RigidityAndBenchmarks

/-- A measure-preserving system `(X, μ, T)` is **rigid along `q : ℕ → ℕ`** if `T` preserves `μ`
and `μ.real ((T^[q k] ⁻¹' A) ∆ A) → 0` as `k → ∞` for every measurable set `A : Set X`. -/
def IsRigidAlong (q : ℕ → ℕ) {X : Type u} [MeasurableSpace X] (T : X → X) (μ : Measure X) : Prop :=
  MeasurePreserving T μ μ ∧
    ∀ A : Set X, MeasurableSet A → Tendsto (fun k ↦ μ.real ((T^[q k] ⁻¹' A) ∆ A)) atTop (𝓝 0)

/-- Definitional unfolding of `Papers.«arxiv-2510.26564».IsRigidAlong`. -/
theorem isRigidAlong_def (q : ℕ → ℕ) {X : Type u} [MeasurableSpace X] (T : X → X) (μ : Measure X) :
    IsRigidAlong q T μ = (MeasurePreserving T μ μ ∧
      ∀ A : Set X, MeasurableSet A → Tendsto (fun k ↦ μ.real ((T^[q k] ⁻¹' A) ∆ A)) atTop (𝓝 0)) :=
  by rfl

/-- Characterization of `Papers.«arxiv-2510.26564».IsRigidAlong`. -/
@[simp, grind =]
theorem isRigidAlong_iff {q : ℕ → ℕ} {X : Type u} [MeasurableSpace X] {T : X → X} {μ : Measure X} :
    IsRigidAlong q T μ ↔ MeasurePreserving T μ μ ∧
      ∀ A : Set X, MeasurableSet A → Tendsto (fun k ↦ μ.real ((T^[q k] ⁻¹' A) ∆ A)) atTop (𝓝 0) :=
  by rfl

private lemma iterate_pi_apply {I : Type v} {X : I → Type u} (T : ∀ i, X i → X i) (m : ℕ)
    (ω : ∀ i, X i) (i : I) : ((fun z j ↦ T j (z j))^[m] ω) i = (T i)^[m] (ω i) := by
  induction m generalizing ω with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact congrArg (T i) (ih ω)

private lemma union_symmDiff_union_subset {Ω : Type*} (A₁ A₂ B₁ B₂ : Set Ω) :
    (A₁ ∪ A₂) ∆ (B₁ ∪ B₂) ⊆ (A₁ ∆ B₁) ∪ (A₂ ∆ B₂) := by
  rintro x (⟨hxA | hxA, hxB⟩ | ⟨hxB | hxB, hxA⟩)
  · exact Or.inl (Or.inl ⟨hxA, fun h ↦ hxB (Or.inl h)⟩)
  · exact Or.inr (Or.inl ⟨hxA, fun h ↦ hxB (Or.inr h)⟩)
  · exact Or.inl (Or.inr ⟨hxB, fun h ↦ hxA (Or.inl h)⟩)
  · exact Or.inr (Or.inr ⟨hxB, fun h ↦ hxA (Or.inr h)⟩)

/-- Rigidity along a fixed sequence `q : ℕ → ℕ` descends along almost-everywhere measurable
factors. -/
theorem IsRigidAlong.of_isMeasureFactor {q : ℕ → ℕ}
    {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    {T : X → X} {μ : Measure X} {S : Y → Y} {ν : Measure Y}
    (hS : MeasurePreserving S ν ν) (hf : IsMeasureFactor T μ S ν) (hT : IsRigidAlong q T μ) :
    IsRigidAlong q S ν := by
  rcases isRigidAlong_iff.mp hT with ⟨hT_mp, hrig⟩
  rcases isMeasureFactor_iff.mp hf with ⟨π, hπ, hsemi⟩
  refine isRigidAlong_iff.mpr ⟨hS, fun A hA ↦ ?_⟩
  refine (hrig (π ⁻¹' A) (hπ.measurable hA)).congr fun k ↦ ?_
  have hae : ((T^[q k] ⁻¹' (π ⁻¹' A)) ∆ (π ⁻¹' A) : Set X) =ᵐ[μ]
      π ⁻¹' ((S^[q k] ⁻¹' A) ∆ A) := by
    filter_upwards [hT_mp.ae_semiconj_iterate hsemi (q k)] with x hx
    have hx' : π (T^[q k] x) = S^[q k] (π x) := hx
    simp [mem_symmDiff, hx']
  have hmeas_symm : MeasurableSet ((S^[q k] ⁻¹' A) ∆ A) :=
    ((hS.iterate (q k)).measurable hA).symmDiff hA
  simp only [measureReal_def, measure_congr hae, hπ.measure_preimage hmeas_symm.nullMeasurableSet]

/-- Rigidity along a fixed sequence `q : ℕ → ℕ` is preserved under arbitrary indexed joinings. -/
theorem IsRigidAlong.of_isIndexedJoining {q : ℕ → ℕ}
    {I : Type v} {X : I → Type u} [∀ i, MeasurableSpace (X i)]
    {T : ∀ i, X i → X i} {μ : ∀ i, Measure (X i)} {ν : Measure (∀ i, X i)}
    (hC : ∀ i, IsRigidAlong q (T i) (μ i)) (hν : IsIndexedJoining T μ ν) :
    IsRigidAlong q (fun ω i ↦ T i (ω i)) ν := by
  let TI : (∀ i, X i) → (∀ i, X i) := fun ω i ↦ T i (ω i)
  have hT_mp : ∀ i, MeasurePreserving (T i) (μ i) (μ i) := fun i ↦ (isRigidAlong_iff.mp (hC i)).1
  have hTI_mp : MeasurePreserving TI ν ν :=
    hν.measurePreserving_pi fun i ↦ (hT_mp i).measurable
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let ℛ : Set (Set (∀ i, X i)) :=
    {E | MeasurableSet E ∧ Tendsto (fun k ↦ ν.real ((TI^[q k] ⁻¹' E) ∆ E)) atTop (𝓝 0)}
  have hℛ_alg : IsSetAlgebra ℛ := by
    refine ⟨⟨MeasurableSet.empty, by simp⟩, ?_, ?_⟩
    · rintro E ⟨hE_meas, hE_lim⟩
      refine ⟨hE_meas.compl, hE_lim.congr fun k ↦ ?_⟩
      have hcompl : (TI^[q k] ⁻¹' Eᶜ) ∆ Eᶜ = (TI^[q k] ⁻¹' E) ∆ E := by
        ext ω
        by_cases h1 : TI^[q k] ω ∈ E <;> by_cases h2 : ω ∈ E <;> simp [mem_symmDiff, h1, h2]
      rw [hcompl]
    · rintro E₁ E₂ ⟨hE₁_meas, hE₁_lim⟩ ⟨hE₂_meas, hE₂_lim⟩
      refine ⟨hE₁_meas.union hE₂_meas, ?_⟩
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
        (by simpa using hE₁_lim.add hE₂_lim)
      rw [preimage_union]
      exact (measureReal_mono (union_symmDiff_union_subset _ _ _ _)).trans
        (measureReal_union_le _ _)
  have hcoord : ∀ (i : I) {A : Set (X i)}, MeasurableSet A → Function.eval i ⁻¹' A ∈ ℛ := by
    intro i A hA
    refine ⟨measurable_pi_apply i hA, ?_⟩
    refine ((isRigidAlong_iff.mp (hC i)).2 A hA).congr fun k ↦ ?_
    have hpre : (TI^[q k] ⁻¹' (Function.eval i ⁻¹' A)) ∆ (Function.eval i ⁻¹' A) =
        Function.eval i ⁻¹' (((T i)^[q k] ⁻¹' A) ∆ A) := by
      ext ω
      have hit : TI^[q k] ω i = (T i)^[q k] (ω i) := iterate_pi_apply T (q k) ω i
      simp [mem_symmDiff, hit]
    have hmeas_symm : MeasurableSet (((T i)^[q k] ⁻¹' A) ∆ A) :=
      (((hT_mp i).iterate (q k)).measurable hA).symmDiff hA
    rw [hpre]
    simp only [measureReal_def,
      (hν.measurePreserving_eval i).measure_preimage hmeas_symm.nullMeasurableSet]
  have hsq_sub : squareCylinders (fun i ↦ {s : Set (X i) | MeasurableSet s}) ⊆ ℛ := by
    rintro S ⟨s, t, ht, rfl⟩
    rw [mem_univ_pi] at ht
    have hpi : (s : Set I).pi t = ⋂ i ∈ s, Function.eval i ⁻¹' (t i) := by
      ext ω
      simp
    rw [hpi]
    exact hℛ_alg.biInter_mem s fun i _ ↦ hcoord i (ht i)
  have hgen : (MeasurableSpace.pi : MeasurableSpace (∀ i, X i)) =
      MeasurableSpace.generateFrom ℛ :=
    le_antisymm
      (generateFrom_squareCylinders.symm.trans_le (MeasurableSpace.generateFrom_mono hsq_sub))
      (MeasurableSpace.generateFrom_le fun _ hE ↦ hE.1)
  have hcov : ∃ D : Set (Set (∀ i, X i)), D.Countable ∧ D ⊆ ℛ ∧ ν (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr hℛ_alg.univ_mem, by simp⟩
  refine isRigidAlong_iff.mpr ⟨hTI_mp, fun A hA ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨B, hBℛ, hBA⟩ :=
    exists_measure_symmDiff_lt_of_generateFrom_isSetRing hℛ_alg.isSetRing hcov hgen hA
      (ENNReal.ofReal_pos.mpr hε3)
  have hBA_real : ν.real (B ∆ A) < ε / 3 := by
    rw [measureReal_def]
    exact ((ENNReal.toReal_lt_toReal (measure_ne_top ν _) ENNReal.ofReal_ne_top).mpr hBA).trans_eq
      (ENNReal.toReal_ofReal hε3.le)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hBℛ.2 (ε / 3) hε3
  refine ⟨K, fun k hk ↦ ?_⟩
  have hBk := hK k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hBk ⊢
  have htri₁ : ν.real ((TI^[q k] ⁻¹' A) ∆ A) ≤
      ν.real ((TI^[q k] ⁻¹' A) ∆ (TI^[q k] ⁻¹' B)) +
        ν.real ((TI^[q k] ⁻¹' B) ∆ A) := by
    simpa [measureReal_def, ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)] using
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν _, measure_ne_top ν _⟩)
        (measure_symmDiff_le (TI^[q k] ⁻¹' A) (TI^[q k] ⁻¹' B) A)
  have htri₂ : ν.real ((TI^[q k] ⁻¹' B) ∆ A) ≤
      ν.real ((TI^[q k] ⁻¹' B) ∆ B) + ν.real (B ∆ A) := by
    simpa [measureReal_def, ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)] using
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν _, measure_ne_top ν _⟩)
        (measure_symmDiff_le (TI^[q k] ⁻¹' B) B A)
  have hinv_symm : ν.real ((TI^[q k] ⁻¹' A) ∆ (TI^[q k] ⁻¹' B)) = ν.real (B ∆ A) := by
    rw [← preimage_symmDiff, symmDiff_comm A B]
    simp only [measureReal_def,
      (hTI_mp.iterate (q k)).measure_preimage (hBℛ.1.symmDiff hA).nullMeasurableSet]
  linarith

/-- **Rigidity along a fixed sequence is a characteristic class.** -/
instance isCharacteristicClass_isRigidAlong (q : ℕ → ℕ) :
    IsCharacteristicClass.{u}
      (fun {X : Type u} [MeasurableSpace X] (T : X → X) (μ : Measure X) ↦
        IsRigidAlong q T μ) where
  of_isMeasureFactor _ hS hf hC := hC.of_isMeasureFactor hS hf
  of_indexedJoining _ hC hν := IsRigidAlong.of_isIndexedJoining hC (mem_indexedJoinings_iff.mp hν)

private lemma bool_not_iterate_two_mul (k : ℕ) (b : Bool) :
    Bool.not^[2 * k] b = b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih]
    cases b <;> rfl

/-- **Positive benchmark witness for `IsRigidAlong`**: `(Bool, uniformBoolMeasure, Bool.not)` is
rigid along the even sequence `fun k ↦ 2 * k`. -/
theorem isRigidAlong_even_not_uniformBoolMeasure :
    IsRigidAlong (fun k ↦ 2 * k) Bool.not uniformBoolMeasure := by
  refine isRigidAlong_iff.mpr ⟨measurePreserving_not_uniformBoolMeasure, fun A _ ↦ ?_⟩
  have hpre : ∀ k : ℕ, (Bool.not^[2 * k] ⁻¹' A) ∆ A = ∅ := fun k ↦ by
    ext b
    simp [mem_symmDiff, bool_not_iterate_two_mul]
  simp [hpre]

/-- **Negative benchmark witness for `IsRigidAlong`**: `(Bool, uniformBoolMeasure, Bool.not)` is
not rigid along the odd sequence `fun k ↦ 2 * k + 1`. -/
theorem not_isRigidAlong_odd_not_uniformBoolMeasure :
    ¬ IsRigidAlong (fun k ↦ 2 * k + 1) Bool.not uniformBoolMeasure := by
  intro h
  have hlim := (isRigidAlong_iff.mp h).2 {true} (measurableSet_singleton true)
  have hconst : ∀ k : ℕ,
      uniformBoolMeasure.real ((Bool.not^[2 * k + 1] ⁻¹' ({true} : Set Bool)) ∆ {true}) = 1 := by
    intro k
    have huniv : (Bool.not^[2 * k + 1] ⁻¹' ({true} : Set Bool)) ∆ {true} = Set.univ := by
      ext b
      simp only [mem_symmDiff, mem_preimage, Function.iterate_succ_apply',
        bool_not_iterate_two_mul]
      cases b <;> simp
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
  have h01 : (1 : ℝ) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hconst k).symm) hlim
  norm_num at h01

/-- **Negative benchmark for `IsCharacteristicClass`**: ergodicity is not a characteristic class,
since `(Bool, uniformBoolMeasure, Bool.not)` is ergodic whereas its self-product joining
`(Bool × Bool, uniformBoolMeasure.prod uniformBoolMeasure, Prod.map Bool.not Bool.not)` is not
ergodic. -/
theorem not_isCharacteristicClass_ergodic :
    ¬ IsCharacteristicClass.{0}
      (fun {X : Type} [MeasurableSpace X] (T : X → X) (μ : Measure X) ↦ Ergodic T μ) := by
  intro hcls
  let C : ∀ {X : Type} [MeasurableSpace X], (X → X) → Measure X → Prop :=
    fun {X : Type} [MeasurableSpace X] (T : X → X) (μ : Measure X) ↦ Ergodic T μ
  have herg_prod : Ergodic (Prod.map Bool.not Bool.not)
      (uniformBoolMeasure.prod uniformBoolMeasure) :=
    @IsCharacteristicClass.prod.{0} C hcls Bool Bool _ _
      Bool.not uniformBoolMeasure Bool.not uniformBoolMeasure inferInstance inferInstance
      measurePreserving_not_uniformBoolMeasure measurePreserving_not_uniformBoolMeasure
      ergodic_not_uniformBoolMeasure ergodic_not_uniformBoolMeasure
  let D : Set (Bool × Bool) := {p | p.1 = p.2}
  have hD_meas : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
  have hD_inv : Prod.map Bool.not Bool.not ⁻¹' D = D := by
    ext ⟨a, b⟩
    cases a <;> cases b <;> simp [D]
  have hae_inv : (Prod.map Bool.not Bool.not ⁻¹' D : Set (Bool × Bool)) =ᵐ[
      uniformBoolMeasure.prod uniformBoolMeasure] D :=
    Eventually.of_forall fun p ↦ by simp [hD_inv]
  rcases herg_prod.measure_self_or_compl_eq_zero hD_meas.nullMeasurableSet hae_inv with h0 | hc0
  · have hsub : ({false} : Set Bool) ×ˢ ({false} : Set Bool) ⊆ D := by
      rintro ⟨a, b⟩ ⟨rfl, rfl⟩
      rfl
    have hpt := measure_mono_null hsub h0
    rw [Measure.prod_prod, uniformBoolMeasure_singleton] at hpt
    norm_num at hpt
  · have hsub : ({false} : Set Bool) ×ˢ ({true} : Set Bool) ⊆ Dᶜ := by
      rintro ⟨a, b⟩ ⟨rfl, rfl⟩
      simp [D]
    have hpt := measure_mono_null hsub hc0
    rw [Measure.prod_prod, uniformBoolMeasure_singleton, uniformBoolMeasure_singleton] at hpt
    norm_num at hpt

end RigidityAndBenchmarks

end Papers.arxiv_2510_26564

end
