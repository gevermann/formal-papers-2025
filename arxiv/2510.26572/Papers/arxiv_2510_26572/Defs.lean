module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sejal Babel, Martha Łącka,
   Marcel Mroczek, "Generic Points in a Characteristic Class for Amenable Group Actions
   Are Closed in the Besicovitch Pseudometric", arXiv:2510.26572,
   https://arxiv.org/abs/2510.26572. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.Joining
public import PaperLib.Dynamics.OrnsteinWeiss.Basic
public import PaperLib.MeasureTheory.Group.FoelnerVanHove
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Core Definitions for Amenable Group Actions, Besicovitch Pseudometrics, and Characteristic Classes

Foundational definitions and basic APIs for `arXiv:2510.26572` (Sejal Babel, Martha Łącka, and
Marcel Mroczek, *Generic Points in a Characteristic Class for Amenable Group Actions Are Closed in
the Besicovitch Pseudometric*), covering Sections 2 and 3.1.

## Main declarations

- **Invariant and ergodic probability measures**: `InvariantProbMeasure`, `ErgodicProbMeasure`,
  and `ErgodicProbMeasure.toInvariantProbMeasure`.
- **Metric neighborhoods**: `epsNeighborhood` (`epsNeighborhood_empty`,
  `epsNeighborhood_eq_thickening`, `mem_union_inter_epsNeighborhood_of_dist_lt`).
- **Følner and tempered sequences on finite subsets**: `IsLeftFolnerSeq`, `IsRightFolnerSeq`,
  `IsTwoSidedFolnerSeq`, `IsTemperedFolnerSeq`, together with bridge lemmas to
  `MeasureTheory.IsCompactLeftFolnerSeq`, `MeasureTheory.IsCompactRightFolnerSeq`,
  `MeasureTheory.IsTwoSidedFolnerSeq`, and `MeasureTheory.IsTemperedSeq`.
- **Empirical measures, generic points, and quasigeneric sets**: `empiricalMeasure`,
  `integral_empiricalMeasure`, `Gen`, `omegaHat`, `omegaHat_nonempty`, `omegaHat_isCompact`,
  `isGeneric_iff_omegaHat_eq_singleton`, `smulInvariantMeasure_of_mem_gen`, and
  `omegaHat_subset_invariant`.
- **Upper asymptotic density and Besicovitch / $\bar{d}_{\mathcal{F}}$ pseudometrics**:
  `upperAsympDensityF`, `besicovitchSeqDist`, `besicovitchDist`, `besicovitchDensityDist`,
  and `dbarSeqDist`.
- **Joinings, characteristic classes, $\bar{\rho}$, and $\overline{D}_{B,\mathcal{F}}$**:
  `BinaryJoinings`, `CountableJoinings`, `ErgodicCountableJoinings`,
  `MeasurePreservingGSystem`, `IsCharacteristicClass`, `classMeasures`, `ergodicClassMeasures`,
  `GenClass`, `rhoBar`, and `besicovitchMeasureDist`.

## Source correspondence

- `amenable.tex` (`arXiv:2510.26572`):
  - Section 2.1: `InvariantProbMeasure`, `ErgodicProbMeasure`, `epsNeighborhood`.
  - Section 2.2 (`\label{amenable}`): `IsLeftFolnerSeq`, `IsRightFolnerSeq`,
    `IsTwoSidedFolnerSeq`.
  - Section 2.3: `empiricalMeasure`, `Gen`, `omegaHat`, `IsTemperedFolnerSeq`.
  - Section 2.4: `BinaryJoinings`, `CountableJoinings`, `ErgodicCountableJoinings`.
  - Section 2.5 (`\label{Characteristic class}`): `MeasurePreservingGSystem`,
    `IsCharacteristicClass`, `classMeasures`, `ergodicClassMeasures`.
  - Section 2.6: `upperAsympDensityF`.
  - Section 2.7 (`\label{lem:db-prim}`, `\label{unequ}`): `besicovitchSeqDist`,
    `besicovitchDist`, `besicovitchDensityDist`, `dbarSeqDist`.
  - Section 3.1 (`\label{dddd}`, `\label{metr}`): `rhoBar`, `besicovitchMeasureDist`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise symmDiff Topology

namespace Papers.arxiv_2510_26572

/-! ### 1. Invariant and ergodic probability measures -/

section InvariantMeasures

variable (G X : Type*) [Group G] [MeasurableSpace X] [MulAction G X]

/-- The subtype `M_G(X)` of `G`-invariant Borel probability measures on `X`. -/
@[ext]
structure InvariantProbMeasure : Type _ where
  /-- The underlying Borel probability measure. -/
  toProbabilityMeasure : ProbabilityMeasure X
  /-- `G`-invariance of the measure. -/
  smulInvariant : SMulInvariantMeasure G X (toProbabilityMeasure : Measure X)

/-- The subtype `M_G^e(X)` of ergodic `G`-invariant Borel probability measures on `X`. -/
@[ext]
structure ErgodicProbMeasure : Type _ where
  /-- The underlying Borel probability measure. -/
  toProbabilityMeasure : ProbabilityMeasure X
  /-- Ergodicity of the `G`-action with respect to the measure. -/
  ergodic : ErgodicSMul G X (toProbabilityMeasure : Measure X)

variable {G X}

instance : CoeOut (InvariantProbMeasure G X) (ProbabilityMeasure X) :=
  ⟨InvariantProbMeasure.toProbabilityMeasure⟩

instance : CoeOut (InvariantProbMeasure G X) (Measure X) :=
  ⟨fun μ ↦ (μ.toProbabilityMeasure : Measure X)⟩

instance (μ : InvariantProbMeasure G X) : IsProbabilityMeasure (μ : Measure X) :=
  μ.toProbabilityMeasure.prop

instance (μ : InvariantProbMeasure G X) : SMulInvariantMeasure G X (μ : Measure X) :=
  μ.smulInvariant

@[simp]
theorem InvariantProbMeasure.coe_mk (μ : ProbabilityMeasure X)
    (hμ : SMulInvariantMeasure G X (μ : Measure X)) :
    ((⟨μ, hμ⟩ : InvariantProbMeasure G X) : ProbabilityMeasure X) = μ := rfl

@[simp]
theorem InvariantProbMeasure.coe_toMeasure_mk (μ : ProbabilityMeasure X)
    (hμ : SMulInvariantMeasure G X (μ : Measure X)) :
    ((⟨μ, hμ⟩ : InvariantProbMeasure G X) : Measure X) = (μ : Measure X) := rfl

instance : CoeOut (ErgodicProbMeasure G X) (ProbabilityMeasure X) :=
  ⟨ErgodicProbMeasure.toProbabilityMeasure⟩

instance : CoeOut (ErgodicProbMeasure G X) (Measure X) :=
  ⟨fun μ ↦ (μ.toProbabilityMeasure : Measure X)⟩

instance (μ : ErgodicProbMeasure G X) : IsProbabilityMeasure (μ : Measure X) :=
  μ.toProbabilityMeasure.prop

instance (μ : ErgodicProbMeasure G X) : ErgodicSMul G X (μ : Measure X) :=
  μ.ergodic

@[simp]
theorem ErgodicProbMeasure.coe_mk (μ : ProbabilityMeasure X)
    (hμ : ErgodicSMul G X (μ : Measure X)) :
    ((⟨μ, hμ⟩ : ErgodicProbMeasure G X) : ProbabilityMeasure X) = μ := rfl

@[simp]
theorem ErgodicProbMeasure.coe_toMeasure_mk (μ : ProbabilityMeasure X)
    (hμ : ErgodicSMul G X (μ : Measure X)) :
    ((⟨μ, hμ⟩ : ErgodicProbMeasure G X) : Measure X) = (μ : Measure X) := rfl

/-- Forget ergodicity to view an ergodic probability measure as an invariant probability measure. -/
def ErgodicProbMeasure.toInvariantProbMeasure (μ : ErgodicProbMeasure G X) :
    InvariantProbMeasure G X :=
  ⟨μ.toProbabilityMeasure, μ.ergodic.toSMulInvariantMeasure⟩

@[simp]
theorem ErgodicProbMeasure.coe_toInvariantProbMeasure (μ : ErgodicProbMeasure G X) :
    (μ.toInvariantProbMeasure : ProbabilityMeasure X) = μ := rfl

/-- The inclusion `ErgodicProbMeasure G X → InvariantProbMeasure G X` is injective. -/
theorem ErgodicProbMeasure.toInvariantProbMeasure_injective :
    Function.Injective (ErgodicProbMeasure.toInvariantProbMeasure (G := G) (X := X)) :=
  fun _ _ h ↦ ErgodicProbMeasure.ext (congrArg InvariantProbMeasure.toProbabilityMeasure h)

end InvariantMeasures

/-! ### 2. Metric neighborhoods -/

section Neighborhoods

variable {X : Type*} [PseudoMetricSpace X]

/-- The open `ε`-neighborhood `B^ε = {x ∈ X | ∃ b ∈ B, dist x b < ε}` of a subset `B ⊆ X`. -/
def epsNeighborhood (ε : ℝ) (B : Set X) : Set X :=
  {x | ∃ b ∈ B, dist x b < ε}

theorem epsNeighborhood_def (ε : ℝ) (B : Set X) :
    epsNeighborhood ε B = {x | ∃ b ∈ B, dist x b < ε} := rfl

@[simp, grind =]
theorem mem_epsNeighborhood_iff {ε : ℝ} {B : Set X} {x : X} :
    x ∈ epsNeighborhood ε B ↔ ∃ b ∈ B, dist x b < ε := Iff.rfl

@[simp]
theorem epsNeighborhood_empty (ε : ℝ) : epsNeighborhood ε (∅ : Set X) = ∅ := by
  ext; simp

/-- For `0 < ε`, `epsNeighborhood ε B` coincides with `Metric.thickening ε B`. -/
theorem epsNeighborhood_eq_thickening {ε : ℝ} (hε : 0 < ε) (B : Set X) :
    epsNeighborhood ε B = Metric.thickening ε B := by
  ext x
  simp [Metric.mem_thickening_iff_exists_edist_lt, edist_dist, ENNReal.ofReal_lt_ofReal_iff hε]

/-- If `u ∈ B` and `v ∈ Bᶜ` satisfy `dist u v < δ`, then `u` lies in the symmetric-boundary
`δ`-collar `(B ∩ epsNeighborhood δ Bᶜ) ∪ (Bᶜ ∩ epsNeighborhood δ B)`. -/
theorem mem_union_inter_epsNeighborhood_of_dist_lt {B : Set X} {δ : ℝ} {u v : X}
    (hu : u ∈ B) (hv : v ∈ Bᶜ) (huv : dist u v < δ) :
    u ∈ (B ∩ epsNeighborhood δ Bᶜ) ∪ (Bᶜ ∩ epsNeighborhood δ B) :=
  Or.inl ⟨hu, v, hv, huv⟩

end Neighborhoods

/-! ### 3. Følner and tempered sequences on finite subsets -/

section FolnerSequences

variable {G : Type*} [Group G] [DecidableEq G]

/-- A sequence `F : ℕ → Finset G` is a **left Følner sequence** if each `F n` is nonempty and
`|(g • F n) △ F n| / |F n| → 0` as `n → ∞` for every `g : G`. -/
def IsLeftFolnerSeq (F : ℕ → Finset G) : Prop :=
  (∀ n, (F n).Nonempty) ∧
    ∀ g : G, Tendsto (fun n ↦ ((symmDiff (g • F n) (F n)).card : ℝ) / ((F n).card : ℝ))
      atTop (𝓝 0)

theorem isLeftFolnerSeq_def (F : ℕ → Finset G) : IsLeftFolnerSeq F ↔
    (∀ n, (F n).Nonempty) ∧
      ∀ g : G, Tendsto (fun n ↦ ((symmDiff (g • F n) (F n)).card : ℝ) / ((F n).card : ℝ))
        atTop (𝓝 0) := Iff.rfl

@[simp, grind =]
theorem isLeftFolnerSeq_iff (F : ℕ → Finset G) : IsLeftFolnerSeq F ↔
    (∀ n, (F n).Nonempty) ∧
      ∀ g : G, Tendsto (fun n ↦ ((symmDiff (g • F n) (F n)).card : ℝ) / ((F n).card : ℝ))
        atTop (𝓝 0) := Iff.rfl

/-- A sequence `F : ℕ → Finset G` is a **right Følner sequence** if each `F n` is nonempty and
`|(F n * {g}) △ F n| / |F n| → 0` as `n → ∞` for every `g : G`. -/
def IsRightFolnerSeq (F : ℕ → Finset G) : Prop :=
  (∀ n, (F n).Nonempty) ∧
    ∀ g : G, Tendsto (fun n ↦ ((symmDiff (F n * {g}) (F n)).card : ℝ) / ((F n).card : ℝ))
      atTop (𝓝 0)

theorem isRightFolnerSeq_def (F : ℕ → Finset G) : IsRightFolnerSeq F ↔
    (∀ n, (F n).Nonempty) ∧
      ∀ g : G, Tendsto (fun n ↦ ((symmDiff (F n * {g}) (F n)).card : ℝ) / ((F n).card : ℝ))
        atTop (𝓝 0) := Iff.rfl

@[simp, grind =]
theorem isRightFolnerSeq_iff (F : ℕ → Finset G) : IsRightFolnerSeq F ↔
    (∀ n, (F n).Nonempty) ∧
      ∀ g : G, Tendsto (fun n ↦ ((symmDiff (F n * {g}) (F n)).card : ℝ) / ((F n).card : ℝ))
        atTop (𝓝 0) := Iff.rfl

/-- A sequence `F : ℕ → Finset G` is a **two-sided Følner sequence** if it is both a left Følner
sequence and a right Følner sequence. -/
def IsTwoSidedFolnerSeq (F : ℕ → Finset G) : Prop :=
  IsLeftFolnerSeq F ∧ IsRightFolnerSeq F

theorem isTwoSidedFolnerSeq_def (F : ℕ → Finset G) :
    IsTwoSidedFolnerSeq F ↔ IsLeftFolnerSeq F ∧ IsRightFolnerSeq F := Iff.rfl

@[simp, grind =]
theorem isTwoSidedFolnerSeq_iff (F : ℕ → Finset G) :
    IsTwoSidedFolnerSeq F ↔ IsLeftFolnerSeq F ∧ IsRightFolnerSeq F := Iff.rfl

/-- A sequence `F : ℕ → Finset G` is **tempered** if there exists `C > 0` such that
`|(⋃_{k ≤ n} (F k)⁻¹ * F (n + 1))| ≤ C * |F (n + 1)|` for every `n : ℕ`. -/
def IsTemperedFolnerSeq (F : ℕ → Finset G) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (((Finset.range (n + 1)).biUnion fun k ↦ (F k)⁻¹ * F (n + 1)).card : ℝ) ≤
      C * (F (n + 1)).card

theorem isTemperedFolnerSeq_def (F : ℕ → Finset G) : IsTemperedFolnerSeq F ↔
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (((Finset.range (n + 1)).biUnion fun k ↦ (F k)⁻¹ * F (n + 1)).card : ℝ) ≤
        C * (F (n + 1)).card := Iff.rfl

@[simp, grind =]
theorem isTemperedFolnerSeq_iff (F : ℕ → Finset G) : IsTemperedFolnerSeq F ↔
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (((Finset.range (n + 1)).biUnion fun k ↦ (F k)⁻¹ * F (n + 1)).card : ℝ) ≤
        C * (F (n + 1)).card := Iff.rfl

/-- Bridge from `IsLeftFolnerSeq` on `Finset G` to `MeasureTheory.IsCompactLeftFolnerSeq` with
respect to counting measure on `G` equipped with the discrete topology. -/
theorem IsLeftFolnerSeq.isCompactLeftFolnerSeq [TopologicalSpace G] [DiscreteTopology G]
    [MeasurableSpace G] [MeasurableSingletonClass G] {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F) :
    MeasureTheory.IsCompactLeftFolnerSeq Measure.count (fun n ↦ (F n : Set G)) := by
  refine ⟨fun n ↦ (F n).finite_toSet.isCompact, fun n ↦ ?_, fun K hK hKne ↦ ?_⟩
  · rw [Measure.count_apply_finset]
    exact Nat.cast_pos.mpr (hF.1 n).card_pos
  · have hKfin : K.Finite := hK.finite_of_discrete
    let Kf : Finset G := hKfin.toFinset
    have hKf_coe : (Kf : Set G) = K := hKfin.coe_toFinset
    obtain ⟨k₀, hk₀⟩ := hKne
    have hk₀f : k₀ ∈ Kf := hKfin.mem_toFinset.mpr hk₀
    have hsub : ∀ n, symmDiff (Kf * F n) (F n) ⊆
        Kf.biUnion fun k ↦ symmDiff (k • F n) (F n) := fun n x hx ↦ by
      rw [Finset.mem_biUnion]
      rcases Finset.mem_symmDiff.mp hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · obtain ⟨k, hk, y, hy, rfl⟩ := Finset.mem_mul.mp hx1
        exact ⟨k, hk, Finset.mem_symmDiff.mpr (Or.inl ⟨Finset.smul_mem_smul_finset hy, hx2⟩)⟩
      · refine ⟨k₀, hk₀f, Finset.mem_symmDiff.mpr (Or.inr ⟨hx1, fun hsmul ↦ hx2 ?_⟩)⟩
        obtain ⟨y, hy, rfl⟩ := Finset.mem_smul_finset.mp hsmul
        exact Finset.mul_mem_mul hk₀f hy
    have hbound : ∀ n,
        (Measure.count (symmDiff (K * (F n : Set G)) (F n : Set G))).toReal /
            (Measure.count (F n : Set G)).toReal ≤
          ∑ k ∈ Kf, ((symmDiff (k • F n) (F n)).card : ℝ) / ((F n).card : ℝ) := fun n ↦ by
      have hset : symmDiff (K * (F n : Set G)) (F n : Set G) =
          ((symmDiff (Kf * F n) (F n) : Finset G) : Set G) := by
        rw [← hKf_coe]; norm_cast
      rw [hset, Measure.count_apply_finset, Measure.count_apply_finset, ENNReal.toReal_natCast,
        ENNReal.toReal_natCast, ← Finset.sum_div]
      gcongr
      exact_mod_cast (Finset.card_le_card (hsub n)).trans Finset.card_biUnion_le
    have hsum_lim : Tendsto
        (fun n ↦ ∑ k ∈ Kf, ((symmDiff (k • F n) (F n)).card : ℝ) / ((F n).card : ℝ))
        atTop (𝓝 0) := by
      induction Kf using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          simpa using (hF.2 a).add ih
    refine squeeze_zero (fun _ ↦ div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      hbound hsum_lim

/-- Bridge from `IsRightFolnerSeq` on `Finset G` to `MeasureTheory.IsCompactRightFolnerSeq` with
respect to counting measure on `G` equipped with the discrete topology. -/
theorem IsRightFolnerSeq.isCompactRightFolnerSeq [TopologicalSpace G] [DiscreteTopology G]
    [MeasurableSpace G] [MeasurableSingletonClass G] {F : ℕ → Finset G} (hF : IsRightFolnerSeq F) :
    MeasureTheory.IsCompactRightFolnerSeq Measure.count (fun n ↦ (F n : Set G)) := by
  refine ⟨fun n ↦ (F n).finite_toSet.isCompact, fun n ↦ ?_, fun K hK hKne ↦ ?_⟩
  · rw [Measure.count_apply_finset]
    exact Nat.cast_pos.mpr (hF.1 n).card_pos
  · have hKfin : K.Finite := hK.finite_of_discrete
    let Kf : Finset G := hKfin.toFinset
    have hKf_coe : (Kf : Set G) = K := hKfin.coe_toFinset
    obtain ⟨k₀, hk₀⟩ := hKne
    have hk₀f : k₀ ∈ Kf := hKfin.mem_toFinset.mpr hk₀
    have hsub : ∀ n, symmDiff (F n * Kf) (F n) ⊆
        Kf.biUnion fun k ↦ symmDiff (F n * {k}) (F n) := fun n x hx ↦ by
      rw [Finset.mem_biUnion]
      rcases Finset.mem_symmDiff.mp hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · obtain ⟨y, hy, k, hk, rfl⟩ := Finset.mem_mul.mp hx1
        exact ⟨k, hk, Finset.mem_symmDiff.mpr
          (Or.inl ⟨Finset.mul_mem_mul hy (Finset.mem_singleton_self k), hx2⟩)⟩
      · refine ⟨k₀, hk₀f, Finset.mem_symmDiff.mpr (Or.inr ⟨hx1, fun hmul ↦ hx2 ?_⟩)⟩
        obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_mul.mp hmul
        rw [Finset.mem_singleton.mp hz]
        exact Finset.mul_mem_mul hy hk₀f
    have hbound : ∀ n,
        (Measure.count (symmDiff ((F n : Set G) * K) (F n : Set G))).toReal /
            (Measure.count (F n : Set G)).toReal ≤
          ∑ k ∈ Kf, ((symmDiff (F n * {k}) (F n)).card : ℝ) / ((F n).card : ℝ) := fun n ↦ by
      have hset : symmDiff ((F n : Set G) * K) (F n : Set G) =
          ((symmDiff (F n * Kf) (F n) : Finset G) : Set G) := by
        rw [← hKf_coe]; norm_cast
      rw [hset, Measure.count_apply_finset, Measure.count_apply_finset, ENNReal.toReal_natCast,
        ENNReal.toReal_natCast, ← Finset.sum_div]
      gcongr
      exact_mod_cast (Finset.card_le_card (hsub n)).trans Finset.card_biUnion_le
    have hsum_lim : Tendsto
        (fun n ↦ ∑ k ∈ Kf, ((symmDiff (F n * {k}) (F n)).card : ℝ) / ((F n).card : ℝ))
        atTop (𝓝 0) := by
      induction Kf using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          simpa using (hF.2 a).add ih
    refine squeeze_zero (fun _ ↦ div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      hbound hsum_lim

/-- Bridge from `IsTwoSidedFolnerSeq` on `Finset G` to `MeasureTheory.IsTwoSidedFolnerSeq`. -/
theorem IsTwoSidedFolnerSeq.isTwoSidedFolnerSeq [TopologicalSpace G] [DiscreteTopology G]
    [MeasurableSpace G] [MeasurableSingletonClass G] {F : ℕ → Finset G}
    (hF : IsTwoSidedFolnerSeq F) :
    MeasureTheory.IsTwoSidedFolnerSeq Measure.count (fun n ↦ (F n : Set G)) :=
  ⟨hF.1.isCompactLeftFolnerSeq, hF.2.isCompactRightFolnerSeq⟩

/-- Characterization of `IsTemperedFolnerSeq` via `MeasureTheory.IsTemperedSeq` with respect to
counting measure. -/
theorem isTemperedFolnerSeq_iff_isTemperedSeq [MeasurableSpace G] [MeasurableSingletonClass G]
    (F : ℕ → Finset G) :
    IsTemperedFolnerSeq F ↔ MeasureTheory.IsTemperedSeq Measure.count (fun n ↦ (F n : Set G)) := by
  rw [MeasureTheory.isTemperedSeq_count_finset_iff, isTemperedFolnerSeq_iff]
  refine ⟨fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun m ↦ ?_⟩, fun ⟨C, hC, h⟩ ↦ ⟨C, hC, fun n ↦ h (n + 1)⟩⟩
  cases m with
  | zero =>
      simp only [Finset.range_zero, Finset.biUnion_empty, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hC.le (Nat.cast_nonneg _)
  | succ n => exact h n

/-- Bridge from `IsTemperedFolnerSeq` to `MeasureTheory.IsTemperedSeq`. -/
theorem IsTemperedFolnerSeq.isTemperedSeq [MeasurableSpace G] [MeasurableSingletonClass G]
    {F : ℕ → Finset G} (hF : IsTemperedFolnerSeq F) :
    MeasureTheory.IsTemperedSeq Measure.count (fun n ↦ (F n : Set G)) :=
  (isTemperedFolnerSeq_iff_isTemperedSeq F).mp hF

end FolnerSequences

/-! ### 4. Empirical measures, generic points, and quasigeneric sets -/

section EmpiricalAndGeneric

/-- The `n`-th empirical probability measure `|F_n|⁻¹ ∑_{f ∈ F_n} δ_{f • x}` of `x : X` along
`F : ℕ → Finset G` (guarded by `Measure.dirac x` when `F n` is empty). -/
noncomputable def empiricalMeasure (G X : Type*) [Group G]
    [MeasurableSpace X] [MulAction G X]
    (F : ℕ → Finset G) (n : ℕ) (x : X) : ProbabilityMeasure X :=
  if hF : (F n).Nonempty then
    ⟨((F n).card : ℝ≥0∞)⁻¹ • ∑ f ∈ F n, Measure.dirac (f • x),
      ⟨by
        have hcard0 : ((F n).card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hF.card_pos.ne'
        have hcardtop : ((F n).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        simp [ENNReal.inv_mul_cancel hcard0 hcardtop]⟩⟩
  else
    ⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩

/-- Unfolding of `empiricalMeasure` as a `Measure X` when `(F n).Nonempty`. -/
theorem toMeasure_empiricalMeasure_of_nonempty {G X : Type*} [Group G]
    [MeasurableSpace X] [MulAction G X]
    {F : ℕ → Finset G} {n : ℕ} (hF : (F n).Nonempty) (x : X) :
    (empiricalMeasure G X F n x : Measure X) =
      ((F n).card : ℝ≥0∞)⁻¹ • ∑ f ∈ F n, Measure.dirac (f • x) := by
  simp [empiricalMeasure, hF]

/-- Integration against `empiricalMeasure` evaluates as the finite average over `F n` whenever
`(F n).Nonempty`. -/
theorem integral_empiricalMeasure {G X : Type*} [Group G]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MulAction G X]
    {F : ℕ → Finset G} {n : ℕ} (hF : (F n).Nonempty) (x : X) (φ : X → ℝ) :
    ∫ y, φ y ∂(empiricalMeasure G X F n x : Measure X) =
      ((F n).card : ℝ)⁻¹ * ∑ f ∈ F n, φ (f • x) := by
  classical
  rw [toMeasure_empiricalMeasure_of_nonempty hF, integral_smul_measure]
  have hint : ∀ s : Finset G, Integrable φ (∑ f ∈ s, Measure.dirac (f • x)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert b t hb iht =>
        rw [Finset.sum_insert hb]
        exact (integrable_dirac eNorm_lt_top).add_measure iht
  have hsum : ∫ y, φ y ∂(∑ f ∈ F n, Measure.dirac (f • x)) = ∑ f ∈ F n, φ (f • x) := by
    induction F n using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, integral_add_measure (integrable_dirac eNorm_lt_top) (hint s),
          integral_dirac, ih, Finset.sum_insert ha]
  rw [hsum]
  simp [ENNReal.toReal_inv, smul_eq_mul]

/-- The set `Gen_F(μ)` of **generic points** for `μ : ProbabilityMeasure X` along `F`. -/
def Gen (G X : Type*) [Group G] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MulAction G X]
    (F : ℕ → Finset G) (μ : ProbabilityMeasure X) : Set X :=
  {x | Tendsto (fun n ↦ empiricalMeasure G X F n x) atTop (𝓝 μ)}

theorem gen_def (G X : Type*) [Group G] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MulAction G X]
    (F : ℕ → Finset G) (μ : ProbabilityMeasure X) :
    Gen G X F μ = {x | Tendsto (fun n ↦ empiricalMeasure G X F n x) atTop (𝓝 μ)} := rfl

@[simp, grind =]
theorem mem_gen_iff {G X : Type*} [Group G] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MulAction G X]
    {F : ℕ → Finset G} {μ : ProbabilityMeasure X} {x : X} :
    x ∈ Gen G X F μ ↔ Tendsto (fun n ↦ empiricalMeasure G X F n x) atTop (𝓝 μ) := Iff.rfl

/-- The set `ω̂_F(x)` of **quasigeneric measures** of `x : X` along `F`: weak* subsequential
limits of `empiricalMeasure G X F n x`. -/
def omegaHat (G X : Type*) [Group G] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MulAction G X]
    (F : ℕ → Finset G) (x : X) : Set (ProbabilityMeasure X) :=
  {μ | ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun n ↦ empiricalMeasure G X F (φ n) x) atTop (𝓝 μ)}

theorem omegaHat_def (G X : Type*) [Group G] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MulAction G X]
    (F : ℕ → Finset G) (x : X) :
    omegaHat G X F x = {μ | ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ empiricalMeasure G X F (φ n) x) atTop (𝓝 μ)} := rfl

@[simp, grind =]
theorem mem_omegaHat_iff {G X : Type*} [Group G] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MulAction G X]
    {F : ℕ → Finset G} {x : X} {μ : ProbabilityMeasure X} :
    μ ∈ omegaHat G X F x ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n ↦ empiricalMeasure G X F (φ n) x) atTop (𝓝 μ) := Iff.rfl

section CompactMetricDynamics

variable {G X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [Group G] [Countable G] [MulAction G X] [ContinuousConstSMul G X]

omit [Countable G] [ContinuousConstSMul G X] in
/-- By compactness of `ProbabilityMeasure X`, every `x : X` has at least one quasigeneric
measure along `F`. -/
theorem omegaHat_nonempty (F : ℕ → Finset G) (x : X) : (omegaHat G X F x).Nonempty := by
  obtain ⟨μ, _, φ, hφ, hlim⟩ :=
    isCompact_univ.tendsto_subseq (x := fun n ↦ empiricalMeasure G X F n x) (fun _ ↦ trivial)
  exact ⟨μ, φ, hφ, hlim⟩

omit [Countable G] [ContinuousConstSMul G X] in
/-- For a compact metric space `X`, `omegaHat G X F x` is compact in `ProbabilityMeasure X`. -/
theorem omegaHat_isCompact (F : ℕ → Finset G) (x : X) : IsCompact (omegaHat G X F x) := by
  let _ : MetricSpace (ProbabilityMeasure X) :=
    TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure X)
  refine IsClosed.isCompact (isSeqClosed_iff_isClosed.mp fun μs μ hμs hlim ↦ ?_)
  choose φ hφ_mono hφ_lim using hμs
  have hstep : ∀ k m : ℕ, ∃ n : ℕ,
      m < φ k n ∧ dist (empiricalMeasure G X F (φ k n) x) (μs k) < 1 / ((k : ℝ) + 1) := by
    intro k m
    have h1 : ∀ᶠ n in atTop, m < φ k n :=
      (hφ_mono k).tendsto_atTop.eventually (eventually_gt_atTop m)
    have h2 : ∀ᶠ n in atTop,
        dist (empiricalMeasure G X F (φ k n) x) (μs k) < 1 / ((k : ℝ) + 1) :=
      (tendsto_iff_dist_tendsto_zero.mp (hφ_lim k)).eventually
        (eventually_lt_nhds (by positivity))
    exact (h1.and h2).exists
  let idx : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0 0)) fun k prev ↦
    Classical.choose (hstep (k + 1) (φ k prev))
  let ψ : ℕ → ℕ := fun k ↦ φ k (idx k)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    (Classical.choose_spec (hstep (k + 1) (φ k (idx k)))).1
  have hψ_dist : ∀ k, dist (empiricalMeasure G X F (ψ k) x) (μs k) < 1 / ((k : ℝ) + 1)
    | 0 => (Classical.choose_spec (hstep 0 0)).2
    | k + 1 => (Classical.choose_spec (hstep (k + 1) (φ k (idx k)))).2
  refine ⟨ψ, hψ_mono, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have hbound : ∀ k, dist (empiricalMeasure G X F (ψ k) x) μ ≤
      1 / ((k : ℝ) + 1) + dist (μs k) μ := fun k ↦
    (dist_triangle _ (μs k) μ).trans (add_le_add (hψ_dist k).le le_rfl)
  have hzero : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) + dist (μs k) μ) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add (tendsto_iff_dist_tendsto_zero.mp hlim)
  exact squeeze_zero (fun _ ↦ dist_nonneg) hbound hzero

omit [Countable G] [ContinuousConstSMul G X] in
/-- In a compact metric space, `x` is generic for `μ` along `F` if and only if
`omegaHat G X F x = {μ}`. -/
theorem isGeneric_iff_omegaHat_eq_singleton (F : ℕ → Finset G) (μ : ProbabilityMeasure X) (x : X) :
    x ∈ Gen G X F μ ↔ omegaHat G X F x = {μ} := by
  constructor
  · intro hx
    ext ν
    simp only [mem_omegaHat_iff, mem_singleton_iff]
    refine ⟨fun ⟨φ, hφ, hlim⟩ ↦ tendsto_nhds_unique hlim (hx.comp hφ.tendsto_atTop), ?_⟩
    rintro rfl
    exact ⟨id, strictMono_id, hx⟩
  · intro hsing
    let _ : MetricSpace (ProbabilityMeasure X) :=
      TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure X)
    by_contra hnot
    rw [mem_gen_iff, Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    obtain ⟨φ, hφ, hφ_far⟩ := Filter.extraction_of_frequently_atTop (frequently_atTop.mpr hfreq)
    obtain ⟨ν, _, ψ, hψ, hlim⟩ :=
      isCompact_univ.tendsto_subseq (x := fun k ↦ empiricalMeasure G X F (φ k) x) (fun _ ↦ trivial)
    have hmem : ν ∈ omegaHat G X F x := ⟨φ ∘ ψ, hφ.comp hψ, hlim⟩
    rw [hsing, mem_singleton_iff] at hmem
    subst hmem
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    exact not_lt_of_ge (hφ_far (ψ N)) (hN N le_rfl)

omit [Countable G] in
/-- Any subsequential weak* limit of empirical measures along a left Følner sequence is
`G`-invariant. -/
theorem smulInvariantMeasure_of_mem_omegaHat [DecidableEq G] {F : ℕ → Finset G}
    (hF : IsLeftFolnerSeq F) {x : X} {μ : ProbabilityMeasure X} (hμ : μ ∈ omegaHat G X F x) :
    SMulInvariantMeasure G X (μ : Measure X) := by
  obtain ⟨φ, hφ, hlim⟩ := hμ
  refine ⟨fun g s hs ↦ ?_⟩
  have hmap_lim : Tendsto (fun n ↦ (empiricalMeasure G X F (φ n) x).map (g • ·))
      atTop (𝓝 (μ.map (g • ·))) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim (continuous_const_smul g)
  have hself_lim : Tendsto (fun n ↦ (empiricalMeasure G X F (φ n) x).map (g • ·))
      atTop (𝓝 μ) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hlim ⊢
    intro f
    have hdiff : Tendsto (fun n ↦
        (∫ y, f y ∂((empiricalMeasure G X F (φ n) x).map (g • ·) : Measure X)) -
          ∫ y, f y ∂(empiricalMeasure G X F (φ n) x : Measure X)) atTop (𝓝 0) := by
      refine squeeze_zero_norm
        (a := fun n ↦
          ((symmDiff (g • F (φ n)) (F (φ n))).card : ℝ) / ((F (φ n)).card : ℝ) * ‖f‖) ?_ ?_
      · intro n
        let m := φ n
        have hm : (F m).Nonempty := hF.1 m
        rw [ProbabilityMeasure.toMeasure_map,
          integral_map (measurable_const_smul g).aemeasurable f.continuous.aestronglyMeasurable,
          integral_empiricalMeasure hm, integral_empiricalMeasure hm]
        have hsum_smul : ∑ h ∈ F m, f (g • (h • x)) = ∑ k ∈ g • F m, f (k • x) := by
          have hg_eq : g • F m = (F m).image (fun h : G ↦ g • h) := rfl
          rw [hg_eq, Finset.sum_image (f := fun k ↦ f (k • x))
            (g := fun h : G ↦ g • h) (fun a _ b _ hab ↦ mul_left_cancel hab)]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          rw [smul_eq_mul, mul_smul]
        rw [hsum_smul, ← mul_sub, norm_mul,
          Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        have hdiff_sum : (∑ k ∈ g • F m, f (k • x)) - ∑ k ∈ F m, f (k • x) =
            (∑ k ∈ (g • F m) \ F m, f (k • x)) - ∑ k ∈ F m \ (g • F m), f (k • x) := by
          have h1 := Finset.sum_sdiff (f := fun k ↦ f (k • x))
            (Finset.inter_subset_left (s₁ := g • F m) (s₂ := F m))
          have h2 := Finset.sum_sdiff (f := fun k ↦ f (k • x))
            (Finset.inter_subset_right (s₁ := g • F m) (s₂ := F m))
          rw [Finset.sdiff_inter_self_left] at h1
          rw [Finset.sdiff_inter_self_right] at h2
          linarith
        rw [hdiff_sum]
        have hdisj : Disjoint ((g • F m) \ F m) (F m \ (g • F m)) :=
          Finset.disjoint_left.mpr fun _ h1 h2 ↦
            (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
        have hnorm_sum : ‖(∑ k ∈ (g • F m) \ F m, f (k • x)) -
            ∑ k ∈ F m \ (g • F m), f (k • x)‖ ≤
            ((symmDiff (g • F m) (F m)).card : ℝ) * ‖f‖ := by
          have hb1 : ‖∑ k ∈ (g • F m) \ F m, f (k • x)‖ ≤
              (((g • F m) \ F m).card : ℝ) * ‖f‖ := by
            simpa using norm_sum_le_of_le ((g • F m) \ F m) fun k _ ↦ f.norm_coe_le_norm (k • x)
          have hb2 : ‖∑ k ∈ F m \ (g • F m), f (k • x)‖ ≤
              ((F m \ (g • F m)).card : ℝ) * ‖f‖ := by
            simpa using norm_sum_le_of_le (F m \ (g • F m)) fun k _ ↦ f.norm_coe_le_norm (k • x)
          calc ‖(∑ k ∈ (g • F m) \ F m, f (k • x)) - ∑ k ∈ F m \ (g • F m), f (k • x)‖
              ≤ ‖∑ k ∈ (g • F m) \ F m, f (k • x)‖ + ‖∑ k ∈ F m \ (g • F m), f (k • x)‖ :=
                norm_sub_le _ _
            _ ≤ (((g • F m) \ F m).card : ℝ) * ‖f‖ + ((F m \ (g • F m)).card : ℝ) * ‖f‖ :=
                add_le_add hb1 hb2
            _ = (((g • F m) \ F m ∪ F m \ (g • F m)).card : ℝ) * ‖f‖ := by
                rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add, add_mul]
            _ = ((symmDiff (g • F m) (F m)).card : ℝ) * ‖f‖ := rfl
        calc ((F m).card : ℝ)⁻¹ * ‖(∑ k ∈ (g • F m) \ F m, f (k • x)) -
              ∑ k ∈ F m \ (g • F m), f (k • x)‖
            ≤ ((F m).card : ℝ)⁻¹ * (((symmDiff (g • F m) (F m)).card : ℝ) * ‖f‖) :=
              mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.mpr (Nat.cast_nonneg _))
          _ = ((symmDiff (g • F m) (F m)).card : ℝ) / ((F m).card : ℝ) * ‖f‖ := by ring
      · simpa using ((hF.2 g).comp hφ.tendsto_atTop).mul_const ‖f‖
    simpa using (hlim f).add hdiff
  have heq : μ.map (g • ·) = μ := tendsto_nhds_unique hmap_lim hself_lim
  have hmeas_eq : (μ : Measure X).map (g • ·) = (μ : Measure X) := congrArg Subtype.val heq
  calc (μ : Measure X) ((g • ·) ⁻¹' s)
      = ((μ : Measure X).map (g • ·)) s := (Measure.map_apply (measurable_const_smul g) hs).symm
    _ = (μ : Measure X) s := congrFun (congrArg DFunLike.coe hmeas_eq) s

omit [Countable G] in
/-- Any measure admitting a generic point along a left Følner sequence is `G`-invariant. -/
theorem smulInvariantMeasure_of_mem_gen [DecidableEq G] {F : ℕ → Finset G}
    (hF : IsLeftFolnerSeq F) {x : X} {μ : ProbabilityMeasure X} (hx : x ∈ Gen G X F μ) :
    SMulInvariantMeasure G X (μ : Measure X) :=
  smulInvariantMeasure_of_mem_omegaHat hF ⟨id, strictMono_id, hx⟩

omit [Countable G] in
/-- Every quasigeneric measure of `x : X` along a left Følner sequence `F` is `G`-invariant. -/
theorem omegaHat_subset_invariant [DecidableEq G] {F : ℕ → Finset G}
    (hF : IsLeftFolnerSeq F) (x : X) :
    omegaHat G X F x ⊆ {μ : ProbabilityMeasure X | SMulInvariantMeasure G X (μ : Measure X)} :=
  fun _ hμ ↦ smulInvariantMeasure_of_mem_omegaHat hF hμ

end CompactMetricDynamics

end EmpiricalAndGeneric

/-! ### 5. Upper asymptotic density and Besicovitch / $\bar{d}_{\mathcal{F}}$ pseudometrics -/

section BesicovitchAndDbar

/-- The **upper asymptotic density** `d̄_F(A) = limsup_{n → ∞} |A ∩ F_n| / |F_n|` of `A ⊆ G`
along `F : ℕ → Finset G`. -/
noncomputable def upperAsympDensityF {G : Type*} (F : ℕ → Finset G) (A : Set G) : ℝ :=
  Filter.limsup (fun n ↦ ((A ∩ (F n : Set G)).ncard : ℝ) / ((F n).card : ℝ)) atTop

theorem upperAsympDensityF_def {G : Type*} (F : ℕ → Finset G) (A : Set G) :
    upperAsympDensityF F A =
      Filter.limsup (fun n ↦ ((A ∩ (F n : Set G)).ncard : ℝ) / ((F n).card : ℝ)) atTop := rfl

/-- Bridge from `upperAsympDensityF` to `MeasureTheory.upperAsympDensity` with counting measure. -/
theorem upperAsympDensityF_eq_upperAsympDensity {G : Type*} [MeasurableSpace G]
    [MeasurableSingletonClass G] (F : ℕ → Finset G) (A : Set G) :
    upperAsympDensityF F A =
      MeasureTheory.upperAsympDensity Measure.count (fun n ↦ (F n : Set G)) A := by
  rw [upperAsympDensityF_def, MeasureTheory.upperAsympDensity_count_finset]

theorem upperAsympDensityF_nonneg {G : Type*} (F : ℕ → Finset G) (A : Set G) :
    0 ≤ upperAsympDensityF F A := by
  let _ : MeasurableSpace G := ⊤
  have _ : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  rw [upperAsympDensityF_eq_upperAsympDensity]
  exact MeasureTheory.upperAsympDensity_nonneg Measure.count _ A

theorem upperAsympDensityF_le_one {G : Type*} (F : ℕ → Finset G) (A : Set G) :
    upperAsympDensityF F A ≤ 1 := by
  let _ : MeasurableSpace G := ⊤
  have _ : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  rw [upperAsympDensityF_eq_upperAsympDensity]
  exact MeasureTheory.upperAsympDensity_le_one Measure.count _ A

@[simp]
theorem upperAsympDensityF_empty {G : Type*} (F : ℕ → Finset G) :
    upperAsympDensityF F ∅ = 0 := by
  let _ : MeasurableSpace G := ⊤
  have _ : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  rw [upperAsympDensityF_eq_upperAsympDensity]
  exact MeasureTheory.upperAsympDensity_empty Measure.count _

theorem upperAsympDensityF_mono {G : Type*} (F : ℕ → Finset G) {A B : Set G} (h : A ⊆ B) :
    upperAsympDensityF F A ≤ upperAsympDensityF F B := by
  let _ : MeasurableSpace G := ⊤
  have _ : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  rw [upperAsympDensityF_eq_upperAsympDensity, upperAsympDensityF_eq_upperAsympDensity]
  exact MeasureTheory.upperAsympDensity_mono Measure.count _ h

theorem upperAsympDensityF_union_le {G : Type*} (F : ℕ → Finset G) (A B : Set G) :
    upperAsympDensityF F (A ∪ B) ≤ upperAsympDensityF F A + upperAsympDensityF F B := by
  let _ : MeasurableSpace G := ⊤
  have _ : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  simp only [upperAsympDensityF_eq_upperAsympDensity]
  exact MeasureTheory.upperAsympDensity_union_le Measure.count _ A B

/-- The **Besicovitch pseudometric**
`D_{B,F}(x, z) = limsup_{n → ∞} |F_n|⁻¹ ∑_{g ∈ F_n} d(x_g, z_g)` on `G → X`. -/
noncomputable def besicovitchSeqDist {G X : Type*} [PseudoMetricSpace X]
    (F : ℕ → Finset G) (x z : G → X) : ℝ :=
  Filter.limsup (fun n ↦ ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, dist (x g) (z g)) atTop

theorem besicovitchSeqDist_def {G X : Type*} [PseudoMetricSpace X]
    (F : ℕ → Finset G) (x z : G → X) :
    besicovitchSeqDist F x z =
      Filter.limsup (fun n ↦ ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, dist (x g) (z g)) atTop := rfl

@[simp]
theorem besicovitchSeqDist_self {G X : Type*} [PseudoMetricSpace X]
    (F : ℕ → Finset G) (x : G → X) : besicovitchSeqDist F x x = 0 := by
  simp [besicovitchSeqDist_def]

theorem besicovitchSeqDist_comm {G X : Type*} [PseudoMetricSpace X]
    (F : ℕ → Finset G) (x z : G → X) : besicovitchSeqDist F x z = besicovitchSeqDist F z x := by
  simp only [besicovitchSeqDist_def, dist_comm]

private lemma besicovitchSeqTerm_nonneg {G X : Type*} [PseudoMetricSpace X]
    (F : ℕ → Finset G) (x z : G → X) (n : ℕ) :
    0 ≤ ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, dist (x g) (z g) :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)

private lemma besicovitchSeqTerm_bddAbove {G X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    (F : ℕ → Finset G) (x z : G → X) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, dist (x g) (z g)) := by
  by_cases hG : Nonempty G
  · obtain ⟨g₀⟩ := hG
    obtain ⟨C, hC⟩ := Metric.boundedSpace_iff.mp ‹BoundedSpace X›
    have hC0 : 0 ≤ C := dist_nonneg.trans (hC (x g₀) (z g₀))
    refine ⟨C, eventually_map.mpr (Eventually.of_forall fun n ↦ ?_)⟩
    by_cases hcard : (F n).card = 0
    · simp [hcard, hC0]
    · calc ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, dist (x g) (z g)
          ≤ ((F n).card : ℝ)⁻¹ * ∑ _g ∈ F n, C :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ hC (x g) (z g))
              (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = C := by
            rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hcard)]
  · refine ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦ ?_)⟩
    have hemp : F n = ∅ := Finset.eq_empty_of_forall_notMem fun g _ ↦ hG ⟨g⟩
    simp [hemp]

theorem besicovitchSeqDist_nonneg {G X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    (F : ℕ → Finset G) (x z : G → X) : 0 ≤ besicovitchSeqDist F x z := by
  rw [besicovitchSeqDist_def]
  exact le_limsup_of_le (besicovitchSeqTerm_bddAbove F x z) fun _ hb ↦ by
    obtain ⟨n, hn⟩ := hb.exists
    exact (besicovitchSeqTerm_nonneg F x z n).trans hn

theorem besicovitchSeqDist_triangle {G X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    (F : ℕ → Finset G) (x y z : G → X) :
    besicovitchSeqDist F x z ≤ besicovitchSeqDist F x y + besicovitchSeqDist F y z := by
  rw [besicovitchSeqDist_def, besicovitchSeqDist_def, besicovitchSeqDist_def]
  have hle : ∀ n, ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, dist (x g) (z g) ≤
      ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, dist (x g) (y g) +
        ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, dist (y g) (z g) := fun n ↦ by
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun g _ ↦ dist_triangle (x g) (y g) (z g))
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  calc Filter.limsup (fun n ↦ ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, dist (x g) (z g)) atTop
      ≤ Filter.limsup (fun n ↦
          ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, dist (x g) (y g) +
            ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, dist (y g) (z g)) atTop :=
        limsup_le_limsup (Eventually.of_forall hle)
          (isCoboundedUnder_le_of_le atTop (besicovitchSeqTerm_nonneg F x z))
          (by
            obtain ⟨C₁, hC₁⟩ := besicovitchSeqTerm_bddAbove F x y
            obtain ⟨C₂, hC₂⟩ := besicovitchSeqTerm_bddAbove F y z
            refine ⟨C₁ + C₂, eventually_map.mpr ?_⟩
            filter_upwards [eventually_map.mp hC₁, eventually_map.mp hC₂] with n h1 h2
            exact add_le_add h1 h2)
    _ ≤ _ :=
        limsup_add_le
          ⟨0, eventually_map.mpr (Eventually.of_forall (besicovitchSeqTerm_nonneg F x y))⟩
          (besicovitchSeqTerm_bddAbove F x y)
          (isCoboundedUnder_le_of_le atTop (besicovitchSeqTerm_nonneg F y z))
          (besicovitchSeqTerm_bddAbove F y z)

/-- The **Besicovitch pseudometric** `D_{B,F}(x, z)` on points `x, z : X` of a `G`-space. -/
noncomputable def besicovitchDist {G X : Type*} [PseudoMetricSpace X] [SMul G X]
    (F : ℕ → Finset G) (x z : X) : ℝ :=
  besicovitchSeqDist F (fun g ↦ g • x) (fun g ↦ g • z)

theorem besicovitchDist_def {G X : Type*} [PseudoMetricSpace X] [SMul G X]
    (F : ℕ → Finset G) (x z : X) :
    besicovitchDist F x z = besicovitchSeqDist F (fun g ↦ g • x) (fun g ↦ g • z) := rfl

@[simp]
theorem besicovitchDist_self {G X : Type*} [PseudoMetricSpace X] [SMul G X]
    (F : ℕ → Finset G) (x : X) : besicovitchDist F x x = 0 :=
  besicovitchSeqDist_self F _

theorem besicovitchDist_comm {G X : Type*} [PseudoMetricSpace X] [SMul G X]
    (F : ℕ → Finset G) (x z : X) : besicovitchDist F x z = besicovitchDist F z x :=
  besicovitchSeqDist_comm F _ _

theorem besicovitchDist_nonneg {G X : Type*} [PseudoMetricSpace X] [BoundedSpace X] [SMul G X]
    (F : ℕ → Finset G) (x z : X) : 0 ≤ besicovitchDist F x z :=
  besicovitchSeqDist_nonneg F _ _

theorem besicovitchDist_triangle {G X : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    [SMul G X] (F : ℕ → Finset G) (x y z : X) :
    besicovitchDist F x z ≤ besicovitchDist F x y + besicovitchDist F y z :=
  besicovitchSeqDist_triangle F _ _ _

/-- The **Besicovitch density pseudometric**
`D'_{B,F}(x, z) = inf {δ > 0 | d̄_F({g | δ ≤ d(x_g, z_g)}) < δ}` on `G → X`. -/
noncomputable def besicovitchDensityDist {G X : Type*} [PseudoMetricSpace X]
    (F : ℕ → Finset G) (x z : G → X) : ℝ :=
  sInf {δ : ℝ | 0 < δ ∧ upperAsympDensityF F {g : G | δ ≤ dist (x g) (z g)} < δ}

theorem besicovitchDensityDist_def {G X : Type*} [PseudoMetricSpace X]
    (F : ℕ → Finset G) (x z : G → X) :
    besicovitchDensityDist F x z =
      sInf {δ : ℝ | 0 < δ ∧ upperAsympDensityF F {g : G | δ ≤ dist (x g) (z g)} < δ} := rfl

private lemma besicovitchDensitySet_nonempty {G X : Type*} [PseudoMetricSpace X]
    (F : ℕ → Finset G) (x z : G → X) :
    {δ : ℝ | 0 < δ ∧ upperAsympDensityF F {g : G | δ ≤ dist (x g) (z g)} < δ}.Nonempty :=
  ⟨2, two_pos, (upperAsympDensityF_le_one F _).trans_lt one_lt_two⟩

private lemma besicovitchDensitySet_bddBelow {G X : Type*} [PseudoMetricSpace X]
    (F : ℕ → Finset G) (x z : G → X) :
    BddBelow {δ : ℝ | 0 < δ ∧ upperAsympDensityF F {g : G | δ ≤ dist (x g) (z g)} < δ} :=
  ⟨0, fun _ hδ ↦ hδ.1.le⟩

theorem besicovitchDensityDist_nonneg {G X : Type*} [PseudoMetricSpace X]
    (F : ℕ → Finset G) (x z : G → X) : 0 ≤ besicovitchDensityDist F x z :=
  Real.sInf_nonneg fun _ hδ ↦ hδ.1.le

@[simp]
theorem besicovitchDensityDist_self {G X : Type*} [PseudoMetricSpace X]
    (F : ℕ → Finset G) (x : G → X) : besicovitchDensityDist F x x = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (besicovitchDensityDist_nonneg F x x)
  rw [zero_add, besicovitchDensityDist_def]
  refine csInf_le (besicovitchDensitySet_bddBelow F x x) ⟨hε, ?_⟩
  have hemp : {g : G | ε ≤ dist (x g) (x g)} = ∅ := by
    ext g; simp [not_le.mpr hε]
  rw [hemp, upperAsympDensityF_empty]
  exact hε

theorem besicovitchDensityDist_comm {G X : Type*} [PseudoMetricSpace X]
    (F : ℕ → Finset G) (x z : G → X) :
    besicovitchDensityDist F x z = besicovitchDensityDist F z x := by
  simp only [besicovitchDensityDist_def, dist_comm]

theorem besicovitchDensityDist_triangle {G X : Type*} [PseudoMetricSpace X]
    (F : ℕ → Finset G) (x y z : G → X) :
    besicovitchDensityDist F x z ≤ besicovitchDensityDist F x y + besicovitchDensityDist F y z := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ₁, hδ₁_mem, hδ₁_lt⟩ :=
    exists_lt_of_csInf_lt (besicovitchDensitySet_nonempty F x y) (lt_add_of_pos_right _ hε2)
  obtain ⟨δ₂, hδ₂_mem, hδ₂_lt⟩ :=
    exists_lt_of_csInf_lt (besicovitchDensitySet_nonempty F y z) (lt_add_of_pos_right _ hε2)
  have hsub : {g : G | δ₁ + δ₂ ≤ dist (x g) (z g)} ⊆
      {g : G | δ₁ ≤ dist (x g) (y g)} ∪ {g : G | δ₂ ≤ dist (y g) (z g)} := fun g hg ↦ by
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
    linarith [dist_triangle (x g) (y g) (z g), show δ₁ + δ₂ ≤ dist (x g) (z g) from hg]
  have hdens : upperAsympDensityF F {g : G | δ₁ + δ₂ ≤ dist (x g) (z g)} < δ₁ + δ₂ :=
    (upperAsympDensityF_mono F hsub).trans_lt
      ((upperAsympDensityF_union_le F _ _).trans_lt (add_lt_add hδ₁_mem.2 hδ₂_mem.2))
  have hle : besicovitchDensityDist F x z ≤ δ₁ + δ₂ :=
    csInf_le (besicovitchDensitySet_bddBelow F x z) ⟨add_pos hδ₁_mem.1 hδ₂_mem.1, hdens⟩
  have h1 : δ₁ < besicovitchDensityDist F x y + ε / 2 := hδ₁_lt
  have h2 : δ₂ < besicovitchDensityDist F y z + ε / 2 := hδ₂_lt
  linarith

/-- The **$\bar{d}_{\mathcal{F}}$-pseudometric** `d̄_F(x, z) = d̄_F({g ∈ G | x_g ≠ z_g})` on
`G → α`. -/
noncomputable def dbarSeqDist {G α : Type*} (F : ℕ → Finset G) (x z : G → α) : ℝ :=
  upperAsympDensityF F {g : G | x g ≠ z g}

theorem dbarSeqDist_def {G α : Type*} (F : ℕ → Finset G) (x z : G → α) :
    dbarSeqDist F x z = upperAsympDensityF F {g : G | x g ≠ z g} := rfl

theorem dbarSeqDist_nonneg {G α : Type*} (F : ℕ → Finset G) (x z : G → α) :
    0 ≤ dbarSeqDist F x z :=
  upperAsympDensityF_nonneg F _

theorem dbarSeqDist_le_one {G α : Type*} (F : ℕ → Finset G) (x z : G → α) :
    dbarSeqDist F x z ≤ 1 :=
  upperAsympDensityF_le_one F _

@[simp]
theorem dbarSeqDist_self {G α : Type*} (F : ℕ → Finset G) (x : G → α) :
    dbarSeqDist F x x = 0 := by
  simp [dbarSeqDist_def]

theorem dbarSeqDist_comm {G α : Type*} (F : ℕ → Finset G) (x z : G → α) :
    dbarSeqDist F x z = dbarSeqDist F z x := by
  simp only [dbarSeqDist_def, ne_comm]

theorem dbarSeqDist_triangle {G α : Type*} (F : ℕ → Finset G) (x y z : G → α) :
    dbarSeqDist F x z ≤ dbarSeqDist F x y + dbarSeqDist F y z := by
  have hsub : {g : G | x g ≠ z g} ⊆ {g : G | x g ≠ y g} ∪ {g : G | y g ≠ z g} := fun g hg ↦ by
    by_cases hxy : x g = y g
    · exact Or.inr fun hyz ↦ hg (hxy.trans hyz)
    · exact Or.inl hxy
  exact (upperAsympDensityF_mono F hsub).trans (upperAsympDensityF_union_le F _ _)

end BesicovitchAndDbar

/-! ### 6. Joinings, characteristic classes, $\bar{\rho}$, and $\overline{D}_{B,\mathcal{F}}$ -/

section JoiningsAndCharacteristicClasses

/-- The set `J(μ, ν)` of **binary joinings** of `(X, G, μ)` and `(Y, G, ν)`: probability measures
on `X × Y` invariant under the diagonal `G`-action with coordinate marginals `μ` and `ν`. -/
def BinaryJoinings (G X Y : Type*) [Group G] [MeasurableSpace X] [MeasurableSpace Y]
    [MulAction G X] [MulAction G Y] (μ : Measure X) (ν : Measure Y) :
    Set (Measure (X × Y)) :=
  {lam | IsProbabilityMeasure lam ∧ SMulInvariantMeasure G (X × Y) lam ∧
    lam.map Prod.fst = μ ∧ lam.map Prod.snd = ν}

theorem binaryJoinings_def (G X Y : Type*) [Group G] [MeasurableSpace X] [MeasurableSpace Y]
    [MulAction G X] [MulAction G Y] (μ : Measure X) (ν : Measure Y) :
    BinaryJoinings G X Y μ ν =
      {lam | IsProbabilityMeasure lam ∧ SMulInvariantMeasure G (X × Y) lam ∧
        lam.map Prod.fst = μ ∧ lam.map Prod.snd = ν} := rfl

@[simp, grind =]
theorem mem_binaryJoinings_iff {G X Y : Type*} [Group G] [MeasurableSpace X] [MeasurableSpace Y]
    [MulAction G X] [MulAction G Y] {μ : Measure X} {ν : Measure Y} {lam : Measure (X × Y)} :
    lam ∈ BinaryJoinings G X Y μ ν ↔
      IsProbabilityMeasure lam ∧ SMulInvariantMeasure G (X × Y) lam ∧
        lam.map Prod.fst = μ ∧ lam.map Prod.snd = ν := Iff.rfl

/-- Each element `g : G` induces a single-transformation joining `MeasureTheory.IsJoining` from
any `lam ∈ BinaryJoinings G X Y μ ν`. -/
theorem isJoining_of_mem_binaryJoinings {G X Y : Type*} [Group G]
    [MeasurableSpace X] [MeasurableSpace Y] [MulAction G X] [MulAction G Y]
    [MeasurableConstSMul G X] [MeasurableConstSMul G Y]
    {μ : Measure X} {ν : Measure Y} {lam : Measure (X × Y)}
    (hlam : lam ∈ BinaryJoinings G X Y μ ν) (g : G) :
    MeasureTheory.IsJoining (g • ·) (g • ·) μ ν lam := by
  rcases hlam with ⟨hprob, hinv, hfst, hsnd⟩
  rw [MeasureTheory.isJoining_iff]
  refine ⟨hprob, hfst, hsnd, ?_⟩
  have hmeas : Measurable (Prod.map (g • · : X → X) (g • · : Y → Y)) :=
    (measurable_const_smul g).prodMap (measurable_const_smul g)
  ext s hs
  rw [Measure.map_apply hmeas hs]
  exact hinv.measure_preimage_smul g hs

/-- The set `J(μ_0, μ_1, ...)` of **countable joinings** of `μs : ℕ → Measure X`: probability
measures on `ℕ → X` invariant under the diagonal `G`-action whose `i`-th marginal is `μs i`. -/
def CountableJoinings (G X : Type*) [Group G] [MeasurableSpace X] [MulAction G X]
    (μs : ℕ → Measure X) : Set (Measure (ℕ → X)) :=
  {lam | IsProbabilityMeasure lam ∧ SMulInvariantMeasure G (ℕ → X) lam ∧
    ∀ i : ℕ, lam.map (Function.eval i) = μs i}

theorem countableJoinings_def (G X : Type*) [Group G] [MeasurableSpace X] [MulAction G X]
    (μs : ℕ → Measure X) :
    CountableJoinings G X μs =
      {lam | IsProbabilityMeasure lam ∧ SMulInvariantMeasure G (ℕ → X) lam ∧
        ∀ i : ℕ, lam.map (Function.eval i) = μs i} := rfl

@[simp, grind =]
theorem mem_countableJoinings_iff {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
    {μs : ℕ → Measure X} {lam : Measure (ℕ → X)} :
    lam ∈ CountableJoinings G X μs ↔
      IsProbabilityMeasure lam ∧ SMulInvariantMeasure G (ℕ → X) lam ∧
        ∀ i : ℕ, lam.map (Function.eval i) = μs i := Iff.rfl

/-- The set `J^e(μ_0, μ_1, ...)` of **ergodic countable joinings** of `μs : ℕ → Measure X`. -/
def ErgodicCountableJoinings (G X : Type*) [Group G] [MeasurableSpace X] [MulAction G X]
    (μs : ℕ → Measure X) : Set (Measure (ℕ → X)) :=
  {lam ∈ CountableJoinings G X μs | ErgodicSMul G (ℕ → X) lam}

theorem ergodicCountableJoinings_def (G X : Type*) [Group G] [MeasurableSpace X] [MulAction G X]
    (μs : ℕ → Measure X) :
    ErgodicCountableJoinings G X μs =
      {lam ∈ CountableJoinings G X μs | ErgodicSMul G (ℕ → X) lam} := rfl

@[simp, grind =]
theorem mem_ergodicCountableJoinings_iff {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] {μs : ℕ → Measure X} {lam : Measure (ℕ → X)} :
    lam ∈ ErgodicCountableJoinings G X μs ↔
      lam ∈ CountableJoinings G X μs ∧ ErgodicSMul G (ℕ → X) lam := Iff.rfl

universe u v

/-- A measure-preserving `G`-system `(X, G, μ)` on a standard Borel probability space. -/
structure MeasurePreservingGSystem (G : Type u) [Group G] : Type (max u (v + 1)) where
  /-- The underlying state space. -/
  Carrier : Type v
  /-- The measurable space structure on `Carrier`. -/
  [measurableSpace : MeasurableSpace Carrier]
  /-- Standard Borel regularity of `Carrier`. -/
  [standardBorel : StandardBorelSpace Carrier]
  /-- The group action of `G` on `Carrier`. -/
  [mulAction : MulAction G Carrier]
  /-- Measurability of the action of each group element. -/
  [measurableConstSMul : MeasurableConstSMul G Carrier]
  /-- The invariant probability measure on `Carrier`. -/
  measure : Measure Carrier
  /-- `measure` is a probability measure. -/
  [isProbabilityMeasure : IsProbabilityMeasure measure]
  /-- `measure` is `G`-invariant. -/
  [smulInvariantMeasure : SMulInvariantMeasure G Carrier measure]

attribute [scoped instance] MeasurePreservingGSystem.measurableSpace
  MeasurePreservingGSystem.standardBorel MeasurePreservingGSystem.mulAction
  MeasurePreservingGSystem.measurableConstSMul MeasurePreservingGSystem.isProbabilityMeasure
  MeasurePreservingGSystem.smulInvariantMeasure

/-- Package a standard Borel `G`-space and a `G`-invariant probability measure as a
`MeasurePreservingGSystem G`. -/
def MeasurePreservingGSystem.ofMeasure {G : Type u} [Group G] (X : Type v)
    [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X] [MeasurableConstSMul G X]
    (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ] :
    MeasurePreservingGSystem.{u, v} G where
  Carrier := X
  measure := μ

/-- A collection `C` of measure-preserving `G`-systems on standard Borel probability spaces is a
**characteristic class** if it is closed under mod-zero measurable factors and countable
joinings. -/
def IsCharacteristicClass (G : Type u) [Group G]
    (C : Set (MeasurePreservingGSystem.{u, v} G)) : Prop :=
  (∀ (S T : MeasurePreservingGSystem.{u, v} G),
    S ∈ C → MulAction.IsModZeroFactor G T.measure S.measure → T ∈ C) ∧
  (∀ (S : ℕ → MeasurePreservingGSystem.{u, v} G) (lam : Measure (∀ i : ℕ, (S i).Carrier))
    (_ : ∀ i : ℕ, S i ∈ C) (hprob : IsProbabilityMeasure lam)
    (hinv : SMulInvariantMeasure G (∀ i : ℕ, (S i).Carrier) lam)
    (_ : ∀ i : ℕ, lam.map (Function.eval i) = (S i).measure),
    ({ Carrier := ∀ i : ℕ, (S i).Carrier
       measure := lam
       isProbabilityMeasure := hprob
       smulInvariantMeasure := hinv } : MeasurePreservingGSystem.{u, v} G) ∈ C)

theorem isCharacteristicClass_def (G : Type u) [Group G]
    (C : Set (MeasurePreservingGSystem.{u, v} G)) :
    IsCharacteristicClass G C ↔
      (∀ (S T : MeasurePreservingGSystem.{u, v} G),
        S ∈ C → MulAction.IsModZeroFactor G T.measure S.measure → T ∈ C) ∧
      (∀ (S : ℕ → MeasurePreservingGSystem.{u, v} G) (lam : Measure (∀ i : ℕ, (S i).Carrier))
        (_ : ∀ i : ℕ, S i ∈ C) (hprob : IsProbabilityMeasure lam)
        (hinv : SMulInvariantMeasure G (∀ i : ℕ, (S i).Carrier) lam)
        (_ : ∀ i : ℕ, lam.map (Function.eval i) = (S i).measure),
        ({ Carrier := ∀ i : ℕ, (S i).Carrier
           measure := lam
           isProbabilityMeasure := hprob
           smulInvariantMeasure := hinv } : MeasurePreservingGSystem.{u, v} G) ∈ C) := Iff.rfl

@[simp, grind =]
theorem isCharacteristicClass_iff (G : Type u) [Group G]
    {C : Set (MeasurePreservingGSystem.{u, v} G)} :
    IsCharacteristicClass G C ↔
      (∀ (S T : MeasurePreservingGSystem.{u, v} G),
        S ∈ C → MulAction.IsModZeroFactor G T.measure S.measure → T ∈ C) ∧
      (∀ (S : ℕ → MeasurePreservingGSystem.{u, v} G) (lam : Measure (∀ i : ℕ, (S i).Carrier))
        (_ : ∀ i : ℕ, S i ∈ C) (hprob : IsProbabilityMeasure lam)
        (hinv : SMulInvariantMeasure G (∀ i : ℕ, (S i).Carrier) lam)
        (_ : ∀ i : ℕ, lam.map (Function.eval i) = (S i).measure),
        ({ Carrier := ∀ i : ℕ, (S i).Carrier
           measure := lam
           isProbabilityMeasure := hprob
           smulInvariantMeasure := hinv } : MeasurePreservingGSystem.{u, v} G) ∈ C) := Iff.rfl

/-- The set `M(C)` of `G`-invariant probability measures `μ` on `X` whose system `(X, G, μ)`
belongs to `C`. -/
def classMeasures (G : Type u) [Group G] (X : Type v) [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] [MeasurableConstSMul G X] (C : Set (MeasurePreservingGSystem.{u, v} G)) :
    Set (ProbabilityMeasure X) :=
  {μ : ProbabilityMeasure X |
    ∃ _ : SMulInvariantMeasure G X (μ : Measure X),
      MeasurePreservingGSystem.ofMeasure X (μ : Measure X) ∈ C}

theorem classMeasures_def (G : Type u) [Group G] (X : Type v) [MeasurableSpace X]
    [StandardBorelSpace X] [MulAction G X] [MeasurableConstSMul G X]
    (C : Set (MeasurePreservingGSystem.{u, v} G)) :
    classMeasures G X C =
      {μ : ProbabilityMeasure X |
        ∃ _ : SMulInvariantMeasure G X (μ : Measure X),
          MeasurePreservingGSystem.ofMeasure X (μ : Measure X) ∈ C} := rfl

@[simp, grind =]
theorem mem_classMeasures_iff {G : Type u} [Group G] {X : Type v} [MeasurableSpace X]
    [StandardBorelSpace X] [MulAction G X] [MeasurableConstSMul G X]
    {C : Set (MeasurePreservingGSystem.{u, v} G)} {μ : ProbabilityMeasure X} :
    μ ∈ classMeasures G X C ↔
      ∃ _ : SMulInvariantMeasure G X (μ : Measure X),
        MeasurePreservingGSystem.ofMeasure X (μ : Measure X) ∈ C := Iff.rfl

/-- The set `M(C)^e` of ergodic `G`-invariant probability measures `μ` on `X` belonging to
`classMeasures G X C`. -/
def ergodicClassMeasures (G : Type u) [Group G] (X : Type v) [MeasurableSpace X]
    [StandardBorelSpace X] [MulAction G X] [MeasurableConstSMul G X]
    (C : Set (MeasurePreservingGSystem.{u, v} G)) : Set (ProbabilityMeasure X) :=
  {μ ∈ classMeasures G X C | ErgodicSMul G X (μ : Measure X)}

theorem ergodicClassMeasures_def (G : Type u) [Group G] (X : Type v) [MeasurableSpace X]
    [StandardBorelSpace X] [MulAction G X] [MeasurableConstSMul G X]
    (C : Set (MeasurePreservingGSystem.{u, v} G)) :
    ergodicClassMeasures G X C =
      {μ ∈ classMeasures G X C | ErgodicSMul G X (μ : Measure X)} := rfl

@[simp, grind =]
theorem mem_ergodicClassMeasures_iff {G : Type u} [Group G] {X : Type v} [MeasurableSpace X]
    [StandardBorelSpace X] [MulAction G X] [MeasurableConstSMul G X]
    {C : Set (MeasurePreservingGSystem.{u, v} G)} {μ : ProbabilityMeasure X} :
    μ ∈ ergodicClassMeasures G X C ↔
      μ ∈ classMeasures G X C ∧ ErgodicSMul G X (μ : Measure X) := Iff.rfl

/-- The set `Gen_F(C) = {x ∈ Gen_F(μ) | μ ∈ M(C)}` of points generic along `F` for some measure in
`classMeasures G X C`. -/
def GenClass (G : Type u) [Group G] (X : Type v) [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [StandardBorelSpace X] [MulAction G X] [MeasurableConstSMul G X]
    (F : ℕ → Finset G) (C : Set (MeasurePreservingGSystem.{u, v} G)) : Set X :=
  ⋃ μ ∈ classMeasures G X C, Gen G X F μ

theorem genClass_def (G : Type u) [Group G] (X : Type v) [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [StandardBorelSpace X] [MulAction G X] [MeasurableConstSMul G X]
    (F : ℕ → Finset G) (C : Set (MeasurePreservingGSystem.{u, v} G)) :
    GenClass G X F C = ⋃ μ ∈ classMeasures G X C, Gen G X F μ := rfl

@[simp, grind =]
theorem mem_genClass_iff {G : Type u} [Group G] {X : Type v} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [StandardBorelSpace X] [MulAction G X]
    [MeasurableConstSMul G X] {F : ℕ → Finset G} {C : Set (MeasurePreservingGSystem.{u, v} G)}
    {x : X} :
    x ∈ GenClass G X F C ↔ ∃ μ ∈ classMeasures G X C, x ∈ Gen G X F μ := by
  simp [GenClass]

/-- Ornstein's **`\bar{\rho}` distance**
`ρ̄(μ, ν) = inf_{λ ∈ J(μ, ν)} ∫_{X × X} d(x, y) dλ(x, y)` on `G`-invariant measures. -/
noncomputable def rhoBar (G X : Type*) [Group G] [PseudoMetricSpace X] [MeasurableSpace X]
    [MulAction G X] (μ ν : Measure X) : ℝ :=
  sInf ((fun lam : Measure (X × X) ↦ ∫ z, dist z.1 z.2 ∂lam) '' BinaryJoinings G X X μ ν)

theorem rhoBar_def (G X : Type*) [Group G] [PseudoMetricSpace X] [MeasurableSpace X]
    [MulAction G X] (μ ν : Measure X) :
    rhoBar G X μ ν =
      sInf ((fun lam : Measure (X × X) ↦ ∫ z, dist z.1 z.2 ∂lam) '' BinaryJoinings G X X μ ν) := rfl

theorem rhoBar_nonneg (G X : Type*) [Group G] [PseudoMetricSpace X] [MeasurableSpace X]
    [MulAction G X] (μ ν : Measure X) : 0 ≤ rhoBar G X μ ν := by
  rw [rhoBar_def]
  exact Real.sInf_nonneg fun _ ⟨lam, _, hlam⟩ ↦ hlam ▸ integral_nonneg fun _ ↦ dist_nonneg

theorem rhoBar_le_integral_of_mem_binaryJoinings {G X : Type*} [Group G] [PseudoMetricSpace X]
    [MeasurableSpace X] [MulAction G X] {μ ν : Measure X} {lam : Measure (X × X)}
    (hlam : lam ∈ BinaryJoinings G X X μ ν) :
    rhoBar G X μ ν ≤ ∫ z, dist z.1 z.2 ∂lam :=
  csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ integral_nonneg fun _ ↦ dist_nonneg⟩ ⟨lam, hlam, rfl⟩

/-- Symmetry of `rhoBar`. -/
theorem rhoBar_comm (G X : Type*) [Group G] [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [MulAction G X] [MeasurableConstSMul G X]
    (μ ν : Measure X) :
    rhoBar G X μ ν = rhoBar G X ν μ := by
  have hswap_mem : ∀ {α β : Measure X} {lam : Measure (X × X)},
      lam ∈ BinaryJoinings G X X α β → lam.map Prod.swap ∈ BinaryJoinings G X X β α := by
    intro α β lam ⟨hprob, hinv, hfst, hsnd⟩
    have _ : IsProbabilityMeasure lam := hprob
    refine ⟨⟨by rw [Measure.map_apply measurable_swap MeasurableSet.univ, preimage_univ,
      measure_univ]⟩, ⟨fun g s hs ↦ ?_⟩, ?_, ?_⟩
    · have hsmul_meas : Measurable (fun p : X × X ↦ g • p) :=
        (measurable_const_smul g).prodMap (measurable_const_smul g)
      rw [Measure.map_apply measurable_swap hs,
        Measure.map_apply measurable_swap (hs.preimage hsmul_meas)]
      have hpre : Prod.swap ⁻¹' ((g • ·) ⁻¹' s) = (g • ·) ⁻¹' (Prod.swap ⁻¹' s) := by
        ext ⟨a, b⟩; rfl
      rw [hpre]
      exact hinv.measure_preimage_smul g (measurable_swap hs)
    · rw [Measure.map_map measurable_fst measurable_swap]; exact hsnd
    · rw [Measure.map_map measurable_snd measurable_swap]; exact hfst
  have hswap_int : ∀ lam : Measure (X × X),
      ∫ z, dist z.1 z.2 ∂(lam.map Prod.swap) = ∫ z, dist z.1 z.2 ∂lam := fun lam ↦ by
    rw [integral_map measurable_swap.aemeasurable
      (continuous_fst.dist continuous_snd).measurable.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ⟨a, b⟩ ↦ dist_comm b a)
  by_cases hne : (BinaryJoinings G X X μ ν).Nonempty
  · have hne' : (BinaryJoinings G X X ν μ).Nonempty :=
      ⟨hne.choose.map Prod.swap, hswap_mem hne.choose_spec⟩
    refine le_antisymm ?_ ?_
    · refine le_csInf (Set.Nonempty.image _ hne') ?_
      rintro _ ⟨lam, hlam, rfl⟩
      dsimp only
      rw [← hswap_int lam]
      exact rhoBar_le_integral_of_mem_binaryJoinings (hswap_mem hlam)
    · refine le_csInf (Set.Nonempty.image _ hne) ?_
      rintro _ ⟨lam, hlam, rfl⟩
      dsimp only
      rw [← hswap_int lam]
      exact rhoBar_le_integral_of_mem_binaryJoinings (hswap_mem hlam)
  · have hne' : ¬ (BinaryJoinings G X X ν μ).Nonempty := fun ⟨lam, hlam⟩ ↦
      hne ⟨lam.map Prod.swap, hswap_mem hlam⟩
    rw [Set.not_nonempty_iff_eq_empty] at hne hne'
    simp [rhoBar_def, hne, hne']

/-- The **point-to-measure Besicovitch distance**
`D̄_{B,F}(x, ν) = inf {D_{B,F}(x, z) | z ∈ Gen_F(ν)}`. -/
noncomputable def besicovitchMeasureDist {G X : Type*} [Group G] [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X]
    (F : ℕ → Finset G) (x : X) (ν : ProbabilityMeasure X) : ℝ :=
  sInf ((fun z : X ↦ besicovitchDist F x z) '' Gen G X F ν)

theorem besicovitchMeasureDist_def {G X : Type*} [Group G] [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X]
    (F : ℕ → Finset G) (x : X) (ν : ProbabilityMeasure X) :
    besicovitchMeasureDist F x ν =
      sInf ((fun z : X ↦ besicovitchDist F x z) '' Gen G X F ν) := rfl

theorem besicovitchMeasureDist_nonneg {G X : Type*} [Group G] [PseudoMetricSpace X]
    [BoundedSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X]
    (F : ℕ → Finset G) (x : X) (ν : ProbabilityMeasure X) :
    0 ≤ besicovitchMeasureDist F x ν := by
  rw [besicovitchMeasureDist_def]
  exact Real.sInf_nonneg fun _ ⟨z, _, hz⟩ ↦ hz ▸ besicovitchDist_nonneg F x z

theorem besicovitchMeasureDist_le_of_mem_gen {G X : Type*} [Group G] [PseudoMetricSpace X]
    [BoundedSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X]
    {F : ℕ → Finset G} {x z : X} {ν : ProbabilityMeasure X} (hz : z ∈ Gen G X F ν) :
    besicovitchMeasureDist F x ν ≤ besicovitchDist F x z :=
  csInf_le ⟨0, fun _ ⟨w, _, hw⟩ ↦ hw ▸ besicovitchDist_nonneg F x w⟩ ⟨z, hz, rfl⟩

end JoiningsAndCharacteristicClasses

end Papers.arxiv_2510_26572
