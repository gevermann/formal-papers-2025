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

public import PaperLib.Analysis.SeveralComplexVariables.KobayashiMetric
public import PaperLib.Analysis.SeveralComplexVariables.UnitBallAutomorphism
public import PaperLib.Analysis.SeveralComplexVariables.UnitBallMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Basic.ENNReal.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Order.OrderClosed

/-!
# Function Spaces on the Complex Unit Ball (`arXiv:2505.08661`)

This module formalizes Definitions 1.1–1.4 of Hongxin Chen and Xuejun Zhang,
*Composition Operators on $H^{p,q,s}(B_n)$ of $\mathbb{C}^n$* (`arXiv:2505.08661`,
`Composition_Operators.tex`, lines 88–138), together with
extended `ℝ≥0∞`-valued and real-valued norms, `sSup` and Bochner bridges for `H^∞_p(B_n)` and
`A^p_β(B_n)`, and the `s = 0` specializations to `H^p_q(B_n)` and `H^p(B_n)`.

Norm, triangle, and slice properties of `H^{p,q,s}(B_n)` live in
`Papers.arxiv_2505_08661.SpaceNorms`, and Definition 1.5 composition operators live in
`Papers.arxiv_2505_08661.Operators`.

## Main declarations

* Unit ball carriers and holomorphicity predicates:
  `unitBall`, `unitSphere`, `IsHolomorphicOnBall`, `IsHolomorphicSelfMap`.
* Holomorphic growth space $H^\infty_p(B_n)$ (Definition 1.1):
  `holoGrowthENorm`, `holoGrowthNorm`, `MemHoloGrowthSpace`.
* Weighted and classical Hardy spaces $H^p_q(B_n)$ and $H^p(B_n)$ (Definition 1.2):
  `weightedHardySliceENorm`, `weightedHardyENorm`, `weightedHardyNorm`, `MemWeightedHardySpace`,
  `hardyENorm`, `hardyNorm`, `MemHardySpace`.
* Weighted Bergman spaces $A^p_\beta(B_n)$ (Definition 1.3):
  `weightedBergmanENorm`, `weightedBergmanNorm`, `MemWeightedBergmanSpace`.
* General Lebesgue and Hardy type spaces $L^{p,q,s}(B_n)$ and $H^{p,q,s}(B_n)$ (Definition 1.4):
  `lpqsSliceMean`, `lpqsENorm`, `lpqsNorm`, `MeasurableOnBall`, `MemLpqsSpace`, `MemHpqsSpace`,
  and `s = 0` reductions to `weightedHardyNorm` and `hardyNorm`.

## Source correspondence

Corresponds to `Composition_Operators.tex`:
* Ambient unit ball `B_n`, sphere `S_n`, and `H(B_n)` (lines 77–81).
* Definition 1.1 (`H^\infty_p(B_n)`, lines 88–92).
* Definition 1.2 (`H^p_q(B_n)` and `H^p(B_n)`, lines 94–98).
* Definition 1.3 (`A^p_\beta(B_n)`, lines 101–108).
* Definition 1.4 (`L^{p,q,s}(B_n)` and `H^{p,q,s}(B_n)`, lines 116–138).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08661

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### Carriers and holomorphicity predicates -/

section Carriers

/-- The open unit ball `B_n` in `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def unitBall (n : ℕ) : Set (EuclideanSpace ℂ (Fin n)) :=
  Metric.ball 0 1

/-- Defining equality for `unitBall`. -/
theorem unitBall_def (n : ℕ) :
    unitBall n = Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
  rfl

/-- Membership characterization for `unitBall`. -/
@[simp]
theorem mem_unitBall_iff {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ unitBall n ↔ ‖z‖ < 1 := by
  rw [unitBall_def, mem_ball_zero_iff]

/-- The unit sphere `S_n` in `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def unitSphere (n : ℕ) : Set (EuclideanSpace ℂ (Fin n)) :=
  Metric.sphere 0 1

/-- Defining equality for `unitSphere`. -/
theorem unitSphere_def (n : ℕ) :
    unitSphere n = Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
  rfl

/-- Membership characterization for `unitSphere`. -/
@[simp]
theorem mem_unitSphere_iff {n : ℕ} {ξ : EuclideanSpace ℂ (Fin n)} :
    ξ ∈ unitSphere n ↔ ‖ξ‖ = 1 := by
  rw [unitSphere_def, mem_sphere_zero_iff_norm]

/-- Predicate expressing that `h : EuclideanSpace ℂ (Fin n) → ℂ` is holomorphic on `B_n`. -/
def IsHolomorphicOnBall {n : ℕ} (h : EuclideanSpace ℂ (Fin n) → ℂ) : Prop :=
  DifferentiableOn ℂ h (Metric.ball 0 1)

/-- Defining equality for `IsHolomorphicOnBall`. -/
theorem isHolomorphicOnBall_def {n : ℕ} (h : EuclideanSpace ℂ (Fin n) → ℂ) :
    IsHolomorphicOnBall h = DifferentiableOn ℂ h (Metric.ball 0 1) := by
  rfl

/-- Equivalence characterization for `IsHolomorphicOnBall`. -/
@[simp]
theorem isHolomorphicOnBall_iff {n : ℕ} {h : EuclideanSpace ℂ (Fin n) → ℂ} :
    IsHolomorphicOnBall h ↔ DifferentiableOn ℂ h (Metric.ball 0 1) := by
  rfl

/-- Holomorphicity on `B_n` implies continuity on `B_n`. -/
theorem IsHolomorphicOnBall.continuousOn {n : ℕ} {h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hh : IsHolomorphicOnBall h) : ContinuousOn h (Metric.ball 0 1) :=
  DifferentiableOn.continuousOn ((isHolomorphicOnBall_iff).mp hh)

/-- Constant functions are holomorphic on `B_n`. -/
theorem isHolomorphicOnBall_const {n : ℕ} (c : ℂ) :
    IsHolomorphicOnBall (fun _ : EuclideanSpace ℂ (Fin n) ↦ c) :=
  (isHolomorphicOnBall_iff).mpr (differentiableOn_const c)

/-- Predicate expressing that `φ : B_n → B_n` is a holomorphic self-map of `B_n`. -/
def IsHolomorphicSelfMap {n : ℕ}
    (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) : Prop :=
  DifferentiableOn ℂ φ (Metric.ball 0 1) ∧ Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1)

/-- Defining equality for `IsHolomorphicSelfMap`. -/
theorem isHolomorphicSelfMap_def {n : ℕ}
    (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    IsHolomorphicSelfMap φ =
      (DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
        Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1)) := by
  rfl

/-- Equivalence characterization for `IsHolomorphicSelfMap`. -/
@[simp]
theorem isHolomorphicSelfMap_iff {n : ℕ}
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} :
    IsHolomorphicSelfMap φ ↔
      DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
        Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1) := by
  rfl

/-- A holomorphic self-map is holomorphic on `B_n`. -/
theorem IsHolomorphicSelfMap.differentiableOn {n : ℕ}
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hφ : IsHolomorphicSelfMap φ) : DifferentiableOn ℂ φ (Metric.ball 0 1) :=
  ((isHolomorphicSelfMap_iff).mp hφ).1

/-- A holomorphic self-map maps `B_n` into `B_n`. -/
theorem IsHolomorphicSelfMap.mapsTo {n : ℕ}
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hφ : IsHolomorphicSelfMap φ) : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1) :=
  ((isHolomorphicSelfMap_iff).mp hφ).2

/-- A holomorphic self-map is continuous on `B_n`. -/
theorem IsHolomorphicSelfMap.continuousOn {n : ℕ}
    {φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hφ : IsHolomorphicSelfMap φ) : ContinuousOn φ (Metric.ball 0 1) :=
  hφ.differentiableOn.continuousOn

/-- The identity map is a holomorphic self-map of `B_n`. -/
theorem isHolomorphicSelfMap_id (n : ℕ) :
    IsHolomorphicSelfMap (id : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :=
  (isHolomorphicSelfMap_iff).mpr ⟨differentiableOn_id, mapsTo_id _⟩

/-- Composition of two holomorphic self-maps of `B_n` is a holomorphic self-map of `B_n`. -/
theorem IsHolomorphicSelfMap.comp {n : ℕ}
    {ψ φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hψ : IsHolomorphicSelfMap ψ) (hφ : IsHolomorphicSelfMap φ) :
    IsHolomorphicSelfMap (ψ ∘ φ) :=
  (isHolomorphicSelfMap_iff).mpr
    ⟨hψ.differentiableOn.comp hφ.differentiableOn hφ.mapsTo, hψ.mapsTo.comp hφ.mapsTo⟩

/-- Rudin's ball automorphism `Complex.ballAutomorphism a` is a holomorphic self-map of `B_n`
whenever `a ∈ B_n`. -/
theorem isHolomorphicSelfMap_ballAutomorphism {n : ℕ} {a : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ Metric.ball 0 1) : IsHolomorphicSelfMap (Complex.ballAutomorphism a) :=
  (isHolomorphicSelfMap_iff).mpr
    ⟨Complex.differentiableOn_ballAutomorphism ha, Complex.mapsTo_ballAutomorphism ha⟩

end Carriers

/-! ### Definition 1.1: Holomorphic growth spaces `H^∞_p(B_n)` -/

section HoloGrowth

/-- Extended `ℝ≥0∞`-valued norm on the holomorphic growth space `H^∞_p(B_n)`. -/
noncomputable def holoGrowthENorm {n : ℕ} (p : ℝ)
    (h : EuclideanSpace ℂ (Fin n) → ℂ) : ℝ≥0∞ :=
  ⨆ u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
    ENNReal.ofReal ((1 - ‖u‖ ^ 2) ^ p * ‖h u‖)

/-- Defining equality for `holoGrowthENorm`. -/
theorem holoGrowthENorm_def {n : ℕ} (p : ℝ) (h : EuclideanSpace ℂ (Fin n) → ℂ) :
    holoGrowthENorm p h =
      ⨆ u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        ENNReal.ofReal ((1 - ‖u‖ ^ 2) ^ p * ‖h u‖) := by
  rfl

/-- Real-valued norm on the holomorphic growth space `H^∞_p(B_n)`. -/
noncomputable def holoGrowthNorm {n : ℕ} (p : ℝ)
    (h : EuclideanSpace ℂ (Fin n) → ℂ) : ℝ :=
  (holoGrowthENorm p h).toReal

/-- Defining equality for `holoGrowthNorm`. -/
theorem holoGrowthNorm_def {n : ℕ} (p : ℝ) (h : EuclideanSpace ℂ (Fin n) → ℂ) :
    holoGrowthNorm p h = (holoGrowthENorm p h).toReal := by
  rfl

/-- Membership in the holomorphic growth space `H^∞_p(B_n)` (Definition 1.1). -/
def MemHoloGrowthSpace {n : ℕ} (p : ℝ) (h : EuclideanSpace ℂ (Fin n) → ℂ) : Prop :=
  DifferentiableOn ℂ h (Metric.ball 0 1) ∧ holoGrowthENorm p h < ⊤

/-- Defining equality for `MemHoloGrowthSpace`. -/
theorem memHoloGrowthSpace_def {n : ℕ} (p : ℝ) (h : EuclideanSpace ℂ (Fin n) → ℂ) :
    MemHoloGrowthSpace p h =
      (DifferentiableOn ℂ h (Metric.ball 0 1) ∧ holoGrowthENorm p h < ⊤) := by
  rfl

/-- Equivalence characterization for `MemHoloGrowthSpace`. -/
@[simp]
theorem memHoloGrowthSpace_iff {n : ℕ} {p : ℝ} {h : EuclideanSpace ℂ (Fin n) → ℂ} :
    MemHoloGrowthSpace p h ↔
      DifferentiableOn ℂ h (Metric.ball 0 1) ∧ holoGrowthENorm p h < ⊤ := by
  rfl

/-- `holoGrowthNorm` is always nonnegative. -/
theorem holoGrowthNorm_nonneg {n : ℕ} (p : ℝ) (h : EuclideanSpace ℂ (Fin n) → ℂ) :
    0 ≤ holoGrowthNorm p h :=
  ENNReal.toReal_nonneg

private lemma one_sub_norm_sq_pos {n : ℕ} {u : EuclideanSpace ℂ (Fin n)}
    (hu : u ∈ Metric.ball 0 1) : 0 < 1 - ‖u‖ ^ 2 := by
  rw [mem_ball_zero_iff] at hu
  nlinarith [norm_nonneg u]

/-- Pointwise weighted bound `(1 - ‖u‖^2)^p * ‖h u‖ ≤ holoGrowthNorm p h` when the extended norm
is finite. -/
theorem mul_norm_le_holoGrowthNorm {n : ℕ} {p : ℝ} {h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hfin : holoGrowthENorm p h < ⊤) {u : EuclideanSpace ℂ (Fin n)}
    (hu : u ∈ Metric.ball 0 1) :
    (1 - ‖u‖ ^ 2) ^ p * ‖h u‖ ≤ holoGrowthNorm p h := by
  have hle : ENNReal.ofReal ((1 - ‖u‖ ^ 2) ^ p * ‖h u‖) ≤ holoGrowthENorm p h :=
    le_biSup (fun v ↦ ENNReal.ofReal ((1 - ‖v‖ ^ 2) ^ p * ‖h v‖)) hu
  have hnn : 0 ≤ (1 - ‖u‖ ^ 2) ^ p * ‖h u‖ :=
    mul_nonneg (Real.rpow_nonneg (one_sub_norm_sq_pos hu).le p) (norm_nonneg (h u))
  calc (1 - ‖u‖ ^ 2) ^ p * ‖h u‖
      = (ENNReal.ofReal ((1 - ‖u‖ ^ 2) ^ p * ‖h u‖)).toReal :=
          (ENNReal.toReal_ofReal hnn).symm
    _ ≤ (holoGrowthENorm p h).toReal := ENNReal.toReal_mono hfin.ne hle

/-- Pointwise weighted bound for members of `MemHoloGrowthSpace`. -/
theorem MemHoloGrowthSpace.mul_norm_le {n : ℕ} {p : ℝ} {h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hh : MemHoloGrowthSpace p h) {u : EuclideanSpace ℂ (Fin n)}
    (hu : u ∈ Metric.ball 0 1) :
    (1 - ‖u‖ ^ 2) ^ p * ‖h u‖ ≤ holoGrowthNorm p h :=
  mul_norm_le_holoGrowthNorm hh.2 hu

/-- Upper bound on `holoGrowthENorm` from a uniform pointwise bound on `B_n`. -/
theorem holoGrowthENorm_le_of_forall_le {n : ℕ} {p : ℝ} {h : EuclideanSpace ℂ (Fin n) → ℂ}
    {M : ℝ} (hM : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      (1 - ‖u‖ ^ 2) ^ p * ‖h u‖ ≤ M) :
    holoGrowthENorm p h ≤ ENNReal.ofReal M := by
  rw [holoGrowthENorm_def]
  exact iSup₂_le fun u hu ↦ ENNReal.ofReal_le_ofReal (hM u hu)

/-- Upper bound on `holoGrowthNorm` from a uniform nonnegative pointwise bound on `B_n`. -/
theorem holoGrowthNorm_le_of_forall_le {n : ℕ} {p : ℝ} {h : EuclideanSpace ℂ (Fin n) → ℂ}
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      (1 - ‖u‖ ^ 2) ^ p * ‖h u‖ ≤ M) :
    holoGrowthNorm p h ≤ M :=
  ENNReal.toReal_le_of_le_ofReal hM0 (holoGrowthENorm_le_of_forall_le hM)

/-- Bridge between `holoGrowthNorm` and the real supremum `sSup` when the extended norm is finite.
-/
theorem holoGrowthNorm_eq_sSup {n : ℕ} {p : ℝ} {h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hfin : holoGrowthENorm p h < ⊤) :
    holoGrowthNorm p h =
      sSup ((fun u : EuclideanSpace ℂ (Fin n) ↦ (1 - ‖u‖ ^ 2) ^ p * ‖h u‖) ''
        Metric.ball 0 1) := by
  have hne : ((fun u : EuclideanSpace ℂ (Fin n) ↦ (1 - ‖u‖ ^ 2) ^ p * ‖h u‖) ''
      Metric.ball 0 1).Nonempty :=
    ⟨_, ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩⟩
  have hbdd : BddAbove ((fun u : EuclideanSpace ℂ (Fin n) ↦ (1 - ‖u‖ ^ 2) ^ p * ‖h u‖) ''
      Metric.ball 0 1) :=
    ⟨holoGrowthNorm p h, by rintro _ ⟨u, hu, rfl⟩; exact mul_norm_le_holoGrowthNorm hfin hu⟩
  refine le_antisymm ?_ (csSup_le hne ?_)
  · exact holoGrowthNorm_le_of_forall_le
      (Real.sSup_nonneg (by
        rintro _ ⟨u, hu, rfl⟩
        exact mul_nonneg (Real.rpow_nonneg (one_sub_norm_sq_pos hu).le p) (norm_nonneg _)))
      (fun u hu ↦ le_csSup hbdd ⟨u, hu, rfl⟩)
  · rintro _ ⟨u, hu, rfl⟩
    exact mul_norm_le_holoGrowthNorm hfin hu

/-- Every constant function belongs to `H^∞_p(B_n)` for `0 ≤ p`. -/
theorem memHoloGrowthSpace_const {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (c : ℂ) :
    MemHoloGrowthSpace p (fun _ : EuclideanSpace ℂ (Fin n) ↦ c) := by
  refine ⟨differentiableOn_const c, ?_⟩
  refine lt_of_le_of_lt (holoGrowthENorm_le_of_forall_le (M := ‖c‖) fun u hu ↦ ?_)
    ENNReal.ofReal_lt_top
  have h1 : (1 - ‖u‖ ^ 2) ^ p ≤ 1 :=
    Real.rpow_le_one (one_sub_norm_sq_pos hu).le (by nlinarith [sq_nonneg ‖u‖]) hp
  calc (1 - ‖u‖ ^ 2) ^ p * ‖c‖ ≤ 1 * ‖c‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg c)
    _ = ‖c‖ := one_mul _

end HoloGrowth

/-! ### Definition 1.2: Weighted Hardy spaces `H^p_q(B_n)` and Hardy spaces `H^p(B_n)` -/

section WeightedHardyDefs

/-- Extended `ℝ≥0∞`-valued `r`-slice weighted `L^p` mean on `S_n` for `H^p_q(B_n)`. -/
noncomputable def weightedHardySliceENorm {n : ℕ} (p q r : ℝ)
    (h : EuclideanSpace ℂ (Fin n) → ℂ) : ℝ≥0∞ :=
  (ENNReal.ofReal ((1 - r ^ 2) ^ q) *
    ∫⁻ ξ, ENNReal.ofReal (‖h (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p)
      ∂(Complex.unitSphereMeasure n)) ^ (1 / p)

/-- Defining equality for `weightedHardySliceENorm`. -/
theorem weightedHardySliceENorm_def {n : ℕ} (p q r : ℝ)
    (h : EuclideanSpace ℂ (Fin n) → ℂ) :
    weightedHardySliceENorm p q r h =
      (ENNReal.ofReal ((1 - r ^ 2) ^ q) *
        ∫⁻ ξ, ENNReal.ofReal (‖h (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p)
          ∂(Complex.unitSphereMeasure n)) ^ (1 / p) := by
  rfl

/-- Extended `ℝ≥0∞`-valued norm on the weighted Hardy space `H^p_q(B_n)`. -/
noncomputable def weightedHardyENorm {n : ℕ} (p q : ℝ)
    (h : EuclideanSpace ℂ (Fin n) → ℂ) : ℝ≥0∞ :=
  ⨆ r ∈ Set.Ico (0 : ℝ) 1, weightedHardySliceENorm p q r h

/-- Defining equality for `weightedHardyENorm`. -/
theorem weightedHardyENorm_def {n : ℕ} (p q : ℝ) (h : EuclideanSpace ℂ (Fin n) → ℂ) :
    weightedHardyENorm p q h =
      ⨆ r ∈ Set.Ico (0 : ℝ) 1, weightedHardySliceENorm p q r h := by
  rfl

/-- Real-valued norm on the weighted Hardy space `H^p_q(B_n)`. -/
noncomputable def weightedHardyNorm {n : ℕ} (p q : ℝ)
    (h : EuclideanSpace ℂ (Fin n) → ℂ) : ℝ :=
  (weightedHardyENorm p q h).toReal

/-- Defining equality for `weightedHardyNorm`. -/
theorem weightedHardyNorm_def {n : ℕ} (p q : ℝ) (h : EuclideanSpace ℂ (Fin n) → ℂ) :
    weightedHardyNorm p q h = (weightedHardyENorm p q h).toReal := by
  rfl

/-- Membership in the weighted Hardy space `H^p_q(B_n)` (Definition 1.2). -/
def MemWeightedHardySpace {n : ℕ} (p q : ℝ) (h : EuclideanSpace ℂ (Fin n) → ℂ) : Prop :=
  DifferentiableOn ℂ h (Metric.ball 0 1) ∧ weightedHardyENorm p q h < ⊤

/-- Defining equality for `MemWeightedHardySpace`. -/
theorem memWeightedHardySpace_def {n : ℕ} (p q : ℝ) (h : EuclideanSpace ℂ (Fin n) → ℂ) :
    MemWeightedHardySpace p q h =
      (DifferentiableOn ℂ h (Metric.ball 0 1) ∧ weightedHardyENorm p q h < ⊤) := by
  rfl

/-- Equivalence characterization for `MemWeightedHardySpace`. -/
@[simp]
theorem memWeightedHardySpace_iff {n : ℕ} {p q : ℝ} {h : EuclideanSpace ℂ (Fin n) → ℂ} :
    MemWeightedHardySpace p q h ↔
      DifferentiableOn ℂ h (Metric.ball 0 1) ∧ weightedHardyENorm p q h < ⊤ := by
  rfl

/-- Extended `ℝ≥0∞`-valued norm on the classical Hardy space `H^p(B_n)` (`q = 0`). -/
noncomputable def hardyENorm {n : ℕ} (p : ℝ) (h : EuclideanSpace ℂ (Fin n) → ℂ) : ℝ≥0∞ :=
  weightedHardyENorm p 0 h

/-- Defining equality for `hardyENorm`. -/
theorem hardyENorm_def {n : ℕ} (p : ℝ) (h : EuclideanSpace ℂ (Fin n) → ℂ) :
    hardyENorm p h = weightedHardyENorm p 0 h := by
  rfl

/-- Real-valued norm on the classical Hardy space `H^p(B_n)` (`q = 0`). -/
noncomputable def hardyNorm {n : ℕ} (p : ℝ) (h : EuclideanSpace ℂ (Fin n) → ℂ) : ℝ :=
  weightedHardyNorm p 0 h

/-- Defining equality for `hardyNorm`. -/
theorem hardyNorm_def {n : ℕ} (p : ℝ) (h : EuclideanSpace ℂ (Fin n) → ℂ) :
    hardyNorm p h = weightedHardyNorm p 0 h := by
  rfl

/-- Membership in the classical Hardy space `H^p(B_n)` (`q = 0`). -/
def MemHardySpace {n : ℕ} (p : ℝ) (h : EuclideanSpace ℂ (Fin n) → ℂ) : Prop :=
  MemWeightedHardySpace p 0 h

/-- Defining equality for `MemHardySpace`. -/
theorem memHardySpace_def {n : ℕ} (p : ℝ) (h : EuclideanSpace ℂ (Fin n) → ℂ) :
    MemHardySpace p h = MemWeightedHardySpace p 0 h := by
  rfl

/-- Equivalence characterization for `MemHardySpace`. -/
@[simp]
theorem memHardySpace_iff {n : ℕ} {p : ℝ} {h : EuclideanSpace ℂ (Fin n) → ℂ} :
    MemHardySpace p h ↔ DifferentiableOn ℂ h (Metric.ball 0 1) ∧ hardyENorm p h < ⊤ := by
  rfl

/-- `weightedHardyNorm` is always nonnegative. -/
theorem weightedHardyNorm_nonneg {n : ℕ} (p q : ℝ) (h : EuclideanSpace ℂ (Fin n) → ℂ) :
    0 ≤ weightedHardyNorm p q h :=
  ENNReal.toReal_nonneg

/-- `hardyNorm` is always nonnegative. -/
theorem hardyNorm_nonneg {n : ℕ} (p : ℝ) (h : EuclideanSpace ℂ (Fin n) → ℂ) :
    0 ≤ hardyNorm p h :=
  ENNReal.toReal_nonneg

end WeightedHardyDefs

/-! ### Definition 1.3: Weighted Bergman spaces `A^p_β(B_n)` -/

section WeightedBergman

/-- Extended `ℝ≥0∞`-valued norm on the weighted Bergman space `A^p_β(B_n)`. -/
noncomputable def weightedBergmanENorm {n : ℕ} (p β : ℝ)
    (h : EuclideanSpace ℂ (Fin n) → ℂ) : ℝ≥0∞ :=
  (∫⁻ u, ENNReal.ofReal (‖h u‖ ^ p) ∂(Complex.weightedBallVolume n β)) ^ (1 / p)

/-- Defining equality for `weightedBergmanENorm`. -/
theorem weightedBergmanENorm_def {n : ℕ} (p β : ℝ) (h : EuclideanSpace ℂ (Fin n) → ℂ) :
    weightedBergmanENorm p β h =
      (∫⁻ u, ENNReal.ofReal (‖h u‖ ^ p) ∂(Complex.weightedBallVolume n β)) ^ (1 / p) := by
  rfl

/-- Real-valued norm on the weighted Bergman space `A^p_β(B_n)`. -/
noncomputable def weightedBergmanNorm {n : ℕ} (p β : ℝ)
    (h : EuclideanSpace ℂ (Fin n) → ℂ) : ℝ :=
  (weightedBergmanENorm p β h).toReal

/-- Defining equality for `weightedBergmanNorm`. -/
theorem weightedBergmanNorm_def {n : ℕ} (p β : ℝ) (h : EuclideanSpace ℂ (Fin n) → ℂ) :
    weightedBergmanNorm p β h = (weightedBergmanENorm p β h).toReal := by
  rfl

/-- Membership in the weighted Bergman space `A^p_β(B_n)` (Definition 1.3). -/
def MemWeightedBergmanSpace {n : ℕ} (p β : ℝ) (h : EuclideanSpace ℂ (Fin n) → ℂ) : Prop :=
  DifferentiableOn ℂ h (Metric.ball 0 1) ∧ weightedBergmanENorm p β h < ⊤

/-- Defining equality for `MemWeightedBergmanSpace`. -/
theorem memWeightedBergmanSpace_def {n : ℕ} (p β : ℝ) (h : EuclideanSpace ℂ (Fin n) → ℂ) :
    MemWeightedBergmanSpace p β h =
      (DifferentiableOn ℂ h (Metric.ball 0 1) ∧ weightedBergmanENorm p β h < ⊤) := by
  rfl

/-- Equivalence characterization for `MemWeightedBergmanSpace`. -/
@[simp]
theorem memWeightedBergmanSpace_iff {n : ℕ} {p β : ℝ} {h : EuclideanSpace ℂ (Fin n) → ℂ} :
    MemWeightedBergmanSpace p β h ↔
      DifferentiableOn ℂ h (Metric.ball 0 1) ∧ weightedBergmanENorm p β h < ⊤ := by
  rfl

/-- `weightedBergmanNorm` is always nonnegative. -/
theorem weightedBergmanNorm_nonneg {n : ℕ} (p β : ℝ) (h : EuclideanSpace ℂ (Fin n) → ℂ) :
    0 ≤ weightedBergmanNorm p β h :=
  ENNReal.toReal_nonneg

private lemma aestronglyMeasurable_weightedBallVolume_of_continuousOn {n : ℕ} {β : ℝ}
    {F : Type*} [NormedAddCommGroup F] [SecondCountableTopology F]
    {g : EuclideanSpace ℂ (Fin n) → F} (hg : ContinuousOn g (Metric.ball 0 1)) :
    AEStronglyMeasurable g (Complex.weightedBallVolume n β) := by
  have h1 : AEStronglyMeasurable g
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).restrict (Metric.ball 0 1)) :=
    hg.aestronglyMeasurable measurableSet_ball
  have h2 : AEStronglyMeasurable g (Complex.unitBallVolume n) := by
    rw [Complex.unitBallVolume_def]
    exact h1.smul_measure _
  rw [Complex.weightedBallVolume_def]
  exact h2.mono_ac (withDensity_absolutelyContinuous _ _)

/-- Any function in `A^1_β(B_n)` is Bochner integrable with respect to
`Complex.weightedBallVolume n β`. -/
theorem integrable_of_memWeightedBergmanSpace_one {n : ℕ} {β : ℝ}
    {h : EuclideanSpace ℂ (Fin n) → ℂ} (hh : MemWeightedBergmanSpace 1 β h) :
    Integrable h (Complex.weightedBallVolume n β) := by
  refine ⟨aestronglyMeasurable_weightedBallVolume_of_continuousOn hh.1.continuousOn, ?_⟩
  have hlt := hh.2
  rw [weightedBergmanENorm_def, div_one, ENNReal.rpow_one] at hlt
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun u ↦ ?_)) hlt
  rw [← ofReal_norm, Real.rpow_one]

/-- Bochner integral identity for `weightedBergmanNorm` when `h ∈ A^p_β(B_n)` and `0 < p`. -/
theorem weightedBergmanNorm_rpow_eq_integral {n : ℕ} {p β : ℝ} (hp : 0 < p)
    {h : EuclideanSpace ℂ (Fin n) → ℂ} (hh : MemWeightedBergmanSpace p β h) :
    Integrable (fun u ↦ ‖h u‖ ^ p) (Complex.weightedBallVolume n β) ∧
      (weightedBergmanNorm p β h) ^ p =
        ∫ u, ‖h u‖ ^ p ∂(Complex.weightedBallVolume n β) := by
  have hcont : ContinuousOn (fun u ↦ ‖h u‖ ^ p) (Metric.ball 0 1) :=
    hh.1.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le
  have hfin : (∫⁻ u, ENNReal.ofReal (‖h u‖ ^ p) ∂(Complex.weightedBallVolume n β)) < ⊤ := by
    have hlt := hh.2
    rw [weightedBergmanENorm_def] at hlt
    have hrpow : ((∫⁻ u, ENNReal.ofReal (‖h u‖ ^ p)
        ∂(Complex.weightedBallVolume n β)) ^ (1 / p)) ^ p < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg hp.le hlt.ne
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at hrpow
  have hint : Integrable (fun u ↦ ‖h u‖ ^ p) (Complex.weightedBallVolume n β) := by
    refine ⟨aestronglyMeasurable_weightedBallVolume_of_continuousOn hcont, ?_⟩
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun u ↦ ?_)) hfin
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  refine ⟨hint, ?_⟩
  have hnn : 0 ≤ᵐ[Complex.weightedBallVolume n β] fun u ↦ ‖h u‖ ^ p :=
    ae_of_all _ fun u ↦ Real.rpow_nonneg (norm_nonneg (h u)) p
  have heq := ofReal_integral_eq_lintegral_ofReal hint hnn
  have hpow : (weightedBergmanENorm p β h) ^ p =
      ENNReal.ofReal (∫ u, ‖h u‖ ^ p ∂(Complex.weightedBallVolume n β)) := by
    rw [weightedBergmanENorm_def, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
      heq]
  rw [weightedBergmanNorm_def, ENNReal.toReal_rpow, hpow,
    ENNReal.toReal_ofReal (integral_nonneg fun u ↦ Real.rpow_nonneg (norm_nonneg (h u)) p)]

/-- Every constant function belongs to `A^p_β(B_n)` for `0 < p` and `-1 < β`. -/
theorem memWeightedBergmanSpace_const {n : ℕ} {p β : ℝ} (hp : 0 < p) (hβ : -1 < β)
    (c : ℂ) : MemWeightedBergmanSpace p β (fun _ : EuclideanSpace ℂ (Fin n) ↦ c) := by
  refine ⟨differentiableOn_const c, ?_⟩
  rw [weightedBergmanENorm_def, lintegral_const, Complex.weightedBallVolume_apply_univ n hβ,
    mul_one, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg c) p)
      (one_div_pos.mpr hp).le,
    ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]
  exact ENNReal.ofReal_lt_top

end WeightedBergman

/-! ### Definition 1.4: General spaces `L^{p,q,s}(B_n)` and `H^{p,q,s}(B_n)` -/

section GeneralHardySpace

/-- Extended `ℝ≥0∞`-valued slice mean `M_{p,q,s}(r, f)` for `L^{p,q,s}(B_n)`. -/
noncomputable def lpqsSliceMean {n : ℕ} (p q s r : ℝ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) : ℝ≥0∞ :=
  ⨆ a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
    (ENNReal.ofReal ((1 - r ^ 2) ^ q) *
      ∫⁻ ξ, ENNReal.ofReal (‖f (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
        (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s)
        ∂(Complex.unitSphereMeasure n)) ^ (1 / p)

/-- Defining equality for `lpqsSliceMean`. -/
theorem lpqsSliceMean_def {n : ℕ} (p q s r : ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    lpqsSliceMean p q s r f =
      ⨆ a ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        (ENNReal.ofReal ((1 - r ^ 2) ^ q) *
          ∫⁻ ξ, ENNReal.ofReal (‖f (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p *
            (1 - ‖Complex.ballAutomorphism a (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ 2) ^ s)
            ∂(Complex.unitSphereMeasure n)) ^ (1 / p) := by
  rfl

/-- Extended `ℝ≥0∞`-valued norm on `L^{p,q,s}(B_n)` and `H^{p,q,s}(B_n)`. -/
noncomputable def lpqsENorm {n : ℕ} (p q s : ℝ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) : ℝ≥0∞ :=
  ⨆ r ∈ Set.Ico (0 : ℝ) 1, lpqsSliceMean p q s r f

/-- Defining equality for `lpqsENorm`. -/
theorem lpqsENorm_def {n : ℕ} (p q s : ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    lpqsENorm p q s f = ⨆ r ∈ Set.Ico (0 : ℝ) 1, lpqsSliceMean p q s r f := by
  rfl

/-- Real-valued norm / quasi-norm on `L^{p,q,s}(B_n)` and `H^{p,q,s}(B_n)`. -/
noncomputable def lpqsNorm {n : ℕ} (p q s : ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) : ℝ :=
  (lpqsENorm p q s f).toReal

/-- Defining equality for `lpqsNorm`. -/
theorem lpqsNorm_def {n : ℕ} (p q s : ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    lpqsNorm p q s f = (lpqsENorm p q s f).toReal := by
  rfl

/-- Lebesgue measurability on the unit ball `B_n`. -/
def MeasurableOnBall {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ) : Prop :=
  AEStronglyMeasurable f (volume.restrict (Metric.ball 0 1))

/-- Defining equality for `MeasurableOnBall`. -/
theorem measurableOnBall_def {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    MeasurableOnBall f = AEStronglyMeasurable f (volume.restrict (Metric.ball 0 1)) := by
  rfl

/-- Equivalence characterization for `MeasurableOnBall`. -/
@[simp]
theorem measurableOnBall_iff {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ} :
    MeasurableOnBall f ↔ AEStronglyMeasurable f (volume.restrict (Metric.ball 0 1)) := by
  rfl

/-- Membership in the general Lebesgue space `L^{p,q,s}(B_n)` (Definition 1.4). -/
def MemLpqsSpace {n : ℕ} (p q s : ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) : Prop :=
  MeasurableOnBall f ∧ lpqsENorm p q s f < ⊤

/-- Defining equality for `MemLpqsSpace`. -/
theorem memLpqsSpace_def {n : ℕ} (p q s : ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    MemLpqsSpace p q s f = (MeasurableOnBall f ∧ lpqsENorm p q s f < ⊤) := by
  rfl

/-- Equivalence characterization for `MemLpqsSpace`. -/
@[simp]
theorem memLpqsSpace_iff {n : ℕ} {p q s : ℝ} {f : EuclideanSpace ℂ (Fin n) → ℂ} :
    MemLpqsSpace p q s f ↔ MeasurableOnBall f ∧ lpqsENorm p q s f < ⊤ := by
  rfl

/-- Membership in the general Hardy type space `H^{p,q,s}(B_n)` (Definition 1.4). -/
def MemHpqsSpace {n : ℕ} (p q s : ℝ) (h : EuclideanSpace ℂ (Fin n) → ℂ) : Prop :=
  DifferentiableOn ℂ h (Metric.ball 0 1) ∧ lpqsENorm p q s h < ⊤

/-- Defining equality for `MemHpqsSpace`. -/
theorem memHpqsSpace_def {n : ℕ} (p q s : ℝ) (h : EuclideanSpace ℂ (Fin n) → ℂ) :
    MemHpqsSpace p q s h = (DifferentiableOn ℂ h (Metric.ball 0 1) ∧ lpqsENorm p q s h < ⊤) := by
  rfl

/-- Equivalence characterization for `MemHpqsSpace`. -/
@[simp]
theorem memHpqsSpace_iff {n : ℕ} {p q s : ℝ} {h : EuclideanSpace ℂ (Fin n) → ℂ} :
    MemHpqsSpace p q s h ↔ DifferentiableOn ℂ h (Metric.ball 0 1) ∧ lpqsENorm p q s h < ⊤ := by
  rfl

/-- Characterization `H^{p,q,s}(B_n) = L^{p,q,s}(B_n) ∩ H(B_n)`. -/
theorem memHpqsSpace_iff_memLpqsSpace {n : ℕ} {p q s : ℝ}
    {h : EuclideanSpace ℂ (Fin n) → ℂ} :
    MemHpqsSpace p q s h ↔ MemLpqsSpace p q s h ∧ DifferentiableOn ℂ h (Metric.ball 0 1) := by
  rw [memHpqsSpace_iff, memLpqsSpace_iff, measurableOnBall_iff]
  exact ⟨fun hh ↦ ⟨⟨hh.1.continuousOn.aestronglyMeasurable measurableSet_ball, hh.2⟩, hh.1⟩,
    fun hh ↦ ⟨hh.2, hh.1.2⟩⟩

/-- When `s = 0`, `lpqsSliceMean p q 0 r f` reduces to `weightedHardySliceENorm p q r f`. -/
theorem lpqsSliceMean_zero_right {n : ℕ} (p q r : ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    lpqsSliceMean p q 0 r f = weightedHardySliceENorm p q r f := by
  rw [lpqsSliceMean_def, weightedHardySliceENorm_def]
  simp only [Real.rpow_zero, mul_one]
  exact le_antisymm (iSup₂_le fun _ _ ↦ le_rfl)
    (le_biSup (fun _ : EuclideanSpace ℂ (Fin n) ↦
      (ENNReal.ofReal ((1 - r ^ 2) ^ q) *
        ∫⁻ ξ, ENNReal.ofReal (‖f (r • (ξ : EuclideanSpace ℂ (Fin n)))‖ ^ p)
          ∂(Complex.unitSphereMeasure n)) ^ (1 / p)) (Metric.mem_ball_self zero_lt_one))

/-- When `s = 0`, `lpqsENorm p q 0 f` equals `weightedHardyENorm p q f`. -/
theorem lpqsENorm_zero_right_eq_weightedHardyENorm {n : ℕ} (p q : ℝ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    lpqsENorm p q 0 f = weightedHardyENorm p q f := by
  rw [lpqsENorm_def, weightedHardyENorm_def]
  refine iSup_congr fun r ↦ iSup_congr fun _ ↦ lpqsSliceMean_zero_right p q r f

/-- When `s = 0`, `lpqsNorm p q 0 f` equals `weightedHardyNorm p q f`. -/
theorem lpqsNorm_zero_right_eq_weightedHardyNorm {n : ℕ} (p q : ℝ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    lpqsNorm p q 0 f = weightedHardyNorm p q f := by
  rw [lpqsNorm_def, weightedHardyNorm_def, lpqsENorm_zero_right_eq_weightedHardyENorm]

/-- When `q = 0` and `s = 0`, `lpqsENorm p 0 0 f` equals `hardyENorm p f`. -/
theorem lpqsENorm_zero_zero_eq_hardyENorm {n : ℕ} (p : ℝ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    lpqsENorm p 0 0 f = hardyENorm p f :=
  lpqsENorm_zero_right_eq_weightedHardyENorm p 0 f

/-- When `q = 0` and `s = 0`, `lpqsNorm p 0 0 f` equals `hardyNorm p f`. -/
theorem lpqsNorm_zero_zero_eq_hardyNorm {n : ℕ} (p : ℝ)
    (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    lpqsNorm p 0 0 f = hardyNorm p f :=
  lpqsNorm_zero_right_eq_weightedHardyNorm p 0 f

/-- When `q = 0` and `s = 0`, `MemHpqsSpace p 0 0 h` is equivalent to `MemHardySpace p h`. -/
theorem memHpqsSpace_zero_zero_iff_memHardySpace {n : ℕ} {p : ℝ}
    {h : EuclideanSpace ℂ (Fin n) → ℂ} :
    MemHpqsSpace p 0 0 h ↔ MemHardySpace p h := by
  simp [lpqsENorm_zero_zero_eq_hardyENorm]

/-- `lpqsNorm` is always nonnegative. -/
theorem lpqsNorm_nonneg {n : ℕ} (p q s : ℝ) (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    0 ≤ lpqsNorm p q s f :=
  ENNReal.toReal_nonneg

end GeneralHardySpace

end Papers.arxiv_2505_08661
