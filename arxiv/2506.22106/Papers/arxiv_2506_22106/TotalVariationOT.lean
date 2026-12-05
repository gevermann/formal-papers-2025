module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Beiglböck, Markus Zona, "Pinsker's
   inequality for adapted total variation", arXiv:2506.22106, https://arxiv.org/abs/2506.22106.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.MaximalCoupling
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.Probability.Kernel.Defs

import PaperLib.MeasureTheory.Measure.Lattice
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.RadonNikodym

/-!
# Total Variation as Optimal Transport, Kernel Meet, and Diagonal-Cost Transport

This module establishes the optimal transport foundations for adapted total variation from
Beiglböck and Zona (arXiv:2506.22106):

1. The optimal-transport representation of total variation distance with respect to the discrete
   metric `discMetric`, attained by `ProbabilityTheory.dobrushinCoupling`.
2. Explicit measurable constructions for kernels into a countably generated space: the kernel
   lattice meet `meetKernel`, joint measurability of total variation `measurable_etvDist_kernels`
   and `measurable_tvDist_kernels`, and the measurable optimal-diagonal Markov coupling kernel
   `optTVCouplingKernel`.
3. The dynamic-programming transport identity for a diagonal-plus-off-diagonal cost
   `((Set.diagonal X)ᶜ.indicator (fun _ ↦ (2 : ℝ≥0∞)) · ⊔ φ ·)` bounded by `2`, showing both
   the universal coupling lower bound and exact attainment at `ProbabilityTheory.dobrushinCoupling`.

## Main declarations

* `Papers.arxiv_2506_22106.discMetric`,
  `Papers.arxiv_2506_22106.etvDist_eq_two_mul_iInf_isCoupling`,
  `Papers.arxiv_2506_22106.etvDist_eq_two_mul_iInf_lintegral_discMetric`,
  `Papers.arxiv_2506_22106.tvDist_eq_two_mul_iInf_isCoupling`: discrete-metric optimal
  transport characterization of total variation and its attainment.
* `Papers.arxiv_2506_22106.meetKernel`, `Papers.arxiv_2506_22106.meetKernel_apply`,
  `Papers.arxiv_2506_22106.diagMeetKernel`, `Papers.arxiv_2506_22106.diagMeetKernel_apply`,
  `Papers.arxiv_2506_22106.measurable_etvDist_kernels`,
  `Papers.arxiv_2506_22106.measurable_tvDist_kernels`: measurable kernel meet and measurability
  of total variation between finite kernels.
* `Papers.arxiv_2506_22106.optTVCouplingKernel`,
  `Papers.arxiv_2506_22106.optTVCouplingKernel_apply`,
  `Papers.arxiv_2506_22106.isMarkovKernel_optTVCouplingKernel`,
  `Papers.arxiv_2506_22106.isMaximalCoupling_optTVCouplingKernel`: explicit measurable Dobrushin
  coupling kernel without measurable selection axioms.
* `Papers.arxiv_2506_22106.etvDist_add_lintegral_inf_le_of_isCoupling`,
  `Papers.arxiv_2506_22106.lintegral_sup_compl_diagonal_dobrushinCoupling`,
  `Papers.arxiv_2506_22106.iInf_lintegral_sup_compl_diagonal_eq`,
  `Papers.arxiv_2506_22106.iInf_lintegral_sup_two_mul_discMetric_eq`,
  `Papers.arxiv_2506_22106.two_mul_iInf_lintegral_sup_discMetric_eq`: single-step transport
  identity for the inductive decomposition of adapted total variation.

## Source correspondence

`Main.tex`:
* Equation `\label{eq:TVviaOT}`: `discMetric`, `etvDist_eq_two_mul_iInf_isCoupling`,
  `etvDist_eq_two_mul_iInf_lintegral_discMetric`, `tvDist_eq_two_mul_iInf_isCoupling`.
* Section 2 (Proofs, `\label{le:ATVsimple}` and conditional Dobrushin coupling step):
  `meetKernel`, `measurable_etvDist_kernels`, `optTVCouplingKernel`,
  `iInf_lintegral_sup_compl_diagonal_eq`, `two_mul_iInf_lintegral_sup_discMetric_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2506_22106

/-! ### 1. Discrete Metric and Optimal-Transport Representation of Total Variation -/

section DiscreteMetricOT

/-- The extended nonnegative **discrete metric** on `X`, taking value `0` on the diagonal and `1`
off the diagonal, defined without a `DecidableEq X` typeclass parameter. -/
def discMetric {X : Type*} (x y : X) : ℝ≥0∞ :=
  (diagonal X)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)

/-- Definitional unfolding of `discMetric`. -/
theorem discMetric_def {X : Type*} (x y : X) :
    discMetric x y = (diagonal X)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) := by
  rfl

/-- The discrete metric vanishes on identical points. -/
@[simp, grind =]
theorem discMetric_self {X : Type*} (x : X) : discMetric x x = 0 := by
  rw [discMetric_def, indicator_of_notMem (by simp)]

/-- The discrete metric equals `1` on distinct points. -/
theorem discMetric_of_ne {X : Type*} {x y : X} (h : x ≠ y) : discMetric x y = 1 := by
  rw [discMetric_def, indicator_of_mem (by simpa [mem_diagonal_iff])]

/-- Symmetry of the discrete metric. -/
theorem discMetric_comm {X : Type*} (x y : X) : discMetric x y = discMetric y x := by
  by_cases h : x = y
  · subst h; rfl
  · rw [discMetric_of_ne h, discMetric_of_ne (Ne.symm h)]

/-- The discrete metric is uniformly bounded by `1`. -/
theorem discMetric_le_one {X : Type*} (x y : X) : discMetric x y ≤ 1 :=
  indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)

/-- Characterization of when the discrete metric vanishes. -/
@[simp]
theorem discMetric_eq_zero_iff {X : Type*} {x y : X} : discMetric x y = 0 ↔ x = y := by
  by_cases h : x = y
  · simp [h]
  · simp [discMetric_of_ne h, h]

/-- Characterization of when the discrete metric equals `1`. -/
@[simp]
theorem discMetric_eq_one_iff {X : Type*} {x y : X} : discMetric x y = 1 ↔ x ≠ y := by
  by_cases h : x = y
  · simp [h]
  · simp [discMetric_of_ne h, h]

/-- Scaling the discrete metric by `2` gives the indicator of the off-diagonal set with value
`2`. -/
theorem two_mul_discMetric_eq_indicator {X : Type*} (p : X × X) :
    2 * discMetric p.1 p.2 = (diagonal X)ᶜ.indicator (fun _ ↦ (2 : ℝ≥0∞)) p := by
  by_cases h : p.1 = p.2
  · have hp : p ∉ (diagonal X)ᶜ := by simp [mem_diagonal_iff, h]
    rw [h, discMetric_self, mul_zero, indicator_of_notMem hp]
  · have hp : p ∈ (diagonal X)ᶜ := by simp [mem_diagonal_iff, h]
    rw [discMetric_of_ne h, mul_one, indicator_of_mem hp]

/-- Joint measurability of `discMetric` on a measurable space with measurable diagonal. -/
@[fun_prop]
theorem measurable_discMetric {X : Type*} [MeasurableSpace X] [MeasurableEq X] :
    Measurable fun p : X × X ↦ discMetric p.1 p.2 := by
  change Measurable ((diagonal X)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)))
  exact measurable_const.indicator measurableSet_diagonal.compl

/-- Integrating `discMetric` against any measure on `X × X` yields its off-diagonal mass. -/
@[simp]
theorem lintegral_discMetric {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    (π : Measure (X × X)) :
    ∫⁻ p, discMetric p.1 p.2 ∂π = π (diagonal X)ᶜ := by
  change ∫⁻ p, (diagonal X)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂π = π (diagonal X)ᶜ
  rw [lintegral_indicator measurableSet_diagonal.compl, setLIntegral_const, one_mul]

section OTCharacterization

variable {X : Type*} [MeasurableSpace X] [MeasurableEq X]

/-- Any coupling `π` of a finite measure `μ` and a measure `ν` bounds `etvDist μ ν` from above
by `2 * ∫⁻ p, discMetric p.1 p.2 ∂π`. -/
theorem etvDist_le_two_mul_lintegral_discMetric {μ ν : Measure X} [IsFiniteMeasure μ]
    {π : Measure (X × X)} (hπ : IsCoupling π μ ν) :
    etvDist μ ν ≤ 2 * ∫⁻ p, discMetric p.1 p.2 ∂π := by
  rw [lintegral_discMetric]
  exact etvDist_le_two_mul_measure_compl_diagonal hπ

/-- Dobrushin's maximal coupling attains `2 * ∫⁻ p, discMetric p.1 p.2 ∂π = etvDist μ ν`. -/
theorem two_mul_lintegral_discMetric_dobrushinCoupling {μ ν : Measure X} [IsFiniteMeasure μ]
    (h : μ univ = ν univ) :
    2 * ∫⁻ p, discMetric p.1 p.2 ∂(dobrushinCoupling μ ν) = etvDist μ ν := by
  rw [lintegral_discMetric]
  exact two_mul_dobrushinCoupling_compl_diagonal h

/-- **OT representation of total variation** for finite measures of equal total mass:
`etvDist μ ν = 2 * ⨅ (π : Measure (X × X)) (_ : IsCoupling π μ ν), π (diagonal X)ᶜ`. -/
theorem etvDist_eq_two_mul_iInf_isCoupling_of_univ_eq {μ ν : Measure X} [IsFiniteMeasure μ]
    (h : μ univ = ν univ) :
    etvDist μ ν =
      2 * ⨅ (π : Measure (X × X)) (_ : IsCoupling π μ ν), π (diagonal X)ᶜ := by
  have hiInf :
      (⨅ (π : Measure (X × X)) (_ : IsCoupling π μ ν), π (diagonal X)ᶜ) =
        dobrushinCoupling μ ν (diagonal X)ᶜ := by
    refine le_antisymm
      (iInf_le_of_le (dobrushinCoupling μ ν)
        (iInf_le_of_le (isCoupling_dobrushinCoupling h) le_rfl))
      (le_iInf₂ fun π hπ ↦ ?_)
    rw [← ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top,
      two_mul_dobrushinCoupling_compl_diagonal h]
    exact etvDist_le_two_mul_measure_compl_diagonal hπ
  rw [hiInf, two_mul_dobrushinCoupling_compl_diagonal h]

/-- **OT representation of total variation** for probability measures:
`etvDist μ ν = 2 * ⨅ (π : Measure (X × X)) (_ : IsCoupling π μ ν), π (diagonal X)ᶜ`. -/
theorem etvDist_eq_two_mul_iInf_isCoupling (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    etvDist μ ν =
      2 * ⨅ (π : Measure (X × X)) (_ : IsCoupling π μ ν), π (diagonal X)ᶜ :=
  etvDist_eq_two_mul_iInf_isCoupling_of_univ_eq (by simp)

/-- **OT integral representation of total variation** (`discMetric` form):
`etvDist μ ν = 2 * ⨅ (π : Measure (X × X)) (_ : IsCoupling π μ ν), ∫⁻ p, discMetric p.1 p.2 ∂π`. -/
theorem etvDist_eq_two_mul_iInf_lintegral_discMetric (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    etvDist μ ν =
      2 * ⨅ (π : Measure (X × X)) (_ : IsCoupling π μ ν), ∫⁻ p, discMetric p.1 p.2 ∂π := by
  simp_rw [lintegral_discMetric]
  exact etvDist_eq_two_mul_iInf_isCoupling μ ν

/-- **OT integral representation of total variation** (`Set.indicator` form):
`etvDist μ ν` equals
`2 * ⨅ (π : Measure (X × X)) (_ : IsCoupling π μ ν), ∫⁻ p, (diagonal X)ᶜ.indicator 1 p ∂π`. -/
theorem etvDist_eq_two_mul_iInf_lintegral_compl_diagonal (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    etvDist μ ν =
      2 * ⨅ (π : Measure (X × X)) (_ : IsCoupling π μ ν),
        ∫⁻ p, (diagonal X)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂π := by
  exact etvDist_eq_two_mul_iInf_lintegral_discMetric μ ν

/-- Dobrushin's maximal coupling attains the minimum off-diagonal mass among all `IsCoupling`
plans. -/
theorem isLeast_dobrushinCoupling_compl_diagonal (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsLeast
      (Set.range fun π : {π : Measure (X × X) // IsCoupling π μ ν} ↦ π.1 (diagonal X)ᶜ)
      (dobrushinCoupling μ ν (diagonal X)ᶜ) := by
  refine ⟨⟨⟨dobrushinCoupling μ ν, isCoupling_dobrushinCoupling (by simp)⟩, rfl⟩, ?_⟩
  rintro _ ⟨⟨π, hπ⟩, rfl⟩
  rw [← ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top,
    two_mul_dobrushinCoupling_compl_diagonal (by simp)]
  exact etvDist_le_two_mul_measure_compl_diagonal hπ

/-- **Real-valued OT representation of total variation** for probability measures, indexed over the
subtype of couplings `{π : Measure (X × X) // IsCoupling π μ ν}`. -/
theorem tvDist_eq_two_mul_iInf_isCoupling (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist μ ν =
      2 * ⨅ π : {π : Measure (X × X) // IsCoupling π μ ν}, π.1.real (diagonal X)ᶜ := by
  have hleast :
      IsLeast
        (Set.range fun π : {π : Measure (X × X) // IsCoupling π μ ν} ↦ π.1.real (diagonal X)ᶜ)
        ((dobrushinCoupling μ ν).real (diagonal X)ᶜ) := by
    refine ⟨⟨⟨dobrushinCoupling μ ν, isCoupling_dobrushinCoupling (by simp)⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨π, hπ⟩, rfl⟩
    have hle := tvDist_le_two_mul_measureReal_compl_diagonal hπ
    have heq := two_mul_dobrushinCoupling_real_compl_diagonal (by simp : μ univ = ν univ)
    linarith
  have hiInf :
      (⨅ π : {π : Measure (X × X) // IsCoupling π μ ν}, π.1.real (diagonal X)ᶜ) =
        (dobrushinCoupling μ ν).real (diagonal X)ᶜ := by
    change sInf
      (Set.range fun π : {π : Measure (X × X) // IsCoupling π μ ν} ↦ π.1.real (diagonal X)ᶜ) = _
    exact le_antisymm (csInf_le ⟨_, hleast.2⟩ hleast.1) (le_csInf ⟨_, hleast.1⟩ hleast.2)
  rw [hiInf, two_mul_dobrushinCoupling_real_compl_diagonal (by simp)]

end OTCharacterization

end DiscreteMetricOT

/-! ### 2. Kernel Meet, TV Measurability, and Measurable Dobrushin Coupling Kernel -/

section KernelMeetAndCoupling

variable {α β Z : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Z]

private noncomputable def kernelLeft (κ₁ : Kernel α Z) : Kernel (α × β) Z :=
  Kernel.prodMkRight β κ₁

private noncomputable def kernelRight (κ₂ : Kernel β Z) : Kernel (α × β) Z :=
  Kernel.prodMkLeft α κ₂

private noncomputable def kernelRef (κ₁ : Kernel α Z) (κ₂ : Kernel β Z) : Kernel (α × β) Z :=
  kernelLeft κ₁ + kernelRight κ₂

private instance instIsFiniteKernelLeft (κ₁ : Kernel α Z) [IsFiniteKernel κ₁] :
    IsFiniteKernel (kernelLeft (β := β) κ₁) :=
  show IsFiniteKernel (Kernel.prodMkRight β κ₁) from inferInstance

private instance instIsFiniteKernelRight (κ₂ : Kernel β Z) [IsFiniteKernel κ₂] :
    IsFiniteKernel (kernelRight (α := α) κ₂) :=
  show IsFiniteKernel (Kernel.prodMkLeft α κ₂) from inferInstance

private instance instIsFiniteKernelRef (κ₁ : Kernel α Z) (κ₂ : Kernel β Z)
    [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] :
    IsFiniteKernel (kernelRef κ₁ κ₂) :=
  show IsFiniteKernel (kernelLeft κ₁ + kernelRight κ₂) from inferInstance

variable [MeasurableSpace.CountablyGenerated Z]

private lemma measurable_densLeft (κ₁ : Kernel α Z) (κ₂ : Kernel β Z) :
    Measurable fun p : (α × β) × Z ↦
      Kernel.rnDeriv (kernelLeft (β := β) κ₁) (kernelRef κ₁ κ₂) p.1 p.2 :=
  Kernel.measurable_rnDeriv _ _

private lemma measurable_densRight (κ₁ : Kernel α Z) (κ₂ : Kernel β Z) :
    Measurable fun p : (α × β) × Z ↦
      Kernel.rnDeriv (kernelRight (α := α) κ₂) (kernelRef κ₁ κ₂) p.1 p.2 :=
  Kernel.measurable_rnDeriv _ _

private lemma withDensity_densLeft (κ₁ : Kernel α Z) (κ₂ : Kernel β Z)
    [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] (w : α × β) :
    ((kernelRef κ₁ κ₂) w).withDensity
        (Kernel.rnDeriv (kernelLeft (β := β) κ₁) (kernelRef κ₁ κ₂) w) =
      κ₁ w.1 := by
  have h_ac : kernelLeft (β := β) κ₁ w ≪ kernelRef κ₁ κ₂ w :=
    Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hwd := Kernel.withDensity_rnDeriv_eq (κ := kernelLeft (β := β) κ₁)
    (η := kernelRef κ₁ κ₂) h_ac
  rw [Kernel.withDensity_apply _ (measurable_densLeft κ₁ κ₂)] at hwd
  simpa [kernelLeft] using hwd

private lemma withDensity_densRight (κ₁ : Kernel α Z) (κ₂ : Kernel β Z)
    [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] (w : α × β) :
    ((kernelRef κ₁ κ₂) w).withDensity
        (Kernel.rnDeriv (kernelRight (α := α) κ₂) (kernelRef κ₁ κ₂) w) =
      κ₂ w.2 := by
  have h_ac : kernelRight (α := α) κ₂ w ≪ kernelRef κ₁ κ₂ w :=
    Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hwd := Kernel.withDensity_rnDeriv_eq (κ := kernelRight (α := α) κ₂)
    (η := kernelRef κ₁ κ₂) h_ac
  rw [Kernel.withDensity_apply _ (measurable_densRight κ₁ κ₂)] at hwd
  simpa [kernelRight] using hwd

/-- The **measurable kernel lattice meet** of two finite kernels `κ₁ : Kernel α Z` and
`κ₂ : Kernel β Z` into a countably generated space `Z`, evaluating at `w = (x, y)` to the
measure meet `κ₁ x ⊓ κ₂ y`. -/
def meetKernel (κ₁ : Kernel α Z) (κ₂ : Kernel β Z) [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] :
    Kernel (α × β) Z :=
  Kernel.withDensity (kernelRef κ₁ κ₂) fun w z ↦
    min (Kernel.rnDeriv (kernelLeft (β := β) κ₁) (kernelRef κ₁ κ₂) w z)
      (Kernel.rnDeriv (kernelRight (α := α) κ₂) (kernelRef κ₁ κ₂) w z)

private lemma measurable_min_dens (κ₁ : Kernel α Z) (κ₂ : Kernel β Z) :
    Measurable (Function.uncurry fun w z ↦
      min (Kernel.rnDeriv (kernelLeft (β := β) κ₁) (kernelRef κ₁ κ₂) w z)
        (Kernel.rnDeriv (kernelRight (α := α) κ₂) (kernelRef κ₁ κ₂) w z)) :=
  (measurable_densLeft κ₁ κ₂).min (measurable_densRight κ₁ κ₂)

/-- Pointwise evaluation of `meetKernel`: `meetKernel κ₁ κ₂ w = κ₁ w.1 ⊓ κ₂ w.2`. -/
@[simp]
theorem meetKernel_apply (κ₁ : Kernel α Z) (κ₂ : Kernel β Z)
    [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] (w : α × β) :
    meetKernel κ₁ κ₂ w = κ₁ w.1 ⊓ κ₂ w.2 := by
  rw [meetKernel, Kernel.withDensity_apply _ (measurable_min_dens κ₁ κ₂)]
  have hf := Kernel.measurable_rnDeriv_right (kernelLeft (β := β) κ₁) (kernelRef κ₁ κ₂) w
  have hg := Kernel.measurable_rnDeriv_right (kernelRight (α := α) κ₂) (kernelRef κ₁ κ₂) w
  change (kernelRef κ₁ κ₂ w).withDensity
      ((Kernel.rnDeriv (kernelLeft (β := β) κ₁) (kernelRef κ₁ κ₂) w) ⊓
        (Kernel.rnDeriv (kernelRight (α := α) κ₂) (kernelRef κ₁ κ₂) w)) =
    κ₁ w.1 ⊓ κ₂ w.2
  rw [← Measure.withDensity_inf (kernelRef κ₁ κ₂ w) hf hg,
    withDensity_densLeft κ₁ κ₂ w, withDensity_densRight κ₁ κ₂ w]

/-- `meetKernel κ₁ κ₂ w` is dominated by `κ₁ w.1`. -/
theorem meetKernel_le_left (κ₁ : Kernel α Z) (κ₂ : Kernel β Z)
    [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] (w : α × β) :
    meetKernel κ₁ κ₂ w ≤ κ₁ w.1 := by
  rw [meetKernel_apply]
  exact inf_le_left

/-- `meetKernel κ₁ κ₂ w` is dominated by `κ₂ w.2`. -/
theorem meetKernel_le_right (κ₁ : Kernel α Z) (κ₂ : Kernel β Z)
    [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] (w : α × β) :
    meetKernel κ₁ κ₂ w ≤ κ₂ w.2 := by
  rw [meetKernel_apply]
  exact inf_le_right

/-- `meetKernel κ₁ κ₂` is a finite kernel whenever `κ₁` and `κ₂` are finite kernels. -/
instance isFiniteKernel_meetKernel (κ₁ : Kernel α Z) (κ₂ : Kernel β Z)
    [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] :
    IsFiniteKernel (meetKernel κ₁ κ₂) :=
  isFiniteKernel_of_le (ν := kernelLeft (β := β) κ₁) (fun w ↦ meetKernel_le_left κ₁ κ₂ w)

/-- The **diagonal measurable kernel lattice meet** of two finite kernels `κ₁ κ₂ : Kernel α Z`
on a common domain into a countably generated space `Z`, evaluating at `x` to `κ₁ x ⊓ κ₂ x`. -/
def diagMeetKernel (κ₁ κ₂ : Kernel α Z) [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] :
    Kernel α Z :=
  (meetKernel κ₁ κ₂).comap (fun x ↦ (x, x)) (measurable_id.prodMk measurable_id)

/-- Pointwise evaluation of `diagMeetKernel`: `diagMeetKernel κ₁ κ₂ x = κ₁ x ⊓ κ₂ x`. -/
@[simp]
theorem diagMeetKernel_apply (κ₁ κ₂ : Kernel α Z) [IsFiniteKernel κ₁] [IsFiniteKernel κ₂]
    (x : α) :
    diagMeetKernel κ₁ κ₂ x = κ₁ x ⊓ κ₂ x := by
  rw [diagMeetKernel, Kernel.comap_apply, meetKernel_apply]

/-- `diagMeetKernel κ₁ κ₂` is a finite kernel whenever `κ₁` and `κ₂` are finite kernels. -/
instance isFiniteKernel_diagMeetKernel (κ₁ κ₂ : Kernel α Z)
    [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] :
    IsFiniteKernel (diagMeetKernel κ₁ κ₂) := by
  rw [diagMeetKernel]
  infer_instance

/-- Measurability of the total overlap `(κ₁ w.1 ⊓ κ₂ w.2) Set.univ` for finite kernels into a
countably generated space. -/
theorem measurable_inf_univ_kernels (κ₁ : Kernel α Z) (κ₂ : Kernel β Z)
    [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] :
    Measurable fun w : α × β ↦ (κ₁ w.1 ⊓ κ₂ w.2) univ := by
  simpa only [meetKernel_apply] using (meetKernel κ₁ κ₂).measurable_coe MeasurableSet.univ

/-- Joint measurability of `w ↦ etvDist (κ₁ w.1) (κ₂ w.2)` for finite kernels into a countably
generated space. -/
@[fun_prop]
theorem measurable_etvDist_kernels (κ₁ : Kernel α Z) (κ₂ : Kernel β Z)
    [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] :
    Measurable fun w : α × β ↦ etvDist (κ₁ w.1) (κ₂ w.2) := by
  have heq : (fun w : α × β ↦ etvDist (κ₁ w.1) (κ₂ w.2)) =
      fun w ↦ (κ₁ w.1 univ - meetKernel κ₁ κ₂ w univ) +
        (κ₂ w.2 univ - meetKernel κ₁ κ₂ w univ) := by
    ext1 w
    have : IsFiniteMeasure (κ₁ w.1 ⊓ κ₂ w.2) := isFiniteMeasure_of_le (κ₁ w.1) inf_le_left
    rw [etvDist_eq_sub_inf_univ_add, Measure.sub_apply .univ inf_le_left,
      Measure.sub_apply .univ inf_le_right, meetKernel_apply]
  rw [heq]
  have hm₁ : Measurable fun w : α × β ↦ κ₁ w.1 univ :=
    (κ₁.measurable_coe MeasurableSet.univ).comp measurable_fst
  have hm₂ : Measurable fun w : α × β ↦ κ₂ w.2 univ :=
    (κ₂.measurable_coe MeasurableSet.univ).comp measurable_snd
  have hminf : Measurable fun w : α × β ↦ meetKernel κ₁ κ₂ w univ :=
    (meetKernel κ₁ κ₂).measurable_coe MeasurableSet.univ
  exact (hm₁.sub hminf).add (hm₂.sub hminf)

/-- Joint measurability of `w ↦ tvDist (κ₁ w.1) (κ₂ w.2)` for finite kernels into a countably
generated space. -/
@[fun_prop]
theorem measurable_tvDist_kernels (κ₁ : Kernel α Z) (κ₂ : Kernel β Z)
    [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] :
    Measurable fun w : α × β ↦ tvDist (κ₁ w.1) (κ₂ w.2) :=
  (measurable_etvDist_kernels κ₁ κ₂).ennreal_toReal

/-- Diagonal measurability of `x ↦ etvDist (κ₁ x) (κ₂ x)` for finite kernels with a common domain
into a countably generated space. -/
@[fun_prop]
theorem measurable_etvDist_kernels_diag (κ₁ κ₂ : Kernel α Z)
    [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] :
    Measurable fun x : α ↦ etvDist (κ₁ x) (κ₂ x) :=
  (measurable_etvDist_kernels κ₁ κ₂).comp (measurable_id.prodMk measurable_id)

private noncomputable def remLeftKernel (κ₁ : Kernel α Z) (κ₂ : Kernel β Z)
    [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] : Kernel (α × β) Z :=
  Kernel.withDensity (kernelRef κ₁ κ₂) fun w z ↦
    Kernel.rnDeriv (kernelLeft (β := β) κ₁) (kernelRef κ₁ κ₂) w z -
      min (Kernel.rnDeriv (kernelLeft (β := β) κ₁) (kernelRef κ₁ κ₂) w z)
        (Kernel.rnDeriv (kernelRight (α := α) κ₂) (kernelRef κ₁ κ₂) w z)

private noncomputable def remRightKernel (κ₁ : Kernel α Z) (κ₂ : Kernel β Z)
    [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] : Kernel (α × β) Z :=
  Kernel.withDensity (kernelRef κ₁ κ₂) fun w z ↦
    Kernel.rnDeriv (kernelRight (α := α) κ₂) (kernelRef κ₁ κ₂) w z -
      min (Kernel.rnDeriv (kernelLeft (β := β) κ₁) (kernelRef κ₁ κ₂) w z)
        (Kernel.rnDeriv (kernelRight (α := α) κ₂) (kernelRef κ₁ κ₂) w z)

private lemma remLeftKernel_apply (κ₁ : Kernel α Z) (κ₂ : Kernel β Z)
    [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] (w : α × β) :
    remLeftKernel κ₁ κ₂ w = κ₁ w.1 - (κ₁ w.1 ⊓ κ₂ w.2) := by
  have hsub := Kernel.withDensity_sub_add_cancel
    (κ := kernelRef κ₁ κ₂)
    (f := Kernel.rnDeriv (kernelLeft (β := β) κ₁) (kernelRef κ₁ κ₂))
    (g := fun w z ↦
      min (Kernel.rnDeriv (kernelLeft (β := β) κ₁) (kernelRef κ₁ κ₂) w z)
        (Kernel.rnDeriv (kernelRight (α := α) κ₂) (kernelRef κ₁ κ₂) w z))
    (measurable_densLeft κ₁ κ₂) (measurable_min_dens κ₁ κ₂)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ min_le_left _ _)
  have hwd : remLeftKernel κ₁ κ₂ + meetKernel κ₁ κ₂ =
      Kernel.withDensity (kernelRef κ₁ κ₂)
        (Kernel.rnDeriv (kernelLeft (β := β) κ₁) (kernelRef κ₁ κ₂)) :=
    hsub
  have hw := congrArg (fun κ : Kernel (α × β) Z ↦ κ w) hwd
  simp only [_root_.add_apply, meetKernel_apply] at hw
  rw [Kernel.withDensity_apply _ (measurable_densLeft κ₁ κ₂),
    withDensity_densLeft κ₁ κ₂ w] at hw
  have hfin : IsFiniteMeasure (κ₁ w.1 ⊓ κ₂ w.2) := isFiniteMeasure_of_le (κ₁ w.1) inf_le_left
  calc remLeftKernel κ₁ κ₂ w
      = remLeftKernel κ₁ κ₂ w + (κ₁ w.1 ⊓ κ₂ w.2) - (κ₁ w.1 ⊓ κ₂ w.2) :=
        Measure.add_sub_cancel.symm
    _ = κ₁ w.1 - (κ₁ w.1 ⊓ κ₂ w.2) := by rw [hw]

private lemma remRightKernel_apply (κ₁ : Kernel α Z) (κ₂ : Kernel β Z)
    [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] (w : α × β) :
    remRightKernel κ₁ κ₂ w = κ₂ w.2 - (κ₁ w.1 ⊓ κ₂ w.2) := by
  have hsub := Kernel.withDensity_sub_add_cancel
    (κ := kernelRef κ₁ κ₂)
    (f := Kernel.rnDeriv (kernelRight (α := α) κ₂) (kernelRef κ₁ κ₂))
    (g := fun w z ↦
      min (Kernel.rnDeriv (kernelLeft (β := β) κ₁) (kernelRef κ₁ κ₂) w z)
        (Kernel.rnDeriv (kernelRight (α := α) κ₂) (kernelRef κ₁ κ₂) w z))
    (measurable_densRight κ₁ κ₂) (measurable_min_dens κ₁ κ₂)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ min_le_right _ _)
  have hwd : remRightKernel κ₁ κ₂ + meetKernel κ₁ κ₂ =
      Kernel.withDensity (kernelRef κ₁ κ₂)
        (Kernel.rnDeriv (kernelRight (α := α) κ₂) (kernelRef κ₁ κ₂)) :=
    hsub
  have hw := congrArg (fun κ : Kernel (α × β) Z ↦ κ w) hwd
  simp only [_root_.add_apply, meetKernel_apply] at hw
  rw [Kernel.withDensity_apply _ (measurable_densRight κ₁ κ₂),
    withDensity_densRight κ₁ κ₂ w] at hw
  have hfin : IsFiniteMeasure (κ₁ w.1 ⊓ κ₂ w.2) := isFiniteMeasure_of_le (κ₁ w.1) inf_le_left
  calc remRightKernel κ₁ κ₂ w
      = remRightKernel κ₁ κ₂ w + (κ₁ w.1 ⊓ κ₂ w.2) - (κ₁ w.1 ⊓ κ₂ w.2) :=
        Measure.add_sub_cancel.symm
    _ = κ₂ w.2 - (κ₁ w.1 ⊓ κ₂ w.2) := by rw [hw]

private instance isFiniteKernel_remLeftKernel (κ₁ : Kernel α Z) (κ₂ : Kernel β Z)
    [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] :
    IsFiniteKernel (remLeftKernel κ₁ κ₂) :=
  isFiniteKernel_of_le (ν := kernelLeft (β := β) κ₁) fun w ↦ by
    rw [remLeftKernel_apply]
    exact Measure.sub_le

private instance isFiniteKernel_remRightKernel (κ₁ : Kernel α Z) (κ₂ : Kernel β Z)
    [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] :
    IsFiniteKernel (remRightKernel κ₁ κ₂) :=
  isFiniteKernel_of_le (ν := kernelRight (α := α) κ₂) fun w ↦ by
    rw [remRightKernel_apply]
    exact Measure.sub_le

/-- Explicit **measurable Dobrushin optimal-TV coupling kernel** of two finite kernels `κ₁` and
`κ₂` into a countably generated measurable space `Z`: it evaluates at `(x, y)` to
`ProbabilityTheory.dobrushinCoupling (κ₁ x) (κ₂ y)` without requiring any measurable selection
theorem. -/
def optTVCouplingKernel (κ₁ : Kernel α Z) (κ₂ : Kernel β Z)
    [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] : Kernel (α × β) (Z × Z) :=
  (meetKernel κ₁ κ₂).map (fun z ↦ (z, z)) +
    Kernel.withDensity (remLeftKernel κ₁ κ₂ ×ₖ remRightKernel κ₁ κ₂)
      (fun w _ ↦ (remLeftKernel κ₁ κ₂ w univ)⁻¹)

/-- `optTVCouplingKernel κ₁ κ₂` evaluates pointwise at `(x, y)` to
`dobrushinCoupling (κ₁ x) (κ₂ y)`. -/
@[simp]
theorem optTVCouplingKernel_apply (κ₁ : Kernel α Z) (κ₂ : Kernel β Z)
    [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] (w : α × β) :
    optTVCouplingKernel κ₁ κ₂ w = dobrushinCoupling (κ₁ w.1) (κ₂ w.2) := by
  have hdiag_meas : Measurable (fun z : Z ↦ (z, z)) := measurable_id.prodMk measurable_id
  have hinv_meas :
      Measurable (Function.uncurry fun w (_ : Z × Z) ↦ (remLeftKernel κ₁ κ₂ w univ)⁻¹) :=
    ((remLeftKernel κ₁ κ₂).measurable_coe MeasurableSet.univ).comp measurable_fst |>.inv
  rw [optTVCouplingKernel, _root_.add_apply, Kernel.map_apply _ hdiag_meas,
    meetKernel_apply, Kernel.withDensity_apply _ hinv_meas, Kernel.prod_apply,
    remLeftKernel_apply, remRightKernel_apply, withDensity_const]
  rw [dobrushinCoupling_def, (κ₁ w.1 ⊓ κ₂ w.2).measurePreserving_diagonal.map_eq]

/-- `optTVCouplingKernel κ₁ κ₂` is a finite kernel whenever `κ₁` and `κ₂` are finite kernels. -/
instance isFiniteKernel_optTVCouplingKernel (κ₁ : Kernel α Z) (κ₂ : Kernel β Z)
    [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] :
    IsFiniteKernel (optTVCouplingKernel κ₁ κ₂) := by
  refine ⟨κ₁.bound + κ₂.bound, ENNReal.add_lt_top.mpr ⟨κ₁.bound_lt_top, κ₂.bound_lt_top⟩,
    fun w ↦ ?_⟩
  rw [optTVCouplingKernel_apply, dobrushinCoupling_def, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, Measure.diagonalCoupling_apply _ MeasurableSet.univ]
  have h1 : (κ₁ w.1 ⊓ κ₂ w.2) {x : Z | (x, x) ∈ (univ : Set (Z × Z))} ≤ κ₁ w.1 univ := by
    simpa using (inf_le_left : κ₁ w.1 ⊓ κ₂ w.2 ≤ κ₁ w.1) univ
  have h2 : ((κ₁ w.1 - (κ₁ w.1 ⊓ κ₂ w.2)) univ)⁻¹ *
      ((κ₁ w.1 - (κ₁ w.1 ⊓ κ₂ w.2)).prod (κ₂ w.2 - (κ₁ w.1 ⊓ κ₂ w.2))) univ ≤ κ₂ w.2 univ := by
    rw [← univ_prod_univ, Measure.prod_prod]
    rcases eq_or_ne ((κ₁ w.1 - (κ₁ w.1 ⊓ κ₂ w.2)) univ) 0 with h0 | h0
    · simp [h0]
    · rw [← mul_assoc, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]
      exact Measure.sub_le univ
  exact add_le_add (h1.trans (Kernel.measure_le_bound κ₁ w.1 univ))
    (h2.trans (Kernel.measure_le_bound κ₂ w.2 univ))

/-- `optTVCouplingKernel κ₁ κ₂` is a Markov kernel whenever `κ₁` and `κ₂` are Markov kernels. -/
instance isMarkovKernel_optTVCouplingKernel (κ₁ : Kernel α Z) (κ₂ : Kernel β Z)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    IsMarkovKernel (optTVCouplingKernel κ₁ κ₂) :=
  ⟨fun w ↦ by rw [optTVCouplingKernel_apply]; infer_instance⟩

/-- Pointwise, `optTVCouplingKernel κ₁ κ₂ (x, y)` is a coupling of `κ₁ x` and `κ₂ y`. -/
theorem isCoupling_optTVCouplingKernel (κ₁ : Kernel α Z) (κ₂ : Kernel β Z)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (w : α × β) :
    IsCoupling (optTVCouplingKernel κ₁ κ₂ w) (κ₁ w.1) (κ₂ w.2) := by
  rw [optTVCouplingKernel_apply]
  exact isCoupling_dobrushinCoupling (by simp)

/-- Pointwise, `optTVCouplingKernel κ₁ κ₂ (x, y)` is a maximal coupling of `κ₁ x` and `κ₂ y`
when `Z` has measurable diagonal. -/
theorem isMaximalCoupling_optTVCouplingKernel [MeasurableEq Z]
    (κ₁ : Kernel α Z) (κ₂ : Kernel β Z) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (w : α × β) :
    IsMaximalCoupling (optTVCouplingKernel κ₁ κ₂ w) (κ₁ w.1) (κ₂ w.2) := by
  rw [optTVCouplingKernel_apply]
  exact isMaximalCoupling_dobrushinCoupling (by simp)

/-- Diagonal mass of `optTVCouplingKernel κ₁ κ₂ w` equals `(κ₁ w.1 ⊓ κ₂ w.2) Set.univ`. -/
theorem optTVCouplingKernel_diagonal [MeasurableEq Z] (κ₁ : Kernel α Z) (κ₂ : Kernel β Z)
    [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] (w : α × β) :
    optTVCouplingKernel κ₁ κ₂ w (diagonal Z) = (κ₁ w.1 ⊓ κ₂ w.2) univ := by
  rw [optTVCouplingKernel_apply, dobrushinCoupling_diagonal]

/-- Twice the off-diagonal mass of `optTVCouplingKernel κ₁ κ₂ w` equals
`etvDist (κ₁ w.1) (κ₂ w.2)` for Markov kernels. -/
theorem two_mul_optTVCouplingKernel_compl_diagonal [MeasurableEq Z]
    (κ₁ : Kernel α Z) (κ₂ : Kernel β Z) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (w : α × β) :
    2 * optTVCouplingKernel κ₁ κ₂ w (diagonal Z)ᶜ = etvDist (κ₁ w.1) (κ₂ w.2) := by
  rw [optTVCouplingKernel_apply]
  exact two_mul_dobrushinCoupling_compl_diagonal (by simp)

end KernelMeetAndCoupling

/-! ### 3. Diagonal-Cost Transport Step for Adapted Total Variation -/

section DiagonalCostTransport

variable {X : Type*} [MeasurableSpace X] [MeasurableEq X]

private lemma lintegral_diagonal_restrict_fst {φ : X × X → ℝ≥0∞} (hφ : Measurable φ)
    (π : Measure (X × X)) :
    ∫⁻ x, φ (x, x) ∂(π.restrict (diagonal X)).fst = ∫⁻ p in diagonal X, φ p ∂π := by
  have hdiag_meas : Measurable (fun x : X ↦ (x, x)) := measurable_id.prodMk measurable_id
  rw [Measure.fst, lintegral_map (f := fun x ↦ φ (x, x)) (hφ.comp hdiag_meas) measurable_fst]
  refine setLIntegral_congr_fun measurableSet_diagonal fun p hp ↦ ?_
  rw [mem_diagonal_iff] at hp
  exact congrArg φ (Prod.ext rfl hp)

private lemma two_mul_compl_diagonal_add_le_lintegral_sup {φ : X × X → ℝ≥0∞} (hφ : Measurable φ)
    (π : Measure (X × X)) :
    2 * π (diagonal X)ᶜ + ∫⁻ x, φ (x, x) ∂(π.restrict (diagonal X)).fst ≤
      ∫⁻ p, ((diagonal X)ᶜ.indicator (fun _ ↦ (2 : ℝ≥0∞)) p ⊔ φ p) ∂π := by
  let f : X × X → ℝ≥0∞ := fun p ↦ (diagonal X)ᶜ.indicator (fun _ ↦ (2 : ℝ≥0∞)) p ⊔ φ p
  rw [← lintegral_add_compl f measurableSet_diagonal, add_comm]
  refine add_le_add ?_ ?_
  · rw [lintegral_diagonal_restrict_fst hφ π]
    refine (setLIntegral_congr_fun measurableSet_diagonal fun p hp ↦ ?_).le
    have hnot : p ∉ (diagonal X)ᶜ := notMem_compl_iff.mpr hp
    simp [f, indicator_of_notMem hnot]
  · calc 2 * π (diagonal X)ᶜ
        = ∫⁻ _ in (diagonal X)ᶜ, (2 : ℝ≥0∞) ∂π := by rw [setLIntegral_const]
      _ ≤ ∫⁻ p in (diagonal X)ᶜ, f p ∂π := by
          refine setLIntegral_mono' measurableSet_diagonal.compl fun p hp ↦ ?_
          simp only [f, indicator_of_mem hp]
          exact le_sup_left

/-- Exact decomposition of the integral of `((diagonal X)ᶜ.indicator 2 · ⊔ φ ·)` whenever
`φ ≤ 2` everywhere on `X × X`. -/
theorem lintegral_sup_compl_diagonal_eq {φ : X × X → ℝ≥0∞} (hφ_meas : Measurable φ)
    (hφ_le : ∀ p, φ p ≤ 2) (π : Measure (X × X)) :
    ∫⁻ p, ((diagonal X)ᶜ.indicator (fun _ ↦ (2 : ℝ≥0∞)) p ⊔ φ p) ∂π =
      2 * π (diagonal X)ᶜ + ∫⁻ x, φ (x, x) ∂(π.restrict (diagonal X)).fst := by
  let f : X × X → ℝ≥0∞ := fun p ↦ (diagonal X)ᶜ.indicator (fun _ ↦ (2 : ℝ≥0∞)) p ⊔ φ p
  rw [← lintegral_add_compl f measurableSet_diagonal, add_comm]
  congr 1
  · rw [← setLIntegral_const (μ := π) (s := (diagonal X)ᶜ) (c := (2 : ℝ≥0∞))]
    refine setLIntegral_congr_fun measurableSet_diagonal.compl fun p hp ↦ ?_
    simp [f, indicator_of_mem hp, sup_of_le_left (hφ_le p)]
  · rw [lintegral_diagonal_restrict_fst hφ_meas π]
    refine setLIntegral_congr_fun measurableSet_diagonal fun p hp ↦ ?_
    have hnot : p ∉ (diagonal X)ᶜ := notMem_compl_iff.mpr hp
    simp [f, indicator_of_notMem hnot]

/-- **Universal coupling lower bound** for the diagonal-cost transport step: for any coupling `π`
of a finite measure `μ` and a measure `ν` of equal total mass, and any measurable `φ : X × X → ℝ≥0∞`
bounded by `2` on the diagonal,
`etvDist μ ν + ∫⁻ x, φ (x, x) ∂(μ ⊓ ν) ≤ ∫⁻ p, ((diagonal X)ᶜ.indicator 2 p ⊔ φ p) ∂π`. -/
theorem etvDist_add_lintegral_inf_le_of_isCoupling {μ ν : Measure X} [IsFiniteMeasure μ]
    {π : Measure (X × X)} (hπ : IsCoupling π μ ν) {φ : X × X → ℝ≥0∞}
    (hφ_meas : Measurable φ) (hφ_diag : ∀ x, φ (x, x) ≤ 2) :
    etvDist μ ν + ∫⁻ x, φ (x, x) ∂(μ ⊓ ν) ≤
      ∫⁻ p, ((diagonal X)ᶜ.indicator (fun _ ↦ (2 : ℝ≥0∞)) p ⊔ φ p) ∂π := by
  let σ : Measure X := (π.restrict (diagonal X)).fst
  have hσ_le : σ ≤ μ ⊓ ν := fst_restrict_diagonal_le_inf hπ
  have hfin_π : IsFiniteMeasure π := hπ.isFiniteMeasure
  have hfin_inf : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  have hfin_σ : IsFiniteMeasure σ := isFiniteMeasure_of_le (μ ⊓ ν) hσ_le
  have hsplit_inf : μ ⊓ ν = σ + (μ ⊓ ν - σ) := by
    rw [add_comm, Measure.sub_add_cancel_of_le hσ_le]
  have hrem_le : ∫⁻ x, φ (x, x) ∂(μ ⊓ ν - σ) ≤ 2 * (μ ⊓ ν - σ) univ := by
    calc ∫⁻ x, φ (x, x) ∂(μ ⊓ ν - σ)
        ≤ ∫⁻ _, (2 : ℝ≥0∞) ∂(μ ⊓ ν - σ) := lintegral_mono fun x ↦ hφ_diag x
      _ = 2 * (μ ⊓ ν - σ) univ := by rw [lintegral_const]
  have hσ_univ : σ univ = π (diagonal X) := by
    rw [Measure.fst_univ, Measure.restrict_apply_univ]
  have hmass_eq : etvDist μ ν + 2 * (μ ⊓ ν - σ) univ = 2 * π (diagonal X)ᶜ := by
    have hle1 : σ univ ≤ (μ ⊓ ν) univ := Measure.measure_mono_left hσ_le univ
    have hle2 : (μ ⊓ ν) univ ≤ μ univ := Measure.measure_mono_left inf_le_left univ
    rw [etvDist_eq_two_mul_univ_sub_inf_univ hπ.measure_univ_eq,
      Measure.sub_apply .univ hσ_le, ← mul_add, tsub_add_tsub_cancel hle2 hle1,
      hπ.measure_univ_left, hσ_univ,
      measure_compl measurableSet_diagonal (measure_ne_top π _)]
  calc etvDist μ ν + ∫⁻ x, φ (x, x) ∂(μ ⊓ ν)
      = etvDist μ ν + (∫⁻ x, φ (x, x) ∂σ + ∫⁻ x, φ (x, x) ∂(μ ⊓ ν - σ)) := by
          nth_rw 1 [hsplit_inf, lintegral_add_measure]
    _ ≤ etvDist μ ν + (∫⁻ x, φ (x, x) ∂σ + 2 * (μ ⊓ ν - σ) univ) := by
          gcongr
    _ = (etvDist μ ν + 2 * (μ ⊓ ν - σ) univ) + ∫⁻ x, φ (x, x) ∂σ := by ac_rfl
    _ = 2 * π (diagonal X)ᶜ + ∫⁻ x, φ (x, x) ∂σ := by rw [hmass_eq]
    _ ≤ ∫⁻ p, ((diagonal X)ᶜ.indicator (fun _ ↦ (2 : ℝ≥0∞)) p ⊔ φ p) ∂π :=
          two_mul_compl_diagonal_add_le_lintegral_sup hφ_meas π

/-- The first marginal of `dobrushinCoupling μ ν` restricted to `Set.diagonal X` equals `μ ⊓ ν`.
-/
@[simp]
theorem fst_restrict_diagonal_dobrushinCoupling {μ ν : Measure X} [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) :
    ((dobrushinCoupling μ ν).restrict (diagonal X)).fst = μ ⊓ ν := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  ext1 A hA
  rw [Measure.fst_apply hA, Measure.restrict_apply (measurable_fst hA), dobrushinCoupling_def,
    _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    (μ ⊓ ν).diagonalCoupling_apply ((measurable_fst hA).inter measurableSet_diagonal)]
  have hprod0 : ((μ - (μ ⊓ ν)).prod (ν - (μ ⊓ ν))) (Prod.fst ⁻¹' A ∩ diagonal X) = 0 :=
    measure_mono_null inter_subset_right sub_inf_prod_diagonal_eq_zero
  have hset : {x : X | (x, x) ∈ Prod.fst ⁻¹' A ∩ diagonal X} = A := by
    ext x
    simp
  rw [hprod0, mul_zero, add_zero, hset]

/-- **Attainment at Dobrushin's maximal coupling** for finite measures of equal total mass:
the cost `((diagonal X)ᶜ.indicator 2 · ⊔ φ ·)` integrates against `dobrushinCoupling μ ν` to
`etvDist μ ν + ∫⁻ x, φ (x, x) ∂(μ ⊓ ν)` whenever `φ` is measurable and bounded by `2`. -/
theorem lintegral_sup_compl_diagonal_dobrushinCoupling_of_univ_eq {μ ν : Measure X}
    [IsFiniteMeasure μ] (hmass : μ univ = ν univ) {φ : X × X → ℝ≥0∞}
    (hφ_meas : Measurable φ) (hφ_le : ∀ p, φ p ≤ 2) :
    ∫⁻ p, ((diagonal X)ᶜ.indicator (fun _ ↦ (2 : ℝ≥0∞)) p ⊔ φ p) ∂(dobrushinCoupling μ ν) =
      etvDist μ ν + ∫⁻ x, φ (x, x) ∂(μ ⊓ ν) := by
  rw [lintegral_sup_compl_diagonal_eq hφ_meas hφ_le,
    fst_restrict_diagonal_dobrushinCoupling hmass,
    two_mul_dobrushinCoupling_compl_diagonal hmass]

/-- **Attainment at Dobrushin's maximal coupling** for probability measures. -/
theorem lintegral_sup_compl_diagonal_dobrushinCoupling (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {φ : X × X → ℝ≥0∞}
    (hφ_meas : Measurable φ) (hφ_le : ∀ p, φ p ≤ 2) :
    ∫⁻ p, ((diagonal X)ᶜ.indicator (fun _ ↦ (2 : ℝ≥0∞)) p ⊔ φ p) ∂(dobrushinCoupling μ ν) =
      etvDist μ ν + ∫⁻ x, φ (x, x) ∂(μ ⊓ ν) :=
  lintegral_sup_compl_diagonal_dobrushinCoupling_of_univ_eq (by simp) hφ_meas hφ_le

/-- **Diagonal-cost optimal-transport step** for finite measures of equal total mass:
for any measurable `φ : X × X → ℝ≥0∞` bounded by `2`,
`⨅ (π : Measure (X × X)) (_ : IsCoupling π μ ν), ∫⁻ p, ((diagonal X)ᶜ.indicator 2 p ⊔ φ p) ∂π`
equals `etvDist μ ν + ∫⁻ x, φ (x, x) ∂(μ ⊓ ν)`. -/
theorem iInf_lintegral_sup_compl_diagonal_eq_of_univ_eq {μ ν : Measure X} [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) {φ : X × X → ℝ≥0∞}
    (hφ_meas : Measurable φ) (hφ_le : ∀ p, φ p ≤ 2) :
    (⨅ (π : Measure (X × X)) (_ : IsCoupling π μ ν),
      ∫⁻ p, ((diagonal X)ᶜ.indicator (fun _ ↦ (2 : ℝ≥0∞)) p ⊔ φ p) ∂π) =
      etvDist μ ν + ∫⁻ x, φ (x, x) ∂(μ ⊓ ν) := by
  refine le_antisymm ?_ ?_
  · calc (⨅ (π : Measure (X × X)) (_ : IsCoupling π μ ν),
          ∫⁻ p, ((diagonal X)ᶜ.indicator (fun _ ↦ (2 : ℝ≥0∞)) p ⊔ φ p) ∂π)
        ≤ ∫⁻ p, ((diagonal X)ᶜ.indicator (fun _ ↦ (2 : ℝ≥0∞)) p ⊔ φ p)
            ∂(dobrushinCoupling μ ν) :=
          iInf_le_of_le (dobrushinCoupling μ ν)
            (iInf_le_of_le (isCoupling_dobrushinCoupling hmass) le_rfl)
      _ = etvDist μ ν + ∫⁻ x, φ (x, x) ∂(μ ⊓ ν) :=
          lintegral_sup_compl_diagonal_dobrushinCoupling_of_univ_eq hmass hφ_meas hφ_le
  · exact le_iInf₂ fun π hπ ↦
      etvDist_add_lintegral_inf_le_of_isCoupling hπ hφ_meas fun x ↦ hφ_le (x, x)

/-- **Diagonal-cost optimal-transport step** for probability measures (`Set.indicator` form). -/
theorem iInf_lintegral_sup_compl_diagonal_eq (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {φ : X × X → ℝ≥0∞}
    (hφ_meas : Measurable φ) (hφ_le : ∀ p, φ p ≤ 2) :
    (⨅ (π : Measure (X × X)) (_ : IsCoupling π μ ν),
      ∫⁻ p, ((diagonal X)ᶜ.indicator (fun _ ↦ (2 : ℝ≥0∞)) p ⊔ φ p) ∂π) =
      etvDist μ ν + ∫⁻ x, φ (x, x) ∂(μ ⊓ ν) :=
  iInf_lintegral_sup_compl_diagonal_eq_of_univ_eq (by simp) hφ_meas hφ_le

/-- Attainment at Dobrushin's maximal coupling in `discMetric` form. -/
theorem lintegral_sup_two_mul_discMetric_dobrushinCoupling (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {φ : X × X → ℝ≥0∞}
    (hφ_meas : Measurable φ) (hφ_le : ∀ p, φ p ≤ 2) :
    ∫⁻ p, (2 * discMetric p.1 p.2 ⊔ φ p) ∂(dobrushinCoupling μ ν) =
      etvDist μ ν + ∫⁻ x, φ (x, x) ∂(μ ⊓ ν) := by
  simp_rw [two_mul_discMetric_eq_indicator]
  exact lintegral_sup_compl_diagonal_dobrushinCoupling μ ν hφ_meas hφ_le

/-- **Diagonal-cost optimal-transport step** for probability measures (`2 * discMetric` form). -/
theorem iInf_lintegral_sup_two_mul_discMetric_eq (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {φ : X × X → ℝ≥0∞}
    (hφ_meas : Measurable φ) (hφ_le : ∀ p, φ p ≤ 2) :
    (⨅ (π : Measure (X × X)) (_ : IsCoupling π μ ν),
      ∫⁻ p, (2 * discMetric p.1 p.2 ⊔ φ p) ∂π) =
      etvDist μ ν + ∫⁻ x, φ (x, x) ∂(μ ⊓ ν) := by
  simp_rw [two_mul_discMetric_eq_indicator]
  exact iInf_lintegral_sup_compl_diagonal_eq μ ν hφ_meas hφ_le

private lemma two_mul_lintegral_sup_discMetric_eq {ψ : X × X → ℝ≥0∞}
    (hψ_meas : Measurable ψ) (π : Measure (X × X)) :
    2 * ∫⁻ p, (discMetric p.1 p.2 ⊔ ψ p) ∂π =
      ∫⁻ p, ((diagonal X)ᶜ.indicator (fun _ ↦ (2 : ℝ≥0∞)) p ⊔ (2 * ψ p)) ∂π := by
  rw [← lintegral_const_mul (μ := π) 2 (f := fun p ↦ discMetric p.1 p.2 ⊔ ψ p)
    (measurable_discMetric.sup hψ_meas)]
  refine lintegral_congr fun p ↦ ?_
  rcases le_total (discMetric p.1 p.2) (ψ p) with h | h
  · rw [sup_of_le_right h, ← two_mul_discMetric_eq_indicator, sup_of_le_right (by gcongr)]
  · rw [sup_of_le_left h, two_mul_discMetric_eq_indicator,
      sup_of_le_left (by rw [← two_mul_discMetric_eq_indicator]; gcongr)]

/-- Attainment at Dobrushin's maximal coupling for the scaled `discMetric ⊔ ψ` cost. -/
theorem two_mul_lintegral_sup_discMetric_dobrushinCoupling (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ψ : X × X → ℝ≥0∞}
    (hψ_meas : Measurable ψ) (hψ_le : ∀ p, ψ p ≤ 1) :
    2 * ∫⁻ p, (discMetric p.1 p.2 ⊔ ψ p) ∂(dobrushinCoupling μ ν) =
      etvDist μ ν + 2 * ∫⁻ x, ψ (x, x) ∂(μ ⊓ ν) := by
  have h2ψ_meas : Measurable (fun p : X × X ↦ 2 * ψ p) := hψ_meas.const_mul 2
  have h2ψ_le : ∀ p, 2 * ψ p ≤ 2 := fun p ↦ by simpa using mul_le_mul_right (hψ_le p) 2
  rw [two_mul_lintegral_sup_discMetric_eq hψ_meas,
    lintegral_sup_compl_diagonal_dobrushinCoupling μ ν h2ψ_meas h2ψ_le,
    lintegral_const_mul (μ := μ ⊓ ν) 2 (f := fun x ↦ ψ (x, x))
      (hψ_meas.comp (measurable_id.prodMk measurable_id))]

/-- **Scaled diagonal-cost optimal-transport step** for probability measures:
for any measurable `ψ : X × X → ℝ≥0∞` bounded by `1`,
`2 * ⨅ (π : Measure (X × X)) (_ : IsCoupling π μ ν), ∫⁻ p, (discMetric p.1 p.2 ⊔ ψ p) ∂π`
equals `etvDist μ ν + 2 * ∫⁻ x, ψ (x, x) ∂(μ ⊓ ν)`. -/
theorem two_mul_iInf_lintegral_sup_discMetric_eq (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ψ : X × X → ℝ≥0∞}
    (hψ_meas : Measurable ψ) (hψ_le : ∀ p, ψ p ≤ 1) :
    (2 * ⨅ (π : Measure (X × X)) (_ : IsCoupling π μ ν),
      ∫⁻ p, (discMetric p.1 p.2 ⊔ ψ p) ∂π) =
      etvDist μ ν + 2 * ∫⁻ x, ψ (x, x) ∂(μ ⊓ ν) := by
  have h2ψ_meas : Measurable (fun p : X × X ↦ 2 * ψ p) := hψ_meas.const_mul 2
  have h2ψ_le : ∀ p, 2 * ψ p ≤ 2 := fun p ↦ by simpa using mul_le_mul_right (hψ_le p) 2
  have hiInf :
      (⨅ (π : Measure (X × X)) (_ : IsCoupling π μ ν),
        ∫⁻ p, (discMetric p.1 p.2 ⊔ ψ p) ∂π) =
        ∫⁻ p, (discMetric p.1 p.2 ⊔ ψ p) ∂(dobrushinCoupling μ ν) := by
    refine le_antisymm
      (iInf_le_of_le (dobrushinCoupling μ ν)
        (iInf_le_of_le (isCoupling_dobrushinCoupling (by simp)) le_rfl))
      (le_iInf₂ fun π hπ ↦ ?_)
    rw [← ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top,
      two_mul_lintegral_sup_discMetric_eq hψ_meas,
      two_mul_lintegral_sup_discMetric_eq hψ_meas,
      lintegral_sup_compl_diagonal_dobrushinCoupling μ ν h2ψ_meas h2ψ_le]
    exact etvDist_add_lintegral_inf_le_of_isCoupling hπ h2ψ_meas fun x ↦ h2ψ_le (x, x)
  rw [hiInf, two_mul_lintegral_sup_discMetric_dobrushinCoupling μ ν hψ_meas hψ_le]

end DiagonalCostTransport

end Papers.arxiv_2506_22106
