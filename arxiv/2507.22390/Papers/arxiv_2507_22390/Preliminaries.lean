module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikram Adhikary, Md Abu Talhamainuddin
   Ansary, Savin Treanta, "Global Descent Method for Non-convex Multi-objective Optimization
   Problems", arXiv:2507.22390 (v1), https://arxiv.org/abs/2507.22390v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.LocalCriticality

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Preliminaries, Criticality, and Global Descent Setup for Non-Convex Multi-Objective Optimization

This module formalizes the foundational definitions, first-order optimality criteria, standing
assumption consequences, coordinatewise gap parameters, multi-objective global descent function
axioms, and non-dominated Pareto-front filtering identities for *Global Descent Method for
Non-convex Multi-objective Optimization Problems* (`arXiv:2507.22390v1`), in Lean with standard
axioms.

Standard multi-objective dominance and optimality notions (`Multiobjective.StronglyDominates`,
`Multiobjective.IsEfficient`, `Multiobjective.IsWeaklyEfficient`,
`Multiobjective.IsLocallyEfficient`, `Multiobjective.IsLocallyWeaklyEfficient`,
`Multiobjective.paretoSet`, `Multiobjective.paretoFront`, `Multiobjective.weakParetoSet`,
`Multiobjective.weakParetoFront`, `Multiobjective.weightedObj`, and
`Multiobjective.IsParetoCritical`) are reused directly from
`PaperLib.Optimization.Multiobjective` on the canonical Euclidean carrier
`EuclideanSpace ℝ (Fin n)` with objective map `θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ`.

## Main declarations

- Efficiency extensions and local Pareto fronts:
  `IsIdealSolution`, `IsStrictWeaklyEfficient`, `IsStrictLocallyWeaklyEfficient`,
  `isLocallyWeaklyEfficient_interior_iff`, `isStrictLocallyWeaklyEfficient_interior_iff`,
  `localParetoSet`, `localParetoFront`, `localParetoFront_eq_paretoFront_of_convex`.
- Fritz John criticality, necessity, and convex sufficiency:
  `IsFritzJohnCritical`, `isFritzJohnCritical_iff_isParetoCritical`,
  `isFritzJohnCritical_of_isLocallyWeaklyEfficient`, `isFritzJohnCritical_of_isWeaklyEfficient`,
  `isFritzJohnCritical_of_isWeaklyEfficient_univ`,
  `isWeaklyEfficient_of_isFritzJohnCritical_convex`,
  `isEfficient_of_isFritzJohnCritical_strictConvex`.
- Sublevel sets, local weak efficient value sets, and assumption consequences:
  `sublevelSet`, `localWeakEffValues`, `exists_pos_max_dist_of_compact_interior_nonempty`,
  `exists_diam_bound_of_compact_interior_nonempty`, `exists_grad_bound_of_compact_contDiff`,
  `exists_pos_max_grad_of_compact_contDiff`.
- Coordinatewise gap parameter, basin complement, descent directions, and MOGDF predicates:
  `IsCoordGapTau`, `exists_isCoordGapTau_of_finite`, `basinHat`, `IsDescentDirection`,
  `not_isFritzJohnCritical_of_isDescentDirection`, `IsMOGDF`, `IsMOGDFStrict`,
  `IsMOGDF.isMOGDFStrict`, `isMOGDF_iff_isMOGDFStrict_of_forall_strict`.
- Non-dominated Pareto-front filtering and intended-domain benchmark witnesses:
  `paretoFront_eq_paretoSet_weakParetoFront`, `paretoSet_image_eq_paretoFront`,
  `exists_distinct_values_norm_gt_tau_not_coord_lt`, `isMOGDF_quadratic_benchmark`.

## Source correspondence

Anchored to `MOGDM.tex` (`arXiv:2507.22390v1`):

- Section 2 (lines 228–250):
  - Ideal solutions, strict weak efficiency, and local Pareto fronts (line 241, lines 382–389):
    `IsIdealSolution`, `IsIdealSolution.isEfficient`, `IsStrictWeaklyEfficient`,
    `IsStrictLocallyWeaklyEfficient`, `localParetoSet`, `localParetoFront`,
    `localParetoFront_eq_paretoFront_of_convex`.
  - First-order necessary condition and convex/strictly
    convex sufficiency (Theorem 2.1, Eq. (1), lines 243–250): `IsFritzJohnCritical`,
    `isFritzJohnCritical_iff_isParetoCritical`,
    `isFritzJohnCritical_of_isLocallyWeaklyEfficient`,
    `isFritzJohnCritical_of_isWeaklyEfficient`, `isFritzJohnCritical_of_isWeaklyEfficient_univ`
    (making explicit interiority `zDag ∈ interior Ω` when `Ω ≠ Set.univ`),
    `isWeaklyEfficient_of_isFritzJohnCritical_convex`,
    `isEfficient_of_isFritzJohnCritical_strictConvex`.
- Section 3 (lines 259–338):
  - Standing assumption sets (Assumption 1, Assumption 3, Eq. (4)):
    `sublevelSet`, `localWeakEffValues`.
  - Compactness and regularity consequences (Eqs. (5)–(6), lines 287–295):
    `exists_pos_max_dist_of_compact_interior_nonempty`,
    `exists_diam_bound_of_compact_interior_nonempty`,
    `exists_grad_bound_of_compact_contDiff`, `exists_pos_max_grad_of_compact_contDiff` (making
    explicit nonvanishing `∇θ_j` on `Ω` for the strict lower inequality `0 < max_{z ∈ Ω} ‖∇θ_j‖`).
  - Basin complement (Eq. (7)), descent directions, and multi-objective global
    descent functions (Definition 1, lines 302–313): `basinHat`, `IsDescentDirection`,
    `not_isFritzJohnCritical_of_isDescentDirection`, `IsMOGDF`, `IsMOGDFStrict`.
  - Coordinatewise gap threshold (Eq. (9), lines 331–335): `IsCoordGapTau`,
    `IsCoordGapTau.lt_sub_of_lt`, `exists_isCoordGapTau_of_finite`.
- Algorithm 1 non-dominated front filtering (lines 1169–1170):
  `paretoFront_eq_paretoSet_weakParetoFront`, `paretoSet_image_eq_paretoFront`.

## Formalization Notes

In `arXiv:2507.22390v1`, two definitions in Section 3 involve statement discrepancies documented in
`README.md#formalization-notes`:

1. In Eq. (9) (lines 331–335, invoked at line 982 of Theorem 3.6), bounding
   `τ > 0` only below pairwise distances `‖y₁ - y₂‖` between distinct vectors in
   `localWeakEffValues Ω θ` does not imply the coordinatewise gap `y₂ j < y₁ j - τ` whenever
   `y₂ j < y₁ j` (`exists_distinct_values_norm_gt_tau_not_coord_lt`,
   `counterexample_eq2_2_norm_gap_standing`).
   Requiring `τ` to lie below all positive coordinatewise differences among `localWeakEffValues Ω θ`
   (`IsCoordGapTau`) holds whenever `(localWeakEffValues Ω θ).Finite`
   (`exists_isCoordGapTau_of_finite`) and yields `IsCoordGapTau.lt_sub_of_lt`.
2. In Condition `(C3)` of Definition 1 (line 311, proved via Theorem 3.6),
   existence of a locally weakly efficient escape point `z'` near a superior solution `zDag2` for
   the two-parameter family requires `zDag2` to be strict locally weakly efficient
   (`IsMOGDFStrict` vs `IsMOGDF`; see `IsMOGDF.isMOGDFStrict` and
   `isMOGDF_iff_isMOGDFStrict_of_forall_strict`).
-/

public section

namespace Papers.arxiv_2507_22390

open Filter Topology
open scoped RealInnerProductSpace

/-! ### Efficiency extensions and local Pareto fronts -/

section EfficiencyExtensions

/-- A feasible point `zDag ∈ Ω` is an ideal solution of the multi-objective problem `(Ω, θ)` if it
simultaneously minimizes every coordinate objective `z ↦ θ z j` over `Ω`. -/
@[expose, nolint defsWithUnderscore]
def IsIdealSolution {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zDag : EuclideanSpace ℝ (Fin n)) : Prop :=
  zDag ∈ Ω ∧ ∀ j, IsMinOn (fun z ↦ θ z j) Ω zDag

/-- Definitional equality for `IsIdealSolution`. -/
theorem isIdealSolution_def {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zDag : EuclideanSpace ℝ (Fin n)) :
    IsIdealSolution Ω θ zDag = (zDag ∈ Ω ∧ ∀ j, IsMinOn (fun z ↦ θ z j) Ω zDag) := rfl

/-- Logical characterization of `IsIdealSolution`. -/
@[simp, grind =]
theorem isIdealSolution_iff {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {zDag : EuclideanSpace ℝ (Fin n)} :
    IsIdealSolution Ω θ zDag ↔ zDag ∈ Ω ∧ ∀ j, IsMinOn (fun z ↦ θ z j) Ω zDag := Iff.rfl

/-- Feasibility projection for `IsIdealSolution`. -/
theorem IsIdealSolution.mem {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {zDag : EuclideanSpace ℝ (Fin n)}
    (h : IsIdealSolution Ω θ zDag) : zDag ∈ Ω := h.1

/-- Coordinatewise `IsMinOn` projection for `IsIdealSolution`. -/
theorem IsIdealSolution.isMinOn {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {zDag : EuclideanSpace ℝ (Fin n)}
    (h : IsIdealSolution Ω θ zDag) (j : Fin m) :
    IsMinOn (fun z ↦ θ z j) Ω zDag := h.2 j

/-- Every ideal solution on `Ω` is globally Pareto efficient on `Ω`. -/
theorem IsIdealSolution.isEfficient {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {zDag : EuclideanSpace ℝ (Fin n)}
    (h : IsIdealSolution Ω θ zDag) : Multiobjective.IsEfficient Ω θ zDag :=
  Multiobjective.isEfficient_of_forall_isMinOn h.mem h.isMinOn

/-- On `[NeZero m]`, every ideal solution on `Ω` is globally weakly Pareto efficient on `Ω`. -/
theorem IsIdealSolution.isWeaklyEfficient {n m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zDag : EuclideanSpace ℝ (Fin n)} (h : IsIdealSolution Ω θ zDag) :
    Multiobjective.IsWeaklyEfficient Ω θ zDag :=
  h.isEfficient.isWeaklyEfficient

/-- A feasible point `zDag ∈ Ω` is a strict weakly efficient solution on `Ω` for `θ` if every
other feasible point `z ∈ Ω` (`z ≠ zDag`) is strictly worse in at least one objective coordinate
(`∃ j, θ zDag j < θ z j`). -/
@[expose, nolint defsWithUnderscore]
def IsStrictWeaklyEfficient {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zDag : EuclideanSpace ℝ (Fin n)) : Prop :=
  zDag ∈ Ω ∧ ∀ z ∈ Ω, z ≠ zDag → ∃ j, θ zDag j < θ z j

/-- Definitional equality for `IsStrictWeaklyEfficient`. -/
theorem isStrictWeaklyEfficient_def {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zDag : EuclideanSpace ℝ (Fin n)) :
    IsStrictWeaklyEfficient Ω θ zDag =
      (zDag ∈ Ω ∧ ∀ z ∈ Ω, z ≠ zDag → ∃ j, θ zDag j < θ z j) := rfl

/-- Logical characterization of `IsStrictWeaklyEfficient`. -/
@[simp, grind =]
theorem isStrictWeaklyEfficient_iff {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {zDag : EuclideanSpace ℝ (Fin n)} :
    IsStrictWeaklyEfficient Ω θ zDag ↔
      zDag ∈ Ω ∧ ∀ z ∈ Ω, z ≠ zDag → ∃ j, θ zDag j < θ z j := Iff.rfl

/-- Feasibility projection for `IsStrictWeaklyEfficient`. -/
theorem IsStrictWeaklyEfficient.mem {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {zDag : EuclideanSpace ℝ (Fin n)}
    (h : IsStrictWeaklyEfficient Ω θ zDag) : zDag ∈ Ω := h.1

/-- Strict coordinatewise comparison projection for `IsStrictWeaklyEfficient`. -/
theorem IsStrictWeaklyEfficient.exists_lt {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {zDag z : EuclideanSpace ℝ (Fin n)}
    (h : IsStrictWeaklyEfficient Ω θ zDag) (hz : z ∈ Ω) (hne : z ≠ zDag) :
    ∃ j, θ zDag j < θ z j :=
  h.2 z hz hne

/-- Restriction of `IsStrictWeaklyEfficient` to a feasible subset containing `zDag`. -/
theorem IsStrictWeaklyEfficient.of_subset {n m : ℕ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zDag : EuclideanSpace ℝ (Fin n)} (h₂ : IsStrictWeaklyEfficient Ω₂ θ zDag) (hsub : Ω₁ ⊆ Ω₂)
    (hz : zDag ∈ Ω₁) : IsStrictWeaklyEfficient Ω₁ θ zDag :=
  ⟨hz, fun z hz₁ hne ↦ h₂.2 z (hsub hz₁) hne⟩

/-- Every strict weakly efficient solution on `Ω` is Pareto efficient on `Ω`. -/
theorem IsStrictWeaklyEfficient.isEfficient {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {zDag : EuclideanSpace ℝ (Fin n)}
    (h : IsStrictWeaklyEfficient Ω θ zDag) : Multiobjective.IsEfficient Ω θ zDag := by
  refine Multiobjective.isEfficient_iff.mpr ⟨h.mem, fun z hz hlt ↦ ?_⟩
  by_cases hne : z = zDag
  · subst hne; exact lt_irrefl _ hlt
  · obtain ⟨j, hj⟩ := h.exists_lt hz hne
    exact not_lt_of_ge (hlt.le j) hj

/-- On `[NeZero m]`, every strict weakly efficient solution on `Ω` is weakly Pareto efficient. -/
theorem IsStrictWeaklyEfficient.isWeaklyEfficient {n m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zDag : EuclideanSpace ℝ (Fin n)} (h : IsStrictWeaklyEfficient Ω θ zDag) :
    Multiobjective.IsWeaklyEfficient Ω θ zDag :=
  h.isEfficient.isWeaklyEfficient

/-- A feasible point `zDag ∈ Ω` is a strict locally weakly efficient solution on `Ω` for `θ` if
there exists a positive radius `r > 0` such that `zDag` is strict weakly efficient on
`Ω ∩ Metric.ball zDag r`. -/
@[expose, nolint defsWithUnderscore]
def IsStrictLocallyWeaklyEfficient {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zDag : EuclideanSpace ℝ (Fin n)) : Prop :=
  zDag ∈ Ω ∧ ∃ r > 0, IsStrictWeaklyEfficient (Ω ∩ Metric.ball zDag r) θ zDag

/-- Definitional equality for `IsStrictLocallyWeaklyEfficient`. -/
theorem isStrictLocallyWeaklyEfficient_def {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zDag : EuclideanSpace ℝ (Fin n)) :
    IsStrictLocallyWeaklyEfficient Ω θ zDag =
      (zDag ∈ Ω ∧ ∃ r > 0, IsStrictWeaklyEfficient (Ω ∩ Metric.ball zDag r) θ zDag) := rfl

/-- Logical characterization of `IsStrictLocallyWeaklyEfficient`. -/
@[simp, grind =]
theorem isStrictLocallyWeaklyEfficient_iff {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {zDag : EuclideanSpace ℝ (Fin n)} :
    IsStrictLocallyWeaklyEfficient Ω θ zDag ↔
      zDag ∈ Ω ∧ ∃ r > 0, IsStrictWeaklyEfficient (Ω ∩ Metric.ball zDag r) θ zDag := Iff.rfl

/-- Feasibility projection for `IsStrictLocallyWeaklyEfficient`. -/
theorem IsStrictLocallyWeaklyEfficient.mem {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {zDag : EuclideanSpace ℝ (Fin n)}
    (h : IsStrictLocallyWeaklyEfficient Ω θ zDag) : zDag ∈ Ω := h.1

/-- Every global strict weakly efficient solution is strict locally weakly efficient. -/
theorem IsStrictWeaklyEfficient.isStrictLocallyWeaklyEfficient {n m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zDag : EuclideanSpace ℝ (Fin n)} (h : IsStrictWeaklyEfficient Ω θ zDag) :
    IsStrictLocallyWeaklyEfficient Ω θ zDag :=
  ⟨h.mem, 1, zero_lt_one, h.of_subset Set.inter_subset_left ⟨h.mem, Metric.mem_ball_self one_pos⟩⟩

/-- Every strict locally weakly efficient solution is locally Pareto efficient. -/
theorem IsStrictLocallyWeaklyEfficient.isLocallyEfficient {n m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zDag : EuclideanSpace ℝ (Fin n)} (h : IsStrictLocallyWeaklyEfficient Ω θ zDag) :
    Multiobjective.IsLocallyEfficient Ω θ zDag := by
  obtain ⟨hz, r, hr, hS⟩ := h
  exact Multiobjective.isLocallyEfficient_iff_exists_ball_pos.mpr ⟨hz, r, hr, hS.isEfficient⟩

/-- On `[NeZero m]`, every strict locally weakly efficient solution is locally weakly Pareto
efficient. -/
theorem IsStrictLocallyWeaklyEfficient.isLocallyWeaklyEfficient {n m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zDag : EuclideanSpace ℝ (Fin n)} (h : IsStrictLocallyWeaklyEfficient Ω θ zDag) :
    Multiobjective.IsLocallyWeaklyEfficient Ω θ zDag :=
  h.isLocallyEfficient.isLocallyWeaklyEfficient

/-- At an interior point `zDag ∈ interior Ω`, local weak efficiency on `Ω` is equivalent to weak
efficiency on an open ball `Metric.ball zDag r ⊆ Ω` with `r > 0`. -/
theorem isLocallyWeaklyEfficient_interior_iff {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {zDag : EuclideanSpace ℝ (Fin n)}
    (hzDag : zDag ∈ interior Ω) :
    Multiobjective.IsLocallyWeaklyEfficient Ω θ zDag ↔
      ∃ r > 0, Metric.ball zDag r ⊆ Ω ∧
        Multiobjective.IsWeaklyEfficient (Metric.ball zDag r) θ zDag := by
  rw [Multiobjective.isLocallyWeaklyEfficient_iff_exists_ball_pos]
  constructor
  · rintro ⟨-, r₁, hr₁, hW⟩
    obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzDag)
    let r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    have hball_sub : Metric.ball zDag r ⊆ Ω :=
      (Metric.ball_subset_ball (min_le_right r₁ r₂)).trans hsub₂
    refine ⟨r, hr, hball_sub, hW.of_subset ?_ (Metric.mem_ball_self hr)⟩
    exact fun z hz ↦ ⟨hball_sub hz, Metric.ball_subset_ball (min_le_left r₁ r₂) hz⟩
  · rintro ⟨r, hr, hsub, hW⟩
    refine ⟨interior_subset hzDag, r, hr, ?_⟩
    rwa [Set.inter_eq_self_of_subset_right hsub]

/-- At an interior point `zDag ∈ interior Ω`, strict local weak efficiency on `Ω` is equivalent to
strict weak efficiency on an open ball `Metric.ball zDag r ⊆ Ω` with `r > 0`. -/
theorem isStrictLocallyWeaklyEfficient_interior_iff {n m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zDag : EuclideanSpace ℝ (Fin n)} (hzDag : zDag ∈ interior Ω) :
    IsStrictLocallyWeaklyEfficient Ω θ zDag ↔
      ∃ r > 0, Metric.ball zDag r ⊆ Ω ∧
        IsStrictWeaklyEfficient (Metric.ball zDag r) θ zDag := by
  rw [isStrictLocallyWeaklyEfficient_iff]
  constructor
  · rintro ⟨-, r₁, hr₁, hS⟩
    obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzDag)
    let r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    have hball_sub : Metric.ball zDag r ⊆ Ω :=
      (Metric.ball_subset_ball (min_le_right r₁ r₂)).trans hsub₂
    refine ⟨r, hr, hball_sub, hS.of_subset ?_ (Metric.mem_ball_self hr)⟩
    exact fun z hz ↦ ⟨hball_sub hz, Metric.ball_subset_ball (min_le_left r₁ r₂) hz⟩
  · rintro ⟨r, hr, hsub, hS⟩
    refine ⟨interior_subset hzDag, r, hr, ?_⟩
    rwa [Set.inter_eq_self_of_subset_right hsub]

/-- The local Pareto set `{z | Multiobjective.IsLocallyEfficient Ω θ z}` of locally Pareto-efficient
decisions on `Ω`. -/
@[expose, nolint defsWithUnderscore]
def localParetoSet {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | Multiobjective.IsLocallyEfficient Ω θ z}

/-- Definitional equality for `localParetoSet`. -/
theorem localParetoSet_def {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) :
    localParetoSet Ω θ = {z | Multiobjective.IsLocallyEfficient Ω θ z} := rfl

/-- Membership characterization for `localParetoSet`. -/
@[simp, grind =]
theorem mem_localParetoSet_iff {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ localParetoSet Ω θ ↔ Multiobjective.IsLocallyEfficient Ω θ z := Iff.rfl

/-- Every point of `localParetoSet Ω θ` lies in `Ω`. -/
theorem localParetoSet_subset {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) :
    localParetoSet Ω θ ⊆ Ω := fun _ hz ↦ hz.mem

/-- The global Pareto set is contained in the local Pareto set. -/
theorem paretoSet_subset_localParetoSet {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) :
    Multiobjective.paretoSet Ω θ ⊆ localParetoSet Ω θ :=
  fun _ hz ↦ hz.isLocallyEfficient

/-- Under convexity of `Ω` and each coordinate objective `θ · j`, the local and global Pareto sets
coincide. -/
theorem localParetoSet_eq_paretoSet_of_convex {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (hΩ : Convex ℝ Ω)
    (hθ : ∀ j, ConvexOn ℝ Ω (fun z ↦ θ z j)) :
    localParetoSet Ω θ = Multiobjective.paretoSet Ω θ := by
  ext z
  simp only [mem_localParetoSet_iff, Multiobjective.mem_paretoSet_iff,
    Multiobjective.isLocallyEfficient_iff_isEfficient_of_convex hΩ hθ]

/-- The local Pareto front `θ '' localParetoSet Ω θ` of objective vectors attained at locally
Pareto-efficient solutions on `Ω`. -/
@[expose, nolint defsWithUnderscore]
def localParetoFront {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) : Set (Fin m → ℝ) :=
  θ '' localParetoSet Ω θ

/-- Definitional equality for `localParetoFront`. -/
theorem localParetoFront_def {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) :
    localParetoFront Ω θ = θ '' localParetoSet Ω θ := rfl

/-- Membership characterization for `localParetoFront`. -/
@[simp, grind =]
theorem mem_localParetoFront_iff {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {y : Fin m → ℝ} :
    y ∈ localParetoFront Ω θ ↔ ∃ z, Multiobjective.IsLocallyEfficient Ω θ z ∧ θ z = y := by
  simp only [localParetoFront_def, Set.mem_image, mem_localParetoSet_iff]

/-- The global Pareto front is contained in the local Pareto front. -/
theorem paretoFront_subset_localParetoFront {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) :
    Multiobjective.paretoFront Ω θ ⊆ localParetoFront Ω θ :=
  Set.image_mono (paretoSet_subset_localParetoSet Ω θ)

/-- Under convexity of `Ω` and each coordinate objective `θ · j`, the local Pareto front coincides
with the global Pareto front. -/
theorem localParetoFront_eq_paretoFront_of_convex {n m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hΩ : Convex ℝ Ω) (hθ : ∀ j, ConvexOn ℝ Ω (fun z ↦ θ z j)) :
    localParetoFront Ω θ = Multiobjective.paretoFront Ω θ := by
  rw [localParetoFront_def, Multiobjective.paretoFront_def,
    localParetoSet_eq_paretoSet_of_convex hΩ hθ]

end EfficiencyExtensions

/-! ### Fritz John criticality, first-order necessity, and convex sufficiency -/

section FritzJohnCriticality

/-- A point `z` is Fritz John critical for the multi-objective map `θ` if there exists a nonzero
nonnegative multiplier vector `η : Fin m → ℝ` (`η ≥ 0`, `η ≠ 0`) such that
`∑ k, η k • gradient (fun w ↦ θ w k) z = 0`. -/
@[expose, nolint defsWithUnderscore]
def IsFritzJohnCritical {n m : ℕ} (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ η : Fin m → ℝ, (∀ k, 0 ≤ η k) ∧ η ≠ 0 ∧ ∑ k, η k • gradient (fun w ↦ θ w k) z = 0

/-- Definitional equality for `IsFritzJohnCritical`. -/
theorem isFritzJohnCritical_def {n m : ℕ} (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    IsFritzJohnCritical θ z =
      (∃ η : Fin m → ℝ,
        (∀ k, 0 ≤ η k) ∧ η ≠ 0 ∧ ∑ k, η k • gradient (fun w ↦ θ w k) z = 0) := rfl

/-- Logical characterization of `IsFritzJohnCritical`. -/
@[simp, grind =]
theorem isFritzJohnCritical_iff {n m : ℕ} {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} :
    IsFritzJohnCritical θ z ↔
      ∃ η : Fin m → ℝ,
        (∀ k, 0 ≤ η k) ∧ η ≠ 0 ∧ ∑ k, η k • gradient (fun w ↦ θ w k) z = 0 := Iff.rfl

/-- Equivalence between unnormalized Fritz John criticality (`η ≥ 0, η ≠ 0`) and simplex-normalized
Pareto criticality (`w ≥ 0, ∑ k, w k = 1`). -/
theorem isFritzJohnCritical_iff_isParetoCritical {n m : ℕ}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {z : EuclideanSpace ℝ (Fin n)} :
    IsFritzJohnCritical θ z ↔ Multiobjective.IsParetoCritical θ z := by
  rw [Multiobjective.isParetoCritical_iff_gradient]
  constructor
  · rintro ⟨η, hη_nn, hη_ne, hgrad⟩
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hη_ne
    have hk₀_pos : 0 < η k₀ := lt_of_le_of_ne (hη_nn k₀) (Ne.symm hk₀)
    let S : ℝ := ∑ k, η k
    have hS_pos : 0 < S :=
      Finset.sum_pos' (fun k _ ↦ hη_nn k) ⟨k₀, Finset.mem_univ k₀, hk₀_pos⟩
    refine ⟨fun k ↦ η k / S, fun k ↦ div_nonneg (hη_nn k) hS_pos.le, ?_, ?_⟩
    · rw [← Finset.sum_div, div_self hS_pos.ne']
    · have hsmul :
          (∑ k, (η k / S) • gradient (fun w ↦ θ w k) z) =
            S⁻¹ • ∑ k, η k • gradient (fun w ↦ θ w k) z := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [div_eq_inv_mul, mul_smul]
      rw [hsmul, hgrad, smul_zero]
  · rintro ⟨w, hw_nn, hw_sum, hgrad⟩
    refine ⟨w, hw_nn, ?_, hgrad⟩
    rintro rfl
    simp at hw_sum

/-- **First-order necessary condition for local weak efficiency**: if `zDag ∈ interior Ω` is locally
weakly efficient for `θ` on `Ω` and each coordinate `θ · k` is differentiable at `zDag`, then `zDag`
is Fritz John critical for `θ`. -/
theorem isFritzJohnCritical_of_isLocallyWeaklyEfficient {n m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zDag : EuclideanSpace ℝ (Fin n)} (hzDag : zDag ∈ interior Ω)
    (hloc : Multiobjective.IsLocallyWeaklyEfficient Ω θ zDag)
    (hdiff : ∀ k, DifferentiableAt ℝ (fun z ↦ θ z k) zDag) :
    IsFritzJohnCritical θ zDag := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨hz, N, hN, hWN⟩ := hloc
    exact False.elim
      (hWN.not_stronglyDominates ⟨hz, mem_of_mem_nhds hN⟩ fun k ↦ Fin.elim0 k)
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    obtain ⟨-, N, hN, hWN⟩ := hloc
    have hloc_univ : Multiobjective.IsLocallyWeaklyEfficient Set.univ θ zDag := by
      refine ⟨Set.mem_univ zDag, interior Ω ∩ N,
        Filter.inter_mem (isOpen_interior.mem_nhds hzDag) hN, ?_⟩
      refine hWN.of_subset ?_ ⟨Set.mem_univ zDag, hzDag, mem_of_mem_nhds hN⟩
      rintro z ⟨-, hzInt, hzN⟩
      exact ⟨interior_subset hzInt, hzN⟩
    exact isFritzJohnCritical_iff_isParetoCritical.mpr (hloc_univ.isParetoCritical hdiff)

/-- First-order necessary condition for global weak efficiency at an interior feasible point
`zDag ∈ interior Ω`. -/
theorem isFritzJohnCritical_of_isWeaklyEfficient {n m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zDag : EuclideanSpace ℝ (Fin n)} (hzDag : zDag ∈ interior Ω)
    (hW : Multiobjective.IsWeaklyEfficient Ω θ zDag)
    (hdiff : ∀ k, DifferentiableAt ℝ (fun z ↦ θ z k) zDag) :
    IsFritzJohnCritical θ zDag :=
  isFritzJohnCritical_of_isLocallyWeaklyEfficient hzDag hW.isLocallyWeaklyEfficient hdiff

/-- First-order necessary condition for unconstrained global weak efficiency on `Set.univ`. -/
theorem isFritzJohnCritical_of_isWeaklyEfficient_univ {n m : ℕ}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {zDag : EuclideanSpace ℝ (Fin n)}
    (hW : Multiobjective.IsWeaklyEfficient Set.univ θ zDag)
    (hdiff : ∀ k, DifferentiableAt ℝ (fun z ↦ θ z k) zDag) :
    IsFritzJohnCritical θ zDag :=
  isFritzJohnCritical_of_isWeaklyEfficient (by simp) hW hdiff

/-- First-order subgradient inequality for a function `f` that is convex on `Ω` and differentiable
at `zDag ∈ Ω`. -/
private lemma inner_gradient_sub_le_of_convexOn {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {zDag z : EuclideanSpace ℝ (Fin n)}
    (hf : ConvexOn ℝ Ω f) (hdf : DifferentiableAt ℝ f zDag) (hzDag : zDag ∈ Ω) (hz : z ∈ Ω) :
    ⟪gradient f zDag, z - zDag⟫ ≤ f z - f zDag := by
  have hγ_deriv : HasDerivAt (fun t : ℝ ↦ zDag + t • (z - zDag)) (z - zDag) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - zDag)).const_add zDag
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (zDag + t • (z - zDag)))
      (fderiv ℝ f zDag (z - zDag)) 0 :=
    hdf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ_deriv (by simp)
  have hslope := hcomp.tendsto_slope_zero_right
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ • (f (zDag + (0 + t) • (z - zDag)) - f (zDag + (0 : ℝ) • (z - zDag))) ≤
        f z - f zDag := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    have hseg : zDag + t • (z - zDag) = (1 - t) • zDag + t • z := by module
    have hconv := hf.2 hzDag hz (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    rw [← hseg] at hconv
    simp only [smul_eq_mul] at hconv
    exact (inv_mul_le_iff₀ ht0).mpr (by linarith)
  rw [inner_gradient_left]
  exact le_of_tendsto hslope hbound

/-- Strict first-order subgradient inequality for a function `f` that is strictly convex on a convex
set `Ω` and differentiable at `zDag ∈ Ω`. -/
private lemma inner_gradient_sub_lt_of_strictConvexOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {zDag z : EuclideanSpace ℝ (Fin n)} (hΩ : Convex ℝ Ω) (hf : StrictConvexOn ℝ Ω f)
    (hdf : DifferentiableAt ℝ f zDag) (hzDag : zDag ∈ Ω) (hz : z ∈ Ω) (hne : z ≠ zDag) :
    ⟪gradient f zDag, z - zDag⟫ < f z - f zDag := by
  let mid : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • zDag + (1 / 2 : ℝ) • z
  have hmidΩ : mid ∈ Ω :=
    hΩ hzDag hz (by norm_num) (by norm_num) (by norm_num)
  have hle := inner_gradient_sub_le_of_convexOn hf.convexOn hdf hzDag hmidΩ
  have hstrict : f mid < (1 / 2 : ℝ) * f zDag + (1 / 2 : ℝ) * f z := by
    simpa [mid, smul_eq_mul] using
      hf.2 hzDag hz hne.symm (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num)
  have hsub : mid - zDag = (1 / 2 : ℝ) • (z - zDag) := by
    dsimp [mid]; module
  rw [hsub, inner_smul_right] at hle
  linarith

/-- **Convex sufficiency of Fritz John criticality**: if `Ω` is convex, every coordinate objective
`θ · k` is convex on `Ω` and differentiable at `zDag ∈ Ω`, and `zDag` is Fritz John critical for
`θ`, then `zDag` is globally weakly Pareto efficient on `Ω`. -/
theorem isWeaklyEfficient_of_isFritzJohnCritical_convex {n m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zDag : EuclideanSpace ℝ (Fin n)} (hΩ : Convex ℝ Ω) (hzDag : zDag ∈ Ω)
    (hconv : ∀ k, ConvexOn ℝ Ω (fun z ↦ θ z k))
    (hdiff : ∀ k, DifferentiableAt ℝ (fun z ↦ θ z k) zDag)
    (hcrit : IsFritzJohnCritical θ zDag) :
    Multiobjective.IsWeaklyEfficient Ω θ zDag := by
  obtain ⟨η, hη_nn, hη_ne, hgrad⟩ := hcrit
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hη_ne
  have hk₀_pos : 0 < η k₀ := lt_of_le_of_ne (hη_nn k₀) (Ne.symm hk₀)
  have hconv_w : ConvexOn ℝ Ω (Multiobjective.weightedObj η θ) := by
    refine ⟨hΩ, fun x hx y hy a b ha hb hab ↦ ?_⟩
    change Multiobjective.weightedObj η θ (a • x + b • y) ≤
      a * Multiobjective.weightedObj η θ x + b * Multiobjective.weightedObj η θ y
    simp only [Multiobjective.weightedObj_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := (hconv k).2 hx hy ha hb hab
    simp only [smul_eq_mul] at hk
    nlinarith [hη_nn k]
  have hdiff_w : DifferentiableAt ℝ (Multiobjective.weightedObj η θ) zDag := by
    have hfun : Multiobjective.weightedObj η θ = fun z ↦ ∑ k, η k * θ z k := by
      ext z; exact Multiobjective.weightedObj_apply η θ z
    rw [hfun]
    exact DifferentiableAt.fun_sum fun k _ ↦ (hdiff k).const_mul (η k)
  have hgrad_w : gradient (Multiobjective.weightedObj η θ) zDag = 0 := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
    rw [toDual_gradient, Multiobjective.fderiv_weightedObj hdiff, map_zero]
    have hzero := congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) hgrad
    simpa only [map_sum, map_smul, toDual_gradient, map_zero] using hzero
  refine Multiobjective.isWeaklyEfficient_of_isMinOn_weightedObj hzDag hη_nn ⟨k₀, hk₀_pos⟩
    fun z hz ↦ ?_
  change Multiobjective.weightedObj η θ zDag ≤ Multiobjective.weightedObj η θ z
  have hle := inner_gradient_sub_le_of_convexOn hconv_w hdiff_w hzDag hz
  rw [hgrad_w, inner_zero_left] at hle
  linarith

/-- **Strict-convex sufficiency of Fritz John criticality**: if `Ω` is convex, every coordinate
objective `θ · k` is strictly convex on `Ω` and differentiable at `zDag ∈ Ω`, and `zDag` is Fritz
John critical for `θ`, then `zDag` is globally Pareto efficient on `Ω`. -/
theorem isEfficient_of_isFritzJohnCritical_strictConvex {n m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zDag : EuclideanSpace ℝ (Fin n)} (hΩ : Convex ℝ Ω) (hzDag : zDag ∈ Ω)
    (hconv : ∀ k, StrictConvexOn ℝ Ω (fun z ↦ θ z k))
    (hdiff : ∀ k, DifferentiableAt ℝ (fun z ↦ θ z k) zDag)
    (hcrit : IsFritzJohnCritical θ zDag) :
    Multiobjective.IsEfficient Ω θ zDag := by
  obtain ⟨η, hη_nn, hη_ne, hgrad⟩ := hcrit
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hη_ne
  have hk₀_pos : 0 < η k₀ := lt_of_le_of_ne (hη_nn k₀) (Ne.symm hk₀)
  refine Multiobjective.isEfficient_of_strictMinOn_weightedObj hzDag hη_nn fun z hz hne ↦ ?_
  have hzero : ⟪∑ k, η k • gradient (fun w ↦ θ w k) zDag, z - zDag⟫ = 0 := by
    rw [hgrad, inner_zero_left]
  rw [sum_inner] at hzero
  simp only [inner_smul_left, RCLike.conj_to_real] at hzero
  have hsum_lt :
      (∑ k, η k * ⟪gradient (fun w ↦ θ w k) zDag, z - zDag⟫) <
        ∑ k, η k * (θ z k - θ zDag k) :=
    Finset.sum_lt_sum
      (fun k _ ↦ mul_le_mul_of_nonneg_left
        (inner_gradient_sub_le_of_convexOn (hconv k).convexOn (hdiff k) hzDag hz) (hη_nn k))
      ⟨k₀, Finset.mem_univ k₀, mul_lt_mul_of_pos_left
        (inner_gradient_sub_lt_of_strictConvexOn hΩ (hconv k₀) (hdiff k₀) hzDag hz hne) hk₀_pos⟩
  simp only [Multiobjective.weightedObj_apply]
  have hdiff_sum :
      (∑ k, η k * (θ z k - θ zDag k)) = (∑ k, η k * θ z k) - ∑ k, η k * θ zDag k := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

end FritzJohnCriticality

/-! ### Standing assumption sets, diameter and gradient bounds, and coordinatewise gap -/

section AssumptionsAndGaps

/-- The multi-objective initial sublevel set `{z | θ z ≤ θ z0}` anchored at an initial point
`z0`. -/
@[expose, nolint defsWithUnderscore]
def sublevelSet {n m : ℕ} (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (z0 : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | θ z ≤ θ z0}

/-- Definitional equality for `sublevelSet`. -/
theorem sublevelSet_def {n m : ℕ} (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (z0 : EuclideanSpace ℝ (Fin n)) :
    sublevelSet θ z0 = {z | θ z ≤ θ z0} := rfl

/-- Membership characterization for `sublevelSet`. -/
@[simp, grind =]
theorem mem_sublevelSet_iff {n m : ℕ} {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {z0 z : EuclideanSpace ℝ (Fin n)} :
    z ∈ sublevelSet θ z0 ↔ θ z ≤ θ z0 := Iff.rfl

/-- Every anchor point `z0` belongs to `sublevelSet θ z0`. -/
theorem self_mem_sublevelSet {n m : ℕ} (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (z0 : EuclideanSpace ℝ (Fin n)) : z0 ∈ sublevelSet θ z0 :=
  mem_sublevelSet_iff.mpr le_rfl

/-- When every coordinate objective `θ · j` is continuous, `sublevelSet θ z0` is closed. -/
theorem isClosed_sublevelSet {n m : ℕ} {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hcont : ∀ j, Continuous (fun z ↦ θ z j)) (z0 : EuclideanSpace ℝ (Fin n)) :
    IsClosed (sublevelSet θ z0) := by
  have heq : sublevelSet θ z0 = ⋂ j : Fin m, {z | θ z j ≤ θ z0 j} := by
    ext z; simp [sublevelSet_def, Pi.le_def]
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_le (hcont j) continuous_const

/-- The set `θ '' {z | Multiobjective.IsLocallyWeaklyEfficient Ω θ z}` of objective vectors
attained at locally weakly Pareto-efficient solutions on `Ω`. -/
@[expose, nolint defsWithUnderscore]
def localWeakEffValues {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) : Set (Fin m → ℝ) :=
  θ '' {z | Multiobjective.IsLocallyWeaklyEfficient Ω θ z}

/-- Definitional equality for `localWeakEffValues`. -/
theorem localWeakEffValues_def {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) :
    localWeakEffValues Ω θ = θ '' {z | Multiobjective.IsLocallyWeaklyEfficient Ω θ z} := rfl

/-- Membership characterization for `localWeakEffValues`. -/
@[simp, grind =]
theorem mem_localWeakEffValues_iff {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {y : Fin m → ℝ} :
    y ∈ localWeakEffValues Ω θ ↔
      ∃ z, Multiobjective.IsLocallyWeaklyEfficient Ω θ z ∧ θ z = y := by
  simp only [localWeakEffValues_def, Set.mem_image, Set.mem_ofPred_eq]

/-- The global weak Pareto front is contained in `localWeakEffValues Ω θ`. -/
theorem weakParetoFront_subset_localWeakEffValues {n m : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) :
    Multiobjective.weakParetoFront Ω θ ⊆ localWeakEffValues Ω θ := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, hz.isLocallyWeaklyEfficient, rfl⟩

/-- Abstract normed-space helper for attaining a strictly positive maximum pairwise distance on a
compact set with nonempty interior. -/
private lemma exists_pos_max_dist_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hnt : Nontrivial E) {Ω : Set E} (hcomp : IsCompact Ω) (hint : (interior Ω).Nonempty) :
    ∃ z₁ ∈ Ω, ∃ z₂ ∈ Ω, 0 < ‖z₁ - z₂‖ ∧ ∀ w₁ ∈ Ω, ∀ w₂ ∈ Ω, ‖w₁ - w₂‖ ≤ ‖z₁ - z₂‖ := by
  obtain ⟨z₀, hz₀⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz₀)
  obtain ⟨v, hv_ne⟩ := @exists_ne E hnt 0
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let c : ℝ := r / (2 * ‖v‖)
  have hc_pos : 0 < c := div_pos hr (mul_pos two_pos hv_pos)
  let z' : E := z₀ + c • v
  have hz'Ω : z' ∈ Ω := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, show z' - z₀ = c • v by dsimp [z']; abel,
      norm_smul, Real.norm_of_nonneg hc_pos.le]
    have hmul : c * ‖v‖ = r / 2 := by dsimp [c]; field_simp
    rw [hmul]; exact half_lt_self hr
  have hz'_pos : 0 < ‖z' - z₀‖ := by
    rw [show z' - z₀ = c • v by dsimp [z']; abel, norm_smul, Real.norm_of_nonneg hc_pos.le]
    exact mul_pos hc_pos hv_pos
  have hz₀Ω : z₀ ∈ Ω := interior_subset hz₀
  have hd : Continuous (fun p : E × E ↦ ‖p.1 - p.2‖) :=
    (continuous_fst.sub continuous_snd).norm
  obtain ⟨⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩, hmax⟩ :=
    (hcomp.prod hcomp).exists_isMaxOn ⟨(z', z₀), hz'Ω, hz₀Ω⟩ hd.continuousOn
  have hmax' := isMaxOn_iff.mp hmax
  exact ⟨z₁, hz₁, z₂, hz₂, hz'_pos.trans_le (hmax' (z', z₀) ⟨hz'Ω, hz₀Ω⟩),
    fun w₁ hw₁ w₂ hw₂ ↦ hmax' (w₁, w₂) ⟨hw₁, hw₂⟩⟩

/-- On `[NeZero n]`, any compact subset `Ω ⊆ EuclideanSpace ℝ (Fin n)` with nonempty interior
attains a strictly positive maximum pairwise distance `‖z₁ - z₂‖ > 0`. -/
theorem exists_pos_max_dist_of_compact_interior_nonempty {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact Ω) (hint : (interior Ω).Nonempty) :
    ∃ z₁ ∈ Ω, ∃ z₂ ∈ Ω, 0 < ‖z₁ - z₂‖ ∧ ∀ w₁ ∈ Ω, ∀ w₂ ∈ Ω, ‖w₁ - w₂‖ ≤ ‖z₁ - z₂‖ := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨0, e.symm (fun _ ↦ 1), fun h ↦ by
      have h0 : (0 : ℝ) = 1 := by simpa using congrFun (congrArg e h) ⟨0, NeZero.pos n⟩
      norm_num at h0⟩
  exact exists_pos_max_dist_normed hnt hcomp hint

/-- On `[NeZero n]`, any compact subset `Ω ⊆ EuclideanSpace ℝ (Fin n)` with nonempty interior has a
finite positive diameter bound `K > 0` with `0 < max_{z₁, z₂ ∈ Ω} ‖z₁ - z₂‖ ≤ K`. -/
theorem exists_diam_bound_of_compact_interior_nonempty {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hcomp : IsCompact Ω) (hint : (interior Ω).Nonempty) :
    ∃ K > 0, (∃ z₁ ∈ Ω, ∃ z₂ ∈ Ω, 0 < ‖z₁ - z₂‖) ∧ ∀ w₁ ∈ Ω, ∀ w₂ ∈ Ω, ‖w₁ - w₂‖ ≤ K := by
  obtain ⟨z₁, hz₁, z₂, hz₂, hpos, hmax⟩ :=
    exists_pos_max_dist_of_compact_interior_nonempty hcomp hint
  exact ⟨‖z₁ - z₂‖, hpos, ⟨z₁, hz₁, z₂, hz₂, hpos⟩, hmax⟩

/-- Continuity helper for the Euclidean gradient of a `C¹` scalar function. -/
private lemma continuous_gradient_of_contDiff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) : Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
    (hf.continuous_fderiv one_ne_zero)

/-- For continuously differentiable coordinate objectives `θ · j` (`ContDiff ℝ 1`) on a compact set
`Ω`, there exists a uniform positive constant `M > 0` bounding all gradient norms on `Ω`. -/
theorem exists_grad_bound_of_compact_contDiff {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompact Ω) {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hC1 : ∀ j, ContDiff ℝ 1 (fun z ↦ θ z j)) :
    ∃ M > 0, ∀ j, ∀ z ∈ Ω, ‖gradient (fun w ↦ θ w j) z‖ ≤ M := by
  choose B hB using fun j : Fin m ↦
    hcomp.bddAbove_image (continuous_gradient_of_contDiff (hC1 j)).norm.continuousOn
  let M : ℝ := 1 + ∑ j : Fin m, max (B j) 0
  have hM_pos : 0 < M :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ ↦ le_max_right _ _)
  refine ⟨M, hM_pos, fun j z hz ↦ ?_⟩
  have hzB : ‖gradient (fun w ↦ θ w j) z‖ ≤ max (B j) 0 :=
    (hB j ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  have hsum : max (B j) 0 ≤ ∑ k : Fin m, max (B k) 0 :=
    Finset.single_le_sum (fun k _ ↦ le_max_right (B k) 0) (Finset.mem_univ j)
  dsimp [M]; linarith

/-- When `Ω` is compact, each `θ · j` is `C¹`, and each gradient `gradient (θ · j)` is nonzero at
some point of `Ω`, every `‖gradient (θ · j) ·‖` attains a strictly positive maximum on `Ω` bounded
above by a uniform constant `M > 0`. -/
theorem exists_pos_max_grad_of_compact_contDiff {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompact Ω) {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hC1 : ∀ j, ContDiff ℝ 1 (fun z ↦ θ z j))
    (hnz : ∀ j, ∃ z ∈ Ω, gradient (fun w ↦ θ w j) z ≠ 0) :
    ∃ M > 0, ∀ j, ∃ zMax ∈ Ω,
      IsMaxOn (fun z ↦ ‖gradient (fun w ↦ θ w j) z‖) Ω zMax ∧
      0 < ‖gradient (fun w ↦ θ w j) zMax‖ ∧
      ‖gradient (fun w ↦ θ w j) zMax‖ ≤ M := by
  obtain ⟨M, hM_pos, hM_bound⟩ := exists_grad_bound_of_compact_contDiff hcomp hC1
  refine ⟨M, hM_pos, fun j ↦ ?_⟩
  obtain ⟨z₀, hz₀Ω, hz₀_ne⟩ := hnz j
  obtain ⟨zMax, hzMaxΩ, hzMax⟩ := hcomp.exists_isMaxOn ⟨z₀, hz₀Ω⟩
    (continuous_gradient_of_contDiff (hC1 j)).norm.continuousOn
  exact ⟨zMax, hzMaxΩ, hzMax,
    (norm_pos_iff.mpr hz₀_ne).trans_le (hzMax hz₀Ω), hM_bound j zMax hzMaxΩ⟩

/-- Coordinatewise positive-gap condition on `τ : ℝ` over `localWeakEffValues Ω θ`: `0 < τ` and for
all `y₁, y₂ ∈ localWeakEffValues Ω θ` and `j : Fin m`, `y₂ j < y₁ j` implies `τ < y₁ j - y₂ j`. -/
@[expose, nolint defsWithUnderscore]
def IsCoordGapTau {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (τ : ℝ) : Prop :=
  0 < τ ∧ ∀ y₁ ∈ localWeakEffValues Ω θ, ∀ y₂ ∈ localWeakEffValues Ω θ,
    ∀ j, y₂ j < y₁ j → τ < y₁ j - y₂ j

/-- Definitional equality for `IsCoordGapTau`. -/
theorem isCoordGapTau_def {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (τ : ℝ) :
    IsCoordGapTau Ω θ τ =
      (0 < τ ∧ ∀ y₁ ∈ localWeakEffValues Ω θ, ∀ y₂ ∈ localWeakEffValues Ω θ,
        ∀ j, y₂ j < y₁ j → τ < y₁ j - y₂ j) := rfl

/-- Logical characterization of `IsCoordGapTau`. -/
@[simp, grind =]
theorem isCoordGapTau_iff {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {τ : ℝ} :
    IsCoordGapTau Ω θ τ ↔
      0 < τ ∧ ∀ y₁ ∈ localWeakEffValues Ω θ, ∀ y₂ ∈ localWeakEffValues Ω θ,
        ∀ j, y₂ j < y₁ j → τ < y₁ j - y₂ j := Iff.rfl

/-- Positivity projection for `IsCoordGapTau`. -/
theorem IsCoordGapTau.pos {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {τ : ℝ}
    (hτ : IsCoordGapTau Ω θ τ) : 0 < τ := hτ.1

/-- Under `IsCoordGapTau Ω θ τ`, any strict coordinate improvement `θ zDag2 j < θ zDag j` between
two locally weakly efficient solutions improves by strictly more than `τ`. -/
theorem IsCoordGapTau.lt_sub_of_lt {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {τ : ℝ} (hτ : IsCoordGapTau Ω θ τ)
    {zDag zDag2 : EuclideanSpace ℝ (Fin n)}
    (hz1 : Multiobjective.IsLocallyWeaklyEfficient Ω θ zDag)
    (hz2 : Multiobjective.IsLocallyWeaklyEfficient Ω θ zDag2)
    {j : Fin m} (hlt : θ zDag2 j < θ zDag j) :
    θ zDag2 j < θ zDag j - τ := by
  have hgap := hτ.2 (θ zDag) ⟨zDag, hz1, rfl⟩ (θ zDag2) ⟨zDag2, hz2, rfl⟩ j hlt
  linarith

/-- Whenever `localWeakEffValues Ω θ` is finite, there exists a valid coordinatewise gap parameter
`τ > 0` satisfying `IsCoordGapTau Ω θ τ`. -/
theorem exists_isCoordGapTau_of_finite {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (hfin : (localWeakEffValues Ω θ).Finite) :
    ∃ τ, IsCoordGapTau Ω θ τ := by
  classical
  let V : Finset (Fin m → ℝ) := hfin.toFinset
  let gaps : Finset ℝ :=
    (((V ×ˢ V) ×ˢ (Finset.univ : Finset (Fin m))).image
      (fun p ↦ p.1.1 p.2 - p.1.2 p.2)).filter (0 < ·)
  by_cases hne : gaps.Nonempty
  · let dMin : ℝ := gaps.min' hne
    have hdMin_mem : dMin ∈ gaps := gaps.min'_mem hne
    have hdMin_pos : 0 < dMin := (Finset.mem_filter.mp hdMin_mem).2
    refine ⟨dMin / 2, half_pos hdMin_pos, fun y₁ hy₁ y₂ hy₂ j hlt ↦ ?_⟩
    have hmem : y₁ j - y₂ j ∈ gaps := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ?_, sub_pos.mpr hlt⟩
      exact ⟨((y₁, y₂), j),
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hfin.mem_toFinset.mpr hy₁,
          hfin.mem_toFinset.mpr hy₂⟩, Finset.mem_univ j⟩, rfl⟩
    exact (half_lt_self hdMin_pos).trans_le (gaps.min'_le _ hmem)
  · refine ⟨1, one_pos, fun y₁ hy₁ y₂ hy₂ j hlt ↦ ?_⟩
    exfalso
    apply hne
    refine ⟨y₁ j - y₂ j, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ?_, sub_pos.mpr hlt⟩⟩
    exact ⟨((y₁, y₂), j),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hfin.mem_toFinset.mpr hy₁,
        hfin.mem_toFinset.mpr hy₂⟩, Finset.mem_univ j⟩, rfl⟩

end AssumptionsAndGaps

/-! ### Basin complement, descent directions, and multi-objective global descent functions -/

section BasinAndMOGDF

/-- The interior non-dominating region
`{z ∈ interior Ω | z ≠ zDag ∧ ∃ j, θ zDag j ≤ θ z j}` relative to a reference point `zDag`. -/
@[expose, nolint defsWithUnderscore]
def basinHat {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zDag : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z ∈ interior Ω | z ≠ zDag ∧ ∃ j, θ zDag j ≤ θ z j}

/-- Definitional equality for `basinHat`. -/
theorem basinHat_def {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zDag : EuclideanSpace ℝ (Fin n)) :
    basinHat Ω θ zDag = {z ∈ interior Ω | z ≠ zDag ∧ ∃ j, θ zDag j ≤ θ z j} := rfl

/-- Membership characterization for `basinHat`. -/
@[simp, grind =]
theorem mem_basinHat_iff {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {zDag z : EuclideanSpace ℝ (Fin n)} :
    z ∈ basinHat Ω θ zDag ↔ z ∈ interior Ω ∧ z ≠ zDag ∧ ∃ j, θ zDag j ≤ θ z j := Iff.rfl

/-- Every point of `basinHat Ω θ zDag` belongs to `interior Ω`. -/
theorem basinHat_subset_interior {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zDag : EuclideanSpace ℝ (Fin n)) :
    basinHat Ω θ zDag ⊆ interior Ω := fun _ hz ↦ hz.1

/-- Every point of `basinHat Ω θ zDag` belongs to `Ω`. -/
theorem basinHat_subset {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zDag : EuclideanSpace ℝ (Fin n)) :
    basinHat Ω θ zDag ⊆ Ω :=
  (basinHat_subset_interior Ω θ zDag).trans interior_subset

/-- The anchor `zDag` never belongs to `basinHat Ω θ zDag`. -/
theorem notMem_basinHat_self {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zDag : EuclideanSpace ℝ (Fin n)) :
    zDag ∉ basinHat Ω θ zDag := fun h ↦ h.2.1 rfl

/-- Characterization of `basinHat Ω θ zDag` via negation of strong dominance
`¬ Multiobjective.StronglyDominates (θ z) (θ zDag)`. -/
theorem mem_basinHat_iff_not_stronglyDominates {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {zDag z : EuclideanSpace ℝ (Fin n)} :
    z ∈ basinHat Ω θ zDag ↔
      z ∈ interior Ω ∧ z ≠ zDag ∧ ¬ Multiobjective.StronglyDominates (θ z) (θ zDag) := by
  simp only [mem_basinHat_iff, Multiobjective.stronglyDominates_iff, not_forall, not_lt]

/-- If `Metric.ball zDag r ⊆ Ω` and `zDag` is weakly efficient on `Metric.ball zDag r`, then every
punctured-ball point `z ∈ Metric.ball zDag r` (`z ≠ zDag`) belongs to `basinHat Ω θ zDag`. -/
theorem mem_basinHat_of_mem_ball_of_isWeaklyEfficient {n m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zDag z : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hsub : Metric.ball zDag r ⊆ Ω)
    (hW : Multiobjective.IsWeaklyEfficient (Metric.ball zDag r) θ zDag)
    (hz : z ∈ Metric.ball zDag r) (hne : z ≠ zDag) :
    z ∈ basinHat Ω θ zDag :=
  mem_basinHat_iff_not_stronglyDominates.mpr
    ⟨interior_maximal hsub Metric.isOpen_ball hz, hne, hW.not_stronglyDominates hz⟩

/-- A vector `s` is a simultaneous multi-objective descent direction for `G` at `z` if
`⟪s, gradient (fun w ↦ G w j) z⟫ < 0` for every objective index `j : Fin m`. -/
@[expose, nolint defsWithUnderscore]
def IsDescentDirection {n m : ℕ} (G : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (z s : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ j : Fin m, ⟪s, gradient (fun w ↦ G w j) z⟫ < 0

/-- Definitional equality for `IsDescentDirection`. -/
theorem isDescentDirection_def {n m : ℕ} (G : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (z s : EuclideanSpace ℝ (Fin n)) :
    IsDescentDirection G z s = ∀ j : Fin m, ⟪s, gradient (fun w ↦ G w j) z⟫ < 0 := rfl

/-- Logical characterization of `IsDescentDirection`. -/
@[simp, grind =]
theorem isDescentDirection_iff {n m : ℕ} {G : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {z s : EuclideanSpace ℝ (Fin n)} :
    IsDescentDirection G z s ↔ ∀ j : Fin m, ⟪s, gradient (fun w ↦ G w j) z⟫ < 0 := Iff.rfl

/-- Any point admitting a multi-objective descent direction `s` for `G` cannot be Fritz John
critical for `G`. -/
theorem not_isFritzJohnCritical_of_isDescentDirection {n m : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {z s : EuclideanSpace ℝ (Fin n)}
    (hdesc : IsDescentDirection G z s) : ¬ IsFritzJohnCritical G z := by
  rintro ⟨η, hη_nn, hη_ne, hgrad⟩
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hη_ne
  have hk₀_pos : 0 < η k₀ := lt_of_le_of_ne (hη_nn k₀) (Ne.symm hk₀)
  have hzero : ⟪s, ∑ k, η k • gradient (fun w ↦ G w k) z⟫ = 0 := by
    rw [hgrad, inner_zero_right]
  rw [inner_sum] at hzero
  simp only [inner_smul_right] at hzero
  have hlt : (∑ k, η k * ⟪s, gradient (fun w ↦ G w k) z⟫) < ∑ _k : Fin m, (0 : ℝ) :=
    Finset.sum_lt_sum
      (fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hη_nn k) (hdesc k).le)
      ⟨k₀, Finset.mem_univ k₀, mul_neg_of_pos_of_neg hk₀_pos (hdesc k₀)⟩
  rw [Finset.sum_const_zero] at hlt
  linarith

/-- `G` is a multi-objective global descent function of `θ` on `Ω` at `zDag` if:
1. `zDag` is a local weak efficient solution of `-G` on `Ω`;
2. `G` has no Fritz John critical points in `basinHat Ω θ zDag`; and
3. for every interior locally weakly efficient solution `zDag2 ∈ interior Ω` of `θ` strongly
   dominating `θ zDag`, there exists `ε > 0` with `Metric.ball zDag2 ε ⊆ Ω`, all points of
   `Metric.ball zDag2 ε` strongly dominating `θ zDag`, and `G` admitting a locally weakly efficient
   solution `z' ∈ Metric.ball zDag2 ε` on `Ω`. -/
@[expose, nolint defsWithUnderscore]
def IsMOGDF {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zDag : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) : Prop :=
  Multiobjective.IsLocallyWeaklyEfficient Ω (-G) zDag ∧
    (∀ z ∈ basinHat Ω θ zDag, ¬ IsFritzJohnCritical G z) ∧
    (∀ zDag2 ∈ interior Ω, Multiobjective.IsLocallyWeaklyEfficient Ω θ zDag2 →
      Multiobjective.StronglyDominates (θ zDag2) (θ zDag) →
      ∃ ε > 0, Metric.ball zDag2 ε ⊆ Ω ∧
        (∀ z ∈ Metric.ball zDag2 ε, Multiobjective.StronglyDominates (θ z) (θ zDag)) ∧
        ∃ z' ∈ Metric.ball zDag2 ε, Multiobjective.IsLocallyWeaklyEfficient Ω G z')

/-- Definitional equality for `IsMOGDF`. -/
theorem isMOGDF_def {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zDag : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) :
    IsMOGDF Ω θ zDag G =
      (Multiobjective.IsLocallyWeaklyEfficient Ω (-G) zDag ∧
        (∀ z ∈ basinHat Ω θ zDag, ¬ IsFritzJohnCritical G z) ∧
        (∀ zDag2 ∈ interior Ω, Multiobjective.IsLocallyWeaklyEfficient Ω θ zDag2 →
          Multiobjective.StronglyDominates (θ zDag2) (θ zDag) →
          ∃ ε > 0, Metric.ball zDag2 ε ⊆ Ω ∧
            (∀ z ∈ Metric.ball zDag2 ε, Multiobjective.StronglyDominates (θ z) (θ zDag)) ∧
            ∃ z' ∈ Metric.ball zDag2 ε, Multiobjective.IsLocallyWeaklyEfficient Ω G z')) := rfl

/-- Logical characterization of `IsMOGDF`. -/
@[simp, grind =]
theorem isMOGDF_iff {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {zDag : EuclideanSpace ℝ (Fin n)}
    {G : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} :
    IsMOGDF Ω θ zDag G ↔
      Multiobjective.IsLocallyWeaklyEfficient Ω (-G) zDag ∧
        (∀ z ∈ basinHat Ω θ zDag, ¬ IsFritzJohnCritical G z) ∧
        (∀ zDag2 ∈ interior Ω, Multiobjective.IsLocallyWeaklyEfficient Ω θ zDag2 →
          Multiobjective.StronglyDominates (θ zDag2) (θ zDag) →
          ∃ ε > 0, Metric.ball zDag2 ε ⊆ Ω ∧
            (∀ z ∈ Metric.ball zDag2 ε, Multiobjective.StronglyDominates (θ z) (θ zDag)) ∧
            ∃ z' ∈ Metric.ball zDag2 ε, Multiobjective.IsLocallyWeaklyEfficient Ω G z') := Iff.rfl

/-- First condition projection for `IsMOGDF`. -/
theorem IsMOGDF.c1 {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {zDag : EuclideanSpace ℝ (Fin n)}
    {G : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (h : IsMOGDF Ω θ zDag G) :
    Multiobjective.IsLocallyWeaklyEfficient Ω (-G) zDag := h.1

/-- Second condition projection for `IsMOGDF`. -/
theorem IsMOGDF.c2 {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {zDag : EuclideanSpace ℝ (Fin n)}
    {G : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (h : IsMOGDF Ω θ zDag G) :
    ∀ z ∈ basinHat Ω θ zDag, ¬ IsFritzJohnCritical G z := h.2.1

/-- Third condition projection for `IsMOGDF`. -/
theorem IsMOGDF.c3 {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {zDag : EuclideanSpace ℝ (Fin n)}
    {G : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (h : IsMOGDF Ω θ zDag G) :
    ∀ zDag2 ∈ interior Ω, Multiobjective.IsLocallyWeaklyEfficient Ω θ zDag2 →
      Multiobjective.StronglyDominates (θ zDag2) (θ zDag) →
      ∃ ε > 0, Metric.ball zDag2 ε ⊆ Ω ∧
        (∀ z ∈ Metric.ball zDag2 ε, Multiobjective.StronglyDominates (θ z) (θ zDag)) ∧
        ∃ z' ∈ Metric.ball zDag2 ε, Multiobjective.IsLocallyWeaklyEfficient Ω G z' := h.2.2

/-- Variant of `IsMOGDF` in which the third condition quantifies over strict locally weakly
efficient superior solutions `IsStrictLocallyWeaklyEfficient Ω θ zDag2`. -/
@[expose, nolint defsWithUnderscore]
def IsMOGDFStrict {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zDag : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) : Prop :=
  Multiobjective.IsLocallyWeaklyEfficient Ω (-G) zDag ∧
    (∀ z ∈ basinHat Ω θ zDag, ¬ IsFritzJohnCritical G z) ∧
    (∀ zDag2 ∈ interior Ω, IsStrictLocallyWeaklyEfficient Ω θ zDag2 →
      Multiobjective.StronglyDominates (θ zDag2) (θ zDag) →
      ∃ ε > 0, Metric.ball zDag2 ε ⊆ Ω ∧
        (∀ z ∈ Metric.ball zDag2 ε, Multiobjective.StronglyDominates (θ z) (θ zDag)) ∧
        ∃ z' ∈ Metric.ball zDag2 ε, Multiobjective.IsLocallyWeaklyEfficient Ω G z')

/-- Definitional equality for `IsMOGDFStrict`. -/
theorem isMOGDFStrict_def {n m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (zDag : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) :
    IsMOGDFStrict Ω θ zDag G =
      (Multiobjective.IsLocallyWeaklyEfficient Ω (-G) zDag ∧
        (∀ z ∈ basinHat Ω θ zDag, ¬ IsFritzJohnCritical G z) ∧
        (∀ zDag2 ∈ interior Ω, IsStrictLocallyWeaklyEfficient Ω θ zDag2 →
          Multiobjective.StronglyDominates (θ zDag2) (θ zDag) →
          ∃ ε > 0, Metric.ball zDag2 ε ⊆ Ω ∧
            (∀ z ∈ Metric.ball zDag2 ε, Multiobjective.StronglyDominates (θ z) (θ zDag)) ∧
            ∃ z' ∈ Metric.ball zDag2 ε, Multiobjective.IsLocallyWeaklyEfficient Ω G z')) := rfl

/-- Logical characterization of `IsMOGDFStrict`. -/
@[simp, grind =]
theorem isMOGDFStrict_iff {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {zDag : EuclideanSpace ℝ (Fin n)}
    {G : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} :
    IsMOGDFStrict Ω θ zDag G ↔
      Multiobjective.IsLocallyWeaklyEfficient Ω (-G) zDag ∧
        (∀ z ∈ basinHat Ω θ zDag, ¬ IsFritzJohnCritical G z) ∧
        (∀ zDag2 ∈ interior Ω, IsStrictLocallyWeaklyEfficient Ω θ zDag2 →
          Multiobjective.StronglyDominates (θ zDag2) (θ zDag) →
          ∃ ε > 0, Metric.ball zDag2 ε ⊆ Ω ∧
            (∀ z ∈ Metric.ball zDag2 ε, Multiobjective.StronglyDominates (θ z) (θ zDag)) ∧
            ∃ z' ∈ Metric.ball zDag2 ε, Multiobjective.IsLocallyWeaklyEfficient Ω G z') := Iff.rfl

/-- First condition projection for `IsMOGDFStrict`. -/
theorem IsMOGDFStrict.c1 {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {zDag : EuclideanSpace ℝ (Fin n)}
    {G : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (h : IsMOGDFStrict Ω θ zDag G) :
    Multiobjective.IsLocallyWeaklyEfficient Ω (-G) zDag := h.1

/-- Second condition projection for `IsMOGDFStrict`. -/
theorem IsMOGDFStrict.c2 {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {zDag : EuclideanSpace ℝ (Fin n)}
    {G : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (h : IsMOGDFStrict Ω θ zDag G) :
    ∀ z ∈ basinHat Ω θ zDag, ¬ IsFritzJohnCritical G z := h.2.1

/-- Third condition projection for `IsMOGDFStrict`. -/
theorem IsMOGDFStrict.c3 {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {zDag : EuclideanSpace ℝ (Fin n)}
    {G : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (h : IsMOGDFStrict Ω θ zDag G) :
    ∀ zDag2 ∈ interior Ω, IsStrictLocallyWeaklyEfficient Ω θ zDag2 →
      Multiobjective.StronglyDominates (θ zDag2) (θ zDag) →
      ∃ ε > 0, Metric.ball zDag2 ε ⊆ Ω ∧
        (∀ z ∈ Metric.ball zDag2 ε, Multiobjective.StronglyDominates (θ z) (θ zDag)) ∧
        ∃ z' ∈ Metric.ball zDag2 ε, Multiobjective.IsLocallyWeaklyEfficient Ω G z' := h.2.2

/-- Every multi-objective global descent function (`IsMOGDF`) satisfies `IsMOGDFStrict`. -/
theorem IsMOGDF.isMOGDFStrict {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {zDag : EuclideanSpace ℝ (Fin n)}
    {G : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (h : IsMOGDF Ω θ zDag G) :
    IsMOGDFStrict Ω θ zDag G := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨hz, N, hN, hWN⟩ := h.1
    exact False.elim
      (hWN.not_stronglyDominates ⟨hz, mem_of_mem_nhds hN⟩ fun k ↦ Fin.elim0 k)
  · have : NeZero m := ⟨hm.ne'⟩
    exact ⟨h.c1, h.c2, fun zDag2 hz2 hstrict hdom ↦
      h.c3 zDag2 hz2 hstrict.isLocallyWeaklyEfficient hdom⟩

/-- Equivalence between `IsMOGDF` and `IsMOGDFStrict` whenever every interior locally weakly
efficient solution strongly dominating `θ zDag` is strict locally weakly efficient. -/
theorem isMOGDF_iff_isMOGDFStrict_of_forall_strict {n m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {zDag : EuclideanSpace ℝ (Fin n)} {G : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hstrict_all : ∀ zDag2 ∈ interior Ω,
      Multiobjective.IsLocallyWeaklyEfficient Ω θ zDag2 →
      Multiobjective.StronglyDominates (θ zDag2) (θ zDag) →
      IsStrictLocallyWeaklyEfficient Ω θ zDag2) :
    IsMOGDF Ω θ zDag G ↔ IsMOGDFStrict Ω θ zDag G :=
  ⟨IsMOGDF.isMOGDFStrict, fun h ↦
    ⟨h.c1, h.c2, fun zDag2 hz2 hloc hdom ↦ h.c3 zDag2 hz2 (hstrict_all zDag2 hz2 hloc hdom) hdom⟩⟩

end BasinAndMOGDF

/-! ### Non-dominated Pareto-front filtering -/

section ParetoFrontFiltering

/-- **Exact Pareto-front recovery by non-dominated filtering of the weak Pareto front**: on a
compact feasible set `Ω` with continuous coordinate objectives on `Ω` and `[NeZero m]`, eliminating
dominated objective vectors from `Multiobjective.weakParetoFront Ω θ` recovers
`Multiobjective.paretoFront Ω θ`. -/
theorem paretoFront_eq_paretoSet_weakParetoFront {n m : ℕ} [NeZero m]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hcomp : IsCompact Ω) (hcont : ∀ j, ContinuousOn (fun z ↦ θ z j) Ω) :
    Multiobjective.paretoSet (Multiobjective.weakParetoFront Ω θ) id =
      Multiobjective.paretoFront Ω θ := by
  ext y
  simp only [Multiobjective.mem_paretoSet_iff]
  constructor
  · intro hy
    obtain ⟨z₀, hz₀W, hz₀_eq⟩ := Multiobjective.mem_weakParetoFront_iff.mp hy.mem
    let F : Set (EuclideanSpace ℝ (Fin n)) := {z ∈ Ω | θ z ≤ y}
    have hF_sub : F ⊆ Ω := fun _ hz ↦ hz.1
    have hF_ne : F.Nonempty := ⟨z₀, hz₀W.mem, hz₀_eq.le⟩
    have hθ_cont : ContinuousOn θ Ω := continuousOn_pi.mpr hcont
    obtain ⟨C, hC_closed, hC_eq⟩ :=
      continuousOn_iff_isClosed.mp hθ_cont (Set.Iic y) isClosed_Iic
    have hF_eq : F = C ∩ Ω := by
      ext z
      have hmem := Set.ext_iff.mp hC_eq z
      simp only [F, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic] at hmem ⊢
      exact ⟨fun ⟨hzΩ, hzy⟩ ↦ (hmem.mp ⟨hzy, hzΩ⟩), fun hCΩ ↦ ⟨hCΩ.2, (hmem.mpr hCΩ).1⟩⟩
    have hF_comp : IsCompact F := by
      rw [hF_eq]
      exact hcomp.of_isClosed_subset (hC_closed.inter hcomp.isClosed) Set.inter_subset_right
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := Multiobjective.weightedObj (fun _ ↦ (1 : ℝ)) θ
    have hφ_cont : ContinuousOn φ Ω := by
      have hsum_cont : ∀ s : Finset (Fin m),
          Continuous (fun v : Fin m → ℝ ↦ ∑ j ∈ s, 1 * v j) := fun s ↦ by
        classical
        refine Finset.induction_on s continuous_const fun j s hj ih ↦ ?_
        have hstep : Continuous (((fun _ : Fin m → ℝ ↦ (1 : ℝ)) * fun v ↦ v j) +
            fun v ↦ ∑ i ∈ s, 1 * v i) :=
          (continuous_const.mul (continuous_apply j)).add ih
        convert hstep using 1
        ext v; simp [Finset.sum_insert hj]
      exact (hsum_cont Finset.univ).comp_continuousOn hθ_cont
    obtain ⟨zStar, hzStarF, hzStar_min⟩ :=
      hF_comp.exists_isMinOn hF_ne (hφ_cont.mono hF_sub)
    have hzStar_eff : Multiobjective.IsEfficient Ω θ zStar := by
      refine Multiobjective.isEfficient_iff.mpr ⟨hzStarF.1, fun z hzΩ hlt ↦ ?_⟩
      have hzF : z ∈ F := ⟨hzΩ, hlt.le.trans hzStarF.2⟩
      have hle_φ : φ zStar ≤ φ z := hzStar_min hzF
      have hlt_φ : φ z < φ zStar :=
        Multiobjective.weightedObj_strictMono_of_pos (fun _ ↦ one_pos) hlt
      exact not_lt_of_ge hle_φ hlt_φ
    have hzStar_wpf : θ zStar ∈ Multiobjective.weakParetoFront Ω θ :=
      ⟨zStar, hzStar_eff.isWeaklyEfficient, rfl⟩
    have heq : θ zStar = y := by
      by_contra hne
      exact hy.not_lt hzStar_wpf (lt_of_le_of_ne hzStarF.2 hne)
    exact ⟨zStar, hzStar_eff, heq⟩
  · rintro ⟨zStar, hzStar_eff, rfl⟩
    refine Multiobjective.isEfficient_iff.mpr
      ⟨⟨zStar, hzStar_eff.isWeaklyEfficient, rfl⟩, ?_⟩
    rintro _ ⟨z, hzW, rfl⟩ hlt
    exact hzStar_eff.not_lt hzW.mem hlt

/-- Non-dominated filtering of the objective image `θ '' F` of any candidate decision archive `F`
equals `Multiobjective.paretoFront F θ`. -/
theorem paretoSet_image_eq_paretoFront {n m : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} :
    Multiobjective.paretoSet (θ '' F) id = Multiobjective.paretoFront F θ := by
  ext y
  simp only [Multiobjective.mem_paretoSet_iff, Multiobjective.mem_paretoFront_iff]
  constructor
  · intro hy
    obtain ⟨z, hzF, rfl⟩ := hy.mem
    exact ⟨z, (Multiobjective.isEfficient_image_iff (J := id) hzF).mp hy, rfl⟩
  · rintro ⟨z, hzEff, rfl⟩
    exact (Multiobjective.isEfficient_image_iff (J := id) hzEff.mem).mpr hzEff

end ParetoFrontFiltering

/-! ### Benchmark witnesses and gap-condition sharpness -/

section BenchmarkWitnesses

/-- Sharpness witness for the coordinatewise gap condition on `Fin 2 → ℝ`: two distinct locally
weakly efficient objective vectors `y₁ = ![1 / 2, 0]` and `y₂ = ![0, 2]` on a compact subset of
`EuclideanSpace ℝ (Fin 2)` satisfy `1 < ‖y₁ - y₂‖` (for `τ = 1`), yet `y₂ 0 < y₁ 0` while
`¬ (y₂ 0 < y₁ 0 - 1)`. -/
theorem exists_distinct_values_norm_gt_tau_not_coord_lt :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (θ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
      (y₁ y₂ : Fin 2 → ℝ),
      IsCompact Ω ∧ (localWeakEffValues Ω θ).Finite ∧
      y₁ ∈ localWeakEffValues Ω θ ∧ y₂ ∈ localWeakEffValues Ω θ ∧ y₁ ≠ y₂ ∧
      (∀ u ∈ localWeakEffValues Ω θ, ∀ v ∈ localWeakEffValues Ω θ, u ≠ v →
        (1 : ℝ) < ‖u - v‖) ∧
      y₂ 0 < y₁ 0 ∧ ¬ y₂ 0 < y₁ 0 - 1 := by
  let z₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let z₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {z₁, z₂}
  let θ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun z ↦ ![z 0 / 2, 2 * z 1]
  have hz₁_ne_z₂ : z₁ ≠ z₂ := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [z₁, z₂] at h0
  have hθ₁ : θ z₁ = ![1 / 2, 0] := by
    ext j; fin_cases j <;> simp [θ, z₁]
  have hθ₂ : θ z₂ = ![0, 2] := by
    ext j; fin_cases j <;> simp [θ, z₂]
  have hz₁_eff : Multiobjective.IsLocallyWeaklyEfficient Ω θ z₁ := by
    refine (Multiobjective.isWeaklyEfficient_of_isMinOn_coord 1 (Set.mem_insert z₁ _) ?_)
      |>.isLocallyWeaklyEfficient
    rintro z (rfl | rfl) <;> simp [hθ₁, hθ₂]
  have hz₂_eff : Multiobjective.IsLocallyWeaklyEfficient Ω θ z₂ := by
    refine (Multiobjective.isWeaklyEfficient_of_isMinOn_coord 0
      (Set.mem_insert_of_mem z₁ rfl) ?_).isLocallyWeaklyEfficient
    rintro z (rfl | rfl) <;> simp [hθ₁, hθ₂]
  have hfinΩ : Ω.Finite := (Set.finite_singleton z₂).insert z₁
  have hsub : localWeakEffValues Ω θ ⊆ {θ z₁, θ z₂} := by
    rintro _ ⟨z, hz, rfl⟩
    rcases hz.mem with rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
  have hnorm_pair : (1 : ℝ) < ‖θ z₁ - θ z₂‖ := by
    have hle : |θ z₁ 1 - θ z₂ 1| ≤ ‖θ z₁ - θ z₂‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (θ z₁ - θ z₂) (1 : Fin 2)
    have habs : |θ z₁ 1 - θ z₂ 1| = 2 := by rw [hθ₁, hθ₂]; norm_num
    linarith
  refine ⟨Ω, θ, θ z₁, θ z₂, hfinΩ.isCompact,
    ((Set.finite_singleton (θ z₂)).insert (θ z₁)).subset hsub,
    ⟨z₁, hz₁_eff, rfl⟩, ⟨z₂, hz₂_eff, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro heq
    have h0 := congrFun heq 0
    rw [hθ₁, hθ₂] at h0; norm_num at h0
  · intro u hu v hv huv
    rcases hsub hu with rfl | rfl <;> rcases hsub hv with rfl | rfl
    · exact False.elim (huv rfl)
    · exact hnorm_pair
    · rwa [norm_sub_rev]
    · exact False.elim (huv rfl)
  · rw [hθ₁, hθ₂]; norm_num
  · rw [hθ₁, hθ₂]; norm_num

/-- Non-degenerate benchmark witness on `EuclideanSpace ℝ (Fin 2)` with `m = 2` objectives
simultaneously inhabiting `IsIdealSolution`, `IsStrictWeaklyEfficient`,
`IsStrictLocallyWeaklyEfficient`, `IsFritzJohnCritical`, `IsCoordGapTau`, and `IsMOGDF` on a
compact convex feasible set with nonempty interior. -/
theorem isMOGDF_quadratic_benchmark :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
    let θ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun z _ ↦ ‖z‖ ^ 2
    let G : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun z _ ↦ -‖z‖ ^ 2
    (IsCompact Ω ∧ (interior Ω).Nonempty) ∧
      IsIdealSolution Ω θ 0 ∧
      IsStrictWeaklyEfficient Ω θ 0 ∧
      IsStrictLocallyWeaklyEfficient Ω θ 0 ∧
      IsFritzJohnCritical θ 0 ∧
      IsCoordGapTau Ω θ 1 ∧
      IsMOGDF Ω θ 0 G := by
  intro Ω θ G
  have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior Ω := by
    have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 ⊆ Ω := Metric.ball_subset_closedBall
    exact interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self two_pos)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω := interior_subset h0_int
  have hideal : IsIdealSolution Ω θ 0 :=
    ⟨h0_mem, fun j z _ ↦ by change θ 0 j ≤ θ z j; simp [θ]⟩
  have hstrict : IsStrictWeaklyEfficient Ω θ 0 := by
    refine ⟨h0_mem, fun z _ hne ↦ ⟨0, ?_⟩⟩
    simp only [θ, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hfd_sq : ∀ z : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ ^ 2)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((2 : ℝ) • z)) z := by
    intro z
    have hraw : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ⟪w, w⟫) _ z :=
      (hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)
    have hfun : (fun w : EuclideanSpace ℝ (Fin 2) ↦ ⟪w, w⟫) = fun w ↦ ‖w‖ ^ 2 := by
      ext w; exact real_inner_self_eq_norm_sq w
    rw [hfun] at hraw
    refine hraw.congr_fderiv ?_
    ext v
    simp [two_smul, real_inner_comm]
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin 2), gradient (fun w ↦ ‖w‖ ^ 2) z = (2 : ℝ) • z :=
    fun z ↦ (hasGradientAt_iff_hasFDerivAt.mpr (hfd_sq z)).gradient
  have hgradG : ∀ z : EuclideanSpace ℝ (Fin 2), gradient (fun w ↦ -‖w‖ ^ 2) z = -(2 : ℝ) • z := by
    intro z
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt, neg_smul, map_neg]
    exact (hfd_sq z).neg
  have hcrit0 : IsFritzJohnCritical θ 0 := by
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, ?_, ?_⟩
    · intro h; have := congrFun h 0; norm_num at this
    · simp [θ, hgrad 0]
  have hval_sub : localWeakEffValues Ω θ ⊆ {0} := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases hz0 : z = 0
    · subst hz0; ext j; simp [θ]
    · exfalso
      obtain ⟨-, r, hr, hW⟩ := Multiobjective.isLocallyWeaklyEfficient_iff_exists_ball_pos.mp hz
      let t : ℝ := min (1 / 2) (r / (2 * ‖z‖))
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr (by positivity))
      have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      let w : EuclideanSpace ℝ (Fin 2) := (1 - t) • z
      have hwΩ : w ∈ Ω := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hz_norm : ‖z‖ ≤ 2 := by simpa [Ω, dist_zero_right] using hz.mem
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        nlinarith
      have hw_ball : w ∈ Metric.ball z r := by
        rw [Metric.mem_ball, dist_eq_norm, show w - z = -(t • z) by dsimp [w]; module,
          norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
        have htle : t ≤ r / (2 * ‖z‖) := min_le_right _ _
        calc t * ‖z‖ ≤ r / (2 * ‖z‖) * ‖z‖ := mul_le_mul_of_nonneg_right htle hz_pos.le
          _ = r / 2 := by field_simp
          _ < r := half_lt_self hr
      refine hW.not_stronglyDominates ⟨hwΩ, hw_ball⟩ fun _ ↦ ?_
      simp only [θ, w, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - t), mul_pow]
      have hsq : (1 - t) ^ 2 < 1 := by nlinarith
      nlinarith [sq_pos_of_pos hz_pos]
  have hgap : IsCoordGapTau Ω θ 1 := by
    refine ⟨one_pos, fun y₁ hy₁ y₂ hy₂ j hlt ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp (hval_sub hy₁), Set.mem_singleton_iff.mp (hval_sub hy₂)] at hlt
    exact False.elim (lt_irrefl _ hlt)
  have hmogdf : IsMOGDF Ω θ 0 G := by
    refine ⟨?_, ?_, ?_⟩
    · have hnegG : -G = θ := by ext z j; simp [G, θ]
      rw [hnegG]
      exact hstrict.isWeaklyEfficient.isLocallyWeaklyEfficient
    · intro z hz
      refine not_isFritzJohnCritical_of_isDescentDirection (s := z) fun j ↦ ?_
      have hz0 : z ≠ 0 := hz.2.1
      simp only [G, hgradG z, neg_smul, inner_neg_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
      linarith [sq_pos_of_pos (norm_pos_iff.mpr hz0)]
    · intro zDag2 _ _ hdom
      exfalso
      have hlt := hdom 0
      simp only [θ, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hlt
      linarith [sq_nonneg ‖zDag2‖]
  exact ⟨⟨isCompact_closedBall 0 2, ⟨0, h0_int⟩⟩, hideal, hstrict,
    hstrict.isStrictLocallyWeaklyEfficient, hcrit0, hgap, hmogdf⟩

end BenchmarkWitnesses

end Papers.arxiv_2507_22390
