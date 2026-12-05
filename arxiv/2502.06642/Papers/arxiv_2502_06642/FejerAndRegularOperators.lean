module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Cegielski, Simeon Reich, Rafał
   Zalas, "Regularity of the Product of Two Relaxed Cutters with Relaxation Parameters Beyond
   Two", arXiv:2502.06642, https://arxiv.org/abs/2502.06642v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
public import PaperLib.Optimization.QuasiFejer.MetricSubregularity
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Papers.arxiv_2502_06642.RegularSets
public import Papers.arxiv_2502_06642.RelaxedCutters
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import PaperLib.Optimization.Convex.PolyhedralErrorBound
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Regular Operators and Fejér Monotone Sequences

Formalization of the regularity hierarchy for operators on a real Hilbert space (weak, norm,
and linear regularity over subsets and boundedly), equivalence with weak demiclosedness at zero
and metric subregularity of `I - T`, all six classes of regular operators, and weak/strong
convergence properties of Fejér monotone sequences.

## Main declarations

- `IsWeaklyRegularOver`, `IsWeaklyRegular`, `IsBoundedlyWeaklyRegular`, `IsRegularOver`,
  `IsRegular`, `IsBoundedlyRegular`, `IsLinearlyRegularOver`, `IsLinearlyRegular`,
  `IsBoundedlyLinearlyRegular`
- `isBoundedlyWeaklyRegular_iff_isWeaklyRegular`,
  `isBoundedlyWeaklyRegular_iff_forall_closedBall`, `isBoundedlyRegular_iff_forall_closedBall`,
  `isBoundedlyLinearlyRegular_iff_forall_closedBall`
- `isWeaklyRegular_iff_isWeaklyDemiclosedAtZero`, `lipschitzWith_one_isWeaklyRegular`,
  `isMetricallySubregularAt_id_sub_iff`
- `isLinearlyRegular_continuousLinearMap_iff`, `isLinearlyRegular_sInf_continuousLinearMap`,
  `exists_isLinearlyRegular_finiteDimensional`, `singularValues_isLinearlyRegular_of_ne_id`
- `isBoundedlyLinearlyRegular_of_isConvexPolyhedron_graph`, `isLinearlyRegular_of_contraction`,
  `isLinearlyRegular_one_sub_half_of_contraction`
- `isWeaklyRegular_subgradProj`, `infDist_le_sqrt_of_strongConvexOn`,
  `isBoundedlyRegular_subgradProj_of_strongConvexOn`,
  `isBoundedlyLinearlyRegular_subgradProj_of_slater`, `isLinearlyRegularOver_proximalOp`
- `alternatingDistProj`, `inner_sub_alternatingDistProj_le_zero`,
  `fixedPoints_alternatingDistProj`, `isCutter_alternatingDistProj`,
  `isRegularOver_alternatingDistProj_iff`, `isRegularOver_alternatingDistProj_iff_setPair`,
  `isLinearlyRegularOver_alternatingDistProj_iff`,
  `isLinearlyRegularOver_alternatingDistProj_iff_setPair`
- `lem_FM_i`, `lem_FM_ii_counterexample`, `lem_FM_ii`, `lem_FM_iii`

## Source correspondence

Anchored to `CRZ20250206.tex` (`arXiv:2502.06642v1`):
- `\label{sec:regular_operators}`, `\label{d-R}`: `IsWeaklyRegularOver` ..
  `IsBoundedlyLinearlyRegular`
- `\label{rem:DCP}`: `isWeaklyRegular_iff_isWeaklyDemiclosedAtZero`,
  `lipschitzWith_one_isWeaklyRegular`
- `\label{rem:MetSub}`: `isMetricallySubregularAt_id_sub_iff`
- Section 2.4 examples: linear operators, polyhedral graph, strict contractions, subgradient
  projections, proximal operators, alternating-distance projections
- `\label{lem:FM}`: `lem_FM_i`, `lem_FM_ii_counterexample`, `lem_FM_ii`, `lem_FM_iii`

## Formalization Notes

- In `\label{lem:FM}` part (ii), the source omits closedness of `C`. On `ℝ` with the open convex
  set `C = (-1, 0)` and `x^k = 2⁻¹ ^ k`, `d(x^k, C) → 0` while `x^k → 0 ∉ C`
  (`lem_FM_ii_counterexample`); `lem_FM_ii` gives the sharp equivalence under `IsClosed C`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2502_06642

/-! ### Regularity Hierarchy for Operators -/

section WeakRegularityDefs
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An operator `T : H → H` is *weakly regular* over a nonempty subset `S : Set H` if every
sequence in `S` converging weakly to `y` with `‖T (x k) - x k‖ → 0` satisfies
`y ∈ Function.fixedPoints T`. -/
def IsWeaklyRegularOver (T : H → H) (S : Set H) : Prop :=
  S.Nonempty ∧ ∀ x : ℕ → H, (∀ k, x k ∈ S) → ∀ y : H,
    Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H y)) →
    Tendsto (fun k ↦ ‖T (x k) - x k‖) atTop (𝓝 0) → y ∈ Function.fixedPoints T

theorem isWeaklyRegularOver_def (T : H → H) (S : Set H) : IsWeaklyRegularOver T S =
    (S.Nonempty ∧ ∀ x : ℕ → H, (∀ k, x k ∈ S) → ∀ y : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H y)) →
      Tendsto (fun k ↦ ‖T (x k) - x k‖) atTop (𝓝 0) → y ∈ Function.fixedPoints T) := rfl

@[simp, grind =] theorem isWeaklyRegularOver_iff {T : H → H} {S : Set H} :
    IsWeaklyRegularOver T S ↔ S.Nonempty ∧ ∀ x : ℕ → H, (∀ k, x k ∈ S) → ∀ y : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H y)) →
      Tendsto (fun k ↦ ‖T (x k) - x k‖) atTop (𝓝 0) → y ∈ Function.fixedPoints T := Iff.rfl

/-- An operator `T : H → H` is *weakly regular* if it is weakly regular over `Set.univ`. -/
def IsWeaklyRegular (T : H → H) : Prop := IsWeaklyRegularOver T Set.univ

theorem isWeaklyRegular_def (T : H → H) :
    IsWeaklyRegular T = IsWeaklyRegularOver T Set.univ := rfl

@[simp, grind =] theorem isWeaklyRegular_iff {T : H → H} : IsWeaklyRegular T ↔
    ∀ x : ℕ → H, ∀ y : H, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H y)) →
      Tendsto (fun k ↦ ‖T (x k) - x k‖) atTop (𝓝 0) → y ∈ Function.fixedPoints T := by
  simp only [IsWeaklyRegular, isWeaklyRegularOver_iff, Set.univ_nonempty, true_and,
    Set.mem_univ, forall_const]

/-- An operator `T : H → H` is *boundedly weakly regular* if it is weakly regular over every
nonempty bounded subset `S : Set H`. -/
def IsBoundedlyWeaklyRegular (T : H → H) : Prop :=
  ∀ S : Set H, S.Nonempty → Bornology.IsBounded S → IsWeaklyRegularOver T S

theorem isBoundedlyWeaklyRegular_def (T : H → H) : IsBoundedlyWeaklyRegular T =
    (∀ S : Set H, S.Nonempty → Bornology.IsBounded S → IsWeaklyRegularOver T S) := rfl

@[simp, grind =] theorem isBoundedlyWeaklyRegular_iff {T : H → H} : IsBoundedlyWeaklyRegular T ↔
    ∀ S : Set H, S.Nonempty → Bornology.IsBounded S → IsWeaklyRegularOver T S := Iff.rfl

/-- Subset monotonicity for weak regularity over subsets. -/
theorem IsWeaklyRegularOver.mono {T : H → H} {S S' : Set H} (hS' : S'.Nonempty) (hsub : S' ⊆ S)
    (hT : IsWeaklyRegularOver T S) : IsWeaklyRegularOver T S' :=
  ⟨hS', fun x hx y hweak hres ↦ hT.2 x (fun k ↦ hsub (hx k)) y hweak hres⟩

/-- Weak regularity implies bounded weak regularity. -/
theorem IsWeaklyRegular.isBoundedlyWeaklyRegular {T : H → H} (hT : IsWeaklyRegular T) :
    IsBoundedlyWeaklyRegular T := fun _ hS _ ↦ IsWeaklyRegularOver.mono hS (Set.subset_univ _) hT

/-- Bounded weak regularity coincides with weak regularity since weakly convergent sequences are
bounded. -/
theorem isBoundedlyWeaklyRegular_iff_isWeaklyRegular {T : H → H} :
    IsBoundedlyWeaklyRegular T ↔ IsWeaklyRegular T :=
  ⟨fun hT ↦ isWeaklyRegular_iff.mpr fun _ _ hweak hres ↦
      (hT _ (Set.range_nonempty _) hweak.isBounded_range_of_toWeakSpace).2 _ Set.mem_range_self _
        hweak hres, fun hT ↦ hT.isBoundedlyWeaklyRegular⟩

/-- Closed-ball characterization of bounded weak regularity relative to any basepoint `z`. -/
theorem isBoundedlyWeaklyRegular_iff_forall_closedBall {T : H → H} (z : H) :
    IsBoundedlyWeaklyRegular T ↔ ∀ r > 0, IsWeaklyRegularOver T (Metric.closedBall z r) := by
  refine ⟨fun hT r hr ↦ hT _ ⟨z, Metric.mem_closedBall_self hr.le⟩ Metric.isBounded_closedBall,
    fun hT S hS hbd ↦ ?_⟩
  obtain ⟨r, hr⟩ := hbd.subset_closedBall z
  exact (hT (max r 1) (by positivity)).mono hS
    (hr.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))

end WeakRegularityDefs

section MetricRegularityDefs
variable {H : Type*} [NormedAddCommGroup H]

/-- An operator `T : H → H` is *regular* over a nonempty subset `S : Set H` if
`Function.fixedPoints T` is nonempty and every sequence in `S` with `‖T (x k) - x k‖ → 0`
satisfies `Metric.infDist (x k) (Function.fixedPoints T) → 0`. -/
def IsRegularOver (T : H → H) (S : Set H) : Prop :=
  (Function.fixedPoints T).Nonempty ∧ S.Nonempty ∧ ∀ x : ℕ → H, (∀ k, x k ∈ S) →
    Tendsto (fun k ↦ ‖T (x k) - x k‖) atTop (𝓝 0) →
    Tendsto (fun k ↦ Metric.infDist (x k) (Function.fixedPoints T)) atTop (𝓝 0)

theorem isRegularOver_def (T : H → H) (S : Set H) : IsRegularOver T S =
    ((Function.fixedPoints T).Nonempty ∧ S.Nonempty ∧ ∀ x : ℕ → H, (∀ k, x k ∈ S) →
      Tendsto (fun k ↦ ‖T (x k) - x k‖) atTop (𝓝 0) →
      Tendsto (fun k ↦ Metric.infDist (x k) (Function.fixedPoints T)) atTop (𝓝 0)) := rfl

@[simp, grind =] theorem isRegularOver_iff {T : H → H} {S : Set H} : IsRegularOver T S ↔
    (Function.fixedPoints T).Nonempty ∧ S.Nonempty ∧ ∀ x : ℕ → H, (∀ k, x k ∈ S) →
      Tendsto (fun k ↦ ‖T (x k) - x k‖) atTop (𝓝 0) →
      Tendsto (fun k ↦ Metric.infDist (x k) (Function.fixedPoints T)) atTop (𝓝 0) := Iff.rfl

/-- An operator `T : H → H` is *regular* if it is regular over `Set.univ`. -/
def IsRegular (T : H → H) : Prop := IsRegularOver T Set.univ

theorem isRegular_def (T : H → H) : IsRegular T = IsRegularOver T Set.univ := rfl

@[simp, grind =] theorem isRegular_iff {T : H → H} : IsRegular T ↔
    (Function.fixedPoints T).Nonempty ∧ ∀ x : ℕ → H, Tendsto (fun k ↦ ‖T (x k) - x k‖) atTop (𝓝 0) →
      Tendsto (fun k ↦ Metric.infDist (x k) (Function.fixedPoints T)) atTop (𝓝 0) := by
  simp only [IsRegular, isRegularOver_iff, Set.univ_nonempty, true_and, Set.mem_univ, forall_const]

/-- An operator `T : H → H` is *boundedly regular* if it is regular over every nonempty bounded
subset `S : Set H`. -/
def IsBoundedlyRegular (T : H → H) : Prop :=
  ∀ S : Set H, S.Nonempty → Bornology.IsBounded S → IsRegularOver T S

theorem isBoundedlyRegular_def (T : H → H) : IsBoundedlyRegular T =
    (∀ S : Set H, S.Nonempty → Bornology.IsBounded S → IsRegularOver T S) := rfl

@[simp, grind =] theorem isBoundedlyRegular_iff {T : H → H} : IsBoundedlyRegular T ↔
    ∀ S : Set H, S.Nonempty → Bornology.IsBounded S → IsRegularOver T S := Iff.rfl

/-- An operator `T : H → H` is *`δ`-linearly regular* over a nonempty subset `S : Set H` if
`Function.fixedPoints T` is nonempty, `0 < δ`, and `δ * Metric.infDist x (Function.fixedPoints T)
≤ ‖T x - x‖` for all `x ∈ S`. -/
def IsLinearlyRegularOver (δ : ℝ) (T : H → H) (S : Set H) : Prop :=
  (Function.fixedPoints T).Nonempty ∧ S.Nonempty ∧ 0 < δ ∧
    ∀ x ∈ S, δ * Metric.infDist x (Function.fixedPoints T) ≤ ‖T x - x‖

theorem isLinearlyRegularOver_def (δ : ℝ) (T : H → H) (S : Set H) : IsLinearlyRegularOver δ T S =
    ((Function.fixedPoints T).Nonempty ∧ S.Nonempty ∧ 0 < δ ∧
      ∀ x ∈ S, δ * Metric.infDist x (Function.fixedPoints T) ≤ ‖T x - x‖) := rfl

@[simp, grind =] theorem isLinearlyRegularOver_iff {δ : ℝ} {T : H → H} {S : Set H} :
    IsLinearlyRegularOver δ T S ↔ (Function.fixedPoints T).Nonempty ∧ S.Nonempty ∧ 0 < δ ∧
      ∀ x ∈ S, δ * Metric.infDist x (Function.fixedPoints T) ≤ ‖T x - x‖ := Iff.rfl

/-- An operator `T : H → H` is *`δ`-linearly regular* if it is `δ`-linearly regular over
`Set.univ`. -/
def IsLinearlyRegular (δ : ℝ) (T : H → H) : Prop := IsLinearlyRegularOver δ T Set.univ

theorem isLinearlyRegular_def (δ : ℝ) (T : H → H) :
    IsLinearlyRegular δ T = IsLinearlyRegularOver δ T Set.univ := rfl

@[simp, grind =] theorem isLinearlyRegular_iff {δ : ℝ} {T : H → H} : IsLinearlyRegular δ T ↔
    (Function.fixedPoints T).Nonempty ∧ 0 < δ ∧
      ∀ x : H, δ * Metric.infDist x (Function.fixedPoints T) ≤ ‖T x - x‖ := by
  simp only [IsLinearlyRegular, isLinearlyRegularOver_iff, Set.univ_nonempty, true_and,
    Set.mem_univ, forall_const]

/-- An operator `T : H → H` is *boundedly linearly regular* if for every nonempty bounded subset
`S : Set H` there exists `δ > 0` such that `T` is `δ`-linearly regular over `S`. -/
def IsBoundedlyLinearlyRegular (T : H → H) : Prop :=
  ∀ S : Set H, S.Nonempty → Bornology.IsBounded S → ∃ δ > 0, IsLinearlyRegularOver δ T S

theorem isBoundedlyLinearlyRegular_def (T : H → H) : IsBoundedlyLinearlyRegular T =
    (∀ S : Set H, S.Nonempty → Bornology.IsBounded S → ∃ δ > 0, IsLinearlyRegularOver δ T S) :=
  rfl

@[simp, grind =] theorem isBoundedlyLinearlyRegular_iff {T : H → H} : IsBoundedlyLinearlyRegular T ↔
    ∀ S : Set H, S.Nonempty → Bornology.IsBounded S → ∃ δ > 0, IsLinearlyRegularOver δ T S :=
  Iff.rfl

/-- Subset monotonicity for regularity over subsets. -/
theorem IsRegularOver.mono {T : H → H} {S S' : Set H} (hS' : S'.Nonempty) (hsub : S' ⊆ S)
    (hT : IsRegularOver T S) : IsRegularOver T S' :=
  ⟨hT.1, hS', fun x hx hres ↦ hT.2.2 x (fun k ↦ hsub (hx k)) hres⟩

/-- Subset monotonicity for linear regularity over subsets. -/
theorem IsLinearlyRegularOver.mono {δ : ℝ} {T : H → H} {S S' : Set H} (hS' : S'.Nonempty)
    (hsub : S' ⊆ S) (hT : IsLinearlyRegularOver δ T S) : IsLinearlyRegularOver δ T S' :=
  ⟨hT.1, hS', hT.2.2.1, fun x hx ↦ hT.2.2.2 x (hsub hx)⟩

/-- Regularity implies bounded regularity. -/
theorem IsRegular.isBoundedlyRegular {T : H → H} (hT : IsRegular T) : IsBoundedlyRegular T :=
  fun _ hS _ ↦ IsRegularOver.mono hS (Set.subset_univ _) hT

/-- Global `δ`-linear regularity implies bounded linear regularity. -/
theorem IsLinearlyRegular.isBoundedlyLinearlyRegular {δ : ℝ} {T : H → H}
    (hT : IsLinearlyRegular δ T) : IsBoundedlyLinearlyRegular T :=
  fun _ hS _ ↦ ⟨δ, hT.2.2.1, IsLinearlyRegularOver.mono hS (Set.subset_univ _) hT⟩

/-- Linear regularity over `S` implies regularity over `S`. -/
theorem IsLinearlyRegularOver.isRegularOver {δ : ℝ} {T : H → H} {S : Set H}
    (hT : IsLinearlyRegularOver δ T S) : IsRegularOver T S := by
  rcases hT with ⟨hfix, hS, hδ, hbound⟩
  refine ⟨hfix, hS, fun x hx hres ↦ squeeze_zero (g := fun k ↦ δ⁻¹ * ‖T (x k) - x k‖)
    (fun _ ↦ Metric.infDist_nonneg)
    (fun k ↦ (le_inv_mul_iff₀ hδ).mpr (by simpa [mul_comm] using hbound (x k) (hx k)))
    (by simpa only [mul_zero] using hres.const_mul δ⁻¹)⟩

/-- Global linear regularity implies global regularity. -/
theorem IsLinearlyRegular.isRegular {δ : ℝ} {T : H → H} (hT : IsLinearlyRegular δ T) :
    IsRegular T := hT.isRegularOver

/-- Bounded linear regularity implies bounded regularity. -/
theorem IsBoundedlyLinearlyRegular.isBoundedlyRegular {T : H → H}
    (hT : IsBoundedlyLinearlyRegular T) : IsBoundedlyRegular T := fun S hS hbd ↦
  let ⟨_, _, hlin⟩ := hT S hS hbd; hlin.isRegularOver

/-- Closed-ball characterization of bounded regularity relative to any basepoint `z`. -/
theorem isBoundedlyRegular_iff_forall_closedBall {T : H → H} (z : H) :
    IsBoundedlyRegular T ↔ ∀ r > 0, IsRegularOver T (Metric.closedBall z r) := by
  refine ⟨fun hT r hr ↦ hT _ ⟨z, Metric.mem_closedBall_self hr.le⟩ Metric.isBounded_closedBall,
    fun hT S hS hbd ↦ ?_⟩
  obtain ⟨r, hr⟩ := hbd.subset_closedBall z
  exact (hT (max r 1) (by positivity)).mono hS
    (hr.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))

/-- Closed-ball characterization of bounded linear regularity relative to any basepoint `z`. -/
theorem isBoundedlyLinearlyRegular_iff_forall_closedBall {T : H → H} (z : H) :
    IsBoundedlyLinearlyRegular T ↔
      ∀ r > 0, ∃ δ > 0, IsLinearlyRegularOver δ T (Metric.closedBall z r) := by
  refine ⟨fun hT r hr ↦ hT _ ⟨z, Metric.mem_closedBall_self hr.le⟩ Metric.isBounded_closedBall,
    fun hT S hS hbd ↦ ?_⟩
  obtain ⟨r, hr⟩ := hbd.subset_closedBall z; obtain ⟨δ, hδ, hball⟩ := hT (max r 1) (by positivity)
  exact ⟨δ, hδ, hball.mono hS (hr.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))⟩

end MetricRegularityDefs

/-! ### Demiclosedness Principle and Metric Subregularity -/

section Remarks

/-- Weak regularity of `T` coincides with weak demiclosedness of `I - T` at zero. -/
theorem isWeaklyRegular_iff_isWeaklyDemiclosedAtZero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : H → H} :
    IsWeaklyRegular T ↔ MonotoneOperator.IsWeaklyDemiclosedAtZero T := by
  rw [isWeaklyRegular_iff, MonotoneOperator.isWeaklyDemiclosedAtZero_iff]
  refine forall₂_congr fun x y ↦ imp_congr_right fun _ ↦ ?_
  have heq : (fun k ↦ ‖T (x k) - x k‖) = (fun k ↦ ‖x k - T (x k)‖) :=
    funext fun k ↦ norm_sub_rev (T (x k)) (x k)
  rw [heq, ← tendsto_zero_iff_norm_tendsto_zero]

/-- Every `1`-Lipschitz (nonexpansive) operator on a real inner product space is weakly
regular. -/
theorem lipschitzWith_one_isWeaklyRegular {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : H → H} (hT : LipschitzWith 1 T) : IsWeaklyRegular T :=
  isWeaklyRegular_iff_isWeaklyDemiclosedAtZero.mpr hT.isWeaklyDemiclosedAtZero

variable {H : Type*} [NormedAddCommGroup H]

/-- At any fixed point `z ∈ Function.fixedPoints T`, linear regularity of `T` on a closed ball
around `z` is equivalent to metric subregularity of `x ↦ {x - T x}` at `(z, 0)`. -/
theorem isMetricallySubregularAt_id_sub_iff {T : H → H} {z : H}
    (hz : z ∈ Function.fixedPoints T) :
    VariationalAnalysis.IsMetricallySubregularAt (fun x ↦ {x - T x}) z 0 ↔
      ∃ r > 0, ∃ δ > 0, IsLinearlyRegularOver δ T (Metric.closedBall z r) := by
  have hpre : SetValuedMap.inv (fun x : H ↦ ({x - T x} : Set H)) 0 = Function.fixedPoints T := by
    ext w
    rw [SetValuedMap.inv_def, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Function.mem_fixedPoints_iff]
    exact eq_comm.trans (sub_eq_zero.trans eq_comm)
  have hz0 : (0 : H) ∈ ({z - T z} : Set H) := by
    rw [Set.mem_singleton_iff, Function.mem_fixedPoints_iff.mp hz, sub_self]
  have hdist (x : H) : Metric.infDist (0 : H) ({x - T x} : Set H) = ‖T x - x‖ := by
    rw [Metric.infDist_singleton, dist_zero_left, norm_sub_rev]
  rw [VariationalAnalysis.isMetricallySubregularAt_iff_exists_pos_closedBall, hpre]
  simp only [hz0, true_and, Set.singleton_nonempty, forall_const, hdist, isLinearlyRegularOver_iff]
  constructor
  · rintro ⟨κ, hκ, r, hr, hball⟩
    refine ⟨r, hr, κ⁻¹, inv_pos.mpr hκ, ⟨z, hz⟩, ⟨z, Metric.mem_closedBall_self hr.le⟩,
      inv_pos.mpr hκ, fun x hx ↦ ?_⟩
    calc κ⁻¹ * Metric.infDist x (Function.fixedPoints T)
        ≤ κ⁻¹ * (κ * ‖T x - x‖) := mul_le_mul_of_nonneg_left (hball x hx) (inv_nonneg.mpr hκ.le)
      _ = ‖T x - x‖ := inv_mul_cancel_left₀ hκ.ne' _
  · rintro ⟨r, hr, δ, hδ, _, _, _, hball⟩
    refine ⟨δ⁻¹, inv_pos.mpr hδ, r, hr, fun x hx ↦ ?_⟩
    calc Metric.infDist x (Function.fixedPoints T)
        = δ⁻¹ * (δ * Metric.infDist x (Function.fixedPoints T)) :=
            (inv_mul_cancel_left₀ hδ.ne' _).symm
      _ ≤ δ⁻¹ * ‖T x - x‖ := mul_le_mul_of_nonneg_left (hball x hx) (inv_nonneg.mpr hδ.le)

end Remarks

/-! ### Examples of Regular Operators -/

section ExampleLinear

private lemma fixedPoints_clm_eq_ker {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) :
    Function.fixedPoints T = ((ContinuousLinearMap.id ℝ H - T).ker : Set H) := by
  ext x; rw [Function.mem_fixedPoints_iff, SetLike.mem_coe, LinearMap.mem_ker]
  change T x = x ↔ x - T x = 0; rw [sub_eq_zero, eq_comm]

private lemma clm_sub_starProjection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : H →L[ℝ] H) (x : H) :
    let S := ContinuousLinearMap.id ℝ H - T
    have : CompleteSpace S.ker := S.isClosed_ker.completeSpace_coe
    S (S.kerᗮ.starProjection x) = S x ∧
      Metric.infDist x (Function.fixedPoints T) = ‖S.kerᗮ.starProjection x‖ := by
  set S := ContinuousLinearMap.id ℝ H - T; set K := S.ker
  have : CompleteSpace K := S.isClosed_ker.completeSpace_coe
  have hker : S (K.starProjection x) = 0 := K.starProjection_apply_mem x
  refine ⟨?_, ?_⟩
  · calc S (Kᗮ.starProjection x) = S (K.starProjection x) + S (Kᗮ.starProjection x) := by
          rw [hker, zero_add]
      _ = S x := by rw [← map_add, K.starProjection_add_starProjection_orthogonal x]
  · rw [fixedPoints_clm_eq_ker T]; change Metric.infDist x (K : Set H) = ‖Kᗮ.starProjection x‖
    rw [← K.dist_starProjection_eq_infDist x, dist_eq_norm, ← K.starProjection_orthogonal_val x]

/-- A bounded linear operator `T : H →L[ℝ] H` on a Hilbert space is linearly regular if and only
if the range of `I - T` is closed. -/
theorem isLinearlyRegular_continuousLinearMap_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : H →L[ℝ] H) :
    (∃ δ > 0, IsLinearlyRegular δ T) ↔
      IsClosed (((ContinuousLinearMap.id ℝ H - T).range : Submodule ℝ H) : Set H) := by
  set S : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - T; set K : Submodule ℝ H := S.ker
  have : CompleteSpace K := S.isClosed_ker.completeSpace_coe
  let Sperp : Kᗮ →L[ℝ] H := S.comp Kᗮ.subtypeL
  have hSperp_inj : Function.Injective Sperp := by
    rw [injective_iff_map_eq_zero]; rintro ⟨u, huKperp⟩ hu
    exact Subtype.ext ((Submodule.eq_bot_iff _).mp K.inf_orthogonal_eq_bot u
      ⟨by simpa [Sperp, K] using hu, huKperp⟩)
  have hrange : Set.range Sperp = ((S.range : Submodule ℝ H) : Set H) := by
    ext y; exact ⟨fun ⟨⟨u, _⟩, hu⟩ ↦ ⟨u, hu⟩, fun ⟨x, hx⟩ ↦
      ⟨Kᗮ.orthogonalProjectionOnto x, hx ▸ (clm_sub_starProjection T x).1⟩⟩
  rw [← hrange, Sperp.isClosed_range_iff_antilipschitz_of_injective hSperp_inj]
  constructor
  · rintro ⟨δ, hδ, hlin⟩
    refine ⟨⟨δ⁻¹, inv_nonneg.mpr hδ.le⟩, Sperp.antilipschitz_of_bound fun u ↦ ?_⟩
    have hinf : Metric.infDist (u : H) (K : Set H) = ‖(u : H)‖ := by
      rw [← K.dist_starProjection_eq_infDist (u : H), K.starProjection_apply_eq_zero_iff.mpr u.2,
        dist_zero_right]
    have hbound := hlin.2.2.2 (u : H) (Set.mem_univ _)
    rw [fixedPoints_clm_eq_ker T] at hbound
    change δ * Metric.infDist (u : H) (K : Set H) ≤ ‖T (u : H) - (u : H)‖ at hbound
    rw [hinf, show ‖T (u : H) - (u : H)‖ = ‖Sperp u‖ from norm_sub_rev _ _] at hbound
    exact (le_inv_mul_iff₀ hδ).mpr (by simpa [mul_comm] using hbound)
  · rintro ⟨C, hC⟩; set δ : ℝ := (max (C : ℝ) 1)⁻¹
    have hδ : 0 < δ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    refine ⟨δ, hδ, ⟨0, by change T 0 = 0; exact T.map_zero⟩, Set.univ_nonempty, hδ, fun x _ ↦ ?_⟩
    obtain ⟨hS_proj, hinf⟩ := clm_sub_starProjection T x
    have hanti := hC.le_mul_dist (Kᗮ.orthogonalProjectionOnto x) 0
    simp only [dist_zero_right, map_zero] at hanti
    have hnorm_proj : ‖Kᗮ.orthogonalProjectionOnto x‖ = ‖Kᗮ.starProjection x‖ := rfl
    have hSperp_eq : Sperp (Kᗮ.orthogonalProjectionOnto x) = S x := hS_proj
    rw [hnorm_proj, hSperp_eq, ← hinf] at hanti
    calc δ * Metric.infDist x (Function.fixedPoints T)
        ≤ δ * (max (C : ℝ) 1 * ‖S x‖) :=
          mul_le_mul_of_nonneg_left (hanti.trans (by gcongr; exact le_max_left _ _)) hδ.le
      _ = ‖T x - x‖ := by
          dsimp only [δ]
          rw [← mul_assoc, inv_mul_cancel₀ (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne',
            one_mul]; exact norm_sub_rev x (T x)

/-- When `I - T` has closed range and nontrivial orthogonal complement of `ker (I - T)`, the
infimum of `‖x - T x‖` over unit vectors in `(ker (I - T))ᗮ` is positive and is a linear
regularity modulus for `T`. -/
theorem isLinearlyRegular_sInf_continuousLinearMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T : H →L[ℝ] H}
    (hK : (LinearMap.ker (ContinuousLinearMap.id ℝ H - T : H →ₗ[ℝ] H))ᗮ ≠ ⊥)
    (hR : IsClosed (((ContinuousLinearMap.id ℝ H - T).range : Submodule ℝ H) : Set H)) :
    let δ := sInf {r : ℝ | ∃ x ∈
      ((LinearMap.ker (ContinuousLinearMap.id ℝ H - T : H →ₗ[ℝ] H))ᗮ : Set H),
      ‖x‖ = 1 ∧ ‖x - T x‖ = r}
    0 < δ ∧ IsLinearlyRegular δ T := by
  set S : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - T; set K : Submodule ℝ H := S.ker
  have : CompleteSpace K := S.isClosed_ker.completeSpace_coe
  set A : Set ℝ := {r : ℝ | ∃ x ∈ (Kᗮ : Set H), ‖x‖ = 1 ∧ ‖x - T x‖ = r}
  obtain ⟨v, hvK, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  have hA_ne : A.Nonempty := ⟨‖(‖v‖⁻¹ • v) - T (‖v‖⁻¹ • v)‖, ‖v‖⁻¹ • v,
    Kᗮ.smul_mem ‖v‖⁻¹ hvK, by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)], rfl⟩
  obtain ⟨δ₀, hδ₀, hlin₀⟩ := (isLinearlyRegular_continuousLinearMap_iff T).mpr hR
  have hδ₀_lb : δ₀ ≤ sInf A := by
    refine le_csInf hA_ne ?_
    rintro _ ⟨x, hxK, hx1, rfl⟩
    have hinf : Metric.infDist x (Function.fixedPoints T) = 1 := by
      rw [fixedPoints_clm_eq_ker T]; change Metric.infDist x (K : Set H) = 1
      rw [← K.dist_starProjection_eq_infDist x, K.starProjection_apply_eq_zero_iff.mpr hxK,
        dist_zero_right, hx1]
    have hbound := hlin₀.2.2.2 x (Set.mem_univ x); rwa [hinf, mul_one, norm_sub_rev] at hbound
  have hδ_pos : 0 < sInf A := lt_of_lt_of_le hδ₀ hδ₀_lb
  refine ⟨hδ_pos, ⟨0, by change T 0 = 0; exact T.map_zero⟩, Set.univ_nonempty, hδ_pos, fun x _ ↦ ?_⟩
  set u : H := Kᗮ.starProjection x; obtain ⟨hS_eq, hinf⟩ := clm_sub_starProjection T x
  change Metric.infDist x (Function.fixedPoints T) = ‖u‖ at hinf; change S u = S x at hS_eq
  rcases eq_or_ne u 0 with hu0 | hu0
  · rw [hinf, hu0, norm_zero, mul_zero]; exact norm_nonneg _
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0; let w : H := ‖u‖⁻¹ • u
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
        inv_mul_cancel₀ hu_pos.ne']
    have hsInf_le : sInf A ≤ ‖w - T w‖ :=
      csInf_le ⟨0, by rintro _ ⟨y, -, -, rfl⟩; exact norm_nonneg _⟩
        ⟨w, Kᗮ.smul_mem ‖u‖⁻¹ (Kᗮ.starProjection_apply_mem x), hw_norm, rfl⟩
    have hSw : ‖w - T w‖ = ‖u‖⁻¹ * ‖T x - x‖ := by
      change ‖S (‖u‖⁻¹ • u)‖ = ‖u‖⁻¹ * ‖T x - x‖
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)), hS_eq]
      exact congrArg (‖u‖⁻¹ * ·) (norm_sub_rev x (T x))
    rw [hSw] at hsInf_le; rw [hinf]
    have hmul := mul_le_mul_of_nonneg_right hsInf_le hu_pos.le
    rwa [mul_right_comm, inv_mul_cancel₀ hu_pos.ne', one_mul] at hmul

/-- In finite dimensions, every bounded linear operator `T : H →L[ℝ] H` is linearly regular. -/
theorem exists_isLinearlyRegular_finiteDimensional {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (T : H →L[ℝ] H) :
    ∃ δ > 0, IsLinearlyRegular δ T :=
  (isLinearlyRegular_continuousLinearMap_iff T).mpr (Submodule.isClosed_of_finiteDimensional _)

/-- In finite dimensions, if `T ≠ id` and `r = rank (I - T)`, then `0 < r`, the smallest
positive singular value `σ_{r-1}(I - T)` equals the infimum of `‖x - T x‖` over unit vectors in
`(ker (I - T))ᗮ`, and `T` is `σ_{r-1}(I - T)`-linearly regular. -/
theorem singularValues_isLinearlyRegular_of_ne_id {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {T : H →L[ℝ] H}
    (hT : T ≠ ContinuousLinearMap.id ℝ H) :
    let S := (ContinuousLinearMap.id ℝ H - T : H →L[ℝ] H).toLinearMap
    let r := Module.finrank ℝ (LinearMap.range S)
    0 < r ∧ IsLinearlyRegular (S.singularValues (r - 1)) T ∧
      S.singularValues (r - 1) = sInf {v : ℝ | ∃ x ∈ ((LinearMap.ker S)ᗮ : Set H),
        ‖x‖ = 1 ∧ ‖x - T x‖ = v} := by
  set S : H →ₗ[ℝ] H := (ContinuousLinearMap.id ℝ H - T : H →L[ℝ] H).toLinearMap
  set r : ℕ := Module.finrank ℝ (LinearMap.range S); set n : ℕ := Module.finrank ℝ H
  have hS_ne : S ≠ 0 := fun h0 ↦ hT (ContinuousLinearMap.ext fun x ↦
    (sub_eq_zero.mp (congrArg (fun f : H →ₗ[ℝ] H ↦ f x) h0)).symm)
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 ↦
    hS_ne (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0))
  have hr1_lt_r : r - 1 < r := Nat.sub_lt hr_pos zero_lt_one
  set P : H →ₗ[ℝ] H := S.adjoint ∘ₗ S
  have hP_symm := S.isSymmetric_adjoint_comp_self; have hP_pos := S.isPositive_adjoint_comp_self
  let b := hP_symm.eigenvectorBasis rfl; let μ := hP_symm.eigenvalues rfl
  have hμ_pos {i : Fin n} (hi : i.1 < r) : 0 < μ i := by
    have hsq : S.singularValues i ^ 2 = μ i := S.sq_singularValues_fin rfl i
    rw [← hsq]; exact sq_pos_of_pos (S.singularValues_pos_iff_lt_finrank_range.mpr hi)
  have hμ_zero {i : Fin n} (hi : r ≤ i.1) : μ i = 0 := by
    have hsq : S.singularValues i ^ 2 = μ i := S.sq_singularValues_fin rfl i
    rw [← hsq, S.singularValues_eq_zero_iff_le_finrank_range.mpr hi, zero_pow two_ne_zero]
  have hSx_sq (x : H) : ‖S x‖ ^ 2 = ∑ i : Fin n, μ i * (b.repr x i) ^ 2 := by
    have hinner_S : ‖S x‖ ^ 2 = ⟪P x, x⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, LinearMap.comp_apply,
        (LinearMap.adjoint_inner_left S x (S x)).symm]
    have hPb (i : Fin n) : P (b i) = μ i • b i := hP_symm.apply_eigenvectorBasis rfl i
    have hPx : P x = ∑ i : Fin n, (μ i * b.repr x i) • b i := by
      conv_lhs => rw [← b.sum_repr x]
      simp only [map_sum, map_smul, hPb, smul_smul, mul_comm]; rfl
    rw [hinner_S, hPx, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [real_inner_smul_left, b.repr_apply_apply]; ring
  have hbi_ker {i : Fin n} (hi : r ≤ i.1) : b i ∈ LinearMap.ker S := by
    rw [LinearMap.mem_ker, ← norm_eq_zero, ← sq_eq_zero_iff, hSx_sq]
    exact Finset.sum_eq_zero fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; rw [hμ_zero hi, zero_mul]
      · simp [b.repr_self i, hji]
  let i₀ : Fin n :=
    ⟨r - 1, lt_of_lt_of_le hr1_lt_r (by have := S.finrank_range_add_finrank_ker; omega)⟩
  have hbi₀_orth : b i₀ ∈ (LinearMap.ker S)ᗮ := fun y hy ↦ by
    have h0 : ‖S y‖ ^ 2 = 0 := by simp [LinearMap.mem_ker.mp hy]
    rw [hSx_sq] at h0
    have hterm : μ i₀ * (b.repr y i₀) ^ 2 = 0 := le_antisymm
      (h0 ▸ Finset.single_le_sum (fun j _ ↦ mul_nonneg (hP_pos.nonneg_eigenvalues rfl j)
        (sq_nonneg _)) (Finset.mem_univ i₀))
      (mul_nonneg (hP_pos.nonneg_eigenvalues rfl i₀) (sq_nonneg _))
    have hr0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left (hμ_pos hr1_lt_r).ne')
    rwa [b.repr_apply_apply, real_inner_comm] at hr0
  have hKperp_ne : (LinearMap.ker S)ᗮ ≠ ⊥ := fun hbot ↦
    b.toBasis.ne_zero i₀ ((Submodule.mem_bot ℝ).mp (hbot ▸ hbi₀_orth))
  set A : Set ℝ := {v : ℝ | ∃ x ∈ ((LinearMap.ker S)ᗮ : Set H), ‖x‖ = 1 ∧ ‖x - T x‖ = v}
  have hsv_eq : S.singularValues (r - 1) = sInf A := by
    have hmem : S.singularValues (r - 1) ∈ A := by
      refine ⟨b i₀, hbi₀_orth, b.norm_eq_one i₀, (sq_eq_sq₀ (norm_nonneg _)
        (S.singularValues_nonneg _)).mp ?_⟩
      change ‖S (b i₀)‖ ^ 2 = _; have hsv_sq : S.singularValues (r - 1) ^ 2 = μ i₀ :=
        S.sq_singularValues_fin rfl i₀
      rw [hSx_sq, hsv_sq]
      exact (Finset.sum_eq_single i₀ (fun j _ hji ↦ by simp [b.repr_self i₀, hji])
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp [b.repr_self i₀])
    have hlb : S.singularValues (r - 1) ≤ sInf A := by
      refine le_csInf ⟨S.singularValues (r - 1), hmem⟩ ?_
      rintro _ ⟨x, hxK, hx1, rfl⟩
      have hnorm_sq : ∑ i : Fin n, (b.repr x i) ^ 2 = 1 := by
        simpa [Real.norm_eq_abs, sq_abs, hx1, b.repr_apply_apply] using b.sum_sq_norm_inner_right x
      refine (sq_le_sq₀ (S.singularValues_nonneg _) (norm_nonneg _)).mp ?_
      change _ ≤ ‖S x‖ ^ 2; have hsv_sq : S.singularValues (r - 1) ^ 2 = μ i₀ :=
        S.sq_singularValues_fin rfl i₀
      rw [hsv_sq, hSx_sq]
      calc μ i₀ = μ i₀ * ∑ i : Fin n, (b.repr x i) ^ 2 := by rw [hnorm_sq, mul_one]
        _ = ∑ i : Fin n, μ i₀ * (b.repr x i) ^ 2 := Finset.mul_sum ..
        _ ≤ ∑ i : Fin n, μ i * (b.repr x i) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            by_cases hi : i.1 < r
            · exact mul_le_mul_of_nonneg_right
                (hP_symm.eigenvalues_antitone rfl (Nat.le_pred_of_lt hi)) (sq_nonneg _)
            · have h0 : b.repr x i = 0 := by
                rw [b.repr_apply_apply]
                exact (Submodule.mem_orthogonal _ _).mp hxK (b i) (hbi_ker (not_lt.mp hi))
              rw [h0, zero_pow two_ne_zero, mul_zero, mul_zero]
    exact le_antisymm hlb (csInf_le ⟨0, by rintro _ ⟨y, -, -, rfl⟩; exact norm_nonneg _⟩ hmem)
  have hmain := isLinearlyRegular_sInf_continuousLinearMap hKperp_ne
    (Submodule.isClosed_of_finiteDimensional _)
  exact ⟨hr_pos, hsv_eq ▸ hmain.2, hsv_eq⟩

end ExampleLinear

section ExamplePolyhedral

/-- Any operator `T : H → H` on a finite-dimensional real inner product space with a nonempty
fixed-point set and a convex polyhedral graph `{p : H × H | p.2 = T p.1}` is boundedly linearly
regular. -/
theorem isBoundedlyLinearlyRegular_of_isConvexPolyhedron_graph {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {T : H → H}
    (hfix : (Function.fixedPoints T).Nonempty)
    (hpoly : TauCeti.IsConvexPolyhedron {p : H × H | p.2 = T p.1}) :
    IsBoundedlyLinearlyRegular T := by
  let E := WithLp 2 (H × H); let e : E ≃L[ℝ] H × H := WithLp.prodContinuousLinearEquiv 2 ℝ H H
  have : FiniteDimensional ℝ E := e.symm.toLinearEquiv.finiteDimensional
  let P : Set E := (e : E →L[ℝ] H × H).toContinuousAffineMap ⁻¹' {p : H × H | p.2 = T p.1}
  have hP := hpoly.preimage (e : E →L[ℝ] H × H).toContinuousAffineMap
  let A : E →L[ℝ] H := WithLp.fstL 2 ℝ H H - WithLp.sndL 2 ℝ H H
  obtain ⟨z₀, hz₀⟩ := hfix
  have hne : ({u ∈ P | A u = 0}).Nonempty :=
    ⟨WithLp.toLp 2 (z₀, z₀), (Function.mem_fixedPoints_iff.mp hz₀).symm,
      by change z₀ - z₀ = 0; exact sub_self z₀⟩
  obtain ⟨c, hc_pos, hc⟩ := TauCeti.exists_hoffman_bound_inter_affine hP A 0 hne
  refine IsLinearlyRegular.isBoundedlyLinearlyRegular (δ := c⁻¹) ⟨⟨z₀, hz₀⟩, Set.univ_nonempty,
    inv_pos.mpr hc_pos, fun x _ ↦ ?_⟩
  let u : E := WithLp.toLp 2 (x, T x)
  set p := GameTheory.hilbertProjection {w ∈ P | A w = 0} hne
    (TauCeti.isConvexPolyhedron_inter_affine hP A 0).isClosed.isComplete
    (TauCeti.isConvexPolyhedron_inter_affine hP A 0).convex u
  have hp_mem := GameTheory.hilbertProjection_mem {w ∈ P | A w = 0} hne
    (TauCeti.isConvexPolyhedron_inter_affine hP A 0).isClosed.isComplete
    (TauCeti.isConvexPolyhedron_inter_affine hP A 0).convex u
  have hp_fix : p.fst ∈ Function.fixedPoints T := by
    have hp1 : p.snd = T p.fst := hp_mem.1; have hp2 : p.fst - p.snd = 0 := hp_mem.2
    rw [Function.mem_fixedPoints_iff, ← hp1, sub_eq_zero.mp hp2]
  have hinf_le : Metric.infDist x (Function.fixedPoints T) ≤ ‖x - p.fst‖ := by
    rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hp_fix
  have hhoff := hc u rfl
  have hAx : ‖A u - 0‖ = ‖T x - x‖ := by
    change ‖x - T x - 0‖ = ‖T x - x‖; rw [sub_zero, norm_sub_rev]
  rw [hAx] at hhoff; rw [inv_mul_le_iff₀ hc_pos]
  exact hinf_le.trans ((WithLp.norm_fst_le H (u - p)).trans hhoff)

end ExamplePolyhedral

section ExampleContraction

/-- Any strict contraction `T : H → H` with constant `α ∈ (0, 1)` on a complete normed space is
`(1 - α)`-linearly regular. -/
theorem isLinearlyRegular_of_contraction {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    {T : H → H} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : ∀ x y : H, ‖T x - T y‖ ≤ α * ‖x - y‖) : IsLinearlyRegular (1 - α) T := by
  let c : ℝ≥0 := ⟨α, hα0.le⟩
  have hlip : LipschitzWith c T := LipschitzWith.of_dist_le_mul fun x y ↦ by
    change dist (T x) (T y) ≤ α * dist x y; rw [dist_eq_norm, dist_eq_norm]; exact hT x y
  have hcontract : ContractingWith c T := ⟨hα1, hlip⟩
  obtain ⟨z, hz_fix, -, -⟩ := hcontract.exists_fixedPoint 0 (edist_ne_top 0 (T 0))
  have hfix_set : Function.fixedPoints T = {z} := by
    ext w; refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ hz_fix⟩
    have hle : ‖w - z‖ ≤ α * ‖w - z‖ := by
      simpa [Function.mem_fixedPoints_iff.mp hw, Function.mem_fixedPoints_iff.mp hz_fix] using
        hT w z
    exact sub_eq_zero.mp (norm_le_zero_iff.mp
      (nonpos_of_mul_nonpos_right (by linarith) (sub_pos.mpr hα1)))
  refine ⟨⟨z, hz_fix⟩, Set.univ_nonempty, sub_pos.mpr hα1, fun x _ ↦ ?_⟩
  rw [hfix_set, Metric.infDist_singleton, dist_eq_norm]
  have htri : ‖x - z‖ ≤ ‖T x - x‖ + α * ‖x - z‖ := calc
    ‖x - z‖ = ‖(x - T x) + (T x - T z)‖ := by
      rw [Function.mem_fixedPoints_iff.mp hz_fix]; abel_nf
    _ ≤ ‖x - T x‖ + ‖T x - T z‖ := norm_add_le _ _
    _ ≤ ‖T x - x‖ + α * ‖x - z‖ := by rw [norm_sub_rev]; gcongr; exact hT x z
  linarith

/-- Any strict contraction `T : H → H` with constant `α ∈ (0, 1)` on a complete normed space is
`(1 - (α + 1) / 2)`-linearly regular. -/
theorem isLinearlyRegular_one_sub_half_of_contraction {H : Type*} [NormedAddCommGroup H]
    [CompleteSpace H] {T : H → H} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : ∀ x y : H, ‖T x - T y‖ ≤ α * ‖x - y‖) : IsLinearlyRegular (1 - (α + 1) / 2) T := by
  have hlin := isLinearlyRegular_of_contraction hα0 hα1 hT
  refine ⟨hlin.1, Set.univ_nonempty, by linarith, fun x _ ↦ ?_⟩
  calc (1 - (α + 1) / 2) * Metric.infDist x (Function.fixedPoints T)
      ≤ (1 - α) * Metric.infDist x (Function.fixedPoints T) :=
        mul_le_mul_of_nonneg_right (by linarith) Metric.infDist_nonneg
    _ ≤ ‖T x - x‖ := hlin.2.2.2 x (Set.mem_univ _)

end ExampleContraction

section ExampleSubgradProj

private lemma norm_subgrad_pos_of_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → ℝ} {g : H → H} (hC : {x : H | f x ≤ 0}.Nonempty)
    (hg : ∀ x, g x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x)
    {x : H} (hfx : 0 < f x) : 0 < ‖g x‖ := by
  obtain ⟨z, hz⟩ := hC
  have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) f).mp (hg x) z
  rw [innerₗ_apply_apply, ← neg_sub x z, inner_neg_left] at hsub; have hfz : f z ≤ 0 := hz
  by_contra hle; push Not at hle; rw [norm_le_zero_iff.mp hle, inner_zero_right] at hsub; linarith

private lemma fixedPoints_subgradProj_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {g : H → H} (hC : {x : H | f x ≤ 0}.Nonempty)
    (hg : ∀ x, g x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x) :
    Function.fixedPoints (fun x ↦ if 0 < f x then x - (f x / ‖g x‖ ^ 2) • g x else x) =
      {x : H | f x ≤ 0} := by
  ext x; rw [Function.mem_fixedPoints_iff, Set.mem_ofPred_eq]
  by_cases hfx : 0 < f x
  · have hg_pos := norm_subgrad_pos_of_pos hC hg hfx
    have hstep_ne : (f x / ‖g x‖ ^ 2) • g x ≠ 0 :=
      smul_ne_zero (div_ne_zero hfx.ne' (sq_pos_of_pos hg_pos).ne') (norm_pos_iff.mp hg_pos)
    simp only [hfx, ↓reduceIte, sub_eq_self]
    exact ⟨fun h ↦ absurd h hstep_ne, fun hle ↦ absurd hle (not_le.mpr hfx)⟩
  · simp [hfx, not_lt.mp hfx]

private lemma norm_subgradProj_sub_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {g : H → H} (hC : {x : H | f x ≤ 0}.Nonempty)
    (hg : ∀ x, g x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x) (x : H) :
    max (f x) 0 ≤ (max ‖g x‖ 1) *
      ‖(if 0 < f x then x - (f x / ‖g x‖ ^ 2) • g x else x) - x‖ := by
  by_cases hfx : 0 < f x
  · have hg_pos := norm_subgrad_pos_of_pos hC hg hfx
    have hnorm : ‖(x - (f x / ‖g x‖ ^ 2) • g x) - x‖ = f x / ‖g x‖ := by
      rw [sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (div_nonneg hfx.le (sq_nonneg _)), sq, div_mul_eq_mul_div,
        mul_div_mul_right _ _ hg_pos.ne']
    rw [ite_eq_left hfx, hnorm, max_eq_left hfx.le]
    calc f x = ‖g x‖ * (f x / ‖g x‖) := (mul_div_cancel₀ _ hg_pos.ne').symm
      _ ≤ max ‖g x‖ 1 * (f x / ‖g x‖) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg hfx.le hg_pos.le)
  · rw [ite_eq_right hfx, sub_self, norm_zero, mul_zero, max_eq_right (not_lt.mp hfx)]

private lemma tendsto_max_subgradProj_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {g : H → H} {S : Set H}
    (hC : {x : H | f x ≤ 0}.Nonempty)
    (hg : ∀ x, g x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x)
    (hbd : ∃ M : ℝ, ∀ w ∈ S, ∀ v ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) w,
      ‖v‖ ≤ M) {x : ℕ → H} (hx : ∀ k, x k ∈ S)
    (hres : Tendsto (fun k ↦
      ‖(if 0 < f (x k) then x k - (f (x k) / ‖g (x k)‖ ^ 2) • g (x k) else x k) - x k‖)
      atTop (𝓝 0)) : Tendsto (fun k ↦ max (f (x k)) 0) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hbd; let M' : ℝ := max M 1
  have hmax_le (k : ℕ) : max (f (x k)) 0 ≤
      M' * ‖(if 0 < f (x k) then x k - (f (x k) / ‖g (x k)‖ ^ 2) • g (x k) else x k) - x k‖ :=
    (norm_subgradProj_sub_self hC hg (x k)).trans (mul_le_mul_of_nonneg_right
      (max_le ((hM (x k) (hx k) (g (x k)) (hg (x k))).trans (le_max_left M 1)) (le_max_right M 1))
      (norm_nonneg _))
  exact squeeze_zero (fun _ ↦ le_max_right _ _) hmax_le (by simpa using hres.const_mul M')

private lemma subgradProj_fun_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (g : H → H) :
    subgradProj f g = fun x ↦ if 0 < f x then x - (f x / ‖g x‖ ^ 2) • g x else x := by
  ext x
  by_cases hx : 0 < f x
  · rw [subgradProj_of_pos hx, ite_eq_left hx]
  · rw [subgradProj_of_nonpos (not_lt.mp hx), ite_eq_right hx]

/-- Subgradient projections with uniformly bounded subdifferentials on bounded sets are weakly
regular. -/
theorem isWeaklyRegular_subgradProj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} (hC : {x : H | f x ≤ 0}.Nonempty) {g : H → H}
    (hg : ∀ x, g x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x)
    (hg_bd : ∀ S : Set H, Bornology.IsBounded S →
      ∃ M : ℝ, ∀ x ∈ S, ∀ v ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x,
        ‖v‖ ≤ M) :
    IsWeaklyRegular (subgradProj f g) := by
  rw [subgradProj_fun_eq, isWeaklyRegular_iff]; intro x y hweak hres
  rw [fixedPoints_subgradProj_eq hC hg, Set.mem_ofPred_eq]
  have hmax_lim := tendsto_max_subgradProj_zero hC hg
    (hg_bd (Set.range x) hweak.isBounded_range_of_toWeakSpace) Set.mem_range_self hres
  have hgy := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) f).mp (hg y)
  have hinner_lim : Tendsto (fun k ↦ ⟪x k - y, g y⟫_ℝ) atTop (𝓝 0) := by
    have heval : Tendsto (fun k ↦ ⟪g y, x k⟫_ℝ) atTop (𝓝 ⟪g y, y⟫_ℝ) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) (innerSL ℝ (g y))
    have hsub := heval.sub_const ⟪g y, y⟫_ℝ; rw [sub_self] at hsub
    exact hsub.congr fun k ↦ by rw [← inner_sub_right, real_inner_comm]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
  obtain ⟨k, hk1, hk2⟩ := (((tendsto_order.mp hmax_lim).2 (ε / 2) (half_pos hε)).and
    ((tendsto_order.mp hinner_lim).1 (-(ε / 2)) (neg_lt_zero.mpr (half_pos hε)))).exists
  have hsub := hgy (x k); rw [innerₗ_apply_apply] at hsub
  have hk_fx : f (x k) < ε / 2 := lt_of_le_of_lt (le_max_left _ _) hk1; linarith

private lemma subgradient_from_halfspace_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) {p v : H} (hfp : f p = 0)
    (hnonneg : ∀ y : H, 0 ≤ ⟪v, y - p⟫_ℝ → 0 ≤ f y) :
    ∃ w' : H, (∀ y : H, f p + ⟪w', y - p⟫_ℝ ≤ f y) ∧ 0 ≤ ⟪w', v⟫_ℝ := by
  let s : Set (H × ℝ) := {q : H × ℝ | f q.1 < q.2}
  let t : Set (H × ℝ) := {q : H × ℝ | 0 ≤ ⟪v, q.1 - p⟫_ℝ ∧ q.2 ≤ 0}
  have hs_conv : Convex ℝ s := by
    rintro ⟨y₁, r₁⟩ hy₁ ⟨y₂, r₂⟩ hy₂ a b ha hb hab
    simp only [s, Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
      smul_eq_mul] at hy₁ hy₂ ⊢
    have hcomb := hf_conv.2 (Set.mem_univ y₁) (Set.mem_univ y₂) ha hb hab
    simp only [smul_eq_mul] at hcomb
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hy₂
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · rw [add_zero] at hab; subst hab; simpa using hy₁
      · linarith [mul_lt_mul_of_pos_left hy₁ ha_pos, mul_lt_mul_of_pos_left hy₂ hb_pos]
  have ht_conv : Convex ℝ t := by
    rintro ⟨y₁, r₁⟩ ⟨hy₁, hr₁⟩ ⟨y₂, r₂⟩ ⟨hy₂, hr₂⟩ a b ha hb hab
    refine ⟨?_, by simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; nlinarith⟩
    have hdiff : (a • y₁ + b • y₂) - p = a • (y₁ - p) + b • (y₂ - p) := by
      conv_lhs => rw [← one_smul ℝ p, ← hab, add_smul]
      simp only [smul_sub]; abel
    simp only [Prod.smul_fst, Prod.fst_add]
    rw [hdiff, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_nonneg (mul_nonneg ha hy₁) (mul_nonneg hb hy₂)
  obtain ⟨φ, u, hφs, hφt⟩ := geometric_hahn_banach_open hs_conv
    (isOpen_lt (hf_cont.comp continuous_fst) continuous_snd) ht_conv
    (Set.disjoint_left.mpr fun ⟨y, r⟩ hys ⟨hyt1, hyt2⟩ ↦
      absurd ((hnonneg y hyt1).trans_lt hys) (not_lt.mpr hyt2))
  let a0 : ℝ := φ (0, 1)
  let w : H := (InnerProductSpace.toDual ℝ H).symm (φ.comp (ContinuousLinearMap.inl ℝ H ℝ))
  have hφ_eval (y : H) (r : ℝ) : φ (y, r) = ⟪w, y⟫_ℝ + r * a0 := by
    rw [show (y, r) = (y, 0) + r • ((0 : H), (1 : ℝ)) by simp, map_add, map_smul, smul_eq_mul]
    have hw : ⟪w, y⟫_ℝ = φ (y, 0) :=
      InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H)
        (y := φ.comp (ContinuousLinearMap.inl ℝ H ℝ)) (x := y)
    rw [← hw]
  have ha0_neg : a0 < 0 := by
    have h1 := hφt (p, 0) ⟨by simp, le_rfl⟩; have h2 := hφs (p, 1) (by simp [s, hfp])
    rw [hφ_eval p 0, zero_mul, add_zero] at h1; rw [hφ_eval p 1, one_mul] at h2; linarith
  have hma_pos : 0 < -a0 := neg_pos.mpr ha0_neg
  let w' : H := (-a0)⁻¹ • w; let u' : ℝ := (-a0)⁻¹ * u
  have hu'_le (y : H) : ⟪w', y⟫_ℝ - f y ≤ u' := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt := hφs (y, f y + ε) (by simp [s, hε]); rw [hφ_eval] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hma_pos)
    have hcoef : (-a0)⁻¹ * (⟪w, y⟫_ℝ + (f y + ε) * a0) = ⟪w', y⟫_ℝ - (f y + ε) := by
      rw [real_inner_smul_left]; field_simp [ha0_neg.ne]; ring
    rw [hcoef] at hmul; linarith
  have hu'_eq : u' = ⟪w', p⟫_ℝ := by
    have h1 : ⟪w', p⟫_ℝ ≤ u' := by have hp := hu'_le p; rwa [hfp, sub_zero] at hp
    have hp := hφt (p, 0) ⟨by simp, le_rfl⟩; rw [hφ_eval p 0, zero_mul, add_zero] at hp
    have h2 : u' ≤ ⟪w', p⟫_ℝ := by
      have hmul := mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hma_pos.le)
      rwa [real_inner_smul_left]
    exact le_antisymm h2 h1
  refine ⟨w', fun y ↦ ?_, ?_⟩
  · have h1 := hu'_le y; rw [hu'_eq] at h1; rw [inner_sub_right]; linarith [hfp]
  · have hmem := hφt (p + v, 0) ⟨by simp, le_rfl⟩
    rw [hφ_eval (p + v) 0, zero_mul, add_zero] at hmem
    have hmul := mul_le_mul_of_nonneg_left hmem (inv_nonneg.mpr hma_pos.le)
    rw [← real_inner_smul_left, inner_add_right] at hmul
    change u' ≤ ⟪w', p⟫_ℝ + ⟪w', v⟫_ℝ at hmul; linarith [hu'_eq]

/-- Constructive distance bound for the sublevel set `{y : H | f y ≤ 0}` of an `α`-strongly
convex lower semicontinuous functional `f : H → ℝ` on a Hilbert space. -/
theorem infDist_le_sqrt_of_strongConvexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {α : ℝ}
    (hf_lsc : LowerSemicontinuous f) (hα : 0 < α) (hf_sc : StrongConvexOn Set.univ α f)
    (hC : {y : H | f y ≤ 0}.Nonempty) (x : H) :
    Metric.infDist x {y : H | f y ≤ 0} ≤ Real.sqrt (2 * max (f x) 0 / α) := by
  let C : Set H := {y : H | f y ≤ 0}
  have hf_conv : ConvexOn ℝ Set.univ f := hf_sc.convexOn (fun _ ↦ by positivity)
  have hf_cont : Continuous f := continuous_of_lowerSemicontinuous_convexOn hf_lsc hf_conv
  by_cases hxC : x ∈ C
  · rw [Metric.infDist_zero_of_mem hxC]; exact Real.sqrt_nonneg _
  have hfx_pos : 0 < f x := not_le.mp hxC
  have hC_closed : IsClosed C := hf_lsc.isClosed_preimage 0
  have hC_conv : Convex ℝ C := by simpa only [Set.mem_univ, true_and] using hf_conv.convex_le 0
  let p : H := Optimization.metricProj C x
  have hp_mem : p ∈ C := Optimization.metricProj_mem hC hC_closed hC_conv x
  have hxp_eq : ‖x - p‖ = Metric.infDist x C := by
    dsimp only [p]
    rw [Optimization.metricProj_eq_hilbertProjection hC hC_closed hC_conv x,
      GameTheory.norm_sub_hilbertProjection_eq_iInf C hC hC_closed.isComplete hC_conv x,
      Metric.infDist_eq_iInf]
    exact iInf_congr fun w ↦ (dist_eq_norm x w.1).symm
  have hxp_pos : 0 < ‖x - p‖ := norm_sub_pos_iff.mpr fun h ↦ hxC (h ▸ hp_mem)
  have hfp_zero : f p = 0 := by
    refine le_antisymm hp_mem (not_lt.mp fun hlt ↦ ?_)
    let t : ℝ := (-f p) / (f x - f p); have hdenom : 0 < f x - f p := by linarith
    have ht0 : 0 < t := div_pos (neg_pos.mpr hlt) hdenom
    have ht1 : t < 1 := (div_lt_one hdenom).mpr (by linarith)
    let y : H := (1 - t) • p + t • x
    have hyC : y ∈ C := by
      have hconv_y := hf_conv.2 (Set.mem_univ p) (Set.mem_univ x) (sub_nonneg.mpr ht1.le) ht0.le
        (sub_add_cancel 1 t)
      have hval : (1 - t) * f p + t * f x = 0 := by
        dsimp only [t]; field_simp [hdenom.ne']; ring
      simpa only [C, Set.mem_ofPred_eq, smul_eq_mul, hval] using hconv_y
    have hinf_le : ‖x - p‖ ≤ ‖x - y‖ := by
      rw [hxp_eq, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hyC
    have hxy : x - y = (1 - t) • (x - p) := by dsimp only [y]; module
    rw [hxy, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1.le)] at hinf_le; nlinarith
  have hnonneg_halfspace : ∀ y : H, 0 ≤ ⟪x - p, y - p⟫_ℝ → 0 ≤ f y := fun y hy ↦ by
    let yseq : ℕ → H := fun n ↦ y + ((n : ℝ) + 1)⁻¹ • (x - p)
    have hyseq_pos (n : ℕ) : 0 < f (yseq n) := by
      by_contra hle; push Not at hle
      have hvi := Optimization.inner_sub_metricProj_le_zero hC hC_closed hC_conv x hle
      have hpos : 0 < ⟪x - p, yseq n - p⟫_ℝ := by
        have hdiff : yseq n - p = (y - p) + ((n : ℝ) + 1)⁻¹ • (x - p) := by
          dsimp only [yseq]; abel
        rw [hdiff, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        linarith [mul_pos (inv_pos.mpr (Nat.cast_add_one_pos (α := ℝ) n))
          (sq_pos_of_pos hxp_pos)]
      exact (not_le.mpr hpos) hvi
    have hyseq_lim : Tendsto yseq atTop (𝓝 y) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (h0.smul_const (x - p))
    exact ge_of_tendsto (hf_cont.continuousAt.tendsto.comp hyseq_lim)
      (Eventually.of_forall fun n ↦ (hyseq_pos n).le)
  obtain ⟨w', hsubgrad, hwx_nonneg⟩ :=
    subgradient_from_halfspace_nonneg hf_conv hf_cont hfp_zero hnonneg_halfspace
  have hquad : α / 2 * ‖x - p‖ ^ 2 ≤ f x := by
    have hstep (n : ℕ) : (1 - ((n : ℝ) + 2)⁻¹) * (α / 2 * ‖x - p‖ ^ 2) ≤ f x := by
      let δ : ℝ := ((n : ℝ) + 2)⁻¹; have hδ0 : 0 < δ := inv_pos.mpr (by positivity)
      have hδ1 : δ < 1 := inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hsc := hf_sc.2 (Set.mem_univ p) (Set.mem_univ x) (sub_nonneg.mpr hδ1.le) hδ0.le
        (sub_add_cancel 1 δ)
      have hcomb : (1 - δ) • p + δ • x = p + δ • (x - p) := by module
      have hsub := hsubgrad ((1 - δ) • p + δ • x)
      rw [hcomb, add_sub_cancel_left, real_inner_smul_right, hfp_zero, zero_add, ← hcomb] at hsub
      simp only [smul_eq_mul, hfp_zero, mul_zero, zero_add] at hsc; rw [norm_sub_rev p x] at hsc
      have hcomb2 : δ * ⟪w', x - p⟫_ℝ ≤ δ * f x - (1 - δ) * δ * (α / 2 * ‖x - p‖ ^ 2) :=
        hsub.trans hsc
      exact le_of_mul_le_mul_left (by nlinarith [mul_nonneg hδ0.le hwx_nonneg]) hδ0
    have hlim : Tendsto (fun n : ℕ ↦ (1 - ((n : ℝ) + 2)⁻¹) * (α / 2 * ‖x - p‖ ^ 2))
        atTop (𝓝 ((1 - 0) * (α / 2 * ‖x - p‖ ^ 2))) :=
      (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).mul_const _
    rw [sub_zero, one_mul] at hlim; exact le_of_tendsto hlim (Eventually.of_forall hstep)
  rw [← hxp_eq]
  exact Real.le_sqrt_of_sq_le (by rw [max_eq_left hfx_pos.le, le_div_iff₀ hα]; linarith)

/-- Subgradient projections of `α`-strongly convex functions (`0 < α`) with uniformly bounded
subdifferentials on bounded sets are boundedly regular. -/
theorem isBoundedlyRegular_subgradProj_of_strongConvexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {α : ℝ}
    (hf_lsc : LowerSemicontinuous f) (hC : {x : H | f x ≤ 0}.Nonempty) {g : H → H}
    (hg : ∀ x, g x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x)
    (hg_bd : ∀ S : Set H, Bornology.IsBounded S →
      ∃ M : ℝ, ∀ x ∈ S, ∀ v ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x,
        ‖v‖ ≤ M)
    (hα : 0 < α) (hf_sc : StrongConvexOn Set.univ α f) :
    IsBoundedlyRegular (subgradProj f g) := by
  rw [subgradProj_fun_eq]
  intro S hS hbd
  have hfix : (Function.fixedPoints
      (fun x ↦ if 0 < f x then x - (f x / ‖g x‖ ^ 2) • g x else x)).Nonempty := by
    rw [fixedPoints_subgradProj_eq hC hg]; exact hC
  refine ⟨hfix, hS, fun x hx hres ↦ ?_⟩
  have hmax_lim := tendsto_max_subgradProj_zero hC hg (hg_bd S hbd) hx hres
  have hsqrt_lim : Tendsto (fun k ↦ Real.sqrt (2 * max (f (x k)) 0 / α)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ 2 * max (f (x k)) 0 / α) atTop (𝓝 0) := by
      simpa using (hmax_lim.const_mul 2).div_const α
    have h2 : Tendsto (fun k ↦ Real.sqrt (2 * max (f (x k)) 0 / α))
        atTop (𝓝 (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp h1
    rwa [Real.sqrt_zero] at h2
  refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ ?_) hsqrt_lim
  rw [fixedPoints_subgradProj_eq hC hg]
  exact infDist_le_sqrt_of_strongConvexOn hf_lsc hα hf_sc hC (x k)

/-- Under the Slater condition `∃ z, f z < 0`, subgradient projections with uniformly bounded
subdifferentials on bounded sets are boundedly linearly regular. -/
theorem isBoundedlyLinearlyRegular_subgradProj_of_slater {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hC : {x : H | f x ≤ 0}.Nonempty) {g : H → H}
    (hg : ∀ x, g x ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x)
    (hg_bd : ∀ S : Set H, Bornology.IsBounded S →
      ∃ M : ℝ, ∀ x ∈ S, ∀ v ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x,
        ‖v‖ ≤ M) (hslater : ∃ z : H, f z < 0) :
    IsBoundedlyLinearlyRegular (subgradProj f g) := by
  rw [subgradProj_fun_eq]
  obtain ⟨z, hz⟩ := hslater; set γ : ℝ := -f z; have hγ : 0 < γ := neg_pos.mpr hz
  intro S hS hbd
  obtain ⟨M, hM⟩ := hg_bd S hbd; let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  obtain ⟨R, hR⟩ := hbd.subset_closedBall z; let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let δ : ℝ := γ / (M' * R'); have hδ : 0 < δ := div_pos hγ (mul_pos hM'_pos hR'_pos)
  have hfix : (Function.fixedPoints
      (fun x ↦ if 0 < f x then x - (f x / ‖g x‖ ^ 2) • g x else x)).Nonempty := by
    rw [fixedPoints_subgradProj_eq hC hg]; exact hC
  refine ⟨δ, hδ, hfix, hS, hδ, fun x hxS ↦ ?_⟩
  rw [fixedPoints_subgradProj_eq hC hg]
  by_cases hfx : 0 < f x
  · let t : ℝ := f x / (f x + γ); have hdenom : 0 < f x + γ := add_pos hfx hγ
    have ht0 : 0 < t := div_pos hfx hdenom
    have ht1 : t < 1 := (div_lt_one hdenom).mpr (by linarith)
    let w : H := (1 - t) • x + t • z
    have hw_mem : w ∈ {y : H | f y ≤ 0} := by
      have hconv_w := hf_conv.2 (Set.mem_univ x) (Set.mem_univ z) (sub_nonneg.mpr ht1.le) ht0.le
        (sub_add_cancel 1 t)
      have hval : (1 - t) * f x + t * f z = 0 := by
        dsimp only [t, γ]; rw [← sub_eq_add_neg] at hdenom ⊢; field_simp [hdenom.ne']; ring
      simpa only [Set.mem_ofPred_eq, smul_eq_mul, hval] using hconv_w
    have hinf_le : Metric.infDist x {y : H | f y ≤ 0} ≤ t * ‖x - z‖ := by
      have hx_sub : x - w = t • (x - z) := by dsimp only [w]; module
      calc Metric.infDist x {y : H | f y ≤ 0} ≤ dist x w := Metric.infDist_le_dist_of_mem hw_mem
        _ = ‖x - w‖ := dist_eq_norm x w
        _ = t * ‖x - z‖ := by rw [hx_sub, norm_smul, Real.norm_of_nonneg ht0.le]
    have hxz_le : ‖x - z‖ ≤ R' :=
      ((dist_eq_norm x z) ▸ Metric.mem_closedBall.mp (hR hxS)).trans (le_max_left R 1)
    have hfx_le : f x ≤
        M' * ‖(if 0 < f x then x - (f x / ‖g x‖ ^ 2) • g x else x) - x‖ := by
      have hg_le : max ‖g x‖ 1 ≤ M' :=
        max_le ((hM x hxS (g x) (hg x)).trans (le_max_left M 1)) (le_max_right M 1)
      exact (le_max_left _ _).trans ((norm_subgradProj_sub_self hC hg x).trans
        (mul_le_mul_of_nonneg_right hg_le (norm_nonneg _)))
    have hdist_le : Metric.infDist x {y : H | f y ≤ 0} ≤ (f x / γ) * R' :=
      hinf_le.trans (mul_le_mul (div_le_div_of_nonneg_left hfx.le hγ (by linarith)) hxz_le
        (norm_nonneg _) (div_nonneg hfx.le hγ.le))
    calc δ * Metric.infDist x {y : H | f y ≤ 0}
        ≤ (γ / (M' * R')) * ((f x / γ) * R') := mul_le_mul_of_nonneg_left hdist_le hδ.le
      _ = M'⁻¹ * f x := by field_simp [hγ.ne', hM'_pos.ne', hR'_pos.ne']
      _ ≤ M'⁻¹ * (M' * ‖(if 0 < f x then x - (f x / ‖g x‖ ^ 2) • g x else x) - x‖) :=
          mul_le_mul_of_nonneg_left hfx_le (inv_nonneg.mpr hM'_pos.le)
      _ = ‖(if 0 < f x then x - (f x / ‖g x‖ ^ 2) • g x else x) - x‖ :=
          inv_mul_cancel_left₀ hM'_pos.ne' _
  · rw [Metric.infDist_zero_of_mem (not_lt.mp hfx), mul_zero]; exact norm_nonneg _

end ExampleSubgradProj

section ExampleProximal

/-- Under a subdifferential error bound on a sublevel set `S_ε`, the proximal operator
`VariationalAnalysis.proximalOp φ t` (`t > 0`) is `(t / (L + t))`-linearly regular over `S_ε`. -/
theorem isLinearlyRegularOver_proximalOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    {x₀ : H} (hx₀ : x₀ ∈ {x : H | IsMinOn φ Set.univ x}) {t : ℝ≥0} (ht : 0 < t)
    {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (heb : ∀ x ∈ {x : H | φ x ≤ (((φ x₀).toReal + ε : ℝ) : EReal)},
      ∀ v ∈ TauCeti.subdifferential (innerₗ H) φ x,
        Metric.infDist x {x : H | IsMinOn φ Set.univ x} ≤ L * ‖v‖) :
    IsLinearlyRegularOver ((t : ℝ) / (L + t)) (VariationalAnalysis.proximalOp φ t)
      {x : H | φ x ≤ (((φ x₀).toReal + ε : ℝ) : EReal)} := by
  set M : Set H := {x : H | IsMinOn φ Set.univ x}
  set Sε : Set H := {x : H | φ x ≤ (((φ x₀).toReal + ε : ℝ) : EReal)}
  have hfix : Function.fixedPoints (VariationalAnalysis.proximalOp φ t) = M :=
    VariationalAnalysis.fixedPoints_proximalOp hφ hconv hlsc ht
  have hx₀_top : φ x₀ ≠ ⊤ := by
    obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top; exact ne_top_of_le_ne_top hz₀ (isMinOn_univ_iff.mp hx₀ z₀)
  have hx₀_mem : x₀ ∈ Sε := by
    change φ x₀ ≤ (((φ x₀).toReal + ε : ℝ) : EReal)
    conv_lhs => rw [← EReal.coe_toReal hx₀_top (hφ.ne_bot x₀)]
    rw [EReal.coe_le_coe_iff]; linarith
  have ht_pos : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
  have hLt_pos : 0 < L + t := add_pos hL ht_pos
  have hδ_pos : 0 < (t : ℝ) / (L + t) := div_pos ht_pos hLt_pos
  refine ⟨hfix ▸ ⟨x₀, hx₀⟩, ⟨x₀, hx₀_mem⟩, hδ_pos, fun x hxS ↦ ?_⟩
  rw [hfix]; set p : H := VariationalAnalysis.proximalOp φ t x
  have hp_sub := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hφ hconv hlsc ht x
  have hp_mem : p ∈ Sε := by
    have hmy := VariationalAnalysis.moreauYosida_eq_apply_proximalOp_add hφ hconv hlsc ht x
    have hnonneg : (0 : EReal) ≤ ((‖x - p‖ ^ 2 / (2 * (t : ℝ)) : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (div_nonneg (sq_nonneg _) (by positivity))
    have hφp_le : φ p ≤ φ x := calc
      φ p = φ p + 0 := (add_zero _).symm
      _ ≤ φ p + ((‖x - p‖ ^ 2 / (2 * (t : ℝ)) : ℝ) : EReal) := by gcongr
      _ = TauCeti.moreauYosida φ t x := hmy.symm
      _ ≤ φ x := TauCeti.moreauYosida_le_self φ t x
    exact hφp_le.trans hxS
  have heb_p := heb p hp_mem ((t : ℝ)⁻¹ • (x - p)) hp_sub
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), norm_sub_rev] at heb_p
  have htri : Metric.infDist x M ≤ ‖p - x‖ + Metric.infDist p M := calc
    Metric.infDist x M ≤ Metric.infDist p M + dist x p := Metric.infDist_le_infDist_add_dist
    _ = ‖p - x‖ + Metric.infDist p M := by rw [dist_eq_norm, norm_sub_rev, add_comm]
  have hbound : Metric.infDist x M ≤ (1 + L * (t : ℝ)⁻¹) * ‖p - x‖ := by linarith
  have hcoef : ((t : ℝ) / (L + t)) * (1 + L * (t : ℝ)⁻¹) = 1 := by
    field_simp [ht_pos.ne', hLt_pos.ne']; ring
  calc ((t : ℝ) / (L + t)) * Metric.infDist x M
      ≤ ((t : ℝ) / (L + t)) * ((1 + L * (t : ℝ)⁻¹) * ‖p - x‖) :=
        mul_le_mul_of_nonneg_left hbound hδ_pos.le
    _ = ‖p - x‖ := by rw [← mul_assoc, hcoef, one_mul]

end ExampleProximal

section ExampleAlternatingDistProj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Alternating-distance projection onto two sets `A` and `B`: selects `Optimization.metricProj A x`
when `Metric.infDist x B ≤ Metric.infDist x A`, and `Optimization.metricProj B x` otherwise. -/
noncomputable def alternatingDistProj (A B : Set H) (x : H) : H :=
  if Metric.infDist x B ≤ Metric.infDist x A then Optimization.metricProj A x
  else Optimization.metricProj B x

theorem alternatingDistProj_def (A B : Set H) (x : H) :
    alternatingDistProj A B x =
      if Metric.infDist x B ≤ Metric.infDist x A then Optimization.metricProj A x
      else Optimization.metricProj B x := rfl

private lemma norm_alternatingDistProj_sub_self {A B : Set H}
    (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (hB_closed : IsClosed B) (hB_conv : Convex ℝ B) (hAB : (A ∩ B).Nonempty) (x : H) :
    ‖alternatingDistProj A B x - x‖ = max (Metric.infDist x A) (Metric.infDist x B) := by
  have hdist {C : Set H} (hC_ne : C.Nonempty) (hC_cl : IsClosed C) (hC_cv : Convex ℝ C) :
      ‖Optimization.metricProj C x - x‖ = Metric.infDist x C := by
    rw [norm_sub_rev, Optimization.metricProj_eq_hilbertProjection hC_ne hC_cl hC_cv x,
      GameTheory.norm_sub_hilbertProjection_eq_iInf C hC_ne hC_cl.isComplete hC_cv x,
      Metric.infDist_eq_iInf]
    exact iInf_congr fun w ↦ (dist_eq_norm x w.1).symm
  rw [alternatingDistProj_def]; split_ifs with h
  · rw [hdist (hAB.mono Set.inter_subset_left) hA_closed hA_conv, max_eq_left h]
  · rw [hdist (hAB.mono Set.inter_subset_right) hB_closed hB_conv,
      max_eq_right (le_of_lt (not_le.mp h))]

/-- The alternating-distance projection `alternatingDistProj A B` satisfies the cutter inequality
for every `z ∈ A ∩ B`. -/
theorem inner_sub_alternatingDistProj_le_zero {A B : Set H}
    (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (hB_closed : IsClosed B) (hB_conv : Convex ℝ B) (hAB : (A ∩ B).Nonempty)
    (x : H) {z : H} (hz : z ∈ A ∩ B) :
    ⟪z - alternatingDistProj A B x, x - alternatingDistProj A B x⟫_ℝ ≤ 0 := by
  rw [alternatingDistProj_def]; split_ifs <;> rw [real_inner_comm]
  · exact Optimization.inner_sub_metricProj_le_zero (hAB.mono Set.inter_subset_left)
      hA_closed hA_conv x hz.1
  · exact Optimization.inner_sub_metricProj_le_zero (hAB.mono Set.inter_subset_right)
      hB_closed hB_conv x hz.2

/-- The fixed-point set of `alternatingDistProj A B` equals `A ∩ B`. -/
theorem fixedPoints_alternatingDistProj {A B : Set H}
    (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (hB_closed : IsClosed B) (hB_conv : Convex ℝ B) (hAB : (A ∩ B).Nonempty) :
    Function.fixedPoints (alternatingDistProj A B) = A ∩ B := by
  ext x
  rw [Function.mem_fixedPoints_iff, ← sub_eq_zero, ← norm_eq_zero,
    norm_alternatingDistProj_sub_self hA_closed hA_conv hB_closed hB_conv hAB x]
  have hmax0 : max (Metric.infDist x A) (Metric.infDist x B) = 0 ↔
      Metric.infDist x A = 0 ∧ Metric.infDist x B = 0 :=
    ⟨fun h ↦ ⟨le_antisymm ((le_max_left _ _).trans_eq h) Metric.infDist_nonneg,
        le_antisymm ((le_max_right _ _).trans_eq h) Metric.infDist_nonneg⟩,
      fun ⟨h1, h2⟩ ↦ by rw [h1, h2, max_self]⟩
  rw [hmax0, ← hA_closed.mem_iff_infDist_zero (hAB.mono Set.inter_subset_left),
    ← hB_closed.mem_iff_infDist_zero (hAB.mono Set.inter_subset_right), Set.mem_inter_iff]

/-- The alternating-distance projection `alternatingDistProj A B` is a cutter. -/
theorem isCutter_alternatingDistProj {A B : Set H}
    (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (hB_closed : IsClosed B) (hB_conv : Convex ℝ B) (hAB : (A ∩ B).Nonempty) :
    IsCutter (alternatingDistProj A B) := by
  refine isCutter_iff.mpr ⟨?_, fun x z hz ↦ ?_⟩
  · rw [fixedPoints_alternatingDistProj hA_closed hA_conv hB_closed hB_conv hAB]; exact hAB
  · rw [fixedPoints_alternatingDistProj hA_closed hA_conv hB_closed hB_conv hAB] at hz
    exact inner_sub_alternatingDistProj_le_zero hA_closed hA_conv hB_closed hB_conv hAB x hz

/-- Regularity of `alternatingDistProj A B` over `S` characterizes regularity of the pair
`{A, B}` over `S`. -/
theorem isRegularOver_alternatingDistProj_iff {A B S : Set H}
    (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (hB_closed : IsClosed B) (hB_conv : Convex ℝ B) (hAB : (A ∩ B).Nonempty) :
    IsRegularOver (alternatingDistProj A B) S ↔
      S.Nonempty ∧ ∀ x : ℕ → H, (∀ k, x k ∈ S) →
        Tendsto (fun k ↦ max (Metric.infDist (x k) A) (Metric.infDist (x k) B)) atTop (𝓝 0) →
        Tendsto (fun k ↦ Metric.infDist (x k) (A ∩ B)) atTop (𝓝 0) := by
  have hfix := fixedPoints_alternatingDistProj hA_closed hA_conv hB_closed hB_conv hAB
  have hnorm (w : H) : ‖alternatingDistProj A B w - w‖ =
      max (Metric.infDist w A) (Metric.infDist w B) :=
    norm_alternatingDistProj_sub_self hA_closed hA_conv hB_closed hB_conv hAB w
  rw [isRegularOver_iff, hfix]; simp only [hAB, true_and, hnorm]

/-- Regularity of `alternatingDistProj A B` over `S` is equivalent to `IsRegularSetPairOver A B S`.
-/
theorem isRegularOver_alternatingDistProj_iff_setPair {A B S : Set H}
    (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (hB_closed : IsClosed B) (hB_conv : Convex ℝ B) (hAB : (A ∩ B).Nonempty) :
    IsRegularOver (alternatingDistProj A B) S ↔ IsRegularSetPairOver A B S := by
  rw [isRegularOver_alternatingDistProj_iff hA_closed hA_conv hB_closed hB_conv hAB,
    isRegularSetPairOver_iff]
  simp only [hA_closed, hA_conv, hB_closed, hB_conv, hAB, true_and]

/-- `δ`-linear regularity of `alternatingDistProj A B` over `S` characterizes `δ⁻¹`-linear
regularity of the pair `{A, B}` over `S`. -/
theorem isLinearlyRegularOver_alternatingDistProj_iff {δ : ℝ} {A B S : Set H}
    (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (hB_closed : IsClosed B) (hB_conv : Convex ℝ B) (hAB : (A ∩ B).Nonempty) :
    IsLinearlyRegularOver δ (alternatingDistProj A B) S ↔
      S.Nonempty ∧ 0 < δ ∧
        ∀ x ∈ S,
          Metric.infDist x (A ∩ B) ≤ δ⁻¹ * max (Metric.infDist x A) (Metric.infDist x B) := by
  have hfix := fixedPoints_alternatingDistProj hA_closed hA_conv hB_closed hB_conv hAB
  have hnorm (w : H) : ‖alternatingDistProj A B w - w‖ =
      max (Metric.infDist w A) (Metric.infDist w B) :=
    norm_alternatingDistProj_sub_self hA_closed hA_conv hB_closed hB_conv hAB w
  rw [isLinearlyRegularOver_iff, hfix]; simp only [hAB, true_and, hnorm]
  refine and_congr_right fun _ ↦ and_congr_right fun hδ ↦ forall₂_congr fun x _ ↦ ?_
  rw [← le_inv_mul_iff₀ hδ]

/-- `δ`-linear regularity of `alternatingDistProj A B` over `S` is equivalent to
`IsLinearlyRegularSetPairOver δ⁻¹ A B S`. -/
theorem isLinearlyRegularOver_alternatingDistProj_iff_setPair {δ : ℝ} {A B S : Set H}
    (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (hB_closed : IsClosed B) (hB_conv : Convex ℝ B) (hAB : (A ∩ B).Nonempty) :
    IsLinearlyRegularOver δ (alternatingDistProj A B) S ↔
      IsLinearlyRegularSetPairOver δ⁻¹ A B S := by
  rw [isLinearlyRegularOver_alternatingDistProj_iff hA_closed hA_conv hB_closed hB_conv hAB,
    isLinearlyRegularSetPairOver_iff]
  simp only [hA_closed, hA_conv, hB_closed, hB_conv, hAB, true_and, inv_pos]

end ExampleAlternatingDistProj

/-! ### Fejér Monotone Sequences -/

section FejerMonotoneLemmas

/-- Characterization of weak convergence of a Fejér monotone sequence in a Hilbert space: `x`
converges weakly to some `xStar ∈ C` if and only if every weak subsequential cluster point of `x`
belongs to `C`. -/
theorem lem_FM_i {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C : Set H} {x : ℕ → H} (hC : C.Nonempty) (hx : Metric.IsFejerMonotone C x) :
    (∃ xStar ∈ C, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar))) ↔
      ∀ (φ : ℕ → ℕ) (z : H), StrictMono φ →
        Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ C := by
  constructor
  · rintro ⟨xStar, hxStar, hx_lim⟩ φ z hφ hsub
    exact (toWeakSpace ℝ H).injective
      (tendsto_nhds_unique hsub (hx_lim.comp hφ.tendsto_atTop)) ▸ hxStar
  · intro hcluster
    obtain ⟨xStar, ⟨hxStar, hx_lim⟩, -⟩ :=
      hx.existsUnique_mem_and_tendsto_toWeakSpace hC fun φ hφ z hz ↦ hcluster φ z hφ hz
    exact ⟨xStar, hxStar, hx_lim⟩

/-- Counterexample showing that strong convergence in `lem_FM_ii` fails without closedness of `C`:
on `ℝ` with the nonempty open convex set `C = (-1, 0)` and `x k = 2⁻¹ ^ k`, `x` is Fejér
monotone with respect to `C` and `Metric.infDist (x k) C → 0`, yet `x` does not converge to any
point of `C`. -/
theorem lem_FM_ii_counterexample :
    let C : Set ℝ := Set.Ioo (-1 : ℝ) 0
    let x : ℕ → ℝ := fun k ↦ (2⁻¹ : ℝ) ^ k
    C.Nonempty ∧ Convex ℝ C ∧ Metric.IsFejerMonotone C x ∧
      Tendsto (fun k ↦ Metric.infDist (x k) C) atTop (𝓝 0) ∧
      ¬ ∃ xStar ∈ C, Tendsto x atTop (𝓝 xStar) := by
  intro C x
  refine ⟨⟨-(2⁻¹ : ℝ), by norm_num, by norm_num⟩, convex_Ioo (-1 : ℝ) 0, ?_, ?_, ?_⟩
  · rw [Metric.isFejerMonotone_iff]; intro z hz k; rw [Set.mem_Ioo] at hz
    have hx_nonneg (n : ℕ) : 0 ≤ (2⁻¹ : ℝ) ^ n := pow_nonneg (by norm_num) n
    have hstep : x (k + 1) ≤ x k := by dsimp only [x]; rw [pow_succ]; nlinarith [hx_nonneg k]
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos (by dsimp only [x]; linarith [hx_nonneg (k + 1)]),
      abs_of_pos (by dsimp only [x]; linarith [hx_nonneg k])]; linarith
  · have hx_lim : Tendsto x atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hupper (k : ℕ) : Metric.infDist (x k) C ≤ (3 / 2 : ℝ) * x k := by
      have hzk : -(2⁻¹ : ℝ) ^ (k + 1) ∈ C := by
        have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 1) := by positivity
        have hle : (2⁻¹ : ℝ) ^ (k + 1) ≤ 2⁻¹ := by
          rw [pow_succ']
          exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
        exact ⟨by linarith, by linarith⟩
      calc Metric.infDist (x k) C ≤ dist (x k) (-(2⁻¹ : ℝ) ^ (k + 1)) :=
            Metric.infDist_le_dist_of_mem hzk
        _ = (3 / 2 : ℝ) * x k := by
            dsimp only [x]; rw [Real.dist_eq, sub_neg_eq_add, abs_of_pos (by positivity), pow_succ]
            ring
    exact squeeze_zero (fun _ ↦ Metric.infDist_nonneg) hupper
      (by simpa using hx_lim.const_mul (3 / 2))
  · rintro ⟨xStar, hxStar, hlim⟩
    have hx_lim : Tendsto x atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have heq : xStar = 0 := tendsto_nhds_unique hlim hx_lim
    rw [heq, Set.mem_Ioo] at hxStar; linarith

/-- Sharp strong convergence criterion for Fejér monotone sequences in a complete normed space:
when `C` is nonempty and closed, `x` converges strongly to some `xStar ∈ C` if and only if
`Metric.infDist (x k) C → 0`. -/
theorem lem_FM_ii {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    {C : Set H} {x : ℕ → H} (hC : C.Nonempty) (hC_closed : IsClosed C)
    (hx : Metric.IsFejerMonotone C x) :
    (∃ xStar ∈ C, Tendsto x atTop (𝓝 xStar)) ↔
      Tendsto (fun k ↦ Metric.infDist (x k) C) atTop (𝓝 0) :=
  hx.exists_mem_and_tendsto_iff_tendsto_infDist_zero hC hC_closed

/-- If `x` is Fejér monotone with respect to `C` and converges strongly to `xStar ∈ C`, then
`‖x k - xStar‖ ≤ 2 * Metric.infDist (x k) C` for all `k`. -/
theorem lem_FM_iii {H : Type*} [NormedAddCommGroup H] {C : Set H} {x : ℕ → H} {xStar : H}
    (hx : Metric.IsFejerMonotone C x) (hxStar : xStar ∈ C) (hlim : Tendsto x atTop (𝓝 xStar))
    (k : ℕ) : ‖x k - xStar‖ ≤ 2 * Metric.infDist (x k) C := by
  have hle_two_dist : ∀ z ∈ C, ‖x k - xStar‖ ≤ 2 * dist (x k) z := fun z hz ↦ by
    have htri (n : ℕ) (hkn : k ≤ n) : ‖x k - xStar‖ ≤ 2 * dist (x k) z + dist (x n) xStar := by
      have hfm : dist (x n) z ≤ dist (x k) z := hx.dist_le_of_le hz hkn
      have h1 := dist_triangle (x k) z xStar; have h2 := dist_triangle z (x n) xStar
      rw [dist_comm z (x n)] at h2; rw [← dist_eq_norm]; linarith
    have hdist_lim : Tendsto (fun n ↦ 2 * dist (x k) z + dist (x n) xStar)
        atTop (𝓝 (2 * dist (x k) z)) := by
      simpa only [add_zero] using tendsto_const_nhds.add (tendsto_iff_dist_tendsto_zero.mp hlim)
    exact ge_of_tendsto hdist_lim (eventually_atTop.mpr ⟨k, htri⟩)
  have hinf : (2 : ℝ)⁻¹ * ‖x k - xStar‖ ≤ Metric.infDist (x k) C :=
    (Metric.le_infDist ⟨xStar, hxStar⟩).mpr fun z hz ↦
      (inv_mul_le_iff₀ two_pos).mpr (hle_two_dist z hz)
  linarith

end FejerMonotoneLemmas

end Papers.arxiv_2502_06642
