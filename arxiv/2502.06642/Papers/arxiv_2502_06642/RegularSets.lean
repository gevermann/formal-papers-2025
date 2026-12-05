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

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.Basic

import PaperLib.Optimization.Convex.PolyhedralErrorBound
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Regular Pairs of Closed Convex Sets

Regularity and linear regularity of pairs `{A, B}` of closed convex sets in real inner product
and Hilbert spaces, over a nonempty subset `S`, globally, and boundedly:

1. **Definitions and basic API**: `IsRegularSetPairOver`, `IsRegularSetPair`,
   `IsBoundedlyRegularSetPair`, `IsLinearlyRegularSetPairOver`, `IsLinearlyRegularSetPair`, and
   `IsBoundedlyLinearlyRegularSetPair`, together with `_def`/`_iff` unfolding APIs, symmetry in
   `(A, B)`, subset monotonicity in `S`, the implication from linear regularity to regularity, and
   closed-ball characterizations of bounded (linear) regularity.
2. **Sufficient conditions for regular and boundedly linearly regular pairs**:
   - In finite-dimensional real inner product spaces, every pair of closed convex sets with
     nonempty intersection is boundedly regular (`isBoundedlyRegularSetPair_of_finiteDimensional`).
   - Any pair of intersecting closed half-spaces in a real inner product space is linearly regular
     (`exists_isLinearlyRegularSetPair_halfspaces`).
   - In a real Hilbert space, if `A ∩ interior B` is nonempty, then `{A, B}` is boundedly linearly
     regular (`isBoundedlyLinearlyRegularSetPair_of_inter_interior`).
   - In finite-dimensional real inner product spaces, if `A` is a half-space and
     `A ∩ intrinsicInterior ℝ B` is nonempty, then `{A, B}` is boundedly linearly regular
     (`isBoundedlyLinearlyRegularSetPair_halfspace_of_inter_intrinsicInterior`).
   - In finite-dimensional real inner product spaces, if
     `intrinsicInterior ℝ A ∩ intrinsicInterior ℝ B` is nonempty (transversality), then `{A, B}`
     is boundedly linearly regular (`isBoundedlyLinearlyRegularSetPair_of_inter_intrinsicInterior`).

## Main declarations

* `IsRegularSetPairOver`, `IsRegularSetPair`, `IsBoundedlyRegularSetPair`: regularity of a pair of
  closed convex sets.
* `IsLinearlyRegularSetPairOver`, `IsLinearlyRegularSetPair`, `IsBoundedlyLinearlyRegularSetPair`:
  linear regularity of a pair of closed convex sets.
* `IsLinearlyRegularSetPairOver.isRegularSetPairOver`,
  `IsBoundedlyLinearlyRegularSetPair.isBoundedlyRegularSetPair`: linear regularity implies
  regularity.
* `isBoundedlyRegularSetPair_iff_closedBall`, `isBoundedlyLinearlyRegularSetPair_iff_closedBall`:
  closed-ball characterizations of bounded regularity and bounded linear regularity.
* `norm_sub_metricProj_eq_infDist`: distance identity `‖x - P_Ω(x)‖ = d(x, Ω)`.
* `isBoundedlyRegularSetPair_of_finiteDimensional`,
  `exists_isLinearlyRegularSetPair_halfspaces`,
  `isBoundedlyLinearlyRegularSetPair_of_inter_interior`,
  `isBoundedlyLinearlyRegularSetPair_halfspace_of_inter_intrinsicInterior`,
  `isBoundedlyLinearlyRegularSetPair_of_inter_intrinsicInterior`: the five sufficient conditions
  for regular and boundedly linearly regular pairs.

## Source correspondence

Anchored to `CRZ20250206.tex` (`arXiv:2502.06642v1`), Section 2.3
`\label{sec:regular_sets}`:

* `\label{d-SR}`: `IsRegularSetPairOver`, `IsRegularSetPair`, `IsBoundedlyRegularSetPair`,
  `IsLinearlyRegularSetPairOver`, `IsLinearlyRegularSetPair`, `IsBoundedlyLinearlyRegularSetPair`.
* `\label{ex:RegSets}` (i): `isBoundedlyRegularSetPair_of_finiteDimensional`.
* `\label{ex:RegSets}` (ii): `exists_isLinearlyRegularSetPair_halfspaces`.
* `\label{ex:RegSets}` (iii): `isBoundedlyLinearlyRegularSetPair_of_inter_interior`.
* `\label{ex:RegSets}` (iv):
  `isBoundedlyLinearlyRegularSetPair_halfspace_of_inter_intrinsicInterior`.
* `\label{ex:RegSets}` (v):
  `isBoundedlyLinearlyRegularSetPair_of_inter_intrinsicInterior`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2502_06642

/-! ### Definitions and basic API for regular pairs of sets -/

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A pair `{A, B}` of closed convex subsets of `H` with `(A ∩ B).Nonempty` is regular over a
nonempty set `S` if every sequence in `S` with `max (infDist x_k A) (infDist x_k B) → 0`
satisfies `infDist x_k (A ∩ B) → 0`. -/
def IsRegularSetPairOver (A B S : Set H) : Prop :=
  IsClosed A ∧ Convex ℝ A ∧ IsClosed B ∧ Convex ℝ B ∧ (A ∩ B).Nonempty ∧ S.Nonempty ∧
    ∀ x : ℕ → H, (∀ k, x k ∈ S) →
      Tendsto (fun k ↦ max (infDist (x k) A) (infDist (x k) B)) atTop (𝓝 0) →
      Tendsto (fun k ↦ infDist (x k) (A ∩ B)) atTop (𝓝 0)

/-- Definitional unfolding of `IsRegularSetPairOver`. -/
theorem isRegularSetPairOver_def (A B S : Set H) :
    IsRegularSetPairOver A B S =
      (IsClosed A ∧ Convex ℝ A ∧ IsClosed B ∧ Convex ℝ B ∧ (A ∩ B).Nonempty ∧ S.Nonempty ∧
        ∀ x : ℕ → H, (∀ k, x k ∈ S) →
          Tendsto (fun k ↦ max (infDist (x k) A) (infDist (x k) B)) atTop (𝓝 0) →
          Tendsto (fun k ↦ infDist (x k) (A ∩ B)) atTop (𝓝 0)) :=
  rfl

/-- Logical equivalence unfolding `IsRegularSetPairOver`. -/
@[simp, grind =]
theorem isRegularSetPairOver_iff {A B S : Set H} :
    IsRegularSetPairOver A B S ↔
      IsClosed A ∧ Convex ℝ A ∧ IsClosed B ∧ Convex ℝ B ∧ (A ∩ B).Nonempty ∧ S.Nonempty ∧
        ∀ x : ℕ → H, (∀ k, x k ∈ S) →
          Tendsto (fun k ↦ max (infDist (x k) A) (infDist (x k) B)) atTop (𝓝 0) →
          Tendsto (fun k ↦ infDist (x k) (A ∩ B)) atTop (𝓝 0) :=
  Iff.rfl

/-- A pair `{A, B}` is regular if it is regular over the whole space `Set.univ`. -/
def IsRegularSetPair (A B : Set H) : Prop :=
  IsRegularSetPairOver A B Set.univ

/-- Definitional unfolding of `IsRegularSetPair`. -/
theorem isRegularSetPair_def (A B : Set H) :
    IsRegularSetPair A B = IsRegularSetPairOver A B Set.univ :=
  rfl

/-- Logical equivalence unfolding `IsRegularSetPair`. -/
@[simp, grind =]
theorem isRegularSetPair_iff {A B : Set H} :
    IsRegularSetPair A B ↔
      IsClosed A ∧ Convex ℝ A ∧ IsClosed B ∧ Convex ℝ B ∧ (A ∩ B).Nonempty ∧
        ∀ x : ℕ → H,
          Tendsto (fun k ↦ max (infDist (x k) A) (infDist (x k) B)) atTop (𝓝 0) →
          Tendsto (fun k ↦ infDist (x k) (A ∩ B)) atTop (𝓝 0) := by
  simp [IsRegularSetPair, isRegularSetPairOver_iff]

/-- A pair `{A, B}` is boundedly regular if it is regular over every nonempty bounded set `S`. -/
def IsBoundedlyRegularSetPair (A B : Set H) : Prop :=
  ∀ S : Set H, S.Nonempty → Bornology.IsBounded S → IsRegularSetPairOver A B S

/-- Definitional unfolding of `IsBoundedlyRegularSetPair`. -/
theorem isBoundedlyRegularSetPair_def (A B : Set H) :
    IsBoundedlyRegularSetPair A B =
      (∀ S : Set H, S.Nonempty → Bornology.IsBounded S → IsRegularSetPairOver A B S) :=
  rfl

/-- Logical equivalence unfolding `IsBoundedlyRegularSetPair`. -/
@[simp, grind =]
theorem isBoundedlyRegularSetPair_iff {A B : Set H} :
    IsBoundedlyRegularSetPair A B ↔
      ∀ S : Set H, S.Nonempty → Bornology.IsBounded S → IsRegularSetPairOver A B S :=
  Iff.rfl

/-- A pair `{A, B}` of closed convex subsets of `H` with `(A ∩ B).Nonempty` is `κ`-linearly
regular (`κ > 0`) over a nonempty set `S` if `infDist x (A ∩ B) ≤ κ * max (infDist x A)
(infDist x B)` for all `x ∈ S`. -/
def IsLinearlyRegularSetPairOver (κ : ℝ) (A B S : Set H) : Prop :=
  IsClosed A ∧ Convex ℝ A ∧ IsClosed B ∧ Convex ℝ B ∧ (A ∩ B).Nonempty ∧ S.Nonempty ∧ 0 < κ ∧
    ∀ x ∈ S, infDist x (A ∩ B) ≤ κ * max (infDist x A) (infDist x B)

/-- Definitional unfolding of `IsLinearlyRegularSetPairOver`. -/
theorem isLinearlyRegularSetPairOver_def (κ : ℝ) (A B S : Set H) :
    IsLinearlyRegularSetPairOver κ A B S =
      (IsClosed A ∧ Convex ℝ A ∧ IsClosed B ∧ Convex ℝ B ∧ (A ∩ B).Nonempty ∧ S.Nonempty ∧
        0 < κ ∧ ∀ x ∈ S, infDist x (A ∩ B) ≤ κ * max (infDist x A) (infDist x B)) :=
  rfl

/-- Logical equivalence unfolding `IsLinearlyRegularSetPairOver`. -/
@[simp, grind =]
theorem isLinearlyRegularSetPairOver_iff {κ : ℝ} {A B S : Set H} :
    IsLinearlyRegularSetPairOver κ A B S ↔
      IsClosed A ∧ Convex ℝ A ∧ IsClosed B ∧ Convex ℝ B ∧ (A ∩ B).Nonempty ∧ S.Nonempty ∧
        0 < κ ∧ ∀ x ∈ S, infDist x (A ∩ B) ≤ κ * max (infDist x A) (infDist x B) :=
  Iff.rfl

/-- A pair `{A, B}` is `κ`-linearly regular if it is `κ`-linearly regular over `Set.univ`. -/
def IsLinearlyRegularSetPair (κ : ℝ) (A B : Set H) : Prop :=
  IsLinearlyRegularSetPairOver κ A B Set.univ

/-- Definitional unfolding of `IsLinearlyRegularSetPair`. -/
theorem isLinearlyRegularSetPair_def (κ : ℝ) (A B : Set H) :
    IsLinearlyRegularSetPair κ A B = IsLinearlyRegularSetPairOver κ A B Set.univ :=
  rfl

/-- Logical equivalence unfolding `IsLinearlyRegularSetPair`. -/
@[simp, grind =]
theorem isLinearlyRegularSetPair_iff {κ : ℝ} {A B : Set H} :
    IsLinearlyRegularSetPair κ A B ↔
      IsClosed A ∧ Convex ℝ A ∧ IsClosed B ∧ Convex ℝ B ∧ (A ∩ B).Nonempty ∧ 0 < κ ∧
        ∀ x : H, infDist x (A ∩ B) ≤ κ * max (infDist x A) (infDist x B) := by
  simp [IsLinearlyRegularSetPair, isLinearlyRegularSetPairOver_iff]

/-- A pair `{A, B}` is boundedly linearly regular if for every nonempty bounded set `S` there
exists `κ > 0` such that `{A, B}` is `κ`-linearly regular over `S`. -/
def IsBoundedlyLinearlyRegularSetPair (A B : Set H) : Prop :=
  ∀ S : Set H, S.Nonempty → Bornology.IsBounded S →
    ∃ κ > 0, IsLinearlyRegularSetPairOver κ A B S

/-- Definitional unfolding of `IsBoundedlyLinearlyRegularSetPair`. -/
theorem isBoundedlyLinearlyRegularSetPair_def (A B : Set H) :
    IsBoundedlyLinearlyRegularSetPair A B =
      (∀ S : Set H, S.Nonempty → Bornology.IsBounded S →
        ∃ κ > 0, IsLinearlyRegularSetPairOver κ A B S) :=
  rfl

/-- Logical equivalence unfolding `IsBoundedlyLinearlyRegularSetPair`. -/
@[simp, grind =]
theorem isBoundedlyLinearlyRegularSetPair_iff {A B : Set H} :
    IsBoundedlyLinearlyRegularSetPair A B ↔
      ∀ S : Set H, S.Nonempty → Bornology.IsBounded S →
        ∃ κ > 0, IsLinearlyRegularSetPairOver κ A B S :=
  Iff.rfl

/-- Symmetry of `IsRegularSetPairOver` in `(A, B)`. -/
theorem IsRegularSetPairOver.symm {A B S : Set H} (h : IsRegularSetPairOver A B S) :
    IsRegularSetPairOver B A S := by
  rcases h with ⟨hAc, hAv, hBc, hBv, hAB, hS, hlim⟩
  refine ⟨hBc, hBv, hAc, hAv, by rwa [inter_comm], hS, fun x hxS hmax ↦ ?_⟩
  rw [inter_comm]
  exact hlim x hxS (by simpa [max_comm] using hmax)

/-- Commutativity of `IsRegularSetPairOver` in `(A, B)`. -/
theorem isRegularSetPairOver_comm {A B S : Set H} :
    IsRegularSetPairOver A B S ↔ IsRegularSetPairOver B A S :=
  ⟨IsRegularSetPairOver.symm, IsRegularSetPairOver.symm⟩

/-- Subset monotonicity of `IsRegularSetPairOver` with respect to `S`. -/
theorem IsRegularSetPairOver.mono {A B S S' : Set H} (h : IsRegularSetPairOver A B S)
    (hS' : S'.Nonempty) (hsub : S' ⊆ S) : IsRegularSetPairOver A B S' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hS', fun x hx hmax ↦
    h.2.2.2.2.2.2 x (fun k ↦ hsub (hx k)) hmax⟩

/-- Symmetry of `IsRegularSetPair` in `(A, B)`. -/
theorem IsRegularSetPair.symm {A B : Set H} (h : IsRegularSetPair A B) : IsRegularSetPair B A :=
  IsRegularSetPairOver.symm h

/-- Commutativity of `IsRegularSetPair` in `(A, B)`. -/
theorem isRegularSetPair_comm {A B : Set H} : IsRegularSetPair A B ↔ IsRegularSetPair B A :=
  ⟨IsRegularSetPair.symm, IsRegularSetPair.symm⟩

/-- Global regularity implies regularity over every nonempty subset `S`. -/
theorem IsRegularSetPair.isRegularSetPairOver {A B S : Set H} (h : IsRegularSetPair A B)
    (hS : S.Nonempty) : IsRegularSetPairOver A B S :=
  IsRegularSetPairOver.mono h hS (subset_univ S)

/-- Global regularity implies bounded regularity. -/
theorem IsRegularSetPair.isBoundedlyRegularSetPair {A B : Set H} (h : IsRegularSetPair A B) :
    IsBoundedlyRegularSetPair A B :=
  fun _ hS _ ↦ h.isRegularSetPairOver hS

/-- Symmetry of `IsBoundedlyRegularSetPair` in `(A, B)`. -/
theorem IsBoundedlyRegularSetPair.symm {A B : Set H} (h : IsBoundedlyRegularSetPair A B) :
    IsBoundedlyRegularSetPair B A :=
  fun S hS hbd ↦ (h S hS hbd).symm

/-- Commutativity of `IsBoundedlyRegularSetPair` in `(A, B)`. -/
theorem isBoundedlyRegularSetPair_comm {A B : Set H} :
    IsBoundedlyRegularSetPair A B ↔ IsBoundedlyRegularSetPair B A :=
  ⟨IsBoundedlyRegularSetPair.symm, IsBoundedlyRegularSetPair.symm⟩

/-- A boundedly regular pair has nonempty intersection. -/
theorem IsBoundedlyRegularSetPair.inter_nonempty {A B : Set H}
    (h : IsBoundedlyRegularSetPair A B) : (A ∩ B).Nonempty :=
  (h {0} (singleton_nonempty 0) Bornology.isBounded_singleton).2.2.2.2.1

/-- Symmetry of `IsLinearlyRegularSetPairOver` in `(A, B)`. -/
theorem IsLinearlyRegularSetPairOver.symm {κ : ℝ} {A B S : Set H}
    (h : IsLinearlyRegularSetPairOver κ A B S) : IsLinearlyRegularSetPairOver κ B A S := by
  rcases h with ⟨hAc, hAv, hBc, hBv, hAB, hS, hκ, hbound⟩
  refine ⟨hBc, hBv, hAc, hAv, by rwa [inter_comm], hS, hκ, fun x hxS ↦ ?_⟩
  rw [inter_comm, max_comm]
  exact hbound x hxS

/-- Commutativity of `IsLinearlyRegularSetPairOver` in `(A, B)`. -/
theorem isLinearlyRegularSetPairOver_comm {κ : ℝ} {A B S : Set H} :
    IsLinearlyRegularSetPairOver κ A B S ↔ IsLinearlyRegularSetPairOver κ B A S :=
  ⟨IsLinearlyRegularSetPairOver.symm, IsLinearlyRegularSetPairOver.symm⟩

/-- Subset monotonicity of `IsLinearlyRegularSetPairOver` with respect to `S`. -/
theorem IsLinearlyRegularSetPairOver.mono {κ : ℝ} {A B S S' : Set H}
    (h : IsLinearlyRegularSetPairOver κ A B S) (hS' : S'.Nonempty) (hsub : S' ⊆ S) :
    IsLinearlyRegularSetPairOver κ A B S' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hS', h.2.2.2.2.2.2.1,
    fun x hx ↦ h.2.2.2.2.2.2.2 x (hsub hx)⟩

/-- Increasing the constant `κ` preserves `IsLinearlyRegularSetPairOver`. -/
theorem IsLinearlyRegularSetPairOver.mono_const {κ κ' : ℝ} {A B S : Set H}
    (h : IsLinearlyRegularSetPairOver κ A B S) (hκ : κ ≤ κ') :
    IsLinearlyRegularSetPairOver κ' A B S := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    lt_of_lt_of_le h.2.2.2.2.2.2.1 hκ, fun x hx ↦ (h.2.2.2.2.2.2.2 x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hκ (le_max_of_le_left infDist_nonneg)

/-- Linear regularity over `S` implies regularity over `S`. -/
theorem IsLinearlyRegularSetPairOver.isRegularSetPairOver {κ : ℝ} {A B S : Set H}
    (h : IsLinearlyRegularSetPairOver κ A B S) : IsRegularSetPairOver A B S := by
  rcases h with ⟨hAc, hAv, hBc, hBv, hAB, hS, _, hbound⟩
  refine ⟨hAc, hAv, hBc, hBv, hAB, hS, fun x hxS hmax ↦ ?_⟩
  have hmul : Tendsto (fun k ↦ κ * max (infDist (x k) A) (infDist (x k) B)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hmax.const_mul κ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
    (fun _ ↦ infDist_nonneg) (fun k ↦ hbound (x k) (hxS k))

/-- Symmetry of `IsLinearlyRegularSetPair` in `(A, B)`. -/
theorem IsLinearlyRegularSetPair.symm {κ : ℝ} {A B : Set H}
    (h : IsLinearlyRegularSetPair κ A B) : IsLinearlyRegularSetPair κ B A :=
  IsLinearlyRegularSetPairOver.symm h

/-- Commutativity of `IsLinearlyRegularSetPair` in `(A, B)`. -/
theorem isLinearlyRegularSetPair_comm {κ : ℝ} {A B : Set H} :
    IsLinearlyRegularSetPair κ A B ↔ IsLinearlyRegularSetPair κ B A :=
  ⟨IsLinearlyRegularSetPair.symm, IsLinearlyRegularSetPair.symm⟩

/-- Global linear regularity implies linear regularity over every nonempty subset `S`. -/
theorem IsLinearlyRegularSetPair.isLinearlyRegularSetPairOver {κ : ℝ} {A B S : Set H}
    (h : IsLinearlyRegularSetPair κ A B) (hS : S.Nonempty) :
    IsLinearlyRegularSetPairOver κ A B S :=
  IsLinearlyRegularSetPairOver.mono h hS (subset_univ S)

/-- Global linear regularity implies global regularity. -/
theorem IsLinearlyRegularSetPair.isRegularSetPair {κ : ℝ} {A B : Set H}
    (h : IsLinearlyRegularSetPair κ A B) : IsRegularSetPair A B :=
  IsLinearlyRegularSetPairOver.isRegularSetPairOver h

/-- Global linear regularity implies bounded linear regularity. -/
theorem IsLinearlyRegularSetPair.isBoundedlyLinearlyRegularSetPair {κ : ℝ} {A B : Set H}
    (h : IsLinearlyRegularSetPair κ A B) : IsBoundedlyLinearlyRegularSetPair A B :=
  fun _ hS _ ↦ ⟨κ, h.2.2.2.2.2.2.1, h.isLinearlyRegularSetPairOver hS⟩

/-- Symmetry of `IsBoundedlyLinearlyRegularSetPair` in `(A, B)`. -/
theorem IsBoundedlyLinearlyRegularSetPair.symm {A B : Set H}
    (h : IsBoundedlyLinearlyRegularSetPair A B) : IsBoundedlyLinearlyRegularSetPair B A := by
  intro S hS hbd
  obtain ⟨κ, hκ, hlin⟩ := h S hS hbd
  exact ⟨κ, hκ, hlin.symm⟩

/-- Commutativity of `IsBoundedlyLinearlyRegularSetPair` in `(A, B)`. -/
theorem isBoundedlyLinearlyRegularSetPair_comm {A B : Set H} :
    IsBoundedlyLinearlyRegularSetPair A B ↔ IsBoundedlyLinearlyRegularSetPair B A :=
  ⟨IsBoundedlyLinearlyRegularSetPair.symm, IsBoundedlyLinearlyRegularSetPair.symm⟩

/-- A boundedly linearly regular pair has nonempty intersection. -/
theorem IsBoundedlyLinearlyRegularSetPair.inter_nonempty {A B : Set H}
    (h : IsBoundedlyLinearlyRegularSetPair A B) : (A ∩ B).Nonempty :=
  (h {0} (singleton_nonempty 0) Bornology.isBounded_singleton).choose_spec.2.2.2.2.2.1

/-- Bounded linear regularity implies bounded regularity. -/
theorem IsBoundedlyLinearlyRegularSetPair.isBoundedlyRegularSetPair {A B : Set H}
    (h : IsBoundedlyLinearlyRegularSetPair A B) : IsBoundedlyRegularSetPair A B := by
  intro S hS hbd
  obtain ⟨κ, _, hlin⟩ := h S hS hbd
  exact hlin.isRegularSetPairOver

/-- Closed-ball specialization of `IsBoundedlyRegularSetPair`. -/
theorem IsBoundedlyRegularSetPair.closedBall {A B : Set H}
    (h : IsBoundedlyRegularSetPair A B) (z : H) {r : ℝ} (hr : 0 ≤ r) :
    IsRegularSetPairOver A B (closedBall z r) :=
  h (Metric.closedBall z r) ⟨z, mem_closedBall_self hr⟩ isBounded_closedBall

/-- Closed-ball specialization of `IsBoundedlyLinearlyRegularSetPair`. -/
theorem IsBoundedlyLinearlyRegularSetPair.closedBall {A B : Set H}
    (h : IsBoundedlyLinearlyRegularSetPair A B) (z : H) {r : ℝ} (hr : 0 ≤ r) :
    ∃ κ > 0, IsLinearlyRegularSetPairOver κ A B (closedBall z r) :=
  h (Metric.closedBall z r) ⟨z, mem_closedBall_self hr⟩ isBounded_closedBall

/-- Closed-ball characterization of `IsBoundedlyRegularSetPair` assuming `(A ∩ B).Nonempty`. -/
theorem isBoundedlyRegularSetPair_iff_closedBall {A B : Set H} (hAB : (A ∩ B).Nonempty) :
    (∀ z ∈ A ∩ B, ∀ r > 0, IsRegularSetPairOver A B (closedBall z r)) ↔
      IsBoundedlyRegularSetPair A B := by
  refine ⟨fun h S hS hbd ↦ ?_, fun h z _ _ hr ↦ h.closedBall z hr.le⟩
  obtain ⟨z, hz⟩ := hAB
  obtain ⟨R, hR⟩ := hbd.subset_closedBall z
  exact (h z hz (max R 1) (lt_of_lt_of_le zero_lt_one (le_max_right R 1))).mono hS
    (hR.trans (closedBall_subset_closedBall (le_max_left R 1)))

/-- Closed-ball characterization of `IsBoundedlyLinearlyRegularSetPair` assuming
`(A ∩ B).Nonempty`. -/
theorem isBoundedlyLinearlyRegularSetPair_iff_closedBall {A B : Set H} (hAB : (A ∩ B).Nonempty) :
    (∀ z ∈ A ∩ B, ∀ r > 0, ∃ κ > 0, IsLinearlyRegularSetPairOver κ A B (closedBall z r)) ↔
      IsBoundedlyLinearlyRegularSetPair A B := by
  refine ⟨fun h S hS hbd ↦ ?_, fun h z _ _ hr ↦ h.closedBall z hr.le⟩
  obtain ⟨z, hz⟩ := hAB
  obtain ⟨R, hR⟩ := hbd.subset_closedBall z
  obtain ⟨κ, hκ, hlin⟩ := h z hz (max R 1) (lt_of_lt_of_le zero_lt_one (le_max_right R 1))
  exact ⟨κ, hκ, hlin.mono hS (hR.trans (closedBall_subset_closedBall (le_max_left R 1)))⟩

end Definitions

/-! ### Helper lemmas for closed half-spaces and projections -/

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma isClosed_halfspace (a : H) (α : ℝ) : IsClosed {x : H | ⟪a, x⟫_ℝ ≤ α} :=
  isClosed_le (continuous_const.inner continuous_id) continuous_const

private lemma convex_halfspace (a : H) (α : ℝ) : Convex ℝ {x : H | ⟪a, x⟫_ℝ ≤ α} := by
  intro x hx y hy s t hs ht hst
  have hx' : ⟪a, x⟫_ℝ ≤ α := hx
  have hy' : ⟪a, y⟫_ℝ ≤ α := hy
  change ⟪a, s • x + t • y⟫_ℝ ≤ α
  calc ⟪a, s • x + t • y⟫_ℝ
      = s * ⟪a, x⟫_ℝ + t * ⟪a, y⟫_ℝ := by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    _ ≤ s * α + t * α :=
        add_le_add (mul_le_mul_of_nonneg_left hx' hs) (mul_le_mul_of_nonneg_left hy' ht)
    _ = (s + t) * α := by ring
    _ = α := by rw [hst, one_mul]

private lemma max_zero_inner_sub_le_norm_mul_infDist (a : H) (α : ℝ)
    (hne : ({x : H | ⟪a, x⟫_ℝ ≤ α}).Nonempty) (x : H) :
    max 0 (⟪a, x⟫_ℝ - α) ≤ ‖a‖ * infDist x {y : H | ⟪a, y⟫_ℝ ≤ α} := by
  refine max_le (mul_nonneg (norm_nonneg a) infDist_nonneg) ?_
  by_cases ha : a = 0
  · obtain ⟨y, hy⟩ := hne
    have hα : 0 ≤ α := by simpa [ha] using hy
    simpa [ha] using hα
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    rw [← div_le_iff₀' ha_pos, le_infDist hne]
    intro y hy
    rw [div_le_iff₀' ha_pos, dist_eq_norm]
    have hy' : ⟪a, y⟫_ℝ ≤ α := hy
    calc ⟪a, x⟫_ℝ - α ≤ ⟪a, x⟫_ℝ - ⟪a, y⟫_ℝ := by linarith
      _ = ⟪a, x - y⟫_ℝ := (inner_sub_right a x y).symm
      _ ≤ ‖a‖ * ‖x - y‖ := real_inner_le_norm a (x - y)

/-- Distance to a nonempty closed convex set equals `‖x - metricProj Ω x‖`. -/
theorem norm_sub_metricProj_eq_infDist [CompleteSpace H] {Ω : Set H}
    (hne : Ω.Nonempty) (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω) (x : H) :
    ‖x - Optimization.metricProj Ω x‖ = infDist x Ω := by
  rw [Optimization.metricProj_eq_hilbertProjection hne hclosed hconv,
    GameTheory.norm_sub_hilbertProjection_eq_iInf Ω hne hclosed.isComplete hconv x, infDist_eq_iInf]
  refine congrArg sInf ?_
  ext r
  simp [dist_eq_norm]

end Helpers

/-! ### Examples of regular and boundedly linearly regular pairs -/

section Examples

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In a finite-dimensional real inner product space, any pair of closed convex
sets with nonempty intersection is boundedly regular. -/
theorem isBoundedlyRegularSetPair_of_finiteDimensional [FiniteDimensional ℝ H]
    {A B : Set H} (hAc : IsClosed A) (hAv : Convex ℝ A) (hBc : IsClosed B) (hBv : Convex ℝ B)
    (hAB : (A ∩ B).Nonempty) : IsBoundedlyRegularSetPair A B := by
  intro S hS hbd
  refine ⟨hAc, hAv, hBc, hBv, hAB, hS, fun x hxS hmax ↦ ?_⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ k in atTop, ε ≤ infDist (x k) (A ∩ B) := by
    refine Filter.frequently_atTop.mpr fun N ↦ ?_
    obtain ⟨n, hn, hdist⟩ := hfreq N
    refine ⟨n, hn, ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg infDist_nonneg] using hdist
  obtain ⟨ψ, hψ_mono, hψ_ge⟩ := extraction_of_frequently_atTop hfreq'
  obtain ⟨a, _, φ, hφ_mono, hlim⟩ := tendsto_subseq_of_bounded hbd (fun n ↦ hxS (ψ n))
  have hsub_atTop : Tendsto (ψ ∘ φ) atTop atTop :=
    (hψ_mono.comp hφ_mono).tendsto_atTop
  have hA_lim : Tendsto (fun n ↦ infDist (x (ψ (φ n))) A) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hmax.comp hsub_atTop)
      (fun _ ↦ infDist_nonneg) (fun _ ↦ le_max_left _ _)
  have hB_lim : Tendsto (fun n ↦ infDist (x (ψ (φ n))) B) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hmax.comp hsub_atTop)
      (fun _ ↦ infDist_nonneg) (fun _ ↦ le_max_right _ _)
  have haA : a ∈ A := by
    have hcont : Tendsto (fun n ↦ infDist (x (ψ (φ n))) A) atTop (𝓝 (infDist a A)) :=
      (continuous_infDist_pt A).continuousAt.tendsto.comp hlim
    have h0 : infDist a A = 0 := tendsto_nhds_unique hcont hA_lim
    exact (hAc.mem_iff_infDist_zero ⟨hAB.some, hAB.some_mem.1⟩).mpr h0
  have haB : a ∈ B := by
    have hcont : Tendsto (fun n ↦ infDist (x (ψ (φ n))) B) atTop (𝓝 (infDist a B)) :=
      (continuous_infDist_pt B).continuousAt.tendsto.comp hlim
    have h0 : infDist a B = 0 := tendsto_nhds_unique hcont hB_lim
    exact (hBc.mem_iff_infDist_zero ⟨hAB.some, hAB.some_mem.2⟩).mpr h0
  have hab_lim : Tendsto (fun n ↦ infDist (x (ψ (φ n))) (A ∩ B)) atTop (𝓝 0) := by
    have h0 : infDist a (A ∩ B) = 0 := infDist_zero_of_mem ⟨haA, haB⟩
    exact h0 ▸ ((continuous_infDist_pt (A ∩ B)).continuousAt.tendsto.comp hlim)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hab_lim) ε hε
  have h1 : infDist (x (ψ (φ N))) (A ∩ B) < ε := by
    simpa [Real.dist_eq, abs_of_nonneg infDist_nonneg] using hN N le_rfl
  exact absurd (hψ_ge (φ N)) (not_le.mpr h1)

/-- Any pair of closed half-spaces in a real inner product space with nonempty
intersection is linearly regular. -/
theorem exists_isLinearlyRegularSetPair_halfspaces (a b : H) (α β : ℝ)
    (hAB : ({x : H | ⟪a, x⟫_ℝ ≤ α} ∩ {x : H | ⟪b, x⟫_ℝ ≤ β}).Nonempty) :
    ∃ κ > 0, IsLinearlyRegularSetPair κ {x : H | ⟪a, x⟫_ℝ ≤ α} {x : H | ⟪b, x⟫_ℝ ≤ β} := by
  let A : Set H := {x | ⟪a, x⟫_ℝ ≤ α}
  let B : Set H := {x | ⟪b, x⟫_ℝ ≤ β}
  let W : Submodule ℝ H := Submodule.span ℝ ({a, b} : Set H)
  have hWfin : FiniteDimensional ℝ W :=
    FiniteDimensional.span_of_finite ℝ (Set.toFinite ({a, b} : Set H))
  have hWcomp : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have hWproj : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  have haW : a ∈ W := Submodule.subset_span (by simp)
  have hbW : b ∈ W := Submodule.subset_span (by simp)
  let aW : W := ⟨a, haW⟩
  let bW : W := ⟨b, hbW⟩
  let g : Bool → W := fun t ↦ if t then aW else bW
  let r : Bool → ℝ := fun t ↦ if t then α else β
  let PW : Set W := {v : W | ∀ t : Bool, ⟪g t, v⟫_ℝ ≤ r t}
  have hPW_ne : PW.Nonempty := by
    obtain ⟨z, hzA, hzB⟩ := hAB
    refine ⟨W.orthogonalProjectionOnto z, fun t ↦ ?_⟩
    have hzperp : ⟪a, z - W.starProjection z⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Submodule.starProjection_inner_eq_zero z a haW
    have hzperp' : ⟪b, z - W.starProjection z⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Submodule.starProjection_inner_eq_zero z b hbW
    cases t
    · simp only [g, r, Bool.false_eq_true, ↓reduceIte, Submodule.coe_inner,
        Submodule.coe_orthogonalProjectionOnto_apply, bW]
      rw [show ⟪b, W.starProjection z⟫_ℝ = ⟪b, z⟫_ℝ - ⟪b, z - W.starProjection z⟫_ℝ by
        rw [inner_sub_right]; ring, hzperp', sub_zero]
      exact hzB
    · simp only [g, r, ↓reduceIte, Submodule.coe_inner,
        Submodule.coe_orthogonalProjectionOnto_apply, aW]
      rw [show ⟪a, W.starProjection z⟫_ℝ = ⟪a, z⟫_ℝ - ⟪a, z - W.starProjection z⟫_ℝ by
        rw [inner_sub_right]; ring, hzperp, sub_zero]
      exact hzA
  obtain ⟨c, hc_pos, hc⟩ := TauCeti.exists_hoffman_bound g r hPW_ne
  refine ⟨c * (‖a‖ + ‖b‖ + 1), mul_pos hc_pos (by positivity), ?_⟩
  rw [isLinearlyRegularSetPair_iff]
  refine ⟨isClosed_halfspace a α, convex_halfspace a α, isClosed_halfspace b β,
    convex_halfspace b β, hAB, mul_pos hc_pos (by positivity), fun x ↦ ?_⟩
  let u : W := W.orthogonalProjectionOnto x
  let pW : W := GameTheory.hilbertProjection PW hPW_ne
    (TauCeti.isConvexPolyhedron_halfspaceInter g r).isClosed.isComplete
    (TauCeti.isConvexPolyhedron_halfspaceInter g r).convex u
  have hpW_mem : pW ∈ PW := GameTheory.hilbertProjection_mem PW hPW_ne
    (TauCeti.isConvexPolyhedron_halfspaceInter g r).isClosed.isComplete
    (TauCeti.isConvexPolyhedron_halfspaceInter g r).convex u
  let p : H := x - W.starProjection x + (pW : H)
  have hxa : ⟪a, x - W.starProjection x⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero x a haW
  have hxb : ⟪b, x - W.starProjection x⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero x b hbW
  have hpA : p ∈ A := by
    change ⟪a, x - W.starProjection x + (pW : H)⟫_ℝ ≤ α
    rw [inner_add_right, hxa, zero_add]
    simpa [g, r, aW, Submodule.coe_inner] using hpW_mem true
  have hpB : p ∈ B := by
    change ⟪b, x - W.starProjection x + (pW : H)⟫_ℝ ≤ β
    rw [inner_add_right, hxb, zero_add]
    simpa [g, r, bW, Submodule.coe_inner] using hpW_mem false
  have hxp : ‖x - p‖ = ‖u - pW‖ := by
    have hdiff : x - p = ((u - pW : W) : H) := by
      simp only [p, u, Submodule.coe_sub, Submodule.coe_orthogonalProjectionOnto_apply]
      abel
    rw [hdiff, Submodule.norm_coe]
  have hau : ⟪aW, u⟫_ℝ = ⟪a, x⟫_ℝ := by
    change ⟪a, (u : H)⟫_ℝ = ⟪a, x⟫_ℝ
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    linarith [show ⟪a, x⟫_ℝ - ⟪a, W.starProjection x⟫_ℝ = 0 by rw [← inner_sub_right, hxa]]
  have hbu : ⟪bW, u⟫_ℝ = ⟪b, x⟫_ℝ := by
    change ⟪b, (u : H)⟫_ℝ = ⟪b, x⟫_ℝ
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    linarith [show ⟪b, x⟫_ℝ - ⟪b, W.starProjection x⟫_ℝ = 0 by rw [← inner_sub_right, hxb]]
  have hsqrt : Real.sqrt (∑ t : Bool, (max 0 (⟪g t, u⟫_ℝ - r t)) ^ 2) ≤
      max 0 (⟪a, x⟫_ℝ - α) + max 0 (⟪b, x⟫_ℝ - β) := by
    rw [Fintype.sum_bool]
    have h1 : g true = aW := rfl
    have h2 : g false = bW := rfl
    have hr1 : r true = α := rfl
    have hr2 : r false = β := rfl
    rw [h1, h2, hr1, hr2, hau, hbu]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [le_max_left (0 : ℝ) (⟪a, x⟫_ℝ - α), le_max_left (0 : ℝ) (⟪b, x⟫_ℝ - β)]
  have hAne : A.Nonempty := ⟨hAB.some, hAB.some_mem.1⟩
  have hBne : B.Nonempty := ⟨hAB.some, hAB.some_mem.2⟩
  have ha_inf := max_zero_inner_sub_le_norm_mul_infDist a α hAne x
  have hb_inf := max_zero_inner_sub_le_norm_mul_infDist b β hBne x
  calc infDist x (A ∩ B) ≤ dist x p := infDist_le_dist_of_mem ⟨hpA, hpB⟩
    _ = ‖x - p‖ := dist_eq_norm x p
    _ = ‖u - pW‖ := hxp
    _ ≤ c * Real.sqrt (∑ t : Bool, (max 0 (⟪g t, u⟫_ℝ - r t)) ^ 2) := hc u
    _ ≤ c * (max 0 (⟪a, x⟫_ℝ - α) + max 0 (⟪b, x⟫_ℝ - β)) :=
        mul_le_mul_of_nonneg_left hsqrt hc_pos.le
    _ ≤ c * (‖a‖ * infDist x A + ‖b‖ * infDist x B) :=
        mul_le_mul_of_nonneg_left (add_le_add ha_inf hb_inf) hc_pos.le
    _ ≤ c * (‖a‖ * max (infDist x A) (infDist x B) +
          ‖b‖ * max (infDist x A) (infDist x B) + max (infDist x A) (infDist x B)) := by
        refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
        have hleA := mul_le_mul_of_nonneg_left (le_max_left (infDist x A) (infDist x B))
          (norm_nonneg a)
        have hleB := mul_le_mul_of_nonneg_left (le_max_right (infDist x A) (infDist x B))
          (norm_nonneg b)
        have hmax0 : 0 ≤ max (infDist x A) (infDist x B) := le_max_of_le_left infDist_nonneg
        linarith
    _ = c * (‖a‖ + ‖b‖ + 1) * max (infDist x A) (infDist x B) := by ring

/-- In a real Hilbert space, if `A, B` are closed convex and
`(A ∩ interior B).Nonempty`, then `{A, B}` is boundedly linearly regular. -/
theorem isBoundedlyLinearlyRegularSetPair_of_inter_interior [CompleteSpace H]
    {A B : Set H} (hAc : IsClosed A) (hAv : Convex ℝ A) (hBc : IsClosed B) (hBv : Convex ℝ B)
    (hAB : (A ∩ interior B).Nonempty) : IsBoundedlyLinearlyRegularSetPair A B := by
  obtain ⟨z, hzA, hzB_int⟩ := hAB
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (isOpen_interior.mem_nhds hzB_int)
  have hBsub : closedBall z ε ⊆ B := hball.trans interior_subset
  have hzB : z ∈ B := interior_subset hzB_int
  have hAne : A.Nonempty := ⟨z, hzA⟩
  have hBne : B.Nonempty := ⟨z, hzB⟩
  intro S hS hbd
  obtain ⟨R₀, hR₀⟩ := hbd.subset_closedBall z
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hSR : ∀ x ∈ S, ‖x - z‖ ≤ R := fun x hxS ↦ by
    rw [← dist_eq_norm]
    exact (mem_closedBall.mp (hR₀ hxS)).trans (le_max_left R₀ 1)
  let κ : ℝ := 1 + 2 * R / ε
  have hκ_pos : 0 < κ := by positivity
  refine ⟨κ, hκ_pos, hAc, hAv, hBc, hBv, ⟨z, hzA, hzB⟩, hS, hκ_pos, fun x hxS ↦ ?_⟩
  let a : H := Optimization.metricProj A x
  let b : H := Optimization.metricProj B x
  have haA : a ∈ A := Optimization.metricProj_mem hAne hAc hAv x
  have hbB : b ∈ B := Optimization.metricProj_mem hBne hBc hBv x
  have hxa : ‖x - a‖ = infDist x A := norm_sub_metricProj_eq_infDist hAne hAc hAv x
  have hxb : ‖x - b‖ = infDist x B := norm_sub_metricProj_eq_infDist hBne hBc hBv x
  let t : ℝ := ‖a - b‖ / (ε + ‖a - b‖)
  have hden_pos : 0 < ε + ‖a - b‖ := by positivity
  have ht_nonneg : 0 ≤ t := div_nonneg (norm_nonneg _) hden_pos.le
  have ht_le_one : t ≤ 1 := div_le_one_of_le₀ (by linarith) hden_pos.le
  have h1mt_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht_le_one
  let w : H := (1 - t) • a + t • z
  have hwA : w ∈ A := hAv haA hzA h1mt_nonneg ht_nonneg (sub_add_cancel 1 t)
  have hwB : w ∈ B := by
    by_cases hab : a = b
    · have ht0 : t = 0 := by simp [t, hab]
      simpa [w, ht0, hab] using hbB
    · have hab_pos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
      let y : H := z + (ε / ‖a - b‖) • (a - b)
      have hy_ball : y ∈ closedBall z ε := by
        rw [mem_closedBall, dist_eq_norm, show y - z = (ε / ‖a - b‖) • (a - b) by simp [y],
          norm_smul, Real.norm_of_nonneg (div_nonneg hε.le hab_pos.le),
          div_mul_cancel₀ ε hab_pos.ne']
      have hyB : y ∈ B := hBsub hy_ball
      have ht_eps : t * (ε / ‖a - b‖) = 1 - t := by
        dsimp only [t]
        field_simp [hab_pos.ne', hden_pos.ne']
        ring
      have hw_eq : (1 - t) • b + t • y = w := by
        dsimp only [w, y]
        rw [smul_add, smul_smul, ht_eps]
        module
      rw [← hw_eq]
      exact hBv hbB hyB h1mt_nonneg ht_nonneg (sub_add_cancel 1 t)
  let M : ℝ := max (infDist x A) (infDist x B)
  have hab_le : ‖a - b‖ ≤ 2 * M := by
    calc ‖a - b‖ = ‖(a - x) + (x - b)‖ := by congr 1; abel
      _ ≤ ‖a - x‖ + ‖x - b‖ := norm_add_le _ _
      _ = ‖x - a‖ + ‖x - b‖ := by rw [norm_sub_rev a x]
      _ = infDist x A + infDist x B := by rw [hxa, hxb]
      _ ≤ M + M := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * M := by ring
  have ht_le : t ≤ 2 * M / ε := by
    calc t = ‖a - b‖ / (ε + ‖a - b‖) := rfl
      _ ≤ ‖a - b‖ / ε :=
          div_le_div_of_nonneg_left (norm_nonneg _) hε (by linarith [norm_nonneg (a - b)])
      _ ≤ (2 * M) / ε := div_le_div_of_nonneg_right hab_le hε.le
  have hxw : ‖x - w‖ ≤ κ * M := by
    have hsplit : x - w = (1 - t) • (x - a) + t • (x - z) := by
      dsimp only [w]
      module
    calc ‖x - w‖ ≤ ‖(1 - t) • (x - a)‖ + ‖t • (x - z)‖ := by rw [hsplit]; exact norm_add_le _ _
      _ = (1 - t) * ‖x - a‖ + t * ‖x - z‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1mt_nonneg, Real.norm_of_nonneg ht_nonneg]
      _ ≤ 1 * M + (2 * M / ε) * R := by
          refine add_le_add (mul_le_mul (by linarith) (by rw [hxa]; exact le_max_left _ _)
            (norm_nonneg _) zero_le_one) (mul_le_mul ht_le (hSR x hxS) (norm_nonneg _)
            (div_nonneg (mul_nonneg zero_le_two (le_max_of_le_left infDist_nonneg)) hε.le))
      _ = κ * M := by dsimp only [κ]; ring
  calc infDist x (A ∩ B) ≤ dist x w := infDist_le_dist_of_mem ⟨hwA, hwB⟩
    _ = ‖x - w‖ := dist_eq_norm x w
    _ ≤ κ * M := hxw

/-- In a finite-dimensional real inner product space, if `A = {x | ⟪a, x⟫ ≤ β}` is
a closed half-space, `B` is closed convex, and `(A ∩ intrinsicInterior ℝ B).Nonempty`, then
`{A, B}` is boundedly linearly regular. -/
theorem isBoundedlyLinearlyRegularSetPair_halfspace_of_inter_intrinsicInterior
    [FiniteDimensional ℝ H] (a : H) (β : ℝ) {B : Set H} (hBc : IsClosed B)
    (hBv : Convex ℝ B) (hAB : ({x : H | ⟪a, x⟫_ℝ ≤ β} ∩ intrinsicInterior ℝ B).Nonempty) :
    IsBoundedlyLinearlyRegularSetPair {x : H | ⟪a, x⟫_ℝ ≤ β} B := by
  let A : Set H := {x | ⟪a, x⟫_ℝ ≤ β}
  have hAc : IsClosed A := isClosed_halfspace a β
  have hAv : Convex ℝ A := convex_halfspace a β
  obtain ⟨z, hzA, hzB_ri⟩ := hAB
  have hzB : z ∈ B := intrinsicInterior_subset hzB_ri
  have hopen : IsOpen {x : H | ⟪a, x⟫_ℝ < β} :=
    isOpen_lt (continuous_const.inner continuous_id) continuous_const
  have hsub_int : {x : H | ⟪a, x⟫_ℝ < β} ⊆ interior A :=
    interior_maximal (fun _ (hx : ⟪a, _⟫_ℝ < β) ↦ (le_of_lt hx : ⟪a, _⟫_ℝ ≤ β)) hopen
  have hzA' : ⟪a, z⟫_ℝ ≤ β := hzA
  rcases lt_or_eq_of_le hzA' with hlt | heq
  · exact (isBoundedlyLinearlyRegularSetPair_of_inter_interior hBc hBv hAc hAv
      ⟨z, hzB, hsub_int hlt⟩).symm
  · by_cases hex : ∃ b₀ ∈ B, ⟪a, b₀⟫_ℝ < β
    · obtain ⟨b₀, hb₀, hb₀_lt⟩ := hex
      let z' : H := (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • b₀
      have hz'B : z' ∈ B := hBv hzB hb₀ (by norm_num) (by norm_num) (by norm_num)
      have hz'A_lt : ⟪a, z'⟫_ℝ < β := by
        dsimp only [z']
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, heq]
        linarith
      exact (isBoundedlyLinearlyRegularSetPair_of_inter_interior hBc hBv hAc hAv
        ⟨z', hz'B, hsub_int hz'A_lt⟩).symm
    · push Not at hex
      let g : H →ᵃ[ℝ] ℝ := (innerSL ℝ a).toAffineMap - AffineMap.const ℝ H β
      have hg_nonneg : ∀ y ∈ B, 0 ≤ g y := fun y hy ↦ by
        simpa [g] using sub_nonneg.mpr (hex y hy)
      have hgz : g z = 0 := by simp [g, heq]
      have hBA : B ⊆ A := fun y hy ↦ by
        have hgy : g y = 0 := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hg_nonneg
          hzB_ri hgz hy
        change ⟪a, y⟫_ℝ ≤ β
        have : ⟪a, y⟫_ℝ - β = 0 := by simpa [g] using hgy
        linarith
      have hAB_eq : A ∩ B = B := inter_eq_right.mpr hBA
      intro S hS _
      refine ⟨1, zero_lt_one, hAc, hAv, hBc, hBv, ⟨z, hzA, hzB⟩, hS, zero_lt_one, fun x _ ↦ ?_⟩
      rw [hAB_eq, one_mul]
      exact le_max_right _ _

private lemma exists_metricProj_affineSpan_inter_bound [FiniteDimensional ℝ H]
    {A B : Set H} {z : H} (hzA : z ∈ A) (hzB : z ∈ B) :
    ∃ κ₀ > 0, ∀ x : H,
      ‖x - Optimization.metricProj ((affineSpan ℝ A : Set H) ∩ (affineSpan ℝ B : Set H)) x‖ ≤
        κ₀ * max (infDist x A) (infDist x B) := by
  let VA : Submodule ℝ H := (vectorSpan ℝ A)ᗮ
  let VB : Submodule ℝ H := (vectorSpan ℝ B)ᗮ
  let bA := stdOrthonormalBasis ℝ VA
  let bB := stdOrthonormalBasis ℝ VB
  let ι := (Fin (Module.finrank ℝ VA) ⊕ Fin (Module.finrank ℝ VA)) ⊕
    (Fin (Module.finrank ℝ VB) ⊕ Fin (Module.finrank ℝ VB))
  let n : ι → H := Sum.elim (Sum.elim (fun i ↦ (bA i : H)) (fun i ↦ -(bA i : H)))
    (Sum.elim (fun j ↦ (bB j : H)) (fun j ↦ -(bB j : H)))
  let r : ι → ℝ := fun k ↦ ⟪n k, z⟫_ℝ
  let E_AB : Set H := (affineSpan ℝ A : Set H) ∩ (affineSpan ℝ B : Set H)
  have hE_eq : {u : H | ∀ k : ι, ⟪n k, u⟫_ℝ ≤ r k} = E_AB := by
    ext u
    have hmem_span (C : Set H) (hzC : z ∈ C) :
        u ∈ affineSpan ℝ C ↔ ∀ v ∈ (vectorSpan ℝ C)ᗮ, ⟪v, u - z⟫_ℝ = 0 := by
      rw [← AffineSubspace.vsub_left_mem_direction_iff_mem (subset_affineSpan ℝ C hzC) u,
        vsub_eq_sub, direction_affineSpan]
      nth_rw 1 [← (vectorSpan ℝ C).orthogonal_orthogonal]
      rw [Submodule.mem_orthogonal]
      refine forall₂_congr fun v _ ↦ ?_
      rw [← neg_sub u z, inner_neg_right, neg_eq_zero]
    have hmem_basis {d : ℕ} (C : Set H) (hzC : z ∈ C) (b : OrthonormalBasis (Fin d) ℝ
        ↥((vectorSpan ℝ C)ᗮ)) : u ∈ affineSpan ℝ C ↔ ∀ i, ⟪(b i : H), u - z⟫_ℝ = 0 := by
      rw [hmem_span C hzC]
      refine ⟨fun h i ↦ h (b i : H) (b i).2, fun h v hv ↦ ?_⟩
      have hv_sum : (⟨v, hv⟩ : (vectorSpan ℝ C)ᗮ) = ∑ i, b.repr ⟨v, hv⟩ i • b i :=
        (b.sum_repr ⟨v, hv⟩).symm
      have hv_coe : v = ∑ i, b.repr ⟨v, hv⟩ i • (b i : H) := by
        simpa using congrArg (Subtype.val : (vectorSpan ℝ C)ᗮ → H) hv_sum
      rw [hv_coe, sum_inner]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [real_inner_smul_left, h i, mul_zero]
    have hmem_pair {d : ℕ} (C : Set H) (hzC : z ∈ C)
        (b : OrthonormalBasis (Fin d) ℝ ↥((vectorSpan ℝ C)ᗮ)) :
        ((∀ i, ⟪(b i : H), u⟫_ℝ ≤ ⟪(b i : H), z⟫_ℝ) ∧
          (∀ i, ⟪(b i : H), z⟫_ℝ ≤ ⟪(b i : H), u⟫_ℝ)) ↔ u ∈ affineSpan ℝ C := by
      rw [hmem_basis C hzC b, ← forall_and]
      refine forall_congr' fun i ↦ ?_
      rw [inner_sub_right, sub_eq_zero]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩
    simp only [Set.mem_ofPred_eq, ι, Sum.forall, n, r, Sum.elim_inl, Sum.elim_inr,
      inner_neg_left, neg_le_neg_iff]
    change ((∀ i, ⟪(bA i : H), u⟫_ℝ ≤ ⟪(bA i : H), z⟫_ℝ) ∧
        (∀ i, ⟪(bA i : H), z⟫_ℝ ≤ ⟪(bA i : H), u⟫_ℝ)) ∧
        ((∀ j, ⟪(bB j : H), u⟫_ℝ ≤ ⟪(bB j : H), z⟫_ℝ) ∧
        (∀ j, ⟪(bB j : H), z⟫_ℝ ≤ ⟪(bB j : H), u⟫_ℝ)) ↔ u ∈ E_AB
    rw [hmem_pair A hzA bA, hmem_pair B hzB bB]
    rfl
  have hzE : z ∈ E_AB := ⟨subset_affineSpan ℝ A hzA, subset_affineSpan ℝ B hzB⟩
  have hEne : E_AB.Nonempty := ⟨z, hzE⟩
  have hEpoly : TauCeti.IsConvexPolyhedron E_AB := by
    rw [← hE_eq]
    exact TauCeti.isConvexPolyhedron_halfspaceInter n r
  have hPne : ({u : H | ∀ k : ι, ⟪n k, u⟫_ℝ ≤ r k}).Nonempty := by rwa [hE_eq]
  obtain ⟨c, hc_pos, hc⟩ := TauCeti.exists_hoffman_bound n r hPne
  let κ₀ : ℝ := c * (Real.sqrt (Fintype.card ι) + 1)
  refine ⟨κ₀, mul_pos hc_pos (by positivity), fun x ↦ ?_⟩
  let M : ℝ := max (infDist x A) (infDist x B)
  have hM_nonneg : 0 ≤ M := le_max_of_le_left infDist_nonneg
  have hcomp_eq : GameTheory.hilbertProjection {u : H | ∀ k : ι, ⟪n k, u⟫_ℝ ≤ r k} hPne
      (TauCeti.isConvexPolyhedron_halfspaceInter n r).isClosed.isComplete
      (TauCeti.isConvexPolyhedron_halfspaceInter n r).convex x =
      Optimization.metricProj E_AB x := by
    rw [Optimization.metricProj_eq_hilbertProjection hEne hEpoly.isClosed hEpoly.convex x]
    congr 1
  have hcoord_dir (C : Set H) (hzC : z ∈ C) (w : H) (hwV : w ∈ (vectorSpan ℝ C)ᗮ)
      (hw1 : ‖w‖ = 1) : ⟪w, x⟫_ℝ - ⟪w, z⟫_ℝ ≤ infDist x C := by
    refine (le_infDist ⟨z, hzC⟩).mpr fun y hy ↦ ?_
    have hy_perp : ⟪w, y - z⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact hwV _ (vsub_mem_vectorSpan ℝ hy hzC)
    have hy_eq : ⟪w, z⟫_ℝ = ⟪w, y⟫_ℝ := by
      rw [inner_sub_right, sub_eq_zero] at hy_perp
      exact hy_perp.symm
    calc ⟪w, x⟫_ℝ - ⟪w, z⟫_ℝ = ⟪w, x - y⟫_ℝ := by rw [hy_eq, inner_sub_right]
      _ ≤ ‖w‖ * ‖x - y‖ := real_inner_le_norm w (x - y)
      _ = dist x y := by rw [hw1, one_mul, dist_eq_norm]
  have hcoord (k : ι) : max 0 (⟪n k, x⟫_ℝ - r k) ≤ M := by
    refine max_le hM_nonneg ?_
    rcases k with (i | i) | (j | j)
    · exact (hcoord_dir A hzA (bA i : H) (bA i).2
        ((Submodule.norm_coe (bA i)).trans (bA.orthonormal.1 i))).trans (le_max_left _ _)
    · simpa [n, r] using (hcoord_dir A hzA (-(bA i : H)) (VA.neg_mem (bA i).2)
        ((norm_neg _).trans ((Submodule.norm_coe (bA i)).trans
          (bA.orthonormal.1 i)))).trans (le_max_left _ _)
    · exact (hcoord_dir B hzB (bB j : H) (bB j).2
        ((Submodule.norm_coe (bB j)).trans (bB.orthonormal.1 j))).trans (le_max_right _ _)
    · simpa [n, r] using (hcoord_dir B hzB (-(bB j : H)) (VB.neg_mem (bB j).2)
        ((norm_neg _).trans ((Submodule.norm_coe (bB j)).trans
          (bB.orthonormal.1 j)))).trans (le_max_right _ _)
  have hsum_le : ∑ k : ι, (max 0 (⟪n k, x⟫_ℝ - r k)) ^ 2 ≤ (Fintype.card ι : ℝ) * M ^ 2 := by
    calc ∑ k : ι, (max 0 (⟪n k, x⟫_ℝ - r k)) ^ 2
        ≤ ∑ _k : ι, M ^ 2 := Finset.sum_le_sum fun k _ ↦
            sq_le_sq' (by linarith [le_max_left (0 : ℝ) (⟪n k, x⟫_ℝ - r k)]) (hcoord k)
      _ = (Fintype.card ι : ℝ) * M ^ 2 := by simp
  have hsqrt_le : Real.sqrt (∑ k : ι, (max 0 (⟪n k, x⟫_ℝ - r k)) ^ 2) ≤
      (Real.sqrt (Fintype.card ι) + 1) * M := by
    calc Real.sqrt (∑ k : ι, (max 0 (⟪n k, x⟫_ℝ - r k)) ^ 2)
        ≤ Real.sqrt ((Fintype.card ι : ℝ) * M ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt (Fintype.card ι) * M := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hM_nonneg]
      _ ≤ (Real.sqrt (Fintype.card ι) + 1) * M := by
          nlinarith [Real.sqrt_nonneg (Fintype.card ι)]
  calc ‖x - Optimization.metricProj E_AB x‖
      ≤ c * Real.sqrt (∑ k : ι, (max 0 (⟪n k, x⟫_ℝ - r k)) ^ 2) := by
        rw [← hcomp_eq]; exact hc x
    _ ≤ c * ((Real.sqrt (Fintype.card ι) + 1) * M) :=
        mul_le_mul_of_nonneg_left hsqrt_le hc_pos.le
    _ = κ₀ * M := by dsimp only [κ₀]; ring

private lemma convex_combo_mem_of_closedBall_affineSpan [CompleteSpace H]
    {C : Set H} (hCc : IsClosed C) (hCv : Convex ℝ C) {z y : H} (hzC : z ∈ C)
    (hy_span : y ∈ affineSpan ℝ C) {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (hdist : infDist y C ≤ d) (hsub : closedBall z ε ∩ (affineSpan ℝ C : Set H) ⊆ C) :
    (1 - d / (ε + d)) • y + (d / (ε + d)) • z ∈ C := by
  let cC : H := Optimization.metricProj C y
  have hcC_mem : cC ∈ C := Optimization.metricProj_mem ⟨z, hzC⟩ hCc hCv y
  have hyc : ‖y - cC‖ = infDist y C := norm_sub_metricProj_eq_infDist ⟨z, hzC⟩ hCc hCv y
  let t : ℝ := d / (ε + d)
  have hden_pos : 0 < ε + d := by positivity
  have ht_nonneg : 0 ≤ t := div_nonneg hd.le hden_pos.le
  have h1mt_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) hden_pos.le)
  have ht_eps : t * (ε / d) = 1 - t := by
    dsimp only [t]
    field_simp [hd.ne', hden_pos.ne']
    ring
  let u : H := z + (ε / d) • (y - cC)
  have hu_ball : u ∈ closedBall z ε := by
    rw [mem_closedBall, dist_eq_norm, show u - z = (ε / d) • (y - cC) by simp [u],
      norm_smul, Real.norm_of_nonneg (div_nonneg hε.le hd.le), hyc]
    calc (ε / d) * infDist y C ≤ (ε / d) * d :=
          mul_le_mul_of_nonneg_left hdist (div_nonneg hε.le hd.le)
      _ = ε := div_mul_cancel₀ ε hd.ne'
  have hu_span : u ∈ affineSpan ℝ C := by
    have hdir : (ε / d) • (y - cC) ∈ (affineSpan ℝ C).direction :=
      (affineSpan ℝ C).direction.smul_mem _
        (AffineSubspace.vsub_mem_direction hy_span (subset_affineSpan ℝ C hcC_mem))
    simpa [u, vadd_eq_add, add_comm] using
      AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ C hzC)
  have hcombo : (1 - t) • cC + t • u = (1 - t) • y + t • z := by
    dsimp only [u]
    rw [smul_add, smul_smul, ht_eps]
    module
  rw [← hcombo]
  exact hCv hcC_mem (hsub ⟨hu_ball, hu_span⟩) h1mt_nonneg ht_nonneg (sub_add_cancel 1 t)

/-- In a finite-dimensional real inner product space, any transversal pair `{A, B}`
of closed convex sets (`(intrinsicInterior ℝ A ∩ intrinsicInterior ℝ B).Nonempty`) is boundedly
linearly regular. -/
theorem isBoundedlyLinearlyRegularSetPair_of_inter_intrinsicInterior [FiniteDimensional ℝ H]
    {A B : Set H} (hAc : IsClosed A) (hAv : Convex ℝ A) (hBc : IsClosed B) (hBv : Convex ℝ B)
    (hAB : (intrinsicInterior ℝ A ∩ intrinsicInterior ℝ B).Nonempty) :
    IsBoundedlyLinearlyRegularSetPair A B := by
  obtain ⟨z, hzA_ri, hzB_ri⟩ := hAB
  have hzA : z ∈ A := intrinsicInterior_subset hzA_ri
  have hzB : z ∈ B := intrinsicInterior_subset hzB_ri
  obtain ⟨ε₁, hε₁, hballA⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (TauCeti.mem_intrinsicInterior_iff_eventually.mp hzA_ri).2
  obtain ⟨ε₂, hε₂, hballB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (TauCeti.mem_intrinsicInterior_iff_eventually.mp hzB_ri).2
  let ε : ℝ := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hsubA : closedBall z ε ∩ (affineSpan ℝ A : Set H) ⊆ A := fun u ⟨hu1, hu2⟩ ↦
    hballA (closedBall_subset_closedBall (min_le_left ε₁ ε₂) hu1) hu2
  have hsubB : closedBall z ε ∩ (affineSpan ℝ B : Set H) ⊆ B := fun u ⟨hu1, hu2⟩ ↦
    hballB (closedBall_subset_closedBall (min_le_right ε₁ ε₂) hu1) hu2
  let E_AB : Set H := (affineSpan ℝ A : Set H) ∩ (affineSpan ℝ B : Set H)
  have hzE : z ∈ E_AB := ⟨subset_affineSpan ℝ A hzA, subset_affineSpan ℝ B hzB⟩
  have hEne : E_AB.Nonempty := ⟨z, hzE⟩
  obtain ⟨κ₀, hκ₀_pos, hprojE⟩ := exists_metricProj_affineSpan_inter_bound hzA hzB
  intro S hS hbd
  obtain ⟨R₀, hR₀⟩ := hbd.subset_closedBall z
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hSR : ∀ x ∈ S, ‖x - z‖ ≤ R := fun x hxS ↦ by
    rw [← dist_eq_norm]
    exact (mem_closedBall.mp (hR₀ hxS)).trans (le_max_left R₀ 1)
  let κ : ℝ := κ₀ + (R / ε) * (κ₀ + 1)
  have hκ_pos : 0 < κ := by positivity
  refine ⟨κ, hκ_pos, hAc, hAv, hBc, hBv, ⟨z, hzA, hzB⟩, hS, hκ_pos, fun x hxS ↦ ?_⟩
  let y : H := Optimization.metricProj E_AB x
  have hyE : y ∈ E_AB := Optimization.metricProj_mem hEne
    ((affineSpan ℝ A).isClosed_of_finiteDimensional.inter
      (affineSpan ℝ B).isClosed_of_finiteDimensional)
    ((affineSpan ℝ A).convex.inter (affineSpan ℝ B).convex) x
  let d : ℝ := max (infDist y A) (infDist y B)
  have hd_nonneg : 0 ≤ d := le_max_of_le_left infDist_nonneg
  let t : ℝ := d / (ε + d)
  have hden_pos : 0 < ε + d := by positivity
  have ht_nonneg : 0 ≤ t := div_nonneg hd_nonneg hden_pos.le
  let w : H := (1 - t) • y + t • z
  have hwAB : w ∈ A ∩ B := by
    by_cases hd0 : d = 0
    · have hyA_dist : infDist y A = 0 :=
        le_antisymm (by rw [← hd0]; exact le_max_left _ _) infDist_nonneg
      have hyB_dist : infDist y B = 0 :=
        le_antisymm (by rw [← hd0]; exact le_max_right _ _) infDist_nonneg
      have hyA : y ∈ A := (hAc.mem_iff_infDist_zero ⟨z, hzA⟩).mpr hyA_dist
      have hyB : y ∈ B := (hBc.mem_iff_infDist_zero ⟨z, hzB⟩).mpr hyB_dist
      have ht0 : t = 0 := by simp [t, hd0]
      simpa [w, ht0] using ⟨hyA, hyB⟩
    · have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
      exact ⟨convex_combo_mem_of_closedBall_affineSpan hAc hAv hzA hyE.1 hε hd_pos
          (le_max_left _ _) hsubA,
        convex_combo_mem_of_closedBall_affineSpan hBc hBv hzB hyE.2 hε hd_pos
          (le_max_right _ _) hsubB⟩
  let M : ℝ := max (infDist x A) (infDist x B)
  have hxy : ‖x - y‖ ≤ κ₀ * M := hprojE x
  have hyz : ‖y - z‖ ≤ R := by
    have hlip := (lipschitzWith_iff_dist_le_mul.mp (Optimization.lipschitzWith_one_metricProj E_AB))
      x z
    rw [Optimization.metricProj_eq_self hzE, NNReal.coe_one, one_mul, dist_eq_norm,
      dist_eq_norm] at hlip
    exact hlip.trans (hSR x hxS)
  have hd_le : d ≤ (κ₀ + 1) * M := by
    have hA_le : infDist y A ≤ M + ‖x - y‖ := by
      have h1 : infDist y A ≤ infDist x A + dist y x := infDist_le_infDist_add_dist
      rw [dist_eq_norm, norm_sub_rev] at h1
      linarith [le_max_left (infDist x A) (infDist x B)]
    have hB_le : infDist y B ≤ M + ‖x - y‖ := by
      have h1 : infDist y B ≤ infDist x B + dist y x := infDist_le_infDist_add_dist
      rw [dist_eq_norm, norm_sub_rev] at h1
      linarith [le_max_right (infDist x A) (infDist x B)]
    calc d = max (infDist y A) (infDist y B) := rfl
      _ ≤ M + ‖x - y‖ := max_le hA_le hB_le
      _ ≤ M + κ₀ * M := by linarith
      _ = (κ₀ + 1) * M := by ring
  have ht_le : t ≤ (κ₀ + 1) * M / ε := by
    calc t = d / (ε + d) := rfl
      _ ≤ d / ε := div_le_div_of_nonneg_left hd_nonneg hε (by linarith)
      _ ≤ (κ₀ + 1) * M / ε := div_le_div_of_nonneg_right hd_le hε.le
  have hxw : ‖x - w‖ ≤ κ * M := by
    have hsplit : x - w = (x - y) + t • (y - z) := by
      dsimp only [w]
      module
    calc ‖x - w‖ ≤ ‖x - y‖ + ‖t • (y - z)‖ := by rw [hsplit]; exact norm_add_le _ _
      _ = ‖x - y‖ + t * ‖y - z‖ := by rw [norm_smul, Real.norm_of_nonneg ht_nonneg]
      _ ≤ κ₀ * M + ((κ₀ + 1) * M / ε) * R := by
          refine add_le_add hxy (mul_le_mul ht_le hyz (norm_nonneg _)
            (div_nonneg (mul_nonneg (by positivity) (le_max_of_le_left infDist_nonneg)) hε.le))
      _ = κ * M := by dsimp only [κ]; ring
  calc infDist x (A ∩ B) ≤ dist x w := infDist_le_dist_of_mem hwAB
    _ = ‖x - w‖ := dist_eq_norm x w
    _ ≤ κ * M := hxw

end Examples

end Papers.arxiv_2502_06642
