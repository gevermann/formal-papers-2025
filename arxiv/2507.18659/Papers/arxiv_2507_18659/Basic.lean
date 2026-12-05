module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, "Equi-bounded on order
   intervals families of semi-norms", arXiv:2507.18659, https://arxiv.org/abs/2507.18659v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone
public import Mathlib.Analysis.LocallyConvex.Bounded

import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Equi-Bounded Seminorm Families and Collective Order Boundedness

This module establishes the foundational definitions and norm-equicontinuity equivalences for
Section 1 and the proof of the main theorem of Eduard Emelyanov's *Equi-bounded on order intervals
families of semi-norms* (`arXiv:2507.18659v1`), working under standard Lean axioms:

1. **Equi-boundedness of seminorms**: `Papers.arxiv_2507_18659.EquiBoundedOn` (`\mathcal{S} A`
   is bounded in `\mathbb{R}`), the class `Papers.arxiv_2507_18659.orderIntervalEquiBounded`
   (`\mathbf{S}_{eboi}(X)`) of families equi-bounded on all order intervals `[a, b]`, and complete
   characterization lemmas.
2. **Equicontinuity criterion on normed spaces**: equivalence of `Equicontinuous`,
   `UniformEquicontinuous`, `EquicontinuousAt 0`, equi-boundedness on the closed unit ball
   `Metric.closedBall (0 : X) 1`, and a uniform norm bound `s x ≤ C * ‖x‖`.
3. **Collective order boundedness of linear operators**:
   `Papers.arxiv_2507_18659.IsOrderToNormBounded`,
   `Papers.arxiv_2507_18659.IsCollectivelyOrderToTopologyBounded`,
   `Papers.arxiv_2507_18659.IsCollectivelyOrderToNormBounded`,
   `Papers.arxiv_2507_18659.IsOperatorNormBounded`, and their characterizations.
4. **Krein--Šmulian unit-ball decomposition**:
   `Papers.arxiv_2507_18659.kreinSmulian_closedBall_decomp`, deriving
   `α • closedBall 0 1 ⊆ (closedBall 0 1 ∩ X_+) - (closedBall 0 1 ∩ X_+)` for some `α > 0`
   from the Andô--Krein--Šmulian bounded decomposition theorem.

## Main declarations

All declarations live in `namespace Papers.arxiv_2507_18659`:

- `EquiBoundedOn`, `equiBoundedOn_def`, `equiBoundedOn_iff`, `equiBoundedOn_iff_exists_le`,
  `EquiBoundedOn.mono`, `EquiBoundedOn.subset_left`, `EquiBoundedOn.subset_right`,
  `equiBoundedOn_empty_left`, `equiBoundedOn_empty_right`, `equiBoundedOn_singleton_iff`,
  `equiBoundedOn_range_iff`
- `orderIntervalEquiBounded`, `orderIntervalEquiBounded_def`,
  `mem_orderIntervalEquiBounded_iff`, `orderIntervalEquiBounded_mono`
- `equiBoundedOn_closedBall_iff_exists_mul_norm`,
  `uniformEquicontinuous_iff_equiBoundedOn_closedBall`,
  `equicontinuousAt_zero_iff_equiBoundedOn_closedBall`,
  `equicontinuous_iff_equiBoundedOn_closedBall`
- `IsOrderToNormBounded`, `isOrderToNormBounded_def`, `isOrderToNormBounded_iff`,
  `isOrderToNormBounded_iff_exists_le`
- `IsCollectivelyOrderToTopologyBounded`, `isCollectivelyOrderToTopologyBounded_def`,
  `isCollectivelyOrderToTopologyBounded_iff`, `IsCollectivelyOrderToTopologyBounded.mono`
- `IsCollectivelyOrderToNormBounded`, `isCollectivelyOrderToNormBounded_def`,
  `isCollectivelyOrderToNormBounded_iff`, `isCollectivelyOrderToNormBounded_iff_exists_le`,
  `IsCollectivelyOrderToNormBounded.mono`,
  `isCollectivelyOrderToTopologyBounded_iff_isCollectivelyOrderToNormBounded`,
  `isOrderToNormBounded_iff_isCollectivelyOrderToNormBounded_singleton`
- `IsOperatorNormBounded`, `isOperatorNormBounded_def`, `isOperatorNormBounded_iff`,
  `isOperatorNormBounded_iff_exists_norm_le`, `IsOperatorNormBounded.continuous`,
  `IsOperatorNormBounded.uniformEquicontinuous`, `IsOperatorNormBounded.equicontinuous`
- `kreinSmulian_closedBall_decomp`

## Source correspondence

- Section 1 (`arXiv:2507.18659v1`, lines 69--78):
  - `IsOrderToNormBounded`, `IsCollectivelyOrderToTopologyBounded`,
    `IsCollectivelyOrderToNormBounded`, `EquiBoundedOn`,
    `equicontinuous_iff_equiBoundedOn_closedBall`, `orderIntervalEquiBounded`.
- Section 2 (`arXiv:2507.18659v1`, line 91):
  - `kreinSmulian_closedBall_decomp`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_18659

open Bornology Filter Metric Set Topology
open scoped Pointwise

/-! ### Equi-Bounded Seminorm Families and `\mathbf{S}_{eboi}(X)` -/

section EquiBounded

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- A set `𝒮` of real seminorms on a real vector space `X` is *equi-bounded on* a subset `A`
of `X` if `{s x | s ∈ 𝒮, x ∈ A}` is bounded in `ℝ`. -/
def EquiBoundedOn (𝒮 : Set (Seminorm ℝ X)) (A : Set X) : Prop :=
  Bornology.IsBounded {r : ℝ | ∃ s ∈ 𝒮, ∃ x ∈ A, s x = r}

/-- Definitional equation for `EquiBoundedOn`. -/
theorem equiBoundedOn_def (𝒮 : Set (Seminorm ℝ X)) (A : Set X) :
    EquiBoundedOn 𝒮 A = Bornology.IsBounded {r : ℝ | ∃ s ∈ 𝒮, ∃ x ∈ A, s x = r} :=
  propext Iff.rfl

@[simp, grind =]
theorem equiBoundedOn_iff (𝒮 : Set (Seminorm ℝ X)) (A : Set X) :
    EquiBoundedOn 𝒮 A ↔ Bornology.IsBounded {r : ℝ | ∃ s ∈ 𝒮, ∃ x ∈ A, s x = r} := Iff.rfl

/-- `𝒮` is equi-bounded on `A` iff there exists a uniform nonnegative upper bound `C` for
`s x` across all `s ∈ 𝒮` and `x ∈ A`. -/
theorem equiBoundedOn_iff_exists_le {𝒮 : Set (Seminorm ℝ X)} {A : Set X} :
    EquiBoundedOn 𝒮 A ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ 𝒮, ∀ x ∈ A, s x ≤ C := by
  rw [equiBoundedOn_iff, isBounded_iff_forall_norm_le]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨max C 0, le_max_right C 0, fun s hs x hx ↦ ?_⟩
    have hmem : s x ∈ {r : ℝ | ∃ s ∈ 𝒮, ∃ x ∈ A, s x = r} := ⟨s, hs, x, hx, rfl⟩
    have hnorm := hC (s x) hmem
    rw [Real.norm_eq_abs, abs_of_nonneg (apply_nonneg s x)] at hnorm
    exact hnorm.trans (le_max_left C 0)
  · rintro ⟨C, _, hC⟩
    refine ⟨C, ?_⟩
    rintro r ⟨s, hs, x, hx, rfl⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (apply_nonneg s x)]
    exact hC s hs x hx

/-- Monotonicity of `EquiBoundedOn` in both the seminorm set and the subset of `X`. -/
theorem EquiBoundedOn.mono {𝒮₁ 𝒮₂ : Set (Seminorm ℝ X)} {A₁ A₂ : Set X}
    (h𝒮 : 𝒮₁ ⊆ 𝒮₂) (hA : A₁ ⊆ A₂) (h : EquiBoundedOn 𝒮₂ A₂) : EquiBoundedOn 𝒮₁ A₁ := by
  rw [equiBoundedOn_iff] at h ⊢
  refine h.subset ?_
  rintro r ⟨s, hs, x, hx, rfl⟩
  exact ⟨s, h𝒮 hs, x, hA hx, rfl⟩

/-- Antitonicity of `EquiBoundedOn` in the seminorm set. -/
theorem EquiBoundedOn.subset_left {𝒮₁ 𝒮₂ : Set (Seminorm ℝ X)} {A : Set X}
    (h𝒮 : 𝒮₁ ⊆ 𝒮₂) (h : EquiBoundedOn 𝒮₂ A) : EquiBoundedOn 𝒮₁ A :=
  h.mono h𝒮 Subset.rfl

/-- Antitonicity of `EquiBoundedOn` in the subset `A ⊆ X`. -/
theorem EquiBoundedOn.subset_right {𝒮 : Set (Seminorm ℝ X)} {A₁ A₂ : Set X}
    (hA : A₁ ⊆ A₂) (h : EquiBoundedOn 𝒮 A₂) : EquiBoundedOn 𝒮 A₁ :=
  h.mono Subset.rfl hA

/-- The empty set of seminorms is equi-bounded on any subset `A`. -/
theorem equiBoundedOn_empty_left (A : Set X) :
    EquiBoundedOn (∅ : Set (Seminorm ℝ X)) A :=
  equiBoundedOn_iff_exists_le.mpr ⟨0, le_rfl, fun _ hs ↦ False.elim hs⟩

/-- Any family of seminorms is equi-bounded on the empty subset of `X`. -/
theorem equiBoundedOn_empty_right (𝒮 : Set (Seminorm ℝ X)) :
    EquiBoundedOn 𝒮 (∅ : Set X) :=
  equiBoundedOn_iff_exists_le.mpr ⟨0, le_rfl, fun _ _ _ hx ↦ False.elim hx⟩

/-- A singleton family `{p}` is equi-bounded on `A` iff `p '' A` is bounded in `ℝ`. -/
theorem equiBoundedOn_singleton_iff (p : Seminorm ℝ X) (A : Set X) :
    EquiBoundedOn ({p} : Set (Seminorm ℝ X)) A ↔ Bornology.IsBounded (p '' A) := by
  have heq : {r : ℝ | ∃ s ∈ ({p} : Set (Seminorm ℝ X)), ∃ x ∈ A, s x = r} = p '' A := by
    ext r
    simp [Set.mem_image]
  rw [equiBoundedOn_iff, heq]

/-- An indexed family `s : ι → Seminorm ℝ X` has equi-bounded range on `A` iff there exists
`C ≥ 0` bounding `s i x` uniformly over `i` and `x ∈ A`. -/
theorem equiBoundedOn_range_iff {ι : Type*} (s : ι → Seminorm ℝ X) (A : Set X) :
    EquiBoundedOn (Set.range s) A ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ι, ∀ x ∈ A, s i x ≤ C := by
  rw [equiBoundedOn_iff_exists_le]
  constructor
  · rintro ⟨C, hC0, hC⟩
    exact ⟨C, hC0, fun i x hx ↦ hC (s i) ⟨i, rfl⟩ x hx⟩
  · rintro ⟨C, hC0, hC⟩
    refine ⟨C, hC0, ?_⟩
    rintro _ ⟨i, rfl⟩ x hx
    exact hC i x hx

end EquiBounded

section OrderIntervalEquiBounded

/-- The set `\mathbf{S}_{eboi}(X)` of all families of real seminorms on a preordered real vector
space `X` that are equi-bounded on every order interval `Set.Icc a b`. -/
def orderIntervalEquiBounded (X : Type*) [AddCommGroup X] [Preorder X] [Module ℝ X] :
    Set (Set (Seminorm ℝ X)) :=
  {𝒮 : Set (Seminorm ℝ X) | ∀ a b : X, EquiBoundedOn 𝒮 (Set.Icc a b)}

/-- Definitional equation for `orderIntervalEquiBounded`. -/
theorem orderIntervalEquiBounded_def (X : Type*) [AddCommGroup X] [Preorder X] [Module ℝ X] :
    orderIntervalEquiBounded X =
      {𝒮 : Set (Seminorm ℝ X) | ∀ a b : X, EquiBoundedOn 𝒮 (Set.Icc a b)} :=
  Set.ext fun _ ↦ Iff.rfl

variable {X : Type*} [AddCommGroup X] [Preorder X] [Module ℝ X]

@[simp, grind =]
theorem mem_orderIntervalEquiBounded_iff {𝒮 : Set (Seminorm ℝ X)} :
    𝒮 ∈ orderIntervalEquiBounded X ↔ ∀ a b : X, EquiBoundedOn 𝒮 (Set.Icc a b) := Iff.rfl

/-- Subfamilies of order-interval equi-bounded families are order-interval equi-bounded. -/
theorem orderIntervalEquiBounded_mono {𝒮₁ 𝒮₂ : Set (Seminorm ℝ X)}
    (hsub : 𝒮₁ ⊆ 𝒮₂) (h𝒮₂ : 𝒮₂ ∈ orderIntervalEquiBounded X) :
    𝒮₁ ∈ orderIntervalEquiBounded X :=
  fun a b ↦ (h𝒮₂ a b).subset_left hsub

end OrderIntervalEquiBounded

section NormedEquicontinuity

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- On a real seminormed space, equi-boundedness on the closed unit ball `Metric.closedBall 0 1`
is equivalent to a uniform Lipschitz-type bound `s x ≤ C * ‖x‖`. -/
theorem equiBoundedOn_closedBall_iff_exists_mul_norm {𝒮 : Set (Seminorm ℝ X)} :
    EquiBoundedOn 𝒮 (Metric.closedBall (0 : X) 1) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ 𝒮, ∀ x : X, s x ≤ C * ‖x‖ := by
  rw [equiBoundedOn_iff_exists_le]
  constructor
  · rintro ⟨C, hC0, hC⟩
    refine ⟨C, hC0, fun s hs x ↦ ?_⟩
    by_cases hx0 : ‖x‖ = 0
    · have hle : s x ≤ 0 := by
        by_contra! hpos
        obtain ⟨n, hn⟩ := exists_nat_gt (C / s x)
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hball : ((n : ℝ) + 1) • x ∈ Metric.closedBall (0 : X) 1 := by
          rw [mem_closedBall_zero_iff, norm_smul, hx0, mul_zero]
          exact zero_le_one
        have hbound := hC s hs _ hball
        rw [map_smul_eq_mul, Real.norm_of_nonneg hn1.le] at hbound
        have hlt : C < ((n : ℝ) + 1) * s x := by
          have := (div_lt_iff₀ hpos).mp (hn.trans (lt_add_one (n : ℝ)))
          linarith
        linarith
      rw [hx0, mul_zero]
      exact hle
    · have hxpos : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne' hx0
      have hunit : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : X) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le),
          inv_mul_cancel₀ hx0]
      have hbound := hC s hs _ hunit
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le),
        inv_mul_le_iff₀ hxpos] at hbound
      linarith
  · rintro ⟨C, hC0, hC⟩
    refine ⟨C, hC0, fun s hs x hx ↦ ?_⟩
    rw [mem_closedBall_zero_iff] at hx
    exact (hC s hs x).trans (mul_le_of_le_one_right hC0 hx)

/-- Uniform equicontinuity of a family of real seminorms on a real seminormed space is equivalent
to equi-boundedness on the closed unit ball `Metric.closedBall (0 : X) 1`. -/
theorem uniformEquicontinuous_iff_equiBoundedOn_closedBall (𝒮 : Set (Seminorm ℝ X)) :
    UniformEquicontinuous (fun s : 𝒮 ↦ (s : X → ℝ)) ↔
      EquiBoundedOn 𝒮 (Metric.closedBall (0 : X) 1) := by
  constructor
  · intro hunif
    obtain ⟨δ, hδ, hdist⟩ := Metric.uniformEquicontinuous_iff.mp hunif 1 one_pos
    refine equiBoundedOn_iff_exists_le.mpr
      ⟨2 / δ, by positivity, fun s hs x hx ↦ ?_⟩
    rw [mem_closedBall_zero_iff] at hx
    have hlt : dist ((δ / 2) • x) 0 < δ := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (half_pos hδ).le]
      calc (δ / 2) * ‖x‖ ≤ (δ / 2) * 1 := mul_le_mul_of_nonneg_left hx (half_pos hδ).le
        _ < δ := by linarith
    have hres := hdist ((δ / 2) • x) 0 hlt ⟨s, hs⟩
    rw [map_zero, Real.dist_eq, sub_zero, map_smul_eq_mul,
      Real.norm_of_nonneg (half_pos hδ).le, abs_of_nonneg (by positivity)] at hres
    have hmul : (δ / 2) * s x ≤ 1 := hres.le
    calc s x = (2 / δ) * ((δ / 2) * s x) := by field_simp [hδ.ne']
      _ ≤ (2 / δ) * 1 := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = 2 / δ := mul_one _
  · intro hbdd
    obtain ⟨C, _, hC⟩ := equiBoundedOn_closedBall_iff_exists_mul_norm.mp hbdd
    refine Metric.uniformEquicontinuous_of_continuity_modulus (fun r ↦ C * r) ?_
      (fun s : 𝒮 ↦ (s : X → ℝ)) fun x y s ↦ ?_
    · simpa using (continuous_const_mul C).tendsto 0
    · rw [Real.dist_eq]
      exact (abs_sub_map_le_sub s.1 x y).trans ((hC s.1 s.2 (x - y)).trans_eq (by
        rw [dist_eq_norm]))

/-- Equicontinuity at `0` of a family of real seminorms on a real seminormed space is equivalent
to equi-boundedness on the closed unit ball `Metric.closedBall (0 : X) 1`. -/
theorem equicontinuousAt_zero_iff_equiBoundedOn_closedBall (𝒮 : Set (Seminorm ℝ X)) :
    EquicontinuousAt (fun s : 𝒮 ↦ (s : X → ℝ)) (0 : X) ↔
      EquiBoundedOn 𝒮 (Metric.closedBall (0 : X) 1) := by
  constructor
  · intro heq
    obtain ⟨δ, hδ, hdist⟩ := Metric.equicontinuousAt_iff.mp heq 1 one_pos
    refine equiBoundedOn_iff_exists_le.mpr
      ⟨2 / δ, by positivity, fun s hs x hx ↦ ?_⟩
    rw [mem_closedBall_zero_iff] at hx
    have hlt : dist ((δ / 2) • x) 0 < δ := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (half_pos hδ).le]
      calc (δ / 2) * ‖x‖ ≤ (δ / 2) * 1 := mul_le_mul_of_nonneg_left hx (half_pos hδ).le
        _ < δ := by linarith
    have hres := hdist ((δ / 2) • x) hlt ⟨s, hs⟩
    rw [map_zero, Real.dist_eq, zero_sub, abs_neg, map_smul_eq_mul,
      Real.norm_of_nonneg (half_pos hδ).le, abs_of_nonneg (by positivity)] at hres
    calc s x = (2 / δ) * ((δ / 2) * s x) := by field_simp [hδ.ne']
      _ ≤ (2 / δ) * 1 := mul_le_mul_of_nonneg_left hres.le (by positivity)
      _ = 2 / δ := mul_one _
  · intro hbdd
    exact (((uniformEquicontinuous_iff_equiBoundedOn_closedBall 𝒮).mpr hbdd).equicontinuous) 0

/-- Equicontinuity of a family of real seminorms on a real seminormed space is equivalent to
equi-boundedness on the closed unit ball `Metric.closedBall (0 : X) 1`. -/
theorem equicontinuous_iff_equiBoundedOn_closedBall (𝒮 : Set (Seminorm ℝ X)) :
    Equicontinuous (fun s : 𝒮 ↦ (s : X → ℝ)) ↔
      EquiBoundedOn 𝒮 (Metric.closedBall (0 : X) 1) :=
  ⟨fun heq ↦ (equicontinuousAt_zero_iff_equiBoundedOn_closedBall 𝒮).mp (heq 0),
    fun hbdd ↦ ((uniformEquicontinuous_iff_equiBoundedOn_closedBall 𝒮).mpr hbdd).equicontinuous⟩

end NormedEquicontinuity

/-! ### Collective Order Boundedness and Operator Norm Boundedness -/

section OrderToNormBounded

variable {X Y : Type*} [AddCommGroup X] [Preorder X] [Module ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A real linear operator `T : X →ₗ[ℝ] Y` from a preordered real vector space into a
seminormed space is *order-to-norm bounded* if `T '' Set.Icc a b` is bounded for every order
interval `[a, b]`. -/
def IsOrderToNormBounded (T : X →ₗ[ℝ] Y) : Prop :=
  ∀ a b : X, Bornology.IsBounded (T '' Set.Icc a b)

/-- Definitional equation for `IsOrderToNormBounded`. -/
theorem isOrderToNormBounded_def (T : X →ₗ[ℝ] Y) :
    IsOrderToNormBounded T = ∀ a b : X, Bornology.IsBounded (T '' Set.Icc a b) :=
  propext Iff.rfl

@[simp, grind =]
theorem isOrderToNormBounded_iff (T : X →ₗ[ℝ] Y) :
    IsOrderToNormBounded T ↔ ∀ a b : X, Bornology.IsBounded (T '' Set.Icc a b) := Iff.rfl

/-- An operator `T` is order-to-norm bounded iff on every order interval `[a, b]` there exists
`C ≥ 0` bounding `‖T x‖`. -/
theorem isOrderToNormBounded_iff_exists_le (T : X →ₗ[ℝ] Y) :
    IsOrderToNormBounded T ↔
      ∀ a b : X, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc a b, ‖T x‖ ≤ C := by
  refine forall₂_congr fun a b ↦ ?_
  rw [isBounded_iff_forall_norm_le]
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨max C 0, le_max_right C 0, fun x hx ↦
      (hC (T x) (mem_image_of_mem T hx)).trans (le_max_left C 0)⟩
  · rintro ⟨C, _, hC⟩
    exact ⟨C, forall_mem_image.mpr hC⟩

end OrderToNormBounded

section CollectivelyOrderToTopologyBounded

variable {X Y : Type*} [AddCommGroup X] [Preorder X] [Module ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- A family `𝒯 : Set (X →ₗ[ℝ] Y)` of linear operators into a topological vector space `Y` is
*collectively order-to-topology bounded* if `⋃ T ∈ 𝒯, T '' Set.Icc a b` is von Neumann bounded
for every order interval `[a, b]`. -/
def IsCollectivelyOrderToTopologyBounded (𝒯 : Set (X →ₗ[ℝ] Y)) : Prop :=
  ∀ a b : X, Bornology.IsVonNBounded ℝ (⋃ T ∈ 𝒯, T '' Set.Icc a b)

/-- Definitional equation for `IsCollectivelyOrderToTopologyBounded`. -/
theorem isCollectivelyOrderToTopologyBounded_def (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollectivelyOrderToTopologyBounded 𝒯 =
      ∀ a b : X, Bornology.IsVonNBounded ℝ (⋃ T ∈ 𝒯, T '' Set.Icc a b) :=
  propext Iff.rfl

@[simp, grind =]
theorem isCollectivelyOrderToTopologyBounded_iff (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollectivelyOrderToTopologyBounded 𝒯 ↔
      ∀ a b : X, Bornology.IsVonNBounded ℝ (⋃ T ∈ 𝒯, T '' Set.Icc a b) := Iff.rfl

/-- Antitonicity of collective order-to-topology boundedness in `𝒯`. -/
theorem IsCollectivelyOrderToTopologyBounded.mono {𝒯₁ 𝒯₂ : Set (X →ₗ[ℝ] Y)}
    (hsub : 𝒯₁ ⊆ 𝒯₂) (h𝒯₂ : IsCollectivelyOrderToTopologyBounded 𝒯₂) :
    IsCollectivelyOrderToTopologyBounded 𝒯₁ :=
  fun a b ↦ (h𝒯₂ a b).subset (biUnion_subset_biUnion_left hsub)

end CollectivelyOrderToTopologyBounded

section CollectivelyOrderToNormBounded

variable {X Y : Type*} [AddCommGroup X] [Preorder X] [Module ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A family `𝒯 : Set (X →ₗ[ℝ] Y)` of linear operators into a seminormed space `Y` is
*collectively order-to-norm bounded* if `⋃ T ∈ 𝒯, T '' Set.Icc a b` is bounded for every order
interval `[a, b]`. -/
def IsCollectivelyOrderToNormBounded (𝒯 : Set (X →ₗ[ℝ] Y)) : Prop :=
  ∀ a b : X, Bornology.IsBounded (⋃ T ∈ 𝒯, T '' Set.Icc a b)

/-- Definitional equation for `IsCollectivelyOrderToNormBounded`. -/
theorem isCollectivelyOrderToNormBounded_def (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollectivelyOrderToNormBounded 𝒯 =
      ∀ a b : X, Bornology.IsBounded (⋃ T ∈ 𝒯, T '' Set.Icc a b) :=
  propext Iff.rfl

@[simp, grind =]
theorem isCollectivelyOrderToNormBounded_iff (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollectivelyOrderToNormBounded 𝒯 ↔
      ∀ a b : X, Bornology.IsBounded (⋃ T ∈ 𝒯, T '' Set.Icc a b) := Iff.rfl

/-- Collective order-to-norm boundedness in terms of uniform norm bounds on each `[a, b]`. -/
theorem isCollectivelyOrderToNormBounded_iff_exists_le (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollectivelyOrderToNormBounded 𝒯 ↔
      ∀ a b : X, ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ 𝒯, ∀ x ∈ Set.Icc a b, ‖T x‖ ≤ C := by
  refine forall₂_congr fun a b ↦ ?_
  rw [isBounded_iff_forall_norm_le]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨max C 0, le_max_right C 0, fun T hT x hx ↦ ?_⟩
    exact (hC (T x) (mem_biUnion hT (mem_image_of_mem T hx))).trans (le_max_left C 0)
  · rintro ⟨C, _, hC⟩
    refine ⟨C, ?_⟩
    rintro y hy
    rcases mem_iUnion₂.mp hy with ⟨T, hT, x, hx, rfl⟩
    exact hC T hT x hx

/-- Antitonicity of collective order-to-norm boundedness in `𝒯`. -/
theorem IsCollectivelyOrderToNormBounded.mono {𝒯₁ 𝒯₂ : Set (X →ₗ[ℝ] Y)}
    (hsub : 𝒯₁ ⊆ 𝒯₂) (h𝒯₂ : IsCollectivelyOrderToNormBounded 𝒯₂) :
    IsCollectivelyOrderToNormBounded 𝒯₁ :=
  fun a b ↦ (h𝒯₂ a b).subset (biUnion_subset_biUnion_left hsub)

/-- On a seminormed space, collective order-to-topology boundedness coincides with collective
order-to-norm boundedness. -/
theorem isCollectivelyOrderToTopologyBounded_iff_isCollectivelyOrderToNormBounded
    (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollectivelyOrderToTopologyBounded 𝒯 ↔ IsCollectivelyOrderToNormBounded 𝒯 :=
  forall₂_congr fun _ _ ↦ NormedSpace.isVonNBounded_iff ℝ

/-- A single operator is order-to-norm bounded iff `{T}` is collectively order-to-norm bounded.
-/
theorem isOrderToNormBounded_iff_isCollectivelyOrderToNormBounded_singleton (T : X →ₗ[ℝ] Y) :
    IsOrderToNormBounded T ↔ IsCollectivelyOrderToNormBounded ({T} : Set (X →ₗ[ℝ] Y)) := by
  refine forall₂_congr fun a b ↦ ?_
  simp only [biUnion_singleton]

end CollectivelyOrderToNormBounded

section OperatorNormBounded

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A set `𝒯 ⊆ X →ₗ[ℝ] Y` is *bounded in the operator norm* if every `T ∈ 𝒯` is continuous
and the corresponding subset `{S : X →L[ℝ] Y | S.toLinearMap ∈ 𝒯}` is norm-bounded. -/
def IsOperatorNormBounded (𝒯 : Set (X →ₗ[ℝ] Y)) : Prop :=
  (∀ T ∈ 𝒯, Continuous T) ∧ Bornology.IsBounded {S : X →L[ℝ] Y | S.toLinearMap ∈ 𝒯}

/-- Definitional equation for `IsOperatorNormBounded`. -/
theorem isOperatorNormBounded_def (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsOperatorNormBounded 𝒯 =
      ((∀ T ∈ 𝒯, Continuous T) ∧ Bornology.IsBounded {S : X →L[ℝ] Y | S.toLinearMap ∈ 𝒯}) :=
  propext Iff.rfl

@[simp, grind =]
theorem isOperatorNormBounded_iff (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsOperatorNormBounded 𝒯 ↔
      (∀ T ∈ 𝒯, Continuous T) ∧ Bornology.IsBounded {S : X →L[ℝ] Y | S.toLinearMap ∈ 𝒯} :=
  Iff.rfl

/-- Operator-norm boundedness is equivalent to a uniform Lipschitz bound `‖T x‖ ≤ C * ‖x‖`. -/
theorem isOperatorNormBounded_iff_exists_norm_le (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsOperatorNormBounded 𝒯 ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ 𝒯, ∀ x : X, ‖T x‖ ≤ C * ‖x‖ := by
  constructor
  · rintro ⟨hcont, hbdd⟩
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
    refine ⟨max C 0, le_max_right C 0, fun T hT x ↦ ?_⟩
    let S : X →L[ℝ] Y := { T with cont := hcont T hT }
    have hS : ‖S‖ ≤ C := hC S hT
    exact (S.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hS.trans (le_max_left C 0)) (norm_nonneg x))
  · rintro ⟨C, hC0, hC⟩
    refine ⟨fun T hT ↦ (T.mkContinuous C (hC T hT)).continuous,
      isBounded_iff_forall_norm_le.mpr ⟨C, fun S hS ↦ S.opNorm_le_bound hC0 (hC _ hS)⟩⟩

/-- Every operator in an operator-norm bounded family is continuous. -/
theorem IsOperatorNormBounded.continuous {𝒯 : Set (X →ₗ[ℝ] Y)}
    (h𝒯 : IsOperatorNormBounded 𝒯) {T : X →ₗ[ℝ] Y} (hT : T ∈ 𝒯) : Continuous T :=
  h𝒯.1 T hT

/-- Every operator-norm bounded family is uniformly equicontinuous. -/
theorem IsOperatorNormBounded.uniformEquicontinuous {𝒯 : Set (X →ₗ[ℝ] Y)}
    (h𝒯 : IsOperatorNormBounded 𝒯) :
    UniformEquicontinuous (fun T : 𝒯 ↦ (T : X → Y)) := by
  obtain ⟨C, _, hC⟩ := (isOperatorNormBounded_iff_exists_norm_le 𝒯).mp h𝒯
  refine Metric.uniformEquicontinuous_of_continuity_modulus (fun r ↦ C * r) ?_
    (fun T : 𝒯 ↦ (T : X → Y)) fun x y T ↦ ?_
  · simpa using (continuous_const_mul C).tendsto 0
  · rw [dist_eq_norm, ← map_sub]
    exact (hC T.1 T.2 (x - y)).trans_eq (by rw [dist_eq_norm])

/-- Every operator-norm bounded family is equicontinuous. -/
theorem IsOperatorNormBounded.equicontinuous {𝒯 : Set (X →ₗ[ℝ] Y)}
    (h𝒯 : IsOperatorNormBounded 𝒯) :
    Equicontinuous (fun T : 𝒯 ↦ (T : X → Y)) :=
  h𝒯.uniformEquicontinuous.equicontinuous

end OperatorNormBounded

/-! ### Krein--Šmulian Unit-Ball Decomposition -/

section KreinSmulian

/-- **Krein--Šmulian unit-ball decomposition**: in a real Banach space `X` with a closed
generating positive cone, there exists `α > 0` such that
`α • Metric.closedBall (0 : X) 1 ⊆
  (Metric.closedBall (0 : X) 1 ∩ {x : X | 0 ≤ x}) -
    (Metric.closedBall (0 : X) 1 ∩ {x : X | 0 ≤ x})`. -/
theorem kreinSmulian_closedBall_decomp {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Preorder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X) :
    ∃ α : ℝ, 0 < α ∧
      α • Metric.closedBall (0 : X) 1 ⊆
        (Metric.closedBall (0 : X) 1 ∩ {x : X | 0 ≤ x}) -
          (Metric.closedBall (0 : X) 1 ∩ {x : X | 0 ≤ x}) := by
  obtain ⟨c, hc, hdecomp⟩ := exists_decomp_norm_le_of_isGeneratingCone hclosed hgen
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [mem_closedBall_zero_iff] at hu
  obtain ⟨y, z, hy0, hz0, heq, hyz⟩ := hdecomp (c⁻¹ • u)
  have hyz_le : ‖y‖ + ‖z‖ ≤ 1 := by
    calc ‖y‖ + ‖z‖ ≤ c * ‖c⁻¹ • u‖ := hyz
      _ = c * (c⁻¹ * ‖u‖) := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
      _ = ‖u‖ := by field_simp [hc.ne']
      _ ≤ 1 := hu
  have hy1 : ‖y‖ ≤ 1 := by linarith [norm_nonneg z]
  have hz1 : ‖z‖ ≤ 1 := by linarith [norm_nonneg y]
  exact ⟨y, ⟨mem_closedBall_zero_iff.mpr hy1, hy0⟩,
    z, ⟨mem_closedBall_zero_iff.mpr hz1, hz0⟩, heq.symm⟩

end KreinSmulian

end Papers.arxiv_2507_18659

end
