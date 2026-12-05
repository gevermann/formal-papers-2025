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

public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Papers.arxiv_2507_18659.Basic

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Analysis.PSeries

/-!
# Equicontinuity of Order-Interval Equi-Bounded Seminorms and Operator Families

This module proves the three main theorems of Eduard Emelyanov's *Equi-bounded on order intervals
families of semi-norms* (`arXiv:2507.18659v1`, Section 2), working under standard Lean axioms:

1. **Main Theorem (`main-1`)**: Every family `\mathcal{S} \in \mathbf{S}_{eboi}(X)` of real
   seminorms on an ordered real Banach space `X` with a closed generating cone is equicontinuous
   (and in fact uniformly equicontinuous and uniformly norm-bounded).
2. **Operator Norm Boundedness Theorem (`cor-1 to main-1`)**: Every collectively order-to-norm
   bounded family `\mathcal{T} \subseteq X \to_{\mathbb{R}} Y` from an ordered Banach space `X`
   with a closed generating cone into a real seminormed space `Y` is bounded in the operator norm
   (and uniformly equicontinuous).
3. **Locally Convex Equicontinuity Theorem (`cor-2 to main-1`)**: Every collectively
   order-to-topology bounded family `\mathcal{T} \subseteq X \to_{\mathbb{R}} Y` from an ordered
   Banach space `X` with a closed generating cone into a real locally convex topological vector
   space `Y` is equicontinuous (with respect to the canonical translation-invariant uniformity
   `IsTopologicalAddGroup.rightUniformSpace Y`, and equivalently any compatible uniform additive
   group structure on `Y`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2507_18659`:

- `equiBoundedOn_closedBall_of_mem_orderIntervalEquiBounded`,
  `equicontinuous_of_mem_orderIntervalEquiBounded`,
  `uniformEquicontinuous_of_mem_orderIntervalEquiBounded`,
  `exists_le_mul_norm_of_mem_orderIntervalEquiBounded`,
  `equicontinuous_range_of_orderIntervalEquiBounded`
- `isOperatorNormBounded_of_isCollectivelyOrderToNormBounded`,
  `exists_norm_apply_le_of_isCollectivelyOrderToNormBounded`,
  `equicontinuous_of_isCollectivelyOrderToNormBounded`,
  `uniformEquicontinuous_of_isCollectivelyOrderToNormBounded`,
  `continuous_of_isOrderToNormBounded`,
  `isOperatorNormBounded_range_of_isCollectivelyOrderToNormBounded`
- `forall_nhds_zero_exists_delta_of_isCollectivelyOrderToTopologyBounded`,
  `forall_exists_delta_sub_mem_of_isCollectivelyOrderToTopologyBounded`,
  `uniformEquicontinuous_rightUniformSpace_of_isCollectivelyOrderToTopologyBounded`,
  `equicontinuous_rightUniformSpace_of_isCollectivelyOrderToTopologyBounded`,
  `equicontinuous_range_rightUniformSpace_of_isCollectivelyOrderToTopologyBounded`,
  `continuous_of_mem_of_isCollectivelyOrderToTopologyBounded`,
  `uniformEquicontinuous_of_isCollectivelyOrderToTopologyBounded`,
  `equicontinuous_of_isCollectivelyOrderToTopologyBounded`,
  `equicontinuous_range_of_isCollectivelyOrderToTopologyBounded`

## Source correspondence

All declarations below are in `namespace Papers.arxiv_2507_18659`:

- `\label{main-1}` (`arXiv:2507.18659v1`, lines 85--97):
  `equicontinuous_of_mem_orderIntervalEquiBounded` (with strengthenings
  `equiBoundedOn_closedBall_of_mem_orderIntervalEquiBounded`,
  `uniformEquicontinuous_of_mem_orderIntervalEquiBounded`,
  `exists_le_mul_norm_of_mem_orderIntervalEquiBounded`,
  `equicontinuous_range_of_orderIntervalEquiBounded`).
- `\label{cor-1 to main-1}` (`arXiv:2507.18659v1`, lines 109--120):
  `isOperatorNormBounded_of_isCollectivelyOrderToNormBounded` (with
  `exists_norm_apply_le_of_isCollectivelyOrderToNormBounded`,
  `equicontinuous_of_isCollectivelyOrderToNormBounded`,
  `uniformEquicontinuous_of_isCollectivelyOrderToNormBounded`,
  `continuous_of_isOrderToNormBounded`,
  `isOperatorNormBounded_range_of_isCollectivelyOrderToNormBounded`).
- `\label{cor-2 to main-1}` (`arXiv:2507.18659v1`, lines 125--138):
  `equicontinuous_rightUniformSpace_of_isCollectivelyOrderToTopologyBounded` (with
  `uniformEquicontinuous_rightUniformSpace_of_isCollectivelyOrderToTopologyBounded`,
  `equicontinuous_range_rightUniformSpace_of_isCollectivelyOrderToTopologyBounded`,
  `forall_nhds_zero_exists_delta_of_isCollectivelyOrderToTopologyBounded`,
  `forall_exists_delta_sub_mem_of_isCollectivelyOrderToTopologyBounded`,
  `continuous_of_mem_of_isCollectivelyOrderToTopologyBounded`,
  `equicontinuous_of_isCollectivelyOrderToTopologyBounded`,
  `uniformEquicontinuous_of_isCollectivelyOrderToTopologyBounded`,
  `equicontinuous_range_of_isCollectivelyOrderToTopologyBounded`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_18659

open Bornology Filter Metric Set Topology
open scoped Pointwise

/-! ### Main Theorem (`main-1`): Order-Interval Equi-Bounded Seminorms Are Equicontinuous -/

section MainTheorem

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Preorder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]

private lemma equiBoundedOn_closedBall_nonneg_of_mem_orderIntervalEquiBounded
    (hclosed : IsClosed {x : X | 0 ≤ x})
    {𝒮 : Set (Seminorm ℝ X)} (h𝒮 : 𝒮 ∈ orderIntervalEquiBounded X) :
    EquiBoundedOn 𝒮 (Metric.closedBall (0 : X) 1 ∩ {x : X | 0 ≤ x}) := by
  by_contra h_unb
  rw [equiBoundedOn_iff_exists_le] at h_unb
  push Not at h_unb
  have hpick : ∀ n : ℕ, ∃ s ∈ 𝒮, ∃ x ∈ Metric.closedBall (0 : X) 1 ∩ {z : X | 0 ≤ z},
      ((n : ℝ) + 1) ^ 3 < s x := fun n ↦ h_unb (((n : ℝ) + 1) ^ 3) (by positivity)
  choose s hs x hx hxgt using hpick
  let w : ℕ → ℝ := fun n ↦ (((n : ℝ) + 1) ^ 2)⁻¹
  have hw_pos : ∀ n : ℕ, 0 < w n := fun n ↦ by dsimp only [w]; positivity
  have hw_sum : Summable w := by
    have hp2 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    exact (hp2.comp_injective Nat.succ_injective).congr fun n ↦ by
      simp [w, Function.comp_apply, Nat.cast_succ]
  let term : ℕ → X := fun n ↦ w n • x n
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ term n := fun n ↦ smul_nonneg (hw_pos n).le (hx n).2
  have hterm_sum : Summable term := by
    refine Summable.of_norm_bounded hw_sum fun n ↦ ?_
    dsimp only [term]
    rw [norm_smul, Real.norm_of_nonneg (hw_pos n).le]
    exact mul_le_of_le_one_right (hw_pos n).le (mem_closedBall_zero_iff.mp (hx n).1)
  let xsum : X := ∑' n : ℕ, term n
  have h0_le_xsum : 0 ≤ xsum :=
    hclosed.mem_of_tendsto hterm_sum.hasSum.tendsto_sum_nat
      (Filter.Eventually.of_forall fun N ↦ Finset.sum_nonneg fun k _ ↦ hterm_nonneg k)
  have hle_xsum : ∀ n : ℕ, term n ≤ xsum := fun n ↦ by
    have hlim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + n + 1), term k - term n)
        atTop (𝓝 (xsum - term n)) :=
      (hterm_sum.hasSum.tendsto_sum_nat.comp
        (tendsto_add_atTop_nat (n + 1))).sub tendsto_const_nhds
    have hmem : ∀ N : ℕ,
        ∑ k ∈ Finset.range (N + n + 1), term k - term n ∈ {z : X | 0 ≤ z} := fun N ↦ by
      change 0 ≤ _
      have hmem_n : n ∈ Finset.range (N + n + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hmem_n, add_sub_cancel_left]
      exact Finset.sum_nonneg fun k _ ↦ hterm_nonneg k
    exact sub_nonneg.mp (hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall hmem))
  obtain ⟨N, _, hN⟩ :=
    equiBoundedOn_iff_exists_le.mp (mem_orderIntervalEquiBounded_iff.mp h𝒮 0 xsum)
  obtain ⟨n, hn⟩ := exists_nat_gt N
  have hterm_mem : term n ∈ Set.Icc (0 : X) xsum := ⟨hterm_nonneg n, hle_xsum n⟩
  have hleN : s n (term n) ≤ N := hN (s n) (hs n) (term n) hterm_mem
  have hgtN : (n : ℝ) + 1 < s n (term n) := by
    dsimp only [term]
    rw [map_smul_eq_mul, Real.norm_of_nonneg (hw_pos n).le]
    have hpow : w n * ((n : ℝ) + 1) ^ 3 = (n : ℝ) + 1 := by
      dsimp only [w]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp [hpos.ne']
    calc (n : ℝ) + 1 = w n * ((n : ℝ) + 1) ^ 3 := hpow.symm
      _ < w n * s n (x n) := mul_lt_mul_of_pos_left (hxgt n) (hw_pos n)
  linarith

/-- Every family of seminorms in `orderIntervalEquiBounded X` on an ordered real Banach space
with a closed generating cone is equi-bounded on the closed unit ball `Metric.closedBall 0 1`. -/
theorem equiBoundedOn_closedBall_of_mem_orderIntervalEquiBounded
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {𝒮 : Set (Seminorm ℝ X)} (h𝒮 : 𝒮 ∈ orderIntervalEquiBounded X) :
    EquiBoundedOn 𝒮 (Metric.closedBall (0 : X) 1) := by
  obtain ⟨M, hM0, hM⟩ := equiBoundedOn_iff_exists_le.mp
    (equiBoundedOn_closedBall_nonneg_of_mem_orderIntervalEquiBounded hclosed h𝒮)
  obtain ⟨α, hαpos, hdecomp⟩ := kreinSmulian_closedBall_decomp hclosed hgen
  refine equiBoundedOn_iff_exists_le.mpr ⟨(2 * M) / α, by positivity, fun s hs u hu ↦ ?_⟩
  obtain ⟨y, hy, z, hz, hyz⟩ := hdecomp (smul_mem_smul_set hu)
  have hyz' : y - z = α • u := hyz
  have hsy : s y ≤ M := hM s hs y hy
  have hsz : s z ≤ M := hM s hs z hz
  have hmul : α * s u ≤ 2 * M := by
    calc α * s u = ‖α‖ * s u := by rw [Real.norm_of_nonneg hαpos.le]
      _ = s (α • u) := (map_smul_eq_mul s α u).symm
      _ = s (y - z) := by rw [hyz']
      _ ≤ s y + s z := map_sub_le_add s y z
      _ ≤ M + M := add_le_add hsy hsz
      _ = 2 * M := two_mul M |>.symm
  exact (le_div_iff₀' hαpos).mpr hmul

/-- On an ordered real Banach space `X` with a closed generating cone, every family
`𝒮 ∈ orderIntervalEquiBounded X` of seminorms equi-bounded on order intervals is equicontinuous. -/
theorem equicontinuous_of_mem_orderIntervalEquiBounded
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {𝒮 : Set (Seminorm ℝ X)} (h𝒮 : 𝒮 ∈ orderIntervalEquiBounded X) :
    Equicontinuous (fun s : 𝒮 ↦ (s : X → ℝ)) :=
  (equicontinuous_iff_equiBoundedOn_closedBall 𝒮).mpr
    (equiBoundedOn_closedBall_of_mem_orderIntervalEquiBounded hclosed hgen h𝒮)

/-- Uniform equicontinuity strengthening: every family of seminorms in `orderIntervalEquiBounded X`
on an ordered Banach space with a closed generating cone is uniformly equicontinuous. -/
theorem uniformEquicontinuous_of_mem_orderIntervalEquiBounded
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {𝒮 : Set (Seminorm ℝ X)} (h𝒮 : 𝒮 ∈ orderIntervalEquiBounded X) :
    UniformEquicontinuous (fun s : 𝒮 ↦ (s : X → ℝ)) :=
  (uniformEquicontinuous_iff_equiBoundedOn_closedBall 𝒮).mpr
    (equiBoundedOn_closedBall_of_mem_orderIntervalEquiBounded hclosed hgen h𝒮)

/-- Uniform norm-bound consequence: every family `𝒮` in `orderIntervalEquiBounded X` satisfies
`s x ≤ C * ‖x‖` uniformly in `s ∈ 𝒮` and `x : X`. -/
theorem exists_le_mul_norm_of_mem_orderIntervalEquiBounded
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {𝒮 : Set (Seminorm ℝ X)} (h𝒮 : 𝒮 ∈ orderIntervalEquiBounded X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ 𝒮, ∀ x : X, s x ≤ C * ‖x‖ :=
  equiBoundedOn_closedBall_iff_exists_mul_norm.mp
    (equiBoundedOn_closedBall_of_mem_orderIntervalEquiBounded hclosed hgen h𝒮)

/-- Indexed-family version: if `s : ι → Seminorm ℝ X` has range equi-bounded on every order
interval, then `fun i x ↦ s i x` is equicontinuous. -/
theorem equicontinuous_range_of_orderIntervalEquiBounded {ι : Type*}
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    (s : ι → Seminorm ℝ X) (hs : Set.range s ∈ orderIntervalEquiBounded X) :
    Equicontinuous (fun i x ↦ s i x) := by
  have heq := equicontinuous_of_mem_orderIntervalEquiBounded hclosed hgen hs
  exact heq.comp (fun i ↦ ⟨s i, ⟨i, rfl⟩⟩)

end MainTheorem

/-! ### Operator Norm Boundedness and Locally Convex Equicontinuity -/

section OperatorNormTheorem

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Preorder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [CompleteSpace X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] in
private lemma normComp_mem_orderIntervalEquiBounded {𝒯 : Set (X →ₗ[ℝ] Y)}
    (h𝒯 : IsCollectivelyOrderToNormBounded 𝒯) :
    {s : Seminorm ℝ X | ∃ T ∈ 𝒯, s = (normSeminorm ℝ Y).comp T} ∈
      orderIntervalEquiBounded X := by
  rw [mem_orderIntervalEquiBounded_iff]
  intro a b
  obtain ⟨C, hC0, hC⟩ := (isCollectivelyOrderToNormBounded_iff_exists_le 𝒯).mp h𝒯 a b
  refine equiBoundedOn_iff_exists_le.mpr ⟨C, hC0, ?_⟩
  rintro _ ⟨T, hT, rfl⟩ x hx
  exact hC T hT x hx

/-- Every collectively order-to-norm bounded family `𝒯 ⊆ X →ₗ[ℝ] Y` from an ordered real Banach
space `X` with a closed generating cone into a real seminormed space `Y` is bounded in the
operator norm. -/
theorem isOperatorNormBounded_of_isCollectivelyOrderToNormBounded
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {𝒯 : Set (X →ₗ[ℝ] Y)} (h𝒯 : IsCollectivelyOrderToNormBounded 𝒯) :
    IsOperatorNormBounded 𝒯 := by
  obtain ⟨C, hC0, hC⟩ := exists_le_mul_norm_of_mem_orderIntervalEquiBounded hclosed hgen
    (normComp_mem_orderIntervalEquiBounded h𝒯)
  refine (isOperatorNormBounded_iff_exists_norm_le 𝒯).mpr ⟨C, hC0, fun T hT x ↦ ?_⟩
  exact hC ((normSeminorm ℝ Y).comp T) ⟨T, hT, rfl⟩ x

/-- Uniform operator-norm estimate `‖T x‖ ≤ C * ‖x‖` for collectively order-to-norm bounded
families. -/
theorem exists_norm_apply_le_of_isCollectivelyOrderToNormBounded
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {𝒯 : Set (X →ₗ[ℝ] Y)} (h𝒯 : IsCollectivelyOrderToNormBounded 𝒯) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ 𝒯, ∀ x : X, ‖T x‖ ≤ C * ‖x‖ :=
  (isOperatorNormBounded_iff_exists_norm_le 𝒯).mp
    (isOperatorNormBounded_of_isCollectivelyOrderToNormBounded hclosed hgen h𝒯)

/-- Equicontinuity consequence for collectively order-to-norm bounded families of operators. -/
theorem equicontinuous_of_isCollectivelyOrderToNormBounded
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {𝒯 : Set (X →ₗ[ℝ] Y)} (h𝒯 : IsCollectivelyOrderToNormBounded 𝒯) :
    Equicontinuous (fun T : 𝒯 ↦ (T : X → Y)) :=
  (isOperatorNormBounded_of_isCollectivelyOrderToNormBounded hclosed hgen h𝒯).equicontinuous

/-- Uniform equicontinuity consequence for collectively order-to-norm bounded families of
operators. -/
theorem uniformEquicontinuous_of_isCollectivelyOrderToNormBounded
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {𝒯 : Set (X →ₗ[ℝ] Y)} (h𝒯 : IsCollectivelyOrderToNormBounded 𝒯) :
    UniformEquicontinuous (fun T : 𝒯 ↦ (T : X → Y)) :=
  (isOperatorNormBounded_of_isCollectivelyOrderToNormBounded hclosed hgen h𝒯).uniformEquicontinuous

/-- Single-operator specialization: every order-to-norm bounded operator from an ordered real
Banach space with a closed generating cone into a seminormed space is continuous. -/
theorem continuous_of_isOrderToNormBounded
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {T : X →ₗ[ℝ] Y} (hT : IsOrderToNormBounded T) : Continuous T := by
  have hsing := isOperatorNormBounded_of_isCollectivelyOrderToNormBounded hclosed hgen
    ((isOrderToNormBounded_iff_isCollectivelyOrderToNormBounded_singleton T).mp hT)
  exact hsing.continuous (Set.mem_singleton T)

/-- Indexed-family version of operator-norm boundedness for collectively order-to-norm bounded
families. -/
theorem isOperatorNormBounded_range_of_isCollectivelyOrderToNormBounded {ι : Type*}
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    (T : ι → X →ₗ[ℝ] Y) (hT : IsCollectivelyOrderToNormBounded (Set.range T)) :
    IsOperatorNormBounded (Set.range T) :=
  isOperatorNormBounded_of_isCollectivelyOrderToNormBounded hclosed hgen hT

end OperatorNormTheorem

section LocallyConvexTheorem

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Preorder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]

private lemma exists_gauge_apply_le_mul_norm_of_isCollectivelyOrderToTopologyBounded
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [ContinuousSMul ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {𝒯 : Set (X →ₗ[ℝ] Y)} (h𝒯 : IsCollectivelyOrderToTopologyBounded 𝒯)
    (U : AbsConvexOpenSets ℝ Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ 𝒯, ∀ x : X, gaugeSeminormFamily ℝ Y U (T x) ≤ C * ‖x‖ := by
  let p : Seminorm ℝ Y := gaugeSeminormFamily ℝ Y U
  let 𝒮 : Set (Seminorm ℝ X) := {s : Seminorm ℝ X | ∃ T ∈ 𝒯, s = p.comp T}
  have h𝒮 : 𝒮 ∈ orderIntervalEquiBounded X := by
    rw [mem_orderIntervalEquiBounded_iff]
    intro a b
    obtain ⟨r, hr, hrabs⟩ :=
      (((isCollectivelyOrderToTopologyBounded_iff 𝒯).mp h𝒯 a b) U.coe_nhds).exists_pos
    let c : ℝ := max r 1
    have hc : 0 < c := zero_lt_one.trans_le (le_max_right r 1)
    have hsub : (⋃ T ∈ 𝒯, T '' Set.Icc a b) ⊆ c • (U : Set Y) :=
      hrabs c (by rw [Real.norm_of_nonneg hc.le]; exact le_max_left r 1)
    refine equiBoundedOn_iff_exists_le.mpr ⟨c, hc.le, ?_⟩
    rintro _ ⟨T, hT, rfl⟩ x hx
    have hTx_smul : T x ∈ c • (U : Set Y) := hsub (mem_biUnion hT (mem_image_of_mem T hx))
    have hinv_mem : c⁻¹ • T x ∈ (U : Set Y) := by
      rcases hTx_smul with ⟨y, hy, hyEq⟩
      rw [← hyEq, inv_smul_smul₀ hc.ne']
      exact hy
    rw [← gaugeSeminormFamily_ball U] at hinv_mem
    have hlt : p (c⁻¹ • T x) < 1 := by simpa [Seminorm.mem_ball_zero] using hinv_mem
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), inv_mul_lt_iff₀ hc,
      mul_one] at hlt
    exact hlt.le
  obtain ⟨C, hC0, hC⟩ := exists_le_mul_norm_of_mem_orderIntervalEquiBounded hclosed hgen h𝒮
  exact ⟨C, hC0, fun T hT x ↦ hC (p.comp T) ⟨T, hT, rfl⟩ x⟩

/-- Neighborhood form of locally convex equicontinuity: for any collectively order-to-topology
bounded family `𝒯 ⊆ X →ₗ[ℝ] Y` from an ordered Banach space `X` with a closed generating cone
into a locally convex topological vector space `Y`, every neighborhood `U ∈ 𝓝 (0 : Y)` contains
`T x` for all `T ∈ 𝒯` whenever `‖x‖ ≤ δ` for some `δ > 0`. -/
theorem forall_nhds_zero_exists_delta_of_isCollectivelyOrderToTopologyBounded
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {𝒯 : Set (X →ₗ[ℝ] Y)} (h𝒯 : IsCollectivelyOrderToTopologyBounded 𝒯) :
    ∀ U ∈ 𝓝 (0 : Y), ∃ δ : ℝ, 0 < δ ∧ ∀ T ∈ 𝒯, ∀ x : X, ‖x‖ ≤ δ → T x ∈ U := by
  intro U hU
  obtain ⟨W, ⟨hW0, hWopen, hWbal, hWconv⟩, hWU⟩ :=
    (nhds_hasBasis_absConvex_open ℝ Y).mem_iff.mp hU
  let W_set : AbsConvexOpenSets ℝ Y := ⟨W, hW0, hWopen, hWbal, hWconv⟩
  obtain ⟨C, hC0, hC⟩ :=
    exists_gauge_apply_le_mul_norm_of_isCollectivelyOrderToTopologyBounded hclosed hgen h𝒯 W_set
  refine ⟨(C + 1)⁻¹, by positivity, fun T hT x hx ↦ hWU ?_⟩
  have hp_lt : gaugeSeminormFamily ℝ Y W_set (T x) < 1 := by
    have h1 : gaugeSeminormFamily ℝ Y W_set (T x) ≤ C * (C + 1)⁻¹ :=
      (hC T hT x).trans (mul_le_mul_of_nonneg_left hx hC0)
    have h2 : C * (C + 1)⁻¹ < 1 := by
      rw [mul_inv_lt_iff₀ (by linarith), one_mul]
      linarith
    exact h1.trans_lt h2
  have hball : T x ∈ (gaugeSeminormFamily ℝ Y W_set).ball 0 1 := by
    simpa [Seminorm.mem_ball_zero] using hp_lt
  rwa [gaugeSeminormFamily_ball W_set] at hball

/-- Pointwise equicontinuity formulation in topological locally convex spaces without requiring
a separate `UniformSpace` instance: for every `x₀ : X` and `U ∈ 𝓝 (0 : Y)`, there exists
`δ > 0` such that `dist x x₀ < δ` implies `T x - T x₀ ∈ U` for all `T ∈ 𝒯`. -/
theorem forall_exists_delta_sub_mem_of_isCollectivelyOrderToTopologyBounded
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {𝒯 : Set (X →ₗ[ℝ] Y)} (h𝒯 : IsCollectivelyOrderToTopologyBounded 𝒯) :
    ∀ (x₀ : X), ∀ U ∈ 𝓝 (0 : Y),
      ∃ δ : ℝ, 0 < δ ∧ ∀ T ∈ 𝒯, ∀ x : X, dist x x₀ < δ → T x - T x₀ ∈ U := by
  intro x₀ U hU
  obtain ⟨δ, hδ, hmem⟩ :=
    forall_nhds_zero_exists_delta_of_isCollectivelyOrderToTopologyBounded hclosed hgen h𝒯 U hU
  refine ⟨δ, hδ, fun T hT x hx ↦ ?_⟩
  rw [← map_sub]
  exact hmem T hT (x - x₀) (by rw [dist_eq_norm] at hx; exact hx.le)

/-- Uniform equicontinuity on any real locally convex topological vector space `Y` equipped with
its canonical translation-invariant uniformity `IsTopologicalAddGroup.rightUniformSpace Y`. -/
theorem uniformEquicontinuous_rightUniformSpace_of_isCollectivelyOrderToTopologyBounded
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {𝒯 : Set (X →ₗ[ℝ] Y)} (h𝒯 : IsCollectivelyOrderToTopologyBounded 𝒯) :
    UniformEquicontinuous (uα := IsTopologicalAddGroup.rightUniformSpace Y)
      (fun T : 𝒯 ↦ (T : X → Y)) := by
  let _ : UniformSpace Y := IsTopologicalAddGroup.rightUniformSpace Y
  have _ : IsUniformAddGroup Y := isUniformAddGroup_of_addCommGroup
  refine ((with_gaugeSeminormFamily (𝕜 := ℝ)
    (E := Y)).uniformEquicontinuous_iff_exists_continuous_seminorm
    (fun T : 𝒯 ↦ T.1)).mpr fun U ↦ ?_
  obtain ⟨C, _, hC⟩ :=
    exists_gauge_apply_le_mul_norm_of_isCollectivelyOrderToTopologyBounded hclosed hgen h𝒯 U
  refine ⟨C.toNNReal • normSeminorm ℝ X,
    ((norm_withSeminorms ℝ X).continuous_seminorm 0).const_smul C.toNNReal, fun T x ↦ ?_⟩
  calc (gaugeSeminormFamily ℝ Y U).comp T.1 x
      = gaugeSeminormFamily ℝ Y U (T.1 x) := rfl
    _ ≤ C * ‖x‖ := hC T.1 T.2 x
    _ ≤ (C.toNNReal : ℝ) * ‖x‖ := mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C)
        (norm_nonneg x)
    _ = (C.toNNReal • normSeminorm ℝ X) x := by
        simp [NNReal.smul_def, coe_normSeminorm]

/-- Every collectively order-to-topology bounded family `𝒯 ⊆ X →ₗ[ℝ] Y` from an ordered real
Banach space `X` with a closed generating cone into a real locally convex topological vector space
`Y` is equicontinuous with respect to `IsTopologicalAddGroup.rightUniformSpace Y`. -/
theorem equicontinuous_rightUniformSpace_of_isCollectivelyOrderToTopologyBounded
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {𝒯 : Set (X →ₗ[ℝ] Y)} (h𝒯 : IsCollectivelyOrderToTopologyBounded 𝒯) :
    Equicontinuous (uα := IsTopologicalAddGroup.rightUniformSpace Y)
      (fun T : 𝒯 ↦ (T : X → Y)) := by
  let _ : UniformSpace Y := IsTopologicalAddGroup.rightUniformSpace Y
  exact (uniformEquicontinuous_rightUniformSpace_of_isCollectivelyOrderToTopologyBounded
    hclosed hgen h𝒯).equicontinuous

/-- Indexed-family TVS equicontinuity with respect to
`IsTopologicalAddGroup.rightUniformSpace Y`. -/
theorem equicontinuous_range_rightUniformSpace_of_isCollectivelyOrderToTopologyBounded {ι : Type*}
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    (T : ι → X →ₗ[ℝ] Y) (hT : IsCollectivelyOrderToTopologyBounded (Set.range T)) :
    Equicontinuous (uα := IsTopologicalAddGroup.rightUniformSpace Y) (fun i x ↦ T i x) := by
  let _ : UniformSpace Y := IsTopologicalAddGroup.rightUniformSpace Y
  exact (equicontinuous_rightUniformSpace_of_isCollectivelyOrderToTopologyBounded
    hclosed hgen hT).comp fun i ↦ ⟨T i, ⟨i, rfl⟩⟩

/-- Every individual operator in a collectively order-to-topology bounded family into a locally
convex topological vector space is continuous. -/
theorem continuous_of_mem_of_isCollectivelyOrderToTopologyBounded
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {𝒯 : Set (X →ₗ[ℝ] Y)} (h𝒯 : IsCollectivelyOrderToTopologyBounded 𝒯)
    {T : X →ₗ[ℝ] Y} (hT : T ∈ 𝒯) : Continuous T := by
  let _ : UniformSpace Y := IsTopologicalAddGroup.rightUniformSpace Y
  exact (equicontinuous_rightUniformSpace_of_isCollectivelyOrderToTopologyBounded
    hclosed hgen h𝒯).continuous ⟨T, hT⟩

/-- Uniform equicontinuity when `Y` carries a compatible `UniformSpace` and `IsUniformAddGroup`
structure. -/
theorem uniformEquicontinuous_of_isCollectivelyOrderToTopologyBounded
    [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y] [IsUniformAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {𝒯 : Set (X →ₗ[ℝ] Y)} (h𝒯 : IsCollectivelyOrderToTopologyBounded 𝒯) :
    UniformEquicontinuous (fun T : 𝒯 ↦ (T : X → Y)) := by
  have h := uniformEquicontinuous_rightUniformSpace_of_isCollectivelyOrderToTopologyBounded
    hclosed hgen h𝒯
  rwa [IsUniformAddGroup.rightUniformSpace_eq] at h

/-- Every collectively order-to-topology bounded family `𝒯 ⊆ X →ₗ[ℝ] Y` from an ordered real
Banach space `X` with a closed generating cone into a real locally convex space `Y` with a
compatible uniform additive group structure is equicontinuous. -/
theorem equicontinuous_of_isCollectivelyOrderToTopologyBounded
    [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y] [IsUniformAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {𝒯 : Set (X →ₗ[ℝ] Y)} (h𝒯 : IsCollectivelyOrderToTopologyBounded 𝒯) :
    Equicontinuous (fun T : 𝒯 ↦ (T : X → Y)) :=
  (uniformEquicontinuous_of_isCollectivelyOrderToTopologyBounded hclosed hgen h𝒯).equicontinuous

/-- Indexed-family version of locally convex equicontinuity for spaces carrying a compatible
uniform additive group structure. -/
theorem equicontinuous_range_of_isCollectivelyOrderToTopologyBounded {ι : Type*}
    [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y] [IsUniformAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    (T : ι → X →ₗ[ℝ] Y) (hT : IsCollectivelyOrderToTopologyBounded (Set.range T)) :
    Equicontinuous (fun i x ↦ T i x) :=
  (equicontinuous_of_isCollectivelyOrderToTopologyBounded hclosed hgen hT).comp
    fun i ↦ ⟨T i, ⟨i, rfl⟩⟩

end LocallyConvexTheorem

end Papers.arxiv_2507_18659

end
