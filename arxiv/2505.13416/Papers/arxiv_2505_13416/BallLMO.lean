module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Riabinin, Egor Shulgin, Kaja
   Gruntkowska, Peter Richtárik, "Gluon: Making Muon & Scion Great Again! (Bridging Theory and
   Practice of LMO-based Optimizers for LLMs)", arXiv:2505.13416 (v1),
   https://arxiv.org/abs/2505.13416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FrankWolfe.LineSearch
public import Papers.arxiv_2505_13416.LayerNorms

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Ball Linear Minimization Oracles, Boundary Attainment, and Measurable Selection

This module develops the Linear Minimization Oracle (LMO) subproblem over closed norm balls
`seminormBall N x t` for `Gluon` (`arXiv:2505.13416v1`):

1. **Unit-ball rescaling (`eq:b9f8dgfd`)**: equivalence between solving the ball LMO over
   `seminormBall N x t` and shifting/scaling a unit-ball LMO solution over `seminormBall N 0 1`.
2. **Fundamental LMO inner-product identity**: `⟪m, v - x⟫_ℝ = -t * dualNorm N m` for any ball
   LMO solution `v` (`arXiv:2505.13416v1`, eqs. 724–728, 985–988, 1145).
3. **Boundary attainment and strict-convex uniqueness (`sec:step_note`)**: every ball LMO
   solution for `m ≠ 0` lies on the sphere `N (v - x) = t`, and is unique when the unit ball is
   strictly convex.
4. **Canonical Borel-measurable unit-ball LMO (`canonicalUnitBallLMO`)**: minimum-Euclidean-norm
   optimal-face selector proved Borel-measurable as the pointwise limit of Tikhonov-regularized
   Lipschitz maps.

## Main declarations

* `Papers.arxiv_2505_13416.isLinearMinOracle_seminormBall_iff_unitBall`: unit-ball rescaling
  characterization (`eq:b9f8dgfd`).
* `Papers.arxiv_2505_13416.inner_sub_eq_neg_mul_dualNorm`: `⟪m, v - x⟫_ℝ = -t * dualNorm N m`.
* `Papers.arxiv_2505_13416.seminorm_sub_eq_of_isLinearMinOracle`: boundary attainment
  `N (v - x) = t` (`sec:step_note`).
* `Papers.arxiv_2505_13416.eq_of_isLinearMinOracle_strictConvex`: uniqueness under strict
  convexity (`sec:step_note`).
* `Papers.arxiv_2505_13416.canonicalUnitBallLMO`,
  `Papers.arxiv_2505_13416.measurable_canonicalUnitBallLMO`: Borel-measurable unit-ball LMO
  selector on finite-dimensional inner product spaces.

## Source correspondence

* `arxiv.tex` (`arXiv:2505.13416v1`):
  - Lines 103–108, 130–134, lines 604–608: ball LMO update rules.
  - Line 268: `isLinearMinOracle_seminormBall_iff_unitBall`.
  - Lines 570–579: `seminorm_sub_eq_of_isLinearMinOracle`,
    `eq_of_isLinearMinOracle_strictConvex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_13416

open Optimization Set Filter
open scoped InnerProductSpace Topology NNReal

section MinNormHelper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma existsUnique_minNorm_on_convex_compact {K : Set E} (hK_comp : IsCompact K)
    (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K) :
    ∃! u : E, u ∈ K ∧ ∀ z ∈ K, ‖u‖ ≤ ‖z‖ := by
  obtain ⟨u, hu_mem, hu_min⟩ := hK_comp.exists_isMinOn hK_ne continuous_norm.continuousOn
  refine ⟨u, ⟨hu_mem, fun z hz ↦ hu_min hz⟩, fun v ⟨hv_mem, hv_min⟩ ↦ ?_⟩
  have hnorm_eq : ‖v‖ = ‖u‖ := le_antisymm (hv_min u hu_mem) (hu_min hv_mem)
  have hmid_mem : (2⁻¹ : ℝ) • v + (2⁻¹ : ℝ) • u ∈ K :=
    hK_conv hv_mem hu_mem (by norm_num) (by norm_num) (by norm_num)
  have hmid_ge : ‖u‖ ≤ ‖(2⁻¹ : ℝ) • v + (2⁻¹ : ℝ) • u‖ := hu_min hmid_mem
  have hpara : ‖v + u‖ ^ 2 + ‖v - u‖ ^ 2 = 2 * (‖v‖ ^ 2 + ‖u‖ ^ 2) :=
    parallelogram_law_with_norm ℝ v u
  have hsum_ge : 2 * ‖u‖ ≤ ‖v + u‖ := by
    have : (2⁻¹ : ℝ) • v + (2⁻¹ : ℝ) • u = (2⁻¹ : ℝ) • (v + u) := (smul_add _ _ _).symm
    rw [this, norm_smul, Real.norm_of_nonneg (by norm_num)] at hmid_ge
    linarith
  have hsq_ge : 4 * ‖u‖ ^ 2 ≤ ‖v + u‖ ^ 2 := by
    nlinarith [norm_nonneg u, norm_nonneg (v + u)]
  have hdiff_zero : ‖v - u‖ ^ 2 ≤ 0 := by
    rw [hnorm_eq] at hpara
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hdiff_zero (sq_nonneg _))))

end MinNormHelper

section BallLMO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Existence of a Linear Minimization Oracle solution over `seminormBall N x t` for `0 ≤ t`. -/
theorem exists_isLinearMinOracle_seminormBall {N : Seminorm ℝ E} (hN : N.IsDefinite)
    (x m : E) {t : ℝ} (ht : 0 ≤ t) :
    ∃ v, IsLinearMinOracle (seminormBall N x t) m v :=
  Optimization.exists_isLinearMinOracle_of_isCompact (isCompact_seminormBall hN x t)
    ⟨x, center_mem_seminormBall N x ht⟩ m

omit [FiniteDimensional ℝ E] in
/-- If `u` is a unit-ball LMO for `m`, then `x + t • u` is a radius-`t` ball LMO centered at `x`
for any `0 ≤ t` (`arXiv:2505.13416v1`, eq. `eq:b9f8dgfd`). -/
theorem isLinearMinOracle_seminormBall_of_unitBall {N : Seminorm ℝ E} (hN : N.IsDefinite)
    {x m u : E} {t : ℝ} (ht : 0 ≤ t) (hu : IsLinearMinOracle (seminormBall N 0 1) m u) :
    IsLinearMinOracle (seminormBall N x t) m (x + t • u) := by
  rw [isLinearMinOracle_iff] at hu ⊢
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [mem_seminormBall_iff, add_sub_cancel_left, map_smul_eq_mul, Real.norm_eq_abs,
      abs_of_nonneg ht]
    exact mul_le_of_le_one_right ht (mem_seminormBall_zero_iff.mp hu.1)
  · by_cases ht0 : t = 0
    · subst ht0
      rw [zero_smul, add_zero]
      have hzx0 : N (z - x) = 0 := le_antisymm (mem_seminormBall_iff.mp hz) (apply_nonneg N _)
      rw [sub_eq_zero.mp (hN.eq_zero_iff.mp hzx0)]
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hmem : t⁻¹ • (z - x) ∈ seminormBall N 0 1 := by
        rw [mem_seminormBall_zero_iff, map_smul_eq_mul, Real.norm_eq_abs, abs_inv,
          abs_of_pos htpos]
        exact (inv_mul_le_iff₀ htpos).mpr (by simpa using mem_seminormBall_iff.mp hz)
      have hle := hu.2 (t⁻¹ • (z - x)) hmem
      rw [inner_smul_right] at hle
      have hmul := mul_le_mul_of_nonneg_left hle ht
      have hcancel : t * (t⁻¹ * ⟪m, z - x⟫_ℝ) = ⟪m, z - x⟫_ℝ := by field_simp
      rw [hcancel, inner_sub_right] at hmul
      rw [inner_add_right, inner_smul_right]
      linarith

omit [FiniteDimensional ℝ E] in
/-- Exact rescaling equivalence (`eq:b9f8dgfd`): for `0 < t`, `v` solves the ball LMO over
`seminormBall N x t` iff `t⁻¹ • (v - x)` solves the unit-ball LMO over `seminormBall N 0 1`. -/
theorem isLinearMinOracle_seminormBall_iff_unitBall {N : Seminorm ℝ E} (hN : N.IsDefinite)
    {x m v : E} {t : ℝ} (ht : 0 < t) :
    IsLinearMinOracle (seminormBall N x t) m v ↔
      IsLinearMinOracle (seminormBall N 0 1) m (t⁻¹ • (v - x)) := by
  constructor
  · intro hv
    rw [isLinearMinOracle_iff] at hv ⊢
    refine ⟨?_, fun u hu ↦ ?_⟩
    · rw [mem_seminormBall_zero_iff, map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos ht]
      exact (inv_mul_le_iff₀ ht).mpr (by simpa using mem_seminormBall_iff.mp hv.1)
    · have hmem : x + t • u ∈ seminormBall N x t := by
        rw [mem_seminormBall_iff, add_sub_cancel_left, map_smul_eq_mul, Real.norm_eq_abs,
          abs_of_pos ht]
        exact mul_le_of_le_one_right ht.le (mem_seminormBall_zero_iff.mp hu)
      have hle := hv.2 (x + t • u) hmem
      rw [inner_add_right, inner_smul_right] at hle
      rw [inner_smul_right, inner_sub_right]
      exact (inv_mul_le_iff₀ ht).mpr (by linarith)
  · intro hu
    have hv : x + t • (t⁻¹ • (v - x)) = v := by
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel]
    have h := isLinearMinOracle_seminormBall_of_unitBall hN (x := x) ht.le hu
    rwa [hv] at h

/-- Fundamental LMO inner-product identity (`arXiv:2505.13416v1`, eqs. 724–728, 985–988,
1145): for any LMO output `v` over `seminormBall N x t` with `0 ≤ t`,
`⟪m, v - x⟫_ℝ = -t * dualNorm N m`. -/
theorem inner_sub_eq_neg_mul_dualNorm {N : Seminorm ℝ E} (hN : N.IsDefinite)
    {x m v : E} {t : ℝ} (ht : 0 ≤ t) (hv : IsLinearMinOracle (seminormBall N x t) m v) :
    ⟪m, v - x⟫_ℝ = -t * dualNorm N m := by
  rw [isLinearMinOracle_iff] at hv
  apply le_antisymm
  · obtain ⟨u, hu, hum⟩ := exists_mem_unitBall_inner_eq_neg_dualNorm hN m
    have hmem : x + t • u ∈ seminormBall N x t := by
      rw [mem_seminormBall_iff, add_sub_cancel_left, map_smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg ht]
      exact mul_le_of_le_one_right ht (mem_seminormBall_zero_iff.mp hu)
    have hle := hv.2 (x + t • u) hmem
    rw [inner_add_right, inner_smul_right, hum] at hle
    rw [inner_sub_right]
    linarith
  · have hcs := inner_le_dualNorm_mul hN (-m) (v - x)
    rw [inner_neg_left, dualNorm_neg] at hcs
    have hmul : dualNorm N m * N (v - x) ≤ dualNorm N m * t :=
      mul_le_mul_of_nonneg_left (mem_seminormBall_iff.mp hv.1) (dualNorm_nonneg N hN m)
    linarith

/-- Characterization of unit-ball LMO solutions: `u` solves the unit-ball LMO for `m` iff
`N u ≤ 1` and `⟪m, u⟫_ℝ = -dualNorm N m`. -/
theorem isLinearMinOracle_unitBall_iff {N : Seminorm ℝ E} (hN : N.IsDefinite) {m u : E} :
    IsLinearMinOracle (seminormBall N 0 1) m u ↔ N u ≤ 1 ∧ ⟪m, u⟫_ℝ = -dualNorm N m := by
  constructor
  · intro hu
    refine ⟨mem_seminormBall_zero_iff.mp hu.mem, ?_⟩
    simpa using inner_sub_eq_neg_mul_dualNorm hN (x := 0) (t := 1) zero_le_one hu
  · rintro ⟨hu_norm, hu_inner⟩
    rw [isLinearMinOracle_iff]
    refine ⟨mem_seminormBall_zero_iff.mpr hu_norm, fun z hz ↦ ?_⟩
    rw [hu_inner]
    have hle := inner_le_dualNorm_of_mem_unitBall hN (-m) hz
    rw [inner_neg_left, dualNorm_neg] at hle
    linarith

/-- **Boundary property of ball LMOs** (`arXiv:2505.13416v1`, Section B.1 `sec:step_note`):
whenever `m ≠ 0` and `0 ≤ t`, every solution `v` of the LMO over `seminormBall N x t` lies on
the boundary `N (v - x) = t`. -/
theorem seminorm_sub_eq_of_isLinearMinOracle {N : Seminorm ℝ E} (hN : N.IsDefinite)
    {x m v : E} {t : ℝ} (ht : 0 ≤ t) (hm : m ≠ 0)
    (hv : IsLinearMinOracle (seminormBall N x t) m v) :
    N (v - x) = t := by
  have hle : N (v - x) ≤ t := mem_seminormBall_iff.mp hv.mem
  have hinner : ⟪m, v - x⟫_ℝ = -t * dualNorm N m := inner_sub_eq_neg_mul_dualNorm hN ht hv
  have hpos : 0 < dualNorm N m := dualNorm_pos_of_ne_zero hN hm
  have hcs : t * dualNorm N m ≤ dualNorm N m * N (v - x) := by
    have h := inner_le_dualNorm_mul hN (-m) (v - x)
    rw [inner_neg_left, dualNorm_neg, hinner] at h
    linarith
  have hge : t ≤ N (v - x) := le_of_mul_le_mul_left (by linarith) hpos
  exact le_antisymm hle hge

/-- **Uniqueness of ball LMOs under strict convexity** (`arXiv:2505.13416v1`, Section B.1
`sec:step_note`): if `StrictConvex ℝ (seminormBall N 0 1)` holds, `m ≠ 0`, and `0 ≤ t`, then the
LMO over `seminormBall N x t` has a unique solution. -/
theorem eq_of_isLinearMinOracle_strictConvex {N : Seminorm ℝ E} (hN : N.IsDefinite)
    (hstrict : StrictConvex ℝ (seminormBall N 0 1)) {x m v₁ v₂ : E} {t : ℝ}
    (ht : 0 ≤ t) (hm : m ≠ 0)
    (hv₁ : IsLinearMinOracle (seminormBall N x t) m v₁)
    (hv₂ : IsLinearMinOracle (seminormBall N x t) m v₂) :
    v₁ = v₂ := by
  by_cases ht0 : t = 0
  · subst ht0
    have h1 : v₁ = x := sub_eq_zero.mp (hN.eq_zero_iff.mp
      (le_antisymm (mem_seminormBall_iff.mp hv₁.mem) (apply_nonneg N _)))
    have h2 : v₂ = x := sub_eq_zero.mp (hN.eq_zero_iff.mp
      (le_antisymm (mem_seminormBall_iff.mp hv₂.mem) (apply_nonneg N _)))
    exact h1.trans h2.symm
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    set u₁ := t⁻¹ • (v₁ - x)
    set u₂ := t⁻¹ • (v₂ - x)
    have hu₁ : IsLinearMinOracle (seminormBall N 0 1) m u₁ :=
      (isLinearMinOracle_seminormBall_iff_unitBall hN htpos).mp hv₁
    have hu₂ : IsLinearMinOracle (seminormBall N 0 1) m u₂ :=
      (isLinearMinOracle_seminormBall_iff_unitBall hN htpos).mp hv₂
    by_contra hne
    have hune : u₁ ≠ u₂ := fun hu ↦ hne (by
      have := congrArg (fun u ↦ x + t • u) hu
      simpa [u₁, u₂, smul_smul, mul_inv_cancel₀ htpos.ne'] using this)
    have hint : (2⁻¹ : ℝ) • u₁ + (2⁻¹ : ℝ) • u₂ ∈ interior (seminormBall N 0 1) :=
      hstrict hu₁.mem hu₂.mem hune (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨r, hrpos, hrsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    have hmid_lmo : IsLinearMinOracle (seminormBall N 0 1) m
        ((2⁻¹ : ℝ) • u₁ + (2⁻¹ : ℝ) • u₂) := by
      rw [isLinearMinOracle_unitBall_iff hN]
      have h1 := (isLinearMinOracle_unitBall_iff hN).mp hu₁
      have h2 := (isLinearMinOracle_unitBall_iff hN).mp hu₂
      refine ⟨mem_seminormBall_zero_iff.mp (interior_subset hint), ?_⟩
      rw [inner_add_right, inner_smul_right (x := m) (y := u₁),
        inner_smul_right (x := m) (y := u₂), h1.2, h2.2]
      ring
    have hnorm_one : N ((2⁻¹ : ℝ) • u₁ + (2⁻¹ : ℝ) • u₂) = 1 := by
      simpa using seminorm_sub_eq_of_isLinearMinOracle hN (x := 0) (t := 1) zero_le_one hm hmid_lmo
    set w := (2⁻¹ : ℝ) • u₁ + (2⁻¹ : ℝ) • u₂
    have hw_ne : w ≠ 0 := fun hw0 ↦ by rw [hw0, map_zero] at hnorm_one; norm_num at hnorm_one
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    set δ := r / (2 * ‖w‖)
    have hδ_pos : 0 < δ := div_pos hrpos (by positivity)
    have hball : (1 + δ) • w ∈ Metric.ball w r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : (1 + δ) • w - w = δ • w := by rw [add_smul, one_smul, add_sub_cancel_left]
      rw [hsub, norm_smul, Real.norm_of_nonneg hδ_pos.le]
      have : δ * ‖w‖ = r / 2 := by dsimp [δ]; field_simp
      linarith
    have hNle : N ((1 + δ) • w) ≤ 1 := mem_seminormBall_zero_iff.mp (hrsub hball)
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by linarith), hnorm_one, mul_one] at hNle
    linarith

/-! ### Canonical Borel-Measurable Unit-Ball LMO Selector -/

private def unitBallOptimalFace (N : Seminorm ℝ E) (m : E) : Set E :=
  {z : E | N z ≤ 1 ∧ ⟪m, z⟫_ℝ ≤ -dualNorm N m}

omit [FiniteDimensional ℝ E] in
private lemma convex_unitBallOptimalFace (N : Seminorm ℝ E) (m : E) :
    Convex ℝ (unitBallOptimalFace N m) := by
  intro u hu v hv a b ha hb hab
  refine ⟨?_, ?_⟩
  · exact mem_seminormBall_zero_iff.mp
      (convex_seminormBall N 0 1 (mem_seminormBall_zero_iff.mpr hu.1)
        (mem_seminormBall_zero_iff.mpr hv.1) ha hb hab)
  · rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc
      a * ⟪m, u⟫_ℝ + b * ⟪m, v⟫_ℝ ≤ a * (-dualNorm N m) + b * (-dualNorm N m) :=
        add_le_add (mul_le_mul_of_nonneg_left hu.2 ha) (mul_le_mul_of_nonneg_left hv.2 hb)
      _ = -(a + b) * dualNorm N m := by ring
      _ = -dualNorm N m := by rw [hab]; ring

private lemma isCompact_unitBallOptimalFace {N : Seminorm ℝ E} (hN : N.IsDefinite) (m : E) :
    IsCompact (unitBallOptimalFace N m) := by
  refine IsCompact.of_isClosed_subset (isCompact_seminormBall hN 0 1) ?_
    (fun z hz ↦ mem_seminormBall_zero_iff.mpr hz.1)
  exact IsClosed.inter (isClosed_le (continuous_of_isDefinite hN) continuous_const)
    (isClosed_le (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id) continuous_const)

private lemma nonempty_unitBallOptimalFace {N : Seminorm ℝ E} (hN : N.IsDefinite) (m : E) :
    (unitBallOptimalFace N m).Nonempty := by
  obtain ⟨u, hu, hum⟩ := exists_mem_unitBall_inner_eq_neg_dualNorm hN m
  exact ⟨u, mem_seminormBall_zero_iff.mp hu, hum.le⟩

private noncomputable def regUnitBallLMO (N : Seminorm ℝ E) (hN : N.IsDefinite)
    (n : ℕ) (m : E) : E :=
  Classical.choose
    ((isCompact_seminormBall hN 0 1).exists_isMinOn
      ⟨0, center_mem_seminormBall N 0 zero_le_one⟩
      ((Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).add
        (continuous_const.mul (continuous_norm.pow 2))).continuousOn
      (f := fun z : E ↦ ⟪m, z⟫_ℝ + ((n : ℝ) + 1)⁻¹ * ‖z‖ ^ 2))

private lemma regUnitBallLMO_spec {N : Seminorm ℝ E} (hN : N.IsDefinite) (n : ℕ) (m : E) :
    regUnitBallLMO N hN n m ∈ seminormBall N 0 1 ∧
      ∀ z ∈ seminormBall N 0 1,
        ⟪m, regUnitBallLMO N hN n m⟫_ℝ + ((n : ℝ) + 1)⁻¹ * ‖regUnitBallLMO N hN n m‖ ^ 2 ≤
          ⟪m, z⟫_ℝ + ((n : ℝ) + 1)⁻¹ * ‖z‖ ^ 2 :=
  Classical.choose_spec
    ((isCompact_seminormBall hN 0 1).exists_isMinOn
      ⟨0, center_mem_seminormBall N 0 zero_le_one⟩
      ((Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).add
        (continuous_const.mul (continuous_norm.pow 2))).continuousOn
      (f := fun z : E ↦ ⟪m, z⟫_ℝ + ((n : ℝ) + 1)⁻¹ * ‖z‖ ^ 2))

private lemma continuous_regUnitBallLMO {N : Seminorm ℝ E} (hN : N.IsDefinite) (n : ℕ) :
    Continuous (regUnitBallLMO N hN n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine (LipschitzWith.of_dist_le_mul (K := ((n : ℝ) + 1).toNNReal) fun m₁ m₂ ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hn_pos.le]
  set u₁ := regUnitBallLMO N hN n m₁
  set u₂ := regUnitBallLMO N hN n m₂
  have h1 := regUnitBallLMO_spec hN n m₁
  have h2 := regUnitBallLMO_spec hN n m₂
  set w := (2⁻¹ : ℝ) • (u₁ + u₂)
  have hw_mem : w ∈ seminormBall N 0 1 := by
    have : w = (2⁻¹ : ℝ) • u₁ + (2⁻¹ : ℝ) • u₂ := smul_add _ _ _
    rw [this]
    exact convex_seminormBall N 0 1 h1.1 h2.1 (by norm_num) (by norm_num) (by norm_num)
  have opt1 : ⟪m₁, u₁⟫_ℝ + ((n : ℝ) + 1)⁻¹ * ‖u₁‖ ^ 2 ≤ ⟪m₁, w⟫_ℝ + ((n : ℝ) + 1)⁻¹ * ‖w‖ ^ 2 :=
    h1.2 w hw_mem
  have opt2 : ⟪m₂, u₂⟫_ℝ + ((n : ℝ) + 1)⁻¹ * ‖u₂‖ ^ 2 ≤ ⟪m₂, w⟫_ℝ + ((n : ℝ) + 1)⁻¹ * ‖w‖ ^ 2 :=
    h2.2 w hw_mem
  have hw_sq : ‖w‖ ^ 2 = (4⁻¹ : ℝ) * ‖u₁ + u₂‖ ^ 2 := by
    dsimp [w]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  have hpara : ‖u₁ + u₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2 = 2 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) :=
    parallelogram_law_with_norm ℝ u₁ u₂
  have hinner_diff :
      ⟪m₁, u₁⟫_ℝ + ⟪m₂, u₂⟫_ℝ - (⟪m₁, w⟫_ℝ + ⟪m₂, w⟫_ℝ) =
        (2⁻¹ : ℝ) * ⟪m₁ - m₂, u₁ - u₂⟫_ℝ := by
    dsimp [w]
    rw [inner_smul_right, inner_smul_right, inner_add_right, inner_add_right,
      inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  have hquad_diff :
      ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 - 2 * ‖w‖ ^ 2 = (2⁻¹ : ℝ) * ‖u₁ - u₂‖ ^ 2 := by
    rw [hw_sq]
    linarith
  have hcomb :
      ((n : ℝ) + 1)⁻¹ * ((2⁻¹ : ℝ) * ‖u₁ - u₂‖ ^ 2) ≤
        (2⁻¹ : ℝ) * ⟪m₂ - m₁, u₁ - u₂⟫_ℝ := by
    have hsum := add_le_add opt1 opt2
    have hneg : ⟪m₂ - m₁, u₁ - u₂⟫_ℝ = -⟪m₁ - m₂, u₁ - u₂⟫_ℝ := by
      rw [← neg_sub m₁ m₂, inner_neg_left]
    have hq : ((n : ℝ) + 1)⁻¹ * ‖u₁‖ ^ 2 + ((n : ℝ) + 1)⁻¹ * ‖u₂‖ ^ 2 -
        2 * (((n : ℝ) + 1)⁻¹ * ‖w‖ ^ 2) =
        ((n : ℝ) + 1)⁻¹ * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 - 2 * ‖w‖ ^ 2) := by ring
    rw [hquad_diff] at hq
    linarith
  have hcs : ⟪m₂ - m₁, u₁ - u₂⟫_ℝ ≤ ‖m₁ - m₂‖ * ‖u₁ - u₂‖ := by
    simpa [norm_sub_rev] using real_inner_le_norm (m₂ - m₁) (u₁ - u₂)
  have hsq_le : ‖u₁ - u₂‖ ^ 2 ≤ ((n : ℝ) + 1) * ‖m₁ - m₂‖ * ‖u₁ - u₂‖ := by
    have h2 : ((n : ℝ) + 1)⁻¹ * ‖u₁ - u₂‖ ^ 2 ≤ ‖m₁ - m₂‖ * ‖u₁ - u₂‖ := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hn_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, ← mul_assoc] at h3
    exact h3
  by_cases h0 : ‖u₁ - u₂‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖u₁ - u₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    exact le_of_mul_le_mul_right (by linarith [sq ‖u₁ - u₂‖]) hpos

/-- Canonical unit-ball Linear Minimization Oracle selector choosing the unique minimum-Euclidean-
norm element of `{z : E | N z ≤ 1 ∧ ⟪m, z⟫_ℝ = -dualNorm N m}`. -/
noncomputable def canonicalUnitBallLMO (N : Seminorm ℝ E) (hN : N.IsDefinite) (m : E) : E :=
  Classical.choose (existsUnique_minNorm_on_convex_compact
    (isCompact_unitBallOptimalFace hN m) (nonempty_unitBallOptimalFace hN m)
    (convex_unitBallOptimalFace N m))

theorem canonicalUnitBallLMO_isLinearMinOracle {N : Seminorm ℝ E} (hN : N.IsDefinite) (m : E) :
    IsLinearMinOracle (seminormBall N 0 1) m (canonicalUnitBallLMO N hN m) := by
  have hspec : canonicalUnitBallLMO N hN m ∈ unitBallOptimalFace N m :=
    (Classical.choose_spec (existsUnique_minNorm_on_convex_compact
      (isCompact_unitBallOptimalFace hN m) (nonempty_unitBallOptimalFace hN m)
      (convex_unitBallOptimalFace N m))).1.1
  rw [isLinearMinOracle_unitBall_iff hN]
  refine ⟨hspec.1, le_antisymm hspec.2 ?_⟩
  have h := inner_le_dualNorm_of_mem_unitBall hN (-m) (mem_seminormBall_zero_iff.mpr hspec.1)
  rw [inner_neg_left, dualNorm_neg] at h
  linarith

/-- `canonicalUnitBallLMO N hN` is Borel-measurable on finite-dimensional `E` (as the pointwise
limit of Tikhonov-regularized continuous minimizers). -/
theorem measurable_canonicalUnitBallLMO [MeasurableSpace E] [BorelSpace E]
    {N : Seminorm ℝ E} (hN : N.IsDefinite) :
    Measurable (canonicalUnitBallLMO N hN) := by
  refine measurable_of_tendsto_metrizable
    (fun n ↦ (continuous_regUnitBallLMO hN n).measurable) ?_
  rw [tendsto_pi_nhds]
  intro m
  set uStar := canonicalUnitBallLMO N hN m
  have hu_full := Classical.choose_spec (existsUnique_minNorm_on_convex_compact
    (isCompact_unitBallOptimalFace hN m) (nonempty_unitBallOptimalFace hN m)
    (convex_unitBallOptimalFace N m))
  have hu_face : uStar ∈ unitBallOptimalFace N m := hu_full.1.1
  have hu_unique := hu_full.2
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hsubseq⟩ := hnot
  choose φ hφ_ge hφ_dist using fun k : ℕ ↦ hsubseq k
  have hmem_ball : ∀ k : ℕ, regUnitBallLMO N hN (φ k) m ∈ seminormBall N 0 1 :=
    fun k ↦ (regUnitBallLMO_spec hN (φ k) m).1
  obtain ⟨w, hw_ball, ψ, hψ_mono, hψ_tendsto⟩ :=
    (isCompact_seminormBall hN 0 1).tendsto_subseq hmem_ball
  have hnorm_le : ∀ k : ℕ, ‖regUnitBallLMO N hN (φ k) m‖ ≤ ‖uStar‖ := by
    intro k
    have hn_pos : (0 : ℝ) < (φ k : ℝ) + 1 := by positivity
    have hopt := (regUnitBallLMO_spec hN (φ k) m).2 uStar
      (mem_seminormBall_zero_iff.mpr hu_face.1)
    have hlow : -dualNorm N m ≤ ⟪m, regUnitBallLMO N hN (φ k) m⟫_ℝ := by
      have h := inner_le_dualNorm_of_mem_unitBall hN (-m) (hmem_ball k)
      rw [inner_neg_left, dualNorm_neg] at h
      linarith
    have hsq : ((φ k : ℝ) + 1)⁻¹ * ‖regUnitBallLMO N hN (φ k) m‖ ^ 2 ≤
        ((φ k : ℝ) + 1)⁻¹ * ‖uStar‖ ^ 2 := by
      linarith [hu_face.2]
    have hsq2 : ‖regUnitBallLMO N hN (φ k) m‖ ^ 2 ≤ ‖uStar‖ ^ 2 :=
      le_of_mul_le_mul_left hsq (inv_pos.mpr hn_pos)
    nlinarith [norm_nonneg (regUnitBallLMO N hN (φ k) m), norm_nonneg uStar]
  have hw_norm : ‖w‖ ≤ ‖uStar‖ :=
    le_of_tendsto (continuous_norm.tendsto w |>.comp hψ_tendsto)
      (Eventually.of_forall fun k ↦ hnorm_le (ψ k))
  have hw_inner : ⟪m, w⟫_ℝ ≤ -dualNorm N m := by
    have hgap : ∀ k : ℕ,
        ⟪m, regUnitBallLMO N hN (φ (ψ k)) m⟫_ℝ ≤
          -dualNorm N m + (((φ (ψ k) : ℝ) + 1)⁻¹ * ‖uStar‖ ^ 2) := by
      intro k
      have hopt := (regUnitBallLMO_spec hN (φ (ψ k)) m).2 uStar
        (mem_seminormBall_zero_iff.mpr hu_face.1)
      have hnn : 0 ≤ ((φ (ψ k) : ℝ) + 1)⁻¹ * ‖regUnitBallLMO N hN (φ (ψ k)) m‖ ^ 2 := by
        positivity
      linarith [hu_face.2]
    have htend_rhs :
        Tendsto (fun k : ℕ ↦ -dualNorm N m + (((φ (ψ k) : ℝ) + 1)⁻¹ * ‖uStar‖ ^ 2))
          atTop (𝓝 (-dualNorm N m + 0)) := by
      refine tendsto_const_nhds.add ?_
      have h_id : Tendsto (fun k : ℕ ↦ φ (ψ k)) atTop atTop :=
        tendsto_atTop_mono (fun k ↦ hφ_ge (ψ k)) hψ_mono.tendsto_atTop
      have h_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (h_inv.comp h_id).mul_const (‖uStar‖ ^ 2)
    have htend_lhs :
        Tendsto (fun k : ℕ ↦ ⟪m, regUnitBallLMO N hN (φ (ψ k)) m⟫_ℝ) atTop (𝓝 ⟪m, w⟫_ℝ) :=
      ((Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).tendsto w).comp hψ_tendsto
    simpa using le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall hgap)
  have hw_face : w ∈ unitBallOptimalFace N m :=
    ⟨mem_seminormBall_zero_iff.mp hw_ball, hw_inner⟩
  have hw_eq : w = uStar := hu_unique w ⟨hw_face, fun z hz ↦ hw_norm.trans (hu_full.1.2 z hz)⟩
  rw [hw_eq] at hψ_tendsto
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hψ_tendsto) ε hε
  exact lt_irrefl ε ((hφ_dist (ψ K)).trans_lt (hK K le_rfl))

end BallLMO

end Papers.arxiv_2505_13416
