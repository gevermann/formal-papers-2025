/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatih Selim Aktas, Christian Kroer,
   "Strongly Convex Maximization via the Frank-Wolfe Algorithm with the Kurdyka-Łojasiewicz
   Inequality", arXiv:2505.00221, https://arxiv.org/abs/2505.00221. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00221.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Strong
import TauCeti.Analysis.Convex.Strong

/-!
# Finite Convergence to a Strict Local Maximum over Polytopes (Appendix A)

This module formalizes Appendix A of Aktaş and Kroer
(`arXiv:2505.00221`):

1. **First-order sufficient condition for strict local maximality over polytopes
   (Proposition A.1)**:
   `strictLocalMaxOn_of_isStrictlyStationaryOn_polytope` establishes both the quantitative linear
   sharpness bound `g y ≤ g xStar - β * ‖y - xStar‖` on a neighborhood of `xStar` in
   `convexHull ℝ (V : Set E)` and topological strict local maximality
   `∀ᶠ y in 𝓝[convexHull ℝ (V : Set E)] xStar, y ≠ xStar → g y < g xStar`.
2. **Second-order improvement remark (`\eqref{eq:strict_stationary}`)**:
   `strictly_better_of_not_strictlyStationary_of_strongConvexOn` proves that for an `m`-strongly
   convex objective (`m > 0`), any feasible point `y ≠ xStar` with
   `0 ≤ ⟪gradient g xStar, y - xStar⟫_ℝ` strictly improves the objective (`g xStar < g y`).
3. **Augmented GFW over polytopes and finite convergence to a strict local maximum**:
   `IsAugmentedPolytopeGFWSequence`, `exists_isAugmentedPolytopeGFWSequence`, and
   `augmented_gfw_polytope_finite_convergence` prove that when alternative optimal extreme points
   are preferred in the linear maximization oracle, GFW terminates in at most `V.card` steps at a
   strictly stationary vertex that is a strict local maximum of `g` on `convexHull ℝ (V : Set E)`.

## Main declarations

- `Papers.arxiv_2505_00221.strictLocalMaxOn_of_isStrictlyStationaryOn_polytope`,
- `Papers.arxiv_2505_00221.strictly_better_of_not_strictlyStationary_of_strongConvexOn`,
- `Papers.arxiv_2505_00221.IsAugmentedPolytopeGFWSequence`,
- `Papers.arxiv_2505_00221.exists_isAugmentedPolytopeGFWSequence`,
- `Papers.arxiv_2505_00221.augmented_gfw_polytope_finite_convergence`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.00221`, Appendix A):
- Proposition A.1 (`\label{prop:polyhedra_local_min}`, `\eqref{eq:strict_stationary}`):
  `strictLocalMaxOn_of_isStrictlyStationaryOn_polytope`.
- Remark following Proposition A.1 on strict improvement when `\eqref{eq:strict_stationary}` fails:
  `strictly_better_of_not_strictlyStationary_of_strongConvexOn`.
- Augmented GFW finite convergence to a strict local maximum over a polytope:
  `IsAugmentedPolytopeGFWSequence`, `exists_isAugmentedPolytopeGFWSequence`,
  `augmented_gfw_polytope_finite_convergence`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2505_00221

section PolytopeStrictLocalMax

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Proposition A.1 (`prop:polyhedra_local_min`, `\eqref{eq:strict_stationary}`)**:
let `g : E → ℝ` be differentiable at `xStar`, and let `V : Finset E` generate a polytope
`X = convexHull ℝ (V : Set E)`. If `xStar` is strictly stationary on `X`, i.e.,
`⟪gradient g xStar, y - xStar⟫_ℝ < 0` for every `y ∈ X` with `y ≠ xStar`, then:
1. there exist `r > 0` and `β > 0` such that `g y ≤ g xStar - β * ‖y - xStar‖` for all `y ∈ X`
   with `‖y - xStar‖ < r`; and
2. `xStar` is a strict local maximum of `g` on `X`:
   `∀ᶠ y in 𝓝[X] xStar, y ≠ xStar → g y < g xStar`. -/
theorem strictLocalMaxOn_of_isStrictlyStationaryOn_polytope
    {g : E → ℝ} {V : Finset E} {xStar : E}
    (hg_diff : DifferentiableAt ℝ g xStar)
    (hstrict : IsStrictlyStationaryOn g (convexHull ℝ (V : Set E)) xStar) :
    (∃ r > (0 : ℝ), ∃ β > (0 : ℝ),
      ∀ y ∈ convexHull ℝ (V : Set E), ‖y - xStar‖ < r → g y ≤ g xStar - β * ‖y - xStar‖) ∧
    (∀ᶠ y in 𝓝[convexHull ℝ (V : Set E)] xStar, y ≠ xStar → g y < g xStar) := by
  classical
  let V' : Finset E := V.erase xStar
  have hquant : ∃ r > (0 : ℝ), ∃ β > (0 : ℝ),
      ∀ y ∈ convexHull ℝ (V : Set E), ‖y - xStar‖ < r → g y ≤ g xStar - β * ‖y - xStar‖ := by
    by_cases hV' : V'.Nonempty
    · let μ : ℝ := V'.sup' hV' fun v ↦ ⟪gradient g xStar, v - xStar⟫_ℝ
      have hμ_neg : μ < 0 := by
        refine (Finset.sup'_lt_iff hV').2 fun v hv ↦ ?_
        rcases Finset.mem_erase.1 hv with ⟨hne, hvV⟩
        exact hstrict.2 v (subset_convexHull ℝ (V : Set E) hvV) hne
      let D : ℝ := (V'.sup' hV' fun v ↦ ‖v - xStar‖) + 1
      have hD_pos : 0 < D := by
        have hnonneg : 0 ≤ V'.sup' hV' fun v ↦ ‖v - xStar‖ := by
          obtain ⟨v₀, hv₀⟩ := hV'
          exact le_trans (norm_nonneg _) (Finset.le_sup' (fun v ↦ ‖v - xStar‖) hv₀)
        linarith
      let β : ℝ := (-μ) / (2 * D)
      have hβ_pos : 0 < β := div_pos (neg_pos.2 hμ_neg) (by positivity)
      have hgrad : HasGradientAt g (gradient g xStar) xStar := hg_diff.hasGradientAt
      have hlittle : (fun y ↦ g y - g xStar - ⟪gradient g xStar, y - xStar⟫_ℝ) =o[𝓝 xStar]
          (fun y ↦ y - xStar) := by
        simpa [HasGradientAt, InnerProductSpace.toDual_apply_apply] using
          hgrad.hasFDerivAt.isLittleO
      have hev : ∀ᶠ y in 𝓝 xStar,
          ‖g y - g xStar - ⟪gradient g xStar, y - xStar⟫_ℝ‖ ≤ β * ‖y - xStar‖ :=
        hlittle.def hβ_pos
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.1 hev
      refine ⟨r, hr_pos, β, hβ_pos, fun y hy hdist ↦ ?_⟩
      obtain ⟨w, hw0, hw1, hwy⟩ := Finset.mem_convexHull'.1 hy
      have hy_diff : y - xStar = ∑ v ∈ V', w v • (v - xStar) := by
        calc y - xStar
            = (∑ v ∈ V, w v • v) - (1 : ℝ) • xStar := by rw [← hwy, one_smul]
          _ = (∑ v ∈ V, w v • v) - (∑ v ∈ V, w v) • xStar := by rw [← hw1]
          _ = ∑ v ∈ V, w v • (v - xStar) := by
              rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun v _ ↦ (smul_sub _ _ _).symm
          _ = ∑ v ∈ V', w v • (v - xStar) := by
              by_cases hxV : xStar ∈ V
              · rw [← Finset.add_sum_erase V _ hxV]
                simp [V']
              · dsimp [V']
                rw [Finset.erase_eq_of_notMem hxV]
      have hnorm_le : ‖y - xStar‖ ≤ (∑ v ∈ V', w v) * D := by
        rw [hy_diff]
        calc ‖∑ v ∈ V', w v • (v - xStar)‖
            ≤ ∑ v ∈ V', ‖w v • (v - xStar)‖ := norm_sum_le _ _
          _ = ∑ v ∈ V', w v * ‖v - xStar‖ := by
              refine Finset.sum_congr rfl fun v hv ↦ ?_
              rw [norm_smul, Real.norm_of_nonneg (hw0 v (Finset.mem_of_mem_erase hv))]
          _ ≤ ∑ v ∈ V', w v * D := by
              refine Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left ?_
                (hw0 v (Finset.mem_of_mem_erase hv))
              have hle : ‖v - xStar‖ ≤ V'.sup' hV' fun u ↦ ‖u - xStar‖ :=
                Finset.le_sup' (fun u ↦ ‖u - xStar‖) hv
              dsimp [D]
              linarith
          _ = (∑ v ∈ V', w v) * D := by rw [← Finset.sum_mul]
      have hinner_le : ⟪gradient g xStar, y - xStar⟫_ℝ ≤ μ * (∑ v ∈ V', w v) := by
        rw [hy_diff, inner_sum]
        calc ∑ v ∈ V', ⟪gradient g xStar, w v • (v - xStar)⟫_ℝ
            = ∑ v ∈ V', w v * ⟪gradient g xStar, v - xStar⟫_ℝ := by
              refine Finset.sum_congr rfl fun v _ ↦ inner_smul_right _ _ _
          _ ≤ ∑ v ∈ V', w v * μ := by
              refine Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left
                (Finset.le_sup' (fun u ↦ ⟪gradient g xStar, u - xStar⟫_ℝ) hv)
                (hw0 v (Finset.mem_of_mem_erase hv))
          _ = μ * (∑ v ∈ V', w v) := by rw [← Finset.sum_mul, mul_comm]
      have hsum_ge : ‖y - xStar‖ / D ≤ ∑ v ∈ V', w v :=
        (div_le_iff₀ hD_pos).2 hnorm_le
      have hinner_sharp : ⟪gradient g xStar, y - xStar⟫_ℝ ≤ -2 * β * ‖y - xStar‖ := by
        have hmul : μ * (∑ v ∈ V', w v) ≤ μ * (‖y - xStar‖ / D) :=
          mul_le_mul_of_nonpos_left hsum_ge hμ_neg.le
        have hident : μ * (‖y - xStar‖ / D) = -2 * β * ‖y - xStar‖ := by
          dsimp [β]
          field_simp [hD_pos.ne']
        linarith
      have hball_y : ‖g y - g xStar - ⟪gradient g xStar, y - xStar⟫_ℝ‖ ≤ β * ‖y - xStar‖ :=
        hr_ball (by simpa [dist_eq_norm] using hdist)
      have hrem : g y - g xStar - ⟪gradient g xStar, y - xStar⟫_ℝ ≤ β * ‖y - xStar‖ :=
        (le_abs_self _).trans hball_y
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hV'
      refine ⟨1, zero_lt_one, 1, zero_lt_one, fun y hy _ ↦ ?_⟩
      obtain ⟨w, _, hw1, hwy⟩ := Finset.mem_convexHull'.1 hy
      have hy_eq : y = xStar := by
        have hsub : y - xStar = 0 := by
          calc y - xStar
              = (∑ v ∈ V, w v • v) - (1 : ℝ) • xStar := by rw [← hwy, one_smul]
            _ = (∑ v ∈ V, w v • v) - (∑ v ∈ V, w v) • xStar := by rw [← hw1]
            _ = ∑ v ∈ V, w v • (v - xStar) := by
                rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun v _ ↦ (smul_sub _ _ _).symm
            _ = 0 := by
                refine Finset.sum_eq_zero fun v hv ↦ ?_
                have hv_eq : v = xStar := by
                  by_contra hne
                  have : v ∈ V' := Finset.mem_erase.2 ⟨hne, hv⟩
                  simp [hV'] at this
                simp [hv_eq]
        exact sub_eq_zero.1 hsub
      simp [hy_eq]
  obtain ⟨r, hr_pos, β, hβ_pos, hbound⟩ := hquant
  refine ⟨⟨r, hr_pos, β, hβ_pos, hbound⟩, ?_⟩
  rw [eventually_nhdsWithin_iff]
  refine Metric.eventually_nhds_iff.2 ⟨r, hr_pos, fun y hdist hyX hyne ↦ ?_⟩
  have hnorm : ‖y - xStar‖ < r := by simpa [dist_eq_norm] using hdist
  have hpos : 0 < β * ‖y - xStar‖ := mul_pos hβ_pos (norm_pos_iff.2 (sub_ne_zero.2 hyne))
  have hle := hbound y hyX hnorm
  linarith

/-- **Second-Order Necessary / Objective Improvement Remark (`\eqref{eq:strict_stationary}`)**:
if `g : E → ℝ` is `m`-strongly convex (`m > 0`) and differentiable on `univ`, and `y ≠ xStar`
satisfies `0 ≤ ⟪gradient g xStar, y - xStar⟫_ℝ`, then `g xStar < g y` strictly. Moreover, if
`X` is convex and `xStar, y ∈ X`, then every damped step `xStar + t • (y - xStar)` (`0 < t ≤ 1`)
lies in `X` and strictly improves `g xStar`. -/
theorem strictly_better_of_not_strictlyStationary_of_strongConvexOn
    {g : E → ℝ} {m : ℝ} {xStar y : E} (hm : 0 < m)
    (hg_sc : StrongConvexOn univ m g) (hg_diff : DifferentiableAt ℝ g xStar)
    (hy_ne : y ≠ xStar) (hinner : 0 ≤ ⟪gradient g xStar, y - xStar⟫_ℝ) :
    g xStar < g y ∧
      ∀ {X : Set E}, Convex ℝ X → xStar ∈ X → y ∈ X →
        ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          xStar + t • (y - xStar) ∈ X ∧ g xStar < g (xStar + t • (y - xStar)) := by
  have hfderiv : HasFDerivWithinAt g (InnerProductSpace.toDual ℝ E (gradient g xStar)) univ xStar :=
    HasFDerivAt.hasFDerivWithinAt hg_diff.hasGradientAt
  have hsc := hg_sc.add_add_le_of_hasFDerivWithinAt (mem_univ xStar) (mem_univ y) hfderiv
  simp only [InnerProductSpace.toDual_apply_apply] at hsc
  have hnorm_pos : 0 < ‖y - xStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hy_ne))
  refine ⟨by nlinarith, fun {X} hX hxX hyX t ht ↦ ?_⟩
  have hmem : xStar + t • (y - xStar) ∈ X := by
    have heq : xStar + t • (y - xStar) = (1 - t) • xStar + t • y := by module
    rw [heq]
    exact hX hxX hyX (sub_nonneg.2 ht.2) ht.1.le (sub_add_cancel 1 t)
  have hsc_t := hg_sc.add_add_le_of_hasFDerivWithinAt (mem_univ xStar)
    (mem_univ (xStar + t • (y - xStar))) hfderiv
  simp only [InnerProductSpace.toDual_apply_apply] at hsc_t
  have hdiff_t : (xStar + t • (y - xStar)) - xStar = t • (y - xStar) := add_sub_cancel_left _ _
  rw [hdiff_t, inner_smul_right, norm_smul, Real.norm_of_nonneg ht.1.le] at hsc_t
  have ht_sq : 0 < t ^ 2 := sq_pos_of_pos ht.1
  have hterm1 : 0 ≤ t * ⟪gradient g xStar, y - xStar⟫_ℝ := mul_nonneg ht.1.le hinner
  have hterm2 : 0 < m / 2 * (t * ‖y - xStar‖) ^ 2 := by
    have : (t * ‖y - xStar‖) ^ 2 = t ^ 2 * ‖y - xStar‖ ^ 2 := by ring
    rw [this]
    positivity
  exact ⟨hmem, by linarith⟩

end PolytopeStrictLocalMax

/-! ### Augmented GFW over Polytopes and Finite Convergence to a Strict Local Maximum -/

section AugmentedPolytopeGFW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Augmented GFW Sequence on a Polytope `convexHull ℝ (V : Set E)` (Appendix A)**:
at each iteration `k`, `x (k + 1)` is an extreme point `v ∈ V` maximizing
`y ↦ ⟪gradient g (x k), y⟫_ℝ` over `convexHull ℝ (V : Set E)`, with alternative-maximizer
tie-breaking: whenever there exists `v ∈ V` with `v ≠ x k` achieving the same maximum linear
value over `convexHull ℝ (V : Set E)`, the algorithm selects `x (k + 1) ≠ x k`. -/
def IsAugmentedPolytopeGFWSequence (g : E → ℝ) (V : Finset E) (x : ℕ → E) : Prop :=
  x 0 ∈ convexHull ℝ (V : Set E) ∧
    (∀ k : ℕ, x (k + 1) ∈ V ∧
      IsMaxOn (fun y ↦ ⟪gradient g (x k), y⟫_ℝ) (convexHull ℝ (V : Set E)) (x (k + 1))) ∧
    (∀ k : ℕ,
      (∃ v ∈ V, v ≠ x k ∧
        IsMaxOn (fun y ↦ ⟪gradient g (x k), y⟫_ℝ) (convexHull ℝ (V : Set E)) v) →
      x (k + 1) ≠ x k)

/-- Every augmented polytope GFW sequence is a valid GFW sequence on `convexHull ℝ (V : Set E)`. -/
theorem IsAugmentedPolytopeGFWSequence.toIsGFWSequence {g : E → ℝ} {V : Finset E} {x : ℕ → E}
    (hx : IsAugmentedPolytopeGFWSequence g V x) :
    IsGFWSequence g (convexHull ℝ (V : Set E)) x :=
  ⟨hx.1, fun k ↦ ⟨(hx.2.1 k).2, subset_convexHull ℝ (V : Set E) (hx.2.1 k).1⟩⟩

/-- Existence of an augmented polytope GFW sequence starting from any
`x₀ ∈ convexHull ℝ (V : Set E)` whenever `V` is nonempty. -/
theorem exists_isAugmentedPolytopeGFWSequence (g : E → ℝ) {V : Finset E} (hV : V.Nonempty)
    {x₀ : E} (hx₀ : x₀ ∈ convexHull ℝ (V : Set E)) :
    ∃ x : ℕ → E, x 0 = x₀ ∧ IsAugmentedPolytopeGFWSequence g V x := by
  classical
  have hstep : ∀ u : E, ∃ v ∈ V,
      IsMaxOn (fun y ↦ ⟪gradient g u, y⟫_ℝ) (convexHull ℝ (V : Set E)) v ∧
      ((∃ w ∈ V, w ≠ u ∧
        IsMaxOn (fun y ↦ ⟪gradient g u, y⟫_ℝ) (convexHull ℝ (V : Set E)) w) → v ≠ u) := by
    intro u
    obtain ⟨v₀, hv₀V, hv₀_max⟩ :=
      Finset.exists_max_image V (fun v ↦ ⟪gradient g u, v⟫_ℝ) hV
    have hv₀_hull : IsMaxOn (fun y ↦ ⟪gradient g u, y⟫_ℝ) (convexHull ℝ (V : Set E)) v₀ := by
      intro y hy
      obtain ⟨w, hw0, hw1, hwy⟩ := Finset.mem_convexHull'.1 hy
      calc ⟪gradient g u, y⟫_ℝ
          = ⟪gradient g u, ∑ v ∈ V, w v • v⟫_ℝ := by rw [hwy]
        _ = ∑ v ∈ V, w v * ⟪gradient g u, v⟫_ℝ := by
            rw [inner_sum]
            refine Finset.sum_congr rfl fun v _ ↦ inner_smul_right _ _ _
        _ ≤ ∑ v ∈ V, w v * ⟪gradient g u, v₀⟫_ℝ :=
            Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (hv₀_max v hv) (hw0 v hv)
        _ = ⟪gradient g u, v₀⟫_ℝ := by rw [← Finset.sum_mul, hw1, one_mul]
    by_cases hex : ∃ w ∈ V, w ≠ u ∧
        IsMaxOn (fun y ↦ ⟪gradient g u, y⟫_ℝ) (convexHull ℝ (V : Set E)) w
    · obtain ⟨w, hwV, hwu, hw_max⟩ := hex
      exact ⟨w, hwV, hw_max, fun _ ↦ hwu⟩
    · exact ⟨v₀, hv₀V, hv₀_hull, fun h ↦ absurd h hex⟩
  choose F hFV hFmax hFtie using hstep
  refine ⟨Nat.rec x₀ (fun _ prev ↦ F prev), rfl, hx₀,
    fun k ↦ ⟨hFV _, hFmax _⟩, fun k hex ↦ hFtie _ hex⟩

/-- **Finite Convergence of Augmented GFW to a Strict Local Maximum over Polytopes
(Appendix A)**: let `g : E → ℝ` be `m`-strongly convex (`m > 0`) and differentiable on `univ`,
and let `V : Finset E` be nonempty (`hV : V.Nonempty`). For every augmented GFW sequence `{x k}` on
`X = convexHull ℝ (V : Set E)`, there exists `k₀ ≤ V.card` such that:
1. `∀ k ≥ k₀, x k = x k₀` (finite convergence in at most `V.card` steps);
2. `IsStrictlyStationaryOn g X (x k₀)`; and
3. `x k₀` is a **strict local maximum** of `g` over `X` (both quantitatively with linear sharpness
   and topologically on `𝓝[X] (x k₀)`). -/
theorem augmented_gfw_polytope_finite_convergence
    {g : E → ℝ} {V : Finset E} {m : ℝ}
    (hm : 0 < m) (hg_sc : StrongConvexOn univ m g)
    (hg_diff : ∀ x : E, DifferentiableAt ℝ g x)
    {x : ℕ → E} (hx : IsAugmentedPolytopeGFWSequence g V x) :
    ∃ k₀ : ℕ, k₀ ≤ V.card ∧
      (∀ k ≥ k₀, x k = x k₀) ∧
      IsStrictlyStationaryOn g (convexHull ℝ (V : Set E)) (x k₀) ∧
      (∃ r > (0 : ℝ), ∃ β > (0 : ℝ),
        ∀ y ∈ convexHull ℝ (V : Set E), ‖y - x k₀‖ < r → g y ≤ g (x k₀) - β * ‖y - x k₀‖) ∧
      (∀ᶠ y in 𝓝[convexHull ℝ (V : Set E)] (x k₀), y ≠ x k₀ → g y < g (x k₀)) := by
  classical
  let X : Set E := convexHull ℝ (V : Set E)
  have hX_comp : IsCompact X := V.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hgfw : IsGFWSequence g X x := hx.toIsGFWSequence
  have hstep_asc : ∀ k : ℕ, (m / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤ g (x (k + 1)) - g (x k) := by
    intro k
    obtain ⟨hgap0, hconn⟩ := gfw_iterate_connection hX_comp hg_sc (fun y _ ↦ hg_diff y) hgfw k
    linarith
  have hmono : Monotone (fun k ↦ g (x k)) := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    have hnonneg : 0 ≤ (m / 2) * ‖x (k + 1) - x k‖ ^ 2 := by positivity
    linarith [hstep_asc k]
  have hstrict_of_ne : ∀ k : ℕ, x (k + 1) ≠ x k → g (x k) < g (x (k + 1)) := by
    intro k hne
    have hpos : 0 < (m / 2) * ‖x (k + 1) - x k‖ ^ 2 := by
      have : 0 < ‖x (k + 1) - x k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
      positivity
    linarith [hstep_asc k]
  have hstall_strict : ∀ k : ℕ, x (k + 1) = x k → IsStrictlyStationaryOn g X (x k) := by
    intro k heq
    refine ⟨hgfw.mem k, fun y hy hyne ↦ ?_⟩
    have hx_max : IsMaxOn (fun z ↦ ⟪gradient g (x k), z⟫_ℝ) X (x k) := by
      simpa [heq] using (hx.2.1 k).2
    have hv_strict : ∀ v ∈ V, v ≠ x k → ⟪gradient g (x k), v - x k⟫_ℝ < 0 := by
      intro v hvV hvne
      have hle : ⟪gradient g (x k), v⟫_ℝ ≤ ⟪gradient g (x k), x k⟫_ℝ :=
        hx_max (subset_convexHull ℝ (V : Set E) hvV)
      have hne_inner : ⟪gradient g (x k), v⟫_ℝ ≠ ⟪gradient g (x k), x k⟫_ℝ := by
        intro hEq
        have hv_max : IsMaxOn (fun z ↦ ⟪gradient g (x k), z⟫_ℝ) X v := by
          intro z hz
          exact (hx_max hz).trans_eq hEq.symm
        exact hx.2.2 k ⟨v, hvV, hvne, hv_max⟩ heq
      rw [inner_sub_right, sub_lt_zero]
      exact lt_of_le_of_ne hle hne_inner
    obtain ⟨w, hw0, hw1, hwy⟩ := Finset.mem_convexHull'.1 hy
    have hy_diff : y - x k = ∑ v ∈ V, w v • (v - x k) := by
      calc y - x k
          = (∑ v ∈ V, w v • v) - (1 : ℝ) • x k := by rw [← hwy, one_smul]
        _ = (∑ v ∈ V, w v • v) - (∑ v ∈ V, w v) • x k := by rw [← hw1]
        _ = ∑ v ∈ V, w v • (v - x k) := by
            rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun v _ ↦ (smul_sub _ _ _).symm
    have hex_v : ∃ v ∈ V, v ≠ x k ∧ 0 < w v := by
      by_contra hall
      push Not at hall
      have hy_eq : y = x k := by
        apply sub_eq_zero.1
        rw [hy_diff]
        refine Finset.sum_eq_zero fun v hvV ↦ ?_
        by_cases hvne : v = x k
        · simp [hvne]
        · have hwv0 : w v = 0 := le_antisymm (hall v hvV hvne) (hw0 v hvV)
          simp [hwv0]
      exact hyne hy_eq
    obtain ⟨v₀, hv₀V, hv₀ne, hwv₀⟩ := hex_v
    rw [hy_diff, inner_sum]
    simp_rw [inner_smul_right]
    apply neg_pos.1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_pos' (fun v hvV ↦ ?_) ⟨v₀, hv₀V, ?_⟩
    · by_cases hvne : v = x k
      · simp [hvne]
      · exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hw0 v hvV) (hv_strict v hvV hvne).le)
    · exact neg_pos.2 (mul_neg_of_pos_of_neg hwv₀ (hv_strict v₀ hv₀V hv₀ne))
  have hex_stall : ∃ k₀ ≤ V.card, x (k₀ + 1) = x k₀ := by
    by_contra hno
    push Not at hno
    let S : Finset ℕ := Finset.Icc 1 (V.card + 1)
    have hinj : Set.InjOn x (S : Set ℕ) := by
      intro i hi j hj hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exfalso
        have hj0 : j - 1 ≤ V.card := by
          have := (Finset.mem_Icc.1 hj).2
          omega
        have hj_succ : j - 1 + 1 = j := Nat.sub_add_cancel (Finset.mem_Icc.1 hj).1
        have hlt1 : g (x (j - 1)) < g (x j) := by
          simpa [hj_succ] using hstrict_of_ne (j - 1) (hno (j - 1) hj0)
        have hle2 : g (x i) ≤ g (x (j - 1)) := hmono (Nat.le_pred_of_lt hlt)
        rw [hij] at hle2
        linarith
      · rfl
      · exfalso
        have hi0 : i - 1 ≤ V.card := by
          have := (Finset.mem_Icc.1 hi).2
          omega
        have hi_succ : i - 1 + 1 = i := Nat.sub_add_cancel (Finset.mem_Icc.1 hi).1
        have hlt1 : g (x (i - 1)) < g (x i) := by
          simpa [hi_succ] using hstrict_of_ne (i - 1) (hno (i - 1) hi0)
        have hle2 : g (x j) ≤ g (x (i - 1)) := hmono (Nat.le_pred_of_lt hgt)
        rw [hij] at hlt1
        linarith
    have hsub : S.image x ⊆ V := by
      intro y hy
      obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.1 hy
      have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hiS).1
      have hi_eq : i - 1 + 1 = i := Nat.sub_add_cancel hi1
      rw [← hi_eq]
      exact (hx.2.1 (i - 1)).1
    have hcard_le : (S.image x).card ≤ V.card := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hcard_le
    omega
  obtain ⟨k₀, hk₀_le, hk₀_stall⟩ := hex_stall
  have hconst : ∀ k ≥ k₀, x k = x k₀ := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc]
      have hprev : x (k₀ + d) = x k₀ := ih (Nat.le_add_right k₀ d)
      by_contra hne
      obtain ⟨hv_mem, hv_max⟩ := hx.2.1 (k₀ + d)
      have hv_max' : IsMaxOn (fun y ↦ ⟪gradient g (x k₀), y⟫_ℝ) X (x (k₀ + d + 1)) := by
        simpa [hprev] using hv_max
      exact hx.2.2 k₀ ⟨x (k₀ + d + 1), hv_mem, hne, hv_max'⟩ hk₀_stall
  have hstrict_k₀ : IsStrictlyStationaryOn g X (x k₀) := hstall_strict k₀ hk₀_stall
  obtain ⟨hquant, htop⟩ :=
    strictLocalMaxOn_of_isStrictlyStationaryOn_polytope (hg_diff (x k₀)) hstrict_k₀
  exact ⟨k₀, hk₀_le, hconst, hstrict_k₀, hquant, htop⟩

end AugmentedPolytopeGFW

end Papers.arxiv_2505_00221
