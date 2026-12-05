module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kinkar Chandra Das, Akbar Ali, "On the
   Augmented Sombor Index of Graphs", arXiv:2512.00618 (v1), https://arxiv.org/abs/2512.00618.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00618.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Edge-Deletion Monotonicity for the Augmented Sombor Index

Mean-value and algebraic edge-deletion monotonicity results for the augmented Sombor index
`SimpleGraph.augmentedSomborIndex`:

1. **Derivative lower bound**: For `x ≥ 2` and `y ≥ 1`, the scaled `x`-derivative
   factor of `SimpleGraph.augmentedSomborWeight x y` strictly exceeds `-1 / √x`
   (`Papers.arxiv_2512_00618.augmentedSomborDeriv_gt_neg_inv_sqrt`).
2. **Unit-step and degree-step bounds**: Algebraic step bound at `x = 2` for `y ≥ 2`
   (`Papers.arxiv_2512_00618.augmentedSomborWeight_two_sub_one_gt`), mean-value unit-step bound
   for `x₀ ≥ 2` (`Papers.arxiv_2512_00618.augmentedSomborWeight_add_one_sub_gt`), and unified
   integer degree-step bound (`Papers.arxiv_2512_00618.augmentedSomborWeight_sub_pred_gt`).
3. **Single-edge deletion identity (`\eqref{eq-main_G-uv-}`)**: Degree update formula under deleting
   one edge (`Papers.arxiv_2512_00618.degree_deleteEdges_singleton`) and exact edge-deletion
   difference decomposition (`Papers.arxiv_2512_00618.augmentedSomborIndex_sub_deleteEdges`).
4. **Edge-deletion and subgraph monotonicity**: Deleting an edge from a finite graph
   strictly decreases `SimpleGraph.augmentedSomborIndex` provided neither `G` nor `G - uv` contains
   an isolated edge (`SimpleGraph.HasNoIsolatedEdge`,
   `Papers.arxiv_2512_00618.augmentedSomborIndex_deleteEdges_lt`), with corollaries for
   single-edge addition (`Papers.arxiv_2512_00618.augmentedSomborIndex_lt_sup_fromEdgeSet`) and
   connected spanning subgraphs on at least `3` vertices
   (`Papers.arxiv_2512_00618.Connected.augmentedSomborIndex_le_of_le`,
   `Papers.arxiv_2512_00618.Connected.augmentedSomborIndex_lt_of_lt`).
5. **Concrete witnesses**: Edge deletion `C_4 - e ≃g P_4`, strict increase from `pathGraph 3` to
   `⊤ : SimpleGraph (Fin 3)`, and failure of the derivative bound at `(x, y) = (1.1, 2)`.

## Main declarations

- `Papers.arxiv_2512_00618.augmentedSomborDeriv_gt_neg_inv_sqrt`
- `Papers.arxiv_2512_00618.augmentedSomborWeight_two_sub_one_gt`
- `Papers.arxiv_2512_00618.augmentedSomborWeight_add_one_sub_gt`
- `Papers.arxiv_2512_00618.augmentedSomborWeight_sub_pred_gt`
- `Papers.arxiv_2512_00618.degree_deleteEdges_singleton`
- `Papers.arxiv_2512_00618.augmentedSomborIndex_sub_deleteEdges`
- `Papers.arxiv_2512_00618.augmentedSomborIndex_deleteEdges_lt`
- `Papers.arxiv_2512_00618.augmentedSomborIndex_lt_sup_fromEdgeSet`
- `Papers.arxiv_2512_00618.Connected.augmentedSomborIndex_le_of_le`
- `Papers.arxiv_2512_00618.Connected.augmentedSomborIndex_lt_of_lt`
- `Papers.arxiv_2512_00618.hasNoIsolatedEdge_cycleGraph_four`,
  `Papers.arxiv_2512_00618.hasNoIsolatedEdge_cycleGraph_four_deleteEdge`,
  `Papers.arxiv_2512_00618.augmentedSomborIndex_cycleGraph_four_deleteEdge_lt`,
  `Papers.arxiv_2512_00618.augmentedSomborIndex_pathGraph_four_lt_cycleGraph_four`,
  `Papers.arxiv_2512_00618.augmentedSomborIndex_pathGraph_three_lt_top`,
  `Papers.arxiv_2512_00618.not_augmentedSomborDeriv_gt_at_one_point_one_two`

## Source correspondence

Corresponds to `arXiv_version.tex` (`arXiv:2512.00618v1`, Section 3,
lines 377–490):
- Lines 380–387:
  `Papers.arxiv_2512_00618.augmentedSomborDeriv_gt_neg_inv_sqrt`.
- Lines 421, 423–428, and 434–441 (`\eqref{eq-main_G-uv-}`):
  `Papers.arxiv_2512_00618.degree_deleteEdges_singleton`,
  `Papers.arxiv_2512_00618.augmentedSomborIndex_sub_deleteEdges`,
  `Papers.arxiv_2512_00618.augmentedSomborIndex_deleteEdges_lt`, and
  `Papers.arxiv_2512_00618.augmentedSomborIndex_lt_sup_fromEdgeSet`, together with the connected
  spanning subgraph monotonicity theorems used in Section 4.

## Source discrepancies

1. **Mean-value step at degree `d_i = 2` (`arXiv:2512.00618v1`, `arXiv_version.tex`, lines
   453–467, proof of `\label{k1}`)**: When an endpoint of the deleted edge has degree `d_i = 2`,
   the mean-value point `ξ_r ∈ (d_i - 1, d_i) = (1, 2)` lies outside the domain `x ≥ 2` of
   Lemma 3, where the derivative inequality fails (witnessed at
   `(x, y) = (1.1, 2)` in
   `Papers.arxiv_2512_00618.not_augmentedSomborDeriv_gt_at_one_point_one_two`).
   The step bound remains valid because `hDel` rules out `d_r = 1` when `d_i = 2`, and for
   `d_r ≥ 2` the direct algebraic inequality
   `augmentedSomborWeight 2 d_r - augmentedSomborWeight 1 d_r > -(1 / 2)` holds
   (`Papers.arxiv_2512_00618.augmentedSomborWeight_two_sub_one_gt`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2512_00618

open SimpleGraph

/-! ### 1. Derivative Lower Bound -/

section DerivativeBound

private lemma rpow_three_halves {a : ℝ} (ha : 0 ≤ a) :
    a ^ ((3 : ℝ) / 2) = a * Real.sqrt a := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · norm_num
  · rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add ha_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]

private lemma deriv_poly_pos_of_le_one {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) :
    3 ≤ (u + v + 1) ^ 3 * ((u + 2) ^ 2 + (v + 1) ^ 2) -
      (u + 2) * ((u + 2) ^ 2 + 2 * (u + 2) * (v + 1) - (v + 1) ^ 2 - 4 * (u + 2)) ^ 2 := by
  have hid :
      (u + v + 1) ^ 3 * ((u + 2) ^ 2 + (v + 1) ^ 2) -
        (u + 2) * ((u + 2) ^ 2 + 2 * (u + 2) * (v + 1) - (v + 1) ^ 2 - 4 * (u + 2)) ^ 2 =
      3 + 25 * v + 10 * v ^ 2 + 22 * v ^ 3 + 3 * v ^ 4 + v ^ 5 +
      26 * u + 43 * u * v + u * v * (1 - u ^ 3) + 28 * u * v ^ 2 + 28 * u * v ^ 3 +
      2 * u * v ^ 4 + 28 * u ^ 2 + 20 * u ^ 2 * v + 16 * u ^ 2 * v ^ 2 + 8 * u ^ 2 * v ^ 3 +
      10 * u ^ 3 + 2 * u ^ 3 * v ^ 2 + u ^ 4 := by ring
  have hu3 : u ^ 3 ≤ 1 := by nlinarith
  have hterm : 0 ≤ u * v * (1 - u ^ 3) := mul_nonneg (mul_nonneg hu0 hv0) (by linarith)
  rw [hid]
  have hnonneg : 0 ≤ 25 * v + 10 * v ^ 2 + 22 * v ^ 3 + 3 * v ^ 4 + v ^ 5 +
      26 * u + 43 * u * v + 28 * u * v ^ 2 + 28 * u * v ^ 3 + 2 * u * v ^ 4 +
      28 * u ^ 2 + 20 * u ^ 2 * v + 16 * u ^ 2 * v ^ 2 + 8 * u ^ 2 * v ^ 3 +
      10 * u ^ 3 + 2 * u ^ 3 * v ^ 2 + u ^ 4 := by positivity
  linarith

private lemma deriv_poly_pos_of_le {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) :
    3 ≤ (u + v + 1) ^ 3 * ((u + 2) ^ 2 + (v + 1) ^ 2) -
      (u + 2) * ((u + 2) ^ 2 + 2 * (u + 2) * (v + 1) - (v + 1) ^ 2 - 4 * (u + 2)) ^ 2 := by
  have hv0 : 0 ≤ v := hu0.trans huv
  have hid :
      (u + v + 1) ^ 3 * ((u + 2) ^ 2 + (v + 1) ^ 2) -
        (u + 2) * ((u + 2) ^ 2 + 2 * (u + 2) * (v + 1) - (v + 1) ^ 2 - 4 * (u + 2)) ^ 2 =
      3 + 25 * v + 10 * v ^ 2 + 22 * v ^ 3 + 3 * v ^ 4 + v ^ 5 +
      26 * u + 44 * u * v + 28 * u * v ^ 2 + 28 * u * v ^ 3 + 2 * u * v ^ 4 +
      28 * u ^ 2 + 20 * u ^ 2 * v + 16 * u ^ 2 * v ^ 2 + 8 * u ^ 2 * v ^ 3 +
      10 * u ^ 3 + u ^ 3 * v ^ 2 + u ^ 3 * v * (v - u) + u ^ 4 := by ring
  have hterm : 0 ≤ u ^ 3 * v * (v - u) :=
    mul_nonneg (mul_nonneg (pow_nonneg hu0 3) hv0) (by linarith)
  rw [hid]
  have hnonneg : 0 ≤ 25 * v + 10 * v ^ 2 + 22 * v ^ 3 + 3 * v ^ 4 + v ^ 5 +
      26 * u + 44 * u * v + 28 * u * v ^ 2 + 28 * u * v ^ 3 + 2 * u * v ^ 4 +
      28 * u ^ 2 + 20 * u ^ 2 * v + 16 * u ^ 2 * v ^ 2 + 8 * u ^ 2 * v ^ 3 +
      10 * u ^ 3 + u ^ 3 * v ^ 2 + u ^ 4 := by positivity
  linarith

/-- Derivative lower bound for the augmented Sombor weight: for all `x ≥ 2` and `y ≥ 1`,
`(x ^ 2 + 2 * x * y - y ^ 2 - 4 * x) / ((x + y - 2) ^ (3 / 2) * √(x ^ 2 + y ^ 2)) > -1 / √x`. -/
theorem augmentedSomborDeriv_gt_neg_inv_sqrt {x y : ℝ} (hx : 2 ≤ x) (hy : 1 ≤ y) :
    (x ^ 2 + 2 * x * y - y ^ 2 - 4 * x) /
        ((x + y - 2) ^ ((3 : ℝ) / 2) * Real.sqrt (x ^ 2 + y ^ 2)) >
      -(1 / Real.sqrt x) := by
  have hx_pos : 0 < x := by linarith
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have ha_pos : 0 < x + y - 2 := by linarith
  have hb_pos : 0 < x ^ 2 + y ^ 2 := by positivity
  have hden_pos : 0 < (x + y - 2) ^ ((3 : ℝ) / 2) * Real.sqrt (x ^ 2 + y ^ 2) :=
    mul_pos (Real.rpow_pos_of_pos ha_pos _) (Real.sqrt_pos.mpr hb_pos)
  set N := x ^ 2 + 2 * x * y - y ^ 2 - 4 * x
  set D := (x + y - 2) ^ ((3 : ℝ) / 2) * Real.sqrt (x ^ 2 + y ^ 2)
  by_cases hN : 0 ≤ N
  · have hrhs_neg : -(1 / Real.sqrt x) < 0 := neg_lt_zero.mpr (one_div_pos.mpr hsx_pos)
    have hlhs_nonneg : 0 ≤ N / D := div_nonneg hN hden_pos.le
    exact hrhs_neg.trans_le hlhs_nonneg
  · push Not at hN
    set u := x - 2
    set v := y - 1
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hv0 : 0 ≤ v := by dsimp [v]; linarith
    have hx_uv : x = u + 2 := by dsimp [u]; ring
    have hy_uv : y = v + 1 := by dsimp [v]; ring
    have hcase : u ≤ 1 ∨ u ≤ v := by
      by_contra hnot
      push Not at hnot
      have hN_pos : 0 < N := by
        dsimp [N]
        rw [hx_uv, hy_uv]
        have hident :
            (u + 2) ^ 2 + 2 * (u + 2) * (v + 1) - (v + 1) ^ 2 - 4 * (u + 2) =
              (u - v) * (u + v) + 2 * u * v + 2 * (u - 1) + 2 * v + 1 := by ring
        rw [hident]
        have h1 : 0 ≤ (u - v) * (u + v) := mul_nonneg (by linarith) (by linarith)
        have h2 : 0 ≤ 2 * u * v := by positivity
        linarith
      linarith
    have hpoly : 3 ≤ (x + y - 2) ^ 3 * (x ^ 2 + y ^ 2) - x * N ^ 2 := by
      dsimp [N]
      rw [hx_uv, hy_uv, show u + 2 + (v + 1) - 2 = u + v + 1 by ring]
      rcases hcase with hu1 | huv
      · exact deriv_poly_pos_of_le_one hu0 hu1 hv0
      · exact deriv_poly_pos_of_le hu0 huv
    have hD_sq : D ^ 2 = (x + y - 2) ^ 3 * (x ^ 2 + y ^ 2) := by
      dsimp [D]
      rw [mul_pow, rpow_three_halves ha_pos.le, mul_pow, Real.sq_sqrt ha_pos.le,
        Real.sq_sqrt hb_pos.le]
      ring
    have hmul_sq : (-N * Real.sqrt x) ^ 2 = x * N ^ 2 := by
      rw [mul_pow, neg_sq, Real.sq_sqrt hx_pos.le, mul_comm]
    have hlt_sq : (-N * Real.sqrt x) ^ 2 < D ^ 2 := by linarith
    have hlt_mul : -N * Real.sqrt x < D :=
      lt_of_pow_lt_pow_left₀ 2 hden_pos.le hlt_sq
    have hmul_pos : 0 < D * Real.sqrt x := mul_pos hden_pos hsx_pos
    have h1 : -(1 / Real.sqrt x) * (D * Real.sqrt x) = -D := by
      field_simp [hsx_pos.ne']
    have h2 : (N / D) * (D * Real.sqrt x) = N * Real.sqrt x := by
      field_simp [hden_pos.ne']
    change -(1 / Real.sqrt x) < N / D
    exact lt_of_mul_lt_mul_right (by linarith) hmul_pos.le

end DerivativeBound

/-! ### 2. Mean-Value and `d_i = 2` Step Lemmas -/

section StepLemmas

/-- Direct algebraic bound at `x = 2`: for `y ≥ 2`,
`augmentedSomborWeight 2 y - augmentedSomborWeight 1 y > -(1 / 2)`. -/
theorem augmentedSomborWeight_two_sub_one_gt {y : ℝ} (hy : 2 ≤ y) :
    augmentedSomborWeight 2 y - augmentedSomborWeight 1 y > -(1 / 2) := by
  have hy_pos : 0 < y := by linarith
  have hy1_pos : 0 < y - 1 := by linarith
  set A := augmentedSomborRatio 1 y
  set B := augmentedSomborRatio 2 y
  have hB_ge : 4 ≤ B := by
    dsimp [B]
    rw [augmentedSomborRatio_def, le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (y - 2)]
  have hB_pos : 0 < B := by linarith
  have hdiff_eq : A - B = (y ^ 2 - 3 * y + 4) / (y * (y - 1)) := by
    dsimp [A, B]
    rw [augmentedSomborRatio_def, augmentedSomborRatio_def,
      show (1 : ℝ) + y - 2 = y - 1 by ring, show (2 : ℝ) + y - 2 = y by ring,
      div_sub_div _ _ hy1_pos.ne' hy_pos.ne']
    rw [mul_comm (y - 1) y]
    congr 1
    ring
  have hnum_pos : 0 < y ^ 2 - 3 * y + 4 := by
    nlinarith [sq_nonneg (y - 2)]
  have hB_lt_A : B < A := by
    have hpos : 0 < A - B := by
      rw [hdiff_eq]
      exact div_pos hnum_pos (mul_pos hy_pos hy1_pos)
    linarith
  have hA_pos : 0 < A := hB_pos.trans hB_lt_A
  have hdiff_lt : A - B < 2 := by
    rw [hdiff_eq, div_lt_iff₀ (mul_pos hy_pos hy1_pos)]
    nlinarith [sq_nonneg (y - 2)]
  have hsB_ge : 2 ≤ Real.sqrt B := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsB_lt_sA : Real.sqrt B < Real.sqrt A := Real.sqrt_lt_sqrt hB_pos.le hB_lt_A
  have hsum_gt : 4 < Real.sqrt A + Real.sqrt B := by linarith
  have hprod : (Real.sqrt A - Real.sqrt B) * (Real.sqrt A + Real.sqrt B) = A - B := by
    nlinarith [Real.sq_sqrt hA_pos.le, Real.sq_sqrt hB_pos.le]
  have hlt : Real.sqrt A - Real.sqrt B < 1 / 2 := by
    have hmul : (Real.sqrt A - Real.sqrt B) * (Real.sqrt A + Real.sqrt B) <
        (1 / 2 : ℝ) * (Real.sqrt A + Real.sqrt B) := by linarith
    exact lt_of_mul_lt_mul_right hmul (by linarith)
  rw [augmentedSomborWeight_def, augmentedSomborWeight_def]
  change -(1 / 2) < Real.sqrt B - Real.sqrt A
  linarith

private lemma hasDerivAt_augmentedSomborWeight {t y : ℝ} (ht : 2 ≤ t) (hy : 1 ≤ y) :
    HasDerivAt (fun s : ℝ ↦ augmentedSomborWeight s y)
      ((1 / 2 : ℝ) * ((t ^ 2 + 2 * t * y - y ^ 2 - 4 * t) /
        ((t + y - 2) ^ ((3 : ℝ) / 2) * Real.sqrt (t ^ 2 + y ^ 2)))) t := by
  have ha_pos : 0 < t + y - 2 := by linarith
  have hb_pos : 0 < t ^ 2 + y ^ 2 := by positivity
  have hnum : HasDerivAt (fun s : ℝ ↦ s ^ 2 + y ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_id t).pow 2).add_const (y ^ 2)
  have hden : HasDerivAt (fun s : ℝ ↦ s + y - 2) 1 t :=
    ((hasDerivAt_id t).add_const y).sub_const 2
  have hdiv : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + y ^ 2) / (s + y - 2))
      ((2 * t * (t + y - 2) - (t ^ 2 + y ^ 2) * 1) / (t + y - 2) ^ 2) t :=
    hnum.div hden ha_pos.ne'
  have hratio_pos : 0 < (t ^ 2 + y ^ 2) / (t + y - 2) := div_pos hb_pos ha_pos
  have hsqrt := HasDerivAt.sqrt hdiv hratio_pos.ne'
  have hfn : (fun s : ℝ ↦ Real.sqrt ((s ^ 2 + y ^ 2) / (s + y - 2))) =
      fun s : ℝ ↦ augmentedSomborWeight s y := by
    ext s
    rw [augmentedSomborWeight_def, augmentedSomborRatio_def]
  rw [hfn] at hsqrt
  convert hsqrt using 1
  rw [Real.sqrt_div hb_pos.le, rpow_three_halves ha_pos.le]
  have hsa_ne : Real.sqrt (t + y - 2) ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
  have hsb_ne : Real.sqrt (t ^ 2 + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
  field_simp [ha_pos.ne', hsa_ne, hsb_ne]
  rw [Real.sq_sqrt ha_pos.le]
  ring

/-- Mean-value unit-step lower bound for `x₀ ≥ 2` and `y ≥ 1`:
`augmentedSomborWeight (x₀ + 1) y - augmentedSomborWeight x₀ y > -(1 / (2 * √x₀))`. -/
theorem augmentedSomborWeight_add_one_sub_gt {x₀ y : ℝ} (hx₀ : 2 ≤ x₀) (hy : 1 ≤ y) :
    augmentedSomborWeight (x₀ + 1) y - augmentedSomborWeight x₀ y >
      -(1 / (2 * Real.sqrt x₀)) := by
  let f : ℝ → ℝ := fun s ↦ augmentedSomborWeight s y
  let f' : ℝ → ℝ := fun s ↦
    (1 / 2 : ℝ) * ((s ^ 2 + 2 * s * y - y ^ 2 - 4 * s) /
      ((s + y - 2) ^ ((3 : ℝ) / 2) * Real.sqrt (s ^ 2 + y ^ 2)))
  have hderiv : ∀ t ∈ Set.Icc x₀ (x₀ + 1), HasDerivAt f (f' t) t := fun t ht ↦
    hasDerivAt_augmentedSomborWeight (hx₀.trans ht.1) hy
  have hcont : ContinuousOn f (Set.Icc x₀ (x₀ + 1)) := fun t ht ↦
    (hderiv t ht).continuousAt.continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo x₀ (x₀ + 1), HasDerivAt f (f' t) t := fun t ht ↦
    hderiv t (Set.Ioo_subset_Icc_self ht)
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f f' (by linarith) hcont hdiff
  have hslope : f' ξ = augmentedSomborWeight (x₀ + 1) y - augmentedSomborWeight x₀ y := by
    simpa [f, add_sub_cancel_left, div_one] using hξ_eq
  have hξ_ge : 2 ≤ ξ := by linarith [hξ_mem.1]
  have hderiv_gt : -(1 / (2 * Real.sqrt ξ)) < f' ξ := by
    have hlem := augmentedSomborDeriv_gt_neg_inv_sqrt hξ_ge hy
    have hhalf : -(1 / (2 * Real.sqrt ξ)) = (1 / 2 : ℝ) * -(1 / Real.sqrt ξ) := by ring
    rw [hhalf]
    dsimp [f']
    linarith
  have hx₀_pos : 0 < x₀ := by linarith
  have hsx₀_lt : Real.sqrt x₀ < Real.sqrt ξ := Real.sqrt_lt_sqrt hx₀_pos.le hξ_mem.1
  have hinv_lt : 1 / (2 * Real.sqrt ξ) < 1 / (2 * Real.sqrt x₀) :=
    one_div_lt_one_div_of_lt (mul_pos two_pos (Real.sqrt_pos.mpr hx₀_pos)) (by linarith)
  linarith

/-- Unified integer degree-step lower bound: for `2 ≤ d` and `1 ≤ r` with `(d, r) ≠ (2, 1)`,
`augmentedSomborWeight d r - augmentedSomborWeight (d - 1) r > -(1 / (2 * √(d - 1)))`. -/
theorem augmentedSomborWeight_sub_pred_gt {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    (hnot : ¬(d = 2 ∧ r = 1)) :
    augmentedSomborWeight d r - augmentedSomborWeight (d - 1) r >
      -(1 / (2 * Real.sqrt (d - 1))) := by
  rcases Nat.eq_or_lt_of_le hd with rfl | hd3
  · have hr2 : 2 ≤ r := by omega
    have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    have hgt := augmentedSomborWeight_two_sub_one_gt hrR
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.sqrt_one, mul_one]
    exact hgt
  · have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hx₀ : (2 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d - 1)
    have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hgt := augmentedSomborWeight_add_one_sub_gt hx₀ hrR
    have hd_eq : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by rw [hcast]; ring
    rw [hd_eq] at hgt
    simpa [hcast] using hgt

end StepLemmas

/-! ### 3. Degree Update and Edge-Deletion Identity (`\eqref{eq-main_G-uv-}`) -/

section DeletionIdentity

private lemma neighborFinset_deleteEdges_singleton_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).neighborFinset u = (G.neighborFinset u).erase v := by
  ext w
  simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
    Finset.mem_erase, ne_eq]
  exact ⟨fun ⟨huw, hne⟩ ↦ ⟨fun h ↦ hne (Or.inl ⟨trivial, h⟩), huw⟩,
    fun ⟨hwv, huw⟩ ↦ ⟨huw, fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ hwv h2) (fun ⟨h1, _⟩ ↦ huv.ne h1)⟩⟩

private lemma neighborFinset_deleteEdges_singleton_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).neighborFinset v = (G.neighborFinset v).erase u := by
  rw [Sym2.eq_swap]
  exact neighborFinset_deleteEdges_singleton_left G huv.symm

private lemma neighborFinset_deleteEdges_singleton_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v z : V} (hzu : z ≠ u) (hzv : z ≠ v) :
    (G.deleteEdges {s(u, v)}).neighborFinset z = G.neighborFinset z := by
  ext w
  simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  exact ⟨And.left, fun hzw ↦ ⟨hzw, fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ hzu h1)
    (fun ⟨h1, _⟩ ↦ hzv h1)⟩⟩

/-- Deleting an adjacent edge `s(u, v)` lowers the degrees of `u` and `v` by `1` and leaves all
other vertex degrees unchanged. -/
theorem degree_deleteEdges_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) (z : V) :
    (G.deleteEdges {s(u, v)}).degree z =
      if z = u ∨ z = v then G.degree z - 1 else G.degree z := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  by_cases hzu : z = u
  · subst hzu
    simp only [true_or, ↓reduceIte]
    rw [neighborFinset_deleteEdges_singleton_left G huv,
      Finset.card_erase_of_mem ((G.mem_neighborFinset z v).mpr huv)]
  · by_cases hzv : z = v
    · subst hzv
      simp only [or_true, ↓reduceIte]
      rw [neighborFinset_deleteEdges_singleton_right G huv,
        Finset.card_erase_of_mem ((G.mem_neighborFinset z u).mpr huv.symm)]
    · simp only [hzu, hzv, or_self, ↓reduceIte,
        neighborFinset_deleteEdges_singleton_of_ne G hzu hzv]

private lemma edgeFinset_deleteEdges_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (G.deleteEdges {s(u, v)}).edgeFinset = G.edgeFinset.erase s(u, v) := by
  ext e
  simp [mem_edgeFinset, edgeSet_deleteEdges, Finset.mem_erase, and_comm]

private lemma pair_mk_left_injective {V : Type*} (u : V) :
    Function.Injective (fun r : V ↦ s(u, r)) := by
  intro r₁ r₂ h
  rcases Sym2.eq_iff.mp h with ⟨_, hr⟩ | ⟨h1, h2⟩
  · exact hr
  · exact h2.trans h1

/-- Exact edge-deletion difference identity: deleting an edge `s(u, v)` changes
`SimpleGraph.augmentedSomborIndex` by the weight of `s(u, v)` plus the weight changes
on edges incident to `u` and `v`. -/
theorem augmentedSomborIndex_sub_deleteEdges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    augmentedSomborIndex G - augmentedSomborIndex (G.deleteEdges {s(u, v)}) =
      (∑ r ∈ (G.neighborFinset u).erase v,
        (augmentedSomborWeight (G.degree u) (G.degree r) -
          augmentedSomborWeight (G.degree u - 1) (G.degree r))) +
      (∑ s ∈ (G.neighborFinset v).erase u,
        (augmentedSomborWeight (G.degree v) (G.degree s) -
          augmentedSomborWeight (G.degree v - 1) (G.degree s))) +
      augmentedSomborWeight (G.degree u) (G.degree v) := by
  let H := G.deleteEdges {s(u, v)}
  let wG : Sym2 V → ℝ :=
    Sym2.lift ⟨fun a b ↦ augmentedSomborWeight (G.degree a) (G.degree b),
      fun _ _ ↦ augmentedSomborWeight_comm _ _⟩
  let wH : Sym2 V → ℝ :=
    Sym2.lift ⟨fun a b ↦ augmentedSomborWeight (H.degree a) (H.degree b),
      fun _ _ ↦ augmentedSomborWeight_comm _ _⟩
  have hG_sum : augmentedSomborIndex G = ∑ e ∈ G.edgeFinset, wG e :=
    augmentedSomborIndex_eq_sum_edgeFinset G
  have hH_sum : augmentedSomborIndex H = ∑ e ∈ H.edgeFinset, wH e :=
    augmentedSomborIndex_eq_sum_edgeFinset H
  have hH_edges : H.edgeFinset = G.edgeFinset.erase s(u, v) :=
    edgeFinset_deleteEdges_singleton G u v
  have he_mem : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
  have hsplit : augmentedSomborIndex G - augmentedSomborIndex H =
      (∑ e ∈ G.edgeFinset.erase s(u, v), (wG e - wH e)) +
        augmentedSomborWeight (G.degree u) (G.degree v) := by
    rw [hG_sum, hH_sum, hH_edges, ← Finset.add_sum_erase _ _ he_mem,
      Finset.sum_sub_distrib]
    change (augmentedSomborWeight (G.degree u) (G.degree v) +
        ∑ e ∈ G.edgeFinset.erase s(u, v), wG e) -
      ∑ e ∈ G.edgeFinset.erase s(u, v), wH e = _
    ring
  rw [hsplit]
  congr 1
  let embU : V ↪ Sym2 V := ⟨fun r ↦ s(u, r), pair_mk_left_injective u⟩
  let embV : V ↪ Sym2 V := ⟨fun s ↦ s(v, s), pair_mk_left_injective v⟩
  let Eu : Finset (Sym2 V) := ((G.neighborFinset u).erase v).map embU
  let Ev : Finset (Sym2 V) := ((G.neighborFinset v).erase u).map embV
  have hEu_sub : Eu ⊆ G.edgeFinset.erase s(u, v) := by
    intro e he
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨hrv, hur⟩ := Finset.mem_erase.mp hr
    refine Finset.mem_erase.mpr ⟨fun h ↦ hrv (pair_mk_left_injective u h), ?_⟩
    exact G.mem_edgeFinset.mpr ((G.mem_neighborFinset u r).mp hur)
  have hEv_sub : Ev ⊆ G.edgeFinset.erase s(u, v) := by
    intro e he
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨hsu, hvs⟩ := Finset.mem_erase.mp hs
    refine Finset.mem_erase.mpr ⟨fun h ↦ hsu (pair_mk_left_injective v (h.trans Sym2.eq_swap)), ?_⟩
    exact G.mem_edgeFinset.mpr ((G.mem_neighborFinset v s).mp hvs)
  have hdisj : Disjoint Eu Ev := by
    rw [Finset.disjoint_left]
    intro e heu hev
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp heu
    obtain ⟨s, hs, hEq⟩ := Finset.mem_map.mp hev
    obtain ⟨hsu, _⟩ := Finset.mem_erase.mp hs
    rcases Sym2.eq_iff.mp hEq with ⟨hvu, _⟩ | ⟨_, hsu_eq⟩
    · exact huv.ne hvu.symm
    · exact hsu hsu_eq
  have hzero : ∀ e ∈ G.edgeFinset.erase s(u, v), e ∉ Eu ∪ Ev → wG e - wH e = 0 := by
    intro e he hnot
    obtain ⟨hne, heG⟩ := Finset.mem_erase.mp he
    induction e using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := G.mem_edgeFinset.mp heG
    have hau : a ≠ u := by
      rintro rfl
      apply hnot
      refine Finset.mem_union_left _ (Finset.mem_map.mpr ⟨b, Finset.mem_erase.mpr ⟨?_, ?_⟩, rfl⟩)
      · intro hbv; subst hbv; exact hne rfl
      · exact (G.mem_neighborFinset a b).mpr hab
    have hbu : b ≠ u := by
      rintro rfl
      apply hnot
      refine Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a, Finset.mem_erase.mpr ⟨?_, ?_⟩, ?_⟩)
      · intro hav; subst hav; exact hne Sym2.eq_swap
      · exact (G.mem_neighborFinset b a).mpr hab.symm
      · exact Sym2.eq_swap
    have hav : a ≠ v := by
      rintro rfl
      apply hnot
      refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨b, Finset.mem_erase.mpr ⟨?_, ?_⟩, rfl⟩)
      · intro hbu'; subst hbu'; exact hne Sym2.eq_swap
      · exact (G.mem_neighborFinset a b).mpr hab
    have hbv : b ≠ v := by
      rintro rfl
      apply hnot
      refine Finset.mem_union_right _ (Finset.mem_map.mpr ⟨a, Finset.mem_erase.mpr ⟨?_, ?_⟩, ?_⟩)
      · intro hau'; subst hau'; exact hne rfl
      · exact (G.mem_neighborFinset b a).mpr hab.symm
      · exact Sym2.eq_swap
    have hda : H.degree a = G.degree a := by
      dsimp [H]
      rw [degree_deleteEdges_singleton G huv a]
      simp [hau, hav]
    have hdb : H.degree b = G.degree b := by
      dsimp [H]
      rw [degree_deleteEdges_singleton G huv b]
      simp [hbu, hbv]
    change augmentedSomborWeight (G.degree a) (G.degree b) -
        augmentedSomborWeight (H.degree a) (H.degree b) = 0
    rw [hda, hdb, sub_self]
  rw [← Finset.sum_subset (Finset.union_subset hEu_sub hEv_sub) hzero,
    Finset.sum_union hdisj]
  have hcast_u : ((G.degree u - 1 : ℕ) : ℝ) = (G.degree u : ℝ) - 1 := by
    rw [Nat.cast_sub huv.degree_pos_left, Nat.cast_one]
  have hcast_v : ((G.degree v - 1 : ℕ) : ℝ) = (G.degree v : ℝ) - 1 := by
    rw [Nat.cast_sub huv.degree_pos_right, Nat.cast_one]
  congr 1
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    obtain ⟨hrv, hur⟩ := Finset.mem_erase.mp hr
    have hru : r ≠ u := ((G.mem_neighborFinset u r).mp hur).ne.symm
    have hdu : H.degree u = G.degree u - 1 := by
      dsimp [H]
      rw [degree_deleteEdges_singleton G huv u]
      simp
    have hdr : H.degree r = G.degree r := by
      dsimp [H]
      rw [degree_deleteEdges_singleton G huv r]
      simp [hru, hrv]
    change augmentedSomborWeight (G.degree u) (G.degree r) -
        augmentedSomborWeight (H.degree u) (H.degree r) = _
    rw [hdu, hdr, hcast_u]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    obtain ⟨hsu, hvs⟩ := Finset.mem_erase.mp hs
    have hsv : s ≠ v := ((G.mem_neighborFinset v s).mp hvs).ne.symm
    have hdv : H.degree v = G.degree v - 1 := by
      dsimp [H]
      rw [degree_deleteEdges_singleton G huv v]
      simp
    have hds : H.degree s = G.degree s := by
      dsimp [H]
      rw [degree_deleteEdges_singleton G huv s]
      simp [hsu, hsv]
    change augmentedSomborWeight (G.degree v) (G.degree s) -
        augmentedSomborWeight (H.degree v) (H.degree s) = _
    rw [hdv, hds, hcast_v]

end DeletionIdentity

/-! ### 4. Edge-Deletion Theorem and Subgraph Monotonicity -/

section EdgeDeletionTheorem

private lemma augmentedSomborIndex_congr {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [instG : DecidableRel G.Adj] [instH : DecidableRel H.Adj]
    (hEq : G = H) : augmentedSomborIndex G = augmentedSomborIndex H := by
  subst hEq
  exact augmentedSomborIndex_congr_decidable G instG instH

private lemma half_sqrt_pred_sum_lt_augmentedSomborWeight {x y : ℝ} (hx : 2 ≤ x) (hy : 1 ≤ y) :
    (Real.sqrt (x - 1) + Real.sqrt (y - 1)) / 2 < augmentedSomborWeight x y := by
  have hsum_gt : 2 < x + y := by linarith
  have hsum_pos : 0 < x + y - 2 := by linarith
  have hwt_pos : 0 < augmentedSomborWeight x y :=
    augmentedSomborWeight_pos_of_one_le (by linarith) hsum_gt
  have hle : ((Real.sqrt (x - 1) + Real.sqrt (y - 1)) / 2) ^ 2 ≤ (x + y - 2) / 2 := by
    have hsq1 : Real.sqrt (x - 1) ^ 2 = x - 1 := Real.sq_sqrt (by linarith)
    have hsq2 : Real.sqrt (y - 1) ^ 2 = y - 1 := Real.sq_sqrt (by linarith)
    have hcs : 2 * (Real.sqrt (x - 1) * Real.sqrt (y - 1)) ≤ (x - 1) + (y - 1) := by
      nlinarith [sq_nonneg (Real.sqrt (x - 1) - Real.sqrt (y - 1))]
    nlinarith
  have hlt : (x + y - 2) / 2 < augmentedSomborRatio x y := by
    rw [augmentedSomborRatio_def, div_lt_div_iff₀ two_pos hsum_pos]
    have hpos_term : 0 < (x - y) ^ 2 + 4 * (x + y - 1) := by
      have : 0 ≤ (x - y) ^ 2 := sq_nonneg _
      linarith
    nlinarith
  have hsq_lt : ((Real.sqrt (x - 1) + Real.sqrt (y - 1)) / 2) ^ 2 <
      augmentedSomborWeight x y ^ 2 := by
    rw [sq_augmentedSomborWeight hsum_gt]
    exact hle.trans_lt hlt
  exact lt_of_pow_lt_pow_left₀ 2 hwt_pos.le hsq_lt

private lemma sum_sub_pred_gt_neg_half_sqrt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    (hDel : HasNoIsolatedEdge (G.deleteEdges {s(u, v)}))
    (hdu : 2 ≤ G.degree u) :
    -(Real.sqrt (G.degree u - 1) / 2) <
      ∑ r ∈ (G.neighborFinset u).erase v,
        (augmentedSomborWeight (G.degree u) (G.degree r) -
          augmentedSomborWeight (G.degree u - 1) (G.degree r)) := by
  have hv_mem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
  have hcard : #((G.neighborFinset u).erase v) = G.degree u - 1 := by
    rw [Finset.card_erase_of_mem hv_mem, G.card_neighborFinset_eq_degree]
  have hne : ((G.neighborFinset u).erase v).Nonempty :=
    Finset.card_pos.mp (by rw [hcard]; omega)
  have hterm : ∀ r ∈ (G.neighborFinset u).erase v,
      -(1 / (2 * Real.sqrt (G.degree u - 1))) <
        augmentedSomborWeight (G.degree u) (G.degree r) -
          augmentedSomborWeight (G.degree u - 1) (G.degree r) := by
    intro r hr
    obtain ⟨hrv, hur⟩ := Finset.mem_erase.mp hr
    have hur_adj : G.Adj u r := (G.mem_neighborFinset u r).mp hur
    have hdr : 1 ≤ G.degree r := hur_adj.degree_pos_right
    have hadj_del : (G.deleteEdges {s(u, v)}).Adj u r := by
      refine deleteEdges_adj.mpr ⟨hur_adj, fun h ↦ ?_⟩
      exact hrv (pair_mk_left_injective u (Set.mem_singleton_iff.mp h))
    have hnot_del := (hasNoIsolatedEdge_iff_not_deg_one.mp hDel) hadj_del
    rw [degree_deleteEdges_singleton G huv u, degree_deleteEdges_singleton G huv r] at hnot_del
    simp only [true_or, ↓reduceIte, hur_adj.ne.symm, hrv, or_self] at hnot_del
    have hnot : ¬ (G.degree u = 2 ∧ G.degree r = 1) := fun ⟨h1, h2⟩ ↦
      hnot_del ⟨by omega, h2⟩
    exact augmentedSomborWeight_sub_pred_gt hdu hdr hnot
  have hsum := Finset.sum_lt_sum_of_nonempty hne fun r hr ↦ hterm r hr
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at hsum
  have hcast : ((G.degree u - 1 : ℕ) : ℝ) = (G.degree u : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hpos : 0 < (G.degree u : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast hdu
    linarith
  have hs_pos : 0 < Real.sqrt ((G.degree u : ℝ) - 1) := Real.sqrt_pos.mpr hpos
  have heq : ((G.degree u - 1 : ℕ) : ℝ) * -(1 / (2 * Real.sqrt (G.degree u - 1))) =
      -(Real.sqrt (G.degree u - 1) / 2) := by
    rw [mul_neg, neg_inj, mul_one_div, div_eq_div_iff (by linarith) two_ne_zero]
    have hsq : Real.sqrt (G.degree u - 1) ^ 2 = ((G.degree u - 1 : ℕ) : ℝ) := by
      rw [hcast]
      exact Real.sq_sqrt hpos.le
    nlinarith
  rwa [heq] at hsum

private lemma augmentedSomborIndex_deleteEdges_lt_of_deg_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : HasNoIsolatedEdge G)
    {u v : V} (huv : G.Adj u v) (hDel : HasNoIsolatedEdge (G.deleteEdges {s(u, v)}))
    (hle : G.degree v ≤ G.degree u) :
    augmentedSomborIndex (G.deleteEdges {s(u, v)}) < augmentedSomborIndex G := by
  have hsum_deg : 2 < G.degree u + G.degree v :=
    hasNoIsolatedEdge_iff_two_lt_degree_add.mp hG huv
  have hdu : 2 ≤ G.degree u := by omega
  have hdv : 1 ≤ G.degree v := huv.degree_pos_right
  have hu_gt := sum_sub_pred_gt_neg_half_sqrt huv hDel hdu
  have hv_ge : -(Real.sqrt (G.degree v - 1) / 2) ≤
      ∑ s ∈ (G.neighborFinset v).erase u,
        (augmentedSomborWeight (G.degree v) (G.degree s) -
          augmentedSomborWeight (G.degree v - 1) (G.degree s)) := by
    rcases Nat.eq_or_lt_of_le hdv with hdv1 | hdv2
    · have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv.symm
      have hcard : #((G.neighborFinset v).erase u) = 0 := by
        rw [Finset.card_erase_of_mem hu_mem, G.card_neighborFinset_eq_degree, ← hdv1]
      rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty, ← hdv1]
      simp
    · rw [Sym2.eq_swap] at hDel
      exact (sum_sub_pred_gt_neg_half_sqrt huv.symm hDel hdv2).le
  have hduR : (2 : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast hdu
  have hdvR : (1 : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast hdv
  have hwt := half_sqrt_pred_sum_lt_augmentedSomborWeight hduR hdvR
  have hsub := augmentedSomborIndex_sub_deleteEdges huv
  linarith

private lemma augmentedSomborIndex_deleteEdges_lt_aux {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : HasNoIsolatedEdge G) {u v : V}
    (huv : G.Adj u v) (hDel : HasNoIsolatedEdge (G.deleteEdges {s(u, v)})) :
    augmentedSomborIndex (G.deleteEdges {s(u, v)}) < augmentedSomborIndex G := by
  rcases le_total (G.degree v) (G.degree u) with hle | hle
  · exact augmentedSomborIndex_deleteEdges_lt_of_deg_le hG huv hDel hle
  · have hswap : G.deleteEdges {s(u, v)} = G.deleteEdges {s(v, u)} := by rw [Sym2.eq_swap]
    have hDel_swap : HasNoIsolatedEdge (G.deleteEdges {s(v, u)}) := hswap ▸ hDel
    have hlt_swap := augmentedSomborIndex_deleteEdges_lt_of_deg_le hG huv.symm hDel_swap hle
    rwa [augmentedSomborIndex_congr hswap]

/-- Deleting an edge `s(u, v)` from a finite simple graph `G` strictly decreases
`SimpleGraph.augmentedSomborIndex` whenever neither `G` nor `G - uv` contains an
isolated edge. -/
theorem augmentedSomborIndex_deleteEdges_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : HasNoIsolatedEdge G) {u v : V} (huv : G.Adj u v)
    [instDel : DecidableRel (G.deleteEdges {s(u, v)}).Adj]
    (hDel : HasNoIsolatedEdge (G.deleteEdges {s(u, v)})) :
    augmentedSomborIndex (G.deleteEdges {s(u, v)}) < augmentedSomborIndex G := by
  rw [augmentedSomborIndex_congr_decidable _ instDel (Classical.decRel _)]
  clear instDel
  classical
  rw [augmentedSomborIndex_congr_decidable _ (Classical.decRel _) inferInstance]
  exact augmentedSomborIndex_deleteEdges_lt_aux hG huv hDel

private lemma sup_fromEdgeSet_deleteEdges_singleton {V : Type*} (G : SimpleGraph V)
    {u v : V} (hadj : ¬ G.Adj u v) :
    (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).deleteEdges {s(u, v)} = G := by
  ext a b
  simp only [deleteEdges_adj, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro ⟨h | ⟨h1, _⟩, hne⟩
    · exact h
    · exact False.elim (hne h1)
  · intro hab
    refine ⟨Or.inl hab, fun h ↦ hadj ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact hab.symm

/-- Edge-addition corollary: adding a non-adjacent edge `s(u, v)` strictly increases
`SimpleGraph.augmentedSomborIndex` whenever neither `G` nor `G + uv` contains an
isolated edge. -/
theorem augmentedSomborIndex_lt_sup_fromEdgeSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    [instG : DecidableRel G.Adj] (hG : HasNoIsolatedEdge G) {u v : V} (hne : u ≠ v)
    (hadj : ¬ G.Adj u v) [instAdd : DecidableRel (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj]
    (hAdd : HasNoIsolatedEdge (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)})) :
    augmentedSomborIndex G < augmentedSomborIndex (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) := by
  rw [augmentedSomborIndex_congr_decidable _ instAdd (Classical.decRel _)]
  clear instAdd
  classical
  let H := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have huv : H.Adj u v := Or.inr ⟨Set.mem_singleton _, hne⟩
  have hdel_eq : H.deleteEdges {s(u, v)} = G := sup_fromEdgeSet_deleteEdges_singleton G hadj
  have hDel : HasNoIsolatedEdge (H.deleteEdges {s(u, v)}) := hdel_eq.symm ▸ hG
  have hlt := augmentedSomborIndex_deleteEdges_lt hAdd huv hDel
  rw [augmentedSomborIndex_congr_decidable H inferInstance (Classical.decRel _),
    augmentedSomborIndex_congr (instH := instG) hdel_eq] at hlt
  exact hlt

private lemma exists_edge_sup_fromEdgeSet_of_lt {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel G.Adj]
    (hGH : G < H) (hG : G.Connected) (hCard : 3 ≤ Fintype.card V) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ H.Adj u v ∧
      G < G ⊔ SimpleGraph.fromEdgeSet {s(u, v)} ∧
      G ⊔ SimpleGraph.fromEdgeSet {s(u, v)} ≤ H ∧
      (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Connected ∧
      ∀ [DecidableRel (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj],
        augmentedSomborIndex G < augmentedSomborIndex (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) := by
  classical
  have hex : ∃ u v : V, H.Adj u v ∧ ¬ G.Adj u v := by
    by_contra hnot
    push Not at hnot
    exact hGH.not_ge fun u v huv ↦ hnot u v huv
  obtain ⟨u, v, huvH, hadjG⟩ := hex
  have huv_ne : u ≠ v := huvH.ne
  let G' := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have hGG'_lt : G < G' := by
    refine lt_of_le_of_ne le_sup_left fun heq ↦ hadjG ?_
    have hadjG' : G'.Adj u v := Or.inr ⟨Set.mem_singleton _, huv_ne⟩
    rwa [← heq] at hadjG'
  have hG'H : G' ≤ H := by
    refine sup_le hGH.le ?_
    intro a b hab
    rw [fromEdgeSet_adj, Set.mem_singleton_iff] at hab
    rcases Sym2.eq_iff.mp hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huvH
    · exact huvH.symm
  have hG'_conn : G'.Connected := hG.mono le_sup_left
  have hG_noIso : HasNoIsolatedEdge G := Connected.hasNoIsolatedEdge_of_three_le_card hG hCard
  have hG'_noIso : HasNoIsolatedEdge G' :=
    Connected.hasNoIsolatedEdge_of_three_le_card hG'_conn hCard
  refine ⟨u, v, huv_ne, hadjG, huvH, hGG'_lt, hG'H, hG'_conn, fun {_} ↦ ?_⟩
  exact augmentedSomborIndex_lt_sup_fromEdgeSet hG_noIso huv_ne hadjG hG'_noIso

private lemma augmentedSomborIndex_le_of_connected_card_sdiff {V : Type*} [Fintype V]
    {H : SimpleGraph V} [instH : DecidableRel H.Adj] (hCard : 3 ≤ Fintype.card V) :
    ∀ (m : ℕ) {G : SimpleGraph V} [DecidableRel G.Adj],
      G ≤ H → G.Connected → (H.edgeSet \ G.edgeSet).ncard ≤ m →
        augmentedSomborIndex G ≤ augmentedSomborIndex H := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro G instG hGH hG hm
    rcases eq_or_lt_of_le hGH with rfl | hGH_lt
    · exact (augmentedSomborIndex_congr_decidable G instG instH).le
    · obtain ⟨u, v, huv_ne, hadjG, huvH, _, hG'H, hG'_conn, hlt_step⟩ :=
        exists_edge_sup_fromEdgeSet_of_lt hGH_lt hG hCard
      classical
      let G' := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
      have hssub : H.edgeSet \ G'.edgeSet ⊂ H.edgeSet \ G.edgeSet := by
        refine Set.ssubset_iff_subset_ne.mpr
          ⟨Set.sdiff_subset_sdiff_right (edgeSet_mono le_sup_left), fun heq ↦ ?_⟩
        have hmem : s(u, v) ∈ H.edgeSet \ G.edgeSet := ⟨huvH, hadjG⟩
        rw [← heq] at hmem
        exact hmem.2 (Or.inr ⟨Set.mem_singleton _, huv_ne⟩)
      have hcard_lt : (H.edgeSet \ G'.edgeSet).ncard < m :=
        (Set.ncard_lt_ncard hssub (Set.toFinite _)).trans_le hm
      have hle_tail := ih (H.edgeSet \ G'.edgeSet).ncard hcard_lt hG'H hG'_conn le_rfl
      exact (hlt_step.trans_le hle_tail).le

/-- Monotonicity of `SimpleGraph.augmentedSomborIndex` under spanning subgraph
inclusion when the smaller graph is connected on at least `3` vertices. -/
theorem Connected.augmentedSomborIndex_le_of_le {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hGH : G ≤ H) (hG : G.Connected)
    (hCard : 3 ≤ Fintype.card V) : augmentedSomborIndex G ≤ augmentedSomborIndex H :=
  augmentedSomborIndex_le_of_connected_card_sdiff hCard (H.edgeSet \ G.edgeSet).ncard
    hGH hG le_rfl

/-- Strict monotonicity of `SimpleGraph.augmentedSomborIndex` under proper spanning
subgraph inclusion when the smaller graph is connected on at least `3` vertices. -/
theorem Connected.augmentedSomborIndex_lt_of_lt {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hGH : G < H) (hG : G.Connected)
    (hCard : 3 ≤ Fintype.card V) : augmentedSomborIndex G < augmentedSomborIndex H := by
  classical
  obtain ⟨u, v, _, _, _, _, hG'H, hG'_conn, hlt_step⟩ :=
    exists_edge_sup_fromEdgeSet_of_lt hGH hG hCard
  exact hlt_step.trans_le (Connected.augmentedSomborIndex_le_of_le hG'H hG'_conn hCard)

end EdgeDeletionTheorem

/-! ### 5. Concrete Non-Vacuity and Counterexample Witnesses -/

section Witnesses

/-- Positive witness: `cycleGraph 4` has no isolated edge. -/
theorem hasNoIsolatedEdge_cycleGraph_four : HasNoIsolatedEdge (cycleGraph 4) :=
  Connected.hasNoIsolatedEdge_of_three_le_card (connected_cycleGraph_add_one (n := 3)) (by decide)

/-- Positive witness: deleting an edge from `cycleGraph 4` leaves `P_4`, which has no isolated
edge. -/
theorem hasNoIsolatedEdge_cycleGraph_four_deleteEdge :
    HasNoIsolatedEdge ((cycleGraph 4).deleteEdges {s((0 : Fin 4), 3)}) := by
  rw [hasNoIsolatedEdge_iff_not_deg_one]
  decide

/-- Concrete edge-deletion witness: deleting the edge `s(0, 3)` from `cycleGraph 4` strictly
lowers `SimpleGraph.augmentedSomborIndex`. -/
theorem augmentedSomborIndex_cycleGraph_four_deleteEdge_lt :
    augmentedSomborIndex ((cycleGraph 4).deleteEdges {s((0 : Fin 4), 3)}) <
      augmentedSomborIndex (cycleGraph 4) := by
  have hadj : (cycleGraph 4).Adj 0 3 := by decide
  exact augmentedSomborIndex_deleteEdges_lt hasNoIsolatedEdge_cycleGraph_four hadj
    hasNoIsolatedEdge_cycleGraph_four_deleteEdge

/-- Concrete witness on `Fin 4`: `pathGraph 4` has strictly smaller
`SimpleGraph.augmentedSomborIndex` than `cycleGraph 4`. -/
theorem augmentedSomborIndex_pathGraph_four_lt_cycleGraph_four :
    augmentedSomborIndex (pathGraph 4) < augmentedSomborIndex (cycleGraph 4) := by
  have hlt : pathGraph 4 < cycleGraph 4 := by
    refine lt_of_le_of_ne pathGraph_le_cycleGraph fun heq ↦ ?_
    have h03 : (cycleGraph 4).Adj 0 3 := by decide
    rw [← heq] at h03
    exact absurd h03 (by decide)
  exact Connected.augmentedSomborIndex_lt_of_lt hlt (connected_pathGraph_add_one (n := 3))
    (by decide)

/-- Concrete witness on `Fin 3`: `pathGraph 3 < ⊤` implies
`augmentedSomborIndex (pathGraph 3) < augmentedSomborIndex (⊤ : SimpleGraph (Fin 3))`. -/
theorem augmentedSomborIndex_pathGraph_three_lt_top :
    augmentedSomborIndex (pathGraph 3) < augmentedSomborIndex (⊤ : SimpleGraph (Fin 3)) := by
  have hlt : pathGraph 3 < (⊤ : SimpleGraph (Fin 3)) := by
    refine lt_of_le_of_ne le_top fun heq ↦ ?_
    have h02 : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by decide
    rw [← heq] at h02
    exact absurd h02 (by decide)
  exact Connected.augmentedSomborIndex_lt_of_lt hlt (connected_pathGraph_add_one (n := 2))
    (by decide)

/-- Sharpness counterexample: the derivative lower bound for `x ≥ 2` fails at `x = 1.1` and
`y = 2`, illustrating why the `d_i = 2` step cannot apply that bound directly at `ξ ∈ (1, 2)`. -/
theorem not_augmentedSomborDeriv_gt_at_one_point_one_two :
    ¬ (((11 / 10 : ℝ) ^ 2 + 2 * (11 / 10) * 2 - 2 ^ 2 - 4 * (11 / 10)) /
          (((11 / 10 : ℝ) + 2 - 2) ^ ((3 : ℝ) / 2) * Real.sqrt ((11 / 10 : ℝ) ^ 2 + 2 ^ 2)) >
        -(1 / Real.sqrt (11 / 10))) := by
  have hnum : (11 / 10 : ℝ) ^ 2 + 2 * (11 / 10) * 2 - 2 ^ 2 - 4 * (11 / 10) = -(279 / 100) := by
    norm_num
  have hsum : (11 / 10 : ℝ) + 2 - 2 = 11 / 10 := by norm_num
  have hsq : (11 / 10 : ℝ) ^ 2 + 2 ^ 2 = 521 / 100 := by norm_num
  rw [hnum, hsum, hsq, rpow_three_halves (by norm_num)]
  have hs1 : 0 < Real.sqrt (11 / 10 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : 0 < Real.sqrt (521 / 100 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hden_pos : 0 < (11 / 10 : ℝ) * Real.sqrt (11 / 10) * Real.sqrt (521 / 100) := by positivity
  have hsq_lt : ((11 / 10 : ℝ) * Real.sqrt (521 / 100)) ^ 2 < (279 / 100 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hcmp : (11 / 10 : ℝ) * Real.sqrt (521 / 100) < 279 / 100 :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq_lt
  intro hgt
  have hmul :
      -(279 / 100 : ℝ) / ((11 / 10 : ℝ) * Real.sqrt (11 / 10) * Real.sqrt (521 / 100)) *
        (Real.sqrt (11 / 10) * ((11 / 10 : ℝ) * Real.sqrt (11 / 10) * Real.sqrt (521 / 100))) >
      -(1 / Real.sqrt (11 / 10)) *
        (Real.sqrt (11 / 10) * ((11 / 10 : ℝ) * Real.sqrt (11 / 10) * Real.sqrt (521 / 100))) :=
    mul_lt_mul_of_pos_right hgt (mul_pos hs1 hden_pos)
  have h1 :
      -(279 / 100 : ℝ) / ((11 / 10 : ℝ) * Real.sqrt (11 / 10) * Real.sqrt (521 / 100)) *
        (Real.sqrt (11 / 10) * ((11 / 10 : ℝ) * Real.sqrt (11 / 10) * Real.sqrt (521 / 100))) =
      -(279 / 100 : ℝ) * Real.sqrt (11 / 10) := by
    field_simp [hden_pos.ne']
  have h2 :
      -(1 / Real.sqrt (11 / 10)) *
        (Real.sqrt (11 / 10) * ((11 / 10 : ℝ) * Real.sqrt (11 / 10) * Real.sqrt (521 / 100))) =
      -((11 / 10 : ℝ) * Real.sqrt (521 / 100)) * Real.sqrt (11 / 10) := by
    field_simp [hs1.ne']
  rw [h1, h2] at hmul
  have h3 : (11 / 10 : ℝ) * Real.sqrt (521 / 100) * Real.sqrt (11 / 10) <
      (279 / 100 : ℝ) * Real.sqrt (11 / 10) := mul_lt_mul_of_pos_right hcmp hs1
  linarith

end Witnesses

end Papers.arxiv_2512_00618
