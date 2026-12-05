module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiping Liu, Heng Zhang, "Monotonic
   normalized heat diffusion for distance-regular graphs with classical parameters of diameter
   $3$", arXiv:2505.04314, https://arxiv.org/abs/2505.04314, DOI:
   https://doi.org/10.1007/s00373-025-02969-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04314.FourEigenvalues
public import Papers.arxiv_2505_04314.DiameterThree

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotonic Normalized Heat Diffusion for Diameter-Three Classical Parameters with $b \le -2$

This module formalizes Section 4.2 of Liu and Zhang (`arXiv:2505.04314`), establishing the
nonnegativity of the diagonal-off-diagonal spectral expressions $\Delta_1, \Delta_2, \Delta_3$,
the pairwise Wronskian sign estimates on $\Delta_{12}$ and $\Delta_{23}$ across distances
$1, 2, 3$, and monotonic normalized heat diffusion for every distance-regular graph with classical
parameters $(3, b, \alpha, \beta)$ satisfying $b \le -2$, under standard Lean axioms.

## Main declarations

- `spectralDelta_nonneg_of_b_le_neg_two`: nonnegativity of $\Delta_1(u, v)$, $\Delta_2(u, v)$,
  and $\Delta_3(u, v)$ for all distinct vertices $u \ne v$ when $b \le -2$.
- `spectralWronskian_two_three_nonneg_of_dist_three_of_b_le_neg_two`,
  `spectralWronskian_one_two_nonneg_of_dist_two_of_b_le_neg_two`,
  `spectralWronskian_one_two_nonneg_of_dist_one_of_b_le_neg_two`,
  `spectralWronskian_estimates_of_b_le_neg_two`: nonnegativity of $\Delta_{12}(u, v)$ at
  distances $1, 2$ and $\Delta_{23}(u, v)$ at distance $3$ when $b \le -2$.
- `hasMonotonicNormalizedHeatDiffusion_of_hasClassicalParameters_three_of_le_neg_two`:
  monotonic normalized heat diffusion for all distance-regular graphs with classical parameters
  $(3, b, \alpha, \beta)$ and $b \le -2$.

## Source correspondence

Corresponds to `main.tex` (`L1235-1474`):
- `\label{sec6}`, `\label{-di}` (`main.tex:1235-1292`): `spectralDelta_nonneg_of_b_le_neg_two`.
- `\label{-dij}`, `\label{eq:delta12Case2final}`
  (`main.tex:1324-1406`): `valency_mul_one_add_bVal_two_div_cVal_three`,
  `scaledWronskian_one_two_dist_two_eq_of_b_le_neg_two`,
  `neg_cVal_two_div_bVal_one_mul_scaledWronskian_dist_one_eq_of_b_le_neg_two`,
  `spectralWronskian_two_three_nonneg_of_dist_three_of_b_le_neg_two`,
  `spectralWronskian_one_two_nonneg_of_dist_two_of_b_le_neg_two`,
  `spectralWronskian_one_two_nonneg_of_dist_one_of_b_le_neg_two`,
  `spectralWronskian_estimates_of_b_le_neg_two`.
- Proof of Theorem `\ref{thm1}` in case $b \le -2$ (`main.tex:1471-1473`):
  `hasMonotonicNormalizedHeatDiffusion_of_hasClassicalParameters_three_of_le_neg_two`.

## Formalization Notes

None.
-/

public section

open SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2505_04314

/-! ### 1. Parameter Sign Helpers and Nonnegativity of $\Delta_1, \Delta_2, \Delta_3$ -/

private lemma neg_base_quadratic_factors_pos {b α β : ℝ} (hb : b ≤ -2) (hα : α < -1)
    (hlow : 1 ≤ 1 + (1 + b) * α) (hhigh : 1 + (1 + b) * α ≤ β) :
    0 < 1 + b + b ^ 2 ∧ 0 < b + b ^ 2 ∧ 0 < (1 + b) * (1 + α) ∧ 1 ≤ β ∧
      0 < β - α ∧ 0 < 1 + α + b * α ∧ 1 ≤ β - b * α - α ∧
      0 < 1 + α + b * α + b ^ 2 * β := by
  have h1bb2 : 0 < 1 + b + b ^ 2 := by nlinarith [sq_nonneg (b + 2)]
  have hbb2 : 0 < b + b ^ 2 := by nlinarith [sq_nonneg (b + 2)]
  have hc2 : 0 < (1 + b) * (1 + α) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hb2β : 0 < b ^ 2 * β := mul_pos (by nlinarith) (by linarith [hlow.trans hhigh])
  exact ⟨h1bb2, hbb2, hc2, hlow.trans hhigh, by linarith, by linarith, by linarith, by linarith⟩

private lemma delta_one_factors_pos_of_b_le_neg_two {b α β : ℝ} (hb : b ≤ -2) (hα : α < -1)
    (hlow : 1 ≤ 1 + (1 + b) * α) (hhigh : 1 + (1 + b) * α ≤ β) :
    0 < (classicalGamma3 b α β - (1 + b + b ^ 2) * β - 1) *
          (classicalGamma1 b α β - (1 + b + b ^ 2) * β - 1) +
          (1 + b + b ^ 2) * β - (-1 + b * α + b ^ 2 * α + β) - 1 ∧
      0 < (classicalGamma3 b α β - (1 + b + b ^ 2) * β) *
            (classicalGamma1 b α β - (1 + b + b ^ 2) * β) +
            (1 + b + b ^ 2) * β - (1 + b) * (1 + α) := by
  obtain ⟨h1bb2, hbb2, _, hβ, hβα, _, _, _⟩ :=
    neg_base_quadratic_factors_pos hb hα hlow hhigh
  simp only [classicalGamma1_apply, classicalGamma3_apply]
  refine ⟨?_, ?_⟩
  · rw [show ((1 + b + b ^ 2) * (1 + β) - (1 + b + b ^ 2) * β - 1) *
        (1 + α + b * α + b ^ 2 * β - (1 + b + b ^ 2) * β - 1) +
        (1 + b + b ^ 2) * β - (-1 + b * α + b ^ 2 * α + β) - 1 =
        (-b) * (b + b ^ 2) * (β - α) by ring]
    exact mul_pos (mul_pos (by linarith) hbb2) hβα
  · rw [show ((1 + b + b ^ 2) * (1 + β) - (1 + b + b ^ 2) * β) *
        (1 + α + b * α + b ^ 2 * β - (1 + b + b ^ 2) * β) +
        (1 + b + b ^ 2) * β - (1 + b) * (1 + α) =
        b * (b + (1 + b) ^ 2 * α - (1 + b + b ^ 2) * β) by ring]
    have hsq_neg : (1 + b) ^ 2 * α ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1 + b)) (by linarith)
    have hprod_pos : 0 < (1 + b + b ^ 2) * β := mul_pos h1bb2 (by linarith)
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

private lemma delta_two_factors_neg_of_b_le_neg_two {b α β : ℝ} (hb : b ≤ -2) (hα : α < -1)
    (hlow : 1 ≤ 1 + (1 + b) * α) (hhigh : 1 + (1 + b) * α ≤ β) :
    (classicalGamma2 b α β - (1 + b + b ^ 2) * β - 1) *
        (classicalGamma1 b α β - (1 + b + b ^ 2) * β - 1) +
        (1 + b + b ^ 2) * β - (-1 + b * α + b ^ 2 * α + β) - 1 < 0 ∧
      (classicalGamma2 b α β - (1 + b + b ^ 2) * β) *
          (classicalGamma1 b α β - (1 + b + b ^ 2) * β) +
          (1 + b + b ^ 2) * β < 0 := by
  obtain ⟨_, _, _, hβ, hβα, _, hβbα, _⟩ :=
    neg_base_quadratic_factors_pos hb hα hlow hhigh
  simp only [classicalGamma1_apply, classicalGamma2_apply]
  refine ⟨?_, ?_⟩
  · rw [show ((1 + b) * (1 + α + b * β) - (1 + b + b ^ 2) * β - 1) *
        (1 + α + b * α + b ^ 2 * β - (1 + b + b ^ 2) * β - 1) +
        (1 + b + b ^ 2) * β - (-1 + b * α + b ^ 2 * α + β) - 1 =
        (1 + b) * (β - α) * (β - b * α - α) by ring]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hβα) (by linarith)
  · rw [show ((1 + b) * (1 + α + b * β) - (1 + b + b ^ 2) * β) *
        (1 + α + b * α + b ^ 2 * β - (1 + b + b ^ 2) * β) + (1 + b + b ^ 2) * β =
        (1 + b) * (β * (β - b * α - α) - (1 + α) * (β - b * α - α - 1)) by ring]
    have hterm1 : 0 < β * (β - b * α - α) := mul_pos (by linarith) (by linarith)
    have hterm2 : (1 + α) * (β - b * α - α - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

private lemma delta_three_factors_pos_of_b_le_neg_two {b α β : ℝ} (hb : b ≤ -2) (hα : α < -1)
    (hlow : 1 ≤ 1 + (1 + b) * α) (hhigh : 1 + (1 + b) * α ≤ β) :
    0 < (classicalGamma2 b α β - (1 + b + b ^ 2) * β - 1) *
          (classicalGamma3 b α β - (1 + b + b ^ 2) * β - 1) +
          (1 + b + b ^ 2) * β - (-1 + b * α + b ^ 2 * α + β) - 1 ∧
      0 < (classicalGamma2 b α β - (1 + b + b ^ 2) * β) *
            (classicalGamma3 b α β - (1 + b + b ^ 2) * β) +
            (1 + b + b ^ 2) * β - (1 + b) * (1 + α) := by
  obtain ⟨_, hbb2, hc2, _, _, _, _, _⟩ :=
    neg_base_quadratic_factors_pos hb hα hlow hhigh
  simp only [classicalGamma2_apply, classicalGamma3_apply]
  refine ⟨?_, ?_⟩
  · rw [show ((1 + b) * (1 + α + b * β) - (1 + b + b ^ 2) * β - 1) *
        ((1 + b + b ^ 2) * (1 + β) - (1 + b + b ^ 2) * β - 1) +
        (1 + b + b ^ 2) * β - (-1 + b * α + b ^ 2 * α + β) - 1 =
        b ^ 2 * ((1 + b) * (1 + α)) by ring]
    exact mul_pos (by nlinarith) hc2
  · rw [show ((1 + b) * (1 + α + b * β) - (1 + b + b ^ 2) * β) *
        ((1 + b + b ^ 2) * (1 + β) - (1 + b + b ^ 2) * β) +
        (1 + b + b ^ 2) * β - (1 + b) * (1 + α) =
        (1 + b) * (1 + α) * (b + b ^ 2) by ring]
    exact mul_pos hc2 hbb2

private lemma wronskian_case_two_bracket_eq (b α β : ℝ) :
    (1 + b + b ^ 2) * (b * β - 1) * (1 + α + b * α) +
        ((1 + α) * (1 + b + b ^ 2) + b * (α + b * β)) * ((α - β) * (1 + b) + 1) =
      (α + b * α - β) * (1 + b) * (1 + α + b * α + b ^ 2 * β) := by
  ring

private lemma nonneg_of_card_mul_div_nonpos {n w s : ℝ} (hn : 0 < n) (hs : s < 0)
    (hq : n * w / s ≤ 0) : 0 ≤ w := by
  have hnw : 0 ≤ n * w := by
    have hmul : 0 ≤ (n * w / s) * s := mul_nonneg_of_nonpos_of_nonpos hq hs.le
    rwa [div_mul_cancel₀ _ hs.ne] at hmul
  exact nonneg_of_mul_nonneg_right hnw hn

private lemma wronskian_prefix_neg_of_b_le_neg_two {b α β : ℝ} (hb : b ≤ -2) (hβ : 1 ≤ β)
    (hβα : 0 < β - α) (h1bα : 0 < 1 + α + b * α) :
    b * β * (α - β) * (1 + b) / (1 + α + b * α) < 0 :=
  div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by linarith))
      (by linarith))
    h1bα

private lemma lagrangeCoeff_scale_one_two_neg {μ₁ μ₂ μ₃ : ℝ} (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃) :
    lagrangeCoeff μ₁ μ₂ μ₃ * lagrangeCoeff μ₂ μ₁ μ₃ * (μ₂ - μ₁) < 0 :=
  mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (lagrangeCoeff_pos_of_lt h12 (h12.trans h23))
      (lagrangeCoeff_comm μ₂ μ₁ μ₃ ▸ lagrangeCoeff_neg_of_between h12 h23))
    (sub_pos.mpr h12)

private lemma dist_trichotomy_of_isDistanceRegular_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} {arr : IntersectionArray 3}
    (hDR : G.IsDistanceRegular d 3 arr) {u v : V} (huv : u ≠ v) :
    G.dist u v = 1 ∨ G.dist u v = 2 ∨ G.dist u v = 3 := by
  have h0 : G.dist u v ≠ 0 := mt hDR.connected.dist_eq_zero_iff.mp huv
  have hle : G.dist u v ≤ 3 :=
    hDR.diam_eq ▸ dist_le_diam (hDR.ediam_eq ▸ ENat.natCast_ne_top 3)
  omega

/-- Classical diameter-`3` parametric identity for $d (1 + b_2 / c_3)$ in terms of $(b, \alpha,
\beta)$. -/
theorem valency_mul_one_add_bVal_two_div_cVal_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : ℕ} {b α β : ℝ} {arr : IntersectionArray 3} (hDR : G.IsDistanceRegular d 3 arr)
    (hCl : IsClassicalParameterArray 3 b α β arr) :
    (d : ℝ) * (1 + (arr.bVal 2 : ℝ) / (arr.cVal 3 : ℝ)) =
      β * (((1 + α) * (1 + b + b ^ 2) + b * (α + b * β)) / (1 + α + b * α)) := by
  have hG := hasClassicalParameters_iff.mpr ⟨d, arr, hDR, hCl⟩
  have h1bα : 1 + α + b * α ≠ 0 := (pos_one_add_alpha_add_b_mul_alpha hG).ne'
  have h1bb2 : 1 + b + b ^ 2 ≠ 0 := by nlinarith [sq_nonneg (b + 1 / 2)]
  have hint := classicalDiam3_intersection_numbers hDR hCl
  rw [hint.1, hint.2.2.2.1, hint.2.2.2.2.2.2.2.2.1,
    show 1 + α * (1 + b) = 1 + α + b * α by ring]
  field_simp [h1bα, h1bb2]
  ring

section GraphEstimates

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- On a distance-regular graph with classical parameters `(3, b, α, β)` where `b ≤ -2` and
ordered nonzero Laplacian eigenvalues `0 < μ₁ < μ₂ < μ₃`, one has
`0 ≤ Δ₁(u, v)`, `0 ≤ Δ₂(u, v)`, and `0 ≤ Δ₃(u, v)` for all distinct vertices `u ≠ v`. -/
theorem spectralDelta_nonneg_of_b_le_neg_two {b α β μ₁ μ₂ μ₃ : ℝ}
    (hG : G.HasClassicalParameters 3 b α β) (hb : b ≤ -2)
    (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) {u v : V} (huv : u ≠ v) :
    0 ≤ spectralDelta G μ₁ u v ∧ 0 ≤ spectralDelta G μ₂ u v ∧ 0 ≤ spectralDelta G μ₃ u v := by
  obtain ⟨_, hneg_b, hlow, hhigh⟩ := classicalDiam3_param_bounds hG
  have hα : α < -1 := hneg_b hb
  obtain ⟨d, arr, hDR, hCl⟩ := hasClassicalParameters_iff.mp hG
  obtain ⟨hd, _, _, _, _, _, _, hc2, _, _, ha1, _, _⟩ :=
    classicalDiam3_intersection_numbers hDR hCl
  have hc2_nn : (0 : ℝ) ≤ (arr.cVal 2 : ℝ) := Nat.cast_nonneg _
  have hC1 : 0 < lagrangeCoeff μ₁ μ₂ μ₃ := lagrangeCoeff_pos_of_lt h12 (h12.trans h23)
  have hC2 : lagrangeCoeff μ₂ μ₁ μ₃ < 0 :=
    lagrangeCoeff_comm μ₂ μ₁ μ₃ ▸ lagrangeCoeff_neg_of_between h12 h23
  have hC3 : 0 < lagrangeCoeff μ₃ μ₁ μ₂ := lagrangeCoeff_pos_of_gt (h12.trans h23) h23
  have hspec2 : G.lapSpectrumFinset = {0, μ₂, μ₁, μ₃} := by rw [hspec]; ext x; simp; tauto
  have hspec3 : G.lapSpectrumFinset = {0, μ₃, μ₁, μ₂} := by rw [hspec]; ext x; simp; tauto
  have hΔ1_eq := spectralDelta_of_isDistanceRegular hDR (ne_of_gt h01)
    (ne_of_gt (h01.trans h12)) (ne_of_gt ((h01.trans h12).trans h23))
    (ne_of_lt h12) (ne_of_lt (h12.trans h23)) (ne_of_lt h23) hspec u v
  have hΔ2_eq := spectralDelta_of_isDistanceRegular hDR (ne_of_gt (h01.trans h12))
    (ne_of_gt h01) (ne_of_gt ((h01.trans h12).trans h23))
    (ne_of_gt h12) (ne_of_lt h23) (ne_of_lt (h12.trans h23)) hspec2 u v
  have hΔ3_eq := spectralDelta_of_isDistanceRegular hDR
    (ne_of_gt ((h01.trans h12).trans h23)) (ne_of_gt h01) (ne_of_gt (h01.trans h12))
    (ne_of_gt (h12.trans h23)) (ne_of_gt h23) (ne_of_lt h12) hspec3 u v
  obtain ⟨rfl, rfl, rfl⟩ := (eq_classicalGamma_of_ordered_lapSpectrum hG h01 h12 h23 hspec).2 hb
  obtain ⟨hf1_1, hf1_2⟩ := delta_one_factors_pos_of_b_le_neg_two hb hα hlow hhigh
  obtain ⟨hf2_1, hf2_3⟩ := delta_two_factors_neg_of_b_le_neg_two hb hα hlow hhigh
  obtain ⟨hf3_1, hf3_2⟩ := delta_three_factors_pos_of_b_le_neg_two hb hα hlow hhigh
  rcases dist_trichotomy_of_isDistanceRegular_three hDR huv with hdist | hdist | hdist
  · rw [hΔ1_eq.1 hdist, hΔ2_eq.1 hdist, hΔ3_eq.1 hdist, hd, ha1]
    exact ⟨mul_nonneg hC1.le hf1_1.le, mul_nonneg_of_nonpos_of_nonpos hC2.le hf2_1.le,
      mul_nonneg hC3.le hf3_1.le⟩
  · rw [hΔ1_eq.2.1 hdist, hΔ2_eq.2.1 hdist, hΔ3_eq.2.1 hdist, hd]
    refine ⟨by rw [hc2]; exact mul_nonneg hC1.le hf1_2.le,
      mul_nonneg_of_nonpos_of_nonpos hC2.le (by linarith),
      by rw [hc2]; exact mul_nonneg hC3.le hf3_2.le⟩
  · have hge3 : 3 ≤ G.dist u v := hdist.ge
    rw [hΔ1_eq.2.2 hge3, hΔ2_eq.2.2 hge3, hΔ3_eq.2.2 hge3, hd]
    have hc2_nn' : 0 ≤ (1 + b) * (1 + α) := hc2 ▸ hc2_nn
    exact ⟨mul_nonneg hC1.le (by linarith), mul_nonneg_of_nonpos_of_nonpos hC2.le hf2_3.le,
      mul_nonneg hC3.le (by linarith)⟩

/-! ### 2. Pairwise Spectral Wronskian Sign Estimates for $b \le -2$ -/

/-- Parametric factorization of the distance-`2` scaled spectral Wronskian
$\frac{n \Delta_{12}(u, v)}{C_1 C_2 (\mu_2 - \mu_1)}$ when $b \le -2$. -/
theorem scaledWronskian_one_two_dist_two_eq_of_b_le_neg_two {d : ℕ} {b α β μ₁ μ₂ μ₃ : ℝ}
    {arr : IntersectionArray 3} (hDR : G.IsDistanceRegular d 3 arr)
    (hCl : IsClassicalParameterArray 3 b α β arr) (hb : b ≤ -2)
    (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) :
    (d : ℝ) * μ₃ * (μ₃ - d - 1) -
        (((Fintype.card V : ℝ) - 1) * μ₃ - (Fintype.card V : ℝ) * d) * (arr.cVal 2 : ℝ) =
      b * β * (α - β) * (1 + b) / (1 + α + b * α) *
        (α + b * α - β) * (1 + b) * (1 + α + b * α + b ^ 2 * β) := by
  have hG := hasClassicalParameters_iff.mpr ⟨d, arr, hDR, hCl⟩
  have h1bα : 1 + α + b * α ≠ 0 := (pos_one_add_alpha_add_b_mul_alpha hG).ne'
  obtain ⟨hd, _, _, _, _, _, _, hc2, _, _, _, _, _⟩ := classicalDiam3_intersection_numbers hDR hCl
  have hμ3 : μ₃ = 1 + α + b * α + b ^ 2 * β := by
    rw [((eq_classicalGamma_of_ordered_lapSpectrum hG h01 h12 h23 hspec).2 hb).2.2,
      classicalGamma1_apply]
  have hn_c2 : ((Fintype.card V : ℝ) - 1 - d) * (arr.cVal 2 : ℝ) =
      (1 + b) * b * (β - α) * ((d : ℝ) * (1 + (arr.bVal 2 : ℝ) / (arr.cVal 3 : ℝ))) := by
    rw [hc2]; linear_combination (1 + b) * card_sub_one_mul_one_add_alpha hDR hCl
  have hsplit : (d : ℝ) * μ₃ * (μ₃ - d - 1) -
        (((Fintype.card V : ℝ) - 1) * μ₃ - (Fintype.card V : ℝ) * d) * (arr.cVal 2 : ℝ) =
      ((d : ℝ) * μ₃ - (d : ℝ) * (arr.cVal 2 : ℝ) -
          ((Fintype.card V : ℝ) - 1 - d) * (arr.cVal 2 : ℝ)) * (μ₃ - d - 1) -
        ((Fintype.card V : ℝ) - 1 - d) * (arr.cVal 2 : ℝ) := by ring
  rw [hsplit, hn_c2, valency_mul_one_add_bVal_two_div_cVal_three hDR hCl, hd, hc2, hμ3]
  have hinter :
      (((1 + b + b ^ 2) * β) * (1 + α + b * α + b ^ 2 * β) -
          ((1 + b + b ^ 2) * β) * ((1 + b) * (1 + α)) - (1 + b) * b * (β - α) *
            (β * (((1 + α) * (1 + b + b ^ 2) + b * (α + b * β)) / (1 + α + b * α)))) *
          (1 + α + b * α + b ^ 2 * β - (1 + b + b ^ 2) * β - 1) - (1 + b) * b * (β - α) *
          (β * (((1 + α) * (1 + b + b ^ 2) + b * (α + b * β)) / (1 + α + b * α))) =
      b * β * (α - β) * (1 + b) / (1 + α + b * α) *
        ((1 + b + b ^ 2) * (b * β - 1) * (1 + α + b * α) +
          ((1 + α) * (1 + b + b ^ 2) + b * (α + b * β)) * ((α - β) * (1 + b) + 1)) := by
    field_simp [h1bα]; ring
  rw [hinter, wronskian_case_two_bracket_eq]; ring

/-- Parametric factorization of $\frac{-c_2}{b_1}$ times the distance-`1` scaled spectral
Wronskian $\frac{n \Delta_{12}(u, v)}{C_1 C_2 (\mu_2 - \mu_1)}$ when $b \le -2$. -/
theorem neg_cVal_two_div_bVal_one_mul_scaledWronskian_dist_one_eq_of_b_le_neg_two
    {d : ℕ} {b α β μ₁ μ₂ μ₃ : ℝ} {arr : IntersectionArray 3}
    (hDR : G.IsDistanceRegular d 3 arr) (hCl : IsClassicalParameterArray 3 b α β arr)
    (hb : b ≤ -2) (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) :
    (-(arr.cVal 2 : ℝ) / (arr.bVal 1 : ℝ)) *
        (-((Fintype.card V : ℝ) - 1 - d) * μ₃ * (μ₃ - d - 1) +
          (((Fintype.card V : ℝ) - 1) * μ₃ - (Fintype.card V : ℝ) * d) * (arr.bVal 1 : ℝ)) =
      (b * β * (α - β) * (1 + b) / (1 + α + b * α)) *
        (α + b * α - β) * (1 + α + b * α + b ^ 2 * β) := by
  have hG := hasClassicalParameters_iff.mpr ⟨d, arr, hDR, hCl⟩
  have h1bα : 1 + α + b * α ≠ 0 := (pos_one_add_alpha_add_b_mul_alpha hG).ne'
  have h1bb2 : 1 + b + b ^ 2 ≠ 0 := by nlinarith [sq_nonneg (b + 1 / 2)]
  have hb1_ne : (arr.bVal 1 : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hDR.bVal_pos (by omega)))
  obtain ⟨hd, _, hb1, hb2, _, _, _, hc2, hc3_raw, _, _, _, _⟩ :=
    classicalDiam3_intersection_numbers hDR hCl
  have hc3 : (arr.cVal 3 : ℝ) = (1 + b + b ^ 2) * (1 + α + b * α) := by rw [hc3_raw]; ring
  have hμ3 : μ₃ = 1 + α + b * α + b ^ 2 * β := by
    rw [((eq_classicalGamma_of_ordered_lapSpectrum hG h01 h12 h23 hspec).2 hb).2.2,
      classicalGamma1_apply]
  have hn_ratio : ((Fintype.card V : ℝ) - 1 - d) * ((arr.cVal 2 : ℝ) / (arr.bVal 1 : ℝ)) =
      (d : ℝ) * (1 + (arr.bVal 2 : ℝ) / (arr.cVal 3 : ℝ)) := by
    rw [← mul_div_assoc, div_eq_iff hb1_ne, hc2, hb1]
    linear_combination (1 + b) * card_sub_one_mul_one_add_alpha hDR hCl
  have hrel : (-(arr.cVal 2 : ℝ) / (arr.bVal 1 : ℝ)) *
        (-((Fintype.card V : ℝ) - 1 - d) * μ₃ * (μ₃ - d - 1) +
          (((Fintype.card V : ℝ) - 1) * μ₃ - (Fintype.card V : ℝ) * d) * (arr.bVal 1 : ℝ)) =
      ((d : ℝ) * μ₃ * (μ₃ - d - 1) -
          (((Fintype.card V : ℝ) - 1) * μ₃ - (Fintype.card V : ℝ) * d) * (arr.cVal 2 : ℝ)) +
        (d : ℝ) * μ₃ * (μ₃ - d - 1) * ((arr.bVal 2 : ℝ) / (arr.cVal 3 : ℝ)) := by
    have h1 : (-(arr.cVal 2 : ℝ) / (arr.bVal 1 : ℝ)) *
        (-((Fintype.card V : ℝ) - 1 - d) * μ₃ * (μ₃ - d - 1) +
          (((Fintype.card V : ℝ) - 1) * μ₃ - (Fintype.card V : ℝ) * d) * (arr.bVal 1 : ℝ)) =
        (((Fintype.card V : ℝ) - 1 - d) * ((arr.cVal 2 : ℝ) / (arr.bVal 1 : ℝ))) *
          μ₃ * (μ₃ - d - 1) -
          (((Fintype.card V : ℝ) - 1) * μ₃ - (Fintype.card V : ℝ) * d) * (arr.cVal 2 : ℝ) := by
      field_simp [hb1_ne]; ring
    rw [h1, hn_ratio]; ring
  have hb2c3_term : (d : ℝ) * μ₃ * (μ₃ - d - 1) * ((arr.bVal 2 : ℝ) / (arr.cVal 3 : ℝ)) =
      (b * β * (α - β) * (1 + b) / (1 + α + b * α)) *
        b * (β - α - b * α) * (1 + α + b * α + b ^ 2 * β) := by
    rw [hd, hb2, hc3, hμ3]; field_simp [h1bα, h1bb2]; ring
  rw [hrel, scaledWronskian_one_two_dist_two_eq_of_b_le_neg_two hDR hCl hb h01 h12 h23 hspec,
    hb2c3_term]; ring

/-- At distance `3`, the spectral Wronskian $\Delta_{23}(u, v)$ is nonnegative when $b \le -2$. -/
theorem spectralWronskian_two_three_nonneg_of_dist_three_of_b_le_neg_two {b α β μ₁ μ₂ μ₃ : ℝ}
    (hG : G.HasClassicalParameters 3 b α β) (hb : b ≤ -2)
    (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) {u v : V} (hdist : G.dist u v = 3) :
    0 ≤ spectralWronskian G μ₂ μ₃ u v := by
  have : Nonempty V := ⟨u⟩
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨_, _, _, hhigh⟩ := classicalDiam3_param_bounds hG
  obtain ⟨d, arr, hDR, hCl⟩ := hasClassicalParameters_iff.mp hG
  have hd : (d : ℝ) = (1 + b + b ^ 2) * β := (classicalDiam3_intersection_numbers hDR hCl).1
  have hμ1 : μ₁ = (1 + b) * (1 + α + b * β) := by
    rw [((eq_classicalGamma_of_ordered_lapSpectrum hG h01 h12 h23 hspec).2 hb).1,
      classicalGamma2_apply]
  have hspec23 : G.lapSpectrumFinset = {0, μ₂, μ₃, μ₁} := by rw [hspec]; ext x; simp; tauto
  have hscaled := (spectralWronskian_scaled_of_isDistanceRegular hDR
    (ne_of_gt (h01.trans h12)) (ne_of_gt ((h01.trans h12).trans h23)) (ne_of_gt h01)
    (ne_of_lt h23) (ne_of_gt h12) (ne_of_gt (h12.trans h23)) hspec23 u v).2.2 hdist.ge
  have hsc_neg : lagrangeCoeff μ₂ μ₃ μ₁ * lagrangeCoeff μ₃ μ₂ μ₁ * (μ₃ - μ₂) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (lagrangeCoeff_neg_of_between h12 h23)
      (lagrangeCoeff_pos_of_gt h23 (h12.trans h23))) (sub_pos.mpr h23)
  have hshift_neg : μ₁ - (d : ℝ) - 1 < 0 := by
    rw [hμ1, hd]
    linarith [show (1 + b) * (1 + α + b * β) - (1 + b + b ^ 2) * β - 1 =
        (1 + (1 + b) * α - β) + b - 1 by ring]
  have hrhs_le : (d : ℝ) * μ₁ * (μ₁ - d - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg d) h01.le) hshift_neg.le
  exact nonneg_of_card_mul_div_nonpos hn_pos hsc_neg (hscaled.trans_le hrhs_le)

/-- At distance `2`, the spectral Wronskian $\Delta_{12}(u, v)$ is nonnegative when $b \le -2$. -/
theorem spectralWronskian_one_two_nonneg_of_dist_two_of_b_le_neg_two {b α β μ₁ μ₂ μ₃ : ℝ}
    (hG : G.HasClassicalParameters 3 b α β) (hb : b ≤ -2)
    (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) {u v : V} (hdist : G.dist u v = 2) :
    0 ≤ spectralWronskian G μ₁ μ₂ u v := by
  have : Nonempty V := ⟨u⟩
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨_, hneg_b, hlow, hhigh⟩ := classicalDiam3_param_bounds hG
  obtain ⟨_, _, _, hβ, hβα, h1bα, hβbα, hγ1⟩ :=
    neg_base_quadratic_factors_pos hb (hneg_b hb) hlow hhigh
  obtain ⟨d, arr, hDR, hCl⟩ := hasClassicalParameters_iff.mp hG
  have hscaled := (spectralWronskian_scaled_of_isDistanceRegular hDR
    (ne_of_gt h01) (ne_of_gt (h01.trans h12)) (ne_of_gt ((h01.trans h12).trans h23))
    (ne_of_lt h12) (ne_of_lt (h12.trans h23)) (ne_of_lt h23) hspec u v).2.1 hdist
  have hK_neg := wronskian_prefix_neg_of_b_le_neg_two hb hβ hβα h1bα
  have hprod_neg : b * β * (α - β) * (1 + b) / (1 + α + b * α) *
      (α + b * α - β) * (1 + b) * (1 + α + b * α + b ^ 2 * β) < 0 :=
    mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hK_neg (by linarith)) (by linarith)) hγ1
  rw [scaledWronskian_one_two_dist_two_eq_of_b_le_neg_two hDR hCl hb h01 h12 h23 hspec] at hscaled
  exact nonneg_of_card_mul_div_nonpos hn_pos (lagrangeCoeff_scale_one_two_neg h12 h23)
    (hscaled.trans_le hprod_neg.le)

/-- At distance `1`, the spectral Wronskian $\Delta_{12}(u, v)$ is nonnegative when $b \le -2$. -/
theorem spectralWronskian_one_two_nonneg_of_dist_one_of_b_le_neg_two {b α β μ₁ μ₂ μ₃ : ℝ}
    (hG : G.HasClassicalParameters 3 b α β) (hb : b ≤ -2)
    (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) {u v : V} (hdist : G.dist u v = 1) :
    0 ≤ spectralWronskian G μ₁ μ₂ u v := by
  have : Nonempty V := ⟨u⟩
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨_, hneg_b, hlow, hhigh⟩ := classicalDiam3_param_bounds hG
  obtain ⟨_, _, _, hβ, hβα, h1bα, hβbα, hγ1⟩ :=
    neg_base_quadratic_factors_pos hb (hneg_b hb) hlow hhigh
  obtain ⟨d, arr, hDR, hCl⟩ := hasClassicalParameters_iff.mp hG
  have hscaled := (spectralWronskian_scaled_of_isDistanceRegular hDR
    (ne_of_gt h01) (ne_of_gt (h01.trans h12)) (ne_of_gt ((h01.trans h12).trans h23))
    (ne_of_lt h12) (ne_of_lt (h12.trans h23)) (ne_of_lt h23) hspec u v).1 hdist
  have hb1_pos : (0 : ℝ) < (arr.bVal 1 : ℝ) := Nat.cast_pos.mpr (hDR.bVal_pos (by omega))
  have hc2_pos : (0 : ℝ) < (arr.cVal 2 : ℝ) :=
    Nat.cast_pos.mpr (hDR.cVal_pos (by omega) (by omega))
  have hratio_neg : -(arr.cVal 2 : ℝ) / (arr.bVal 1 : ℝ) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos hc2_pos) hb1_pos
  have hK_neg := wronskian_prefix_neg_of_b_le_neg_two hb hβ hβα h1bα
  have hprod_pos : 0 < (b * β * (α - β) * (1 + b) / (1 + α + b * α)) *
      (α + b * α - β) * (1 + α + b * α + b ^ 2 * β) :=
    mul_pos (mul_pos_of_neg_of_neg hK_neg (by linarith)) hγ1
  have hmul_pos : 0 < (-(arr.cVal 2 : ℝ) / (arr.bVal 1 : ℝ)) *
      ((Fintype.card V : ℝ) * spectralWronskian G μ₁ μ₂ u v /
        (lagrangeCoeff μ₁ μ₂ μ₃ * lagrangeCoeff μ₂ μ₁ μ₃ * (μ₂ - μ₁))) := by
    rw [hscaled, neg_cVal_two_div_bVal_one_mul_scaledWronskian_dist_one_eq_of_b_le_neg_two
      hDR hCl hb h01 h12 h23 hspec]
    exact hprod_pos
  have hq_le : (Fintype.card V : ℝ) * spectralWronskian G μ₁ μ₂ u v /
      (lagrangeCoeff μ₁ μ₂ μ₃ * lagrangeCoeff μ₂ μ₁ μ₃ * (μ₂ - μ₁)) ≤ 0 := by
    by_contra hpos; push Not at hpos; linarith [mul_neg_of_neg_of_pos hratio_neg hpos]
  exact nonneg_of_card_mul_div_nonpos hn_pos (lagrangeCoeff_scale_one_two_neg h12 h23) hq_le

/-- Combined pairwise Wronskian sign estimates across distances `1`, `2`, and `3` for classical
parameters `(3, b, α, β)` with `b ≤ -2`. -/
theorem spectralWronskian_estimates_of_b_le_neg_two {b α β μ₁ μ₂ μ₃ : ℝ}
    (hG : G.HasClassicalParameters 3 b α β) (hb : b ≤ -2)
    (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) (u v : V) :
    (G.dist u v = 1 → 0 ≤ spectralWronskian G μ₁ μ₂ u v) ∧
      (G.dist u v = 2 → 0 ≤ spectralWronskian G μ₁ μ₂ u v) ∧
      (G.dist u v = 3 → 0 ≤ spectralWronskian G μ₂ μ₃ u v) :=
  ⟨spectralWronskian_one_two_nonneg_of_dist_one_of_b_le_neg_two hG hb h01 h12 h23 hspec,
   spectralWronskian_one_two_nonneg_of_dist_two_of_b_le_neg_two hG hb h01 h12 h23 hspec,
   spectralWronskian_two_three_nonneg_of_dist_three_of_b_le_neg_two hG hb h01 h12 h23 hspec⟩

/-! ### 3. Monotonic Normalized Heat Diffusion for $D = 3$ and $b \le -2$ -/

/-- Every distance-regular graph with classical parameters `(3, b, α, β)` satisfying `b ≤ -2` has
monotonic normalized heat diffusion. -/
theorem hasMonotonicNormalizedHeatDiffusion_of_hasClassicalParameters_three_of_le_neg_two
    {b α β : ℝ} (hG : G.HasClassicalParameters 3 b α β) (hb : b ≤ -2) :
    G.HasMonotonicNormalizedHeatDiffusion := by
  obtain ⟨_, _, hDR, _⟩ := hasClassicalParameters_iff.mp hG
  obtain ⟨h01, h12, h23⟩ := classicalGamma_lt_of_le_neg_two hG hb
  let μ₁ := classicalGamma2 b α β
  let μ₂ := classicalGamma3 b α β; let μ₃ := classicalGamma1 b α β
  have hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃} := by
    rw [lapSpectrumFinset_eq_classicalGamma hG]; ext x; simp [μ₁, μ₂, μ₃]; tauto
  have hsum : 0 ≤ μ₁ + μ₂ - μ₃ :=
    eigenvalue_sum_sub_nonneg_of_hasClassicalParameters_three hG h01 h12 h23 hspec
  rw [G.hasMonotonicNormalizedHeatDiffusion_iff]
  intro u v huv
  obtain ⟨hΔ1, hΔ2, hΔ3⟩ := spectralDelta_nonneg_of_b_le_neg_two hG hb h01 h12 h23 hspec huv
  have hW := spectralWronskian_estimates_of_b_le_neg_two hG hb h01 h12 h23 hspec u v
  refine monotoneOn_normalizedHeatKernel_of_four_eigenvalues hDR.connected hDR.isRegularOfDegree
    h01 h12 h23 hspec huv hΔ1 hΔ2 hΔ3 ?_
  rcases dist_trichotomy_of_isDistanceRegular_three hDR huv with hdist | hdist | hdist
  · exact Or.inl ⟨lapMatrix_sq_sub_mul_nonneg_of_adj_of_hasClassicalParameters_three
      hG h01 h12 h23 hspec (dist_eq_one_iff_adj.mp hdist), hW.1 hdist⟩
  · have hnadj : ¬ G.Adj u v := fun hadj ↦ by rw [dist_eq_one_iff_adj.mpr hadj] at hdist; omega
    exact Or.inl ⟨lapMatrix_sq_sub_mul_nonneg_of_not_adj hDR.isRegularOfDegree huv hnadj
      (μ₂ + μ₃), hW.2.1 hdist⟩
  · have hnadj : ¬ G.Adj u v := fun hadj ↦ by rw [dist_eq_one_iff_adj.mpr hadj] at hdist; omega
    exact Or.inr (Or.inr ⟨lapMatrix_sq_sub_mul_nonneg_of_not_adj hDR.isRegularOfDegree huv hnadj
      (μ₁ + μ₃), hW.2.2 hdist, hsum⟩)

end GraphEstimates

end Papers.arxiv_2505_04314
