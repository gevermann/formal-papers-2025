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
# Monotonic Normalized Heat Diffusion for Classical Parameters with $b \ge 1$

Formalizes the positive-base case ($b \ge 1$) of monotonic normalized heat diffusion for
distance-regular graphs with classical parameters $(3, b, \alpha, \beta)$ from Section 4.1 of Liu
and Zhang (`arXiv:2505.04314`), under standard Lean axioms.

## Main declarations

- `classicalGamma_two_three_dist_one_factor`, `classicalGamma_two_three_dist_two_factor`,
  `classicalGamma_one_three_dist_one_factor`, `classicalGamma_one_three_dist_three_factor`,
  `classicalGamma_one_two_dist_one_factor`, `classicalGamma_one_two_dist_two_factor`.
- `spectralDelta_one_nonneg_of_one_le_b`, `spectralDelta_two_nonneg_of_one_le_b`,
  `spectralDelta_three_nonneg_of_one_le_b`, `spectralDelta_nonneg_of_one_le_b`.
- `card_sub_one_mul_classicalDiam3`, `wronskian_one_two_dist_one_factor`,
  `wronskianCaseThreeQuad`, `wronskianCaseThreeQuad_le_max`,
  `wronskianCaseThreeQuad_neg_of_mem_Ico`.
- `spectralWronskian_one_two_nonneg_of_dist_one_of_one_le_b`,
  `spectralWronskian_one_two_nonneg_of_dist_two_of_le_beta`,
  `spectralWronskian_one_three_nonpos_of_dist_two_of_beta_lt`,
  `spectralWronskian_two_three_nonneg_of_dist_three_of_one_le_b`,
  `spectralWronskian_estimates_of_one_le_b`,
  `hasMonotonicNormalizedHeatDiffusion_of_hasClassicalParameters_three_of_one_le`.

## Source correspondence (`main.tex`)

- `\label{lam}`, `\label{eq:(1+theta2)(1+theta3)}` .. `\label{eq:theta1theta2}`
  (`L765-837`): `classicalGamma_two_three_dist_one_factor` .. `spectralDelta_nonneg_of_one_le_b`.
- `\label{+dij}`, `\label{eq:deltaCase1}` .. `\label{eq:deltaCase3}` (`L941-1090`):
  `card_sub_one_mul_classicalDiam3` .. `spectralWronskian_estimates_of_one_le_b`.
- Proof of `\ref{thm1}` for $b \ge 1$ (`L1207-1209`):
  `hasMonotonicNormalizedHeatDiffusion_of_hasClassicalParameters_three_of_one_le`.

## Formalization Notes
None.
-/

public section
open SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2505_04314

/-! ### 1. Factored Identities and Nonnegativity of $\Delta_1, \Delta_2, \Delta_3$ ($b \ge 1$) -/

/-- Factored form of $(\gamma_2 - d - 1)(\gamma_3 - d - 1) + d - a_1 - 1$ for $D = 3$. -/
theorem classicalGamma_two_three_dist_one_factor (b α β : ℝ) :
    (classicalGamma2 b α β - (1 + b + b ^ 2) * β - 1) *
        (classicalGamma3 b α β - (1 + b + b ^ 2) * β - 1) +
      (1 + b + b ^ 2) * β - (-1 + b * α + b ^ 2 * α + β) - 1 = b ^ 2 * (1 + b) * (1 + α) := by
  simp only [classicalGamma2_apply, classicalGamma3_apply]; ring

/-- Factored form of $(\gamma_2 - d)(\gamma_3 - d) + d - c_2$ for $D = 3$. -/
theorem classicalGamma_two_three_dist_two_factor (b α β : ℝ) :
    (classicalGamma2 b α β - (1 + b + b ^ 2) * β) *
        (classicalGamma3 b α β - (1 + b + b ^ 2) * β) +
      (1 + b + b ^ 2) * β - (1 + b) * (1 + α) = (1 + b) * (1 + α) * (b + b ^ 2) := by
  simp only [classicalGamma2_apply, classicalGamma3_apply]; ring

/-- Factored form of $(\gamma_1 - d - 1)(\gamma_3 - d - 1) + d - a_1 - 1$ for $D = 3$. -/
theorem classicalGamma_one_three_dist_one_factor (b α β : ℝ) :
    (classicalGamma1 b α β - (1 + b + b ^ 2) * β - 1) *
        (classicalGamma3 b α β - (1 + b + b ^ 2) * β - 1) +
      (1 + b + b ^ 2) * β - (-1 + b * α + b ^ 2 * α + β) - 1 = -(b + b ^ 2) * b * (β - α) := by
  simp only [classicalGamma1_apply, classicalGamma3_apply]; ring

/-- Factored form of $(\gamma_1 - d)(\gamma_3 - d) + d$ for $D = 3$. -/
theorem classicalGamma_one_three_dist_three_factor (b α β : ℝ) :
    (classicalGamma1 b α β - (1 + b + b ^ 2) * β) *
        (classicalGamma3 b α β - (1 + b + b ^ 2) * β) +
      (1 + b + b ^ 2) * β = (1 + b + b ^ 2) * (1 + (1 + b) * α - b * β) := by
  simp only [classicalGamma1_apply, classicalGamma3_apply]; ring

/-- Factored form of $(\gamma_1 - d - 1)(\gamma_2 - d - 1) + d - a_1 - 1$ for $D = 3$. -/
theorem classicalGamma_one_two_dist_one_factor (b α β : ℝ) :
    (classicalGamma1 b α β - (1 + b + b ^ 2) * β - 1) *
        (classicalGamma2 b α β - (1 + b + b ^ 2) * β - 1) +
      (1 + b + b ^ 2) * β - (-1 + b * α + b ^ 2 * α + β) - 1 =
      (1 + b) * (β - α) * (β - b * α - α) := by
  simp only [classicalGamma1_apply, classicalGamma2_apply]; ring

/-- Factored form of $(\gamma_1 - d)(\gamma_2 - d) + d - c_2$ for $D = 3$. -/
theorem classicalGamma_one_two_dist_two_factor (b α β : ℝ) :
    (classicalGamma1 b α β - (1 + b + b ^ 2) * β) *
        (classicalGamma2 b α β - (1 + b + b ^ 2) * β) +
      (1 + b + b ^ 2) * β - (1 + b) * (1 + α) = (1 + b) * (β - α - 1) * (β - b * α - α) := by
  simp only [classicalGamma1_apply, classicalGamma2_apply]; ring

private lemma dist_eq_one_or_two_or_three_of_ne {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : ℕ} {arr : IntersectionArray 3} (hDR : G.IsDistanceRegular d 3 arr)
    {u v : V} (huv : u ≠ v) :
    G.dist u v = 1 ∨ G.dist u v = 2 ∨ G.dist u v = 3 := by
  have hpos : 0 < G.dist u v := hDR.connected.pos_dist_of_ne huv
  have hle : G.dist u v ≤ 3 := hDR.diam_eq ▸ hDR.connected.dist_le_diam_of_finite u v
  omega

/-- Cleared-denominator vertex count identity expanding $b_2$ and $c_3$ in terms of
$(b, \alpha, \beta)$ for classical parameters of diameter $3$. -/
theorem card_sub_one_mul_classicalDiam3 {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : ℕ} {b α β : ℝ} {arr : IntersectionArray 3}
    (hDR : G.IsDistanceRegular d 3 arr) (hCl : IsClassicalParameterArray 3 b α β arr) :
    ((Fintype.card V : ℝ) - 1) * (1 + α) * (1 + α + b * α) =
      ((1 + b + b ^ 2) * β * (1 + α) + (1 + b + b ^ 2) * β * b * (β - α)) *
        (1 + α + b * α) +
      β * b ^ 3 * (β - α) * (β - α - b * α) := by
  have hint := classicalDiam3_intersection_numbers hDR hCl
  have hcard := card_sub_one_mul_one_add_alpha hDR hCl
  have hc3_ne : (arr.cVal 3 : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (hDR.cVal_pos (by omega) (by omega)))
  have h1b2_ne : 1 + b + b ^ 2 ≠ 0 := by nlinarith [sq_nonneg (b + 1 / 2)]
  have h1αb_ne : 1 + α + b * α ≠ 0 := by
    rw [hint.2.2.2.2.2.2.2.2.1] at hc3_ne
    intro h0; apply hc3_ne; rw [show 1 + α * (1 + b) = 1 + α + b * α by ring, h0, mul_zero]
  rw [congrArg (· * (1 + α + b * α)) hcard, hint.1, hint.2.2.2.1, hint.2.2.2.2.2.2.2.2.1,
    show (1 + b + b ^ 2) * (1 + α * (1 + b)) = (1 + b + b ^ 2) * (1 + α + b * α) by ring]
  field_simp [h1b2_ne, h1αb_ne]; ring

section PositiveBaseGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Nonnegativity $\Delta_1(u, v) \ge 0$ for distinct vertices $u \ne v$ when $b \ge 1$. -/
theorem spectralDelta_one_nonneg_of_one_le_b {b α β μ₁ μ₂ μ₃ : ℝ}
    (hG : G.HasClassicalParameters 3 b α β) (hb : 1 ≤ b)
    (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) {u v : V} (huv : u ≠ v) :
    0 ≤ spectralDelta G μ₁ u v := by
  obtain ⟨d, arr, hDR, hCl⟩ := hasClassicalParameters_iff.mp hG
  have hint := classicalDiam3_intersection_numbers hDR hCl
  have hα : 0 ≤ α := (classicalDiam3_param_bounds hG).1 hb
  have hC1 : 0 ≤ lagrangeCoeff μ₁ μ₂ μ₃ := (lagrangeCoeff_pos_of_lt h12 (h12.trans h23)).le
  have hΔ := spectralDelta_of_isDistanceRegular hDR (ne_of_gt h01) (ne_of_gt (h01.trans h12))
    (ne_of_gt ((h01.trans h12).trans h23)) (ne_of_lt h12) (ne_of_lt (h12.trans h23))
    (ne_of_lt h23) hspec u v
  obtain ⟨rfl, rfl, rfl⟩ := (eq_classicalGamma_of_ordered_lapSpectrum hG h01 h12 h23 hspec).1 hb
  rcases dist_eq_one_or_two_or_three_of_ne hDR huv with h1 | h2 | h3
  · rw [hΔ.1 h1, hint.1, hint.2.2.2.2.2.2.2.2.2.2.1, classicalGamma_two_three_dist_one_factor]
    exact mul_nonneg hC1 (by positivity)
  · rw [hΔ.2.1 h2, hint.1, hint.2.2.2.2.2.2.2.1, classicalGamma_two_three_dist_two_factor]
    exact mul_nonneg hC1 (by positivity)
  · rw [hΔ.2.2 h3.ge, hint.1]
    exact mul_nonneg hC1 (by linarith [classicalGamma_two_three_dist_two_factor b α β,
      show 0 ≤ (1 + b) * (1 + α) by positivity,
      show 0 ≤ (1 + b) * (1 + α) * (b + b ^ 2) by positivity])

/-- Nonnegativity $\Delta_2(u, v) \ge 0$ for distinct vertices $u \ne v$ when $b \ge 1$. -/
theorem spectralDelta_two_nonneg_of_one_le_b {b α β μ₁ μ₂ μ₃ : ℝ}
    (hG : G.HasClassicalParameters 3 b α β) (hb : 1 ≤ b)
    (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) {u v : V} (huv : u ≠ v) :
    0 ≤ spectralDelta G μ₂ u v := by
  obtain ⟨d, arr, hDR, hCl⟩ := hasClassicalParameters_iff.mp hG
  have hint := classicalDiam3_intersection_numbers hDR hCl
  obtain ⟨hpos_b, _, hlow, hhigh⟩ := classicalDiam3_param_bounds hG
  have hα : 0 ≤ α := hpos_b hb
  have hαβ : α < β := alpha_lt_beta_of_hasClassicalParameters_three hG
  have hC2 : lagrangeCoeff μ₂ μ₁ μ₃ ≤ 0 := by
    rw [lagrangeCoeff_comm]; exact (lagrangeCoeff_neg_of_between h12 h23).le
  have hspec2 : G.lapSpectrumFinset = {0, μ₂, μ₁, μ₃} := by rw [hspec]; ext w; simp; tauto
  have hΔ := spectralDelta_of_isDistanceRegular hDR (ne_of_gt (h01.trans h12)) (ne_of_gt h01)
    (ne_of_gt ((h01.trans h12).trans h23)) (ne_of_gt h12) (ne_of_lt h23)
    (ne_of_lt (h12.trans h23)) hspec2 u v
  obtain ⟨rfl, rfl, rfl⟩ := (eq_classicalGamma_of_ordered_lapSpectrum hG h01 h12 h23 hspec).1 hb
  have hd3_np : (classicalGamma1 b α β - (1 + b + b ^ 2) * β) *
      (classicalGamma3 b α β - (1 + b + b ^ 2) * β) + (1 + b + b ^ 2) * β ≤ 0 := by
    rw [classicalGamma_one_three_dist_three_factor]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (by linarith [le_mul_of_one_le_left (by linarith : 0 ≤ β) hb])
  rcases dist_eq_one_or_two_or_three_of_ne hDR huv with h1 | h2 | h3
  · rw [hΔ.1 h1, hint.1, hint.2.2.2.2.2.2.2.2.2.2.1, classicalGamma_one_three_dist_one_factor]
    exact mul_nonneg_of_nonpos_of_nonpos hC2
      (by nlinarith [show 0 ≤ (b + b ^ 2) * b by positivity])
  · rw [hΔ.2.1 h2, hint.1, hint.2.2.2.2.2.2.2.1]
    exact mul_nonneg_of_nonpos_of_nonpos hC2
      (by linarith [show 0 ≤ (1 + b) * (1 + α) by positivity])
  · rw [hΔ.2.2 h3.ge, hint.1]
    exact mul_nonneg_of_nonpos_of_nonpos hC2 hd3_np

/-- Nonnegativity $\Delta_3(u, v) \ge 0$ for distinct vertices $u \ne v$ when $b \ge 1$. -/
theorem spectralDelta_three_nonneg_of_one_le_b {b α β μ₁ μ₂ μ₃ : ℝ}
    (hG : G.HasClassicalParameters 3 b α β) (hb : 1 ≤ b)
    (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) {u v : V} (huv : u ≠ v) :
    0 ≤ spectralDelta G μ₃ u v := by
  obtain ⟨d, arr, hDR, hCl⟩ := hasClassicalParameters_iff.mp hG
  have hint := classicalDiam3_intersection_numbers hDR hCl
  obtain ⟨hpos_b, _, _, hhigh⟩ := classicalDiam3_param_bounds hG
  have hα : 0 ≤ α := hpos_b hb
  have hC3 : 0 ≤ lagrangeCoeff μ₃ μ₁ μ₂ := (lagrangeCoeff_pos_of_gt (h12.trans h23) h23).le
  have hspec3 : G.lapSpectrumFinset = {0, μ₃, μ₁, μ₂} := by rw [hspec]; ext w; simp; tauto
  have hΔ := spectralDelta_of_isDistanceRegular hDR (ne_of_gt ((h01.trans h12).trans h23))
    (ne_of_gt h01) (ne_of_gt (h01.trans h12)) (ne_of_gt (h12.trans h23)) (ne_of_gt h23)
    (ne_of_lt h12) hspec3 u v
  obtain ⟨rfl, rfl, rfl⟩ := (eq_classicalGamma_of_ordered_lapSpectrum hG h01 h12 h23 hspec).1 hb
  have hd2_nn : 0 ≤ (1 + b) * (β - α - 1) * (β - b * α - α) :=
    mul_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by linarith)
  rcases dist_eq_one_or_two_or_three_of_ne hDR huv with h1 | h2 | h3
  · rw [hΔ.1 h1, hint.1, hint.2.2.2.2.2.2.2.2.2.2.1, classicalGamma_one_two_dist_one_factor]
    exact mul_nonneg hC3 (mul_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by linarith))
  · rw [hΔ.2.1 h2, hint.1, hint.2.2.2.2.2.2.2.1, classicalGamma_one_two_dist_two_factor]
    exact mul_nonneg hC3 hd2_nn
  · rw [hΔ.2.2 h3.ge, hint.1]
    exact mul_nonneg hC3 (by linarith [classicalGamma_one_two_dist_two_factor b α β,
      show 0 ≤ (1 + b) * (1 + α) by positivity])

/-- **Nonnegativity of $\Delta_1, \Delta_2, \Delta_3$ for $b \ge 1$** across all $u \ne v$. -/
theorem spectralDelta_nonneg_of_one_le_b {b α β μ₁ μ₂ μ₃ : ℝ}
    (hG : G.HasClassicalParameters 3 b α β) (hb : 1 ≤ b)
    (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) {u v : V} (huv : u ≠ v) :
    0 ≤ spectralDelta G μ₁ u v ∧ 0 ≤ spectralDelta G μ₂ u v ∧ 0 ≤ spectralDelta G μ₃ u v :=
  ⟨spectralDelta_one_nonneg_of_one_le_b hG hb h01 h12 h23 hspec huv,
    spectralDelta_two_nonneg_of_one_le_b hG hb h01 h12 h23 hspec huv,
    spectralDelta_three_nonneg_of_one_le_b hG hb h01 h12 h23 hspec huv⟩

/-! ### 2. Pairwise Wronskian Sign Estimates $\Delta_{ij}(u, v)$ for $b \ge 1$ -/

private lemma wronskianScale_one_two_neg {μ₁ μ₂ μ₃ : ℝ} (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃) :
    lagrangeCoeff μ₁ μ₂ μ₃ * lagrangeCoeff μ₂ μ₁ μ₃ * (μ₂ - μ₁) < 0 := by
  have hc2 : lagrangeCoeff μ₂ μ₁ μ₃ < 0 := by
    rw [lagrangeCoeff_comm]; exact lagrangeCoeff_neg_of_between h12 h23
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (lagrangeCoeff_pos_of_lt h12 (h12.trans h23)) hc2) (sub_pos.mpr h12)

private lemma wronskianScale_one_three_pos {μ₁ μ₂ μ₃ : ℝ} (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃) :
    0 < lagrangeCoeff μ₁ μ₃ μ₂ * lagrangeCoeff μ₃ μ₁ μ₂ * (μ₃ - μ₁) :=
  mul_pos (mul_pos (lagrangeCoeff_pos_of_lt (h12.trans h23) h12)
    (lagrangeCoeff_pos_of_gt (h12.trans h23) h23)) (sub_pos.mpr (h12.trans h23))

private lemma wronskianScale_two_three_neg {μ₁ μ₂ μ₃ : ℝ} (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃) :
    lagrangeCoeff μ₂ μ₃ μ₁ * lagrangeCoeff μ₃ μ₂ μ₁ * (μ₃ - μ₂) < 0 :=
  mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (lagrangeCoeff_neg_of_between h12 h23)
    (lagrangeCoeff_pos_of_gt h23 (h12.trans h23))) (sub_pos.mpr h23)

private lemma nonneg_of_pos_mul_div_nonpos {n w s : ℝ} (hn : 0 < n) (hs : s < 0)
    (hdiv : n * w / s ≤ 0) : 0 ≤ w := by
  have hmul := mul_nonneg_of_nonpos_of_nonpos hdiv hs.le
  rw [div_mul_cancel₀ _ (ne_of_lt hs)] at hmul
  exact nonneg_of_mul_nonneg_right hmul hn

private lemma nonpos_of_pos_mul_div_nonpos {n w s : ℝ} (hn : 0 < n) (hs : 0 < s)
    (hdiv : n * w / s ≤ 0) : w ≤ 0 := by
  have hmul := mul_nonpos_of_nonpos_of_nonneg hdiv hs.le
  rw [div_mul_cancel₀ _ (ne_of_gt hs)] at hmul
  nlinarith

private lemma nonpos_of_mul_nonpos_pos {x c : ℝ} (hc : 0 < c) (h : x * c ≤ 0) : x ≤ 0 := by
  nlinarith

/-- Distance-$1$ Wronskian numerator factorization for $\Delta_{12}(u, v)$. -/
theorem wronskian_one_two_dist_one_factor (n b α β : ℝ) :
    -(n - 1 - (1 + b + b ^ 2) * β) * classicalGamma3 b α β *
        (classicalGamma3 b α β - (1 + b + b ^ 2) * β - 1) +
      ((n - 1) * classicalGamma3 b α β - n * ((1 + b + b ^ 2) * β)) *
        ((b + b ^ 2) * (β - α)) =
      (1 + b + b ^ 2) * b * (1 + b) *
        (-(n - 1) * (1 + α) + (1 + b + b ^ 2) * β * (1 + β) - β * (β - α)) := by
  simp only [classicalGamma3_apply]; ring

/-- **Wronskian estimate (i)**: if $G$ has classical parameters $(3, b, \alpha, \beta)$ with
$b \ge 1$ and ordered nonzero Laplacian eigenvalues $0 < \mu_1 < \mu_2 < \mu_3$, then
$d(u, v) = 1$ implies $\Delta_{12}(u, v) \ge 0$. -/
theorem spectralWronskian_one_two_nonneg_of_dist_one_of_one_le_b {b α β μ₁ μ₂ μ₃ : ℝ}
    (hG : G.HasClassicalParameters 3 b α β) (hb : 1 ≤ b)
    (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) {u v : V} (hdist : G.dist u v = 1) :
    0 ≤ spectralWronskian G μ₁ μ₂ u v := by
  have : Nonempty V := ⟨u⟩
  have hn_pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨d, arr, hDR, hCl⟩ := hasClassicalParameters_iff.mp hG
  have hint := classicalDiam3_intersection_numbers hDR hCl
  have hβ : 1 ≤ β := one_le_beta_of_hasClassicalParameters_three hG
  have hαβ : α < β := alpha_lt_beta_of_hasClassicalParameters_three hG
  have hW := (spectralWronskian_scaled_of_isDistanceRegular hDR (ne_of_gt h01)
    (ne_of_gt (h01.trans h12)) (ne_of_gt ((h01.trans h12).trans h23)) (ne_of_lt h12)
    (ne_of_lt (h12.trans h23)) (ne_of_lt h23) hspec u v).1 hdist
  obtain ⟨_, _, hμ3⟩ := (eq_classicalGamma_of_ordered_lapSpectrum hG h01 h12 h23 hspec).1 hb
  refine nonneg_of_pos_mul_div_nonpos hn_pos (wronskianScale_one_two_neg h12 h23) ?_
  rw [hW, hμ3, hint.1, hint.2.2.1, wronskian_one_two_dist_one_factor]
  have hcard := card_sub_one_mul_one_add_alpha hDR hCl
  rw [hint.1] at hcard
  have htail_nn : 0 ≤ (1 + b + b ^ 2) * β * b * (β - α) *
      ((arr.bVal 2 : ℝ) / (arr.cVal 3 : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith))
      (by linarith)) (by linarith)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hcore : -((1 + b + b ^ 2) * β * (1 + α)) - (1 + b + b ^ 2) * β * b * (β - α) +
      (1 + b + b ^ 2) * β * (1 + β) - β * (β - α) = -b ^ 3 * β * (β - α) := by ring
  have hb3 : 0 ≤ b ^ 3 * β * (β - α) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

/-- **Wronskian estimate (ii)**: if $G$ has classical parameters $(3, b, \alpha, \beta)$ with
$b \ge 1$ and ordered nonzero Laplacian eigenvalues $0 < \mu_1 < \mu_2 < \mu_3$, then
$d(u, v) = 2$ and $\beta \ge 1 + (2 + b)\alpha$ imply $\Delta_{12}(u, v) \ge 0$. -/
theorem spectralWronskian_one_two_nonneg_of_dist_two_of_le_beta {b α β μ₁ μ₂ μ₃ : ℝ}
    (hG : G.HasClassicalParameters 3 b α β) (hb : 1 ≤ b)
    (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) {u v : V} (hdist : G.dist u v = 2)
    (hβ : 1 + (2 + b) * α ≤ β) :
    0 ≤ spectralWronskian G μ₁ μ₂ u v := by
  have : Nonempty V := ⟨u⟩
  have hn_pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨d, arr, hDR, hCl⟩ := hasClassicalParameters_iff.mp hG
  have hint := classicalDiam3_intersection_numbers hDR hCl
  have hβ1 : 1 ≤ β := one_le_beta_of_hasClassicalParameters_three hG
  have hpos_den : 0 < 1 + α + b * α := pos_one_add_alpha_add_b_mul_alpha hG
  have hW := (spectralWronskian_scaled_of_isDistanceRegular hDR (ne_of_gt h01)
    (ne_of_gt (h01.trans h12)) (ne_of_gt ((h01.trans h12).trans h23)) (ne_of_lt h12)
    (ne_of_lt (h12.trans h23)) (ne_of_lt h23) hspec u v).2.1 hdist
  obtain ⟨_, _, hμ3⟩ := (eq_classicalGamma_of_ordered_lapSpectrum hG h01 h12 h23 hspec).1 hb
  refine nonneg_of_pos_mul_div_nonpos hn_pos (wronskianScale_one_two_neg h12 h23) ?_
  rw [hW, hμ3, classicalGamma3_apply, hint.1, hint.2.2.2.2.2.2.2.1]
  have hcard := card_sub_one_mul_classicalDiam3 hDR hCl
  have hid : (((1 + b + b ^ 2) * β) * ((1 + b + b ^ 2) * (1 + β)) *
        ((1 + b + b ^ 2) * (1 + β) - (1 + b + b ^ 2) * β - 1) -
      (((Fintype.card V : ℝ) - 1) * ((1 + b + b ^ 2) * (1 + β)) -
        (Fintype.card V : ℝ) * ((1 + b + b ^ 2) * β)) * ((1 + b) * (1 + α))) *
      (1 + α + b * α) =
      -(b ^ 3 * (1 + b) * (1 + b + b ^ 2) * β * (1 + β) * (β - 1 - (2 + b) * α)) := by
    linear_combination -(1 + b) * (1 + b + b ^ 2) * hcard
  have hprod_np : -(b ^ 3 * (1 + b) * (1 + b + b ^ 2) * β * (1 + β) *
      (β - 1 - (2 + b) * α)) ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith))
      (by linarith)) (by linarith))
  exact nonpos_of_mul_nonpos_pos hpos_den (hid.trans_le hprod_np)

/-- Quadratic function $g(\beta) = -(1 + b + b^2)(1 + \alpha)(1 + \alpha + b\alpha) +
b^2 (\beta - \alpha)(\beta - b - b\alpha - \alpha - 1)$ governing $\Delta_{13}(u, v)$ at
distance $2$. -/
def wronskianCaseThreeQuad (b α β : ℝ) : ℝ :=
  -(1 + b + b ^ 2) * (1 + α) * (1 + α + b * α) + b ^ 2 * (β - α) * (β - b - b * α - α - 1)

/-- Unapplied definitional expansion of `wronskianCaseThreeQuad`. -/
theorem wronskianCaseThreeQuad_def : wronskianCaseThreeQuad = fun b α β ↦
    -(1 + b + b ^ 2) * (1 + α) * (1 + α + b * α) +
      b ^ 2 * (β - α) * (β - b - b * α - α - 1) := by rfl

/-- Pointwise evaluation of `wronskianCaseThreeQuad`. -/
@[simp, grind =] theorem wronskianCaseThreeQuad_apply (b α β : ℝ) :
    wronskianCaseThreeQuad b α β = -(1 + b + b ^ 2) * (1 + α) * (1 + α + b * α) +
      b ^ 2 * (β - α) * (β - b - b * α - α - 1) := by rfl

/-- Convexity endpoint bound on $g(\beta)$ across $[1 + (1 + b)\alpha, 1 + (2 + b)\alpha]$. -/
theorem wronskianCaseThreeQuad_le_max {b α β : ℝ}
    (hlow : 1 + (1 + b) * α ≤ β) (hhigh : β ≤ 1 + (2 + b) * α) :
    wronskianCaseThreeQuad b α β ≤
      max (wronskianCaseThreeQuad b α (1 + (1 + b) * α))
        (wronskianCaseThreeQuad b α (1 + (2 + b) * α)) := by
  rcases eq_or_lt_of_le (by linarith : 0 ≤ α) with rfl | hα_pos
  · obtain rfl : β = 1 := by linarith
    simp
  · let x₀ : ℝ := 1 + (1 + b) * α
    let x₁ : ℝ := 1 + (2 + b) * α
    let M : ℝ := max (wronskianCaseThreeQuad b α x₀) (wronskianCaseThreeQuad b α x₁)
    have hinterp : α * wronskianCaseThreeQuad b α β =
        (x₁ - β) * wronskianCaseThreeQuad b α x₀ + (β - x₀) * wronskianCaseThreeQuad b α x₁ +
          α * b ^ 2 * (β - x₀) * (β - x₁) := by
      simp only [x₀, x₁, wronskianCaseThreeQuad_apply]; ring
    have hm0 : (x₁ - β) * wronskianCaseThreeQuad b α x₀ ≤ (x₁ - β) * M :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by dsimp [x₁]; linarith)
    have hm1 : (β - x₀) * wronskianCaseThreeQuad b α x₁ ≤ (β - x₀) * M :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by dsimp [x₀]; linarith)
    have hrem : α * b ^ 2 * (β - x₀) * (β - x₁) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (by dsimp [x₀]; linarith))
        (by dsimp [x₁]; linarith)
    have hM : (x₁ - β) * M + (β - x₀) * M = α * M := by dsimp [x₀, x₁]; ring
    exact le_of_mul_le_mul_left (a := α) (by linarith [hinterp, hm0, hm1, hrem, hM]) hα_pos

/-- Strict negativity $g(\beta) < 0$ for all $\beta \in [1 + (1 + b)\alpha, 1 + (2 + b)\alpha)$
when $b \ge 1$ and $\alpha \ge 0$. -/
theorem wronskianCaseThreeQuad_neg_of_mem_Ico {b α β : ℝ} (hb : 1 ≤ b) (hα : 0 ≤ α)
    (hlow : 1 + (1 + b) * α ≤ β) (hhigh : β < 1 + (2 + b) * α) :
    wronskianCaseThreeQuad b α β < 0 := by
  have hx0 : wronskianCaseThreeQuad b α (1 + (1 + b) * α) < 0 := by
    rw [show wronskianCaseThreeQuad b α (1 + (1 + b) * α) =
        -(1 + b + b ^ 2) * (1 + α) * (1 + α + b * α) - b ^ 3 * (1 + b * α) by
      simp only [wronskianCaseThreeQuad_apply]; ring]
    linarith [show 0 < (1 + b + b ^ 2) * (1 + α) * (1 + α + b * α) by positivity,
      show 0 ≤ b ^ 3 * (1 + b * α) by positivity]
  have hx1 : wronskianCaseThreeQuad b α (1 + (2 + b) * α) < 0 := by
    rw [show wronskianCaseThreeQuad b α (1 + (2 + b) * α) =
        (1 + α + b * α) * (-b ^ 3 - (1 + b + b ^ 2) - (1 + b) * α) by
      simp only [wronskianCaseThreeQuad_apply]; ring]
    exact mul_neg_of_pos_of_neg (by positivity)
      (by linarith [show 0 < b ^ 3 by positivity, show 0 < 1 + b + b ^ 2 by positivity,
        show 0 ≤ (1 + b) * α by positivity])
  exact (wronskianCaseThreeQuad_le_max hlow hhigh.le).trans_lt (max_lt hx0 hx1)

/-- **Wronskian estimate (iii)**: if $G$ has classical parameters $(3, b, \alpha, \beta)$ with
$b \ge 1$ and ordered nonzero Laplacian eigenvalues $0 < \mu_1 < \mu_2 < \mu_3$, then
$d(u, v) = 2$ and $\beta < 1 + (2 + b)\alpha$ imply $\Delta_{13}(u, v) \le 0$. -/
theorem spectralWronskian_one_three_nonpos_of_dist_two_of_beta_lt {b α β μ₁ μ₂ μ₃ : ℝ}
    (hG : G.HasClassicalParameters 3 b α β) (hb : 1 ≤ b)
    (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) {u v : V} (hdist : G.dist u v = 2)
    (hβ : β < 1 + (2 + b) * α) :
    spectralWronskian G μ₁ μ₃ u v ≤ 0 := by
  have : Nonempty V := ⟨u⟩
  have hn_pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨d, arr, hDR, hCl⟩ := hasClassicalParameters_iff.mp hG
  have hint := classicalDiam3_intersection_numbers hDR hCl
  obtain ⟨hpos_b, _, hlow1, hlowβ⟩ := classicalDiam3_param_bounds hG
  have hα : 0 ≤ α := hpos_b hb
  have hβ1 : 1 ≤ β := hlow1.trans hlowβ
  have hpos_den : 0 < 1 + α + b * α := pos_one_add_alpha_add_b_mul_alpha hG
  have hspec132 : G.lapSpectrumFinset = {0, μ₁, μ₃, μ₂} := by rw [hspec]; ext w; simp; tauto
  have hW := (spectralWronskian_scaled_of_isDistanceRegular hDR (ne_of_gt h01)
    (ne_of_gt ((h01.trans h12).trans h23)) (ne_of_gt (h01.trans h12))
    (ne_of_lt (h12.trans h23)) (ne_of_lt h12) (ne_of_gt h23) hspec132 u v).2.1 hdist
  obtain ⟨_, hμ2, _⟩ := (eq_classicalGamma_of_ordered_lapSpectrum hG h01 h12 h23 hspec).1 hb
  refine nonpos_of_pos_mul_div_nonpos hn_pos (wronskianScale_one_three_pos h12 h23) ?_
  rw [hW, hμ2, classicalGamma2_apply, hint.1, hint.2.2.2.2.2.2.2.1]
  have hcard := card_sub_one_mul_classicalDiam3 hDR hCl
  have hid : (((1 + b + b ^ 2) * β) * ((1 + b) * (1 + α + b * β)) *
        ((1 + b) * (1 + α + b * β) - (1 + b + b ^ 2) * β - 1) -
      (((Fintype.card V : ℝ) - 1) * ((1 + b) * (1 + α + b * β)) -
        (Fintype.card V : ℝ) * ((1 + b + b ^ 2) * β)) * ((1 + b) * (1 + α))) *
      (1 + α + b * α) =
      β * b * (1 + b) * (β - α - b * α) * wronskianCaseThreeQuad b α β := by
    simp only [wronskianCaseThreeQuad_apply]
    linear_combination -(1 + b) * ((1 + b) * (1 + α) - β) * hcard
  have hpref_pos : 0 < β * b * (1 + b) * (β - α - b * α) :=
    mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  have hprod_neg := mul_neg_of_pos_of_neg hpref_pos
    (wronskianCaseThreeQuad_neg_of_mem_Ico hb hα hlowβ hβ)
  exact nonpos_of_mul_nonpos_pos hpos_den (hid.trans_le hprod_neg.le)

/-- **Wronskian estimate (iv)**: if $G$ has classical parameters $(3, b, \alpha, \beta)$ with
$b \ge 1$ and ordered nonzero Laplacian eigenvalues $0 < \mu_1 < \mu_2 < \mu_3$, then
$d(u, v) = 3$ implies $\Delta_{23}(u, v) \ge 0$. -/
theorem spectralWronskian_two_three_nonneg_of_dist_three_of_one_le_b {b α β μ₁ μ₂ μ₃ : ℝ}
    (hG : G.HasClassicalParameters 3 b α β) (hb : 1 ≤ b)
    (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) {u v : V} (hdist : G.dist u v = 3) :
    0 ≤ spectralWronskian G μ₂ μ₃ u v := by
  have : Nonempty V := ⟨u⟩
  have hn_pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨d, arr, hDR, hCl⟩ := hasClassicalParameters_iff.mp hG
  have hint := classicalDiam3_intersection_numbers hDR hCl
  have hαβ : α < β := alpha_lt_beta_of_hasClassicalParameters_three hG
  have hspec231 : G.lapSpectrumFinset = {0, μ₂, μ₃, μ₁} := by rw [hspec]; ext w; simp; tauto
  have hW := (spectralWronskian_scaled_of_isDistanceRegular hDR (ne_of_gt (h01.trans h12))
    (ne_of_gt ((h01.trans h12).trans h23)) (ne_of_gt h01) (ne_of_lt h23) (ne_of_gt h12)
    (ne_of_gt (h12.trans h23)) hspec231 u v).2.2 hdist.ge
  obtain ⟨hμ1, _, _⟩ := (eq_classicalGamma_of_ordered_lapSpectrum hG h01 h12 h23 hspec).1 hb
  refine nonneg_of_pos_mul_div_nonpos hn_pos (wronskianScale_two_three_neg h12 h23) ?_
  rw [hW, show μ₁ - (d : ℝ) - 1 = -(1 + b) * (β - α) by
    rw [hμ1, classicalGamma1_apply, hint.1]; ring]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg d) h01.le) (by nlinarith)

/-- **Combined pairwise Wronskian estimates for $b \ge 1$** across distances $1, 2, 3$. -/
theorem spectralWronskian_estimates_of_one_le_b {b α β μ₁ μ₂ μ₃ : ℝ}
    (hG : G.HasClassicalParameters 3 b α β) (hb : 1 ≤ b)
    (h01 : 0 < μ₁) (h12 : μ₁ < μ₂) (h23 : μ₂ < μ₃)
    (hspec : G.lapSpectrumFinset = {0, μ₁, μ₂, μ₃}) (u v : V) :
    (G.dist u v = 1 → 0 ≤ spectralWronskian G μ₁ μ₂ u v) ∧
      (G.dist u v = 2 → 1 + (2 + b) * α ≤ β → 0 ≤ spectralWronskian G μ₁ μ₂ u v) ∧
      (G.dist u v = 2 → β < 1 + (2 + b) * α → spectralWronskian G μ₁ μ₃ u v ≤ 0) ∧
      (G.dist u v = 3 → 0 ≤ spectralWronskian G μ₂ μ₃ u v) :=
  ⟨spectralWronskian_one_two_nonneg_of_dist_one_of_one_le_b hG hb h01 h12 h23 hspec,
    spectralWronskian_one_two_nonneg_of_dist_two_of_le_beta hG hb h01 h12 h23 hspec,
    spectralWronskian_one_three_nonpos_of_dist_two_of_beta_lt hG hb h01 h12 h23 hspec,
    spectralWronskian_two_three_nonneg_of_dist_three_of_one_le_b hG hb h01 h12 h23 hspec⟩

/-! ### 3. Monotonic Normalized Heat Diffusion for Classical Parameters with $b \ge 1$ -/

/-- **Monotonic normalized heat diffusion for classical parameters $(3, b, \alpha, \beta)$ with
$b \ge 1$**: every distance-regular graph of diameter $3$ with classical parameters
$(3, b, \alpha, \beta)$ satisfying $1 \le b$ has monotonic normalized heat diffusion. -/
theorem hasMonotonicNormalizedHeatDiffusion_of_hasClassicalParameters_three_of_one_le
    {b α β : ℝ} (hG : G.HasClassicalParameters 3 b α β) (hb : 1 ≤ b) :
    G.HasMonotonicNormalizedHeatDiffusion := by
  rw [G.hasMonotonicNormalizedHeatDiffusion_iff]
  intro u v huv
  obtain ⟨d, arr, hDR, _⟩ := hasClassicalParameters_iff.mp hG
  obtain ⟨h01, h12, h23⟩ := classicalGamma_lt_of_one_le hG hb
  have hspec := lapSpectrumFinset_eq_classicalGamma hG
  obtain ⟨hΔ1, hΔ2, hΔ3⟩ := spectralDelta_nonneg_of_one_le_b hG hb h01 h12 h23 hspec huv
  have hsum := eigenvalue_sum_sub_nonneg_of_hasClassicalParameters_three hG h01 h12 h23 hspec
  obtain ⟨hW1, hW2_ge, hW2_lt, hW3⟩ :=
    spectralWronskian_estimates_of_one_le_b hG hb h01 h12 h23 hspec u v
  refine monotoneOn_normalizedHeatKernel_of_four_eigenvalues hDR.connected
    hDR.isRegularOfDegree h01 h12 h23 hspec huv hΔ1 hΔ2 hΔ3 ?_
  rcases dist_eq_one_or_two_or_three_of_ne hDR huv with hd1 | hd2 | hd3
  · exact Or.inl ⟨lapMatrix_sq_sub_mul_nonneg_of_adj_of_hasClassicalParameters_three
      hG h01 h12 h23 hspec (dist_eq_one_iff_adj.mp hd1), hW1 hd1⟩
  · have hnadj : ¬ G.Adj u v := fun hadj ↦ by rw [dist_eq_one_iff_adj.mpr hadj] at hd2; omega
    rcases le_or_gt (1 + (2 + b) * α) β with hβ | hβ
    · exact Or.inl ⟨lapMatrix_sq_sub_mul_nonneg_of_not_adj hDR.isRegularOfDegree huv hnadj _,
        hW2_ge hd2 hβ⟩
    · exact Or.inr (Or.inl ⟨lapMatrix_sq_sub_mul_nonneg_of_not_adj hDR.isRegularOfDegree huv
        hnadj _, hW2_lt hd2 hβ, hsum⟩)
  · have hnadj : ¬ G.Adj u v := fun hadj ↦ by rw [dist_eq_one_iff_adj.mpr hadj] at hd3; omega
    exact Or.inr (Or.inr ⟨lapMatrix_sq_sub_mul_nonneg_of_not_adj hDR.isRegularOfDegree huv
      hnadj _, hW3 hd3, hsum⟩)

end PositiveBaseGraph

end Papers.arxiv_2505_04314
