module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Dyachenko, Dmitry E. Pelinovsky,
   "Bifurcations of unstable eigenvalues for Stokes waves derived from conserved energy",
   arXiv:2503.15713 (v1), https://arxiv.org/abs/2503.15713. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15713.BifurcationScalar

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# Normal Form for Unstable Eigenvalues Near Critical Points of Wave Momentum (Theorem 2)

This module completes the formalization of Section 4 of `arXiv:2503.15713v1`
by establishing the Lyapunov--Schmidt normal form asymptotics, **Theorem 2**, and Remark 8
(`main.tex:715-718`) on the direction of bifurcating real unstable eigenvalues relative to the wave
steepness parameter.

## Main declarations

* `Papers.arxiv_2503_15713.theorem_bif_normalForm`: small root `σ(c)` (`0 < |σ(c)| < 1/2`) of
  `bifScalar η dη c (σ c) = 0` on `(c₀ - ε₀, c₀ + ε₀) \ {c₀}`
  satisfying `σ(c) → 0` and `σ(c) / (c - c₀) → -P''(c₀) / B`.
* `Papers.arxiv_2503_15713.theorem_bif`: **Theorem 2**, giving two
  small real eigenvalues `±λ(c)` or two small purely imaginary eigenvalues `±iω(c)` on
  `(c₀, c₀ + ε₀)` and `(c₀ - ε₀, c₀)` according to `sgn(B * P''(c₀))`.
* `Papers.arxiv_2503_15713.theorem_bif_steepness`: Remark 8 (`main.tex:715-718`), showing that
  when `B * P''(c₀) * c'(s₀) < 0`, a new pair of real unstable eigenvalues bifurcates in the
  direction of increasing steepness `s > s₀`.
* `Papers.arxiv_2503_15713.nonvacuity_spectralEigenvalueComplex_flat_water`,
  `Papers.arxiv_2503_15713.nonvacuity_babenko_and_bordered_operator`: explicit non-vacuity
  witnesses for the spectral eigenvalue predicates, Babenko solutions, and bordered spaces.

## Source correspondence

* `main.tex` (`\label{sec-4}`, lines 625–718):
  * Theorem 2 (`\label{theorem-bif}`, lines 631–713):
    Lyapunov--Schmidt normal form reduction at an extremal point $c_0 > 1$ of $\mathcal{P}(c)$
    with $\mathcal{P}'(c_0) = 0$ and $\mathcal{P}''(c_0) \ne 0$.
  * Remark 8 (lines 715–718): steepness parameterization and sign alternation of $\frac{dc}{ds}$
    and $\mathcal{P}''(c_0)$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology UnitAddTorus
open scoped InnerProductSpace

namespace Papers.arxiv_2503_15713

private lemma scalar_pos_bracket {B D g r₀ : ℝ} (hr₀ : 0 < r₀) (hBD : B * D < 0)
    (hBg : 0 < B * g) (hg : |B| / 2 < |g|) (hD : |D| < r₀ * |B| / 2) :
    (D < 0 → 0 ≤ D + r₀ * g) ∧ (0 < D → D + r₀ * g ≤ 0) := by
  constructor <;> intro hDsgn
  · have hB : 0 < B := by
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul hBD.ne) with h | h
      · exact absurd (mul_pos_of_neg_of_neg h hDsgn) (not_lt.2 hBD.le)
      · exact h
    have hg0 : 0 < g := by
      rcases lt_or_gt_of_ne (right_ne_zero_of_mul hBg.ne') with h | h
      · exact absurd (mul_neg_of_pos_of_neg hB h) (not_lt.2 hBg.le)
      · exact h
    rw [abs_of_pos hB, abs_of_pos hg0] at hg
    rw [abs_of_pos hB, abs_of_neg hDsgn] at hD
    have hrg : r₀ * (B / 2) < r₀ * g := mul_lt_mul_of_pos_left hg hr₀
    linarith
  · have hB : B < 0 := by
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul hBD.ne) with h | h
      · exact h
      · exact absurd (mul_pos h hDsgn) (not_lt.2 hBD.le)
    have hg0 : g < 0 := by
      rcases lt_or_gt_of_ne (right_ne_zero_of_mul hBg.ne') with h | h
      · exact h
      · exact absurd (mul_neg_of_neg_of_pos hB h) (not_lt.2 hBg.le)
    rw [abs_of_neg hB, abs_of_neg hg0] at hg
    rw [abs_of_neg hB, abs_of_pos hDsgn] at hD
    have hrg : r₀ * (-B / 2) < r₀ * (-g) := mul_lt_mul_of_pos_left hg hr₀
    linarith

private lemma scalar_neg_bracket {B D g r₀ : ℝ} (hr₀ : 0 < r₀) (hBD : 0 < B * D)
    (hBg : 0 < B * g) (hg : |B| / 2 < |g|) (hD : |D| < r₀ * |B| / 2) :
    (D < 0 → 0 ≤ D + (-r₀) * g) ∧ (0 < D → D + (-r₀) * g ≤ 0) := by
  constructor <;> intro hDsgn
  · have hB : B < 0 := by
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul hBD.ne') with h | h
      · exact h
      · exact absurd (mul_neg_of_pos_of_neg h hDsgn) (not_lt.2 hBD.le)
    have hg0 : g < 0 := by
      rcases lt_or_gt_of_ne (right_ne_zero_of_mul hBg.ne') with h | h
      · exact h
      · exact absurd (mul_neg_of_neg_of_pos hB h) (not_lt.2 hBg.le)
    rw [abs_of_neg hB, abs_of_neg hg0] at hg
    rw [abs_of_neg hB, abs_of_neg hDsgn] at hD
    have hrg : r₀ * (-B / 2) < r₀ * (-g) := mul_lt_mul_of_pos_left hg hr₀
    linarith
  · have hB : 0 < B := by
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul hBD.ne') with h | h
      · exact absurd (mul_neg_of_neg_of_pos h hDsgn) (not_lt.2 hBD.le)
      · exact h
    have hg0 : 0 < g := by
      rcases lt_or_gt_of_ne (right_ne_zero_of_mul hBg.ne') with h | h
      · exact absurd (mul_neg_of_pos_of_neg hB h) (not_lt.2 hBg.le)
      · exact h
    rw [abs_of_pos hB, abs_of_pos hg0] at hg
    rw [abs_of_pos hB, abs_of_pos hDsgn] at hD
    have hrg : r₀ * (B / 2) < r₀ * g := mul_lt_mul_of_pos_left hg hr₀
    linarith

private lemma scalar_slope_pos {d q : ℝ} (hd : d ≠ 0) (hq : |q - d| < |d| / 2) : 0 < d * q := by
  rcases abs_sub_lt_iff.1 hq with ⟨h1, h2⟩
  rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
  · rw [abs_of_neg hd_neg] at h1 h2
    have hq_neg : q < 0 := by linarith
    exact mul_pos_of_neg_of_neg hd_neg hq_neg
  · rw [abs_of_pos hd_pos] at h1 h2
    have hq_pos : 0 < q := by linarith
    exact mul_pos hd_pos hq_pos

private lemma scalar_sign_from_sq {σ B D dP2 dc : ℝ} (hσBD : σ * (B * D) < 0)
    (hDdP2 : 0 < dP2 * D * dc) : σ * B * dP2 * dc < 0 := by
  have hprod : (σ * B * dP2 * dc) * D ^ 2 < 0 := by
    have heq : (σ * B * dP2 * dc) * D ^ 2 = σ * (B * D) * (dP2 * D * dc) := by ring
    rw [heq]
    exact mul_neg_of_neg_of_pos hσBD hDdP2
  exact neg_of_mul_neg_left hprod (sq_nonneg D)

private lemma exists_bifScalar_root {η dη : ℝ → Hper 3} {c₀ c r₀ B dP2 : ℝ}
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < (1 / 2 : ℝ)) (hB_ne : B ≠ 0) (hdP2_ne : dP2 ≠ 0)
    (hne : c ≠ c₀) (hD₀ : criticalDeterminant c₀ (η c₀) (dη c₀) = 0)
    (hD_small : |criticalDeterminant c (η c) (dη c)| < r₀ * |B| / 4)
    (hD_slope :
      |slope (fun t ↦ criticalDeterminant t (η t) (dη t)) c₀ c - dP2| < |dP2| / 2)
    (hG_bounds : ∀ {σ : ℝ}, σ ∈ Icc (-r₀) r₀ →
      (bifurcationOp c (η c) σ).IsInvertible ∧ 0 < B * bifG η c σ ∧ |B| / 2 < |bifG η c σ|) :
    ∃ σ : ℝ, |σ| < (1 / 2 : ℝ) ∧ σ ∈ Icc (-r₀) r₀ ∧
      bifScalar η dη c σ = 0 ∧ σ ≠ 0 ∧ σ * B * dP2 * (c - c₀) < 0 := by
  set D := criticalDeterminant c (η c) (dη c)
  have hD_sign : 0 < dP2 * D * (c - c₀) := by
    have hsl_eq : slope (fun t ↦ criticalDeterminant t (η t) (dη t)) c₀ c = D / (c - c₀) := by
      rw [slope_def_field, hD₀, sub_zero]
    rw [hsl_eq] at hD_slope
    have hpos_div : 0 < dP2 * (D / (c - c₀)) := scalar_slope_pos hdP2_ne hD_slope
    have hsq : 0 < (c - c₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hne)
    have hid : dP2 * D * (c - c₀) = (c - c₀) ^ 2 * (dP2 * (D / (c - c₀))) := by
      field_simp [sub_ne_zero.2 hne]
    rw [hid]
    exact mul_pos hsq hpos_div
  have hD_ne : D ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, zero_mul] at hD_sign
    exact lt_irrefl 0 hD_sign
  have hcont : ContinuousOn (fun σ ↦ bifScalar η dη c σ) (Icc (-r₀) r₀) :=
    continuousOn_bifScalar_sigma fun σ hσ ↦ (hG_bounds hσ).1
  have hr_mem : r₀ ∈ Icc (-r₀) r₀ := ⟨by linarith, le_rfl⟩
  have hnr_mem : -r₀ ∈ Icc (-r₀) r₀ := ⟨le_rfl, by linarith⟩
  have hF0 : bifScalar η dη c 0 = D := bifScalar_zero η dη c
  have hD_lt : |D| < r₀ * |B| / 2 := by
    linarith [mul_pos hr₀_pos (abs_pos.2 hB_ne)]
  rcases lt_or_gt_of_ne (mul_ne_zero hB_ne hD_ne) with hBD_neg | hBD_pos
  · obtain ⟨_, hBr, hGr_abs⟩ := hG_bounds hr_mem
    obtain ⟨hneg_case, hpos_case⟩ := scalar_pos_bracket hr₀_pos hBD_neg hBr hGr_abs hD_lt
    have hF_eq : bifScalar η dη c r₀ = D + r₀ * bifG η c r₀ := bifScalar_def η dη c r₀
    have hsub_pos : ∃ σ ∈ Icc 0 r₀, bifScalar η dη c σ = 0 := by
      have hcont0 : ContinuousOn (fun σ ↦ bifScalar η dη c σ) (Icc 0 r₀) :=
        hcont.mono (Icc_subset_Icc (by linarith) le_rfl)
      rcases lt_or_gt_of_ne hD_ne with hD_neg | hD_pos
      · exact isPreconnected_Icc.intermediate_value₂ ⟨le_rfl, hr₀_pos.le⟩ ⟨hr₀_pos.le, le_rfl⟩
          hcont0 continuousOn_const (by rw [hF0]; exact hD_neg.le)
          (by rw [hF_eq]; exact hneg_case hD_neg)
      · exact isPreconnected_Icc.intermediate_value₂ ⟨hr₀_pos.le, le_rfl⟩ ⟨le_rfl, hr₀_pos.le⟩
          hcont0 continuousOn_const (by rw [hF_eq]; exact hpos_case hD_pos)
          (by rw [hF0]; exact hD_pos.le)
    rcases hsub_pos with ⟨σ, hσ_icc, hσ_zero⟩
    have hσ_ne : σ ≠ 0 := fun h0 ↦ by rw [h0, hF0] at hσ_zero; exact hD_ne hσ_zero
    have hσ_pos : 0 < σ := lt_of_le_of_ne hσ_icc.1 hσ_ne.symm
    have hσ_abs : |σ| < (1 / 2 : ℝ) := by
      rw [abs_of_pos hσ_pos]; exact hσ_icc.2.trans_lt hr₀_lt
    exact ⟨σ, hσ_abs, ⟨by linarith, hσ_icc.2⟩, hσ_zero, hσ_ne,
      scalar_sign_from_sq (mul_neg_of_pos_of_neg hσ_pos hBD_neg) hD_sign⟩
  · obtain ⟨_, hBnr, hGnr_abs⟩ := hG_bounds hnr_mem
    obtain ⟨hneg_case, hpos_case⟩ := scalar_neg_bracket hr₀_pos hBD_pos hBnr hGnr_abs hD_lt
    have hF_eq : bifScalar η dη c (-r₀) = D + (-r₀) * bifG η c (-r₀) :=
      bifScalar_def η dη c (-r₀)
    have hsub_neg : ∃ σ ∈ Icc (-r₀) 0, bifScalar η dη c σ = 0 := by
      have hcont0 : ContinuousOn (fun σ ↦ bifScalar η dη c σ) (Icc (-r₀) 0) :=
        hcont.mono (Icc_subset_Icc le_rfl (by linarith))
      rcases lt_or_gt_of_ne hD_ne with hD_neg | hD_pos
      · exact isPreconnected_Icc.intermediate_value₂ ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
          hcont0 continuousOn_const (by rw [hF0]; exact hD_neg.le)
          (by rw [hF_eq]; exact hneg_case hD_neg)
      · exact isPreconnected_Icc.intermediate_value₂ ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
          hcont0 continuousOn_const (by rw [hF_eq]; exact hpos_case hD_pos)
          (by rw [hF0]; exact hD_pos.le)
    rcases hsub_neg with ⟨σ, hσ_icc, hσ_zero⟩
    have hσ_ne : σ ≠ 0 := fun h0 ↦ by rw [h0, hF0] at hσ_zero; exact hD_ne hσ_zero
    have hσ_neg : σ < 0 := lt_of_le_of_ne hσ_icc.2 hσ_ne
    have hσ_abs : |σ| < (1 / 2 : ℝ) := by
      rw [abs_of_neg hσ_neg]; linarith [hσ_icc.1]
    exact ⟨σ, hσ_abs, ⟨hσ_icc.1, by linarith⟩, hσ_zero, hσ_ne,
      scalar_sign_from_sq (mul_neg_of_neg_of_pos hσ_neg hBD_pos) hD_sign⟩

/-- Normal-form bifurcation theorem:
produces `ε₀ > 0` and a small root `σ(c)` (`0 < |σ(c)| < 1/2`) of
`bifScalar η dη c (σ c) = 0` on `(c₀ - ε₀, c₀ + ε₀) \ {c₀}` satisfying `σ(c) → 0` and the
leading-order normal form asymptotic `σ(c) / (c - c₀) → -P''(c₀) / B` as `c → c₀`. -/
theorem theorem_bif_normalForm {I : Set ℝ} {η dη : ℝ → Hper 3}
    (hbr : StokesWaveBranch I η dη) {c₀ : ℝ} (hc₀ : c₀ ∈ I)
    (hker₀ : IsSimpleTranslationalKernel c₀ (η c₀))
    (hcrit : deriv (fun c ↦ waveMomentum c (η c)) c₀ = 0)
    {dP2 : ℝ} (hdP2 : HasDerivAt (deriv (fun c ↦ waveMomentum c (η c))) dP2 c₀)
    (hdP2_ne : dP2 ≠ 0)
    (hB_ne : normalFormB (hbr.babenko c₀ hc₀) (hbr.nonStagnation c₀ hc₀)
      (hbr.deriv_ne_zero c₀ hc₀) hker₀ (dη c₀) ≠ 0) :
    let B := normalFormB (hbr.babenko c₀ hc₀) (hbr.nonStagnation c₀ hc₀)
      (hbr.deriv_ne_zero c₀ hc₀) hker₀ (dη c₀)
    ∃ ε₀ > 0, ∃ σ : ℝ → ℝ,
      Ioo (c₀ - ε₀) (c₀ + ε₀) ⊆ I ∧
      (∀ c ∈ Ioo (c₀ - ε₀) (c₀ + ε₀), c ≠ c₀ →
        |σ c| < (1 / 2 : ℝ) ∧
        σ c ≠ 0 ∧
        σ c * B * dP2 * (c - c₀) < 0 ∧
        (bifurcationOp c (η c) (σ c)).IsInvertible ∧
        bifurcationOp c (η c) (σ c)
          ((bifurcationOp c (η c) (σ c)).inverse (bifurcationRhs (η c))) =
          bifurcationRhs (η c) ∧
        domBeta ((bifurcationOp c (η c) (σ c)).inverse (bifurcationRhs (η c))) = 0) ∧
      Tendsto σ (𝓝 c₀) (𝓝 0) ∧
      Tendsto (fun c ↦ σ c / (c - c₀)) (𝓝[≠] c₀) (𝓝 (-dP2 / B)) := by
  intro B
  have hd_det : criticalDeterminant c₀ (η c₀) (dη c₀) = 0 := by
    rw [← (hasDerivAt_waveMomentum hbr hc₀).deriv, hcrit]
  have hd_det_deriv : HasDerivAt (fun c ↦ criticalDeterminant c (η c) (dη c)) dP2 c₀ :=
    (hasDerivAt_criticalDeterminant_iff_deriv_waveMomentum hbr hc₀).2 hdP2
  have hη_cont : ContinuousAt η c₀ := (hbr.hasDerivAt c₀ hc₀).continuousAt
  have hinv₀_at : (bifurcationOp0 c₀ (η c₀)).IsInvertible :=
    isInvertible_bifurcationOp0 (hbr.babenko c₀ hc₀) (hbr.nonStagnation c₀ hc₀)
      (hbr.even c₀ hc₀) (hbr.deriv_ne_zero c₀ hc₀) hker₀
  have hinv₀_op : (bifurcationOp c₀ (η c₀) 0).IsInvertible := by
    have hEq : bifurcationOp c₀ (η c₀) 0 = bifurcationOp0 c₀ (η c₀) := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      rw [bifurcationOp_apply, zero_smul ℝ, sub_zero]
    rwa [hEq]
  have hev_inv0 : ∀ᶠ c in 𝓝 c₀, (bifurcationOp0 c (η c)).IsInvertible :=
    (eventually_isInvertible_bifurcationOp0 hη_cont hinv₀_at).1
  have hev_inv : ∀ᶠ p : ℝ × ℝ in 𝓝 (c₀, 0), (bifurcationOp p.1 (η p.1) p.2).IsInvertible :=
    (eventually_isInvertible_bifurcationOp_at hη_cont hinv₀_op).1
  have hG_at : ContinuousAt (fun p : ℝ × ℝ ↦ bifG η p.1 p.2) (c₀, 0) :=
    continuousAt_bifG_at_crit hη_cont hinv₀_at
  have hG0 : bifG η c₀ 0 = B := bifG_at_crit hbr hc₀ hker₀ hd_det hinv₀_at
  have hev_G : ∀ᶠ p : ℝ × ℝ in 𝓝 (c₀, 0), |bifG η p.1 p.2 - B| < |B| / 2 := by
    have ht : Tendsto (fun p : ℝ × ℝ ↦ bifG η p.1 p.2) (𝓝 (c₀, 0)) (𝓝 B) := by
      simpa only [hG0] using hG_at.tendsto
    exact ht (Metric.ball_mem_nhds B (by positivity : 0 < |B| / 2))
  have hprod : ∀ᶠ p : ℝ × ℝ in 𝓝 c₀ ×ˢ 𝓝 0,
      (bifurcationOp p.1 (η p.1) p.2).IsInvertible ∧ |bifG η p.1 p.2 - B| < |B| / 2 := by
    rw [← nhds_prod_eq]
    exact hev_inv.and hev_G
  rcases eventually_prod_iff.1 hprod with ⟨pC, hpC, qS, hqS, hpq⟩
  rcases Metric.mem_nhds_iff.1 hqS with ⟨δ₂, hδ₂_pos, hδ₂_sub⟩
  let r₀ : ℝ := min (δ₂ / 2) (1 / 4)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hδ₂_pos) (by norm_num)
  have hr₀_lt : r₀ < (1 / 2 : ℝ) := (min_le_right _ _).trans_lt (by norm_num)
  have hσ_mem : ∀ σ ∈ Icc (-r₀) r₀, qS σ := fun σ hσ ↦ hδ₂_sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have h1 : r₀ ≤ δ₂ / 2 := min_le_left _ _
    exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
  have hev_D_small : ∀ᶠ c in 𝓝 c₀, |criticalDeterminant c (η c) (dη c)| < r₀ * |B| / 4 := by
    have ht : Tendsto (fun c ↦ criticalDeterminant c (η c) (dη c)) (𝓝 c₀) (𝓝 0) := by
      simpa only [hd_det] using hd_det_deriv.continuousAt.tendsto
    have hball := ht (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < r₀ * |B| / 4))
    filter_upwards [hball] with c hc
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at hc
    exact hc
  have hev_D_slope : ∀ᶠ c in 𝓝 c₀,
      c ≠ c₀ → |slope (fun t ↦ criticalDeterminant t (η t) (dη t)) c₀ c - dP2| < |dP2| / 2 := by
    have hmem : {y : ℝ | |y - dP2| < |dP2| / 2} ∈ 𝓝 dP2 :=
      Metric.ball_mem_nhds dP2 (by positivity : 0 < |dP2| / 2)
    exact eventually_nhdsWithin_iff.1 (hd_det_deriv.tendsto_slope hmem)
  have hev_I : ∀ᶠ c in 𝓝 c₀, c ∈ I := hbr.isOpen.mem_nhds hc₀
  have hev_all : ∀ᶠ c in 𝓝 c₀,
      c ∈ I ∧ (bifurcationOp0 c (η c)).IsInvertible ∧ pC c ∧
        |criticalDeterminant c (η c) (dη c)| < r₀ * |B| / 4 ∧
        (c ≠ c₀ →
          |slope (fun t ↦ criticalDeterminant t (η t) (dη t)) c₀ c - dP2| < |dP2| / 2) :=
    hev_I.and (hev_inv0.and (hpC.and (hev_D_small.and hev_D_slope)))
  rcases Metric.mem_nhds_iff.1 hev_all with ⟨ε₀, hε₀_pos, hε₀_sub⟩
  have h_mem_eps : ∀ {c : ℝ}, c ∈ Ioo (c₀ - ε₀) (c₀ + ε₀) → c ∈ Metric.ball c₀ ε₀ := fun hc ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have hI_sub : Ioo (c₀ - ε₀) (c₀ + ε₀) ⊆ I := fun c hc ↦ (hε₀_sub (h_mem_eps hc)).1
  have hG_bounds : ∀ {c : ℝ}, c ∈ Ioo (c₀ - ε₀) (c₀ + ε₀) → ∀ {σ : ℝ}, σ ∈ Icc (-r₀) r₀ →
      (bifurcationOp c (η c) σ).IsInvertible ∧ 0 < B * bifG η c σ ∧ |B| / 2 < |bifG η c σ| := by
    intro c hc σ hσ
    have hpC_c : pC c := (hε₀_sub (h_mem_eps hc)).2.2.1
    obtain ⟨hinv_p, hG_p⟩ := hpq hpC_c (hσ_mem σ hσ)
    have hB_pos : 0 < B * bifG η c σ := by
      rcases abs_sub_lt_iff.1 hG_p with ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hB_ne with hB_neg | hB_pos
      · rw [abs_of_neg hB_neg] at h1 h2
        have hG_neg : bifG η c σ < 0 := by linarith
        exact mul_pos_of_neg_of_neg hB_neg hG_neg
      · rw [abs_of_pos hB_pos] at h1 h2
        have hG_gt : 0 < bifG η c σ := by linarith
        exact mul_pos hB_pos hG_gt
    have hG_abs : |B| / 2 < |bifG η c σ| := by
      have htri : |B| - |bifG η c σ| ≤ |B - bifG η c σ| := abs_sub_abs_le_abs_sub B (bifG η c σ)
      rw [abs_sub_comm] at htri
      linarith
    exact ⟨hinv_p, hB_pos, hG_abs⟩
  have h_exists_root : ∀ c : ℝ,
      c ∈ Ioo (c₀ - ε₀) (c₀ + ε₀) → c ≠ c₀ →
        ∃ σ : ℝ, |σ| < (1 / 2 : ℝ) ∧ σ ∈ Icc (-r₀) r₀ ∧
          bifScalar η dη c σ = 0 ∧ σ ≠ 0 ∧ σ * B * dP2 * (c - c₀) < 0 := fun c hc hne ↦ by
    have hc_all := hε₀_sub (h_mem_eps hc)
    exact exists_bifScalar_root hr₀_pos hr₀_lt hB_ne hdP2_ne hne hd_det
      hc_all.2.2.2.1 (hc_all.2.2.2.2 hne) (hG_bounds hc)
  let σ : ℝ → ℝ := fun c ↦
    if h : c ∈ Ioo (c₀ - ε₀) (c₀ + ε₀) ∧ c ≠ c₀ then
      Classical.choose (h_exists_root c h.1 h.2)
    else 0
  have hσ_spec : ∀ c ∈ Ioo (c₀ - ε₀) (c₀ + ε₀), c ≠ c₀ →
      |σ c| < (1 / 2 : ℝ) ∧ σ c ∈ Icc (-r₀) r₀ ∧
        bifScalar η dη c (σ c) = 0 ∧ σ c ≠ 0 ∧ σ c * B * dP2 * (c - c₀) < 0 := fun c hc hne ↦ by
    have heq : σ c = Classical.choose (h_exists_root c hc hne) := dite_eq_left ⟨hc, hne⟩
    rw [heq]
    exact Classical.choose_spec (h_exists_root c hc hne)
  have hσ_tendsto : Tendsto σ (𝓝 c₀) (𝓝 0) := by
    have hD_lim : Tendsto (fun c ↦ (2 / |B|) * ‖criticalDeterminant c (η c) (dη c)‖)
        (𝓝 c₀) (𝓝 0) := by
      have h0 : Tendsto (fun c ↦ ‖criticalDeterminant c (η c) (dη c)‖) (𝓝 c₀) (𝓝 0) := by
        simpa [hd_det] using hd_det_deriv.continuousAt.norm.tendsto
      simpa [mul_zero] using tendsto_const_nhds.mul h0
    refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hD_lim)
    filter_upwards [Ioo_mem_nhds (by linarith : c₀ - ε₀ < c₀) (by linarith : c₀ < c₀ + ε₀)]
      with c hc
    by_cases hne : c = c₀
    · have h0 : σ c = 0 := dite_eq_right fun h ↦ absurd hne h.2
      rw [h0, hne, hd_det]
      simp
    · obtain ⟨_, hbox, hscal, _, _⟩ := hσ_spec c hc hne
      have hG_abs : |B| / 2 < |bifG η c (σ c)| := (hG_bounds hc hbox).2.2
      have hG_pos : 0 < |bifG η c (σ c)| := lt_trans (by positivity) hG_abs
      have heq_mul : |σ c| * |bifG η c (σ c)| = |criticalDeterminant c (η c) (dη c)| := by
        have h1 : σ c * bifG η c (σ c) = -(criticalDeterminant c (η c) (dη c)) := by
          rw [bifScalar_def] at hscal
          linarith
        rw [← abs_mul, h1, abs_neg]
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have hB_abs_pos : 0 < |B| := abs_pos.2 hB_ne
      calc
        |σ c| = |criticalDeterminant c (η c) (dη c)| / |bifG η c (σ c)| :=
            eq_div_of_mul_eq hG_pos.ne' heq_mul
        _ ≤ |criticalDeterminant c (η c) (dη c)| / (|B| / 2) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hG_abs.le
        _ = (2 / |B|) * |criticalDeterminant c (η c) (dη c)| := by ring
  have h_ratio_tendsto : Tendsto (fun c ↦ σ c / (c - c₀)) (𝓝[≠] c₀) (𝓝 (-dP2 / B)) := by
    have h_pair : Tendsto (fun c : ℝ ↦ (c, σ c)) (𝓝[≠] c₀) (𝓝 (c₀, (0 : ℝ))) := by
      rw [nhds_prod_eq]
      exact (tendsto_id.mono_left (nhdsWithin_le_nhds (s := ({c₀}ᶜ : Set ℝ)))).prodMk
        (hσ_tendsto.mono_left (nhdsWithin_le_nhds (s := ({c₀}ᶜ : Set ℝ))))
    have h_g_lim : Tendsto (fun c ↦ bifG η c (σ c)) (𝓝[≠] c₀) (𝓝 B) := by
      have ht := hG_at.tendsto
      rw [hG0] at ht
      exact ht.comp h_pair
    have h_quot : Tendsto
        (fun c ↦ -(slope (fun t ↦ criticalDeterminant t (η t) (dη t)) c₀ c) / bifG η c (σ c))
        (𝓝[≠] c₀) (𝓝 (-dP2 / B)) :=
      (hd_det_deriv.tendsto_slope.neg).div h_g_lim hB_ne
    refine h_quot.congr' ?_
    have hnh : Ioo (c₀ - ε₀) (c₀ + ε₀) ∈ 𝓝[≠] c₀ :=
      nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [hnh, self_mem_nhdsWithin] with c hc hne
    have hne' : c ≠ c₀ := hne
    obtain ⟨_, hbox, hscal, _, _⟩ := hσ_spec c hc hne'
    have hG_ne : bifG η c (σ c) ≠ 0 := fun h0 ↦ by
      have h1 := (hG_bounds hc hbox).2.2
      rw [h0, abs_zero] at h1
      linarith [abs_pos.2 hB_ne]
    have hsl : slope (fun t ↦ criticalDeterminant t (η t) (dη t)) c₀ c =
        criticalDeterminant c (η c) (dη c) / (c - c₀) := by
      rw [slope_def_field, hd_det, sub_zero]
    rw [hsl]
    have hD_eq : criticalDeterminant c (η c) (dη c) = -(σ c * bifG η c (σ c)) := by
      rw [bifScalar_def] at hscal
      linarith
    rw [hD_eq]
    field_simp [hG_ne, sub_ne_zero.2 hne']
  refine ⟨ε₀, hε₀_pos, σ, hI_sub, fun c hc hne ↦ ?_, hσ_tendsto, h_ratio_tendsto⟩
  obtain ⟨habs, hbox, hscal, hσ_ne, hsign⟩ := hσ_spec c hc hne
  have hinv_c₀ : (bifurcationOp0 c (η c)).IsInvertible := (hε₀_sub (h_mem_eps hc)).2.1
  have hinv_c : (bifurcationOp c (η c) (σ c)).IsInvertible := (hG_bounds hc hbox).1
  refine ⟨habs, hσ_ne, hsign, hinv_c, hinv_c.self_apply_inverse _,
    domBeta_eq_zero_of_bifScalar_eq_zero hbr (hI_sub hc) hinv_c₀ hinv_c hscal⟩

/-- **Theorem 2** (`\label{theorem-bif}`, `main.tex:631-641`):
Under Assumptions 1 and 2 (`StokesWaveBranch I η dη` and `IsSimpleTranslationalKernel c₀ (η c₀)`),
let $c_0 > 1$ be a critical point of wave momentum ($\mathcal{P}'(c_0) = 0$) with
$\mathcal{P}''(c_0) = dP_2 \ne 0$ and normal form coefficient $\mathcal{B} \ne 0$. Then there
exists $\varepsilon_0 > 0$ such that:

* For $c \in (c_0, c_0 + \varepsilon_0)$:
  * if $\mathcal{B}\mathcal{P}''(c_0) < 0$, the spectral stability problem `\eqref{spec-Bab-eq}`
    admits two real eigenvalues $\pm \lambda(c)$ with $\lambda(c) > 0$, $\lambda(c) \to 0$, and
    $\lambda(c)^2 / (c - c_0) \to -\mathcal{P}''(c_0)/\mathcal{B}$ as $c \to c_0^+$;
  * if $\mathcal{B}\mathcal{P}''(c_0) > 0$, `\eqref{spec-Bab-eq}` admits two purely imaginary
    eigenvalues $\pm i\omega(c)$ with $\omega(c) > 0$, $\omega(c) \to 0$, and
    $-\omega(c)^2 / (c - c_0) \to -\mathcal{P}''(c_0)/\mathcal{B}$ as $c \to c_0^+$.
* For $c \in (c_0 - \varepsilon_0, c_0)$, the real and purely imaginary eigenvalues are exchanged
  to the opposite. -/
theorem theorem_bif {I : Set ℝ} {η dη : ℝ → Hper 3}
    (hbr : StokesWaveBranch I η dη) {c₀ : ℝ} (hc₀ : c₀ ∈ I)
    (hker₀ : IsSimpleTranslationalKernel c₀ (η c₀))
    (hcrit : deriv (fun c ↦ waveMomentum c (η c)) c₀ = 0)
    {dP2 : ℝ} (hdP2 : HasDerivAt (deriv (fun c ↦ waveMomentum c (η c))) dP2 c₀)
    (hdP2_ne : dP2 ≠ 0)
    (hB_ne : normalFormB (hbr.babenko c₀ hc₀) (hbr.nonStagnation c₀ hc₀)
      (hbr.deriv_ne_zero c₀ hc₀) hker₀ (dη c₀) ≠ 0) :
    let B := normalFormB (hbr.babenko c₀ hc₀) (hbr.nonStagnation c₀ hc₀)
      (hbr.deriv_ne_zero c₀ hc₀) hker₀ (dη c₀)
    1 < c₀ ∧ ∃ ε₀ > 0, ∃ lam ω : ℝ → ℝ,
      Ioo (c₀ - ε₀) (c₀ + ε₀) ⊆ I ∧
      (B * dP2 < 0 →
        (∀ c ∈ Ioo c₀ (c₀ + ε₀), 0 < lam c ∧
          (∃ v w : Hper 1, IsSpectralEigenvalueReal c (η c) (lam c) v w) ∧
          (∃ v w : Hper 1, IsSpectralEigenvalueReal c (η c) (-(lam c)) v w)) ∧
        Tendsto lam (𝓝[>] c₀) (𝓝 0) ∧
        Tendsto (fun c ↦ (lam c) ^ 2 / (c - c₀)) (𝓝[>] c₀) (𝓝 (-dP2 / B)) ∧
        (∀ c ∈ Ioo (c₀ - ε₀) c₀, 0 < ω c ∧
          (∃ vRe vIm wRe wIm : Hper 1,
            IsSpectralEigenvalueComplex c (η c) ((ω c : ℂ) * Complex.I) vRe vIm wRe wIm) ∧
          (∃ vRe vIm wRe wIm : Hper 1,
            IsSpectralEigenvalueComplex c (η c) (-((ω c : ℂ) * Complex.I)) vRe vIm wRe wIm)) ∧
        Tendsto ω (𝓝[<] c₀) (𝓝 0) ∧
        Tendsto (fun c ↦ -((ω c) ^ 2) / (c - c₀)) (𝓝[<] c₀) (𝓝 (-dP2 / B))) ∧
      (0 < B * dP2 →
        (∀ c ∈ Ioo c₀ (c₀ + ε₀), 0 < ω c ∧
          (∃ vRe vIm wRe wIm : Hper 1,
            IsSpectralEigenvalueComplex c (η c) ((ω c : ℂ) * Complex.I) vRe vIm wRe wIm) ∧
          (∃ vRe vIm wRe wIm : Hper 1,
            IsSpectralEigenvalueComplex c (η c) (-((ω c : ℂ) * Complex.I)) vRe vIm wRe wIm)) ∧
        Tendsto ω (𝓝[>] c₀) (𝓝 0) ∧
        Tendsto (fun c ↦ -((ω c) ^ 2) / (c - c₀)) (𝓝[>] c₀) (𝓝 (-dP2 / B)) ∧
        (∀ c ∈ Ioo (c₀ - ε₀) c₀, 0 < lam c ∧
          (∃ v w : Hper 1, IsSpectralEigenvalueReal c (η c) (lam c) v w) ∧
          (∃ v w : Hper 1, IsSpectralEigenvalueReal c (η c) (-(lam c)) v w)) ∧
        Tendsto lam (𝓝[<] c₀) (𝓝 0) ∧
        Tendsto (fun c ↦ (lam c) ^ 2 / (c - c₀)) (𝓝[<] c₀) (𝓝 (-dP2 / B))) := by
  intro B
  obtain ⟨ε₀, hε₀_pos, σ, hI_sub, hσ_prop, hσ_lim, h_ratio⟩ :=
    theorem_bif_normalForm hbr hc₀ hker₀ hcrit hdP2 hdP2_ne hB_ne
  let lam : ℝ → ℝ := fun c ↦ Real.sqrt (σ c)
  let ω : ℝ → ℝ := fun c ↦ Real.sqrt (-σ c)
  have h_real_branch : ∀ {c : ℝ}, c ∈ Ioo (c₀ - ε₀) (c₀ + ε₀) → c ≠ c₀ → 0 < σ c →
      0 < lam c ∧
        (∃ v w : Hper 1, IsSpectralEigenvalueReal c (η c) (lam c) v w) ∧
        (∃ v w : Hper 1, IsSpectralEigenvalueReal c (η c) (-(lam c)) v w) := by
    intro c hc hne hσ_pos
    obtain ⟨habs, _, _, _, hsol, hbeta⟩ := hσ_prop c hc hne
    have hσ1 : σ c ≠ 1 := by
      intro h1; rw [h1, abs_one] at habs; norm_num at habs
    have hcI := hI_sub hc
    have hsq : (lam c) ^ 2 = σ c := Real.sq_sqrt hσ_pos.le
    have hsq_neg : (-(lam c)) ^ 2 = σ c := by rw [neg_sq, hsq]
    refine ⟨Real.sqrt_pos.2 hσ_pos,
      ⟨_, _, spectralReal_of_bifurcationOp (hbr.even c hcI) (hbr.deriv_ne_zero c hcI) hσ1 hsq hsol
        hbeta⟩,
      ⟨_, _, spectralReal_of_bifurcationOp (hbr.even c hcI) (hbr.deriv_ne_zero c hcI) hσ1 hsq_neg
        hsol hbeta⟩⟩
  have h_imag_branch : ∀ {c : ℝ}, c ∈ Ioo (c₀ - ε₀) (c₀ + ε₀) → c ≠ c₀ → σ c < 0 →
      0 < ω c ∧
        (∃ vRe vIm wRe wIm : Hper 1,
          IsSpectralEigenvalueComplex c (η c) ((ω c : ℂ) * Complex.I) vRe vIm wRe wIm) ∧
        (∃ vRe vIm wRe wIm : Hper 1,
          IsSpectralEigenvalueComplex c (η c) (-((ω c : ℂ) * Complex.I)) vRe vIm wRe wIm) := by
    intro c hc hne hσ_neg
    obtain ⟨habs, _, _, _, hsol, hbeta⟩ := hσ_prop c hc hne
    have hσ1 : σ c ≠ 1 := by
      intro h1; rw [h1, abs_one] at habs; norm_num at habs
    have hcI := hI_sub hc
    have hsq : (ω c) ^ 2 = -σ c := Real.sq_sqrt (neg_pos.2 hσ_neg).le
    have hsq_neg : (-(ω c)) ^ 2 = -σ c := by rw [neg_sq, hsq]
    have hneg_eig := spectralComplex_of_bifurcationOp (hbr.even c hcI) (hbr.deriv_ne_zero c hcI)
      hσ1 hsq_neg hsol hbeta
    have hceq : ((-(ω c) : ℝ) : ℂ) * Complex.I = -((ω c : ℂ) * Complex.I) := by
      rw [Complex.ofReal_neg, neg_mul]
    rw [hceq] at hneg_eig
    refine ⟨Real.sqrt_pos.2 (neg_pos.2 hσ_neg),
      ⟨_, _, _, _, spectralComplex_of_bifurcationOp (hbr.even c hcI) (hbr.deriv_ne_zero c hcI)
        hσ1 hsq hsol hbeta⟩,
      ⟨_, _, _, _, hneg_eig⟩⟩
  have hlam_lim_gt : Tendsto lam (𝓝[>] c₀) (𝓝 0) := by
    have ht := (Real.continuous_sqrt.continuousAt.tendsto.comp hσ_lim).mono_left
      (nhdsWithin_le_nhds (s := Ioi c₀))
    rw [Real.sqrt_zero] at ht
    exact ht
  have hlam_lim_lt : Tendsto lam (𝓝[<] c₀) (𝓝 0) := by
    have ht := (Real.continuous_sqrt.continuousAt.tendsto.comp hσ_lim).mono_left
      (nhdsWithin_le_nhds (s := Iio c₀))
    rw [Real.sqrt_zero] at ht
    exact ht
  have hω_lim_gt : Tendsto ω (𝓝[>] c₀) (𝓝 0) := by
    have ht := (Real.continuous_sqrt.continuousAt.tendsto.comp hσ_lim.neg).mono_left
      (nhdsWithin_le_nhds (s := Ioi c₀))
    rw [neg_zero, Real.sqrt_zero] at ht
    exact ht
  have hω_lim_lt : Tendsto ω (𝓝[<] c₀) (𝓝 0) := by
    have ht := (Real.continuous_sqrt.continuousAt.tendsto.comp hσ_lim.neg).mono_left
      (nhdsWithin_le_nhds (s := Iio c₀))
    rw [neg_zero, Real.sqrt_zero] at ht
    exact ht
  refine ⟨hbr.speed_gt_one c₀ hc₀, ε₀, hε₀_pos, lam, ω, hI_sub, fun hBD_neg ↦ ?_,
    fun hBD_pos ↦ ?_⟩
  · have hright : ∀ c ∈ Ioo c₀ (c₀ + ε₀), 0 < σ c := fun c hc ↦ by
      have hc' : c ∈ Ioo (c₀ - ε₀) (c₀ + ε₀) := ⟨by linarith [hc.1], hc.2⟩
      have hsign := (hσ_prop c hc' hc.1.ne').2.2.1
      have hpos : 0 < -(B * dP2) * (c - c₀) := mul_pos (neg_pos.2 hBD_neg) (sub_pos.2 hc.1)
      nlinarith
    have hleft : ∀ c ∈ Ioo (c₀ - ε₀) c₀, σ c < 0 := fun c hc ↦ by
      have hc' : c ∈ Ioo (c₀ - ε₀) (c₀ + ε₀) := ⟨hc.1, by linarith [hc.2]⟩
      have hsign := (hσ_prop c hc' hc.2.ne).2.2.1
      have hneg : -(B * dP2) * (c - c₀) < 0 :=
        mul_neg_of_pos_of_neg (neg_pos.2 hBD_neg) (sub_neg.2 hc.2)
      nlinarith
    refine ⟨fun c hc ↦ h_real_branch ⟨by linarith [hc.1], hc.2⟩ hc.1.ne' (hright c hc),
      hlam_lim_gt, ?_,
      fun c hc ↦ h_imag_branch ⟨hc.1, by linarith [hc.2]⟩ hc.2.ne (hleft c hc),
      hω_lim_lt, ?_⟩
    · refine (h_ratio.mono_left (nhdsGT_le_nhdsNE c₀)).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by linarith : c₀ < c₀ + ε₀)] with c hc
      dsimp only [lam]
      rw [Real.sq_sqrt (hright c hc).le]
    · refine (h_ratio.mono_left (nhdsLT_le_nhdsNE c₀)).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (by linarith : c₀ - ε₀ < c₀)] with c hc
      dsimp only [ω]
      rw [Real.sq_sqrt (neg_pos.2 (hleft c hc)).le, neg_neg]
  · have hright : ∀ c ∈ Ioo c₀ (c₀ + ε₀), σ c < 0 := fun c hc ↦ by
      have hc' : c ∈ Ioo (c₀ - ε₀) (c₀ + ε₀) := ⟨by linarith [hc.1], hc.2⟩
      have hsign := (hσ_prop c hc' hc.1.ne').2.2.1
      have hpos : 0 < (B * dP2) * (c - c₀) := mul_pos hBD_pos (sub_pos.2 hc.1)
      nlinarith
    have hleft : ∀ c ∈ Ioo (c₀ - ε₀) c₀, 0 < σ c := fun c hc ↦ by
      have hc' : c ∈ Ioo (c₀ - ε₀) (c₀ + ε₀) := ⟨hc.1, by linarith [hc.2]⟩
      have hsign := (hσ_prop c hc' hc.2.ne).2.2.1
      have hneg : (B * dP2) * (c - c₀) < 0 := mul_neg_of_pos_of_neg hBD_pos (sub_neg.2 hc.2)
      nlinarith
    refine ⟨fun c hc ↦ h_imag_branch ⟨by linarith [hc.1], hc.2⟩ hc.1.ne' (hright c hc),
      hω_lim_gt, ?_,
      fun c hc ↦ h_real_branch ⟨hc.1, by linarith [hc.2]⟩ hc.2.ne (hleft c hc),
      hlam_lim_lt, ?_⟩
    · refine (h_ratio.mono_left (nhdsGT_le_nhdsNE c₀)).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by linarith : c₀ < c₀ + ε₀)] with c hc
      dsimp only [ω]
      rw [Real.sq_sqrt (neg_pos.2 (hright c hc)).le, neg_neg]
    · refine (h_ratio.mono_left (nhdsLT_le_nhdsNE c₀)).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (by linarith : c₀ - ε₀ < c₀)] with c hc
      dsimp only [lam]
      rw [Real.sq_sqrt (hleft c hc).le]

/-- **Remark 8** (`main.tex:715-718`): when the wave speed `c = c(s)` is parameterized by
steepness `s` near `s₀` with `c s₀ = c₀`, `HasDerivAt c c' s₀`, and `B * P''(c₀) * c'(s₀) < 0`
(accounting for alternating signs of `dc/ds` and `P''(c₀)` when `B` keeps constant sign), a new
pair of real unstable eigenvalues `±λ(s)` (`λ(s) > 0`, `λ(s) → 0`) bifurcates for `s > s₀`
(increasing steepness), while purely imaginary eigenvalues `±iω(s)` occur for `s < s₀`. -/
theorem theorem_bif_steepness {I : Set ℝ} {η dη : ℝ → Hper 3}
    (hbr : StokesWaveBranch I η dη) {c₀ : ℝ} (hc₀ : c₀ ∈ I)
    (hker₀ : IsSimpleTranslationalKernel c₀ (η c₀))
    (hcrit : deriv (fun c ↦ waveMomentum c (η c)) c₀ = 0)
    {dP2 : ℝ} (hdP2 : HasDerivAt (deriv (fun c ↦ waveMomentum c (η c))) dP2 c₀)
    (hdP2_ne : dP2 ≠ 0)
    (hB_ne : normalFormB (hbr.babenko c₀ hc₀) (hbr.nonStagnation c₀ hc₀)
      (hbr.deriv_ne_zero c₀ hc₀) hker₀ (dη c₀) ≠ 0)
    {c : ℝ → ℝ} {s₀ c' : ℝ} (hc_val : c s₀ = c₀) (hderiv_c : HasDerivAt c c' s₀)
    (hsign : normalFormB (hbr.babenko c₀ hc₀) (hbr.nonStagnation c₀ hc₀)
      (hbr.deriv_ne_zero c₀ hc₀) hker₀ (dη c₀) * dP2 * c' < 0) :
    ∃ δs > 0, ∃ lam ω : ℝ → ℝ,
      (∀ s ∈ Ioo s₀ (s₀ + δs), c s ∈ I ∧ 0 < lam s ∧
        (∃ v w : Hper 1, IsSpectralEigenvalueReal (c s) (η (c s)) (lam s) v w) ∧
        (∃ v w : Hper 1, IsSpectralEigenvalueReal (c s) (η (c s)) (-(lam s)) v w)) ∧
      Tendsto lam (𝓝[>] s₀) (𝓝 0) ∧
      (∀ s ∈ Ioo (s₀ - δs) s₀, c s ∈ I ∧ 0 < ω s ∧
        (∃ vRe vIm wRe wIm : Hper 1,
          IsSpectralEigenvalueComplex (c s) (η (c s)) ((ω s : ℂ) * Complex.I)
            vRe vIm wRe wIm) ∧
        (∃ vRe vIm wRe wIm : Hper 1,
          IsSpectralEigenvalueComplex (c s) (η (c s)) (-((ω s : ℂ) * Complex.I))
            vRe vIm wRe wIm)) ∧
      Tendsto ω (𝓝[<] s₀) (𝓝 0) := by
  let B := normalFormB (hbr.babenko c₀ hc₀) (hbr.nonStagnation c₀ hc₀)
    (hbr.deriv_ne_zero c₀ hc₀) hker₀ (dη c₀)
  obtain ⟨_, ε₀, hε₀_pos, lam0, ω0, hI_sub, hneg, hpos⟩ :=
    theorem_bif hbr hc₀ hker₀ hcrit hdP2 hdP2_ne hB_ne
  have hc'_ne : c' ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hsign; exact lt_irrefl 0 hsign
  have hcont_c : ContinuousAt c s₀ := hderiv_c.continuousAt
  have hc_ball : ∀ᶠ s in 𝓝 s₀, |c s - c₀| < ε₀ :=
    hcont_c.tendsto (by rw [hc_val]; exact Metric.ball_mem_nhds c₀ hε₀_pos)
  rcases lt_or_gt_of_ne hc'_ne with hc'_neg | hc'_pos
  · have hBD_pos : 0 < B * dP2 := by nlinarith
    obtain ⟨h_im, hω0_lim, _, h_re, hlam0_lim, _⟩ := hpos hBD_pos
    have h_gt_lt : ∀ᶠ s in 𝓝[>] s₀, c s ∈ Ioo (c₀ - ε₀) c₀ := by
      have hsl : ∀ᶠ s in 𝓝[>] s₀, slope c s₀ s < 0 :=
        (hderiv_c.tendsto_slope.mono_left (nhdsGT_le_nhdsNE s₀)) (Iio_mem_nhds hc'_neg)
      filter_upwards [hsl, self_mem_nhdsWithin, hc_ball.filter_mono nhdsWithin_le_nhds] with
        s hs_sl hs_gt hs_ball
      have hs_pos : 0 < s - s₀ := sub_pos.2 hs_gt
      have hc_lt : c s < c₀ := by
        rw [slope_def_field, hc_val] at hs_sl
        have hmul : (c s - c₀) / (s - s₀) * (s - s₀) < 0 := mul_neg_of_neg_of_pos hs_sl hs_pos
        rwa [div_mul_cancel₀ _ hs_pos.ne', sub_neg] at hmul
      exact ⟨by linarith [(abs_sub_lt_iff.1 hs_ball).2], hc_lt⟩
    have h_lt_gt : ∀ᶠ s in 𝓝[<] s₀, c s ∈ Ioo c₀ (c₀ + ε₀) := by
      have hsl : ∀ᶠ s in 𝓝[<] s₀, slope c s₀ s < 0 :=
        (hderiv_c.tendsto_slope.mono_left (nhdsLT_le_nhdsNE s₀)) (Iio_mem_nhds hc'_neg)
      filter_upwards [hsl, self_mem_nhdsWithin, hc_ball.filter_mono nhdsWithin_le_nhds] with
        s hs_sl hs_lt hs_ball
      have hs_neg : s - s₀ < 0 := sub_neg.2 hs_lt
      have hc_gt : c₀ < c s := by
        rw [slope_def_field, hc_val] at hs_sl
        have hmul : 0 < (c s - c₀) / (s - s₀) * (s - s₀) := mul_pos_of_neg_of_neg hs_sl hs_neg
        rwa [div_mul_cancel₀ _ hs_neg.ne, sub_pos] at hmul
      exact ⟨hc_gt, by linarith [(abs_sub_lt_iff.1 hs_ball).1]⟩
    rcases (mem_nhdsGT_iff_exists_Ioo_subset.1 h_gt_lt) with ⟨δ₁, hδ₁_gt, hδ₁_sub⟩
    rcases (mem_nhdsLT_iff_exists_Ioo_subset.1 h_lt_gt) with ⟨δ₂, hδ₂_lt, hδ₂_sub⟩
    let δs := min (δ₁ - s₀) (s₀ - δ₂)
    have hδs_pos : 0 < δs := lt_min (sub_pos.2 hδ₁_gt) (sub_pos.2 hδ₂_lt)
    refine ⟨δs, hδs_pos, fun s ↦ lam0 (c s), fun s ↦ ω0 (c s),
      fun s hs ↦ ?_, ?_, fun s hs ↦ ?_, ?_⟩
    · have hcs := hδ₁_sub ⟨hs.1, by linarith [hs.2, min_le_left (δ₁ - s₀) (s₀ - δ₂)]⟩
      exact ⟨hI_sub ⟨hcs.1, by linarith [hcs.2]⟩, h_re (c s) hcs⟩
    · refine hlam0_lim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
      · exact (hcont_c.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [hc_val])
      · filter_upwards [h_gt_lt] with s hs; exact hs.2
    · have hcs := hδ₂_sub ⟨by linarith [hs.1, min_le_right (δ₁ - s₀) (s₀ - δ₂)], hs.2⟩
      exact ⟨hI_sub ⟨by linarith [hcs.1], hcs.2⟩, h_im (c s) hcs⟩
    · refine hω0_lim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
      · exact (hcont_c.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [hc_val])
      · filter_upwards [h_lt_gt] with s hs; exact hs.1
  · have hBD_neg : B * dP2 < 0 := by nlinarith
    obtain ⟨h_re, hlam0_lim, _, h_im, hω0_lim, _⟩ := hneg hBD_neg
    have h_gt_gt : ∀ᶠ s in 𝓝[>] s₀, c s ∈ Ioo c₀ (c₀ + ε₀) := by
      have hsl : ∀ᶠ s in 𝓝[>] s₀, 0 < slope c s₀ s :=
        (hderiv_c.tendsto_slope.mono_left (nhdsGT_le_nhdsNE s₀)) (Ioi_mem_nhds hc'_pos)
      filter_upwards [hsl, self_mem_nhdsWithin, hc_ball.filter_mono nhdsWithin_le_nhds] with
        s hs_sl hs_gt hs_ball
      have hs_pos : 0 < s - s₀ := sub_pos.2 hs_gt
      have hc_gt : c₀ < c s := by
        rw [slope_def_field, hc_val] at hs_sl
        have hmul : 0 < (c s - c₀) / (s - s₀) * (s - s₀) := mul_pos hs_sl hs_pos
        rwa [div_mul_cancel₀ _ hs_pos.ne', sub_pos] at hmul
      exact ⟨hc_gt, by linarith [(abs_sub_lt_iff.1 hs_ball).1]⟩
    have h_lt_lt : ∀ᶠ s in 𝓝[<] s₀, c s ∈ Ioo (c₀ - ε₀) c₀ := by
      have hsl : ∀ᶠ s in 𝓝[<] s₀, 0 < slope c s₀ s :=
        (hderiv_c.tendsto_slope.mono_left (nhdsLT_le_nhdsNE s₀)) (Ioi_mem_nhds hc'_pos)
      filter_upwards [hsl, self_mem_nhdsWithin, hc_ball.filter_mono nhdsWithin_le_nhds] with
        s hs_sl hs_lt hs_ball
      have hs_neg : s - s₀ < 0 := sub_neg.2 hs_lt
      have hc_lt : c s < c₀ := by
        rw [slope_def_field, hc_val] at hs_sl
        have hmul : (c s - c₀) / (s - s₀) * (s - s₀) < 0 := mul_neg_of_pos_of_neg hs_sl hs_neg
        rwa [div_mul_cancel₀ _ hs_neg.ne, sub_neg] at hmul
      exact ⟨by linarith [(abs_sub_lt_iff.1 hs_ball).2], hc_lt⟩
    rcases (mem_nhdsGT_iff_exists_Ioo_subset.1 h_gt_gt) with ⟨δ₁, hδ₁_gt, hδ₁_sub⟩
    rcases (mem_nhdsLT_iff_exists_Ioo_subset.1 h_lt_lt) with ⟨δ₂, hδ₂_lt, hδ₂_sub⟩
    let δs := min (δ₁ - s₀) (s₀ - δ₂)
    have hδs_pos : 0 < δs := lt_min (sub_pos.2 hδ₁_gt) (sub_pos.2 hδ₂_lt)
    refine ⟨δs, hδs_pos, fun s ↦ lam0 (c s), fun s ↦ ω0 (c s),
      fun s hs ↦ ?_, ?_, fun s hs ↦ ?_, ?_⟩
    · have hcs := hδ₁_sub ⟨hs.1, by linarith [hs.2, min_le_left (δ₁ - s₀) (s₀ - δ₂)]⟩
      exact ⟨hI_sub ⟨by linarith [hcs.1], hcs.2⟩, h_re (c s) hcs⟩
    · refine hlam0_lim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
      · exact (hcont_c.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [hc_val])
      · filter_upwards [h_gt_gt] with s hs; exact hs.1
    · have hcs := hδ₂_sub ⟨by linarith [hs.1, min_le_right (δ₁ - s₀) (s₀ - δ₂)], hs.2⟩
      exact ⟨hI_sub ⟨hcs.1, by linarith [hcs.2]⟩, h_im (c s) hcs⟩
    · refine hω0_lim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
      · exact (hcont_c.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [hc_val])
      · filter_upwards [h_lt_lt] with s hs; exact hs.2

/-! ### Non-Vacuity Witnesses -/

private lemma cosMode_one_ne_zero (m : ℕ) : cosMode m (mode1 1) ≠ 0 := by
  intro h
  have hc := congrArg (fun f : Hper m ↦ torusCosCoeff f.val (mode1 1)) h
  rw [torusCosCoeff_cosMode, PeriodicSobolev.val_zero,
    torusCosCoeff_zero_periodic Real.two_pi_pos] at hc
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) +
      (if mode1 1 = -mode1 1 then (1 / 2 : ℝ) else 0) := by
    split_ifs <;> norm_num
  simp only [↓reduceIte] at hc
  linarith

private lemma sinMode_one_ne_zero (m : ℕ) : sinMode m (mode1 1) ≠ 0 := by
  intro h
  have hs := congrArg (fun f : Hper m ↦ torusSinCoeff f.val (mode1 1)) h
  rw [torusSinCoeff_sinMode, PeriodicSobolev.val_zero,
    torusSinCoeff_zero_periodic Real.two_pi_pos] at hs
  have hne : mode1 1 ≠ -mode1 1 := by
    intro heq
    have hz := congrArg (fun f : Fin 1 → ℤ ↦ f 0) heq
    simp at hz
  simp only [hne, ↓reduceIte, zero_sub] at hs
  norm_num at hs

private lemma toLower_cosMode_nf {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (k : Fin 1 → ℤ) :
    PeriodicSobolev.toLower h (cosMode m₂ k) = cosMode m₁ k := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun n ↦ ?_) (fun n ↦ ?_) <;>
    simp [PeriodicSobolev.val_toLower]

private lemma toLower_sinMode_nf {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (k : Fin 1 → ℤ) :
    PeriodicSobolev.toLower h (sinMode m₂ k) = sinMode m₁ k := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun n ↦ ?_) (fun n ↦ ?_) <;>
    simp [PeriodicSobolev.val_toLower]

private lemma mode1_one_ne_neg : mode1 1 ≠ mode1 (-1) := fun h ↦ by
  have hz := congrArg (fun f : Fin 1 → ℤ ↦ f 0) h
  simp at hz

private lemma hilbertOp_cosMode_one (m : ℕ) :
    hilbertOp m (cosMode m (mode1 1)) = -(sinMode m (mode1 1)) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_hilbertOp, torusSinCoeff_cosMode, mul_zero, PeriodicSobolev.val_neg,
      torusCosCoeff_neg_periodic Real.two_pi_pos, torusCosCoeff_sinMode, neg_zero]
  · rw [torusSinCoeff_hilbertOp, torusCosCoeff_cosMode, PeriodicSobolev.val_neg,
      torusSinCoeff_neg_periodic Real.two_pi_pos, torusSinCoeff_sinMode, neg_mode1]
    rcases eq_or_ne k (mode1 1) with rfl | h1
    · simp [mode1_one_ne_neg, intSgn_def]
    · rcases eq_or_ne k (mode1 (-1)) with rfl | h2
      · simp [mode1_one_ne_neg.symm, intSgn_def]
      · simp [h1, h2]

private lemma hilbertOp_sinMode_one (m : ℕ) :
    hilbertOp m (sinMode m (mode1 1)) = cosMode m (mode1 1) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_hilbertOp, torusSinCoeff_sinMode, torusCosCoeff_cosMode, neg_mode1]
    rcases eq_or_ne k (mode1 1) with rfl | h1
    · simp [mode1_one_ne_neg, intSgn_def]
    · rcases eq_or_ne k (mode1 (-1)) with rfl | h2
      · simp [mode1_one_ne_neg.symm, intSgn_def]
      · simp [h1, h2]
  · simp

private lemma kOp_cosMode_one (m : ℕ) :
    kOp m (cosMode (m + 1) (mode1 1)) = cosMode m (mode1 1) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_kOp, torusCosCoeff_cosMode, torusCosCoeff_cosMode, neg_mode1]
    rcases eq_or_ne k (mode1 1) with rfl | h1
    · simp
    · rcases eq_or_ne k (mode1 (-1)) with rfl | h2
      · simp
      · simp [h1, h2]
  · simp

private lemma kOp_sinMode_one (m : ℕ) :
    kOp m (sinMode (m + 1) (mode1 1)) = sinMode m (mode1 1) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · simp
  · rw [torusSinCoeff_kOp, torusSinCoeff_sinMode, torusSinCoeff_sinMode, neg_mode1]
    rcases eq_or_ne k (mode1 1) with rfl | h1
    · simp
    · rcases eq_or_ne k (mode1 (-1)) with rfl | h2
      · simp
      · simp [h1, h2]

private lemma mulOp0_zero_left (u : Hper 0) : mulOp0 (0 : Hper 2) u = 0 := by
  have h : mulOp0 ((0 : ℝ) • (0 : Hper 2)) u = (0 : ℝ) • mulOp0 (0 : Hper 2) u :=
    mulOp0_smul_left 0 0 u
  simpa only [zero_smul] using h

private lemma mulOp1_zero_left (v : Hper 1) : mulOp1 (0 : Hper 3) v = 0 := by
  apply PeriodicSobolev.toLower_injective (Nat.zero_le 1)
  rw [toLower_mulOp1, map_zero, mulOp0_zero_left, map_zero]

private lemma mOp_zero_nf (v : Hper 0) : mOp (0 : Hper 3) v = v := by
  rw [mOp_apply, map_zero, add_zero, mulOp0_constOne_left, map_zero, mulOp0_zero_left, add_zero]

private lemma mAdjOp_zero_nf (w : Hper 0) : mAdjOp (0 : Hper 3) w = w := by
  rw [mAdjOp_apply, map_zero, add_zero, mulOp0_constOne_left, map_zero, mulOp0_zero_left,
    map_zero, sub_zero]

private lemma lOp_zero_nf (c : ℝ) (v : Hper 1) :
    lOp c (0 : Hper 3) v = (c ^ 2) • kOp 0 v - PeriodicSobolev.toLower (Nat.zero_le 1) v := by
  rw [lOp_apply, map_zero, add_zero, mulOp0_constOne_left, map_zero, mulOp0_zero_left, sub_zero,
    mulOp1_zero_left, map_zero, sub_zero]

private lemma sqHper1_zero_nf : sqHper1 (0 : Hper 3) = 0 := by
  apply PeriodicSobolev.toLower_injective (Nat.zero_le 1)
  rw [toLower_sqHper1, map_zero, mulOp0_zero_left, map_zero]

/-- Explicit non-vacuity witness for `IsSpectralEigenvalueComplex`: flat water (`c = 2`,
`η = 0`) satisfies `IsBabenkoSolution`, `NonStagnation`, `ZeroMeanConstraint`, and
`IsSimpleTranslationalKernel`, and admits the exact purely imaginary dispersion eigenvalue
`λ = i` (`ω = 1 > 0`) with fundamental harmonic eigenfunction `(cos u + i sin u, -sin u + i cos u)`.
-/
theorem nonvacuity_spectralEigenvalueComplex_flat_water :
    ∃ (c : ℝ) (η : Hper 3) (ω : ℝ) (vRe vIm wRe wIm : Hper 1),
      1 < c ∧ 0 < ω ∧
      IsBabenkoSolution c η ∧ NonStagnation c η ∧ ZeroMeanConstraint η ∧
      IsSimpleTranslationalKernel c η ∧ (blockBOp c η).IsInvertible ∧
      IsSpectralEigenvalueComplex c η ((ω : ℂ) * Complex.I) vRe vIm wRe wIm := by
  refine ⟨2, 0, 1, cosMode 1 (mode1 1), sinMode 1 (mode1 1), -(sinMode 1 (mode1 1)),
    cosMode 1 (mode1 1), by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isBabenkoSolution_iff, babenkoResidual_def]
    simp only [map_zero, smul_zero, sqHper1_zero_nf, sub_zero]
  · rw [nonStagnation_iff]
    intro x
    rw [map_zero, contRep_zero, ContinuousMap.coe_zero, Pi.zero_apply]
    norm_num
  · rw [zeroMeanConstraint_iff, massFunctional_def]
    simp only [map_zero, inner0_def, inner_zero_left, mul_zero]
  · rw [isSimpleTranslationalKernel_iff]
    intro v hv
    refine ⟨0, ?_⟩
    rw [zero_smul]
    rw [lOp_zero_nf] at hv
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
    · have hk := congrArg (fun f : Hper 0 ↦ torusCosCoeff f.val k) hv
      rw [PeriodicSobolev.val_sub, torusCosCoeff_sub_periodic Real.two_pi_pos,
        PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic Real.two_pi_pos,
        torusCosCoeff_kOp, PeriodicSobolev.val_toLower, PeriodicSobolev.val_zero,
        torusCosCoeff_zero_periodic Real.two_pi_pos] at hk
      have hne : (2 : ℝ) ^ 2 * |(k 0 : ℝ)| - 1 ≠ 0 := by
        by_cases hk0 : k 0 = 0
        · simp [hk0]
        · have hge : (1 : ℝ) ≤ |(k 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
          linarith
      have hmul : ((2 : ℝ) ^ 2 * |(k 0 : ℝ)| - 1) * torusCosCoeff v.val k = 0 := by linarith
      rw [PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic Real.two_pi_pos]
      exact (mul_eq_zero.1 hmul).resolve_left hne
    · have hk := congrArg (fun f : Hper 0 ↦ torusSinCoeff f.val k) hv
      rw [PeriodicSobolev.val_sub, torusSinCoeff_sub_periodic Real.two_pi_pos,
        PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic Real.two_pi_pos,
        torusSinCoeff_kOp, PeriodicSobolev.val_toLower, PeriodicSobolev.val_zero,
        torusSinCoeff_zero_periodic Real.two_pi_pos] at hk
      have hne : (2 : ℝ) ^ 2 * |(k 0 : ℝ)| - 1 ≠ 0 := by
        by_cases hk0 : k 0 = 0
        · simp [hk0]
        · have hge : (1 : ℝ) ≤ |(k 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
          linarith
      have hmul : ((2 : ℝ) ^ 2 * |(k 0 : ℝ)| - 1) * torusSinCoeff v.val k = 0 := by linarith
      rw [PeriodicSobolev.val_zero, torusSinCoeff_zero_periodic Real.two_pi_pos]
      exact (mul_eq_zero.1 hmul).resolve_left hne
  · refine isInvertible_blockBOp (by norm_num) ?_ ?_
    · rw [isBabenkoSolution_iff, babenkoResidual_def]
      simp only [map_zero, smul_zero, sqHper1_zero_nf, sub_zero]
    · rw [nonStagnation_iff]
      intro x
      rw [map_zero, contRep_zero, ContinuousMap.coe_zero, Pi.zero_apply]
      norm_num
  · refine isSpectralEigenvalueComplex_of_imag (Or.inl (cosMode_one_ne_zero 1)) ?_ ?_ ?_ ?_
    · rw [map_neg, kOp_sinMode_one, toLower_sinMode_nf, mOp_zero_nf, one_smul]
    · rw [kOp_cosMode_one, toLower_cosMode_nf, mOp_zero_nf, one_smul]
    · rw [lOp_zero_nf, kOp_cosMode_one, toLower_cosMode_nf, toLower_sinMode_nf, mAdjOp_zero_nf,
        hilbertOp_sinMode_one, one_smul]
      module
    · rw [lOp_zero_nf, kOp_sinMode_one, map_neg, toLower_sinMode_nf, mAdjOp_zero_nf,
        toLower_cosMode_nf, hilbertOp_cosMode_one, one_smul]
      module

/-- Explicit non-vacuity witness showing that `evenSubmodule 1`, `oddSubmodule 1`,
`BifurcationDom`, and `IsEvenPeriodic` / `derivOp 2 η ≠ 0` are inhabited by nonzero functions
in `Hper`. -/
theorem nonvacuity_babenko_and_bordered_operator :
    ∃ (η : Hper 3) (vO : oddSubmodule 1) (vE : evenSubmodule 1),
      η ≠ 0 ∧ derivOp 2 η ≠ 0 ∧ IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 3) η) ∧
      (vO : Hper 1) ≠ 0 ∧ (vE : Hper 1) ≠ 0 ∧
      ((vO, (1 : ℝ)), (vE, vE)) ≠ (0 : BifurcationDom) := by
  refine ⟨cosMode 3 (mode1 1),
    ⟨sinMode 1 (mode1 1), by
      rw [mem_oddSubmodule_iff, toLower_sinMode_nf]
      exact fun k ↦ by simp⟩,
    ⟨cosMode 1 (mode1 1), by
      rw [mem_evenSubmodule_iff, toLower_cosMode_nf]
      exact fun k ↦ by simp⟩,
    cosMode_one_ne_zero 3, ?_, fun k ↦ by simp [toLower_cosMode_nf],
    sinMode_one_ne_zero 1, cosMode_one_ne_zero 1, fun h ↦ by
      have hc := congrArg (fun x : BifurcationDom ↦ x.1.2) h
      norm_num at hc⟩
  intro h
  have hs := congrArg (fun f : Hper 2 ↦ torusSinCoeff f.val (mode1 1)) h
  rw [torusSinCoeff_derivOp, torusCosCoeff_cosMode, PeriodicSobolev.val_zero,
    torusSinCoeff_zero_periodic Real.two_pi_pos] at hs
  have hpos : (0 : ℝ) < (mode1 1 0 : ℝ) *
      ((if mode1 1 = mode1 1 then (1 / 2 : ℝ) else 0) +
        if mode1 1 = -mode1 1 then 1 / 2 else 0) := by
    simp only [mode1_zero, Int.cast_one, ↓reduceIte, one_mul]
    split_ifs <;> norm_num
  linarith

end Papers.arxiv_2503_15713
