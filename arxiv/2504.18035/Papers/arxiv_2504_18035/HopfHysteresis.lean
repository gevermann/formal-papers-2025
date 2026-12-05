module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: D
Bhanu Prakash and D K K Vamsi, "Dynamics and Control of Additional Food Provided Prey-Predator
Systems exhibiting Holling Type-III Functional Response and Intra-specific Competition among
Predators", arXiv:2504.18035 (v1), https://arxiv.org/abs/2504.18035. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2504_18035.Stability

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hopf Bifurcation and Hysteresis Loop Analysis

Formalization of Subsections 6.3 and 6.4 (`sec:3iscdbifur`) of D Bhanu Prakash and D K K Vamsi,
*Dynamics and Control of Additional Food Provided Prey-Predator Systems exhibiting Holling Type-III
Functional Response and Intra-specific Competition among Predators* (`arXiv:2504.18035v1`):

- **Subsection 6.3 (Hopf bifurcation in `ε`)**:
  at `γ = 15, α = 0.1, ξ = 0.45, δ = 0.45, m = 0.28`, proof that `Det J(E^*) > 0` for all
  `0 < ε ≤ 0.04` (`hopf_benchmark_det_pos`), `Tr J(E^*) > 0` (unstable focus/node) at `ε = 0.035`,
  `Tr J(E^*) < 0` and `Det J(E^*) > 0` (locally asymptotically stable upper equilibrium) at
  `ε = 0.045`, and existence of a critical Hopf value `ε_H ∈ (0.030, 0.035)` where
  `Tr J(E^*(ε_H)) = 0` and `Det J(E^*(ε_H)) > 0`.
- **Subsection 6.4 (Hysteresis S-curve and saddle-node folds in `ε`)**:
  explicit rational equilibrium curve `hysteresisEpsOfX`, exact characterization of interior
  equilibria, and for `γ = 15, α = 0.1, ξ = 1, δ = 0.3, m = 0.258`: existence of three distinct
  coexistence equilibria across `ε ∈ [0.012, 0.015]`, two saddle-node turning points (folds) of
  the S-curve via Rolle's theorem, and bistability of the two outer branches at `ε = 0.013`.

## Main declarations

- `Papers.arxiv_2504_18035.hopf_benchmark_det_pos`,
  `Papers.arxiv_2504_18035.hopf_benchmark_unstable_at_035`,
  `Papers.arxiv_2504_18035.hopf_benchmark_stable_at_045`,
  `Papers.arxiv_2504_18035.hopf_benchmark_exists_critical_eps`: Subsection 6.3.
- `Papers.arxiv_2504_18035.hysteresisEpsOfX`,
  `Papers.arxiv_2504_18035.interiorEquilibrium_iff_hysteresisEpsOfX`,
  `Papers.arxiv_2504_18035.hysteresis_three_interiorEquilibria`,
  `Papers.arxiv_2504_18035.hysteresis_two_folds`,
  `Papers.arxiv_2504_18035.hysteresis_bistability_at_013`: Subsection 6.4.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2504_18035

/-! ### 1. Hopf Bifurcation in `ε` (Subsection 6.3) -/

section HopfBifurcation

private lemma shift_pow_bounds {x c r : ℝ} (hr : 0 ≤ r) (hlo : c - r ≤ x) (hhi : x ≤ c + r) :
    let t := x - c;
    -r ≤ t ∧ t ≤ r ∧ 0 ≤ t ^ 2 ∧ t ^ 2 ≤ r ^ 2 ∧
    -r ^ 3 ≤ t ^ 3 ∧ t ^ 3 ≤ r ^ 3 ∧
    0 ≤ t ^ 4 ∧ t ^ 4 ≤ r ^ 4 ∧ -r ^ 5 ≤ t ^ 5 ∧ t ^ 5 ≤ r ^ 5 := by
  intro t
  have ht_lo : -r ≤ t := by linarith
  have ht_hi : t ≤ r := by linarith
  have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
  have ht2 : t ^ 2 ≤ r ^ 2 := by nlinarith only [ht_lo, ht_hi]
  have ht3_lo : -r ^ 3 ≤ t ^ 3 := by nlinarith only [ht_lo, ht2, hr]
  have ht3_hi : t ^ 3 ≤ r ^ 3 := by nlinarith only [ht_hi, ht2, hr]
  have ht4_nn : 0 ≤ t ^ 4 := by nlinarith only [ht2_nn]
  have ht4 : t ^ 4 ≤ r ^ 4 := by nlinarith only [ht2, ht2_nn]
  have ht5_lo : -r ^ 5 ≤ t ^ 5 := by nlinarith only [ht_lo, ht4, ht4_nn, hr]
  have ht5_hi : t ^ 5 ≤ r ^ 5 := by nlinarith only [ht_hi, ht4, ht4_nn, hr]
  exact ⟨ht_lo, ht_hi, ht2_nn, ht2, ht3_lo, ht3_hi, ht4_nn, ht4, ht5_lo, ht5_hi⟩

private lemma hopf_benchmark_x_lt_two {ε x : ℝ} (hε_ub : ε ≤ 4 / 100)
    (hx_lt15 : x < 15)
    (hpoly : x * ((17 / 100 : ℝ) * x ^ 2 - 901 / 10000) =
      ε * (1 - x / 15) * (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 2) : x < 2 := by
  by_contra hge; push Not at hge
  have hpoly_ub : x * ((17 / 100 : ℝ) * x ^ 2 - 901 / 10000) ≤
      (4 / 100 : ℝ) * (1 - x / 15) * (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 2 := by
    rw [hpoly]
    have h1 : 0 ≤ 1 - x / 15 := by linarith
    have h2 : 0 ≤ (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 2 := sq_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε_ub h1) h2
  have hshift : ∀ c r : ℝ, 0 ≤ r → c - r ≤ x → x ≤ c + r →
      (∀ t : ℝ, -r ≤ t → t ≤ r → 0 ≤ t ^ 2 → t ^ 2 ≤ r ^ 2 →
        -r ^ 3 ≤ t ^ 3 → t ^ 3 ≤ r ^ 3 →
        0 ≤ t ^ 4 → t ^ 4 ≤ r ^ 4 → -r ^ 5 ≤ t ^ 5 → t ^ 5 ≤ r ^ 5 →
        (4 / 100 : ℝ) * (1 - (c + t) / 15) * (1 + (c + t) ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 2 <
          (c + t) * ((17 / 100 : ℝ) * (c + t) ^ 2 - 901 / 10000)) →
      False := fun c r hr hlo hhi hstrict ↦ by
    obtain ⟨ht_lo, ht_hi, ht2_nn, ht2, ht3_lo, ht3_hi, ht4_nn, ht4, ht5_lo, ht5_hi⟩ :=
      shift_pow_bounds hr hlo hhi
    have hpoly' := hpoly_ub
    rw [show x = c + (x - c) by ring] at hpoly'
    have hs := hstrict (x - c) ht_lo ht_hi ht2_nn ht2 ht3_lo ht3_hi ht4_nn ht4 ht5_lo ht5_hi
    linarith only [hpoly', hs]
  rcases le_or_gt x 3 with h1 | h1
  · refine hshift (5 / 2) (1 / 2) (by norm_num) (by linarith) (by linarith)
      fun t ht_lo ht_hi ht2_nn ht2 ht3_lo ht3_hi ht4_nn ht4 ht5_lo ht5_hi ↦ ?_
    ring_nf
    linarith only [ht_lo, ht_hi, ht2_nn, ht2, ht3_lo, ht3_hi, ht4_nn, ht4, ht5_lo, ht5_hi]
  rcases le_or_gt x 4 with h2 | h2
  · refine hshift (7 / 2) (1 / 2) (by norm_num) (by linarith) (by linarith)
      fun t ht_lo ht_hi ht2_nn ht2 ht3_lo ht3_hi ht4_nn ht4 ht5_lo ht5_hi ↦ ?_
    ring_nf
    linarith only [ht_lo, ht_hi, ht2_nn, ht2, ht3_lo, ht3_hi, ht4_nn, ht4, ht5_lo, ht5_hi]
  rcases le_or_gt x 6 with h3 | h3
  · refine hshift 5 1 (by norm_num) (by linarith) (by linarith)
      fun t ht_lo ht_hi ht2_nn ht2 ht3_lo ht3_hi ht4_nn ht4 ht5_lo ht5_hi ↦ ?_
    ring_nf
    linarith only [ht_lo, ht_hi, ht2_nn, ht2, ht3_lo, ht3_hi, ht4_nn, ht4, ht5_lo, ht5_hi]
  rcases le_or_gt x 8 with h4 | h4
  · refine hshift 7 1 (by norm_num) (by linarith) (by linarith)
      fun t ht_lo ht_hi ht2_nn ht2 ht3_lo ht3_hi ht4_nn ht4 ht5_lo ht5_hi ↦ ?_
    ring_nf
    linarith only [ht_lo, ht_hi, ht2_nn, ht2, ht3_lo, ht3_hi, ht4_nn, ht4, ht5_lo, ht5_hi]
  rcases le_or_gt x (19 / 2) with h5 | h5
  · refine hshift (35 / 4) (3 / 4) (by norm_num) (by linarith) (by linarith)
      fun t ht_lo ht_hi ht2_nn ht2 ht3_lo ht3_hi ht4_nn ht4 ht5_lo ht5_hi ↦ ?_
    ring_nf
    linarith only [ht_lo, ht_hi, ht2_nn, ht2, ht3_lo, ht3_hi, ht4_nn, ht4, ht5_lo, ht5_hi]
  rcases le_or_gt x 11 with h6 | h6
  · refine hshift (41 / 4) (3 / 4) (by norm_num) (by linarith) (by linarith)
      fun t ht_lo ht_hi ht2_nn ht2 ht3_lo ht3_hi ht4_nn ht4 ht5_lo ht5_hi ↦ ?_
    ring_nf
    linarith only [ht_lo, ht_hi, ht2_nn, ht2, ht3_lo, ht3_hi, ht4_nn, ht4, ht5_lo, ht5_hi]
  rcases le_or_gt x 13 with h7 | h7
  · refine hshift 12 1 (by norm_num) (by linarith) (by linarith)
      fun t ht_lo ht_hi ht2_nn ht2 ht3_lo ht3_hi ht4_nn ht4 ht5_lo ht5_hi ↦ ?_
    ring_nf
    linarith only [ht_lo, ht_hi, ht2_nn, ht2, ht3_lo, ht3_hi, ht4_nn, ht4, ht5_lo, ht5_hi]
  · refine hshift 14 1 (by norm_num) (by linarith) (by linarith)
      fun t ht_lo ht_hi ht2_nn ht2 ht3_lo ht3_hi ht4_nn ht4 ht5_lo ht5_hi ↦ ?_
    ring_nf
    linarith only [ht_lo, ht_hi, ht2_nn, ht2, ht3_lo, ht3_hi, ht4_nn, ht4, ht5_lo, ht5_hi]

/-- For the Hopf benchmark (`γ = 15, δ = 9/20, m = 7/25, α = 1/10, ξ = 9/20`), every interior
equilibrium `(x^*, y^*) ∈ posQuad` at any `ε ∈ (0, 0.04]` satisfies `Det J(x^*, y^*) > 0`. -/
theorem hopf_benchmark_det_pos {ε x y : ℝ} (hε : 0 < ε) (hε_ub : ε ≤ 4 / 100)
    (hx : 0 < x) (hy : 0 < y)
    (heq : rescaledField 15 (9 / 20) (7 / 25) ε (1 / 10) (9 / 20) (x, y) = 0) :
    0 < (rescaledJacobian 15 (9 / 20) (7 / 25) ε (1 / 10) (9 / 20) x y).det := by
  have hdet_eq := rescaledJacobian_det_eq_of_interior (γ := 15) (δ := 9 / 20) (m := 7 / 25)
    (ε := ε) (α := 1 / 10) (ξ := 9 / 20) (by norm_num) (by norm_num) (by norm_num)
    hx.ne' hy.ne' heq
  rw [hdet_eq]
  have hden : 0 < 1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20) := by positivity
  have hy_eq : x * y = (1 - x / 15) * (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) := by
    have hf := congrArg Prod.fst heq
    simp only [rescaledField_apply, rescaledFst_def, Prod.fst_zero] at hf
    have hmul : x * ((1 - x / 15) * (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) - x * y) = 0 := by
      field_simp [hden.ne'] at hf
      linarith
    rcases mul_eq_zero.mp hmul with hx0 | hlin
    · exact absurd hx0 hx.ne'
    · linarith
  have hx_lt15 : x < 15 := by
    have hpos : 0 < (1 - x / 15) * (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) := by
      rw [← hy_eq]; exact mul_pos hx hy
    have : 0 < 1 - x / 15 := (mul_pos_iff_of_pos_right hden).mp hpos
    linarith
  have hsnd : (9 / 20 : ℝ) * (x ^ 2 + 9 / 20) * y / (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) -
      (7 / 25) * y - ε * y ^ 2 = 0 := by
    have hs := congrArg Prod.snd heq
    simpa [rescaledField_apply, rescaledSnd_def] using hs
  have heps_y : ε * y * (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) =
      (17 / 100 : ℝ) * x ^ 2 - 901 / 10000 := by
    have hmul : y * (((17 / 100 : ℝ) * x ^ 2 - 901 / 10000) -
        ε * y * (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20))) = 0 := by
      field_simp [hden.ne'] at hsnd
      linarith
    rcases mul_eq_zero.mp hmul with hy0 | hlin
    · exact absurd hy0 hy.ne'
    · linarith
  have hpoly : x * ((17 / 100 : ℝ) * x ^ 2 - 901 / 10000) =
      ε * (1 - x / 15) * (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 2 := by
    calc x * ((17 / 100 : ℝ) * x ^ 2 - 901 / 10000)
        = ε * (x * y) * (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) := by rw [← heps_y]; ring
      _ = ε * (1 - x / 15) * (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 2 := by rw [hy_eq]; ring
  have hx_gt : 7 / 10 < x := by
    by_contra hle; push Not at hle
    have hx2 : x ^ 2 ≤ 49 / 100 := by nlinarith only [hx, hle]
    have hpos : 0 < ε * y * (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) := by positivity
    linarith only [heps_y, hx2, hpos]
  have hx_lt2 : x < 2 := hopf_benchmark_x_lt_two hε_ub hx_lt15 hpoly
  rcases le_or_gt (x ^ 2) (1 + (1 / 10 : ℝ) * (9 / 20)) with hle | hgt
  · have ht1 : 0 < 2 * (9 / 20 : ℝ) * x ^ 3 * y * (1 + (1 / 10 : ℝ) * (9 / 20) - 9 / 20) /
        (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 3 := by positivity
    have hnum : 0 < 1 / 15 + (1 + (1 / 10 : ℝ) * (9 / 20) - x ^ 2) * y /
        (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 2 := by
      have hpos : 0 ≤ (1 + (1 / 10 : ℝ) * (9 / 20) - x ^ 2) * y /
          (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 2 :=
        div_nonneg (by nlinarith only [hle, hy]) (sq_nonneg _)
      linarith only [hpos]
    have ht2 : 0 < ε * x * y * (1 / 15 + (1 + (1 / 10 : ℝ) * (9 / 20) - x ^ 2) * y /
        (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 2) := by positivity
    exact add_pos ht1 ht2
  · have hx1 : 1 < x := by nlinarith only [hgt, hx]
    have hx2_lt4 : x ^ 2 < 4 := by nlinarith only [hx_lt2, hx]
    have hy_lt_den : y < 1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20) := by
      have : x * y < 1 * (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) := by
        rw [hy_eq]; nlinarith only [hx, hden]
      nlinarith only [this, hx1, hy]
    have hsplit : 2 * (9 / 20 : ℝ) * x ^ 3 * y * (1 + (1 / 10 : ℝ) * (9 / 20) - 9 / 20) /
          (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 3 +
        ε * x * y * (1 / 15 + (1 + (1 / 10 : ℝ) * (9 / 20) - x ^ 2) * y /
          (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 2) =
        x * y * (2 * (9 / 20 : ℝ) * x ^ 2 * (1 + (1 / 10 : ℝ) * (9 / 20) - 9 / 20) +
          ε * (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 3 / 15 +
          ε * (1 + (1 / 10 : ℝ) * (9 / 20) - x ^ 2) * y *
            (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20))) /
          (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 3 := by
      field_simp [hden.ne']
      ring
    rw [hsplit]
    refine div_pos (mul_pos (mul_pos hx hy) ?_) (pow_pos hden 3)
    have hpos3 : 0 < ε * (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 3 / 15 := by positivity
    have hbd1 : (1071 / 2000 : ℝ) * x ^ 2 ≤
        2 * (9 / 20 : ℝ) * x ^ 2 * (1 + (1 / 10 : ℝ) * (9 / 20) - 9 / 20) := by
      nlinarith only [hx2_lt4]
    have hbd2 : -((153 / 400 : ℝ) * x ^ 2) <
        ε * (1 + (1 / 10 : ℝ) * (9 / 20) - x ^ 2) * y * (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) := by
      have hden_ub : 1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20) < 51 / 10 := by nlinarith only [hx2_lt4]
      have hy_ub : y < 5 / 2 := by
        have hxy_ub : x * y < (5 / 2) * x := by
          rw [hy_eq]
          set t := x - 3 / 2
          have ht_lo : -(1 / 2 : ℝ) ≤ t := by simp only [t]; linarith only [hx1]
          have ht_hi : t ≤ 1 / 2 := by simp only [t]; linarith only [hx_lt2]
          have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
          have ht2 : t ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith only [ht_lo, ht_hi]
          have ht3_lo : -(1 / 2 : ℝ) ^ 3 ≤ t ^ 3 := by nlinarith only [ht_lo, ht2]
          have hx_eq : x = 3 / 2 + t := by simp only [t]; ring
          have hcub : (1 - (3 / 2 + t) / 15) * (1 + (3 / 2 + t) ^ 2 + (1 / 10 : ℝ) * (9 / 20)) <
              (5 / 2) * (3 / 2 + t) := by
            ring_nf
            linarith only [ht_lo, ht_hi, ht2, ht3_lo]
          rwa [← hx_eq] at hcub
        nlinarith only [hxy_ub, hx1]
      have hx2_diff_pos : 0 < x ^ 2 - (1 + (1 / 10 : ℝ) * (9 / 20)) := sub_pos.mpr hgt
      have hx2_diff_ub : x ^ 2 - (1 + (1 / 10 : ℝ) * (9 / 20)) < (3 / 4) * x ^ 2 := by
        nlinarith only [hx2_lt4]
      have h1 : (x ^ 2 - (1 + (1 / 10 : ℝ) * (9 / 20))) * y < (3 / 4) * x ^ 2 * (5 / 2) := by
        nlinarith only [hx2_diff_pos, hx2_diff_ub, hy, hy_ub]
      have h2 : (x ^ 2 - (1 + (1 / 10 : ℝ) * (9 / 20))) * y *
          (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) < (3 / 4) * x ^ 2 * (5 / 2) * (51 / 10) := by
        nlinarith only [h1, hden, hden_ub, mul_pos hx2_diff_pos hy]
      have h3 : 0 < (x ^ 2 - (1 + (1 / 10 : ℝ) * (9 / 20))) * y *
          (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) :=
        mul_pos (mul_pos hx2_diff_pos hy) hden
      have h4 : ε * ((x ^ 2 - (1 + (1 / 10 : ℝ) * (9 / 20))) * y *
          (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20))) < (153 / 400) * x ^ 2 := by
        nlinarith only [h2, h3, hε, hε_ub]
      have h4' : ε * (1 + (1 / 10 : ℝ) * (9 / 20) - x ^ 2) * y *
          (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) =
          -(ε * ((x ^ 2 - (1 + (1 / 10 : ℝ) * (9 / 20))) * y *
            (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)))) := by ring
      linarith only [h4, h4']
    have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx
    linarith only [hpos3, hbd1, hbd2, hx2_pos]

/-- At `ε = 0.035 = 7/200` (Subsection 6.3, line 551), the benchmark system has an interior
equilibrium `(x^*, y^*) ∈ posQuad` with `Tr J(x^*, y^*) > 0` and `Det J(x^*, y^*) > 0` (unstable
focus/node, surrounded by the stable limit cycle observed in `hopf3iscd`). -/
theorem hopf_benchmark_unstable_at_035 :
    ∃ x y : ℝ, (x, y) ∈ posQuad ∧
      rescaledField 15 (9 / 20) (7 / 25) (7 / 200) (1 / 10) (9 / 20) (x, y) = 0 ∧
      0 < (rescaledJacobian 15 (9 / 20) (7 / 25) (7 / 200) (1 / 10) (9 / 20) x y).trace ∧
      0 < (rescaledJacobian 15 (9 / 20) (7 / 25) (7 / 200) (1 / 10) (9 / 20) x y).det ∧
      ¬ ODE.IsLyapunovStable
        (rescaledField 15 (9 / 20) (7 / 25) (7 / 200) (1 / 10) (9 / 20)) (x, y) := by
  obtain ⟨x, y, hx, hx_lt, hy, _, hprey, _, heq⟩ :=
    exists_interiorEquilibrium (γ := 15) (δ := 9 / 20) (m := 7 / 25) (ε := 7 / 200)
      (α := 1 / 10) (ξ := 9 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hdet := hopf_benchmark_det_pos (by norm_num) (by norm_num) hx hy heq
  have hden : 0 < 1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20) := by positivity
  have hy_eq : x * y = (1 - x / 15) * (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) := by
    rw [hprey, preyNullcline_def, mul_div_cancel₀ _ hx.ne']
  have hsnd : (9 / 20 : ℝ) * (x ^ 2 + 9 / 20) * y / (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) -
      (7 / 25) * y - (7 / 200) * y ^ 2 = 0 := by
    have hs := congrArg Prod.snd heq
    simpa [rescaledField_apply, rescaledSnd_def] using hs
  have heps_y : (7 / 200 : ℝ) * y * (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) =
      (17 / 100 : ℝ) * x ^ 2 - 901 / 10000 := by
    have hmul : y * (((17 / 100 : ℝ) * x ^ 2 - 901 / 10000) -
        (7 / 200 : ℝ) * y * (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20))) = 0 := by
      field_simp [hden.ne'] at hsnd
      linarith
    rcases mul_eq_zero.mp hmul with hy0 | hlin
    · exact absurd hy0 hy.ne'
    · linarith
  have hpoly : x * ((17 / 100 : ℝ) * x ^ 2 - 901 / 10000) =
      (7 / 200 : ℝ) * (1 - x / 15) * (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 2 := by
    calc x * ((17 / 100 : ℝ) * x ^ 2 - 901 / 10000)
        = (7 / 200 : ℝ) * (x * y) * (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) := by rw [← heps_y]; ring
      _ = (7 / 200 : ℝ) * (1 - x / 15) * (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 2 := by
          rw [hy_eq]; ring
  have hshift_lo : ∀ c r : ℝ, 0 ≤ r → c - r ≤ x → x ≤ c + r →
      (∀ t : ℝ, -r ≤ t → t ≤ r → 0 ≤ t ^ 2 → t ^ 2 ≤ r ^ 2 →
        -r ^ 3 ≤ t ^ 3 → t ^ 3 ≤ r ^ 3 →
        0 ≤ t ^ 4 → t ^ 4 ≤ r ^ 4 → -r ^ 5 ≤ t ^ 5 → t ^ 5 ≤ r ^ 5 →
        (c + t) * ((17 / 100 : ℝ) * (c + t) ^ 2 - 901 / 10000) <
          (7 / 200 : ℝ) * (1 - (c + t) / 15) * (1 + (c + t) ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 2) →
      False := fun c r hr hlo hhi hstrict ↦ by
    obtain ⟨ht_lo, ht_hi, ht2_nn, ht2, ht3_lo, ht3_hi, ht4_nn, ht4, ht5_lo, ht5_hi⟩ :=
      shift_pow_bounds hr hlo hhi
    have hpoly' := hpoly
    rw [show x = c + (x - c) by ring] at hpoly'
    have hs := hstrict (x - c) ht_lo ht_hi ht2_nn ht2 ht3_lo ht3_hi ht4_nn ht4 ht5_lo ht5_hi
    linarith only [hpoly', hs]
  have hshift_hi : ∀ c r : ℝ, 0 ≤ r → c - r ≤ x → x ≤ c + r →
      (∀ t : ℝ, -r ≤ t → t ≤ r → 0 ≤ t ^ 2 → t ^ 2 ≤ r ^ 2 →
        -r ^ 3 ≤ t ^ 3 → t ^ 3 ≤ r ^ 3 →
        0 ≤ t ^ 4 → t ^ 4 ≤ r ^ 4 → -r ^ 5 ≤ t ^ 5 → t ^ 5 ≤ r ^ 5 →
        (7 / 200 : ℝ) * (1 - (c + t) / 15) * (1 + (c + t) ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 2 <
          (c + t) * ((17 / 100 : ℝ) * (c + t) ^ 2 - 901 / 10000)) →
      False := fun c r hr hlo hhi hstrict ↦ by
    obtain ⟨ht_lo, ht_hi, ht2_nn, ht2, ht3_lo, ht3_hi, ht4_nn, ht4, ht5_lo, ht5_hi⟩ :=
      shift_pow_bounds hr hlo hhi
    have hpoly' := hpoly
    rw [show x = c + (x - c) by ring] at hpoly'
    have hs := hstrict (x - c) ht_lo ht_hi ht2_nn ht2 ht3_lo ht3_hi ht4_nn ht4 ht5_lo ht5_hi
    linarith only [hpoly', hs]
  have hx_gt : (31 : ℝ) / 25 < x := by
    by_contra hle; push Not at hle
    rcases le_or_gt x 1 with h1 | h1
    · refine hshift_lo (1 / 2) (1 / 2) (by norm_num) (by linarith) (by linarith)
        fun t ht_lo ht_hi ht2_nn ht2 ht3_lo ht3_hi ht4_nn ht4 ht5_lo ht5_hi ↦ ?_
      ring_nf
      linarith only [ht_lo, ht_hi, ht2_nn, ht2, ht3_lo, ht3_hi, ht4_nn, ht4, ht5_lo, ht5_hi]
    rcases le_or_gt x (6 / 5) with h2 | h2
    · refine hshift_lo (11 / 10) (1 / 10) (by norm_num) (by linarith) (by linarith)
        fun t ht_lo ht_hi ht2_nn ht2 ht3_lo ht3_hi ht4_nn ht4 ht5_lo ht5_hi ↦ ?_
      ring_nf
      linarith only [ht_lo, ht_hi, ht2_nn, ht2, ht3_lo, ht3_hi, ht4_nn, ht4, ht5_lo, ht5_hi]
    · refine hshift_lo (61 / 50) (1 / 50) (by norm_num) (by linarith) (by linarith)
        fun t ht_lo ht_hi ht2_nn ht2 ht3_lo ht3_hi ht4_nn ht4 ht5_lo ht5_hi ↦ ?_
      ring_nf
      linarith only [ht_lo, ht_hi, ht2_nn, ht2, ht3_lo, ht3_hi, ht4_nn, ht4, ht5_lo, ht5_hi]
  have hx_lt_up : x < 63 / 50 := by
    have hx_lt2 : x < 2 := hopf_benchmark_x_lt_two (by norm_num) hx_lt hpoly
    by_contra hge; push Not at hge
    rcases le_or_gt x (13 / 10) with h1 | h1
    · refine hshift_hi (32 / 25) (1 / 50) (by norm_num) (by linarith) (by linarith)
        fun t ht_lo ht_hi ht2_nn ht2 ht3_lo ht3_hi ht4_nn ht4 ht5_lo ht5_hi ↦ ?_
      ring_nf
      linarith only [ht_lo, ht_hi, ht2_nn, ht2, ht3_lo, ht3_hi, ht4_nn, ht4, ht5_lo, ht5_hi]
    rcases le_or_gt x (3 / 2) with h2 | h2
    · refine hshift_hi (7 / 5) (1 / 10) (by norm_num) (by linarith) (by linarith)
        fun t ht_lo ht_hi ht2_nn ht2 ht3_lo ht3_hi ht4_nn ht4 ht5_lo ht5_hi ↦ ?_
      ring_nf
      linarith only [ht_lo, ht_hi, ht2_nn, ht2, ht3_lo, ht3_hi, ht4_nn, ht4, ht5_lo, ht5_hi]
    · refine hshift_hi (7 / 4) (1 / 4) (by norm_num) (by linarith) (by linarith)
        fun t ht_lo ht_hi ht2_nn ht2 ht3_lo ht3_hi ht4_nn ht4 ht5_lo ht5_hi ↦ ?_
      ring_nf
      linarith only [ht_lo, ht_hi, ht2_nn, ht2, ht3_lo, ht3_hi, ht4_nn, ht4, ht5_lo, ht5_hi]
  have hx2_lo : (31 / 25 : ℝ) ^ 2 < x ^ 2 := by nlinarith only [hx_gt]
  have hx2_hi : x ^ 2 < (63 / 50 : ℝ) ^ 2 := by nlinarith only [hx_lt_up, hx]
  have hy_gt : (19 : ℝ) / 10 < y := by
    have h1 : (19 : ℝ) / 10 * x < x * y := by
      rw [hy_eq]; nlinarith only [hx_gt, hx_lt_up, hx2_lo]
    nlinarith only [h1, hx_gt]
  have hy_lt : y < 2 := by
    have h1 : x * y < 2 * x := by
      rw [hy_eq]; nlinarith only [hx_gt, hx_lt_up, hx2_hi]
    nlinarith only [h1, hx_gt]
  have htr : 0 < (rescaledJacobian 15 (9 / 20) (7 / 25) (7 / 200) (1 / 10) (9 / 20) x y).trace := by
    have htr_eq := rescaledJacobian_trace_eq_of_interior (γ := 15) (δ := 9 / 20) (m := 7 / 25)
      (ε := 7 / 200) (α := 1 / 10) (ξ := 9 / 20) (by norm_num) (by norm_num) (by norm_num)
      hx.ne' hy.ne' heq
    rw [htr_eq]
    have hden2 : (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 2 < 7 := by nlinarith only [hx2_hi, hden]
    have hnum_lo : (115 : ℝ) / 100 < x * y * (x ^ 2 - 1 - (1 / 10 : ℝ) * (9 / 20)) := by
      have hxy : (31 / 25 : ℝ) * (19 / 10) < x * y := by nlinarith only [hx_gt, hy_gt]
      nlinarith only [hxy, hx2_lo]
    have hterm : 16 / 100 < x * y * (x ^ 2 - 1 - (1 / 10 : ℝ) * (9 / 20)) /
        (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 2 := by
      rw [lt_div_iff₀ (pow_pos hden 2)]; linarith only [hnum_lo, hden2]
    linarith only [hy_lt, hx_lt_up, hterm]
  exact ⟨x, y, ⟨hx, hy⟩, heq, htr, hdet,
    not_isLyapunovStable_interior_of_trace_pos_det_pos (by norm_num) (by norm_num)
      heq htr hdet⟩

/-- At `ε = 0.045 = 9/200` (Subsection 6.3, line 551), the benchmark system admits a locally
asymptotically stable upper coexistence equilibrium `(x^*, y^*) ∈ posQuad` (`8 < x^* < 9`) with
`Tr J(x^*, y^*) < 0` and `Det J(x^*, y^*) > 0`. -/
theorem hopf_benchmark_stable_at_045 :
    ∃ x y : ℝ, (x, y) ∈ posQuad ∧
      rescaledField 15 (9 / 20) (7 / 25) (9 / 200) (1 / 10) (9 / 20) (x, y) = 0 ∧
      (rescaledJacobian 15 (9 / 20) (7 / 25) (9 / 200) (1 / 10) (9 / 20) x y).trace < 0 ∧
      0 < (rescaledJacobian 15 (9 / 20) (7 / 25) (9 / 200) (1 / 10) (9 / 20) x y).det ∧
      ODE.IsLocallyAsymptoticallyStable
        (rescaledField 15 (9 / 20) (7 / 25) (9 / 200) (1 / 10) (9 / 20)) (x, y) := by
  let yOf : ℝ → ℝ := fun x ↦ preyNullcline 15 (1 / 10) (9 / 20) x
  let epsOf : ℝ → ℝ := fun x ↦
    ((17 / 100 : ℝ) * x ^ 2 - 901 / 10000) /
      ((1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) * yOf x)
  have hy_pos : ∀ x ∈ Icc (8 : ℝ) 9, 0 < yOf x := fun x hx ↦
    (preyNullcline_pos_iff (by norm_num) (by norm_num) (by norm_num)
      (by linarith [hx.1])).mpr (by linarith [hx.2])
  have hy_cont : ContinuousOn yOf (Icc (8 : ℝ) 9) := by
    refine ContinuousOn.div ?_ continuousOn_id fun x hx ↦ by linarith [hx.1]
    exact (continuousOn_const.sub (continuousOn_id.div_const 15)).mul
      ((continuousOn_const.add (continuousOn_id.pow 2)).add continuousOn_const)
  have heps_cont : ContinuousOn epsOf (Icc (8 : ℝ) 9) := by
    refine ContinuousOn.div ?_ ?_ fun x hx ↦ ?_
    · exact (continuousOn_const.mul (continuousOn_id.pow 2)).sub continuousOn_const
    · exact ((continuousOn_const.add (continuousOn_id.pow 2)).add continuousOn_const).mul hy_cont
    · exact ne_of_gt (mul_pos (by positivity) (hy_pos x hx))
  have heps_left : epsOf 8 < 9 / 200 := by
    dsimp only [epsOf, yOf]; rw [preyNullcline_def]; norm_num
  have heps_right : 9 / 200 < epsOf 9 := by
    dsimp only [epsOf, yOf]; rw [preyNullcline_def]; norm_num
  obtain ⟨x, hx_mem, heps_x⟩ := intermediate_value_Icc (by norm_num : (8 : ℝ) ≤ 9)
    heps_cont ⟨heps_left.le, heps_right.le⟩
  let y := yOf x
  have hx : 0 < x := by linarith [hx_mem.1]
  have hy : 0 < y := hy_pos x hx_mem
  have hden : 0 < 1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20) := by positivity
  have heq : rescaledField 15 (9 / 20) (7 / 25) (9 / 200) (1 / 10) (9 / 20) (x, y) = 0 := by
    ext
    · simp only [rescaledField_apply, rescaledFst_def, y, yOf, preyNullcline_def, Prod.fst_zero]
      field_simp [hx.ne', hden.ne']
      ring
    · simp only [rescaledField_apply, rescaledSnd_def, Prod.snd_zero]
      have hclear : (17 / 100 : ℝ) * x ^ 2 - 901 / 10000 =
          (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) * y * (9 / 200) := by
        dsimp only [epsOf] at heps_x
        rw [div_eq_iff (ne_of_gt (mul_pos hden hy))] at heps_x
        linarith
      field_simp [hden.ne'] at hclear ⊢
      nlinarith only [hclear]
  have hx2_lo : 64 ≤ x ^ 2 := by nlinarith [hx_mem.1]
  have hx2_hi : x ^ 2 ≤ 81 := by nlinarith [hx_mem.2]
  have hy_lo : (33 : ℝ) / 10 < y := by
    dsimp only [y, yOf]; rw [preyNullcline_def, lt_div_iff₀ hx]; nlinarith [hx_mem.1, hx_mem.2]
  have hy_hi : y < 39 / 10 := by
    dsimp only [y, yOf]; rw [preyNullcline_def, div_lt_iff₀ hx]; nlinarith [hx_mem.1, hx_mem.2]
  have htr : (rescaledJacobian 15 (9 / 20) (7 / 25) (9 / 200) (1 / 10) (9 / 20) x y).trace < 0 := by
    have htr_eq := rescaledJacobian_trace_eq_of_interior (γ := 15) (δ := 9 / 20) (m := 7 / 25)
      (ε := 9 / 200) (α := 1 / 10) (ξ := 9 / 20) (by norm_num) (by norm_num) (by norm_num)
      hx.ne' hy.ne' heq
    rw [htr_eq]
    have hden2 : 4225 < (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 2 := by nlinarith [hx2_lo, hden]
    have hnum_ub : x * y * (x ^ 2 - 1 - (1 / 10 : ℝ) * (9 / 20)) < 2808 := by
      have hxy : x * y < 9 * (39 / 10) := by nlinarith [hx_mem.2, hy_hi]
      nlinarith [hxy, hx2_hi]
    have hterm : x * y * (x ^ 2 - 1 - (1 / 10 : ℝ) * (9 / 20)) /
        (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 2 < 2808 / 4225 := by
      rw [div_lt_iff₀ (pow_pos hden 2)]; linarith
    linarith [hx_mem.1, hy_lo]
  have hdet : 0 < (rescaledJacobian 15 (9 / 20) (7 / 25) (9 / 200) (1 / 10) (9 / 20) x y).det := by
    have hdet_eq := rescaledJacobian_det_eq_of_interior (γ := 15) (δ := 9 / 20) (m := 7 / 25)
      (ε := 9 / 200) (α := 1 / 10) (ξ := 9 / 20) (by norm_num) (by norm_num) (by norm_num)
      hx.ne' hy.ne' heq
    rw [hdet_eq]
    have hq : (x ^ 2 - 1 - (1 / 10 : ℝ) * (9 / 20)) * y /
        (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 2 < 1 / 15 := by
      rw [div_lt_iff₀ (pow_pos hden 2)]
      have hsub : (x ^ 2 - 1 - (1 / 10 : ℝ) * (9 / 20)) * y <
          (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) * (39 / 10) := by
        nlinarith [hy_hi, hden]
      nlinarith [hx2_lo, hden]
    have hnum : 0 < 1 / 15 + (1 + (1 / 10 : ℝ) * (9 / 20) - x ^ 2) * y /
        (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 2 := by
      have heq' : (1 + (1 / 10 : ℝ) * (9 / 20) - x ^ 2) * y /
            (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 2 =
          -((x ^ 2 - 1 - (1 / 10 : ℝ) * (9 / 20)) * y /
            (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 2) := by
        ring
      linarith
    have ht1 : 0 < 2 * (9 / 20 : ℝ) * x ^ 3 * y * (1 + (1 / 10 : ℝ) * (9 / 20) - 9 / 20) /
        (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 3 := by positivity
    have ht2 : 0 < (9 / 200 : ℝ) * x * y *
        (1 / 15 + (1 + (1 / 10 : ℝ) * (9 / 20) - x ^ 2) * y /
          (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 2) := by positivity
    linarith
  exact ⟨x, y, ⟨hx, hy⟩, heq, htr, hdet,
    ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz heq
      (hasFDerivAt_rescaledField (by simpa using hden.ne')) htr hdet⟩

/-- **Existence of the Hopf bifurcation point `ε_H ∈ (0.030, 0.035)` (Subsection 6.3)**:
along the benchmark equilibrium curve `(x^*(ε), y^*(ε))` parameterized by `x ∈ (59/50, 121/100)`,
there exists `ε_H ∈ (3/100, 7/200)` and an interior equilibrium `(x_H, y_H) ∈ posQuad` where
`Tr J(x_H, y_H) = 0` and `Det J(x_H, y_H) > 0` (purely imaginary conjugate eigenvalues
`±i √Det J(x_H, y_H)`). -/
theorem hopf_benchmark_exists_critical_eps :
    ∃ ε_H ∈ Ioo (3 / 100 : ℝ) (7 / 200),
    ∃ x_H y_H : ℝ, (x_H, y_H) ∈ posQuad ∧
      rescaledField 15 (9 / 20) (7 / 25) ε_H (1 / 10) (9 / 20) (x_H, y_H) = 0 ∧
      (rescaledJacobian 15 (9 / 20) (7 / 25) ε_H (1 / 10) (9 / 20) x_H y_H).trace = 0 ∧
      0 < (rescaledJacobian 15 (9 / 20) (7 / 25) ε_H (1 / 10) (9 / 20) x_H y_H).det := by
  let yOf : ℝ → ℝ := fun x ↦ preyNullcline 15 (1 / 10) (9 / 20) x
  let epsOf : ℝ → ℝ := fun x ↦
    ((17 / 100 : ℝ) * x ^ 2 - 901 / 10000) /
      ((1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) * yOf x)
  let trOf : ℝ → ℝ := fun x ↦
    -epsOf x * yOf x - x / 15 +
      x * yOf x * (x ^ 2 - 1 - (1 / 10 : ℝ) * (9 / 20)) /
        (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 2
  have hy_pos : ∀ x ∈ Icc (59 / 50 : ℝ) (121 / 100), 0 < yOf x := fun x hx ↦
    (preyNullcline_pos_iff (by norm_num) (by norm_num) (by norm_num)
      (by linarith [hx.1])).mpr (by linarith [hx.2])
  have hy_cont : ContinuousOn yOf (Icc (59 / 50 : ℝ) (121 / 100)) := by
    refine ContinuousOn.div ?_ continuousOn_id fun x hx ↦ by linarith [hx.1]
    exact (continuousOn_const.sub (continuousOn_id.div_const 15)).mul
      ((continuousOn_const.add (continuousOn_id.pow 2)).add continuousOn_const)
  have heps_cont : ContinuousOn epsOf (Icc (59 / 50 : ℝ) (121 / 100)) := by
    refine ContinuousOn.div ?_ ?_ fun x hx ↦ ?_
    · exact (continuousOn_const.mul (continuousOn_id.pow 2)).sub continuousOn_const
    · exact ((continuousOn_const.add (continuousOn_id.pow 2)).add continuousOn_const).mul hy_cont
    · exact ne_of_gt (mul_pos (by positivity) (hy_pos x hx))
  have htr_cont : ContinuousOn trOf (Icc (59 / 50 : ℝ) (121 / 100)) := by
    refine ((heps_cont.neg.mul hy_cont).sub (continuousOn_id.div_const 15)).add
      (ContinuousOn.div ?_ ?_ fun x _ ↦ by positivity)
    · exact (continuousOn_id.mul hy_cont).mul
        (((continuousOn_id.pow 2).sub continuousOn_const).sub continuousOn_const)
    · exact ((continuousOn_const.add (continuousOn_id.pow 2)).add continuousOn_const).pow 2
  have htr_left : trOf (59 / 50) < 0 := by
    simp only [trOf, epsOf, yOf, preyNullcline_def]; norm_num
  have htr_right : 0 < trOf (121 / 100) := by
    simp only [trOf, epsOf, yOf, preyNullcline_def]; norm_num
  obtain ⟨x_H, hx_H, htr0⟩ := intermediate_value_Icc (by norm_num : (59 : ℝ) / 50 ≤ 121 / 100)
    htr_cont ⟨htr_left.le, htr_right.le⟩
  have hxH_pos : 0 < x_H := by linarith [hx_H.1]
  have hyH_pos : 0 < yOf x_H := hy_pos x_H hx_H
  have hdenH : 0 < 1 + x_H ^ 2 + (1 / 10 : ℝ) * (9 / 20) := by positivity
  have heqH : rescaledField 15 (9 / 20) (7 / 25) (epsOf x_H) (1 / 10) (9 / 20)
      (x_H, yOf x_H) = 0 := by
    ext
    · simp only [rescaledField_apply, rescaledFst_def, yOf, preyNullcline_def, Prod.fst_zero]
      field_simp [hxH_pos.ne', hdenH.ne']
      ring
    · simp only [rescaledField_apply, rescaledSnd_def, epsOf, Prod.snd_zero]
      field_simp [hdenH.ne', hyH_pos.ne']
      ring
  have htr_eq : (rescaledJacobian 15 (9 / 20) (7 / 25) (epsOf x_H) (1 / 10) (9 / 20)
      x_H (yOf x_H)).trace = 0 := by
    have htr_int := rescaledJacobian_trace_eq_of_interior (γ := 15) (δ := 9 / 20) (m := 7 / 25)
      (ε := epsOf x_H) (α := 1 / 10) (ξ := 9 / 20) (by norm_num) (by norm_num) (by norm_num)
      hxH_pos.ne' hyH_pos.ne' heqH
    rw [htr_int]
    dsimp only [trOf] at htr0
    linarith
  have hxH2_lo : (59 / 50 : ℝ) ^ 2 ≤ x_H ^ 2 := by nlinarith [hx_H.1]
  have hxH2_hi : x_H ^ 2 ≤ (121 / 100 : ℝ) ^ 2 := by nlinarith [hx_H.2]
  have heps_pos : 0 < epsOf x_H := by
    dsimp only [epsOf]
    exact div_pos (by linarith) (mul_pos hdenH hyH_pos)
  have heps_bounds : epsOf x_H ∈ Ioo (3 / 100 : ℝ) (7 / 200) := by
    have hxy_eq : x_H * yOf x_H =
        (1 - x_H / 15) * (1 + x_H ^ 2 + (1 / 10 : ℝ) * (9 / 20)) := by
      dsimp only [yOf]; rw [preyNullcline_def, mul_div_cancel₀ _ hxH_pos.ne']
    have hy_lo : (189 : ℝ) / 100 < yOf x_H := by
      have : (189 : ℝ) / 100 * x_H < x_H * yOf x_H := by rw [hxy_eq]; nlinarith [hx_H.1, hx_H.2]
      nlinarith [hx_H.1]
    have hy_hi : yOf x_H < 192 / 100 := by
      have : x_H * yOf x_H < 192 / 100 * x_H := by rw [hxy_eq]; nlinarith [hx_H.1, hx_H.2]
      nlinarith [hx_H.1]
    have hden_lo : 243 / 100 < 1 + x_H ^ 2 + (1 / 10 : ℝ) * (9 / 20) := by linarith
    have hden_hi : 1 + x_H ^ 2 + (1 / 10 : ℝ) * (9 / 20) < 252 / 100 := by linarith
    refine ⟨?_, ?_⟩
    · dsimp only [epsOf]
      rw [lt_div_iff₀ (mul_pos hdenH hyH_pos)]
      have hprod : (1 + x_H ^ 2 + (1 / 10 : ℝ) * (9 / 20)) * yOf x_H <
          (252 / 100) * (192 / 100) := by nlinarith only [hden_lo, hden_hi, hy_lo, hy_hi]
      linarith only [hxH2_lo, hprod]
    · dsimp only [epsOf]
      rw [div_lt_iff₀ (mul_pos hdenH hyH_pos)]
      have hprod : (243 / 100 : ℝ) * (189 / 100) <
          (1 + x_H ^ 2 + (1 / 10 : ℝ) * (9 / 20)) * yOf x_H := by nlinarith only [hden_lo, hy_lo]
      linarith only [hxH2_hi, hprod]
  have hdetH := hopf_benchmark_det_pos heps_pos (by linarith [heps_bounds.2]) hxH_pos hyH_pos heqH
  exact ⟨epsOf x_H, heps_bounds, x_H, yOf x_H, ⟨hxH_pos, hyH_pos⟩, heqH, htr_eq, hdetH⟩

end HopfBifurcation

/-! ### 2. Hysteresis S-Curve and Saddle-Node Folds in `ε` (Subsection 6.4) -/

section HysteresisLoop

/-- Explicit rational intra-specific competition `ε(x)` required for `(x, preyNullcline γ α ξ x)`
to be an interior equilibrium (`0 < x < γ`), forming the S-shaped curve of `SPlot3iscd`. -/
noncomputable def hysteresisEpsOfX (γ δ m α ξ x : ℝ) : ℝ :=
  ((δ - m) * x ^ 2 + δ * ξ - m * (1 + α * ξ)) /
    ((1 + x ^ 2 + α * ξ) * preyNullcline γ α ξ x)

theorem hysteresisEpsOfX_def (γ δ m α ξ x : ℝ) :
    hysteresisEpsOfX γ δ m α ξ x =
      ((δ - m) * x ^ 2 + δ * ξ - m * (1 + α * ξ)) /
        ((1 + x ^ 2 + α * ξ) * preyNullcline γ α ξ x) := rfl

/-- Exact characterization of positive interior equilibria via the S-curve `hysteresisEpsOfX`:
for `0 < γ, ε`, `0 ≤ α, ξ`, and `0 < x < γ`, `(x, y) ∈ posQuad` is an interior equilibrium of
`rescaledField γ δ m ε α ξ` iff `y = preyNullcline γ α ξ x` and
`hysteresisEpsOfX γ δ m α ξ x = ε`. -/
theorem interiorEquilibrium_iff_hysteresisEpsOfX {γ δ m ε α ξ x y : ℝ}
    (hγ : 0 < γ) (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (hx : 0 < x) (hx_lt : x < γ) :
    (0 < y ∧ rescaledField γ δ m ε α ξ (x, y) = 0) ↔
      y = preyNullcline γ α ξ x ∧ hysteresisEpsOfX γ δ m α ξ x = ε := by
  have hy_pos : 0 < preyNullcline γ α ξ x :=
    (preyNullcline_pos_iff hγ hα hξ hx).mpr hx_lt
  have hden : 0 < 1 + x ^ 2 + α * ξ := by nlinarith [sq_nonneg x, mul_nonneg hα hξ]
  constructor
  · rintro ⟨hy, heq⟩
    have hy_eq : y = preyNullcline γ α ξ x := by
      have hf := congrArg Prod.fst heq
      simp only [rescaledField_apply, rescaledFst_def, Prod.fst_zero] at hf
      rw [preyNullcline_def]
      have hmul : x * ((γ - x) * (1 + x ^ 2 + α * ξ) - x * γ * y) = 0 := by
        field_simp [hx.ne', hden.ne', hγ.ne'] at hf
        linarith
      rcases mul_eq_zero.mp hmul with hx0 | hlin
      · exact absurd hx0 hx.ne'
      · field_simp [hx.ne', hγ.ne']
        linarith
    refine ⟨hy_eq, ?_⟩
    have hs := congrArg Prod.snd heq
    simp only [rescaledField_apply, rescaledSnd_def, Prod.snd_zero] at hs
    rw [hysteresisEpsOfX_def, ← hy_eq]
    have hmul : y * (δ * (x ^ 2 + ξ) - (1 + x ^ 2 + α * ξ) * m -
        y * (1 + x ^ 2 + α * ξ) * ε) = 0 := by
      field_simp [hden.ne'] at hs
      linarith
    rcases mul_eq_zero.mp hmul with hy0 | hlin
    · exact absurd hy0 hy.ne'
    · field_simp [hden.ne', hy.ne']
      linarith
  · rintro ⟨rfl, heps⟩
    refine ⟨hy_pos, ?_⟩
    rw [hysteresisEpsOfX_def] at heps
    ext
    · simp only [rescaledField_apply, rescaledFst_def, preyNullcline_def, Prod.fst_zero]
      field_simp [hx.ne', hden.ne']
      ring
    · simp only [rescaledField_apply, rescaledSnd_def, Prod.snd_zero]
      have hclear : (δ - m) * x ^ 2 + δ * ξ - m * (1 + α * ξ) =
          (1 + x ^ 2 + α * ξ) * preyNullcline γ α ξ x * ε := by
        field_simp [hden.ne', hy_pos.ne'] at heps
        linarith
      have hclear2 := congrArg (· * preyNullcline γ α ξ x) hclear
      field_simp [hden.ne']
      ring_nf at hclear2 ⊢
      linarith

/-- **Multiplicity of three coexistence equilibria across the hysteresis window (Subsection 6.4)**:
at `γ = 15, α = 1/10, ξ = 1, δ = 3/10, m = 129/500`, for every `ε ∈ [0.012, 0.015]`, the system
admits at least three distinct positive interior equilibria `(x₁, y₁), (x₂, y₂), (x₃, y₃) ∈ posQuad`
with `1/2 < x₁ < 2 < x₂ < 6 < x₃ < 14`. -/
theorem hysteresis_three_interiorEquilibria {ε : ℝ}
    (hε_lo : 12 / 1000 ≤ ε) (hε_hi : ε ≤ 15 / 1000) :
    ∃ x₁ x₂ x₃ : ℝ,
      1 / 2 < x₁ ∧ x₁ < 2 ∧ 2 < x₂ ∧ x₂ < 6 ∧ 6 < x₃ ∧ x₃ < 14 ∧
      (x₁, preyNullcline 15 (1 / 10) 1 x₁) ∈ posQuad ∧
      (x₂, preyNullcline 15 (1 / 10) 1 x₂) ∈ posQuad ∧
      (x₃, preyNullcline 15 (1 / 10) 1 x₃) ∈ posQuad ∧
      rescaledField 15 (3 / 10) (129 / 500) ε (1 / 10) 1
        (x₁, preyNullcline 15 (1 / 10) 1 x₁) = 0 ∧
      rescaledField 15 (3 / 10) (129 / 500) ε (1 / 10) 1
        (x₂, preyNullcline 15 (1 / 10) 1 x₂) = 0 ∧
      rescaledField 15 (3 / 10) (129 / 500) ε (1 / 10) 1
        (x₃, preyNullcline 15 (1 / 10) 1 x₃) = 0 := by
  let f : ℝ → ℝ := hysteresisEpsOfX 15 (3 / 10) (129 / 500) (1 / 10) 1
  have hf_cont : ContinuousOn f (Icc (1 / 2 : ℝ) 14) := by
    refine ContinuousOn.div ?_ ?_ fun x hx ↦ ?_
    · exact ((continuousOn_const.mul (continuousOn_id.pow 2)).add continuousOn_const).sub
        continuousOn_const
    · refine ((continuousOn_const.add (continuousOn_id.pow 2)).add continuousOn_const).mul ?_
      refine ContinuousOn.div ?_ continuousOn_id fun x hx ↦ by linarith [hx.1]
      exact (continuousOn_const.sub (continuousOn_id.div_const 15)).mul
        ((continuousOn_const.add (continuousOn_id.pow 2)).add continuousOn_const)
    · have hy : 0 < preyNullcline 15 (1 / 10) 1 x :=
        (preyNullcline_pos_iff (by norm_num) (by norm_num) zero_le_one (by linarith [hx.1])).mpr
          (by linarith [hx.2])
      exact ne_of_gt (mul_pos (by positivity) hy)
  have hf_half : f (1 / 2) < 12 / 1000 := by
    dsimp only [f]; rw [hysteresisEpsOfX_def, preyNullcline_def]; norm_num
  have hf_two : 15 / 1000 < f 2 := by
    dsimp only [f]; rw [hysteresisEpsOfX_def, preyNullcline_def]; norm_num
  have hf_six : f 6 < 12 / 1000 := by
    dsimp only [f]; rw [hysteresisEpsOfX_def, preyNullcline_def]; norm_num
  have hf_fourteen : 15 / 1000 < f 14 := by
    dsimp only [f]; rw [hysteresisEpsOfX_def, preyNullcline_def]; norm_num
  have hmem1 : ε ∈ Icc (f (1 / 2)) (f 2) := ⟨by linarith, by linarith⟩
  have hmem2 : ε ∈ Icc (f 6) (f 2) := ⟨by linarith, by linarith⟩
  have hmem3 : ε ∈ Icc (f 6) (f 14) := ⟨by linarith, by linarith⟩
  obtain ⟨x₁, hx₁, hfx₁⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) / 2 ≤ 2)
    (hf_cont.mono (Icc_subset_Icc_right (by norm_num))) hmem1
  obtain ⟨x₂, hx₂, hfx₂⟩ := intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 6)
    (hf_cont.mono (Icc_subset_Icc (by norm_num) (by norm_num))) hmem2
  obtain ⟨x₃, hx₃, hfx₃⟩ := intermediate_value_Icc (by norm_num : (6 : ℝ) ≤ 14)
    (hf_cont.mono (Icc_subset_Icc_left (by norm_num))) hmem3
  have hx₁_lt2 : x₁ < 2 := lt_of_le_of_ne hx₁.2 fun h ↦ by rw [h] at hfx₁; linarith
  have hx₁_gt : 1 / 2 < x₁ := lt_of_le_of_ne hx₁.1 fun h ↦ by rw [← h] at hfx₁; linarith
  have hx₂_gt2 : 2 < x₂ := lt_of_le_of_ne hx₂.1 fun h ↦ by rw [← h] at hfx₂; linarith
  have hx₂_lt6 : x₂ < 6 := lt_of_le_of_ne hx₂.2 fun h ↦ by rw [h] at hfx₂; linarith
  have hx₃_gt6 : 6 < x₃ := lt_of_le_of_ne hx₃.1 fun h ↦ by rw [← h] at hfx₃; linarith
  have hx₃_lt14 : x₃ < 14 := lt_of_le_of_ne hx₃.2 fun h ↦ by rw [h] at hfx₃; linarith
  obtain ⟨hy₁, heq₁⟩ := (interiorEquilibrium_iff_hysteresisEpsOfX (by norm_num)
    (by norm_num) zero_le_one (by linarith) (by linarith)).mpr ⟨rfl, hfx₁⟩
  obtain ⟨hy₂, heq₂⟩ := (interiorEquilibrium_iff_hysteresisEpsOfX (by norm_num)
    (by norm_num) zero_le_one (by linarith) (by linarith)).mpr ⟨rfl, hfx₂⟩
  obtain ⟨hy₃, heq₃⟩ := (interiorEquilibrium_iff_hysteresisEpsOfX (by norm_num)
    (by norm_num) zero_le_one (by linarith) (by linarith)).mpr ⟨rfl, hfx₃⟩
  exact ⟨x₁, x₂, x₃, hx₁_gt, hx₁_lt2, hx₂_gt2, hx₂_lt6, hx₃_gt6, hx₃_lt14,
    ⟨by linarith, hy₁⟩, ⟨by linarith, hy₂⟩, ⟨by linarith, hy₃⟩, heq₁, heq₂, heq₃⟩

/-- **Existence of two saddle-node turning points (folds) of the S-curve (Subsection 6.4)**:
at `γ = 15, α = 1/10, ξ = 1, δ = 3/10, m = 129/500`, `ε(x) = hysteresisEpsOfX ... x` has
two distinct critical turning points `x_fold₁ ∈ (1/2, 6)` (upper fold, `ε(x_fold₁) > 16/1000`) and
`x_fold₂ ∈ (2, 14)` (lower fold, `ε(x_fold₂) < 12/1000`) where `deriv ε(x) = 0`. -/
theorem hysteresis_two_folds :
    let f := hysteresisEpsOfX 15 (3 / 10) (129 / 500) (1 / 10) 1
    ∃ x_fold₁ ∈ Ioo (1 / 2 : ℝ) 6, ∃ x_fold₂ ∈ Ioo (2 : ℝ) 14,
      deriv f x_fold₁ = 0 ∧ deriv f x_fold₂ = 0 ∧
      16 / 1000 < f x_fold₁ ∧ f x_fold₂ < 12 / 1000 := by
  dsimp only
  let f : ℝ → ℝ := hysteresisEpsOfX 15 (3 / 10) (129 / 500) (1 / 10) 1
  have hf_cont : ContinuousOn f (Icc (1 / 2 : ℝ) 14) := by
    refine ContinuousOn.div ?_ ?_ fun x hx ↦ ?_
    · exact ((continuousOn_const.mul (continuousOn_id.pow 2)).add continuousOn_const).sub
        continuousOn_const
    · refine ((continuousOn_const.add (continuousOn_id.pow 2)).add continuousOn_const).mul ?_
      refine ContinuousOn.div ?_ continuousOn_id fun x hx ↦ by linarith [hx.1]
      exact (continuousOn_const.sub (continuousOn_id.div_const 15)).mul
        ((continuousOn_const.add (continuousOn_id.pow 2)).add continuousOn_const)
    · have hy : 0 < preyNullcline 15 (1 / 10) 1 x :=
        (preyNullcline_pos_iff (by norm_num) (by norm_num) zero_le_one (by linarith [hx.1])).mpr
          (by linarith [hx.2])
      exact ne_of_gt (mul_pos (by positivity) hy)
  have hf_half : f (1 / 2) < 12 / 1000 := by
    dsimp only [f]; rw [hysteresisEpsOfX_def, preyNullcline_def]; norm_num
  have hf_two : 16 / 1000 < f 2 := by
    dsimp only [f]; rw [hysteresisEpsOfX_def, preyNullcline_def]; norm_num
  have hf_six : f 6 < 12 / 1000 := by
    dsimp only [f]; rw [hysteresisEpsOfX_def, preyNullcline_def]; norm_num
  have hf_fourteen : 16 / 1000 < f 14 := by
    dsimp only [f]; rw [hysteresisEpsOfX_def, preyNullcline_def]; norm_num
  have hmem_a : (14 : ℝ) / 1000 ∈ Icc (f (1 / 2)) (f 2) := ⟨by linarith, by linarith⟩
  have hmem_b : (14 : ℝ) / 1000 ∈ Icc (f 6) (f 2) := ⟨by linarith, by linarith⟩
  have hmem_c : (14 : ℝ) / 1000 ∈ Icc (f 6) (f 2) := ⟨by linarith, by linarith⟩
  have hmem_d : (14 : ℝ) / 1000 ∈ Icc (f 6) (f 14) := ⟨by linarith, by linarith⟩
  obtain ⟨a, ha, hfa⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) / 2 ≤ 2)
    (hf_cont.mono (Icc_subset_Icc_right (by norm_num))) hmem_a
  obtain ⟨b, hb, hfb⟩ := intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 6)
    (hf_cont.mono (Icc_subset_Icc (by norm_num) (by norm_num))) hmem_b
  have ha_lt2 : a < 2 := lt_of_le_of_ne ha.2 fun h ↦ by rw [h] at hfa; linarith
  have hb_gt2 : 2 < b := lt_of_le_of_ne hb.1 fun h ↦ by rw [← h] at hfb; linarith
  have hab : a < b := lt_trans ha_lt2 hb_gt2
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 6)
    (hf_cont.mono (Icc_subset_Icc (by norm_num) (by norm_num))) hmem_c
  obtain ⟨d, hd, hfd⟩ := intermediate_value_Icc (by norm_num : (6 : ℝ) ≤ 14)
    (hf_cont.mono (Icc_subset_Icc_left (by norm_num))) hmem_d
  have hc_lt6 : c < 6 := lt_of_le_of_ne hc.2 fun h ↦ by rw [h] at hfc; linarith
  have hd_gt6 : 6 < d := lt_of_le_of_ne hd.1 fun h ↦ by rw [← h] at hfd; linarith
  have hcd : c < d := lt_trans hc_lt6 hd_gt6
  have hab_sub : Icc a b ⊆ Icc (1 / 2 : ℝ) 14 :=
    Icc_subset_Icc ha.1 (hb.2.trans (by norm_num))
  have hcd_sub : Icc c d ⊆ Icc (1 / 2 : ℝ) 14 :=
    Icc_subset_Icc ((by norm_num : (1 : ℝ) / 2 ≤ 2).trans hc.1) hd.2
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le)
    (hf_cont.mono hab_sub)
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hcd.le)
    (hf_cont.mono hcd_sub)
  have hxmax_gt : 16 / 1000 < f xmax :=
    lt_of_lt_of_le hf_two (hxmax ⟨ha_lt2.le, hb_gt2.le⟩)
  have hxmin_lt : f xmin < 12 / 1000 :=
    lt_of_le_of_lt (hxmin ⟨hc_lt6.le, hd_gt6.le⟩) hf_six
  have hxmax_in : xmax ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hxmax_mem.1 fun h ↦ by rw [← h, hfa] at hxmax_gt; linarith,
     lt_of_le_of_ne hxmax_mem.2 fun h ↦ by rw [h, hfb] at hxmax_gt; linarith⟩
  have hxmin_in : xmin ∈ Ioo c d :=
    ⟨lt_of_le_of_ne hxmin_mem.1 fun h ↦ by rw [← h, hfc] at hxmin_lt; linarith,
     lt_of_le_of_ne hxmin_mem.2 fun h ↦ by rw [h, hfd] at hxmin_lt; linarith⟩
  refine ⟨xmax, ⟨lt_of_le_of_lt ha.1 hxmax_in.1, lt_of_lt_of_le hxmax_in.2 hb.2⟩,
    xmin, ⟨lt_of_le_of_lt hc.1 hxmin_in.1, lt_of_lt_of_le hxmin_in.2 hd.2⟩,
    (hxmax.isLocalMax (Icc_mem_nhds hxmax_in.1 hxmax_in.2)).deriv_eq_zero,
    (hxmin.isLocalMin (Icc_mem_nhds hxmin_in.1 hxmin_in.2)).deriv_eq_zero,
    hxmax_gt, hxmin_lt⟩

private lemma hysteresis_bistability_lower {x₁ : ℝ}
    (hx₁_gt : 1 / 2 < x₁) (hx₁_lt : x₁ < 2)
    (hp₁ : (x₁, preyNullcline 15 (1 / 10) 1 x₁) ∈ posQuad)
    (heq₁ : rescaledField 15 (3 / 10) (129 / 500) (13 / 1000) (1 / 10) 1
      (x₁, preyNullcline 15 (1 / 10) 1 x₁) = 0) :
    ODE.IsLocallyAsymptoticallyStable
      (rescaledField 15 (3 / 10) (129 / 500) (13 / 1000) (1 / 10) 1)
      (x₁, preyNullcline 15 (1 / 10) 1 x₁) := by
  have hs1 : (3 / 10 : ℝ) * (x₁ ^ 2 + 1) * preyNullcline 15 (1 / 10) 1 x₁ /
      (1 + x₁ ^ 2 + 1 / 10) - (129 / 500) * preyNullcline 15 (1 / 10) 1 x₁ -
      (13 / 1000) * (preyNullcline 15 (1 / 10) 1 x₁) ^ 2 = 0 := by
    simpa [rescaledField_apply, rescaledSnd_def] using congrArg Prod.snd heq₁
  have hy1 : preyNullcline 15 (1 / 10) 1 x₁ = (1 - x₁ / 15) * (1 + x₁ ^ 2 + 1 / 10) / x₁ := by
    rw [preyNullcline_def]; ring
  have hden1 : 0 < 1 + x₁ ^ 2 + 1 / 10 := by positivity
  have h15_1 : 15 - x₁ ≠ 0 := by linarith
  have hpoly : ((21 / 500 : ℝ) * x₁ ^ 2 + 81 / 5000) * x₁ =
      (13 / 1000 : ℝ) * (1 - x₁ / 15) * (1 + x₁ ^ 2 + 1 / 10) ^ 2 := by
    rw [hy1] at hs1
    have hmul : (15 - x₁) * (((21 / 500 : ℝ) * x₁ ^ 2 + 81 / 5000) * x₁ -
        (13 / 1000 : ℝ) * (1 - x₁ / 15) * (1 + x₁ ^ 2 + 1 / 10) ^ 2) = 0 := by
      field_simp [hp₁.1.ne', hden1.ne'] at hs1
      linarith
    rcases mul_eq_zero.mp hmul with h0 | hlin
    · exact absurd h0 h15_1
    · linarith
  have h1_lt1 : x₁ < 1 := by
    by_contra hge; push Not at hge
    have hx2 : 1 ≤ x₁ ^ 2 := by nlinarith [hge]
    have hx3 : 1 ≤ x₁ ^ 3 := by nlinarith [hge, hx2]
    have hden_ub : (1 + x₁ ^ 2 + 1 / 10) ^ 2 ≤ (51 / 10) ^ 2 := by nlinarith [hx₁_lt, hden1]
    nlinarith [sq_nonneg x₁]
  have h1_gt : 4 / 5 < x₁ := by
    by_contra hle; push Not at hle
    have hx2 : x₁ ^ 2 ≤ 16 / 25 := by nlinarith [hx₁_gt, hle]
    have hx3 : x₁ ^ 3 ≤ 64 / 125 := by nlinarith [hx₁_gt, hx2]
    have hden_lb : (1 + 1 / 4 + 1 / 10) ^ 2 ≤ (1 + x₁ ^ 2 + 1 / 10) ^ 2 := by
      nlinarith [hx₁_gt]
    nlinarith [sq_nonneg x₁]
  have hx1_2_lt : x₁ ^ 2 < 1 + (1 / 10 : ℝ) * 1 := by nlinarith [hx₁_gt, h1_lt1]
  let y₁ := preyNullcline 15 (1 / 10) 1 x₁
  have htr1 :
      (rescaledJacobian 15 (3 / 10) (129 / 500) (13 / 1000) (1 / 10) 1 x₁ y₁).trace < 0 := by
    have htr_eq := rescaledJacobian_trace_eq_of_interior (γ := 15) (δ := 3 / 10) (m := 129 / 500)
      (ε := 13 / 1000) (α := 1 / 10) (ξ := 1) (by norm_num) (by norm_num) zero_le_one
      hp₁.1.ne' hp₁.2.ne' heq₁
    rw [htr_eq]
    have hneg_term : x₁ * y₁ * (x₁ ^ 2 - 1 - (1 / 10 : ℝ) * 1) /
        (1 + x₁ ^ 2 + (1 / 10 : ℝ) * 1) ^ 2 < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hp₁.1 hp₁.2) (by linarith))
        (pow_pos (by positivity) 2)
    have ht1 : 0 < (13 / 1000 : ℝ) * y₁ := mul_pos (by norm_num) hp₁.2
    have ht2 : 0 < x₁ / 15 := div_pos hp₁.1 (by norm_num)
    linarith
  have hdet1 : 0 < (rescaledJacobian 15 (3 / 10) (129 / 500) (13 / 1000) (1 / 10) 1 x₁ y₁).det := by
    have hdet_eq := rescaledJacobian_det_eq_of_interior (γ := 15) (δ := 3 / 10) (m := 129 / 500)
      (ε := 13 / 1000) (α := 1 / 10) (ξ := 1) (by norm_num) (by norm_num) zero_le_one
      hp₁.1.ne' hp₁.2.ne' heq₁
    rw [hdet_eq]
    have ht1 : 0 < 2 * (3 / 10 : ℝ) * x₁ ^ 3 * y₁ * (1 + (1 / 10 : ℝ) * 1 - 1) /
        (1 + x₁ ^ 2 + (1 / 10 : ℝ) * 1) ^ 3 := by
      refine div_pos ?_ (pow_pos (by positivity) 3)
      have h1 : 0 < x₁ ^ 3 := pow_pos hp₁.1 3
      have h2 : 0 < y₁ := hp₁.2
      nlinarith
    have hnum : 0 < 1 / 15 + (1 + (1 / 10 : ℝ) * 1 - x₁ ^ 2) * y₁ /
        (1 + x₁ ^ 2 + (1 / 10 : ℝ) * 1) ^ 2 := by
      have hpos : 0 < (1 + (1 / 10 : ℝ) * 1 - x₁ ^ 2) * y₁ /
          (1 + x₁ ^ 2 + (1 / 10 : ℝ) * 1) ^ 2 :=
        div_pos (mul_pos (by linarith) hp₁.2) (pow_pos (by positivity) 2)
      linarith
    have ht2 : 0 < (13 / 1000 : ℝ) * x₁ * y₁ *
        (1 / 15 + (1 + (1 / 10 : ℝ) * 1 - x₁ ^ 2) * y₁ /
          (1 + x₁ ^ 2 + (1 / 10 : ℝ) * 1) ^ 2) :=
      mul_pos (mul_pos (mul_pos (by norm_num) hp₁.1) hp₁.2) hnum
    linarith
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz heq₁
    (hasFDerivAt_rescaledField (by simpa using hden1.ne')) htr1 hdet1

private lemma hysteresis_bistability_upper {x₃ : ℝ}
    (hx₃_gt : 6 < x₃) (hx₃_lt : x₃ < 14)
    (hp₃ : (x₃, preyNullcline 15 (1 / 10) 1 x₃) ∈ posQuad)
    (heq₃ : rescaledField 15 (3 / 10) (129 / 500) (13 / 1000) (1 / 10) 1
      (x₃, preyNullcline 15 (1 / 10) 1 x₃) = 0) :
    ODE.IsLocallyAsymptoticallyStable
      (rescaledField 15 (3 / 10) (129 / 500) (13 / 1000) (1 / 10) 1)
      (x₃, preyNullcline 15 (1 / 10) 1 x₃) := by
  have hs3 : (3 / 10 : ℝ) * (x₃ ^ 2 + 1) * preyNullcline 15 (1 / 10) 1 x₃ /
      (1 + x₃ ^ 2 + 1 / 10) - (129 / 500) * preyNullcline 15 (1 / 10) 1 x₃ -
      (13 / 1000) * (preyNullcline 15 (1 / 10) 1 x₃) ^ 2 = 0 := by
    simpa [rescaledField_apply, rescaledSnd_def] using congrArg Prod.snd heq₃
  have hy3 : preyNullcline 15 (1 / 10) 1 x₃ = (1 - x₃ / 15) * (1 + x₃ ^ 2 + 1 / 10) / x₃ := by
    rw [preyNullcline_def]; ring
  have hden3 : 0 < 1 + x₃ ^ 2 + 1 / 10 := by positivity
  have h15_3 : 15 - x₃ ≠ 0 := by linarith
  have hpoly : ((21 / 500 : ℝ) * x₃ ^ 2 + 81 / 5000) * x₃ =
      (13 / 1000 : ℝ) * (1 - x₃ / 15) * (1 + x₃ ^ 2 + 1 / 10) ^ 2 := by
    rw [hy3] at hs3
    have hmul : (15 - x₃) * (((21 / 500 : ℝ) * x₃ ^ 2 + 81 / 5000) * x₃ -
        (13 / 1000 : ℝ) * (1 - x₃ / 15) * (1 + x₃ ^ 2 + 1 / 10) ^ 2) = 0 := by
      field_simp [hp₃.1.ne', hden3.ne'] at hs3
      linarith
    rcases mul_eq_zero.mp hmul with h0 | hlin
    · exact absurd h0 h15_3
    · linarith
  have h3_lo : 10 < x₃ := by
    by_contra hle; push Not at hle
    have hshift_lo : ∀ c : ℝ, c - 1 ≤ x₃ → x₃ ≤ c + 1 →
        (∀ t : ℝ, -1 ≤ t → t ≤ 1 → t ^ 2 ≤ 1 → -1 ≤ t ^ 3 → t ^ 3 ≤ 1 →
          0 ≤ t ^ 4 → t ^ 4 ≤ 1 → -1 ≤ t ^ 5 → t ^ 5 ≤ 1 →
          ((21 / 500 : ℝ) * (c + t) ^ 2 + 81 / 5000) * (c + t) <
            (13 / 1000 : ℝ) * (1 - (c + t) / 15) * (1 + (c + t) ^ 2 + 1 / 10) ^ 2) →
        False := fun c hlo hhi hstrict ↦ by
      obtain ⟨ht_lo, ht_hi, _, ht2, ht3_lo, ht3_hi, ht4_nn, ht4, ht5_lo, ht5_hi⟩ :=
        shift_pow_bounds (zero_le_one : (0 : ℝ) ≤ 1) hlo hhi
      norm_num only [one_pow] at ht2 ht3_lo ht3_hi ht4 ht5_lo ht5_hi
      have hpoly' := hpoly
      rw [show x₃ = c + (x₃ - c) by ring] at hpoly'
      have hs := hstrict (x₃ - c) ht_lo ht_hi ht2 ht3_lo ht3_hi ht4_nn ht4 ht5_lo ht5_hi
      linarith only [hpoly', hs]
    rcases le_or_gt x₃ 8 with h1 | h1
    · refine hshift_lo 7 (by linarith) (by linarith)
        fun t ht_lo ht_hi ht2 ht3_lo ht3_hi ht4_nn ht4 ht5_lo ht5_hi ↦ ?_
      ring_nf
      linarith only [ht_lo, ht_hi, ht2, ht3_lo, ht3_hi, ht4_nn, ht4, ht5_lo, ht5_hi]
    · refine hshift_lo 9 (by linarith) (by linarith)
        fun t ht_lo ht_hi ht2 ht3_lo ht3_hi ht4_nn ht4 ht5_lo ht5_hi ↦ ?_
      ring_nf
      linarith only [ht_lo, ht_hi, ht2, ht3_lo, ht3_hi, ht4_nn, ht4, ht5_lo, ht5_hi]
  have h3_hi : x₃ < 11 := by
    by_contra hge; push Not at hge
    have hshift_hi : ∀ c r : ℝ, 0 ≤ r → c - r ≤ x₃ → x₃ ≤ c + r →
        (∀ t : ℝ, -r ≤ t → t ≤ r → 0 ≤ t ^ 2 → t ^ 2 ≤ r ^ 2 →
          -r ^ 3 ≤ t ^ 3 → t ^ 3 ≤ r ^ 3 →
          0 ≤ t ^ 4 → t ^ 4 ≤ r ^ 4 → -r ^ 5 ≤ t ^ 5 → t ^ 5 ≤ r ^ 5 →
          (13 / 1000 : ℝ) * (1 - (c + t) / 15) * (1 + (c + t) ^ 2 + 1 / 10) ^ 2 <
            ((21 / 500 : ℝ) * (c + t) ^ 2 + 81 / 5000) * (c + t)) →
        False := fun c r hr hlo hhi hstrict ↦ by
      obtain ⟨ht_lo, ht_hi, ht2_nn, ht2, ht3_lo, ht3_hi, ht4_nn, ht4, ht5_lo, ht5_hi⟩ :=
        shift_pow_bounds hr hlo hhi
      have hpoly' := hpoly
      rw [show x₃ = c + (x₃ - c) by ring] at hpoly'
      have hs := hstrict (x₃ - c) ht_lo ht_hi ht2_nn ht2 ht3_lo ht3_hi ht4_nn ht4 ht5_lo ht5_hi
      linarith only [hpoly', hs]
    rcases le_or_gt x₃ 12 with h1 | h1
    · refine hshift_hi (23 / 2) (1 / 2) (by norm_num) (by linarith) (by linarith)
        fun t ht_lo ht_hi ht2_nn ht2 ht3_lo ht3_hi ht4_nn ht4 ht5_lo ht5_hi ↦ ?_
      ring_nf
      linarith only [ht_lo, ht_hi, ht2_nn, ht2, ht3_lo, ht3_hi, ht4_nn, ht4, ht5_lo, ht5_hi]
    · refine hshift_hi 13 1 (by norm_num) (by linarith) (by linarith)
        fun t ht_lo ht_hi ht2_nn ht2 ht3_lo ht3_hi ht4_nn ht4 ht5_lo ht5_hi ↦ ?_
      ring_nf
      linarith only [ht_lo, ht_hi, ht2_nn, ht2, ht3_lo, ht3_hi, ht4_nn, ht4, ht5_lo, ht5_hi]
  have hx3_2_lo : 100 < x₃ ^ 2 := by
    have : (10 : ℝ) ^ 2 < x₃ ^ 2 := pow_lt_pow_left₀ h3_lo (by norm_num) (by norm_num)
    linarith
  have hx3_2_hi : x₃ ^ 2 < 121 := by
    have : x₃ ^ 2 < (11 : ℝ) ^ 2 := pow_lt_pow_left₀ h3_hi hp₃.1.le (by norm_num)
    linarith
  let y₃ := preyNullcline 15 (1 / 10) 1 x₃
  have hy3_lo : 2 < y₃ := by
    dsimp only [y₃]; rw [preyNullcline_def, lt_div_iff₀ hp₃.1]; nlinarith [h3_lo, h3_hi]
  have hy3_hi : y₃ < 5 := by
    dsimp only [y₃]; rw [preyNullcline_def, div_lt_iff₀ hp₃.1]; nlinarith [h3_lo, h3_hi]
  have htr3 :
      (rescaledJacobian 15 (3 / 10) (129 / 500) (13 / 1000) (1 / 10) 1 x₃ y₃).trace < 0 := by
    have htr_eq := rescaledJacobian_trace_eq_of_interior (γ := 15) (δ := 3 / 10) (m := 129 / 500)
      (ε := 13 / 1000) (α := 1 / 10) (ξ := 1) (by norm_num) (by norm_num) zero_le_one
      hp₃.1.ne' hp₃.2.ne' heq₃
    rw [htr_eq]
    simp only [mul_one]
    have hq : x₃ * y₃ * (x₃ ^ 2 - 1 - 1 / 10) / (1 + x₃ ^ 2 + 1 / 10) ^ 2 < 2 / 3 := by
      rw [div_lt_iff₀ (pow_pos hden3 2)]
      have hnum : x₃ * y₃ * (x₃ ^ 2 - 1 - 1 / 10) < 11 * 5 * 120 := by
        have hxy : x₃ * y₃ < 11 * 5 := by nlinarith [h3_hi, hy3_hi]
        nlinarith [hxy, hx3_2_hi]
      have hden_b : 10000 < (1 + x₃ ^ 2 + 1 / 10) ^ 2 := by nlinarith [hx3_2_lo, hden3]
      linarith
    linarith [h3_lo, hy3_lo]
  have hdet3 : 0 < (rescaledJacobian 15 (3 / 10) (129 / 500) (13 / 1000) (1 / 10) 1 x₃ y₃).det := by
    have hdet_eq := rescaledJacobian_det_eq_of_interior (γ := 15) (δ := 3 / 10) (m := 129 / 500)
      (ε := 13 / 1000) (α := 1 / 10) (ξ := 1) (by norm_num) (by norm_num) zero_le_one
      hp₃.1.ne' hp₃.2.ne' heq₃
    rw [hdet_eq]
    simp only [mul_one]
    have hy3_eq : y₃ = (1 - x₃ / 15) * (1 + x₃ ^ 2 + 1 / 10) / x₃ := by
      dsimp only [y₃]; rw [preyNullcline_def]; ring
    have hq : (x₃ ^ 2 - 1 - 1 / 10) * y₃ / (1 + x₃ ^ 2 + 1 / 10) ^ 2 < 1 / 15 := by
      rw [hy3_eq]
      have hsub : (x₃ ^ 2 - 1 - 1 / 10) * (1 - x₃ / 15) <
          (1 / 15) * (x₃ * (1 + x₃ ^ 2 + 1 / 10)) := by
        nlinarith [h3_lo, h3_hi, hx3_2_lo, hx3_2_hi]
      have hmul : (x₃ ^ 2 - 1 - 1 / 10) * ((1 - x₃ / 15) * (1 + x₃ ^ 2 + 1 / 10)) <
          (1 / 15) * (x₃ * (1 + x₃ ^ 2 + 1 / 10) ^ 2) := by
        nlinarith [hden3]
      calc (x₃ ^ 2 - 1 - 1 / 10) * ((1 - x₃ / 15) * (1 + x₃ ^ 2 + 1 / 10) / x₃) /
            (1 + x₃ ^ 2 + 1 / 10) ^ 2
          = ((x₃ ^ 2 - 1 - 1 / 10) * ((1 - x₃ / 15) * (1 + x₃ ^ 2 + 1 / 10))) /
              (x₃ * (1 + x₃ ^ 2 + 1 / 10) ^ 2) := by
            field_simp [hp₃.1.ne', hden3.ne']
        _ < ((1 / 15) * (x₃ * (1 + x₃ ^ 2 + 1 / 10) ^ 2)) /
              (x₃ * (1 + x₃ ^ 2 + 1 / 10) ^ 2) :=
            div_lt_div_of_pos_right hmul (mul_pos hp₃.1 (pow_pos hden3 2))
        _ = 1 / 15 := mul_div_cancel_right₀ (1 / 15) (mul_pos hp₃.1 (pow_pos hden3 2)).ne'
    have hnum : 0 < 1 / 15 + (1 + 1 / 10 - x₃ ^ 2) * y₃ / (1 + 1 / 10 + x₃ ^ 2) ^ 2 := by
      have heq' : (1 + 1 / 10 - x₃ ^ 2) * y₃ / (1 + 1 / 10 + x₃ ^ 2) ^ 2 =
          -((x₃ ^ 2 - 1 - 1 / 10) * y₃ / (1 + x₃ ^ 2 + 1 / 10) ^ 2) := by
        ring
      linarith
    have ht1 : 0 < 2 * (3 / 10 : ℝ) * x₃ ^ 3 * y₃ * (1 + 1 / 10 - 1) /
        (1 + x₃ ^ 2 + 1 / 10) ^ 3 := by
      refine div_pos ?_ (pow_pos hden3 3)
      have h1 : 0 < x₃ ^ 3 := pow_pos hp₃.1 3
      have h2 : 0 < y₃ := hp₃.2
      nlinarith
    have ht2 : 0 < (13 / 1000 : ℝ) * x₃ * y₃ *
        (1 / 15 + (1 + 1 / 10 - x₃ ^ 2) * y₃ / (1 + 1 / 10 + x₃ ^ 2) ^ 2) :=
      mul_pos (mul_pos (mul_pos (by norm_num) hp₃.1) hp₃.2) hnum
    exact add_pos ht1 (by convert ht2 using 2; ring)
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz heq₃
    (hasFDerivAt_rescaledField (by simpa using hden3.ne')) htr3 hdet3

/-- **Bistability of the two outer branches at `ε = 0.013 = 13/1000` (Subsection 6.4)**:
at `γ = 15, α = 1/10, ξ = 1, δ = 3/10, m = 129/500, ε = 13/1000`, the lower equilibrium
`(x₁, y₁)` (`1/2 < x₁ < 2`) and the upper equilibrium `(x₃, y₃)` (`6 < x₃ < 14`) are both locally
asymptotically stable, giving the hysteresis bistability shown in `SPlot3iscd` and
`Hysterisis3iscd`. -/
theorem hysteresis_bistability_at_013 :
    ∃ x₁ x₃ : ℝ,
      1 / 2 < x₁ ∧ x₁ < 2 ∧ 6 < x₃ ∧ x₃ < 14 ∧
      (x₁, preyNullcline 15 (1 / 10) 1 x₁) ∈ posQuad ∧
      (x₃, preyNullcline 15 (1 / 10) 1 x₃) ∈ posQuad ∧
      ODE.IsLocallyAsymptoticallyStable
        (rescaledField 15 (3 / 10) (129 / 500) (13 / 1000) (1 / 10) 1)
        (x₁, preyNullcline 15 (1 / 10) 1 x₁) ∧
      ODE.IsLocallyAsymptoticallyStable
        (rescaledField 15 (3 / 10) (129 / 500) (13 / 1000) (1 / 10) 1)
        (x₃, preyNullcline 15 (1 / 10) 1 x₃) := by
  obtain ⟨x₁, _, x₃, hx₁_gt, hx₁_lt, _, _, hx₃_gt, hx₃_lt, hp₁, _, hp₃, heq₁, _, heq₃⟩ :=
    hysteresis_three_interiorEquilibria (ε := 13 / 1000) (by norm_num) (by norm_num)
  exact ⟨x₁, x₃, hx₁_gt, hx₁_lt, hx₃_gt, hx₃_lt, hp₁, hp₃,
    hysteresis_bistability_lower hx₁_gt hx₁_lt hp₁ heq₁,
    hysteresis_bistability_upper hx₃_gt hx₃_lt hp₃ heq₃⟩

end HysteresisLoop

end Papers.arxiv_2504_18035

end
