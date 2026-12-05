module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder, Archi Roy, "Elephant
   random walks with multiple extractions and general reinforcement functions",
   arXiv:2507.14626, https://arxiv.org/abs/2507.14626, DOI:
   https://doi.org/10.1007/s10959-025-01471-4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14626.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import PaperLib.Analysis.SpecificLimits.StolzCesaro

/-!
# Deterministic Stochastic Approximation, Fixed-Point Criteria, and Step-Product Asymptotics

Proves the 1-dimensional deterministic stochastic approximation convergence theorem
(Proposition 1.2.3 of Duflo 2013), the unique fixed-point
attractor lemmas,
sufficient uniqueness conditions for `H` (`(B1)`–`(B3)`) and `g` (`(G1)`–`(G3)`), and the
asymptotic growth rate of step-size products `β_n = ∏_{i=1}^n (1 - τ / (i + 1))`
(`\eqref{beta_{n}_growth_rate}`).

## Main declarations

* `Papers.arxiv_2507_14626.duflo_prop_1_2_3_real`: 1-dimensional deterministic stochastic
  approximation convergence.
* `Papers.arxiv_2507_14626.driftDiff_attractor_of_unique_fixedPoint`: Lemma 5.3.
* `Papers.arxiv_2507_14626.limitDrift_attractor_of_unique_fixedPoint`: Lemma 5.6.
* `Papers.arxiv_2507_14626.existsUnique_fixedPoint_driftPoly_of_strictAnti`,
  `Papers.arxiv_2507_14626.existsUnique_fixedPoint_driftPoly_of_strictConvex_or_concave`,
  `Papers.arxiv_2507_14626.existsUnique_fixedPoint_driftPoly_of_contracting`: sufficient
  conditions `(B1)`–`(B3)` in Theorem 4.1.
* `Papers.arxiv_2507_14626.existsUnique_fixedPoint_reinforcementProb_of_strictAnti`,
  `Papers.arxiv_2507_14626.existsUnique_fixedPoint_reinforcementProb_of_strictConvex_or_concave`,
  `Papers.arxiv_2507_14626.existsUnique_fixedPoint_reinforcementProb_of_lipschitz`: sufficient
  conditions `(G1)`–`(G3)` in Theorem 4.6.
* `Papers.arxiv_2507_14626.tendsto_stepProd_mul_rpow`: asymptotic growth
  `\eqref{beta_{n}_growth_rate}` of `∏_{i=1}^n (1 - τ / (i + 1))`.

## Source correspondence

* `Revision_first_draft.tex`:
  - `\label{thm:gen_stoch_approx_a.s.}` (`\eqref{eq:attractor_cond}`,
    `\eqref{eq:uniform_bound_cond}`, `\eqref{general_stoch_approx_form}`):
    `duflo_prop_1_2_3_real`.
  - `\label{lem:if_fixed_point_unique}`: `driftDiff_attractor_of_unique_fixedPoint`.
  - `\label{lem:g_unique_fixed_point_consequence}`: `limitDrift_attractor_of_unique_fixedPoint`.
  - `\label{strict_decreasing}`, `\label{contraction}`:
    `existsUnique_fixedPoint_driftPoly_of_strictAnti`,
    `existsUnique_fixedPoint_driftPoly_of_strictConvex_or_concave`,
    `existsUnique_fixedPoint_driftPoly_of_contracting`.
  - `\label{strict_decreasing_1}`, `\label{contraction_1}`:
    `existsUnique_fixedPoint_reinforcementProb_of_strictAnti`,
    `existsUnique_fixedPoint_reinforcementProb_of_strictConvex_or_concave`,
    `existsUnique_fixedPoint_reinforcementProb_of_lipschitz`.
  - `\label{beta_{n}_growth_rate}`: `tendsto_stepProd_mul_rpow`.

## Formalization notes

None in this module; see `Papers/arxiv_2507_14626/README.md` for paper-level statement notes.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2507_14626

noncomputable section

/-! ### Deterministic Stochastic Approximation (Proposition 1.2.3 of Duflo 2013) -/

private lemma step_shrink_ge_one {G : ℝ → ℝ} {K γ y : ℝ}
    (hG_attr : ∀ z : ℝ, z ≠ 0 → G z * z < 0)
    (hG_bdd : ∀ z : ℝ, |G z| ≤ K * (1 + |z|))
    (hγ_pos : 0 < γ) (hγK : γ * K ≤ 1 / 2) (hy : 1 ≤ y) :
    0 ≤ y + γ * G y ∧ y + γ * G y ≤ y := by
  have hy_pos : 0 < y := by linarith
  have hK_nn : 0 ≤ K := by
    have := hG_bdd 0
    simp only [abs_zero, add_zero, mul_one] at this
    exact (abs_nonneg _).trans this
  have hGy_neg : G y < 0 := by
    by_contra! h
    have := hG_attr y hy_pos.ne'
    nlinarith
  have hGy_abs : -G y ≤ K * (1 + y) := by
    have := hG_bdd y
    rw [abs_of_neg hGy_neg, abs_of_pos hy_pos] at this
    exact this
  have hstep : -γ * G y ≤ y := by
    calc -γ * G y = γ * (-G y) := by ring
      _ ≤ γ * (K * (1 + y)) := mul_le_mul_of_nonneg_left hGy_abs hγ_pos.le
      _ ≤ γ * (K * (2 * y)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith) hK_nn) hγ_pos.le
      _ = 2 * (γ * K) * y := by ring
      _ ≤ 2 * (1 / 2) * y := mul_le_mul_of_nonneg_right (by linarith) hy_pos.le
      _ = y := by ring
  exact ⟨by linarith, by nlinarith⟩

private lemma step_shrink_le_neg_one {G : ℝ → ℝ} {K γ y : ℝ}
    (hG_attr : ∀ z : ℝ, z ≠ 0 → G z * z < 0)
    (hG_bdd : ∀ z : ℝ, |G z| ≤ K * (1 + |z|))
    (hγ_pos : 0 < γ) (hγK : γ * K ≤ 1 / 2) (hy : y ≤ -1) :
    y ≤ y + γ * G y ∧ y + γ * G y ≤ 0 := by
  have hy_neg : y < 0 := by linarith
  have hK_nn : 0 ≤ K := by
    have := hG_bdd 0
    simp only [abs_zero, add_zero, mul_one] at this
    exact (abs_nonneg _).trans this
  have hGy_pos : 0 < G y := by
    by_contra! h
    have := hG_attr y hy_neg.ne
    nlinarith
  have hGy_abs : G y ≤ K * (1 - y) := by
    have := hG_bdd y
    rw [abs_of_pos hGy_pos, abs_of_neg hy_neg] at this
    linarith
  have hstep : γ * G y ≤ -y := by
    calc γ * G y ≤ γ * (K * (1 - y)) := mul_le_mul_of_nonneg_left hGy_abs hγ_pos.le
      _ ≤ γ * (K * (2 * (-y))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith) hK_nn) hγ_pos.le
      _ = 2 * (γ * K) * (-y) := by ring
      _ ≤ 2 * (1 / 2) * (-y) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = -y := by ring
  exact ⟨by nlinarith, by linarith⟩

private lemma telescope_rec {G : ℝ → ℝ} {γ ε x : ℕ → ℝ}
    (hx_rec : ∀ n, x (n + 1) = x n + γ n * (G (x n) + ε (n + 1))) {m n : ℕ} (hmn : m ≤ n) :
    x n = x m + ∑ j ∈ Finset.Ico m n, γ j * G (x j) +
      ((∑ j ∈ Finset.range n, γ j * ε (j + 1)) - ∑ j ∈ Finset.range m, γ j * ε (j + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (Nat.le_add_right m k)
    have hrec := hx_rec (m + k)
    rw [← Nat.add_assoc, hrec]
    nth_rw 1 [h1]
    rw [Finset.sum_Ico_succ_top (Nat.le_add_right m k), Finset.sum_range_succ]
    ring

private lemma duflo_centered_bdd {G : ℝ → ℝ} {γ ε x : ℕ → ℝ} {K : ℝ}
    (hG_attr : ∀ y : ℝ, y ≠ 0 → G y * y < 0)
    (hG_bdd : ∀ y : ℝ, |G y| ≤ K * (1 + |y|))
    (hK : 0 < K) (hγ_pos : ∀ n, 0 < γ n) (hγ_zero : Tendsto γ atTop (𝓝 0))
    (hε_conv : ∃ L : ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, γ n * ε (n + 1)) atTop (𝓝 L))
    (hx_rec : ∀ n, x (n + 1) = x n + γ n * (G (x n) + ε (n + 1))) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, |x n| ≤ M := by
  let S : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.range N, γ n * ε (n + 1)
  obtain ⟨L, hSL⟩ := hε_conv
  have hSL_cauchy := hSL.cauchySeq
  rw [Metric.cauchySeq_iff] at hSL_cauchy
  obtain ⟨N₁, hN₁⟩ := hSL_cauchy (1 / 4) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hγ_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * K) by positivity)))
  let N₀ := max N₁ N₂
  have hS_diff : ∀ {m n : ℕ}, N₀ ≤ m → m ≤ n → |S n - S m| < 1 / 4 := by
    intro m n hm hmn
    simpa [S, Real.dist_eq] using hN₁ n ((le_max_left _ _).trans (hm.trans hmn)) m
      ((le_max_left _ _).trans hm)
  have hγK : ∀ {n : ℕ}, N₀ ≤ n → γ n * K ≤ 1 / 2 := by
    intro n hn
    have hlt := hN₂ n ((le_max_right _ _).trans hn)
    calc γ n * K ≤ (1 / (2 * K)) * K := mul_le_mul_of_nonneg_right hlt.le hK.le
      _ = 1 / 2 := by field_simp [hK.ne']
  let B := max (|x N₀|) 3
  have hB3 : 3 ≤ B := le_max_right _ _
  have hinv : ∀ k : ℕ,
      |x (N₀ + k)| ≤ B + 1 / 4 ∧
      (1 ≤ x (N₀ + k) → ∃ m, N₀ ≤ m ∧ m ≤ N₀ + k ∧ x m ≤ B ∧
        ∀ j, m ≤ j → j < N₀ + k → 1 ≤ x j) ∧
      (x (N₀ + k) ≤ -1 → ∃ m, N₀ ≤ m ∧ m ≤ N₀ + k ∧ -B ≤ x m ∧
        ∀ j, m ≤ j → j < N₀ + k → x j ≤ -1) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero]
      have hxN₀ : |x N₀| ≤ B := le_max_left _ _
      refine ⟨by linarith, fun _ ↦ ⟨N₀, le_rfl, le_rfl, (abs_le.mp hxN₀).2, fun _ h1 h2 ↦ by omega⟩,
        fun _ ↦ ⟨N₀, le_rfl, le_rfl, (abs_le.mp hxN₀).1, fun _ h1 h2 ↦ by omega⟩⟩
    | succ k ih =>
      obtain ⟨hbdd, hpos_ex, hneg_ex⟩ := ih
      have hSn1 : |S (N₀ + k + 1) - S (N₀ + k)| < 1 / 4 :=
        hS_diff (Nat.le_add_right _ _) (Nat.le_succ _)
      have hε_step : |γ (N₀ + k) * ε (N₀ + k + 1)| < 1 / 4 := by
        have heq : S (N₀ + k + 1) - S (N₀ + k) = γ (N₀ + k) * ε (N₀ + k + 1) := by
          simp [S, Finset.sum_range_succ]
        rwa [heq] at hSn1
      have hrec : x (N₀ + (k + 1)) =
          x (N₀ + k) + γ (N₀ + k) * G (x (N₀ + k)) + γ (N₀ + k) * ε (N₀ + k + 1) := by
        rw [← Nat.add_assoc, hx_rec]; ring
      have hγK_k : γ (N₀ + k) * K ≤ 1 / 2 := hγK (Nat.le_add_right _ _)
      have hγ_k : 0 < γ (N₀ + k) := hγ_pos _
      by_cases h1 : 1 ≤ x (N₀ + k)
      · obtain ⟨hlow, hhigh⟩ := step_shrink_ge_one hG_attr hG_bdd hγ_k hγK_k h1
        have hx_lower : -1 / 4 < x (N₀ + (k + 1)) := by
          linarith [(abs_lt.mp hε_step).1]
        obtain ⟨m, hm1, hm2, hm3, hm4⟩ := hpos_ex h1
        have htel := telescope_rec hx_rec hm2
        have hsum_neg : ∑ j ∈ Finset.Ico m (N₀ + k), γ j * G (x j) ≤ 0 := by
          refine Finset.sum_nonpos fun j hj ↦ ?_
          rw [Finset.mem_Ico] at hj
          have hxj1 : 1 ≤ x j := hm4 j hj.1 hj.2
          have hGj : G (x j) < 0 := by
            by_contra! h; have := hG_attr (x j) (by linarith); nlinarith
          exact mul_nonpos_of_nonneg_of_nonpos (hγ_pos j).le hGj.le
        have hx_upper : x (N₀ + k) ≤ B + 1 / 4 := by
          have := hS_diff hm1 hm2
          linarith [(abs_lt.mp this).2]
        have hx1_upper : x (N₀ + (k + 1)) ≤ B + 1 / 4 := by
          have htel1 := telescope_rec hx_rec (hm2.trans (Nat.le_succ _))
          have hsum_neg1 : ∑ j ∈ Finset.Ico m (N₀ + (k + 1)), γ j * G (x j) ≤ 0 := by
            rw [← Nat.add_assoc, Finset.sum_Ico_succ_top hm2]
            have hGk : G (x (N₀ + k)) < 0 := by
              by_contra! h; have := hG_attr (x (N₀ + k)) (by linarith); nlinarith
            linarith [mul_nonpos_of_nonneg_of_nonpos hγ_k.le hGk.le]
          have hSd := hS_diff hm1 (hm2.trans (Nat.le_succ _))
          change x (N₀ + k).succ = x m + ∑ j ∈ Finset.Ico m (N₀ + (k + 1)), γ j * G (x j) +
            (S (N₀ + k).succ - S m) at htel1
          change x (N₀ + k).succ ≤ B + 1 / 4
          linarith [(abs_lt.mp hSd).2]
        refine ⟨abs_le.mpr ⟨by linarith, hx1_upper⟩, ?_, ?_⟩
        · intro h1'
          refine ⟨m, hm1, hm2.trans (Nat.le_succ _), hm3, fun j hj1 hj2 ↦ ?_⟩
          by_cases hjk : j < N₀ + k
          · exact hm4 j hj1 hjk
          · have : j = N₀ + k := by omega
            subst this; exact h1
        · intro hneg'; linarith
      · by_cases h2 : x (N₀ + k) ≤ -1
        · obtain ⟨hlow, hhigh⟩ := step_shrink_le_neg_one hG_attr hG_bdd hγ_k hγK_k h2
          have hx_upper : x (N₀ + (k + 1)) < 1 / 4 := by
            linarith [(abs_lt.mp hε_step).2]
          obtain ⟨m, hm1, hm2, hm3, hm4⟩ := hneg_ex h2
          have hsum_pos : 0 ≤ ∑ j ∈ Finset.Ico m (N₀ + k), γ j * G (x j) := by
            refine Finset.sum_nonneg fun j hj ↦ ?_
            rw [Finset.mem_Ico] at hj
            have hxj2 : x j ≤ -1 := hm4 j hj.1 hj.2
            have hGj : 0 < G (x j) := by
              by_contra! h; have := hG_attr (x j) (by linarith); nlinarith
            exact mul_nonneg (hγ_pos j).le hGj.le
          have hx1_lower : -(B + 1 / 4) ≤ x (N₀ + (k + 1)) := by
            have htel1 := telescope_rec hx_rec (hm2.trans (Nat.le_succ _))
            have hsum_pos1 : 0 ≤ ∑ j ∈ Finset.Ico m (N₀ + (k + 1)), γ j * G (x j) := by
              rw [← Nat.add_assoc, Finset.sum_Ico_succ_top hm2]
              have hGk : 0 < G (x (N₀ + k)) := by
                by_contra! h; have := hG_attr (x (N₀ + k)) (by linarith); nlinarith
              linarith [mul_nonneg hγ_k.le hGk.le]
            have hSd := hS_diff hm1 (hm2.trans (Nat.le_succ _))
            change x (N₀ + k).succ = x m + ∑ j ∈ Finset.Ico m (N₀ + (k + 1)), γ j * G (x j) +
              (S (N₀ + k).succ - S m) at htel1
            change -(B + 1 / 4) ≤ x (N₀ + k).succ
            linarith [(abs_lt.mp hSd).1]
          refine ⟨abs_le.mpr ⟨hx1_lower, by linarith⟩, fun h1' ↦ by linarith, ?_⟩
          intro hneg'
          refine ⟨m, hm1, hm2.trans (Nat.le_succ _), hm3, fun j hj1 hj2 ↦ ?_⟩
          by_cases hjk : j < N₀ + k
          · exact hm4 j hj1 hjk
          · have : j = N₀ + k := by omega
            subst this; exact h2
        · push Not at h1 h2
          have habs_lt1 : |x (N₀ + k)| < 1 := abs_lt.mpr ⟨h2, h1⟩
          have hG_step : |γ (N₀ + k) * G (x (N₀ + k))| ≤ 1 := by
            rw [abs_mul, abs_of_pos hγ_k]
            calc γ (N₀ + k) * |G (x (N₀ + k))|
                ≤ γ (N₀ + k) * (K * (1 + |x (N₀ + k)|)) :=
                  mul_le_mul_of_nonneg_left (hG_bdd _) hγ_k.le
              _ ≤ γ (N₀ + k) * (K * 2) := by gcongr; linarith
              _ = 2 * (γ (N₀ + k) * K) := by ring
              _ ≤ 2 * (1 / 2) := by gcongr
              _ = 1 := by ring
          have hx1_abs : |x (N₀ + (k + 1))| ≤ 9 / 4 := by
            rw [hrec]
            calc |x (N₀ + k) + γ (N₀ + k) * G (x (N₀ + k)) + γ (N₀ + k) * ε (N₀ + k + 1)|
                ≤ |x (N₀ + k)| + |γ (N₀ + k) * G (x (N₀ + k))| +
                    |γ (N₀ + k) * ε (N₀ + k + 1)| := by
                  linarith [abs_add_le (x (N₀ + k) + γ (N₀ + k) * G (x (N₀ + k)))
                    (γ (N₀ + k) * ε (N₀ + k + 1)),
                    abs_add_le (x (N₀ + k)) (γ (N₀ + k) * G (x (N₀ + k)))]
              _ ≤ 1 + 1 + 1 / 4 := by linarith
              _ = 9 / 4 := by norm_num
          have hx1_leB : |x (N₀ + (k + 1))| ≤ B := by linarith
          refine ⟨by linarith,
            fun _ ↦ ⟨N₀ + (k + 1), Nat.le_add_right _ _, le_rfl, (abs_le.mp hx1_leB).2,
              fun _ h1' h2' ↦ by omega⟩,
            fun _ ↦ ⟨N₀ + (k + 1), Nat.le_add_right _ _, le_rfl, (abs_le.mp hx1_leB).1,
              fun _ h1' h2' ↦ by omega⟩⟩
  let M0 := ∑ i ∈ Finset.range (N₀ + 1), |x i|
  refine ⟨M0 + B + 1, by positivity, fun n ↦ ?_⟩
  by_cases hn : n ≤ N₀
  · have hmem : n ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
    have hle : |x n| ≤ M0 :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (x i)) hmem
    linarith
  · push Not at hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn.le
    have hM0 : 0 ≤ M0 := Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)
    linarith [(hinv k).1]

private lemma duflo_centered_tendsto_zero {G : ℝ → ℝ} {γ ε x : ℕ → ℝ} {K : ℝ}
    (hG_cont : Continuous G)
    (hG_attr : ∀ y : ℝ, y ≠ 0 → G y * y < 0)
    (hG_bdd : ∀ y : ℝ, |G y| ≤ K * (1 + |y|))
    (hK : 0 < K) (hγ_pos : ∀ n, 0 < γ n) (hγ_zero : Tendsto γ atTop (𝓝 0))
    (hγ_div : ¬ Summable γ)
    (hε_conv : ∃ L : ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, γ n * ε (n + 1)) atTop (𝓝 L))
    (hx_rec : ∀ n, x (n + 1) = x n + γ n * (G (x n) + ε (n + 1))) :
    Tendsto x atTop (𝓝 0) := by
  obtain ⟨M, hM_pos, hM_bdd⟩ :=
    duflo_centered_bdd hG_attr hG_bdd hK hγ_pos hγ_zero hε_conv hx_rec
  let S : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.range N, γ n * ε (n + 1)
  obtain ⟨L, hSL⟩ := hε_conv
  have hSL_cauchy := hSL.cauchySeq
  rw [Metric.cauchySeq_iff] at hSL_cauchy
  rw [Metric.tendsto_nhds]
  intro η hη
  let r := min (η / 2) (M / 2)
  have hr_pos : 0 < r := lt_min (by linarith) (by linarith)
  have hr_lt : r < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  -- Positive drift gap `δ > 0` on `r / 2 ≤ |y| ≤ M`.
  have hcomp_pos : IsCompact (Icc (r / 2) M) := isCompact_Icc
  have hne_pos : (Icc (r / 2) M).Nonempty :=
    ⟨M, ⟨by linarith [min_le_right (η / 2) (M / 2)], le_rfl⟩⟩
  obtain ⟨y₁, hy₁, hy₁_min⟩ :=
    hcomp_pos.exists_isMinOn hne_pos (continuous_neg.comp hG_cont).continuousOn
  have hδ₁_pos : 0 < -G y₁ := by
    have hy₁_pos : 0 < y₁ := by linarith [hy₁.1]
    have := hG_attr y₁ hy₁_pos.ne'
    nlinarith
  have hcomp_neg : IsCompact (Icc (-M) (-(r / 2))) := isCompact_Icc
  have hne_neg : (Icc (-M) (-(r / 2))).Nonempty :=
    ⟨-M, ⟨le_rfl, by linarith [min_le_right (η / 2) (M / 2)]⟩⟩
  obtain ⟨y₂, hy₂, hy₂_min⟩ := hcomp_neg.exists_isMinOn hne_neg hG_cont.continuousOn
  have hδ₂_pos : 0 < G y₂ := by
    have hy₂_neg : y₂ < 0 := by linarith [hy₂.2]
    have := hG_attr y₂ hy₂_neg.ne
    nlinarith
  let δ := min (-G y₁) (G y₂)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  have hG_pos_gap : ∀ y, r / 2 ≤ y → y ≤ M → G y ≤ -δ := by
    intro y hy_lo hy_hi
    have := hy₁_min ⟨hy_lo, hy_hi⟩
    have h1 : δ ≤ -G y₁ := min_le_left _ _
    dsimp at this
    linarith
  have hG_neg_gap : ∀ y, -M ≤ y → y ≤ -(r / 2) → δ ≤ G y := by
    intro y hy_lo hy_hi
    have := hy₂_min ⟨hy_lo, hy_hi⟩
    have h2 : δ ≤ G y₂ := min_le_right _ _
    dsimp at this
    linarith
  obtain ⟨N₁, hN₁⟩ := hSL_cauchy (r / 8) (by linarith)
  have hS_diff : ∀ {m n : ℕ}, N₁ ≤ m → m ≤ n → |S n - S m| < r / 8 := by
    intro m n hm hmn
    simpa [S, Real.dist_eq] using hN₁ n (hm.trans hmn) m hm
  let KM := K * (1 + M)
  have hKM_pos : 0 < KM := by positivity
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hγ_zero.eventually (gt_mem_nhds (show (0 : ℝ) < r / (8 * KM) by positivity)))
  let N₀ := max N₁ N₂
  have hγ_step : ∀ {n : ℕ}, N₀ ≤ n → γ n * |G (x n)| < r / 8 := by
    intro n hn
    have hlt := hN₂ n ((le_max_right _ _).trans hn)
    have hGb : |G (x n)| ≤ KM :=
      (hG_bdd (x n)).trans (mul_le_mul_of_nonneg_left (by linarith [hM_bdd n]) hK.le)
    calc γ n * |G (x n)| ≤ γ n * KM := mul_le_mul_of_nonneg_left hGb (hγ_pos n).le
      _ < (r / (8 * KM)) * KM := mul_lt_mul_of_pos_right hlt hKM_pos
      _ = r / 8 := by field_simp [hKM_pos.ne']
  -- Step 2a: `|x n|` cannot stay `≥ r / 2` forever from `N₀` onward.
  have hexists_small : ∃ n₀ ≥ N₀, |x n₀| < r / 2 := by
    by_contra! hall
    -- Since each step moves by `< r / 4`, `x n` keeps constant sign for all `n ≥ N₀`.
    have hstep_small : ∀ n ≥ N₀, |x (n + 1) - x n| < r / 4 := by
      intro n hn
      have hε_s : |γ n * ε (n + 1)| < r / 8 := by
        have heq : S (n + 1) - S n = γ n * ε (n + 1) := by simp [S, Finset.sum_range_succ]
        rw [← heq]
        exact hS_diff ((le_max_left _ _).trans hn) (Nat.le_succ n)
      rw [hx_rec, add_sub_cancel_left]
      calc |γ n * (G (x n) + ε (n + 1))|
          ≤ |γ n * G (x n)| + |γ n * ε (n + 1)| := by
            rw [mul_add]; exact abs_add_le _ _
        _ = γ n * |G (x n)| + |γ n * ε (n + 1)| := by rw [abs_mul, abs_of_pos (hγ_pos n)]
        _ < r / 8 + r / 8 := add_lt_add (hγ_step hn) hε_s
        _ = r / 4 := by ring
    rcases le_or_gt (r / 2) (x N₀) with hpos0 | hneg0
    · have hall_pos : ∀ n ≥ N₀, r / 2 ≤ x n := by
        intro n hn
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        induction k with
        | zero => simpa using hpos0
        | succ k ih =>
          have hxk := ih (Nat.le_add_right N₀ k)
          have hdiff := (abs_lt.mp (hstep_small (N₀ + k) (Nat.le_add_right N₀ k))).1
          have hge := hall (N₀ + (k + 1)) (Nat.le_add_right N₀ (k + 1))
          rw [← Nat.add_assoc] at hge ⊢
          rcases le_abs.mp hge with h1 | h2
          · exact h1
          · linarith
      have htel_all : ∀ k : ℕ,
          x (N₀ + k) ≤ x N₀ - δ * (∑ j ∈ Finset.Ico N₀ (N₀ + k), γ j) + r / 8 := by
        intro k
        have htel := telescope_rec hx_rec (Nat.le_add_right N₀ k)
        have hsum_le : ∑ j ∈ Finset.Ico N₀ (N₀ + k), γ j * G (x j) ≤
            -δ * ∑ j ∈ Finset.Ico N₀ (N₀ + k), γ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_Ico] at hj
          have hGj := hG_pos_gap (x j) (hall_pos j hj.1) (abs_le.mp (hM_bdd j)).2
          calc γ j * G (x j) ≤ γ j * (-δ) := mul_le_mul_of_nonneg_left hGj (hγ_pos j).le
            _ = -δ * γ j := by ring
        have hSd := hS_diff ((le_max_left _ _).trans le_rfl) (Nat.le_add_right N₀ k)
        linarith [(abs_lt.mp hSd).2]
      have hsum_unbdd : ∀ B : ℝ, ∃ k : ℕ, B < ∑ j ∈ Finset.Ico N₀ (N₀ + k), γ j := by
        intro B
        have hnot_bdd : ¬ BddAbove (Set.range fun n ↦ ∑ j ∈ Finset.range n, γ j) := by
          intro hb
          exact hγ_div ((summable_iff_not_tendsto_nat_atTop_of_nonneg (fun n ↦ (hγ_pos n).le)).mpr
            fun htop ↦ not_tendsto_atTop_of_tendsto_nhds
              (tendsto_atTop_isLUB (monotone_nat_of_le_succ fun n ↦ by
                rw [Finset.sum_range_succ]; linarith [hγ_pos n]) (isLUB_ciSup hb)) htop)
        rw [not_bddAbove_iff] at hnot_bdd
        obtain ⟨_, ⟨n, rfl⟩, hgt⟩ := hnot_bdd (B + ∑ j ∈ Finset.range N₀, γ j)
        refine ⟨n, ?_⟩
        have hsplit : ∑ j ∈ Finset.range (N₀ + n), γ j =
            (∑ j ∈ Finset.range N₀, γ j) + ∑ j ∈ Finset.Ico N₀ (N₀ + n), γ j :=
          (Finset.sum_range_add_sum_Ico γ (Nat.le_add_right N₀ n)).symm
        have hmono : ∑ j ∈ Finset.range n, γ j ≤ ∑ j ∈ Finset.range (N₀ + n), γ j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_left n N₀))
            fun j _ _ ↦ (hγ_pos j).le
        linarith
      obtain ⟨k, hk⟩ := hsum_unbdd ((x N₀ + M + r / 8) / δ)
      have h1 := htel_all k
      have h2 := (abs_le.mp (hM_bdd (N₀ + k))).1
      have h3 := (div_lt_iff₀ hδ_pos).mp hk
      linarith
    · have hneg0' : x N₀ ≤ -(r / 2) := by
        rcases le_abs.mp (hall N₀ le_rfl) with h1 | h2 <;> linarith
      have hall_neg : ∀ n ≥ N₀, x n ≤ -(r / 2) := by
        intro n hn
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        induction k with
        | zero => simpa using hneg0'
        | succ k ih =>
          have hxk := ih (Nat.le_add_right N₀ k)
          have hdiff := (abs_lt.mp (hstep_small (N₀ + k) (Nat.le_add_right N₀ k))).2
          have hge := hall (N₀ + (k + 1)) (Nat.le_add_right N₀ (k + 1))
          rw [← Nat.add_assoc] at hge ⊢
          rcases le_abs.mp hge with h1 | h2
          · linarith
          · linarith
      have htel_all : ∀ k : ℕ,
          x N₀ + δ * (∑ j ∈ Finset.Ico N₀ (N₀ + k), γ j) - r / 8 ≤ x (N₀ + k) := by
        intro k
        have htel := telescope_rec hx_rec (Nat.le_add_right N₀ k)
        have hsum_ge : δ * ∑ j ∈ Finset.Ico N₀ (N₀ + k), γ j ≤
            ∑ j ∈ Finset.Ico N₀ (N₀ + k), γ j * G (x j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_Ico] at hj
          have hGj := hG_neg_gap (x j) (abs_le.mp (hM_bdd j)).1 (hall_neg j hj.1)
          calc δ * γ j = γ j * δ := mul_comm _ _
            _ ≤ γ j * G (x j) := mul_le_mul_of_nonneg_left hGj (hγ_pos j).le
        have hSd := hS_diff ((le_max_left _ _).trans le_rfl) (Nat.le_add_right N₀ k)
        linarith [(abs_lt.mp hSd).1]
      have hsum_unbdd : ∀ B : ℝ, ∃ k : ℕ, B < ∑ j ∈ Finset.Ico N₀ (N₀ + k), γ j := by
        intro B
        have hnot_bdd : ¬ BddAbove (Set.range fun n ↦ ∑ j ∈ Finset.range n, γ j) := by
          intro hb
          exact hγ_div ((summable_iff_not_tendsto_nat_atTop_of_nonneg (fun n ↦ (hγ_pos n).le)).mpr
            fun htop ↦ not_tendsto_atTop_of_tendsto_nhds
              (tendsto_atTop_isLUB (monotone_nat_of_le_succ fun n ↦ by
                rw [Finset.sum_range_succ]; linarith [hγ_pos n]) (isLUB_ciSup hb)) htop)
        rw [not_bddAbove_iff] at hnot_bdd
        obtain ⟨_, ⟨n, rfl⟩, hgt⟩ := hnot_bdd (B + ∑ j ∈ Finset.range N₀, γ j)
        refine ⟨n, ?_⟩
        have hsplit : ∑ j ∈ Finset.range (N₀ + n), γ j =
            (∑ j ∈ Finset.range N₀, γ j) + ∑ j ∈ Finset.Ico N₀ (N₀ + n), γ j :=
          (Finset.sum_range_add_sum_Ico γ (Nat.le_add_right N₀ n)).symm
        have hmono : ∑ j ∈ Finset.range n, γ j ≤ ∑ j ∈ Finset.range (N₀ + n), γ j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_left n N₀))
            fun j _ _ ↦ (hγ_pos j).le
        linarith
      obtain ⟨k, hk⟩ := hsum_unbdd ((M - x N₀ + r / 8) / δ)
      have h1 := htel_all k
      have h2 := (abs_le.mp (hM_bdd (N₀ + k))).2
      have h3 := (div_lt_iff₀ hδ_pos).mp hk
      linarith
  -- Step 2b: Once `|x n₀| < r / 2`, `|x n| < r < η` for all `n ≥ n₀`.
  obtain ⟨n₀, hn₀N₀, hxn₀⟩ := hexists_small
  have hstay : ∀ k : ℕ,
      |x (n₀ + k)| < r ∧
      (r / 2 ≤ x (n₀ + k) → ∃ m, n₀ ≤ m ∧ m ≤ n₀ + k ∧ x m < 3 * r / 4 ∧
        ∀ j, m ≤ j → j < n₀ + k → r / 2 ≤ x j) ∧
      (x (n₀ + k) ≤ -(r / 2) → ∃ m, n₀ ≤ m ∧ m ≤ n₀ + k ∧ -(3 * r / 4) < x m ∧
        ∀ j, m ≤ j → j < n₀ + k → x j ≤ -(r / 2)) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero]
      refine ⟨by linarith,
        fun _ ↦ ⟨n₀, le_rfl, le_rfl, by linarith [(abs_lt.mp hxn₀).2], fun _ h1 h2 ↦ by omega⟩,
        fun _ ↦ ⟨n₀, le_rfl, le_rfl, by linarith [(abs_lt.mp hxn₀).1], fun _ h1 h2 ↦ by omega⟩⟩
    | succ k ih =>
      obtain ⟨hsmall, hpos_ex, hneg_ex⟩ := ih
      have hn0k : N₀ ≤ n₀ + k := hn₀N₀.trans (Nat.le_add_right _ _)
      have hε_step : |γ (n₀ + k) * ε (n₀ + k + 1)| < r / 8 := by
        have heq : S (n₀ + k + 1) - S (n₀ + k) = γ (n₀ + k) * ε (n₀ + k + 1) := by
          simp [S, Finset.sum_range_succ]
        rw [← heq]
        exact hS_diff ((le_max_left _ _).trans hn0k) (Nat.le_succ _)
      have hstep_k : |x (n₀ + (k + 1)) - x (n₀ + k)| < r / 4 := by
        rw [← Nat.add_assoc, hx_rec, add_sub_cancel_left, mul_add]
        calc |γ (n₀ + k) * G (x (n₀ + k)) + γ (n₀ + k) * ε (n₀ + k + 1)|
            ≤ |γ (n₀ + k) * G (x (n₀ + k))| + |γ (n₀ + k) * ε (n₀ + k + 1)| := abs_add_le _ _
          _ = γ (n₀ + k) * |G (x (n₀ + k))| + |γ (n₀ + k) * ε (n₀ + k + 1)| := by
              rw [abs_mul, abs_of_pos (hγ_pos _)]
          _ < r / 8 + r / 8 := add_lt_add (hγ_step hn0k) hε_step
          _ = r / 4 := by ring
      by_cases h1 : r / 2 ≤ x (n₀ + k)
      · obtain ⟨m, hm1, hm2, hm3, hm4⟩ := hpos_ex h1
        have htel1 := telescope_rec hx_rec (hm2.trans (Nat.le_succ _))
        have hsum_nonpos : ∑ j ∈ Finset.Ico m (n₀ + (k + 1)), γ j * G (x j) ≤ 0 := by
          rw [← Nat.add_assoc, Finset.sum_Ico_succ_top hm2]
          have hGk := hG_pos_gap (x (n₀ + k)) h1 (abs_le.mp (hM_bdd _)).2
          have hprev : ∑ j ∈ Finset.Ico m (n₀ + k), γ j * G (x j) ≤ 0 := by
            refine Finset.sum_nonpos fun j hj ↦ ?_
            rw [Finset.mem_Ico] at hj
            have hGj := hG_pos_gap (x j) (hm4 j hj.1 hj.2) (abs_le.mp (hM_bdd j)).2
            exact mul_nonpos_of_nonneg_of_nonpos (hγ_pos j).le (by linarith)
          have hGk_nonpos : G (x (n₀ + k)) ≤ 0 := by linarith
          linarith [mul_nonpos_of_nonneg_of_nonpos (hγ_pos (n₀ + k)).le hGk_nonpos]
        have hSd := hS_diff ((le_max_left _ _).trans (hn₀N₀.trans hm1))
          (hm2.trans (Nat.le_succ _))
        change x (n₀ + k).succ = x m + ∑ j ∈ Finset.Ico m (n₀ + (k + 1)), γ j * G (x j) +
          (S (n₀ + k).succ - S m) at htel1
        have hx1_lt : x (n₀ + (k + 1)) < 7 * r / 8 := by
          change x (n₀ + k).succ < 7 * r / 8
          linarith [(abs_lt.mp hSd).2]
        have hx1_gt : r / 4 < x (n₀ + (k + 1)) := by
          linarith [(abs_lt.mp hstep_k).1]
        refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, ?_, fun hneg' ↦ by linarith⟩
        intro _
        refine ⟨m, hm1, hm2.trans (Nat.le_succ _), hm3, fun j hj1 hj2 ↦ ?_⟩
        by_cases hjk : j < n₀ + k
        · exact hm4 j hj1 hjk
        · have : j = n₀ + k := by omega
          subst this; exact h1
      · by_cases h2 : x (n₀ + k) ≤ -(r / 2)
        · obtain ⟨m, hm1, hm2, hm3, hm4⟩ := hneg_ex h2
          have htel1 := telescope_rec hx_rec (hm2.trans (Nat.le_succ _))
          have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.Ico m (n₀ + (k + 1)), γ j * G (x j) := by
            rw [← Nat.add_assoc, Finset.sum_Ico_succ_top hm2]
            have hGk := hG_neg_gap (x (n₀ + k)) (abs_le.mp (hM_bdd _)).1 h2
            have hprev : 0 ≤ ∑ j ∈ Finset.Ico m (n₀ + k), γ j * G (x j) := by
              refine Finset.sum_nonneg fun j hj ↦ ?_
              rw [Finset.mem_Ico] at hj
              have hGj := hG_neg_gap (x j) (abs_le.mp (hM_bdd j)).1 (hm4 j hj.1 hj.2)
              exact mul_nonneg (hγ_pos j).le (by linarith)
            have hGk_nonneg : 0 ≤ G (x (n₀ + k)) := by linarith
            linarith [mul_nonneg (hγ_pos (n₀ + k)).le hGk_nonneg]
          have hSd := hS_diff ((le_max_left _ _).trans (hn₀N₀.trans hm1))
            (hm2.trans (Nat.le_succ _))
          change x (n₀ + k).succ = x m + ∑ j ∈ Finset.Ico m (n₀ + (k + 1)), γ j * G (x j) +
            (S (n₀ + k).succ - S m) at htel1
          have hx1_gt : -(7 * r / 8) < x (n₀ + (k + 1)) := by
            change -(7 * r / 8) < x (n₀ + k).succ
            linarith [(abs_lt.mp hSd).1]
          have hx1_lt : x (n₀ + (k + 1)) < -(r / 4) := by
            linarith [(abs_lt.mp hstep_k).2]
          refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, fun hpos' ↦ by linarith, ?_⟩
          intro _
          refine ⟨m, hm1, hm2.trans (Nat.le_succ _), hm3, fun j hj1 hj2 ↦ ?_⟩
          by_cases hjk : j < n₀ + k
          · exact hm4 j hj1 hjk
          · have : j = n₀ + k := by omega
            subst this; exact h2
        · push Not at h1 h2
          have hx1_abs : |x (n₀ + (k + 1))| < 3 * r / 4 := by
            have habs_k : |x (n₀ + k)| < r / 2 := abs_lt.mpr ⟨h2, h1⟩
            have htri : |x (n₀ + (k + 1))| ≤ |x (n₀ + k)| + |x (n₀ + (k + 1)) - x (n₀ + k)| := by
              simpa using abs_add_le (x (n₀ + k)) (x (n₀ + (k + 1)) - x (n₀ + k))
            linarith
          refine ⟨by linarith,
            fun _ ↦ ⟨n₀ + (k + 1), Nat.le_add_right _ _, le_rfl, (abs_lt.mp hx1_abs).2,
              fun _ h1' h2' ↦ by omega⟩,
            fun _ ↦ ⟨n₀ + (k + 1), Nat.le_add_right _ _, le_rfl, (abs_lt.mp hx1_abs).1,
              fun _ h1' h2' ↦ by omega⟩⟩
  refine eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Real.dist_eq, sub_zero]
  exact (hstay k).1.trans hr_lt

/-- **Proposition 1.2.3 of Duflo (2013)**: if `F : ℝ → ℝ` is
continuous with root `F xStar = α`, strict attractor condition `(F x - α)(x - xStar) < 0` for
`x ≠ xStar`, linear growth `|F x| ≤ K (1 + |x|)`, step sizes `γ n > 0` with `γ n → 0` and
`∑ γ n = ∞`, and convergent noise series `∑ γ n * ε (n + 1)`, then
`x (n + 1) = x n + γ n * (F (x n) - α + ε (n + 1))` converges to `xStar`. -/
theorem duflo_prop_1_2_3_real {F : ℝ → ℝ} {α xStar K : ℝ} {γ ε x : ℕ → ℝ}
    (hF_cont : Continuous F)
    (hF_attr : ∀ y : ℝ, y ≠ xStar → (F y - α) * (y - xStar) < 0)
    (hF_bdd : ∀ y : ℝ, |F y| ≤ K * (1 + |y|))
    (hK : 0 < K)
    (hγ_pos : ∀ n, 0 < γ n)
    (hγ_zero : Tendsto γ atTop (𝓝 0))
    (hγ_div : ¬ Summable γ)
    (hε_conv : ∃ L : ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, γ n * ε (n + 1)) atTop (𝓝 L))
    (hx_rec : ∀ n, x (n + 1) = x n + γ n * (F (x n) - α + ε (n + 1))) :
    Tendsto x atTop (𝓝 xStar) := by
  let G : ℝ → ℝ := fun z ↦ F (z + xStar) - α
  let y : ℕ → ℝ := fun n ↦ x n - xStar
  let K' := K * (1 + |xStar|) + |α|
  have hK' : 0 < K' := by positivity
  have hG_cont : Continuous G :=
    (hF_cont.comp (continuous_id.add continuous_const)).sub continuous_const
  have hG_attr : ∀ z : ℝ, z ≠ 0 → G z * z < 0 := by
    intro z hz
    have hne : z + xStar ≠ xStar := by intro h; exact hz (by linarith)
    simpa [G] using hF_attr (z + xStar) hne
  have hG_bdd : ∀ z : ℝ, |G z| ≤ K' * (1 + |z|) := by
    intro z
    have habs_add : |z + xStar| ≤ |z| + |xStar| := abs_add_le z xStar
    have hexp : (K * (1 + |xStar|) + |α|) * (1 + |z|) =
        K * (1 + |z| + |xStar|) + |α| + K * |xStar| * |z| + |α| * |z| := by ring
    have hnonneg : 0 ≤ K * |xStar| * |z| + |α| * |z| := by positivity
    calc |F (z + xStar) - α| ≤ |F (z + xStar)| + |α| := abs_sub _ _
      _ ≤ K * (1 + |z + xStar|) + |α| := add_le_add_left (hF_bdd _) _
      _ ≤ K * (1 + |z| + |xStar|) + |α| := by
        linarith [mul_le_mul_of_nonneg_left habs_add hK.le]
      _ ≤ (K * (1 + |xStar|) + |α|) * (1 + |z|) := by linarith
  have hy_rec : ∀ n, y (n + 1) = y n + γ n * (G (y n) + ε (n + 1)) := by
    intro n
    dsimp [y, G]
    rw [sub_add_cancel, hx_rec n]
    ring
  have hy0 :=
    duflo_centered_tendsto_zero hG_cont hG_attr hG_bdd hK' hγ_pos hγ_zero hγ_div hε_conv hy_rec
  have hadd : Tendsto (fun n ↦ y n + xStar) atTop (𝓝 (0 + xStar)) := hy0.add_const xStar
  simpa [y] using hadd

/-! ### Unique Fixed-Point Attractor Lemmas and Sufficient Criteria -/

private lemma continuous_driftPoly (k : ℕ) (p : ℝ) (f : ℝ → ℝ) :
    Continuous (driftPoly k p f) := by
  have heq : driftPoly k p f =
      fun x ↦ (Polynomial.bernsteinOperator k (fun y ↦ 2 * reinforcementProb p f y - 1)).eval
        ((1 + x) / 2) := funext (driftPoly_eq_bernsteinOperator k p f)
  rw [heq]; fun_prop

private lemma continuous_driftDiff (k : ℕ) (p : ℝ) (f : ℝ → ℝ) :
    Continuous (driftDiff k p f) := by
  rw [show driftDiff k p f = fun x ↦ driftPoly k p f x - x from funext (driftDiff_def k p f)]
  exact (continuous_driftPoly k p f).sub continuous_id

/-- **Lemma 5.3**: if `H = driftPoly k p f` has a unique
fixed point `xStar` in `[-1, 1]`, then `xStar ∈ (-1, 1)` and `h(x)(x - xStar) < 0` for all
`x ∈ [-1, 1] \ {xStar}`. -/
theorem driftDiff_attractor_of_unique_fixedPoint {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    {xStar : ℝ} (hxStar_mem : xStar ∈ Icc (-1 : ℝ) 1)
    (hxStar_uniq : ∀ x ∈ Icc (-1 : ℝ) 1, driftPoly k p f x = x ↔ x = xStar) :
    xStar ∈ Ioo (-1 : ℝ) 1 ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, x ≠ xStar → driftDiff k p f x * (x - xStar) < 0 := by
  have hh_cont := continuous_driftDiff k p f
  have hh_neg1 : 0 < driftDiff k p f (-1) := by
    rw [driftDiff_def, driftPoly_neg_one k]
    have hg0 := reinforcementProb_pos hp0 hp1 (hf 0 ⟨le_rfl, zero_le_one⟩).1
      (hf 0 ⟨le_rfl, zero_le_one⟩).2
    linarith
  have hh_one : driftDiff k p f 1 < 0 := by
    rw [driftDiff_def, driftPoly_one hk]
    have hg1 := reinforcementProb_lt_one hp0 hp1 (hf 1 ⟨zero_le_one, le_rfl⟩).1
      (hf 1 ⟨zero_le_one, le_rfl⟩).2
    linarith
  have hxStar_fix : driftPoly k p f xStar = xStar := (hxStar_uniq xStar hxStar_mem).mpr rfl
  have hxStar_ne_neg1 : xStar ≠ -1 := by
    intro h; subst h; simp only [driftDiff_def] at hh_neg1; linarith
  have hxStar_ne_one : xStar ≠ 1 := by
    intro h; subst h; simp only [driftDiff_def] at hh_one; linarith
  have hxStar_ioo : xStar ∈ Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hxStar_mem.1 hxStar_ne_neg1.symm, lt_of_le_of_ne hxStar_mem.2 hxStar_ne_one⟩
  refine ⟨hxStar_ioo, fun x hx hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hh_pos : 0 < driftDiff k p f x := by
      by_contra! hle
      have h0 : (0 : ℝ) ∈ Icc (driftDiff k p f x) (driftDiff k p f (-1)) := ⟨hle, hh_neg1.le⟩
      obtain ⟨c, hc_mem, hc_eq⟩ :=
        intermediate_value_Icc' hx.1 hh_cont.continuousOn h0
      have hc_fix : driftPoly k p f c = c := by simp [driftDiff_def] at hc_eq; linarith
      have hc_eq_star := (hxStar_uniq c ⟨hc_mem.1, hc_mem.2.trans hx.2⟩).mp hc_fix
      linarith [hc_mem.2]
    nlinarith
  · have hh_neg : driftDiff k p f x < 0 := by
      by_contra! hge
      have h0 : (0 : ℝ) ∈ Icc (driftDiff k p f 1) (driftDiff k p f x) := ⟨hh_one.le, hge⟩
      obtain ⟨c, hc_mem, hc_eq⟩ :=
        intermediate_value_Icc' hx.2 hh_cont.continuousOn h0
      have hc_fix : driftPoly k p f c = c := by simp [driftDiff_def] at hc_eq; linarith
      have hc_eq_star := (hxStar_uniq c ⟨hx.1.trans hc_mem.1, hc_mem.2⟩).mp hc_fix
      linarith [hc_mem.1]
    nlinarith

/-- **Lemma 5.6**: if `g = reinforcementProb p f`
is continuous and has a unique fixed point `xStar ∈ [0, 1]`, then `xStar ∈ (0, 1)` and
`\hat{h}(y)(y - (2 xStar - 1)) < 0` for all `y ∈ [-1, 1] \ {2 xStar - 1}`. -/
theorem limitDrift_attractor_of_unique_fixedPoint {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 1))
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    {xStar : ℝ} (hxStar_mem : xStar ∈ Icc (0 : ℝ) 1)
    (hxStar_uniq : ∀ x ∈ Icc (0 : ℝ) 1, reinforcementProb p f x = x ↔ x = xStar) :
    xStar ∈ Ioo (0 : ℝ) 1 ∧ (2 * xStar - 1) ∈ Ioo (-1 : ℝ) 1 ∧
      ∀ y ∈ Icc (-1 : ℝ) 1, y ≠ 2 * xStar - 1 →
        limitDrift p f y * (y - (2 * xStar - 1)) < 0 := by
  have hg_sub_cont : ContinuousOn (fun z ↦ reinforcementProb p f z - z) (Icc 0 1) := by
    rw [show (fun z ↦ reinforcementProb p f z - z) =
        fun z ↦ (2 * p - 1) * f z + (1 - p) - z from
      funext fun z ↦ by rw [reinforcementProb_apply]]
    fun_prop
  have hg0 := reinforcementProb_pos hp0 hp1 (hf 0 ⟨le_rfl, zero_le_one⟩).1
    (hf 0 ⟨le_rfl, zero_le_one⟩).2
  have hg1 := reinforcementProb_lt_one hp0 hp1 (hf 1 ⟨zero_le_one, le_rfl⟩).1
    (hf 1 ⟨zero_le_one, le_rfl⟩).2
  have hxStar_fix : reinforcementProb p f xStar = xStar := (hxStar_uniq xStar hxStar_mem).mpr rfl
  have hxStar_ioo : xStar ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hxStar_mem.1 (by intro h; subst h; linarith),
     lt_of_le_of_ne hxStar_mem.2 (by intro h; subst h; linarith)⟩
  have hg_attr : ∀ x ∈ Icc (0 : ℝ) 1, x ≠ xStar →
      (reinforcementProb p f x - x) * (x - xStar) < 0 := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hgt_g : x < reinforcementProb p f x := by
        by_contra! hle
        have h0 : (0 : ℝ) ∈ Icc (reinforcementProb p f x - x)
            (reinforcementProb p f 0 - 0) := ⟨by linarith, by linarith⟩
        obtain ⟨c, hc_mem, hc_eq⟩ :=
          intermediate_value_Icc' (f := fun z ↦ reinforcementProb p f z - z)
            hx.1 (hg_sub_cont.mono (Icc_subset_Icc_right hx.2)) h0
        have hc_eq_star := (hxStar_uniq c ⟨hc_mem.1, hc_mem.2.trans hx.2⟩).mp (by linarith)
        linarith [hc_mem.2]
      nlinarith
    · have hlt_g : reinforcementProb p f x < x := by
        by_contra! hge
        have h0 : (0 : ℝ) ∈ Icc (reinforcementProb p f 1 - 1)
            (reinforcementProb p f x - x) := ⟨by linarith, by linarith⟩
        obtain ⟨c, hc_mem, hc_eq⟩ :=
          intermediate_value_Icc' (f := fun z ↦ reinforcementProb p f z - z)
            hx.2 (hg_sub_cont.mono (Icc_subset_Icc_left hx.1)) h0
        have hc_eq_star := (hxStar_uniq c ⟨hx.1.trans hc_mem.1, hc_mem.2⟩).mp (by linarith)
        linarith [hc_mem.1]
      nlinarith
  refine ⟨hxStar_ioo, ⟨by linarith [hxStar_ioo.1], by linarith [hxStar_ioo.2]⟩, fun y hy hne ↦ ?_⟩
  let x := (y + 1) / 2
  have hx_mem : x ∈ Icc (0 : ℝ) 1 := by
    dsimp [x]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hx_ne : x ≠ xStar := by intro h; exact hne (by dsimp [x] at h; linarith)
  have hid : limitDrift p f y * (y - (2 * xStar - 1)) =
      4 * ((reinforcementProb p f x - x) * (x - xStar)) := by
    rw [limitDrift_def, scaledReinforcement_def, show (1 + y) / 2 = (y + 1) / 2 by ring]
    change (2 * reinforcementProb p f x - 1 - y) * (y - (2 * xStar - 1)) =
      4 * ((reinforcementProb p f x - x) * (x - xStar))
    dsimp [x]
    ring
  rw [hid]
  linarith [hg_attr x hx_mem hx_ne]

/-- Condition `(B1)` of Theorem 4.1: a continuous strictly
decreasing map `H : [-1, 1] → [-1, 1]` with `H(-1) > -1` and `H(1) < 1` has a unique fixed
point in `[-1, 1]`. -/
theorem existsUnique_fixedPoint_driftPoly_of_strictAnti {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (hanti : StrictAntiOn (driftPoly k p f) (Icc (-1 : ℝ) 1)) :
    ∃ xStar ∈ Icc (-1 : ℝ) 1, ∀ x ∈ Icc (-1 : ℝ) 1, driftPoly k p f x = x ↔ x = xStar := by
  have hh_cont := continuous_driftDiff k p f
  have hh_neg1 : 0 < driftDiff k p f (-1) := by
    rw [driftDiff_def, driftPoly_neg_one k]
    linarith [reinforcementProb_pos hp0 hp1 (hf 0 ⟨le_rfl, zero_le_one⟩).1
      (hf 0 ⟨le_rfl, zero_le_one⟩).2]
  have hh_one : driftDiff k p f 1 < 0 := by
    rw [driftDiff_def, driftPoly_one hk]
    linarith [reinforcementProb_lt_one hp0 hp1 (hf 1 ⟨zero_le_one, le_rfl⟩).1
      (hf 1 ⟨zero_le_one, le_rfl⟩).2]
  obtain ⟨xStar, hxStar, hxStar_eq⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 1)
    hh_cont.continuousOn ⟨hh_one.le, hh_neg1.le⟩
  refine ⟨xStar, hxStar, fun x hx ↦ ⟨fun hfix ↦ ?_,
    fun heq ↦ by rw [heq]; simp [driftDiff_def] at hxStar_eq; linarith⟩⟩
  rcases lt_trichotomy x xStar with hlt | rfl | hgt
  · have := hanti hx hxStar hlt
    simp [driftDiff_def] at hxStar_eq; linarith
  · rfl
  · have := hanti hxStar hx hgt
    simp [driftDiff_def] at hxStar_eq; linarith

/-- Condition `(B2)` of Theorem 4.1: if `H` is strictly convex or
strictly concave on `[-1, 1]`, then `H` has a unique fixed point in `[-1, 1]`. -/
theorem existsUnique_fixedPoint_driftPoly_of_strictConvex_or_concave {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (hconv : StrictConvexOn ℝ (Icc (-1 : ℝ) 1) (driftPoly k p f) ∨
      StrictConcaveOn ℝ (Icc (-1 : ℝ) 1) (driftPoly k p f)) :
    ∃ xStar ∈ Icc (-1 : ℝ) 1, ∀ x ∈ Icc (-1 : ℝ) 1, driftPoly k p f x = x ↔ x = xStar := by
  have hh_cont := continuous_driftDiff k p f
  have hh_neg1 : 0 < driftDiff k p f (-1) := by
    rw [driftDiff_def, driftPoly_neg_one k]
    linarith [reinforcementProb_pos hp0 hp1 (hf 0 ⟨le_rfl, zero_le_one⟩).1
      (hf 0 ⟨le_rfl, zero_le_one⟩).2]
  have hh_one : driftDiff k p f 1 < 0 := by
    rw [driftDiff_def, driftPoly_one hk]
    linarith [reinforcementProb_lt_one hp0 hp1 (hf 1 ⟨zero_le_one, le_rfl⟩).1
      (hf 1 ⟨zero_le_one, le_rfl⟩).2]
  obtain ⟨xStar, hxStar, hxStar_eq⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 1)
    hh_cont.continuousOn ⟨hh_one.le, hh_neg1.le⟩
  have hxStar_fix : driftPoly k p f xStar = xStar := by
    simp [driftDiff_def] at hxStar_eq; linarith
  refine ⟨xStar, hxStar, fun x hx ↦ ⟨fun hfix ↦ ?_, fun heq ↦ heq ▸ hxStar_fix⟩⟩
  rcases lt_trichotomy x xStar with hlt | rfl | hgt
  · exfalso
    rcases hconv with hc | hcc
    · have hxStar_lt1 : xStar < 1 := lt_of_le_of_ne hxStar.2 (by intro h; subst h; linarith)
      let a := (1 - xStar) / (1 - x)
      let b := (xStar - x) / (1 - x)
      have ha : 0 < a := div_pos (by linarith) (by linarith)
      have hb : 0 < b := div_pos (by linarith) (by linarith)
      have hab : a + b = 1 := by
        dsimp [a, b]; field_simp [(by linarith : 1 - x ≠ 0)]; ring
      have hcomb : a • x + b • (1 : ℝ) = xStar := by
        dsimp [a, b]; field_simp [(by linarith : 1 - x ≠ 0)]; ring
      have hcomb' : a * x + b * 1 = xStar := by simpa [smul_eq_mul] using hcomb
      have hlt_c := hc.2 hx ⟨by norm_num, le_rfl⟩ (by linarith) ha hb hab
      rw [hcomb, smul_eq_mul, smul_eq_mul, hfix, hxStar_fix, ← hcomb'] at hlt_c
      simp only [driftDiff_def] at hh_one
      have hb1 : b * driftPoly k p f 1 < b * 1 := mul_lt_mul_of_pos_left (by linarith) hb
      linarith
    · have hx_gt_neg1 : -1 < x := by
        refine lt_of_le_of_ne hx.1 fun h ↦ ?_
        rw [← h] at hfix
        simp only [driftDiff_def] at hh_neg1
        linarith
      let a := (xStar - x) / (xStar + 1)
      let b := (x + 1) / (xStar + 1)
      have ha : 0 < a := div_pos (by linarith) (by linarith)
      have hb : 0 < b := div_pos (by linarith) (by linarith)
      have hab : a + b = 1 := by
        dsimp [a, b]; field_simp [(by linarith : xStar + 1 ≠ 0)]; ring
      have hcomb : a • (-1 : ℝ) + b • xStar = x := by
        dsimp [a, b]; field_simp [(by linarith : xStar + 1 ≠ 0)]; ring
      have hcomb' : a * (-1) + b * xStar = x := by simpa [smul_eq_mul] using hcomb
      have hgt_c := hcc.2 ⟨le_rfl, by norm_num⟩ hxStar (by linarith) ha hb hab
      rw [hcomb, smul_eq_mul, smul_eq_mul, hfix, hxStar_fix, ← hcomb'] at hgt_c
      simp only [driftDiff_def] at hh_neg1
      have ha1 : a * (-1) < a * driftPoly k p f (-1) := mul_lt_mul_of_pos_left (by linarith) ha
      linarith
  · rfl
  · exfalso
    rcases hconv with hc | hcc
    · have hx_lt1 : x < 1 := by
        refine lt_of_le_of_ne hx.2 fun h ↦ ?_
        rw [h] at hfix
        simp only [driftDiff_def] at hh_one
        linarith
      let a := (1 - x) / (1 - xStar)
      let b := (x - xStar) / (1 - xStar)
      have ha : 0 < a := div_pos (by linarith) (by linarith)
      have hb : 0 < b := div_pos (by linarith) (by linarith)
      have hab : a + b = 1 := by
        dsimp [a, b]; field_simp [(by linarith : 1 - xStar ≠ 0)]; ring
      have hcomb : a • xStar + b • (1 : ℝ) = x := by
        dsimp [a, b]; field_simp [(by linarith : 1 - xStar ≠ 0)]; ring
      have hcomb' : a * xStar + b * 1 = x := by simpa [smul_eq_mul] using hcomb
      have hlt_c := hc.2 hxStar ⟨by norm_num, le_rfl⟩ (by linarith) ha hb hab
      rw [hcomb, smul_eq_mul, smul_eq_mul, hfix, hxStar_fix, ← hcomb'] at hlt_c
      simp only [driftDiff_def] at hh_one
      have hb1 : b * driftPoly k p f 1 < b * 1 := mul_lt_mul_of_pos_left (by linarith) hb
      linarith
    · have hxStar_gt_neg1 : -1 < xStar := by
        refine lt_of_le_of_ne hxStar.1 fun h ↦ ?_
        subst h
        simp only [driftDiff_def] at hh_neg1
        linarith
      let a := (x - xStar) / (x + 1)
      let b := (xStar + 1) / (x + 1)
      have ha : 0 < a := div_pos (by linarith) (by linarith)
      have hb : 0 < b := div_pos (by linarith) (by linarith)
      have hab : a + b = 1 := by
        dsimp [a, b]; field_simp [(by linarith : x + 1 ≠ 0)]; ring
      have hcomb : a • (-1 : ℝ) + b • x = xStar := by
        dsimp [a, b]; field_simp [(by linarith : x + 1 ≠ 0)]; ring
      have hcomb' : a * (-1) + b * x = xStar := by simpa [smul_eq_mul] using hcomb
      have hgt_c := hcc.2 ⟨le_rfl, by norm_num⟩ hx (by linarith) ha hb hab
      rw [hcomb, smul_eq_mul, smul_eq_mul, hfix, hxStar_fix, ← hcomb'] at hgt_c
      simp only [driftDiff_def] at hh_neg1
      have ha1 : a * (-1) < a * driftPoly k p f (-1) := mul_lt_mul_of_pos_left (by linarith) ha
      linarith

/-- Condition `(B3)` of Theorem 4.1: if `H` is a contraction on `[-1, 1]`
with constant `c < 1`, then `H` has a unique fixed point in `[-1, 1]`. -/
theorem existsUnique_fixedPoint_driftPoly_of_contracting {k : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    {c : ℝ} (_hc0 : 0 ≤ c) (hc1 : c < 1)
    (hlip : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |driftPoly k p f x - driftPoly k p f y| ≤ c * |x - y|) :
    ∃ xStar ∈ Icc (-1 : ℝ) 1, ∀ x ∈ Icc (-1 : ℝ) 1, driftPoly k p f x = x ↔ x = xStar := by
  have hh_cont := continuous_driftDiff k p f
  have hH_neg1 := driftPoly_mem_Icc (k := k) hp0 hp1 hf ⟨le_rfl, by norm_num⟩
  have hH_one := driftPoly_mem_Icc (k := k) hp0 hp1 hf ⟨by norm_num, le_rfl⟩
  have hh_neg1 : 0 ≤ driftDiff k p f (-1) := by rw [driftDiff_def]; linarith [hH_neg1.1]
  have hh_one : driftDiff k p f 1 ≤ 0 := by rw [driftDiff_def]; linarith [hH_one.2]
  obtain ⟨xStar, hxStar, hxStar_eq⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 1)
    hh_cont.continuousOn ⟨hh_one, hh_neg1⟩
  have hxStar_fix : driftPoly k p f xStar = xStar := by
    simp [driftDiff_def] at hxStar_eq; linarith
  refine ⟨xStar, hxStar, fun x hx ↦ ⟨fun hfix ↦ ?_, fun heq ↦ heq ▸ hxStar_fix⟩⟩
  by_contra hne
  have hdist_pos : 0 < |x - xStar| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have h1 := hlip x hx xStar hxStar
  rw [hfix, hxStar_fix] at h1
  nlinarith

private lemma exists_fixedPoint_reinforcementProb {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (hg_cont : ContinuousOn (reinforcementProb p f) (Icc 0 1)) :
    ∃ xStar ∈ Icc (0 : ℝ) 1,
      0 < reinforcementProb p f 0 ∧ reinforcementProb p f 1 < 1 ∧
        reinforcementProb p f xStar = xStar := by
  have hg0 := reinforcementProb_pos hp0 hp1 (hf 0 ⟨le_rfl, zero_le_one⟩).1
    (hf 0 ⟨le_rfl, zero_le_one⟩).2
  have hg1 := reinforcementProb_lt_one hp0 hp1 (hf 1 ⟨zero_le_one, le_rfl⟩).1
    (hf 1 ⟨zero_le_one, le_rfl⟩).2
  have h0 : (0 : ℝ) ∈ Icc (reinforcementProb p f 1 - 1) (reinforcementProb p f 0 - 0) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨xStar, hxStar, hxStar_eq⟩ :=
    intermediate_value_Icc' (f := fun z ↦ reinforcementProb p f z - z)
      zero_le_one (hg_cont.sub continuous_id.continuousOn) h0
  exact ⟨xStar, hxStar, hg0, hg1, sub_eq_zero.mp hxStar_eq⟩

/-- Condition `(G1)` of Theorem 4.6: strictly monotone `f` with
appropriate `p` implies `g = reinforcementProb p f` has a unique fixed point in `[0, 1]`. -/
theorem existsUnique_fixedPoint_reinforcementProb_of_strictAnti {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 1))
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (hmono : (1 / 2 < p ∧ StrictAntiOn f (Icc 0 1)) ∨ (p < 1 / 2 ∧ StrictMonoOn f (Icc 0 1))) :
    ∃ xStar ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, reinforcementProb p f x = x ↔ x = xStar := by
  have hg_cont : ContinuousOn (reinforcementProb p f) (Icc 0 1) := by
    rw [show reinforcementProb p f = fun x ↦ (2 * p - 1) * f x + (1 - p) from
      funext (reinforcementProb_apply p f)]
    fun_prop
  have hg_anti : StrictAntiOn (reinforcementProb p f) (Icc 0 1) := by
    intro x hx y hy hxy
    simp only [reinforcementProb_apply]
    rcases hmono with ⟨hp, hanti⟩ | ⟨hp, hmon⟩
    · have : 0 < 2 * p - 1 := by linarith
      have := hanti hx hy hxy
      nlinarith
    · have : 2 * p - 1 < 0 := by linarith
      have := hmon hx hy hxy
      nlinarith
  obtain ⟨xStar, hxStar, _, _, hxStar_fix⟩ :=
    exists_fixedPoint_reinforcementProb hp0 hp1 hf hg_cont
  refine ⟨xStar, hxStar, fun x hx ↦ ⟨fun hfix ↦ ?_, fun heq ↦ heq ▸ hxStar_fix⟩⟩
  rcases lt_trichotomy x xStar with hlt | rfl | hgt
  · have := hg_anti hx hxStar hlt; linarith
  · rfl
  · have := hg_anti hxStar hx hgt; linarith

/-- Condition `(G2)` of Theorem 4.6: strictly convex or strictly
concave `f` on `[0, 1]` with `p ∈ (0, 1) \ {1/2}` implies `g` has a unique fixed point in `[0, 1]`.
-/
theorem existsUnique_fixedPoint_reinforcementProb_of_strictConvex_or_concave {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp_half : p ≠ 1 / 2) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (hconv : StrictConvexOn ℝ (Icc (0 : ℝ) 1) f ∨ StrictConcaveOn ℝ (Icc (0 : ℝ) 1) f) :
    ∃ xStar ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, reinforcementProb p f x = x ↔ x = xStar := by
  have hg_cont : ContinuousOn (reinforcementProb p f) (Icc 0 1) := by
    rw [show reinforcementProb p f = fun x ↦ (2 * p - 1) * f x + (1 - p) from
      funext (reinforcementProb_apply p f)]
    fun_prop
  have hg_conv : StrictConvexOn ℝ (Icc (0 : ℝ) 1) (reinforcementProb p f) ∨
      StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (reinforcementProb p f) := by
    rcases lt_or_gt_of_ne hp_half with hlt | hgt
    · have hneg : 2 * p - 1 < 0 := by linarith
      rcases hconv with hc | hcc
      · refine Or.inr ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
        have h1 := hc.2 hx hy hxy ha hb hab
        simp only [reinforcementProb_apply, smul_eq_mul] at h1 ⊢
        nlinarith
      · refine Or.inl ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
        have h1 := hcc.2 hx hy hxy ha hb hab
        simp only [reinforcementProb_apply, smul_eq_mul] at h1 ⊢
        nlinarith
    · have hpos : 0 < 2 * p - 1 := by linarith
      rcases hconv with hc | hcc
      · refine Or.inl ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
        have h1 := hc.2 hx hy hxy ha hb hab
        simp only [reinforcementProb_apply, smul_eq_mul] at h1 ⊢
        nlinarith
      · refine Or.inr ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
        have h1 := hcc.2 hx hy hxy ha hb hab
        simp only [reinforcementProb_apply, smul_eq_mul] at h1 ⊢
        nlinarith
  obtain ⟨xStar, hxStar, hg0, hg1, hxStar_fix⟩ :=
    exists_fixedPoint_reinforcementProb hp0 hp1 hf hg_cont
  refine ⟨xStar, hxStar, fun x hx ↦ ⟨fun hfix ↦ ?_, fun heq ↦ heq ▸ hxStar_fix⟩⟩
  rcases lt_trichotomy x xStar with hlt | rfl | hgt
  · exfalso
    rcases hg_conv with hc | hcc
    · have hxStar_lt1 : xStar < 1 := lt_of_le_of_ne hxStar.2 (by intro h; subst h; linarith)
      let a := (1 - xStar) / (1 - x)
      let b := (xStar - x) / (1 - x)
      have ha : 0 < a := div_pos (by linarith) (by linarith)
      have hb : 0 < b := div_pos (by linarith) (by linarith)
      have hab : a + b = 1 := by
        dsimp [a, b]; field_simp [(by linarith : 1 - x ≠ 0)]; ring
      have hcomb : a • x + b • (1 : ℝ) = xStar := by
        dsimp [a, b]; field_simp [(by linarith : 1 - x ≠ 0)]; ring
      have hcomb' : a * x + b * 1 = xStar := by simpa [smul_eq_mul] using hcomb
      have hlt_c := hc.2 hx ⟨zero_le_one, le_rfl⟩ (by linarith) ha hb hab
      rw [hcomb, smul_eq_mul, smul_eq_mul, hfix, hxStar_fix, ← hcomb'] at hlt_c
      have hb1 : b * reinforcementProb p f 1 < b * 1 := mul_lt_mul_of_pos_left hg1 hb
      linarith
    · have hx_gt0 : 0 < x := lt_of_le_of_ne hx.1 (by intro h; rw [← h] at hfix; linarith)
      let a := (xStar - x) / xStar
      let b := x / xStar
      have ha : 0 < a := div_pos (by linarith) (by linarith)
      have hb : 0 < b := div_pos hx_gt0 (by linarith)
      have hab : a + b = 1 := by
        dsimp [a, b]; field_simp [(by linarith : xStar ≠ 0)]; ring
      have hcomb : a • (0 : ℝ) + b • xStar = x := by
        dsimp [a, b]; field_simp [(by linarith : xStar ≠ 0)]; ring
      have hcomb' : a * 0 + b * xStar = x := by simpa [smul_eq_mul] using hcomb
      have hgt_c := hcc.2 ⟨le_rfl, zero_le_one⟩ hxStar (by linarith) ha hb hab
      rw [hcomb, smul_eq_mul, smul_eq_mul, hfix, hxStar_fix, ← hcomb'] at hgt_c
      have ha0 : a * 0 < a * reinforcementProb p f 0 := mul_lt_mul_of_pos_left hg0 ha
      linarith
  · rfl
  · exfalso
    rcases hg_conv with hc | hcc
    · have hx_lt1 : x < 1 := lt_of_le_of_ne hx.2 (by intro h; rw [h] at hfix; linarith)
      let a := (1 - x) / (1 - xStar)
      let b := (x - xStar) / (1 - xStar)
      have ha : 0 < a := div_pos (by linarith) (by linarith)
      have hb : 0 < b := div_pos (by linarith) (by linarith)
      have hab : a + b = 1 := by
        dsimp [a, b]; field_simp [(by linarith : 1 - xStar ≠ 0)]; ring
      have hcomb : a • xStar + b • (1 : ℝ) = x := by
        dsimp [a, b]; field_simp [(by linarith : 1 - xStar ≠ 0)]; ring
      have hcomb' : a * xStar + b * 1 = x := by simpa [smul_eq_mul] using hcomb
      have hlt_c := hc.2 hxStar ⟨zero_le_one, le_rfl⟩ (by linarith) ha hb hab
      rw [hcomb, smul_eq_mul, smul_eq_mul, hfix, hxStar_fix, ← hcomb'] at hlt_c
      have hb1 : b * reinforcementProb p f 1 < b * 1 := mul_lt_mul_of_pos_left hg1 hb
      linarith
    · have hxStar_gt0 : 0 < xStar := lt_of_le_of_ne hxStar.1 (by intro h; subst h; linarith)
      let a := (x - xStar) / x
      let b := xStar / x
      have ha : 0 < a := div_pos (by linarith) (by linarith)
      have hb : 0 < b := div_pos hxStar_gt0 (by linarith)
      have hab : a + b = 1 := by
        dsimp [a, b]; field_simp [(by linarith : x ≠ 0)]; ring
      have hcomb : a • (0 : ℝ) + b • x = xStar := by
        dsimp [a, b]; field_simp [(by linarith : x ≠ 0)]; ring
      have hcomb' : a * 0 + b * x = xStar := by simpa [smul_eq_mul] using hcomb
      have hgt_c := hcc.2 ⟨le_rfl, zero_le_one⟩ hx (by linarith) ha hb hab
      rw [hcomb, smul_eq_mul, smul_eq_mul, hfix, hxStar_fix, ← hcomb'] at hgt_c
      have ha0 : a * 0 < a * reinforcementProb p f 0 := mul_lt_mul_of_pos_left hg0 ha
      linarith

/-- Condition `(G3)` of Theorem 4.6: if `|f x - f y| ≤ c |x - y|` on
`[0, 1]` with `c |2p - 1| < 1` and `p ∈ (0, 1)`, then `g` has a unique fixed point in `[0, 1]`. -/
theorem existsUnique_fixedPoint_reinforcementProb_of_lipschitz {p c : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hc0 : 0 ≤ c) (hc_contr : c * |2 * p - 1| < 1)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (hlip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ c * |x - y|) :
    ∃ xStar ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, reinforcementProb p f x = x ↔ x = xStar := by
  have hg_lip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |reinforcementProb p f x - reinforcementProb p f y| ≤ (c * |2 * p - 1|) * |x - y| := by
    intro x hx y hy
    simp only [reinforcementProb_apply]
    have hsub : ((2 * p - 1) * f x + (1 - p)) - ((2 * p - 1) * f y + (1 - p)) =
        (2 * p - 1) * (f x - f y) := by ring
    rw [hsub, abs_mul]
    calc |2 * p - 1| * |f x - f y| ≤ |2 * p - 1| * (c * |x - y|) :=
          mul_le_mul_of_nonneg_left (hlip x hx y hy) (abs_nonneg _)
      _ = (c * |2 * p - 1|) * |x - y| := by ring
  have hg_cont : ContinuousOn (reinforcementProb p f) (Icc 0 1) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let L := c * |2 * p - 1| + 1
    have hL : 0 < L := by positivity
    refine ⟨ε / L, div_pos hε hL, fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    calc |reinforcementProb p f y - reinforcementProb p f x|
        ≤ (c * |2 * p - 1|) * |y - x| := hg_lip y hy x hx
      _ ≤ L * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hdist hL
      _ = ε := mul_div_cancel₀ ε hL.ne'
  obtain ⟨xStar, hxStar, _, _, hxStar_fix⟩ :=
    exists_fixedPoint_reinforcementProb hp0 hp1 hf hg_cont
  refine ⟨xStar, hxStar, fun x hx ↦ ⟨fun hfix ↦ ?_, fun heq ↦ heq ▸ hxStar_fix⟩⟩
  by_contra hne
  have hdist_pos : 0 < |x - xStar| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have h1 := hg_lip x hx xStar hxStar
  rw [hfix, hxStar_fix] at h1
  have hnonneg : 0 ≤ c * |2 * p - 1| := mul_nonneg hc0 (abs_nonneg _)
  nlinarith

/-! ### Step-Size Product Asymptotics (`\eqref{beta_{n}_growth_rate}`) -/

/-- Asymptotic scaling `\eqref{beta_{n}_growth_rate}`: for `τ > 0` and `n₀ : ℕ` with
`τ < n₀ + 1`, the partial products `β n = ∏ i ∈ Finset.Icc n₀ n, (1 - τ / (i + 1))` satisfy
`β n * (n + 1) ^ τ → c` for some `c > 0` as `n → ∞`. -/
theorem tendsto_stepProd_mul_rpow {τ : ℝ} (hτ : 0 < τ) {n₀ : ℕ} (hn₀ : τ < (n₀ : ℝ) + 1) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ ↦
        (∏ i ∈ Finset.Icc n₀ n, (1 - τ / ((i : ℝ) + 1))) * ((n : ℝ) + 1) ^ τ) atTop (𝓝 c) := by
  let a : ℕ → ℝ := fun i ↦
    Real.log (1 - τ / ((i : ℝ) + 1)) + τ * (Real.log ((i : ℝ) + 2) - Real.log ((i : ℝ) + 1))
  have hpos_factor : ∀ i ≥ n₀, 0 < 1 - τ / ((i : ℝ) + 1) := by
    intro i hi
    have hi_le : (n₀ : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have hi1 : 0 < (i : ℝ) + 1 := by positivity
    rw [sub_pos, div_lt_one hi1]
    linarith
  have hsummable : Summable (fun k : ℕ ↦ a (n₀ + k)) := by
    let δ := 1 - τ / ((n₀ : ℝ) + 1)
    have hδ : 0 < δ := hpos_factor n₀ le_rfl
    have hC_bound : ∀ k : ℕ, |a (n₀ + k)| ≤ (τ ^ 2 / δ + τ) / (((n₀ + k : ℕ) : ℝ) + 1) ^ 2 := by
      intro k
      let i := n₀ + k
      have hi_ge : n₀ ≤ i := Nat.le_add_right n₀ k
      have hi1 : 0 < (i : ℝ) + 1 := by positivity
      have hi2 : 0 < (i : ℝ) + 2 := by positivity
      let u := τ / ((i : ℝ) + 1)
      have hu_pos : 0 < u := div_pos hτ hi1
      have hu_le : u ≤ 1 - δ := by
        dsimp [u, δ]
        have : (n₀ : ℝ) + 1 ≤ (i : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hi_ge 1
        have := div_le_div_of_nonneg_left hτ.le (by positivity : (0 : ℝ) < (n₀ : ℝ) + 1) this
        linarith
      have h1u : δ ≤ 1 - u := by linarith
      have hlog_upper : Real.log (1 - u) ≤ -u := by
        have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - u)
        linarith
      have hlog_lower : -u - u ^ 2 / δ ≤ Real.log (1 - u) := by
        have hinv_pos : 0 < (1 - u)⁻¹ := inv_pos.mpr (by linarith)
        have h := Real.log_le_sub_one_of_pos hinv_pos
        rw [Real.log_inv] at h
        have hdiff : (1 - u)⁻¹ - 1 ≤ u + u ^ 2 / δ := by
          have h1une : 1 - u ≠ 0 := by linarith
          have hδne : δ ≠ 0 := hδ.ne'
          have hrem : (1 - u)⁻¹ - 1 - (u + u ^ 2 / δ) =
              u ^ 2 * (u + δ - 1) / ((1 - u) * δ) := by
            field_simp [h1une, hδne]; ring
          have hnonpos : u ^ 2 * (u + δ - 1) / ((1 - u) * δ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) (by linarith))
              (mul_nonneg (by linarith) hδ.le)
          linarith
        linarith
      let v := 1 / ((i : ℝ) + 1)
      have hv_pos : 0 < v := div_pos zero_lt_one hi1
      have hlog_v_upper : Real.log ((i : ℝ) + 2) - Real.log ((i : ℝ) + 1) ≤ v := by
        rw [← Real.log_div hi2.ne' hi1.ne']
        have hdiv : ((i : ℝ) + 2) / ((i : ℝ) + 1) = 1 + v := by
          dsimp [v]; field_simp [hi1.ne']; ring
        rw [hdiv]
        have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + v)
        linarith
      have hlog_v_lower : v - v ^ 2 ≤ Real.log ((i : ℝ) + 2) - Real.log ((i : ℝ) + 1) := by
        rw [← Real.log_div hi2.ne' hi1.ne']
        have hdiv : ((i : ℝ) + 2) / ((i : ℝ) + 1) = 1 + v := by
          dsimp [v]; field_simp [hi1.ne']; ring
        rw [hdiv]
        have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by positivity : 0 < 1 + v))
        rw [Real.log_inv] at h
        have hdiff : (1 + v)⁻¹ - 1 ≤ -(v - v ^ 2) := by
          have h1vne : 1 + v ≠ 0 := by positivity
          rw [inv_eq_one_div, div_sub_one h1vne, div_le_iff₀ (by positivity : 0 < 1 + v)]
          nlinarith [sq_nonneg v]
        linarith
      have ha_eq :
          a i = Real.log (1 - u) + τ * (Real.log ((i : ℝ) + 2) - Real.log ((i : ℝ) + 1)) := rfl
      have hu_sq : u ^ 2 / δ = (τ ^ 2 / δ) / ((i : ℝ) + 1) ^ 2 := by
        dsimp [u]; field_simp [hi1.ne', hδ.ne']
      have hv_sq : τ * v ^ 2 = τ / ((i : ℝ) + 1) ^ 2 := by
        dsimp [v]; field_simp [hi1.ne']
      have hτuv : -u + τ * v = 0 := by
        dsimp [u, v]; field_simp [hi1.ne']; ring
      have hdiv_add : (τ ^ 2 / δ + τ) / ((i : ℝ) + 1) ^ 2 =
          (τ ^ 2 / δ) / ((i : ℝ) + 1) ^ 2 + τ / ((i : ℝ) + 1) ^ 2 := add_div _ _ _
      rw [ha_eq, abs_le]
      constructor
      · have hmul : τ * (v - v ^ 2) ≤ τ * (Real.log ((i : ℝ) + 2) - Real.log ((i : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hlog_v_lower hτ.le
        have hmul' : τ * v - τ * v ^ 2 ≤
            τ * (Real.log ((i : ℝ) + 2) - Real.log ((i : ℝ) + 1)) := by linarith
        have hstep_lo : -((τ ^ 2 / δ + τ) / ((i : ℝ) + 1) ^ 2) ≤
            Real.log (1 - u) + τ * (Real.log ((i : ℝ) + 2) - Real.log ((i : ℝ) + 1)) := by
          linarith
        dsimp [i] at hstep_lo ⊢
        push_cast at hstep_lo ⊢
        exact hstep_lo
      · have hmul : τ * (Real.log ((i : ℝ) + 2) - Real.log ((i : ℝ) + 1)) ≤ τ * v :=
          mul_le_mul_of_nonneg_left hlog_v_upper hτ.le
        have hnonneg : 0 ≤ (τ ^ 2 / δ + τ) / ((i : ℝ) + 1) ^ 2 := by positivity
        have hstep_hi : Real.log (1 - u) + τ * (Real.log ((i : ℝ) + 2) - Real.log ((i : ℝ) + 1)) ≤
            (τ ^ 2 / δ + τ) / ((i : ℝ) + 1) ^ 2 := by
          linarith
        dsimp [i] at hstep_hi ⊢
        push_cast at hstep_hi ⊢
        exact hstep_hi
    have hsum_sq : Summable (fun k : ℕ ↦ (τ ^ 2 / δ + τ) / (((n₀ + k : ℕ) : ℝ) + 1) ^ 2) := by
      have hbase : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) ^ 2) := by
        simpa using (summable_nat_add_iff 1).mpr
          (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
      have hshift := ((summable_nat_add_iff n₀).mpr hbase).mul_left (τ ^ 2 / δ + τ)
      refine hshift.congr fun k ↦ ?_
      push_cast
      ring
    exact Summable.of_norm_bounded hsum_sq fun k ↦ by simpa [Real.norm_eq_abs] using hC_bound k
  let L := ∑' k : ℕ, a (n₀ + k)
  have hL := hsummable.hasSum.tendsto_sum_nat
  let c := Real.exp (L + τ * Real.log ((n₀ : ℝ) + 1))
  refine ⟨c, Real.exp_pos _, ?_⟩
  have hexp_tendsto :
      Tendsto (fun k : ℕ ↦ Real.exp ((∑ j ∈ Finset.range (k + 1), a (n₀ + j)) +
        τ * Real.log ((n₀ : ℝ) + 1))) atTop (𝓝 c) :=
    Real.continuous_exp.continuousAt.tendsto.comp
      ((hL.comp (tendsto_add_atTop_nat 1)).add_const _)
  have hshift_tendsto : Tendsto (fun n : ℕ ↦
      (∏ i ∈ Finset.Icc n₀ (n₀ + n), (1 - τ / ((i : ℝ) + 1))) *
        (((n₀ + n : ℕ) : ℝ) + 2) ^ τ) atTop (𝓝 c) := by
    refine hexp_tendsto.congr fun k ↦ ?_
    have htel : ∑ j ∈ Finset.range (k + 1),
        (Real.log (((n₀ + j : ℕ) : ℝ) + 2) - Real.log (((n₀ + j : ℕ) : ℝ) + 1)) =
        Real.log (((n₀ + k : ℕ) : ℝ) + 2) - Real.log ((n₀ : ℝ) + 1) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    have hsum_a : ∑ j ∈ Finset.range (k + 1), a (n₀ + j) =
        (∑ j ∈ Finset.range (k + 1), Real.log (1 - τ / (((n₀ + j : ℕ) : ℝ) + 1))) +
          τ * (Real.log (((n₀ + k : ℕ) : ℝ) + 2) - Real.log ((n₀ : ℝ) + 1)) := by
      simp only [a, Finset.sum_add_distrib, ← Finset.mul_sum, htel]
    rw [hsum_a]
    have harg : (∑ j ∈ Finset.range (k + 1), Real.log (1 - τ / (((n₀ + j : ℕ) : ℝ) + 1))) +
          τ * (Real.log (((n₀ + k : ℕ) : ℝ) + 2) - Real.log ((n₀ : ℝ) + 1)) +
          τ * Real.log ((n₀ : ℝ) + 1) =
        (∑ j ∈ Finset.range (k + 1), Real.log (1 - τ / (((n₀ + j : ℕ) : ℝ) + 1))) +
          τ * Real.log (((n₀ + k : ℕ) : ℝ) + 2) := by ring
    rw [harg, Real.exp_add, Real.exp_sum]
    have hprod_eq : ∏ j ∈ Finset.range (k + 1),
        Real.exp (Real.log (1 - τ / (((n₀ + j : ℕ) : ℝ) + 1))) =
        ∏ i ∈ Finset.Icc n₀ (n₀ + k), (1 - τ / ((i : ℝ) + 1)) := by
      have hexp_simp : ∏ j ∈ Finset.range (k + 1),
          Real.exp (Real.log (1 - τ / (((n₀ + j : ℕ) : ℝ) + 1))) =
          ∏ j ∈ Finset.range (k + 1), (1 - τ / (((n₀ + j : ℕ) : ℝ) + 1)) := by
        refine Finset.prod_congr rfl fun j _ ↦
          Real.exp_log (hpos_factor (n₀ + j) (Nat.le_add_right _ _))
      have hico_eq : Finset.Icc n₀ (n₀ + k) = Finset.Ico n₀ (k + 1 + n₀) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hexp_simp, hico_eq, Finset.range_eq_Ico]
      have hico := Finset.prod_Ico_add (fun i : ℕ ↦ 1 - τ / ((i : ℝ) + 1)) 0 (k + 1) n₀
      simp only [zero_add] at hico
      rw [← hico]
    have hrpow_eq : Real.exp (τ * Real.log (((n₀ + k : ℕ) : ℝ) + 2)) =
        (((n₀ + k : ℕ) : ℝ) + 2) ^ τ := by
      rw [mul_comm, ← Real.rpow_def_of_pos (by positivity)]
    rw [hprod_eq, hrpow_eq]
  have hshift_one : Tendsto (fun n : ℕ ↦
      (∏ i ∈ Finset.Icc n₀ (n₀ + n), (1 - τ / ((i : ℝ) + 1))) *
        (((n₀ + n : ℕ) : ℝ) + 1) ^ τ) atTop (𝓝 c) := by
    have hratio : Tendsto (fun n : ℕ ↦
        ((((n₀ + n : ℕ) : ℝ) + 1) / (((n₀ + n : ℕ) : ℝ) + 2)) ^ τ) atTop (𝓝 ((1 : ℝ) ^ τ)) := by
      refine Tendsto.rpow_const ?_ (Or.inl one_ne_zero)
      have hlin : Tendsto (fun n : ℕ ↦
          1 - 1 / (((n₀ + n : ℕ) : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
        refine tendsto_const_nhds.sub ?_
        have hcomp :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat (n₀ + 1))
        refine hcomp.congr fun n ↦ ?_
        dsimp only [Function.comp_def]
        push_cast
        ring
      rw [sub_zero] at hlin
      refine hlin.congr fun n ↦ ?_
      have hpos2 : (((n₀ + n : ℕ) : ℝ) + 2) ≠ 0 := by positivity
      field_simp [hpos2]
      push_cast; ring
    rw [Real.one_rpow] at hratio
    simpa [mul_one] using (hshift_tendsto.mul hratio).congr fun n ↦ by
      have hp1 : 0 ≤ (((n₀ + n : ℕ) : ℝ) + 1) / (((n₀ + n : ℕ) : ℝ) + 2) := by positivity
      have hp2 : 0 ≤ (((n₀ + n : ℕ) : ℝ) + 2) := by positivity
      rw [mul_assoc, ← Real.mul_rpow hp2 hp1]
      have hpos2 : (((n₀ + n : ℕ) : ℝ) + 2) ≠ 0 := by positivity
      congr 1
      field_simp [hpos2]
      push_cast; ring
  exact (tendsto_add_atTop_iff_nat n₀).mp (by simpa [Nat.add_comm] using hshift_one)

end

end Papers.arxiv_2507_14626
