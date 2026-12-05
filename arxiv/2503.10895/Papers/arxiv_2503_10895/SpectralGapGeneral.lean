/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Jacob Johnston, Carl
   Schildkraut, Michael Tait, "Expansion in Distance Matrices", arXiv:2503.10895,
   https://arxiv.org/abs/2503.10895. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10895.CourantFischer
public import Papers.arxiv_2503_10895.Cheeger
public import Papers.arxiv_2503_10895.CheegerInequality

/-!
# Universal Spectral Gap Lower Bound for Graphs and Finite Metric Spaces (`arXiv:2503.10895`)

Formalizes Section 4.1, Theorem 1.2 (`\label{spectral gap theorem}`, `latex.tex:132-137`), and
Theorem 5.1 (`\label{spectral gap theorem metric spaces}`, `latex.tex:526-527`) of John Byrne,
Jacob Johnston, Carl Schildkraut, and Michael Tait, *Expansion in Distance Matrices*
(`arXiv:2503.10895`), under standard Lean axioms.

## Main declarations

- **Lemma 4.2**: `lin_comb_metric`, `lin_comb_graph`.
- **Lemma 4.1**: `semidefinite_inequality_metric`,
  `semidefinite_inequality_graph`.
- **Theorem 5.1**:
  `spectral_gap_theorem_metric_spaces`.
- **Theorem 1.2**: `spectral_gap_theorem`,
  `spectral_gap_const_bounds`, and `spectral_gap_ge_one_eighteenth` (`latex.tex:130`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2503_10895

section ArbitrarySpectralGap

/-- Nonnegative linear combination criterion via triangle inequalities on a finite metric space
(metric generalization of Lemma 4.2, `latex.tex:379-401`). -/
theorem lin_comb_metric {X : Type*} [Fintype X] [MetricSpace X]
    (z : X → X → ℝ) (μ : X → X → X → ℝ)
    (h1 : ∀ u v w : X, μ u v w = μ v u w)
    (h2 : ∀ u v w : X, 0 ≤ μ u v w + μ u w v)
    (h3 : ∀ u v : X, ∑ w : X, μ u v w = z u v) :
    0 ≤ ∑ u : X, ∑ v : X, z u v * dist u v := by
  have htri : ∀ u v w : X, 0 ≤ dist u v + dist u w - dist v w := fun u v w ↦ by
    have h := dist_triangle v u w
    rw [dist_comm v u] at h
    linarith
  have h0 : 0 ≤ ∑ u : X, ∑ v : X, ∑ w : X,
      ((μ u v w + μ u w v) / 2) * (dist u v + dist u w - dist v w) :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun w _ ↦
      mul_nonneg (div_nonneg (h2 u v w) (by norm_num)) (htri u v w)
  have hsym : ∑ u : X, ∑ v : X, ∑ w : X,
      μ u w v * (dist u v + dist u w - dist v w) =
      ∑ u : X, ∑ v : X, ∑ w : X, μ u v w * (dist u v + dist u w - dist v w) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    rw [dist_comm w v]
    ring
  have hstep1 : ∑ u : X, ∑ v : X, ∑ w : X,
      ((μ u v w + μ u w v) / 2) * (dist u v + dist u w - dist v w) =
      ∑ u : X, ∑ v : X, ∑ w : X, μ u v w * (dist u v + dist u w - dist v w) := by
    have hsplit : ∑ u : X, ∑ v : X, ∑ w : X,
        ((μ u v w + μ u w v) / 2) * (dist u v + dist u w - dist v w) =
        (∑ u : X, ∑ v : X, ∑ w : X, μ u v w * (dist u v + dist u w - dist v w)) / 2 +
          (∑ u : X, ∑ v : X, ∑ w : X, μ u w v * (dist u v + dist u w - dist v w)) / 2 := by
      simp_rw [Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
        Finset.sum_congr rfl fun w _ ↦ by ring
    rw [hsplit, hsym]
    ring
  have hA : ∑ u : X, ∑ v : X, ∑ w : X, μ u v w * dist u w =
      ∑ u : X, ∑ v : X, ∑ w : X, μ u w v * dist u v := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
  have hB : ∑ u : X, ∑ v : X, ∑ w : X, μ u v w * dist v w =
      ∑ u : X, ∑ v : X, ∑ w : X, μ w u v * dist u v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
  have hAB : ∑ u : X, ∑ v : X, ∑ w : X, μ u w v * dist u v =
      ∑ u : X, ∑ v : X, ∑ w : X, μ w u v * dist u v :=
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun w _ ↦ by rw [h1 u w v]
  have hstep2 : ∑ u : X, ∑ v : X, ∑ w : X, μ u v w * (dist u v + dist u w - dist v w) =
      ∑ u : X, ∑ v : X, ∑ w : X, μ u v w * dist u v := by
    have hexp : ∑ u : X, ∑ v : X, ∑ w : X, μ u v w * (dist u v + dist u w - dist v w) =
        (∑ u : X, ∑ v : X, ∑ w : X, μ u v w * dist u v) +
          (∑ u : X, ∑ v : X, ∑ w : X, μ u v w * dist u w) -
          (∑ u : X, ∑ v : X, ∑ w : X, μ u v w * dist v w) := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hexp, hA, hB, hAB, add_sub_cancel_right]
  have hstep3 : ∑ u : X, ∑ v : X, ∑ w : X, μ u v w * dist u v =
      ∑ u : X, ∑ v : X, z u v * dist u v :=
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      rw [← Finset.sum_mul, h3 u v]
  linarith

/-- Nonnegative linear combination criterion via graph triangle inequalities
(Lemma 4.2, `latex.tex:379-401`). -/
theorem lin_comb_graph {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (z : V → V → ℝ) (μ : V → V → V → ℝ)
    (h1 : ∀ u v w : V, μ u v w = μ v u w)
    (h2 : ∀ u v w : V, 0 ≤ μ u v w + μ u w v)
    (h3 : ∀ u v : V, ∑ w : V, μ u v w = z u v) :
    0 ≤ ∑ u : V, ∑ v : V, z u v * (G.dist u v : ℝ) := by
  let _ : MetricSpace V := graphMetricSpace hG
  have h := lin_comb_metric (X := V) z μ h1 h2 h3
  simpa only [graphMetricSpace_dist hG] using h

/-- Semidefinite distance inequality for mean-zero vectors on a finite metric space
(metric generalization of Lemma 4.1, `latex.tex:361-364`, proof `latex.tex:405-421`). -/
theorem semidefinite_inequality_metric {X : Type*} [Fintype X] [MetricSpace X]
    {y : X → ℝ} (hy : ∑ v : X, y v = 0) :
    0 ≤ ∑ u : X, ∑ v : X,
      (y u ^ 2 - (1 + 2 * Real.sqrt 2) * y u * y v + y v ^ 2) * dist u v := by
  by_cases hy0 : y = 0
  · subst hy0; simp
  let S : ℝ := ∑ w : X, y w ^ 2
  have hS_pos : 0 < S := by
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hy0
    exact lt_of_lt_of_le (sq_pos_iff.mpr hu₀) <|
      Finset.single_le_sum (f := fun w ↦ y w ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ u₀)
  let f : ℝ → ℝ → ℝ → ℝ := fun a b c ↦
    (a ^ 2 - (1 + 2 * Real.sqrt 2) * a * b + b ^ 2) * c ^ 2 + a * b * c * (a + b)
  let μ : X → X → X → ℝ := fun u v w ↦ f (y u) (y v) (y w)
  let z : X → X → ℝ := fun u v ↦
    S * (y u ^ 2 - (1 + 2 * Real.sqrt 2) * y u * y v + y v ^ 2)
  have h1 : ∀ u v w : X, μ u v w = μ v u w := fun u v w ↦ by
    simp only [μ, f]; ring
  have h2 : ∀ u v w : X, 0 ≤ μ u v w + μ u w v := fun u v w ↦ by
    simp only [μ, f]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hid :
        ((y u ^ 2 - (1 + 2 * Real.sqrt 2) * y u * y v + y v ^ 2) * y w ^ 2 +
          y u * y v * y w * (y u + y v)) +
        ((y u ^ 2 - (1 + 2 * Real.sqrt 2) * y u * y w + y w ^ 2) * y v ^ 2 +
          y u * y w * y v * (y u + y w)) =
        (y u * y v + y u * y w - Real.sqrt 2 * y v * y w) ^ 2 := by
      have : (y u * y v + y u * y w - Real.sqrt 2 * y v * y w) ^ 2 =
          (y u * y v + y u * y w) ^ 2 - 2 * Real.sqrt 2 * (y u * y v + y u * y w) * (y v * y w) +
            Real.sqrt 2 ^ 2 * (y v * y w) ^ 2 := by ring
      rw [this, hsq]
      ring
    rw [hid]
    exact sq_nonneg _
  have h3 : ∀ u v : X, ∑ w : X, μ u v w = z u v := fun u v ↦ by
    simp only [μ, f, z, S, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hlin : ∑ w : X, y u * y v * y w * (y u + y v) = 0 := by
      have : ∑ w : X, y u * y v * y w * (y u + y v) =
          (y u * y v * (y u + y v)) * ∑ w : X, y w := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ ↦ by ring
      rw [this, hy, mul_zero]
    rw [hlin, add_zero, mul_comm]
  have hcomb := lin_comb_metric z μ h1 h2 h3
  have hfactor : ∑ u : X, ∑ v : X, z u v * dist u v =
      S * ∑ u : X, ∑ v : X,
        (y u ^ 2 - (1 + 2 * Real.sqrt 2) * y u * y v + y v ^ 2) * dist u v := by
    simp only [z, mul_assoc, ← Finset.mul_sum]
  rw [hfactor] at hcomb
  exact nonneg_of_mul_nonneg_right hcomb hS_pos

/-- Semidefinite distance inequality for mean-zero vectors on a connected finite graph
(Lemma 4.1, `latex.tex:361-364`). -/
theorem semidefinite_inequality_graph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {y : V → ℝ} (hy : ∑ v : V, y v = 0) :
    0 ≤ ∑ u : V, ∑ v : V,
      (y u ^ 2 - (1 + 2 * Real.sqrt 2) * y u * y v + y v ^ 2) * (G.dist u v : ℝ) := by
  let _ : MetricSpace V := graphMetricSpace hG
  have h := semidefinite_inequality_metric (X := V) hy
  simpa only [graphMetricSpace_dist hG] using h

/-- Universal spectral gap lower bound for finite metric spaces: for every nontrivial finite metric
space `(X, d)`, `∂_2(X, d) ≥ (9 - 4 √2) / 7`
(Theorem 5.1, `latex.tex:526-527`). -/
theorem spectral_gap_theorem_metric_spaces {X : Type*} [Fintype X] [MetricSpace X] [Nontrivial X] :
    (9 - 4 * Real.sqrt 2) / 7 ≤ metricSpectralGap X := by
  refine le_metricSpectralGap_of_forall_orthog (fun _ ↦ (1 : ℝ)) fun y hy hsum ↦ ?_
  have hy_sum : ∑ v : X, y v = 0 := by
    simpa only [one_mul] using hsum
  have hsemi := semidefinite_inequality_metric (X := X) hy_sum
  have hident :
      (Real.sqrt 2 + 1 / 2) * (∑ u : X, ∑ v : X, dist u v * (y u - y v) ^ 2) -
        (Real.sqrt 2 - 1 / 2) * (2 * ∑ u : X, metricTransmission X u * y u ^ 2) =
      ∑ u : X, ∑ v : X,
        (y u ^ 2 - (1 + 2 * Real.sqrt 2) * y u * y v + y v ^ 2) * dist u v := by
    have hsq_sum : 2 * ∑ u : X, metricTransmission X u * y u ^ 2 =
        ∑ u : X, ∑ v : X, dist u v * (y u ^ 2 + y v ^ 2) := by
      have hA : ∑ u : X, ∑ v : X, dist u v * y u ^ 2 =
          ∑ u : X, metricTransmission X u * y u ^ 2 :=
        Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.sum_mul, metricTransmission_def]
      have hB : ∑ u : X, ∑ v : X, dist u v * y v ^ 2 =
          ∑ v : X, metricTransmission X v * y v ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [metricTransmission_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ ↦ by rw [dist_comm]
      have hsplit : ∑ u : X, ∑ v : X, dist u v * (y u ^ 2 + y v ^ 2) =
          (∑ u : X, ∑ v : X, dist u v * y u ^ 2) +
            ∑ u : X, ∑ v : X, dist u v * y v ^ 2 := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hsplit, hA, hB, two_mul]
    rw [hsq_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  have hden_pos : 0 < 2 * ∑ u : X, metricTransmission X u * y u ^ 2 := by
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hy
    have hpos0 : 0 < metricTransmission X u₀ * y u₀ ^ 2 :=
      mul_pos (metricTransmission_pos u₀) (sq_pos_iff.mpr hu₀)
    have hsum_pos : 0 < ∑ u : X, metricTransmission X u * y u ^ 2 :=
      lt_of_lt_of_le hpos0 <|
        Finset.single_le_sum (f := fun u ↦ metricTransmission X u * y u ^ 2)
          (fun u _ ↦ mul_nonneg (metricTransmission_nonneg u) (sq_nonneg _)) (Finset.mem_univ u₀)
    linarith
  have hconst : (9 - 4 * Real.sqrt 2) / 7 = (Real.sqrt 2 - 1 / 2) / (Real.sqrt 2 + 1 / 2) := by
    have hpos : 0 < Real.sqrt 2 + 1 / 2 := by positivity
    rw [div_eq_div_iff (by norm_num) hpos.ne']
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [hsq]
  have hc_pos : 0 < Real.sqrt 2 + 1 / 2 := by positivity
  rw [metricNormDistLapRayleigh_def, hconst, div_le_div_iff₀ hc_pos hden_pos]
  linarith

/-- Universal spectral gap lower bound for connected graphs: for every finite connected graph `G`
on at least `2` vertices, `∂_2(G) ≥ (9 - 4 √2) / 7`
(Theorem 1.2, `latex.tex:132-137`). -/
theorem spectral_gap_theorem {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    (9 - 4 * Real.sqrt 2) / 7 ≤ G.normDistLapEigenvalue ⟨1, Fintype.one_lt_card⟩ := by
  let _ : MetricSpace V := graphMetricSpace hG
  rw [← metricSpectralGap_graphMetricSpace hG]
  exact spectral_gap_theorem_metric_spaces (X := V)

/-- Numerical bound `(9 - 4 √2) / 7 > 0.477` (`≈ 0.478`, `latex.tex:135`). -/
theorem spectral_gap_const_bounds :
    (477 / 1000 : ℝ) < (9 - 4 * Real.sqrt 2) / 7 ∧
      (9 - 4 * Real.sqrt 2) / 7 < (478 / 1000 : ℝ) := by
  have hlo : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt 2 < (1415 / 1000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

/-- Elementary `1 / 18` spectral gap lower bound obtained by combining Theorem 1.1 (`h_G > 1 / 3`)
with Cheeger's inequality (`h_G ^ 2 / 2 ≤ ∂_2(G)`, `latex.tex:130`). -/
theorem spectral_gap_ge_one_eighteenth {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    (1 / 18 : ℝ) ≤ G.normDistLapEigenvalue ⟨1, Fintype.one_lt_card⟩ := by
  classical
  have hch : (1 / 3 : ℝ) ≤ distCheeger G := cheeger_ge_one_third hG
  have hineq := cheeger_inequality_lower hG
  have hsq : (1 / 3 : ℝ) ^ 2 ≤ distCheeger G ^ 2 := pow_le_pow_left₀ (by norm_num) hch 2
  linarith

end ArbitrarySpectralGap

end Papers.arxiv_2503_10895
