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

public import PaperLib.Analysis.Approximation.Korovkin
public import Papers.arxiv_2507_14626.WithReplacementAS

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PaperLib.Algebra.Polynomial.ConstructiveApproximationCarleman.BernsteinOperator
import PaperLib.Analysis.Polynomial.Bernstein

/-!
# Quantitative Bernstein Rates and Strong Law for Growing Sample Sizes (`WithReplacementGrowingAS`)

Formalizes the quantitative Bernstein approximation rates on `[0, 1]` across the four regularity
classes `(F1)` (`C^0` modulus of continuity), `(F2)` (Hölder-`α`), `(F3)` (`C^1` modulus of the
derivative), and `(F4)` (`C^2` second-derivative bound), Lemma 5.5
(`\label{lem:series_gamma_{n}_epsilon_{n}_converges}`), and Theorem 4.6
for the with-replacement elephant random walk with growing sample size `k(n) ↑ ∞`.

## Main declarations

* `Papers.arxiv_2507_14626.modulusContUnit`: modulus of continuity `ω(f, δ)` on `[0, 1]`.
* `Papers.arxiv_2507_14626.modulusContUnit_eq_modulusOfContinuityOn`: equivalence between
  `modulusContUnit f δ` and `Metric.modulusOfContinuityOn f (Icc 0 1) δ` for continuous `f`.
* `Papers.arxiv_2507_14626.abs_eval_bernsteinOperator_sub_le_of_holder`: Hölder-`α` Bernstein
  approximation rate.
* `Papers.arxiv_2507_14626.abs_eval_bernsteinOperator_sub_le_of_deriv_modulus`: `C^1` Bernstein
  approximation rate (`\eqref{f_differentiable}`).
* `Papers.arxiv_2507_14626.abs_eval_bernsteinOperator_sub_le_of_second_deriv`: `C^2` Bernstein
  approximation rate (`\eqref{Bernstein_convergence_rate_twice_differentiable}`).
* `Papers.arxiv_2507_14626.GrowingSampleRegime`: bundled regularity and summability criteria
  `(F1)`–`(F4)` of Theorem 4.6.
* `Papers.arxiv_2507_14626.summable_step_mul_bernstein_bias`,
  `Papers.arxiv_2507_14626.ae_tendsto_noiseSeries_growing_withReplacement`: Lemma 5.5
  (`\label{lem:series_gamma_{n}_epsilon_{n}_converges}`), deterministic bias summability and
  almost-sure convergence of the growing-sample noise series `∑ γ_n (ε̂_{n+1} + δ_n)`.
* `Papers.arxiv_2507_14626.thm_main_3`, `Papers.arxiv_2507_14626.thm_main_3_of_criteria`:
  Theorem 4.6 under unique fixed-point and `(G1)`–`(G3)` criteria.

## Source correspondence

* `Revision_first_draft.tex`:
  - `\eqref{f_continuous}`, `\eqref{series_convergence_criterion_1}`: `(F1)` case.
  - `\eqref{series_convergence_criterion_2}`: `abs_eval_bernsteinOperator_sub_le_of_holder`, `(F2)`.
  - `\eqref{f_differentiable}`, `\eqref{series_convergence_criterion_3}`:
    `abs_eval_bernsteinOperator_sub_le_of_deriv_modulus`, `(F3)`.
  - `\eqref{Bernstein_convergence_rate_twice_differentiable}`,
    `\eqref{series_convergence_criterion_4}`: `abs_eval_bernsteinOperator_sub_le_of_second_deriv`,
    `(F4)`.
  - `\label{lem:series_gamma_{n}_epsilon_{n}_converges}`: `summable_step_mul_bernstein_bias`,
    `ae_tendsto_noiseSeries_growing_withReplacement`.
  - `\label{thm:main_3}`,
    `\label{contraction_1}`: `thm_main_3`, `thm_main_3_of_criteria`.

## Formalization notes

None in this module; see `Papers/arxiv_2507_14626/README.md` for paper-level statement notes.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2507_14626

noncomputable section

/-! ### Modulus of Continuity and Quantitative Bernstein Error Bounds -/

/-- Modulus of continuity `ω(f, δ) = sup { |f(x) - f(y)| : x, y ∈ [0, 1], |x - y| < δ }` on
`[0, 1]` as defined in Section 5.1 (`\eqref{f_continuous}`, `\eqref{f_differentiable}`). -/
def modulusContUnit (f : ℝ → ℝ) (δ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, |x - y| < δ ∧ r = |f x - f y|}

theorem modulusContUnit_def (f : ℝ → ℝ) (δ : ℝ) :
    modulusContUnit f δ =
      sSup {r : ℝ | ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, |x - y| < δ ∧ r = |f x - f y|} := by
  unfold modulusContUnit; rfl

private lemma bddAbove_modulus_set {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 1)) (δ : ℝ) :
    BddAbove {r : ℝ | ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, |x - y| < δ ∧ r = |f x - f y|} := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  refine ⟨2 * M, ?_⟩
  rintro r ⟨x, hx, y, hy, _, rfl⟩
  have hxM : |f x| ≤ M := by simpa [Real.norm_eq_abs] using hM x hx
  have hyM : |f y| ≤ M := by simpa [Real.norm_eq_abs] using hM y hy
  calc |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
    _ ≤ 2 * M := by linarith

theorem modulusContUnit_nonneg {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 1))
    {δ : ℝ} (hδ : 0 < δ) : 0 ≤ modulusContUnit f δ := by
  rw [modulusContUnit_def]
  refine le_csSup (bddAbove_modulus_set hf_cont δ) ?_
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, ?_, by simp⟩
  simpa using hδ

theorem abs_sub_le_modulusContUnit {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 1))
    {δ : ℝ} (hδ : 0 < δ) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (huv : |u - v| ≤ δ) : |f u - f v| ≤ modulusContUnit f δ := by
  by_cases heq : u = v
  · subst heq; simp [modulusContUnit_nonneg hf_cont hδ]
  · rw [modulusContUnit_def]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let g : ℝ → ℝ := fun t ↦ |f u - f ((1 - t) * v + t * u)|
    have hg_cont : ContinuousOn g (Icc 0 1) := by
      refine ContinuousOn.abs (continuousOn_const.sub (hf_cont.comp ?_ fun t ht ↦ ?_))
      · fun_prop
      · exact ⟨by nlinarith [hu.1, hv.1, ht.1, ht.2], by nlinarith [hu.2, hv.2, ht.1, ht.2]⟩
    obtain ⟨δ₁, hδ₁, hcont₁⟩ :=
      Metric.continuousWithinAt_iff.mp (hg_cont 0 ⟨le_rfl, zero_le_one⟩) ε hε
    let t := min (1 / 2 : ℝ) (δ₁ / 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht_lt1.le⟩
    have ht_dist : dist t 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hgt := hcont₁ ht_mem ht_dist
    rw [Real.dist_eq] at hgt
    let w := (1 - t) * v + t * u
    have hw_mem : w ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [hu.1, hv.1, ht_pos, ht_lt1], by nlinarith [hu.2, hv.2, ht_pos, ht_lt1]⟩
    have huw_lt : |u - w| < δ := by
      have hid : u - w = (1 - t) * (u - v) := by dsimp [w]; ring
      rw [hid, abs_mul, abs_of_pos (by linarith : 0 < 1 - t)]
      have huv_pos : 0 < |u - v| := abs_pos.mpr (sub_ne_zero.mpr heq)
      calc (1 - t) * |u - v| < 1 * |u - v| := mul_lt_mul_of_pos_right (by linarith) huv_pos
        _ = |u - v| := one_mul _
        _ ≤ δ := huv
    have hle_sup : g t ≤ sSup
        {r : ℝ | ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, |x - y| < δ ∧ r = |f x - f y|} :=
      le_csSup (bddAbove_modulus_set hf_cont δ) ⟨u, hu, w, hw_mem, huw_lt, rfl⟩
    have hg0 : g 0 = |f u - f v| := by simp [g]
    linarith [(abs_lt.mp hgt).1]

/-- For a continuous function `f` on `[0, 1]`, the strict-inequality modulus of continuity
`modulusContUnit f δ` agrees with `Metric.modulusOfContinuityOn f (Icc 0 1) δ` for all `δ : ℝ`. -/
theorem modulusContUnit_eq_modulusOfContinuityOn {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (δ : ℝ) :
    modulusContUnit f δ = Metric.modulusOfContinuityOn f (Icc 0 1) δ := by
  rcases le_or_gt δ 0 with hδ | hδ
  · rw [Metric.modulusOfContinuityOn_of_nonpos f (Icc 0 1) hδ, modulusContUnit_def]
    have hempty :
        {r : ℝ | ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, |x - y| < δ ∧ r = |f x - f y|} =
          ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro x _ y _ hlt _
      linarith [abs_nonneg (x - y)]
    rw [hempty, Real.sSup_empty]
  · have hf_bdd : Bornology.IsBounded (f '' Icc (0 : ℝ) 1) :=
      (isCompact_Icc.image_of_continuousOn hf_cont).isBounded
    refine le_antisymm ?_ ?_
    · rw [modulusContUnit_def]
      refine Real.sSup_le ?_ (Metric.modulusOfContinuityOn_nonneg f (Icc 0 1) δ)
      rintro r ⟨x, hx, y, hy, hxy, rfl⟩
      rw [← Real.norm_eq_abs]
      exact Metric.norm_sub_le_modulusOfContinuityOn hf_bdd hx hy
        (by simpa [Real.dist_eq] using hxy.le)
    · rw [Metric.modulusOfContinuityOn_le_iff hf_bdd (modulusContUnit_nonneg hf_cont hδ),
        max_eq_right hδ.le]
      intro x hx y hy hxy
      rw [Real.norm_eq_abs]
      exact abs_sub_le_modulusContUnit hf_cont hδ hx hy (by simpa [Real.dist_eq] using hxy)

private lemma abs_sub_le_one_add_div_mul_modulusContUnit {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) {δ : ℝ} (hδ : 0 < δ)
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    |f u - f v| ≤ (1 + |u - v| / δ) * modulusContUnit f δ := by
  let m : ℕ := ⌊|u - v| / δ⌋₊
  have hm_le : (m : ℝ) ≤ |u - v| / δ := Nat.floor_le (div_nonneg (abs_nonneg _) hδ.le)
  have hm_lt : |u - v| / δ < (m : ℝ) + 1 := Nat.lt_floor_add_one (|u - v| / δ)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let t : ℕ → ℝ := fun j ↦ u + ((j : ℝ) / ((m : ℝ) + 1)) * (v - u)
  have ht_mem : ∀ j : ℕ, j ≤ m + 1 → t j ∈ Icc (0 : ℝ) 1 := fun j hj ↦ by
    let α : ℝ := (j : ℝ) / ((m : ℝ) + 1)
    have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg j) hm1_pos.le
    have hα1 : α ≤ 1 := (div_le_one hm1_pos).mpr (by exact_mod_cast hj)
    have hconv : t j = (1 - α) * u + α * v := by dsimp [t, α]; ring
    rw [hconv]
    exact ⟨by nlinarith [hu.1, hv.1], by nlinarith [hu.2, hv.2]⟩
  have hstep_dist : ∀ j : ℕ, |t (j + 1) - t j| ≤ δ := fun j ↦ by
    have hdiff : t (j + 1) - t j = (v - u) / ((m : ℝ) + 1) := by
      dsimp [t]; push_cast; field_simp [hm1_pos.ne']; ring
    rw [hdiff, abs_div, abs_of_pos hm1_pos, abs_sub_comm]
    have hlt : |u - v| < δ * ((m : ℝ) + 1) := by rwa [div_lt_iff₀ hδ, mul_comm] at hm_lt
    exact ((div_lt_iff₀ hm1_pos).mpr hlt).le
  have htel : ∑ j ∈ Finset.range (m + 1), (f (t (j + 1)) - f (t j)) = f v - f u := by
    rw [Finset.sum_range_sub (fun j ↦ f (t j)) (m + 1)]
    have ht0 : t 0 = u := by simp [t]
    have htm : t (m + 1) = v := by
      dsimp [t]; push_cast; rw [div_self hm1_pos.ne', one_mul, add_sub_cancel]
    rw [ht0, htm]
  have hω_nn := modulusContUnit_nonneg hf_cont hδ
  calc |f u - f v| = |∑ j ∈ Finset.range (m + 1), (f (t (j + 1)) - f (t j))| := by
        rw [abs_sub_comm, htel]
    _ ≤ ∑ j ∈ Finset.range (m + 1), |f (t (j + 1)) - f (t j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range (m + 1), modulusContUnit f δ := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj' : j < m + 1 := Finset.mem_range.mp hj
        exact abs_sub_le_modulusContUnit hf_cont hδ
          (ht_mem (j + 1) hj') (ht_mem j hj'.le) (hstep_dist j)
    _ = ((m : ℝ) + 1) * modulusContUnit f δ := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 + |u - v| / δ) * modulusContUnit f δ :=
        mul_le_mul_of_nonneg_right (by linarith) hω_nn

private lemma bernstein_node_mem_Icc {m : ℕ} (hm : 1 ≤ m) (k : Fin (m + 1)) :
    ((k : ℕ) : ℝ) / m ∈ Icc (0 : ℝ) 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  exact ⟨by positivity, (div_le_one hm_pos).mpr (by exact_mod_cast Nat.lt_succ_iff.mp k.2)⟩

private lemma sum_eval_bernsteinPolynomial_fin (m : ℕ) (y : ℝ) :
    ∑ k : Fin (m + 1), (bernsteinPolynomial ℝ m k).eval y = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (bernsteinPolynomial ℝ m k).eval y),
    ← Polynomial.eval_finsetSum, bernsteinPolynomial.sum, Polynomial.eval_one]

private lemma eval_bernsteinOperator_sub_eq_sum_fin (m : ℕ) (f : ℝ → ℝ) (y : ℝ) :
    (Polynomial.bernsteinOperator m f).eval y - f y =
      ∑ k : Fin (m + 1), (f ((k : ℝ) / m) - f y) * (bernsteinPolynomial ℝ m k).eval y := by
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Polynomial.eval_bernsteinOperator, ← Finset.mul_sum,
    sum_eval_bernsteinPolynomial_fin, mul_one]

private lemma sum_bernstein_linear_zero {m : ℕ} (hm : 1 ≤ m) (y : ℝ) :
    ∑ k : Fin (m + 1), ((k : ℝ) / m - y) * (bernsteinPolynomial ℝ m k).eval y = 0 := by
  have hm0 : m ≠ 0 := by omega
  have hsub : ∑ k : Fin (m + 1), ((k : ℝ) / m - y) * (bernsteinPolynomial ℝ m k).eval y =
      (Polynomial.bernsteinOperator m id).eval y -
        y * ∑ k : Fin (m + 1), (bernsteinPolynomial ℝ m k).eval y := by
    rw [Polynomial.eval_bernsteinOperator, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [id_eq]; ring
  rw [hsub, Polynomial.bernsteinOperator_id hm0, Polynomial.eval_X,
    sum_eval_bernsteinPolynomial_fin, mul_one, sub_self]

private lemma abs_eval_bernsteinOperator_sub_le_of_quad_remainder {m : ℕ} (hm : 1 ≤ m)
    {f f' : ℝ → ℝ} {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hrem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |f u - f y - f' y * (u - y)| ≤ A * |u - y| + B * (u - y) ^ 2)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    |(Polynomial.bernsteinOperator m f).eval y - f y| ≤
      A / (2 * Real.sqrt m) + B / (4 * (m : ℝ)) := by
  have hm0 : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hlin0 :
      f' y * ∑ k : Fin (m + 1), ((k : ℝ) / m - y) * (bernsteinPolynomial ℝ m k).eval y = 0 := by
    rw [sum_bernstein_linear_zero hm y, mul_zero]
  have hrewrite : (Polynomial.bernsteinOperator m f).eval y - f y =
      ∑ k : Fin (m + 1),
        (f ((k : ℝ) / m) - f y - f' y * ((k : ℝ) / m - y)) *
          (bernsteinPolynomial ℝ m k).eval y := by
    rw [eval_bernsteinOperator_sub_eq_sum_fin,
      ← sub_zero (∑ k : Fin (m + 1), (f ((k : ℝ) / m) - f y) * (bernsteinPolynomial ℝ m k).eval y),
      ← hlin0, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hvar : ∑ k : Fin (m + 1), ((k : ℝ) / m - y) ^ 2 * (bernsteinPolynomial ℝ m k).eval y ≤
      1 / (4 * (m : ℝ)) := by
    have hv := bernstein.variance hm0 ⟨y, hy⟩
    simp only [bernstein.z] at hv
    have hv' : ∑ k : Fin (m + 1), ((k : ℝ) / m - y) ^ 2 * (bernsteinPolynomial ℝ m k).eval y =
        y * (1 - y) / m := by
      calc ∑ k : Fin (m + 1), ((k : ℝ) / m - y) ^ 2 * (bernsteinPolynomial ℝ m k).eval y
          = ∑ k : Fin (m + 1), (y - (k : ℝ) / m) ^ 2 * (bernsteinPolynomial ℝ m k).eval y := by
              refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = y * (1 - y) / m := hv
    rw [hv']
    have h4 : y * (1 - y) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * y - 1)]
    calc y * (1 - y) / m ≤ (1 / 4 : ℝ) / m := div_le_div_of_nonneg_right h4 hm_pos.le
      _ = 1 / (4 * (m : ℝ)) := by ring
  calc |(Polynomial.bernsteinOperator m f).eval y - f y|
      = |∑ k : Fin (m + 1),
          (f ((k : ℝ) / m) - f y - f' y * ((k : ℝ) / m - y)) *
            (bernsteinPolynomial ℝ m k).eval y| := by rw [hrewrite]
    _ ≤ ∑ k : Fin (m + 1),
          |(f ((k : ℝ) / m) - f y - f' y * ((k : ℝ) / m - y)) *
            (bernsteinPolynomial ℝ m k).eval y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (m + 1),
          (A * |y - (k : ℝ) / m| + B * ((k : ℝ) / m - y) ^ 2) *
            (bernsteinPolynomial ℝ m k).eval y := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hb := Polynomial.bernsteinPolynomial_eval_nonneg (n := m) (k := k) hy.1 hy.2
        rw [abs_mul, abs_of_nonneg hb]
        refine mul_le_mul_of_nonneg_right ?_ hb
        have hr := hrem _ (bernstein_node_mem_Icc hm k) _ hy
        rwa [abs_sub_comm ((k : ℝ) / m) y] at hr
    _ = A * ∑ k : Fin (m + 1), |y - (k : ℝ) / m| * (bernsteinPolynomial ℝ m k).eval y +
        B * ∑ k : Fin (m + 1), ((k : ℝ) / m - y) ^ 2 * (bernsteinPolynomial ℝ m k).eval y := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ A * (1 / (2 * Real.sqrt m)) + B * (1 / (4 * (m : ℝ))) :=
        add_le_add
          (mul_le_mul_of_nonneg_left
            (Polynomial.sum_abs_sub_mul_bernsteinPolynomial_le_inv_two_sqrt hm0 hy) hA0)
          (mul_le_mul_of_nonneg_left hvar hB0)
    _ = A / (2 * Real.sqrt m) + B / (4 * (m : ℝ)) := by ring

/-- **Hölder-`α` Bernstein approximation bound** (`\label{D2}`, line 562):
if `|f u - f v| ≤ L |u - v|^α` on `[0, 1]` with `0 < α ≤ 1`, then for `m ≥ 1` and `y ∈ [0, 1]`,
`|(bernsteinOperator m f).eval y - f y| ≤ L * m ^ (-α / 2)`. -/
theorem abs_eval_bernsteinOperator_sub_le_of_holder {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    {α L : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hL0 : 0 ≤ L)
    (hhold : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |f u - f v| ≤ L * |u - v| ^ α)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    |(Polynomial.bernsteinOperator m f).eval y - f y| ≤ L * (m : ℝ) ^ (-α / 2) := by
  have hm0 : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  by_cases hy0 : y = 0
  · subst hy0; simp only [Polynomial.eval_zero_bernsteinOperator, sub_self, abs_zero]; positivity
  by_cases hy1 : y = 1
  · subst hy1
    simp only [Polynomial.eval_one_bernsteinOperator hm0, sub_self, abs_zero]; positivity
  have hy_gt0 : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
  have hy_lt1 : y < 1 := lt_of_le_of_ne hy.2 hy1
  let s : ℝ := y * (1 - y) / m
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_le : s ≤ (m : ℝ)⁻¹ := by
    dsimp [s]
    have h4 : y * (1 - y) ≤ 1 := by nlinarith [sq_nonneg (2 * y - 1)]
    rw [div_le_iff₀ hm_pos, inv_mul_cancel₀ hm_pos.ne']
    exact h4
  have hvar : ∑ k : Fin (m + 1), (y - (k : ℝ) / m) ^ 2 * (bernsteinPolynomial ℝ m k).eval y = s :=
    bernstein.variance hm0 ⟨y, hy⟩
  have hmom_α : ∑ k : Fin (m + 1), |y - (k : ℝ) / m| ^ α * (bernsteinPolynomial ℝ m k).eval y ≤
      s ^ (α / 2) := by
    by_cases hα_eq1 : α = 1
    · subst hα_eq1
      simp only [Real.rpow_one]
      exact (Polynomial.sum_abs_sub_mul_bernsteinPolynomial_le hm0 hy).trans_eq
        (Real.sqrt_eq_rpow s)
    · have hα_lt1 : α < 1 := lt_of_le_of_ne hα1 hα_eq1
      let p' : ℝ := α / 2
      let q' : ℝ := 1 - α / 2
      have hp' : 0 < p' := by dsimp [p']; linarith
      have hq' : 0 < q' := by dsimp [q']; linarith
      have hpq : p' + q' = 1 := by dsimp [p', q']; ring
      have hterm_le : ∀ k : Fin (m + 1),
          |y - (k : ℝ) / m| ^ α ≤
            (p' * ((y - (k : ℝ) / m) ^ 2 / s) + q') * s ^ (α / 2) := by
        intro k
        let t : ℝ := (y - (k : ℝ) / m) ^ 2
        have ht_nn : 0 ≤ t := sq_nonneg _
        have hpow_eq : |y - (k : ℝ) / m| ^ α = (t / s) ^ p' * (1 : ℝ) ^ q' * s ^ (α / 2) := by
          have ht_rpow : t ^ p' = |y - (k : ℝ) / m| ^ α := by
            dsimp [t, p']
            rw [← sq_abs (y - (k : ℝ) / m), ← Real.rpow_natCast |y - (k : ℝ) / m| 2,
              ← Real.rpow_mul (abs_nonneg _)]
            congr 1; ring
          rw [Real.one_rpow, mul_one, Real.div_rpow ht_nn hs_pos.le, ht_rpow,
            div_mul_cancel₀ _ (Real.rpow_pos_of_pos hs_pos _).ne']
        have hyoung := Real.geom_mean_le_arith_mean2_weighted hp'.le hq'.le
          (div_nonneg ht_nn hs_pos.le) zero_le_one hpq
        rw [mul_one] at hyoung
        rw [hpow_eq]
        exact mul_le_mul_of_nonneg_right hyoung (Real.rpow_nonneg hs_pos.le _)
      calc ∑ k : Fin (m + 1), |y - (k : ℝ) / m| ^ α * (bernsteinPolynomial ℝ m k).eval y
          ≤ ∑ k : Fin (m + 1),
              ((p' * ((y - (k : ℝ) / m) ^ 2 / s) + q') * s ^ (α / 2)) *
                (bernsteinPolynomial ℝ m k).eval y := by
            refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hterm_le k)
              (Polynomial.bernsteinPolynomial_eval_nonneg hy.1 hy.2)
        _ = (p' / s * ∑ k : Fin (m + 1),
                (y - (k : ℝ) / m) ^ 2 * (bernsteinPolynomial ℝ m k).eval y +
              q' * ∑ k : Fin (m + 1), (bernsteinPolynomial ℝ m k).eval y) * s ^ (α / 2) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
        _ = (p' / s * s + q' * 1) * s ^ (α / 2) := by
            rw [hvar, sum_eval_bernsteinPolynomial_fin]
        _ = s ^ (α / 2) := by
            rw [div_mul_cancel₀ _ hs_pos.ne', mul_one, hpq, one_mul]
  calc |(Polynomial.bernsteinOperator m f).eval y - f y|
      = |∑ k : Fin (m + 1), (f ((k : ℝ) / m) - f y) * (bernsteinPolynomial ℝ m k).eval y| := by
        rw [eval_bernsteinOperator_sub_eq_sum_fin]
    _ ≤ ∑ k : Fin (m + 1), |(f ((k : ℝ) / m) - f y) * (bernsteinPolynomial ℝ m k).eval y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (m + 1), L * |y - (k : ℝ) / m| ^ α * (bernsteinPolynomial ℝ m k).eval y := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hb := Polynomial.bernsteinPolynomial_eval_nonneg (n := m) (k := k) hy.1 hy.2
        rw [abs_mul, abs_of_nonneg hb]
        refine mul_le_mul_of_nonneg_right ?_ hb
        have hh := hhold _ (bernstein_node_mem_Icc hm k) _ hy
        rwa [abs_sub_comm ((k : ℝ) / m) y] at hh
    _ = L * ∑ k : Fin (m + 1), |y - (k : ℝ) / m| ^ α * (bernsteinPolynomial ℝ m k).eval y := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
    _ ≤ L * s ^ (α / 2) := mul_le_mul_of_nonneg_left hmom_α hL0
    _ ≤ L * ((m : ℝ)⁻¹) ^ (α / 2) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs_pos.le hs_le (by positivity)) hL0
    _ = L * (m : ℝ) ^ (-α / 2) := by
        rw [Real.inv_rpow hm_pos.le, ← Real.rpow_neg hm_pos.le, neg_div]

/-- **`C^1` Bernstein approximation bound** (`\eqref{f_differentiable}`): if `f` is differentiable
on `[0, 1]` with continuous derivative `f'`, then for `m ≥ 1` and `y ∈ [0, 1]`,
`|(bernsteinOperator m f).eval y - f y| ≤ (3 / 4) * m ^ (-1 / 2) * modulusContUnit f' (1 / √m)`. -/
theorem abs_eval_bernsteinOperator_sub_le_of_deriv_modulus {m : ℕ} (hm : 1 ≤ m)
    {f f' : ℝ → ℝ}
    (hf_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x)
    (hf'_cont : ContinuousOn f' (Icc 0 1))
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    |(Polynomial.bernsteinOperator m f).eval y - f y| ≤
      (3 / 4 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) * modulusContUnit f' (1 / Real.sqrt m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let δ := 1 / Real.sqrt m
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let ω₁ := modulusContUnit f' δ
  have hω₁_nn : 0 ≤ ω₁ := modulusContUnit_nonneg hf'_cont hδ
  have hpoint : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |f u - f v - f' v * (u - v)| ≤ ω₁ * |u - v| + (ω₁ / δ) * (u - v) ^ 2 := by
    intro u hu v hv
    let seg := Icc (min u v) (max u v)
    have hseg_sub : seg ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc (le_min hu.1 hv.1) (max_le hu.2 hv.2)
    let φ : ℝ → ℝ := fun z ↦ f z - f' v * z
    have hφ_deriv : ∀ z ∈ seg, HasDerivWithinAt φ (f' z - f' v) seg z := by
      intro z hz
      convert ((hf_deriv z (hseg_sub hz)).sub
        ((hasDerivWithinAt_id z (Icc (0 : ℝ) 1)).const_mul (f' v))).mono hseg_sub using 1
      · ext t; simp [φ]
      · ring
    have hφ_lip : ∀ z ∈ seg, ‖f' z - f' v‖ ≤ (1 + |u - v| / δ) * ω₁ := by
      intro z hz
      have hzv : |z - v| ≤ |u - v| := by
        rw [abs_le]; constructor <;> rcases le_total u v with huv | hvu
        · have := hz.1; rw [min_eq_left huv] at this; rw [abs_of_nonpos (by linarith)]; linarith
        · have := hz.1; rw [min_eq_right hvu] at this; rw [abs_of_nonneg (by linarith)]; linarith
        · have := hz.2; rw [max_eq_right huv] at this; rw [abs_of_nonpos (by linarith)]; linarith
        · have := hz.2; rw [max_eq_left hvu] at this; rw [abs_of_nonneg (by linarith)]; linarith
      rw [Real.norm_eq_abs]
      calc |f' z - f' v| ≤ (1 + |z - v| / δ) * ω₁ :=
            abs_sub_le_one_add_div_mul_modulusContUnit hf'_cont hδ (hseg_sub hz) hv
        _ ≤ (1 + |u - v| / δ) * ω₁ :=
            mul_le_mul_of_nonneg_right
              (add_le_add_right (div_le_div_of_nonneg_right hzv hδ.le) 1) hω₁_nn
    have hmv := (convex_Icc (min u v) (max u v)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hφ_deriv hφ_lip ⟨min_le_right u v, le_max_right u v⟩ ⟨min_le_left u v, le_max_left u v⟩
    rw [Real.norm_eq_abs] at hmv
    have hid : φ u - φ v = f u - f v - f' v * (u - v) := by dsimp [φ]; ring
    rw [hid] at hmv
    calc |f u - f v - f' v * (u - v)|
        ≤ (1 + |u - v| / δ) * ω₁ * |u - v| := hmv
      _ = ω₁ * |u - v| + (ω₁ / δ) * |u - v| ^ 2 := by ring
      _ = ω₁ * |u - v| + (ω₁ / δ) * (u - v) ^ 2 := by rw [sq_abs]
  have hbound := abs_eval_bernsteinOperator_sub_le_of_quad_remainder hm hω₁_nn (by positivity)
    hpoint hy
  have hsqrt_pow : (m : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt m := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hm_pos.le, inv_eq_one_div]
  have hsimplify : ω₁ / (2 * Real.sqrt m) + (ω₁ / δ) / (4 * (m : ℝ)) =
      (3 / 4 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) * ω₁ := by
    dsimp [δ]
    rw [hsqrt_pow]
    have hsq : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    have hsqr_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    field_simp [hsqr_ne, hm_pos.ne']
    nlinarith [hsq]
  linarith

/-- **`C^2` Bernstein approximation bound**
(`\eqref{Bernstein_convergence_rate_twice_differentiable}`): if `f` is twice differentiable on
`[0, 1]` with `|f''(x)| ≤ M₂` for all `x ∈ [0, 1]`, then for `m ≥ 1` and `y ∈ [0, 1]`,
`|(bernsteinOperator m f).eval y - f y| ≤ M₂ / (8 * m)`. -/
theorem abs_eval_bernsteinOperator_sub_le_of_second_deriv {m : ℕ} (hm : 1 ≤ m)
    {f f' f'' : ℝ → ℝ} {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hf_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x)
    (hf'_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' x) (Icc 0 1) x)
    (hf''_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |f'' x| ≤ M₂)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    |(Polynomial.bernsteinOperator m f).eval y - f y| ≤ M₂ / (8 * (m : ℝ)) := by
  have hpoint : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |f u - f v - f' v * (u - v)| ≤ 0 * |u - v| + (M₂ / 2) * (u - v) ^ 2 := by
    intro u hu v hv
    rw [zero_mul, zero_add]
    have hf'_lip : ∀ z ∈ Icc (0 : ℝ) 1, |f' z - f' v| ≤ M₂ * |z - v| := by
      intro z hz
      have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        hf'_deriv (fun w hw ↦ by simpa [Real.norm_eq_abs] using hf''_bdd w hw) hv hz
      simpa [Real.norm_eq_abs] using hmv
    have hf_cont : ContinuousOn f (Icc 0 1) := fun z hz ↦ (hf_deriv z hz).continuousWithinAt
    have hd_quad : ∀ z : ℝ, HasDerivAt (fun t : ℝ ↦ (M₂ / 2) * (t - v) ^ 2) (M₂ * (z - v)) z := by
      intro z
      have h1 : HasDerivAt (fun t : ℝ ↦ t - v) 1 z := (hasDerivAt_id z).sub_const v
      have h2 : HasDerivAt (fun t : ℝ ↦ (t - v) ^ 2) (2 * (z - v) ^ (2 - 1) * 1) z :=
        h1.pow 2
      convert h2.const_mul (M₂ / 2) using 1
      ring
    have hd_rem : ∀ {a b : ℝ}, Icc a b ⊆ Icc (0 : ℝ) 1 → ∀ z ∈ Ioo a b,
        HasDerivAt (fun t : ℝ ↦ f t - f v - f' v * (t - v)) (f' z - f' v) z := by
      intro a b hsub z hz
      have hd1 : HasDerivAt f (f' z) z :=
        (hf_deriv z (hsub (Ioo_subset_Icc_self hz))).hasDerivAt
          (mem_nhds_iff.mpr ⟨Ioo a b, Ioo_subset_Icc_self.trans hsub, isOpen_Ioo, hz⟩)
      have hd2 : HasDerivAt (fun t : ℝ ↦ f' v * (t - v)) (f' v * 1) z :=
        ((hasDerivAt_id z).sub_const v).const_mul (f' v)
      convert (hd1.sub_const (f v)).sub hd2 using 1
      ring
    rw [abs_le]
    rcases le_total v u with hvu | huv
    · have hsub : Icc v u ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hv.1 hu.2
      have hf_sub : ContinuousOn f (Icc v u) := hf_cont.mono hsub
      let g₁ : ℝ → ℝ := fun z ↦ (M₂ / 2) * (z - v) ^ 2 - (f z - f v - f' v * (z - v))
      let g₂ : ℝ → ℝ := fun z ↦ (M₂ / 2) * (z - v) ^ 2 + (f z - f v - f' v * (z - v))
      have hd_g₁ : ∀ z ∈ Ioo v u, HasDerivAt g₁ (M₂ * (z - v) - (f' z - f' v)) z :=
        fun z hz ↦ (hd_quad z).sub (hd_rem hsub z hz)
      have hd_g₂ : ∀ z ∈ Ioo v u, HasDerivAt g₂ (M₂ * (z - v) + (f' z - f' v)) z :=
        fun z hz ↦ (hd_quad z).add (hd_rem hsub z hz)
      have hg₁_mono : MonotoneOn g₁ (Icc v u) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc v u) (by dsimp [g₁]; fun_prop)
          (fun z hz ↦ by
            rw [interior_Icc] at hz
            exact (hd_g₁ z hz).differentiableAt.differentiableWithinAt)
          fun z hz ↦ ?_
        rw [interior_Icc] at hz
        rw [(hd_g₁ z hz).deriv]
        have hlip := hf'_lip z (hsub (Ioo_subset_Icc_self hz))
        have habs : |z - v| = z - v := abs_of_nonneg (by linarith [hz.1])
        rw [habs, abs_le] at hlip
        linarith [hlip.2]
      have hg₂_mono : MonotoneOn g₂ (Icc v u) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc v u) (by dsimp [g₂]; fun_prop)
          (fun z hz ↦ by
            rw [interior_Icc] at hz
            exact (hd_g₂ z hz).differentiableAt.differentiableWithinAt)
          fun z hz ↦ ?_
        rw [interior_Icc] at hz
        rw [(hd_g₂ z hz).deriv]
        have hlip := hf'_lip z (hsub (Ioo_subset_Icc_self hz))
        have habs : |z - v| = z - v := abs_of_nonneg (by linarith [hz.1])
        rw [habs, abs_le] at hlip
        linarith [hlip.1]
      have hg₁_u := hg₁_mono ⟨le_rfl, hvu⟩ ⟨hvu, le_rfl⟩ hvu
      have hg₂_u := hg₂_mono ⟨le_rfl, hvu⟩ ⟨hvu, le_rfl⟩ hvu
      dsimp [g₁, g₂] at hg₁_u hg₂_u
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add] at hg₁_u hg₂_u
      exact ⟨by linarith, by linarith⟩
    · have hsub : Icc u v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu.1 hv.2
      have hf_sub : ContinuousOn f (Icc u v) := hf_cont.mono hsub
      let g₁ : ℝ → ℝ := fun z ↦ (M₂ / 2) * (z - v) ^ 2 - (f z - f v - f' v * (z - v))
      let g₂ : ℝ → ℝ := fun z ↦ (M₂ / 2) * (z - v) ^ 2 + (f z - f v - f' v * (z - v))
      have hd_g₁ : ∀ z ∈ Ioo u v, HasDerivAt g₁ (M₂ * (z - v) - (f' z - f' v)) z :=
        fun z hz ↦ (hd_quad z).sub (hd_rem hsub z hz)
      have hd_g₂ : ∀ z ∈ Ioo u v, HasDerivAt g₂ (M₂ * (z - v) + (f' z - f' v)) z :=
        fun z hz ↦ (hd_quad z).add (hd_rem hsub z hz)
      have hg₁_anti : AntitoneOn g₁ (Icc u v) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc u v) (by dsimp [g₁]; fun_prop)
          (fun z hz ↦ by
            rw [interior_Icc] at hz
            exact (hd_g₁ z hz).differentiableAt.differentiableWithinAt)
          fun z hz ↦ ?_
        rw [interior_Icc] at hz
        rw [(hd_g₁ z hz).deriv]
        have hlip := hf'_lip z (hsub (Ioo_subset_Icc_self hz))
        have habs : |z - v| = -(z - v) := abs_of_nonpos (by linarith [hz.2])
        rw [habs, abs_le] at hlip
        linarith [hlip.1]
      have hg₂_anti : AntitoneOn g₂ (Icc u v) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc u v) (by dsimp [g₂]; fun_prop)
          (fun z hz ↦ by
            rw [interior_Icc] at hz
            exact (hd_g₂ z hz).differentiableAt.differentiableWithinAt)
          fun z hz ↦ ?_
        rw [interior_Icc] at hz
        rw [(hd_g₂ z hz).deriv]
        have hlip := hf'_lip z (hsub (Ioo_subset_Icc_self hz))
        have habs : |z - v| = -(z - v) := abs_of_nonpos (by linarith [hz.2])
        rw [habs, abs_le] at hlip
        linarith [hlip.2]
      have hg₁_u := hg₁_anti ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
      have hg₂_u := hg₂_anti ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
      dsimp [g₁, g₂] at hg₁_u hg₂_u
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add] at hg₁_u hg₂_u
      exact ⟨by linarith, by linarith⟩
  have hbound := abs_eval_bernsteinOperator_sub_le_of_quad_remainder hm le_rfl (by positivity)
    hpoint hy
  have hsimplify : 0 / (2 * Real.sqrt m) + (M₂ / 2) / (4 * (m : ℝ)) = M₂ / (8 * (m : ℝ)) := by
    ring
  linarith

/-! ### Regularity Regimes `(F1)`–`(F4)` and Theorem 4.6 -/

/-- The four regularity and sample-size growth criteria `(F1)`–`(F4)` of Theorem 4.6
(`\label{thm:main_3}`, `\eqref{series_convergence_criterion_1}`–
`\eqref{series_convergence_criterion_4}`). -/
def GrowingSampleRegime (k : ℕ → ℕ) (f : ℝ → ℝ) : Prop :=
  (ContinuousOn f (Icc 0 1) ∧
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * modulusContUnit f (1 / Real.sqrt (k n)))) ∨
  (∃ α L : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 ≤ L ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |f u - f v| ≤ L * |u - v| ^ α) ∧
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ((k n : ℝ) ^ (-α / 2)))) ∨
  (∃ f' : ℝ → ℝ, (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x) ∧
    ContinuousOn f' (Icc 0 1) ∧
    Summable (fun n : ℕ ↦
      ((n : ℝ) + 1)⁻¹ * ((k n : ℝ) ^ (-(1 / 2 : ℝ))) * modulusContUnit f' (1 / Real.sqrt (k n)))) ∨
  (∃ f' f'' : ℝ → ℝ, ∃ M₂ : ℝ, 0 ≤ M₂ ∧
    (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' x) (Icc 0 1) x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, |f'' x| ≤ M₂) ∧
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ((k n : ℝ)⁻¹)))

theorem growingSampleRegime_def (k : ℕ → ℕ) (f : ℝ → ℝ) :
    GrowingSampleRegime k f ↔
      (ContinuousOn f (Icc 0 1) ∧
        Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * modulusContUnit f (1 / Real.sqrt (k n)))) ∨
      (∃ α L : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 ≤ L ∧
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |f u - f v| ≤ L * |u - v| ^ α) ∧
        Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ((k n : ℝ) ^ (-α / 2)))) ∨
      (∃ f' : ℝ → ℝ, (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x) ∧
        ContinuousOn f' (Icc 0 1) ∧
        Summable (fun n : ℕ ↦
          ((n : ℝ) + 1)⁻¹ * ((k n : ℝ) ^ (-(1 / 2 : ℝ))) *
            modulusContUnit f' (1 / Real.sqrt (k n)))) ∨
      (∃ f' f'' : ℝ → ℝ, ∃ M₂ : ℝ, 0 ≤ M₂ ∧
        (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' x) (Icc 0 1) x) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, |f'' x| ≤ M₂) ∧
        Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ((k n : ℝ)⁻¹))) := by
  unfold GrowingSampleRegime; rfl

/-- Deterministic Bernstein bias summability (**Lemma 5.5**,
`\label{lem:series_gamma_{n}_epsilon_{n}_converges}`): under any of `(F1)`–`(F4)` and `1 ≤ k n`
for `n ≥ 1`, the weighted Bernstein approximation errors
`(n + 1)⁻¹ * |H_n(x_n) - \hat{g}((1 + x_n)/2)|` are summable for any sequence `x_n ∈ [-1, 1]`. -/
theorem summable_step_mul_bernstein_bias {k : ℕ → ℕ} (hk : ∀ n ≥ 1, 1 ≤ k n)
    (p : ℝ) {f : ℝ → ℝ} (hF : GrowingSampleRegime k f) {x : ℕ → ℝ}
    (hx : ∀ n ≥ 1, x n ∈ Icc (-1 : ℝ) 1) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ *
      |driftPolySeq k p f n (x n) - scaledReinforcement p f ((1 + x n) / 2)|) := by
  have hscaled_diff : ∀ u v : ℝ,
      scaledReinforcement p f u - scaledReinforcement p f v =
        2 * (2 * p - 1) * (f u - f v) := by
    intro u v
    simp only [scaledReinforcement_def, reinforcementProb_apply]
    ring
  have hbern_scaled : ∀ (m : ℕ) (y : ℝ),
      (Polynomial.bernsteinOperator m (scaledReinforcement p f)).eval y -
          scaledReinforcement p f y =
        2 * (2 * p - 1) * ((Polynomial.bernsteinOperator m f).eval y - f y) := by
    intro m y
    rw [eval_bernsteinOperator_sub_eq_sum_fin, eval_bernsteinOperator_sub_eq_sum_fin,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hscaled_diff]; ring
  have hdrift_eq : ∀ (n : ℕ) (z : ℝ),
      driftPolySeq k p f n z - scaledReinforcement p f ((1 + z) / 2) =
        2 * (2 * p - 1) *
          ((Polynomial.bernsteinOperator (k n) f).eval ((1 + z) / 2) - f ((1 + z) / 2)) := by
    intro n z
    rw [driftPolySeq_def, driftPoly_eq_bernsteinOperator,
      show (fun y ↦ 2 * reinforcementProb p f y - 1) = scaledReinforcement p f from
        funext fun y ↦ (scaledReinforcement_def p f y).symm]
    exact hbern_scaled (k n) ((1 + z) / 2)
  rw [← summable_nat_add_iff 1]
  rcases hF with ⟨hf_cont, hsum⟩ | ⟨α, L, hα0, hα1, hL0, hhold, hsum⟩ |
      ⟨f', hf_d, hf'_cont, hsum⟩ | ⟨f', f'', M₂, hM₂, hf_d, hf'_d, hf''_b, hsum⟩
  · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      (((summable_nat_add_iff 1).mpr hsum).mul_left ((5 / 2 : ℝ) * |2 * p - 1|))
    have hm1 : 1 ≤ m + 1 := by omega
    have hkm : k (m + 1) ≠ 0 := by have := hk (m + 1) hm1; omega
    have hy : (1 + x (m + 1)) / 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [(hx (m + 1) hm1).1], by linarith [(hx (m + 1) hm1).2]⟩
    have hδ : 0 < 1 / Real.sqrt (k (m + 1)) := by
      have : (0 : ℝ) < k (m + 1) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hkm)
      positivity
    rw [hdrift_eq, abs_mul, abs_mul, Nat.abs_ofNat]
    have hbern := Polynomial.abs_eval_bernsteinOperator_sub_le_five_fourths hkm
      (modulusContUnit_nonneg hf_cont hδ)
      (fun u hu v hv huv ↦ abs_sub_le_modulusContUnit hf_cont hδ hu hv huv) hy
    calc (((m + 1 : ℕ) : ℝ) + 1)⁻¹ *
          (2 * |2 * p - 1| *
            |(Polynomial.bernsteinOperator (k (m + 1)) f).eval ((1 + x (m + 1)) / 2) -
              f ((1 + x (m + 1)) / 2)|)
        ≤ (((m + 1 : ℕ) : ℝ) + 1)⁻¹ *
          (2 * |2 * p - 1| * ((5 / 4 : ℝ) * modulusContUnit f (1 / Real.sqrt (k (m + 1))))) := by
          gcongr
      _ = (5 / 2 : ℝ) * |2 * p - 1| *
            ((((m + 1 : ℕ) : ℝ) + 1)⁻¹ * modulusContUnit f (1 / Real.sqrt (k (m + 1)))) := by
          ring
  · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      (((summable_nat_add_iff 1).mpr hsum).mul_left (2 * |2 * p - 1| * L))
    have hm1 : 1 ≤ m + 1 := by omega
    have hy : (1 + x (m + 1)) / 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [(hx (m + 1) hm1).1], by linarith [(hx (m + 1) hm1).2]⟩
    rw [hdrift_eq, abs_mul, abs_mul, Nat.abs_ofNat]
    have hbern := abs_eval_bernsteinOperator_sub_le_of_holder (hk (m + 1) hm1)
      hα0 hα1 hL0 hhold hy
    calc (((m + 1 : ℕ) : ℝ) + 1)⁻¹ *
          (2 * |2 * p - 1| *
            |(Polynomial.bernsteinOperator (k (m + 1)) f).eval ((1 + x (m + 1)) / 2) -
              f ((1 + x (m + 1)) / 2)|)
        ≤ (((m + 1 : ℕ) : ℝ) + 1)⁻¹ *
          (2 * |2 * p - 1| * (L * ((k (m + 1) : ℝ) ^ (-α / 2)))) := by gcongr
      _ = 2 * |2 * p - 1| * L *
            ((((m + 1 : ℕ) : ℝ) + 1)⁻¹ * ((k (m + 1) : ℝ) ^ (-α / 2))) := by ring
  · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      (((summable_nat_add_iff 1).mpr hsum).mul_left ((3 / 2 : ℝ) * |2 * p - 1|))
    have hm1 : 1 ≤ m + 1 := by omega
    have hy : (1 + x (m + 1)) / 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [(hx (m + 1) hm1).1], by linarith [(hx (m + 1) hm1).2]⟩
    rw [hdrift_eq, abs_mul, abs_mul, Nat.abs_ofNat]
    have hbern := abs_eval_bernsteinOperator_sub_le_of_deriv_modulus (hk (m + 1) hm1)
      hf_d hf'_cont hy
    calc (((m + 1 : ℕ) : ℝ) + 1)⁻¹ *
          (2 * |2 * p - 1| *
            |(Polynomial.bernsteinOperator (k (m + 1)) f).eval ((1 + x (m + 1)) / 2) -
              f ((1 + x (m + 1)) / 2)|)
        ≤ (((m + 1 : ℕ) : ℝ) + 1)⁻¹ *
          (2 * |2 * p - 1| *
            ((3 / 4 : ℝ) * ((k (m + 1) : ℝ) ^ (-(1 / 2 : ℝ))) *
              modulusContUnit f' (1 / Real.sqrt (k (m + 1))))) := by gcongr
      _ = (3 / 2 : ℝ) * |2 * p - 1| *
            ((((m + 1 : ℕ) : ℝ) + 1)⁻¹ * ((k (m + 1) : ℝ) ^ (-(1 / 2 : ℝ))) *
              modulusContUnit f' (1 / Real.sqrt (k (m + 1)))) := by ring
  · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      (((summable_nat_add_iff 1).mpr hsum).mul_left (|2 * p - 1| * M₂ / 4))
    have hm1 : 1 ≤ m + 1 := by omega
    have hy : (1 + x (m + 1)) / 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [(hx (m + 1) hm1).1], by linarith [(hx (m + 1) hm1).2]⟩
    rw [hdrift_eq, abs_mul, abs_mul, Nat.abs_ofNat]
    have hbern := abs_eval_bernsteinOperator_sub_le_of_second_deriv (hk (m + 1) hm1)
      hM₂ hf_d hf'_d hf''_b hy
    calc (((m + 1 : ℕ) : ℝ) + 1)⁻¹ *
          (2 * |2 * p - 1| *
            |(Polynomial.bernsteinOperator (k (m + 1)) f).eval ((1 + x (m + 1)) / 2) -
              f ((1 + x (m + 1)) / 2)|)
        ≤ (((m + 1 : ℕ) : ℝ) + 1)⁻¹ * (2 * |2 * p - 1| * (M₂ / (8 * (k (m + 1) : ℝ)))) := by
          gcongr
      _ = |2 * p - 1| * M₂ / 4 * ((((m + 1 : ℕ) : ℝ) + 1)⁻¹ * (k (m + 1) : ℝ)⁻¹) := by
          ring

/-- **Lemma 5.5** (`\label{lem:series_gamma_{n}_epsilon_{n}_converges}`): almost-sure convergence
of the weighted growing-sample noise series `∑_{n=1}^N γ_n (ε̂_{n+1} + δ_n)` where
`γ_n = (n + 1)⁻¹`, `ε̂_{n+1} = X_{n+1} - H_n(S_n / n)`, and
`δ_n = H_n(S_n / n) - \hat{g}((1 + S_n / n) / 2)`. -/
theorem ae_tendsto_noiseSeries_growing_withReplacement {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {k : ℕ → ℕ} (hk : ∀ n ≥ 1, 1 ≤ k n)
    {U : (n : ℕ) → Ω → (Fin (k n) → ℕ)} {p q : ℝ} {f : ℝ → ℝ}
    (hF : GrowingSampleRegime k f)
    (h : IsWithReplacementERW P ℱ X k U p q f) :
    ∀ᵐ ω ∂P, ∃ L : ℝ,
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        ((n : ℝ) + 1)⁻¹ *
          ((X (n + 1) ω - driftPolySeq k p f n (walkPosition X n ω / n)) +
            (driftPolySeq k p f n (walkPosition X n ω / n) -
              scaledReinforcement p f ((1 + walkPosition X n ω / n) / 2))))
        atTop (𝓝 L) := by
  filter_upwards [ae_tendsto_weightedNoiseSum_withReplacement h] with ω ⟨L₁, hL₁⟩
  let δ : ℕ → ℝ := fun n ↦
    ((n : ℝ) + 1)⁻¹ *
      (driftPolySeq k p f n (walkPosition X n ω / n) -
        scaledReinforcement p f ((1 + walkPosition X n ω / n) / 2))
  have hbias := summable_step_mul_bernstein_bias hk p hF
    (fun n hn ↦ walkPosition_div_mem_Icc h.step_pm_one hn ω)
  have hδ_abs : Summable (fun n : ℕ ↦ |δ n|) := by
    refine hbias.congr fun n ↦ ?_
    dsimp only [δ]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)]
  have hδ_sum : Summable δ := Summable.of_abs hδ_abs
  have hδ_shift : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), δ n)
      atTop (𝓝 (∑' n : ℕ, δ n)) :=
    hδ_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hδ_icc : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, δ n)
      atTop (𝓝 ((∑' n : ℕ, δ n) - δ 0)) := by
    refine (hδ_shift.sub_const (δ 0)).congr fun N ↦ ?_
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N), add_sub_cancel_left]
    rw [show Finset.Ico (0 + 1) N.succ = Finset.Icc 1 N from Finset.Ico_succ_right_eq_Icc 1 N]
  refine ⟨L₁ + ((∑' n : ℕ, δ n) - δ 0), (hL₁.add hδ_icc).congr fun N ↦ ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only [δ]
  rw [driftPolySeq_def]
  ring

/-- **Theorem 4.6** (`\label{thm:main_3}`, first part): for the with-replacement elephant random
walk with growing sample size `1 ≤ k(n)` satisfying `GrowingSampleRegime k f` (`(F1)`–`(F4)`), if
`g = reinforcementProb p f` is continuous on `[0, 1]` and has a unique fixed point `xStar ∈ [0, 1]`,
then `S_n / n → 2 xStar - 1` almost surely. -/
theorem thm_main_3 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {k : ℕ → ℕ} (hk : ∀ n ≥ 1, 1 ≤ k n)
    {U : (n : ℕ) → Ω → (Fin (k n) → ℕ)} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (hF : GrowingSampleRegime k f)
    (h : IsWithReplacementERW P ℱ X k U p q f)
    {xStar : ℝ} (hxStar_mem : xStar ∈ Icc (0 : ℝ) 1)
    (hxStar_uniq : ∀ x ∈ Icc (0 : ℝ) 1, reinforcementProb p f x = x ↔ x = xStar) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 (2 * xStar - 1)) := by
  obtain ⟨hxStar_ioo, hyStar_ioo, hh_attr⟩ :=
    limitDrift_attractor_of_unique_fixedPoint hp0 hp1 hf_cont hf hxStar_mem hxStar_uniq
  let yStar := 2 * xStar - 1
  let clamp : ℝ → ℝ := fun y ↦ max (-1) (min 1 y)
  have hclamp_mem : ∀ y : ℝ, clamp y ∈ Icc (-1 : ℝ) 1 := fun y ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_eq : ∀ {y : ℝ}, y ∈ Icc (-1 : ℝ) 1 → clamp y = y := by
    intro y hy; dsimp [clamp]; rw [min_eq_right hy.2, max_eq_right hy.1]
  let F : ℝ → ℝ := fun y ↦ limitDrift p f (clamp y) + (clamp y - y)
  have hF_eq : ∀ {y : ℝ}, y ∈ Icc (-1 : ℝ) 1 → F y = limitDrift p f y := by
    intro y hy; dsimp [F]; rw [hclamp_eq hy, sub_self, add_zero]
  have hF_cont : Continuous F := by
    have hclamp_cont : Continuous clamp := by dsimp [clamp]; fun_prop
    let arg : ℝ → ℝ := fun y ↦ (1 + clamp y) / 2
    have harg_cont : Continuous arg := by dsimp [arg]; fun_prop
    have hf_comp : Continuous (fun y ↦ f (arg y)) :=
      hf_cont.comp_continuous harg_cont fun y ↦ by
        dsimp [arg]
        exact ⟨by linarith [(hclamp_mem y).1], by linarith [(hclamp_mem y).2]⟩
    have hlim_cont : Continuous (fun y ↦ limitDrift p f (clamp y)) := by
      have heq : (fun y ↦ limitDrift p f (clamp y)) =
          fun y ↦ 2 * ((2 * p - 1) * f (arg y) + (1 - p)) - 1 - clamp y := by
        ext y; simp only [limitDrift_def, scaledReinforcement_def, reinforcementProb_apply, arg]
      rw [heq]
      exact ((continuous_const.mul ((continuous_const.mul hf_comp).add continuous_const)).sub
        continuous_const).sub hclamp_cont
    exact hlim_cont.add (hclamp_cont.sub continuous_id)
  have hh_neg1 : 0 < limitDrift p f (-1) := by
    rw [limitDrift_def, scaledReinforcement_def, show (1 + (-1 : ℝ)) / 2 = 0 by ring]
    linarith [reinforcementProb_pos hp0 hp1 (hf 0 ⟨le_rfl, zero_le_one⟩).1
      (hf 0 ⟨le_rfl, zero_le_one⟩).2]
  have hh_one : limitDrift p f 1 < 0 := by
    rw [limitDrift_def, scaledReinforcement_def, show (1 + (1 : ℝ)) / 2 = 1 by ring]
    linarith [reinforcementProb_lt_one hp0 hp1 (hf 1 ⟨zero_le_one, le_rfl⟩).1
      (hf 1 ⟨zero_le_one, le_rfl⟩).2]
  have hF_attr : ∀ y : ℝ, y ≠ yStar → F y * (y - yStar) < 0 := by
    intro y hy
    by_cases hlt : y < -1
    · have hcl : clamp y = -1 := by
        dsimp [clamp]; rw [min_eq_right (by linarith), max_eq_left hlt.le]
      have hFy : 0 < F y := by dsimp [F]; rw [hcl]; linarith
      nlinarith [hyStar_ioo.1]
    · by_cases hgt : 1 < y
      · have hcl : clamp y = 1 := by
          dsimp [clamp]; rw [min_eq_left hgt.le, max_eq_right (by norm_num)]
        have hFy : F y < 0 := by dsimp [F]; rw [hcl]; linarith
        nlinarith [hyStar_ioo.2]
      · push Not at hlt hgt
        rw [hF_eq ⟨hlt, hgt⟩]
        exact hh_attr y ⟨hlt, hgt⟩ hy
  have hF_bdd : ∀ y : ℝ, |F y| ≤ 3 * (1 + |y|) := by
    intro y
    have hb1 : |limitDrift p f (clamp y)| ≤ 2 := by
      have h := limitDrift_bdd_linear hp0.le hp1.le hf (hclamp_mem y)
      have hcl_abs : |clamp y| ≤ 1 := abs_le.mpr (hclamp_mem y)
      linarith
    have hb2 : |clamp y - y| ≤ 1 + |y| := by
      have hcl_abs : |clamp y| ≤ 1 := abs_le.mpr (hclamp_mem y)
      calc |clamp y - y| ≤ |clamp y| + |y| := abs_sub _ _
        _ ≤ 1 + |y| := by linarith
    calc |F y| ≤ |limitDrift p f (clamp y)| + |clamp y - y| := abs_add_le _ _
      _ ≤ 2 + (1 + |y|) := add_le_add hb1 hb2
      _ ≤ 3 * (1 + |y|) := by linarith [abs_nonneg y]
  let Y : ℕ → Ω → ℝ := fun n ω ↦ walkPosition X n ω / n
  let D : ℕ → Ω → ℝ := fun n ω ↦
    P[X (n + 1) | ℱ n] ω - scaledReinforcement p f ((1 + Y n ω) / 2)
  have hce_all : ∀ᵐ ω ∂P, ∀ n ≥ 1,
      P[X (n + 1) | ℱ n] ω = driftPolySeq k p f n (Y n ω) := by
    rw [ae_all_iff]
    intro n
    by_cases hn : 1 ≤ n
    · filter_upwards [condExp_step_withReplacement h hn] with ω hω _
      rw [driftPolySeq_def]; exact hω
    · exact ae_of_all P fun _ h1 ↦ absurd h1 hn
  have hD_conv : ∀ᵐ ω ∂P, ∃ L : ℝ,
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ * D n ω) atTop (𝓝 L) := by
    filter_upwards [hce_all] with ω hω
    have hbias := summable_step_mul_bernstein_bias hk p hF
      (fun n hn ↦ walkPosition_div_mem_Icc h.step_pm_one hn ω)
    have hD_abs : Summable (fun n : ℕ ↦ |((n : ℝ) + 1)⁻¹ * D n ω|) := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
        ((summable_nat_add_iff 1).mpr hbias)
      have hm1 : 1 ≤ m + 1 := by omega
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (((m + 1 : ℕ) : ℝ) + 1)⁻¹)]
      dsimp [D]
      rw [hω (m + 1) hm1]
    exact ⟨∑' n : ℕ, ((n : ℝ) + 1)⁻¹ * D n ω, (Summable.of_abs hD_abs).hasSum.tendsto_sum_nat⟩
  have hX_bdd : ∀ n ω, |X n ω| ≤ 1 := by
    intro n ω
    rcases n with _ | n
    · simp [h.step_zero ω]
    · rcases h.step_pm_one n ω with h1 | h1 <;> simp [h1]
  have hY_rec : ∀ n ≥ 1, ∀ ω,
      Y (n + 1) ω = Y n ω + ((n : ℝ) + 1)⁻¹ *
        (F (Y n ω) + D n ω + (X (n + 1) ω - P[X (n + 1) | ℱ n] ω)) := by
    intro n hn ω
    have hmem : Y n ω ∈ Icc (-1 : ℝ) 1 := walkPosition_div_mem_Icc h.step_pm_one hn ω
    rw [hF_eq hmem, limitDrift_def]
    dsimp [Y, D]
    rw [walkPosition_succ, Nat.cast_add_one]
    have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1pos : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hnpos, hn1pos]
    ring
  exact ae_tendsto_sa_with_martingaleNoise h.adapted_X hX_bdd hF_cont hF_attr hF_bdd
    (by norm_num) hD_conv hY_rec

/-- **Theorem 4.6** (`\label{thm:main_3}`, second part): almost sure convergence
`S_n / n → 2 xStar - 1` under `GrowingSampleRegime k f` (`(F1)`–`(F4)`) and any of `(G1)` strictly
monotone `f`, `(G2)` strictly convex or strictly concave `f`, or `(G3)` contracting `g`. -/
theorem thm_main_3_of_criteria {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {k : ℕ → ℕ} (hk : ∀ n ≥ 1, 1 ≤ k n)
    {U : (n : ℕ) → Ω → (Fin (k n) → ℕ)} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp_half : p ≠ 1 / 2) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (hF : GrowingSampleRegime k f)
    (h : IsWithReplacementERW P ℱ X k U p q f)
    (hG :
      ((1 / 2 < p ∧ StrictAntiOn f (Icc 0 1)) ∨ (p < 1 / 2 ∧ StrictMonoOn f (Icc 0 1))) ∨
      (StrictConvexOn ℝ (Icc (0 : ℝ) 1) f ∨ StrictConcaveOn ℝ (Icc (0 : ℝ) 1) f) ∨
      ∃ c : ℝ, 0 ≤ c ∧ c * |2 * p - 1| < 1 ∧
        ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ c * |x - y|) :
    ∃ xStar ∈ Ioo (0 : ℝ) 1,
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 (2 * xStar - 1)) := by
  have hex : ∃ xStar ∈ Icc (0 : ℝ) 1,
      ∀ x ∈ Icc (0 : ℝ) 1, reinforcementProb p f x = x ↔ x = xStar := by
    rcases hG with hmono | hconv | ⟨c, hc0, hc1, hlip⟩
    · exact existsUnique_fixedPoint_reinforcementProb_of_strictAnti hp0 hp1 hf_cont hf hmono
    · exact existsUnique_fixedPoint_reinforcementProb_of_strictConvex_or_concave hp0 hp1 hp_half
        hf_cont hf hconv
    · exact existsUnique_fixedPoint_reinforcementProb_of_lipschitz hp0 hp1 hc0 hc1 hf hlip
  obtain ⟨xStar, hxStar_mem, hxStar_uniq⟩ := hex
  exact ⟨xStar, (limitDrift_attractor_of_unique_fixedPoint hp0 hp1 hf_cont hf
      hxStar_mem hxStar_uniq).1,
    thm_main_3 hk hp0 hp1 hf_cont hf hF h hxStar_mem hxStar_uniq⟩

end

end Papers.arxiv_2507_14626
