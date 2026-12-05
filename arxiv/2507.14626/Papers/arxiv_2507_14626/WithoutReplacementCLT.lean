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

public import Papers.arxiv_2507_14626.WithReplacementCLT
public import Papers.arxiv_2507_14626.WithoutReplacementAS

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Fluctuations and Central Limit Theorems for Without-Replacement Elephant Random Walks

Formalizes Theorem 4.11 and Theorem 4.12 for the
without-replacement multiple-extraction elephant random walk (`\S\ref{subsec:without_results}` and
`\S\ref{subsec:proofs_without}`) across all three contraction regimes (`0 < τ < 1/2`, `τ = 1/2`,
and `τ > 1/2`), reusing `ConstantERWFluctuations`, `GrowingERWFluctuations`, and the
positive-contraction guarantees `tau_pos_of_driftPoly_criteria` and
`tau_pos_of_reinforcement_criteria`.

## Main declarations

* `Papers.arxiv_2507_14626.thm_main_7`, `Papers.arxiv_2507_14626.thm_main_7_of_criteria`:
  Theorem 4.11, subcritical almost-sure rate and critical/supercritical
  central limit theorems for constant sample size `k ≥ 1`.
* `Papers.arxiv_2507_14626.thm_main_8`, `Papers.arxiv_2507_14626.thm_main_8_lt_half_of_decay`,
  `Papers.arxiv_2507_14626.thm_main_8_of_criteria`: Theorem 4.12,
  fluctuation regimes and criteria for growing sample size `1 ≤ k(n) ≤ n` (`k(n) → ∞`).

## Source correspondence

* `Revision_first_draft.tex`:
  - `\label{thm:main_7}` (`\eqref{many_definitions_1}`–`\eqref{R_{n}_second_series_bound_1}`):
    `thm_main_7`, `thm_main_7_of_criteria`.
  - `\label{thm:main_8}` (`\eqref{many_definitions_2}`, `\eqref{R_{n}_split_2}`):
    `thm_main_8`, `thm_main_8_lt_half_of_decay`, `thm_main_8_of_criteria`.

## Formalization notes

* In `\label{thm:main_7}`, a unique fixed point `xStar ∈ [-1, 1]` of `H = driftPoly k p f` only
  guarantees `0 ≤ 1 - H'(xStar)`; `thm_main_7` states the sharp hypothesis `0 < 1 - H'(xStar)`
  (see `thm_main_2_inflection_fixedPoint_counterexample` in `ErrataCounterexamples.lean`), while
  `thm_main_7_of_criteria` derives `0 < 1 - H'(xStar)` without assuming it. In addition,
  `\label{thm:main_7}` implicitly inherits `p ∈ (0, 1) \ {1/2}` from `\S\ref{subsec:without}`.
* In `\label{thm:main_8}`, the corrected bias-decay hypothesis uses `DriftBiasDecay` (see
  `series_convergence_criterion_5_to_7_diverges` in `ErrataCounterexamples.lean`), and the
  hypergeometric `C^2` approximation uses `N₀ = max n₀ 2` (`2 ≤ n`, `1 ≤ k n ≤ n`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2507_14626

noncomputable section

/-! ### Continuity, Measurability, Bias-Decay, and Taylor Helpers -/

private lemma continuous_descPochhammer_smeval (j : ℕ) :
    Continuous (fun r : ℝ ↦ (descPochhammer ℤ j).smeval r) := by
  induction j with
  | zero =>
    have heq : (fun r : ℝ ↦ (descPochhammer ℤ 0).smeval r) = fun _ : ℝ ↦ (1 : ℝ) := by
      ext r; simp
    rw [heq]
    exact continuous_const
  | succ j ih =>
    have heq : (fun r : ℝ ↦ (descPochhammer ℤ (j + 1)).smeval r) =
        fun r ↦ (descPochhammer ℤ j).smeval r * (r - (j : ℝ)) := by
      ext r
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast]
      simp
    rw [heq]
    exact ih.mul (continuous_id.sub continuous_const)

private lemma continuous_ring_choose (j : ℕ) : Continuous (fun r : ℝ ↦ Ring.choose r j) := by
  rw [show (fun r : ℝ ↦ Ring.choose r j) =
      fun r ↦ ((j.factorial : ℝ)⁻¹ : ℝ) * (descPochhammer ℤ j).smeval r from
    funext fun r ↦ by rw [Ring.choose_eq_smul, smul_eq_mul]]
  exact continuous_const.mul (continuous_descPochhammer_smeval j)

private lemma measurable_hypergeomDrift (n k : ℕ) (p : ℝ) (f : ℝ → ℝ) :
    Measurable (hypergeomDrift n k p f) := by
  have heq : hypergeomDrift n k p f = fun x ↦
      2 * (n.choose k : ℝ)⁻¹ * ∑ i ∈ Finset.range (k + 1),
        reinforcementProb p f ((i : ℝ) / k) *
          Ring.choose ((n : ℝ) * (1 + x) / 2) i *
          Ring.choose ((n : ℝ) * (1 - x) / 2) (k - i) - 1 :=
    funext (hypergeomDrift_def n k p f)
  rw [heq]
  refine (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)).sub measurable_const
  have h1 : Continuous (fun x : ℝ ↦ Ring.choose ((n : ℝ) * (1 + x) / 2) i) :=
    (continuous_ring_choose i).comp (by fun_prop)
  have h2 : Continuous (fun x : ℝ ↦ Ring.choose ((n : ℝ) * (1 - x) / 2) (k - i)) :=
    (continuous_ring_choose (k - i)).comp (by fun_prop)
  exact ((continuous_const.mul h1).mul h2).measurable

private lemma driftBiasDecay_mono_start {n₀ n₁ : ℕ} (hn : n₀ ≤ n₁) {τ : ℝ} {b : ℕ → ℝ}
    (hb : DriftBiasDecay n₀ τ b) : DriftBiasDecay n₁ τ b := by
  rw [driftBiasDecay_def] at hb ⊢
  rcases hb with ⟨hb_nn, hb_lt, hb_eq, hb_gt⟩
  have hlog_ge1 : ∀ n : ℕ, 1 ≤ (n : ℝ) + 1 := fun n ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hinner_le : ∀ (p : ℝ) (i : ℕ),
      ∑ t ∈ Finset.Icc n₁ (i - 1), ((t : ℝ) + 1) ^ p * b t ≤
        ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ p * b t := fun p i ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hn) fun t ht _ ↦
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (hb_nn t (Finset.mem_Icc.mp ht).1)
  have hdouble_le : ∀ (q p : ℝ) (n : ℕ),
      ∑ i ∈ Finset.Icc n₁ n, ((i : ℝ) + 1) ^ q *
          ∑ t ∈ Finset.Icc n₁ (i - 1), ((t : ℝ) + 1) ^ p * b t ≤
        ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ q *
          ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ p * b t := fun q p n ↦ by
    calc ∑ i ∈ Finset.Icc n₁ n, ((i : ℝ) + 1) ^ q *
          ∑ t ∈ Finset.Icc n₁ (i - 1), ((t : ℝ) + 1) ^ p * b t
        ≤ ∑ i ∈ Finset.Icc n₁ n, ((i : ℝ) + 1) ^ q *
            ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ p * b t :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hinner_le p i) (Real.rpow_nonneg (by positivity) _)
      _ ≤ ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ q *
            ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ p * b t :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hn) fun i _ _ ↦
            mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (Finset.sum_nonneg fun t ht ↦
                mul_nonneg (Real.rpow_nonneg (by positivity) _)
                  (hb_nn t (Finset.mem_Icc.mp ht).1))
  refine ⟨fun n hn' ↦ hb_nn n (hn.trans hn'), fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · obtain ⟨hs1, κ, hκ1, hκ2, hs2⟩ := hb_lt hlt
    refine ⟨hs1, κ, hκ1, hκ2, Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) hs2⟩
    · exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Finset.sum_nonneg fun t ht ↦
          mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (hb_nn t (hn.trans (Finset.mem_Icc.mp ht).1)))
    · exact mul_le_mul_of_nonneg_left (hinner_le (2 * κ - 1) i)
        (Real.rpow_nonneg (by positivity) _)
  · obtain ⟨ht1, κ, hκ1, hκ2, ht2⟩ := hb_eq heq
    refine ⟨?_, κ, hκ1, hκ2, ?_⟩
    · refine squeeze_zero
        (fun n ↦ mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (hlog_ge1 n)) _)
          (Finset.sum_nonneg fun i hi ↦
            mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (hb_nn i (hn.trans (Finset.mem_Icc.mp hi).1))))
        (fun n ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hn) fun i hi _ ↦
            mul_nonneg (Real.rpow_nonneg (by positivity) _) (hb_nn i (Finset.mem_Icc.mp hi).1))
          (Real.rpow_nonneg (Real.log_nonneg (hlog_ge1 n)) _))
        ht1
    · refine squeeze_zero
        (fun n ↦ mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (hlog_ge1 n)) _)
          (Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (Finset.sum_nonneg fun t ht ↦
                mul_nonneg (Real.rpow_nonneg (by positivity) _)
                  (hb_nn t (hn.trans (Finset.mem_Icc.mp ht).1)))))
        (fun n ↦ mul_le_mul_of_nonneg_left (hdouble_le (-(1 / 2 : ℝ) - 2 * κ) (2 * κ - 1) n)
          (Real.rpow_nonneg (Real.log_nonneg (hlog_ge1 n)) _))
        ht2
  · obtain ⟨ht1, κ, hκ1, hκ2, ht2⟩ := hb_gt hgt
    refine ⟨?_, κ, hκ1, hκ2, ?_⟩
    · refine squeeze_zero
        (fun n ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Finset.sum_nonneg fun i hi ↦
            mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (hb_nn i (hn.trans (Finset.mem_Icc.mp hi).1))))
        (fun n ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hn) fun i hi _ ↦
            mul_nonneg (Real.rpow_nonneg (by positivity) _) (hb_nn i (Finset.mem_Icc.mp hi).1))
          (Real.rpow_nonneg (by positivity) _))
        ht1
    · refine squeeze_zero
        (fun n ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (Finset.sum_nonneg fun t ht ↦
                mul_nonneg (Real.rpow_nonneg (by positivity) _)
                  (hb_nn t (hn.trans (Finset.mem_Icc.mp ht).1)))))
        (fun n ↦ mul_le_mul_of_nonneg_left (hdouble_le (τ - 2 * κ - 1) (2 * κ - 1) n)
          (Real.rpow_nonneg (by positivity) _))
        ht2

private lemma walkPosition_div_eq_grid_clt {Ω : Type*} {X : ℕ → Ω → ℝ}
    (hX : ∀ n ω, X (n + 1) ω = 1 ∨ X (n + 1) ω = -1) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    let m := ((Finset.Icc 1 n).filter (fun j ↦ X j ω = 1)).card
    m ≤ n ∧ walkPosition X n ω / n = 2 * (m : ℝ) / n - 1 := by
  classical
  intro m
  have hm_le : m ≤ n := by
    calc m ≤ (Finset.Icc 1 n).card := Finset.card_filter_le _ _
      _ = n := by simp
  have hsum_add : (m : ℝ) +
      (((Finset.Icc 1 n).filter (fun j ↦ X j ω ≠ 1)).card : ℝ) = n := by
    simp only [m, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      ← Finset.sum_add_distrib]
    have h1 : ∀ j ∈ Finset.Icc 1 n,
        (if X j ω = 1 then (1 : ℝ) else 0) + (if X j ω ≠ 1 then (1 : ℝ) else 0) = 1 := by
      intro j _
      by_cases hj : X j ω = 1 <;> simp [hj]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_one]
  have hsum_sub : (m : ℝ) -
      (((Finset.Icc 1 n).filter (fun j ↦ X j ω ≠ 1)).card : ℝ) = walkPosition X n ω := by
    simp only [m, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      ← Finset.sum_sub_distrib, walkPosition_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hj1)
    rcases hX j' ω with h1 | hm1
    · simp [h1]
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp [hm1, hne]
  have hA : (m : ℝ) = (walkPosition X n ω + n) / 2 := by linarith
  have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨hm_le, ?_⟩
  rw [hA]
  field_simp [hnpos]
  ring

private lemma continuous_driftPoly_wclt (k : ℕ) (p : ℝ) (f : ℝ → ℝ) :
    Continuous (driftPoly k p f) := by
  have heq : driftPoly k p f =
      fun x ↦ (Polynomial.bernsteinOperator k (fun y ↦ 2 * reinforcementProb p f y - 1)).eval
        ((1 + x) / 2) := funext (driftPoly_eq_bernsteinOperator k p f)
  rw [heq]
  fun_prop

private lemma hasDerivAt_driftPoly_poly_wclt (k : ℕ) (p : ℝ) (f : ℝ → ℝ) :
    let P := Polynomial.bernsteinOperator k (fun y ↦ 2 * reinforcementProb p f y - 1)
    (∀ x : ℝ, HasDerivAt (driftPoly k p f) (P.derivative.eval ((1 + x) / 2) * (1 / 2)) x) ∧
    (∀ x : ℝ, HasDerivAt (deriv (driftPoly k p f))
      (P.derivative.derivative.eval ((1 + x) / 2) * (1 / 2) * (1 / 2)) x) := by
  intro P
  have heq : driftPoly k p f = fun x ↦ P.eval ((1 + x) / 2) :=
    funext (driftPoly_eq_bernsteinOperator k p f)
  have hd1 : ∀ x : ℝ,
      HasDerivAt (driftPoly k p f) (P.derivative.eval ((1 + x) / 2) * (1 / 2)) x := by
    intro x
    rw [heq]
    have h_inner : HasDerivAt (fun t : ℝ ↦ (1 + t) / 2) (1 / 2) x := by
      simpa using ((hasDerivAt_id x).const_add 1).div_const 2
    exact (P.hasDerivAt ((1 + x) / 2)).comp x h_inner
  have hderiv_eq : deriv (driftPoly k p f) =
      fun x ↦ P.derivative.eval ((1 + x) / 2) * (1 / 2) :=
    funext fun x ↦ (hd1 x).deriv
  refine ⟨hd1, fun x ↦ ?_⟩
  rw [hderiv_eq]
  have h_inner : HasDerivAt (fun t : ℝ ↦ (1 + t) / 2) (1 / 2) x := by
    simpa using ((hasDerivAt_id x).const_add 1).div_const 2
  exact ((P.derivative.hasDerivAt ((1 + x) / 2)).comp x h_inner).mul_const (1 / 2)

private lemma driftPoly_quadratic_remainder_Icc_wclt (k : ℕ) (p : ℝ) (f : ℝ → ℝ)
    {xStar τ : ℝ} (hxStar : xStar ∈ Icc (-1 : ℝ) 1) (hfix : driftPoly k p f xStar = xStar)
    (hτ : τ = 1 - deriv (driftPoly k p f) xStar) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ y ∈ Icc (-1 : ℝ) 1, |driftPoly k p f y - y + τ * (y - xStar)| ≤ M * (y - xStar) ^ 2 := by
  let P := Polynomial.bernsteinOperator k (fun y ↦ 2 * reinforcementProb p f y - 1)
  obtain ⟨hd1, hd2⟩ := hasDerivAt_driftPoly_poly_wclt k p f
  let g'' : ℝ → ℝ := fun x ↦ P.derivative.derivative.eval ((1 + x) / 2) * (1 / 2) * (1 / 2)
  have hg''_cont : Continuous g'' := by dsimp [g'']; fun_prop
  obtain ⟨M₂, hM₂_bnd⟩ :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hg''_cont.continuousOn
  have hM₂_nn : 0 ≤ M₂ :=
    (abs_nonneg (g'' 0)).trans
      (by simpa [Real.norm_eq_abs] using hM₂_bnd 0 ⟨by norm_num, zero_le_one⟩)
  have hg''_abs : ∀ x ∈ Icc (-1 : ℝ) 1, |g'' x| ≤ M₂ := fun x hx ↦ by
    simpa [Real.norm_eq_abs] using hM₂_bnd x hx
  refine ⟨M₂ / 2, by positivity, ?_⟩
  exact quadratic_taylor_remainder_Icc (g := driftPoly k p f) (g' := deriv (driftPoly k p f))
    (g'' := g'') hxStar hfix (by linarith)
    (fun x _ ↦ ((hd1 x).congr_deriv (hd1 x).deriv.symm).hasDerivWithinAt)
    (fun x _ ↦ (hd2 x).hasDerivWithinAt) hg''_abs

private lemma scaledReinforcement_quadratic_remainder_Icc_wclt {p : ℝ} {f f' f'' : ℝ → ℝ}
    {xStar τ M₂ : ℝ} (hxStar : xStar ∈ Icc (0 : ℝ) 1)
    (hfix : reinforcementProb p f xStar = xStar)
    (hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hf'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' t) (Icc 0 1) t)
    (hf''_bnd : ∀ t ∈ Icc (0 : ℝ) 1, |f'' t| ≤ M₂)
    (hτ : τ = 1 - (2 * p - 1) * f' xStar) :
    ∀ y ∈ Icc (-1 : ℝ) 1,
      |scaledReinforcement p f ((1 + y) / 2) - y + τ * (y - (2 * xStar - 1))| ≤
        (|2 * p - 1| * M₂ / 4) * (y - (2 * xStar - 1)) ^ 2 := by
  let G_inf : ℝ → ℝ := fun y ↦ scaledReinforcement p f ((1 + y) / 2)
  let G_inf' : ℝ → ℝ := fun y ↦ (2 * p - 1) * f' ((1 + y) / 2)
  let G_inf'' : ℝ → ℝ := fun y ↦ ((2 * p - 1) / 2) * f'' ((1 + y) / 2)
  let yStar : ℝ := 2 * xStar - 1
  have hyStar_mem : yStar ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hxStar.1], by linarith [hxStar.2]⟩
  have harg_star : (1 + yStar) / 2 = xStar := by dsimp [yStar]; ring
  have hG_fix : G_inf yStar = yStar := by
    dsimp [G_inf, yStar]; rw [harg_star, scaledReinforcement_def, hfix]
  have hG'_star : G_inf' yStar = 1 - τ := by
    dsimp [G_inf']; rw [harg_star, hτ]; ring
  have hmaps : MapsTo (fun y : ℝ ↦ (1 + y) / 2) (Icc (-1 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    intro y hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hinner : ∀ y ∈ Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ ↦ (1 + t) / 2) (1 / 2) (Icc (-1 : ℝ) 1) y := fun y _ ↦ by
    simpa using (((hasDerivAt_id y).const_add 1).div_const 2).hasDerivWithinAt
  have hG_eq : G_inf = fun y ↦ (2 * (2 * p - 1)) * f ((1 + y) / 2) + (2 * (1 - p) - 1) := by
    ext y; dsimp [G_inf]; rw [scaledReinforcement_def, reinforcementProb_apply]; ring
  have hderiv1 : ∀ y ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt G_inf (G_inf' y) (Icc (-1 : ℝ) 1) y := by
    intro y hy
    have hcomp := (hf_deriv ((1 + y) / 2) (hmaps hy)).comp y (hinner y hy) hmaps
    have hmul := (hcomp.const_mul (2 * (2 * p - 1))).add_const (2 * (1 - p) - 1)
    rw [hG_eq]
    refine hmul.congr_deriv ?_
    dsimp [G_inf']; ring
  have hderiv2 : ∀ y ∈ Icc (-1 : ℝ) 1,
      HasDerivWithinAt G_inf' (G_inf'' y) (Icc (-1 : ℝ) 1) y := by
    intro y hy
    have hcomp := (hf'_deriv ((1 + y) / 2) (hmaps hy)).comp y (hinner y hy) hmaps
    have hmul := hcomp.const_mul (2 * p - 1)
    refine hmul.congr_deriv ?_
    dsimp [G_inf'']; ring
  have hG''_bnd : ∀ y ∈ Icc (-1 : ℝ) 1, |G_inf'' y| ≤ |2 * p - 1| * M₂ / 2 := by
    intro y hy
    dsimp [G_inf'']
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |2 * p - 1| / 2 * |f'' ((1 + y) / 2)|
        ≤ |2 * p - 1| / 2 * M₂ :=
          mul_le_mul_of_nonneg_left (hf''_bnd ((1 + y) / 2) (hmaps hy)) (by positivity)
      _ = |2 * p - 1| * M₂ / 2 := by ring
  have hrem := quadratic_taylor_remainder_Icc hyStar_mem hG_fix hG'_star hderiv1 hderiv2 hG''_bnd
  intro y hy
  have hring : (|2 * p - 1| * M₂ / 2) / 2 = |2 * p - 1| * M₂ / 4 := by ring
  simpa only [G_inf, yStar, hring] using hrem y hy

/-! ### Theorem 4.11: Constant Sample Size without Replacement -/

/-- **Theorem 4.11** (`\label{thm:main_7}`, first part): for the without-replacement elephant
random walk with constant sample size `k ≥ 1` and `p ∈ (0, 1) \ {1/2}`, if `H = driftPoly k p f`
has a unique fixed point `xStar ∈ [-1, 1]` with `τ := 1 - H'(xStar) > 0`, then:
* `n^τ (S_n / n - xStar)` converges a.s. to a finite random variable when `τ < 1/2`;
* `√(n / log n) (S_n / n - xStar) →ᵈ N(0, 1 - xStar^2)` when `τ = 1/2`;
* `√n (S_n / n - xStar) →ᵈ N(0, (1 - xStar^2) / (2τ - 1))` when `τ > 1/2`. -/
theorem thm_main_7 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {k : ℕ} (hk : 1 ≤ k)
    {U : (n : ℕ) → Ω → (Fin k → ℕ)} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (_hp_half : p ≠ 1 / 2) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (h : IsWithoutReplacementERW P ℱ X k (fun _ ↦ k) U p q f)
    {xStar : ℝ} (hxStar_mem : xStar ∈ Icc (-1 : ℝ) 1)
    (hxStar_uniq : ∀ x ∈ Icc (-1 : ℝ) 1, driftPoly k p f x = x ↔ x = xStar)
    (hτ_pos : 0 < 1 - deriv (driftPoly k p f) xStar) :
    let τ := 1 - deriv (driftPoly k p f) xStar
    (τ < 1 / 2 → ∃ W : Ω → ℝ, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ τ * (walkPosition X n ω / n - xStar)) atTop (𝓝 (W ω))) ∧
    (τ = 1 / 2 → ∀ {Ω' : Type*} {_mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
      [IsProbabilityMeasure P'] {Z : Ω' → ℝ},
      HasLaw Z (gaussianReal 0 (1 - xStar ^ 2).toNNReal) P' →
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ Real.sqrt ((n : ℝ) / Real.log n) * (walkPosition X n ω / n - xStar))
        atTop Z (fun _ ↦ P) P') ∧
    (1 / 2 < τ → ∀ {Ω' : Type*} {_mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
      [IsProbabilityMeasure P'] {Z : Ω' → ℝ},
      HasLaw Z (gaussianReal 0 ((1 - xStar ^ 2) / (2 * τ - 1)).toNNReal) P' →
      TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n * (walkPosition X n ω / n - xStar))
        atTop Z (fun _ ↦ P) P') := by
  dsimp only
  set τ : ℝ := 1 - deriv (driftPoly k p f) xStar
  obtain ⟨hxStar_ioo, _⟩ :=
    driftDiff_attractor_of_unique_fixedPoint hk hp0 hp1 hf hxStar_mem hxStar_uniq
  have hfix : driftPoly k p f xStar = xStar := (hxStar_uniq xStar hxStar_mem).mpr rfl
  obtain ⟨M, hM_nn, hquad⟩ :=
    driftPoly_quadratic_remainder_Icc_wclt k p f hxStar_mem hfix rfl
  have hAS : ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 xStar) :=
    thm_main_5 hk hp0 hp1 hf h hxStar_mem hxStar_uniq
  let G : ℕ → ℝ → ℝ := fun n ↦ hypergeomDrift n k p f
  let G_inf : ℝ → ℝ := driftPoly k p f
  let b : ℕ → ℝ := fun n ↦ (4 * (k : ℝ)) / ((n : ℝ) + 1)
  have hG_meas : ∀ n ≥ k, Measurable (G n) := fun n _ ↦ measurable_hypergeomDrift n k p f
  have hcond : ∀ n ≥ k, P[X (n + 1) | ℱ n] =ᵐ[P] fun ω ↦ G n (walkPosition X n ω / n) :=
    fun n hn ↦ condExp_step_withoutReplacement h hn (hk.trans hn) hk hn
  have hG_diff : ∀ n ≥ k, ∀ ω,
      |G n (walkPosition X n ω / n) - G_inf (walkPosition X n ω / n)| ≤ b n := by
    intro n hn ω
    have hn1 : 1 ≤ n := hk.trans hn
    obtain ⟨hmn, hgrid⟩ := walkPosition_div_eq_grid_clt h.step_pm_one hn1 ω
    have hbd := abs_hypergeomDrift_sub_driftPoly_grid_le hn1 hk hn hmn hp0.le hp1.le hf
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn_ge : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have hrec : 2 * (k : ℝ) / n ≤ b n := by
      dsimp [b]
      rw [div_le_div_iff₀ hn_pos hn1_pos]
      nlinarith [mul_le_mul_of_nonneg_left hn_ge (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))]
    calc |G n (walkPosition X n ω / n) - G_inf (walkPosition X n ω / n)|
        = |hypergeomDrift n k p f
            (2 * (((Finset.Icc 1 n).filter (fun j ↦ X j ω = 1)).card : ℝ) / n - 1) -
            driftPoly k p f
            (2 * (((Finset.Icc 1 n).filter (fun j ↦ X j ω = 1)).card : ℝ) / n - 1)| := by
          dsimp [G, G_inf]; rw [hgrid]
      _ ≤ 2 * (k : ℝ) / n := hbd
      _ ≤ b n := hrec
  have hb_lim : Tendsto b atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    simpa only [b, div_eq_mul_inv, mul_zero] using hinv.const_mul (4 * (k : ℝ))
  have hb_decay : DriftBiasDecay k τ b := driftBiasDecay_of_inv_succ k hτ_pos (by positivity)
  have hH_cont : Continuous G_inf := continuous_driftPoly_wclt k p f
  refine ⟨fun hτ_lt ↦ ?_, fun hτ_eq _ _ _ _ _ hZ ↦ ?_, fun hτ_gt _ _ _ _ _ hZ ↦ ?_⟩
  · exact sa_rate_ae_of_lt_half hk hxStar_ioo hτ_pos hM_nn h.step_zero h.step_pm_one
      h.adapted_X hG_meas hcond hG_diff hb_lim hb_decay hH_cont.continuousAt hfix hquad hAS hτ_lt
  · rw [Real.toNNReal_of_nonneg (by nlinarith [hxStar_mem.1, hxStar_mem.2])] at hZ
    exact sa_clt_of_eq_half hk hxStar_ioo hτ_pos hM_nn h.step_zero h.step_pm_one
      h.adapted_X hG_meas hcond hG_diff hb_lim hb_decay hH_cont.continuousOn hfix hquad hAS hτ_eq
      hZ
  · rw [Real.toNNReal_of_nonneg
      (div_nonneg (by nlinarith [hxStar_mem.1, hxStar_mem.2]) (by linarith))] at hZ
    exact sa_clt_of_gt_half hk hxStar_ioo hτ_pos hM_nn h.step_zero h.step_pm_one
      h.adapted_X hG_meas hcond hG_diff hb_lim hb_decay hH_cont.continuousOn hfix hquad hAS hτ_gt
      hZ

/-- **Theorem 4.11** (`\label{thm:main_7}`, second part): under any of `(B1)` strictly decreasing
`H`, `(B2)` strictly convex or strictly concave `H`, or `(B3)` contracting `H`, there exists a
unique fixed point `xStar ∈ (-1, 1)` with `τ := 1 - H'(xStar) > 0` satisfying all three fluctuation
regimes of Theorem 4.11. -/
theorem thm_main_7_of_criteria {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {k : ℕ} (hk : 1 ≤ k)
    {U : (n : ℕ) → Ω → (Fin k → ℕ)} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp_half : p ≠ 1 / 2) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (h : IsWithoutReplacementERW P ℱ X k (fun _ ↦ k) U p q f)
    (hcrit :
      StrictAntiOn (driftPoly k p f) (Icc (-1 : ℝ) 1) ∨
      (StrictConvexOn ℝ (Icc (-1 : ℝ) 1) (driftPoly k p f) ∨
        StrictConcaveOn ℝ (Icc (-1 : ℝ) 1) (driftPoly k p f)) ∨
      ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
        |driftPoly k p f x - driftPoly k p f y| ≤ c * |x - y|) :
    ∃ xStar ∈ Ioo (-1 : ℝ) 1,
      (∀ x ∈ Icc (-1 : ℝ) 1, driftPoly k p f x = x ↔ x = xStar) ∧
      0 < 1 - deriv (driftPoly k p f) xStar ∧
      ConstantERWFluctuations P X xStar (1 - deriv (driftPoly k p f) xStar) := by
  obtain ⟨xStar, hxStar_ioo, hxStar_uniq, hτ_pos⟩ :=
    tau_pos_of_driftPoly_criteria hk hp0 hp1 hf hcrit
  have h7 := thm_main_7 hk hp0 hp1 hp_half hf h (Ioo_subset_Icc_self hxStar_ioo) hxStar_uniq hτ_pos
  exact ⟨xStar, hxStar_ioo, hxStar_uniq, hτ_pos, h7.1, h7.2.1, h7.2.2⟩

/-! ### Theorem 4.12: Growing Sample Sizes without Replacement -/

/-- **Theorem 4.12**: for the without-replacement elephant random walk
with growing sample size `1 ≤ k(n) ≤ n` (`k(n) → ∞`), `f ∈ C^2[0, 1]`, and unique fixed point
`xStar ∈ [0, 1]` of `g = reinforcementProb p f` with `τ := 1 - g'(xStar) > 0`, under the unified
bias-decay condition `DriftBiasDecay 1 τ (fun n ↦ (k n)⁻¹)` and `(F4)`
(`∑ (n + 1)⁻¹ (k n)⁻¹ < ∞`), we have:
* `n^τ (S_n / n - (2 xStar - 1))` converges a.s. when `τ < 1/2`;
* `√(n / log n) (S_n / n - (2 xStar - 1)) →ᵈ N(0, 4 xStar (1 - xStar))` when `τ = 1/2`;
* `√n (S_n / n - (2 xStar - 1)) →ᵈ N(0, 4 xStar (1 - xStar) / (2τ - 1))` when `τ > 1/2`. -/
theorem thm_main_8 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {k : ℕ → ℕ}
    (hk : ∀ n ≥ n₀, 1 ≤ k n ∧ k n ≤ n) (hk_top : Tendsto k atTop atTop)
    {U : (n : ℕ) → Ω → (Fin (k n) → ℕ)} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (_hp_half : p ≠ 1 / 2) {f f' f'' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hf'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' t) (Icc 0 1) t)
    (hf''_cont : ContinuousOn f'' (Icc 0 1))
    (h : IsWithoutReplacementERW P ℱ X n₀ k U p q f)
    {xStar : ℝ} (hxStar_mem : xStar ∈ Icc (0 : ℝ) 1)
    (hxStar_uniq : ∀ x ∈ Icc (0 : ℝ) 1, reinforcementProb p f x = x ↔ x = xStar)
    (hτ_pos : 0 < 1 - (2 * p - 1) * f' xStar)
    (hb_decay : DriftBiasDecay 1 (1 - (2 * p - 1) * f' xStar) (fun n ↦ (k n : ℝ)⁻¹))
    (hF4 : Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * (k n : ℝ)⁻¹)) :
    let τ := 1 - (2 * p - 1) * f' xStar
    let yStar := 2 * xStar - 1
    (τ < 1 / 2 → ∃ W : Ω → ℝ, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ τ * (walkPosition X n ω / n - yStar)) atTop (𝓝 (W ω))) ∧
    (τ = 1 / 2 → ∀ {Ω' : Type*} {_mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
      [IsProbabilityMeasure P'] {Z : Ω' → ℝ},
      HasLaw Z (gaussianReal 0 (4 * xStar * (1 - xStar)).toNNReal) P' →
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ Real.sqrt ((n : ℝ) / Real.log n) * (walkPosition X n ω / n - yStar))
        atTop Z (fun _ ↦ P) P') ∧
    (1 / 2 < τ → ∀ {Ω' : Type*} {_mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
      [IsProbabilityMeasure P'] {Z : Ω' → ℝ},
      HasLaw Z (gaussianReal 0 (4 * xStar * (1 - xStar) / (2 * τ - 1)).toNNReal) P' →
      TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n * (walkPosition X n ω / n - yStar))
        atTop Z (fun _ ↦ P) P') := by
  dsimp only
  set τ : ℝ := 1 - (2 * p - 1) * f' xStar
  set yStar : ℝ := 2 * xStar - 1
  have hf_cont : ContinuousOn f (Icc 0 1) := fun t ht ↦ (hf_deriv t ht).continuousWithinAt
  obtain ⟨_, hyStar_ioo, _⟩ :=
    limitDrift_attractor_of_unique_fixedPoint hp0 hp1 hf_cont hf hxStar_mem hxStar_uniq
  obtain ⟨M₂, hM₂_bnd⟩ := isCompact_Icc.exists_bound_of_continuousOn hf''_cont
  have hM₂_nn : 0 ≤ M₂ :=
    (abs_nonneg (f'' 0)).trans
      (by simpa [Real.norm_eq_abs] using hM₂_bnd 0 ⟨le_rfl, zero_le_one⟩)
  have hf''_abs : ∀ t ∈ Icc (0 : ℝ) 1, |f'' t| ≤ M₂ := fun t ht ↦ by
    simpa [Real.norm_eq_abs] using hM₂_bnd t ht
  have hAS : ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 yStar) :=
    thm_main_6 hn₀ hk hp0 hp1 hf_cont hf (Or.inl ⟨f', f'', hf_deriv, hf'_deriv, hf''_cont, hF4⟩)
      h hxStar_mem hxStar_uniq
  let N₀ : ℕ := max n₀ 2
  have hN₀1 : 1 ≤ N₀ := by omega
  have hn₀N₀ : n₀ ≤ N₀ := le_max_left n₀ 2
  have h2N₀ : 2 ≤ N₀ := le_max_right n₀ 2
  let G : ℕ → ℝ → ℝ := fun n ↦ hypergeomDrift n (k n) p f
  let G_inf : ℝ → ℝ := fun y ↦ scaledReinforcement p f ((1 + y) / 2)
  let M_quad : ℝ := (3 / 4 : ℝ) * |2 * p - 1| * M₂
  let b : ℕ → ℝ := fun n ↦ M_quad * (k n : ℝ)⁻¹
  have hM_quad : 0 ≤ M_quad := by positivity
  have hG_meas : ∀ n ≥ N₀, Measurable (G n) := fun n _ ↦ measurable_hypergeomDrift n (k n) p f
  have hcond : ∀ n ≥ N₀, P[X (n + 1) | ℱ n] =ᵐ[P] fun ω ↦ G n (walkPosition X n ω / n) := by
    intro n hn
    have hn₀' : n₀ ≤ n := hn₀N₀.trans hn
    have hn1' : 1 ≤ n := hn₀.trans hn₀'
    obtain ⟨hk1', hkn'⟩ := hk n hn₀'
    exact condExp_step_withoutReplacement h hn₀' hn1' hk1' hkn'
  have hG_diff : ∀ n ≥ N₀, ∀ ω,
      |G n (walkPosition X n ω / n) - G_inf (walkPosition X n ω / n)| ≤ b n := by
    intro n hn ω
    have hn2 : 2 ≤ n := h2N₀.trans hn
    have hn₀' : n₀ ≤ n := hn₀N₀.trans hn
    have hn1 : 1 ≤ n := by omega
    obtain ⟨hk1, hkn⟩ := hk n hn₀'
    obtain ⟨hmn, hgrid⟩ := walkPosition_div_eq_grid_clt h.step_pm_one hn1 ω
    have hbd := abs_hypergeomDrift_sub_scaledReinforcement_grid_le_div hn2 hk1 hkn hmn p
      hf_deriv hf'_deriv hf''_cont hf''_abs
    calc |G n (walkPosition X n ω / n) - G_inf (walkPosition X n ω / n)|
        = |hypergeomDrift n (k n) p f
            (2 * (((Finset.Icc 1 n).filter (fun j ↦ X j ω = 1)).card : ℝ) / n - 1) -
            scaledReinforcement p f
            ((1 + (2 * (((Finset.Icc 1 n).filter (fun j ↦ X j ω = 1)).card : ℝ) / n - 1)) /
              2)| := by
          dsimp [G, G_inf]; rw [hgrid]
      _ ≤ (3 / 4 : ℝ) * |2 * p - 1| * M₂ / (k n) := hbd
      _ = b n := by dsimp [b, M_quad]; ring
  have hb_lim : Tendsto b atTop (𝓝 0) := by
    have hinv : Tendsto (fun n ↦ (k n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hk_top)
    simpa only [mul_zero] using hinv.const_mul M_quad
  have hb_decay' : DriftBiasDecay N₀ τ b :=
    driftBiasDecay_mono_start hN₀1 (driftBiasDecay_mul_const 1 hτ_pos hM_quad hb_decay)
  have hGinf_contOn : ContinuousOn G_inf (Icc (-1) 1) := by
    dsimp [G_inf]
    have harg : Continuous (fun y : ℝ ↦ (1 + y) / 2) := by fun_prop
    have hf_comp : ContinuousOn (fun y ↦ f ((1 + y) / 2)) (Icc (-1) 1) :=
      hf_cont.comp harg.continuousOn fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [show (fun y ↦ scaledReinforcement p f ((1 + y) / 2)) =
        fun y ↦ 2 * ((2 * p - 1) * f ((1 + y) / 2) + (1 - p)) - 1 from
      funext fun y ↦ by rw [scaledReinforcement_def, reinforcementProb_apply]]
    exact ((continuousOn_const.mul ((continuousOn_const.mul hf_comp).add continuousOn_const)).sub
      continuousOn_const)
  have hfix : reinforcementProb p f xStar = xStar := (hxStar_uniq xStar hxStar_mem).mpr rfl
  have hGinf_fix : G_inf yStar = yStar := by
    dsimp [G_inf, yStar]
    rw [show (1 + (2 * xStar - 1)) / 2 = xStar by ring, scaledReinforcement_def, hfix]
  have hGinf_quad : ∀ y ∈ Icc (-1 : ℝ) 1,
      |G_inf y - y + τ * (y - yStar)| ≤ M_quad * (y - yStar) ^ 2 := fun y hy ↦ by
    have hrem := scaledReinforcement_quadratic_remainder_Icc_wclt hxStar_mem hfix hf_deriv hf'_deriv
      hf''_abs rfl y hy
    have hcoeff_le : |2 * p - 1| * M₂ / 4 ≤ M_quad := by
      dsimp [M_quad]
      nlinarith [mul_nonneg (abs_nonneg (2 * p - 1)) hM₂_nn]
    exact hrem.trans (mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg _))
  refine ⟨fun hτ_lt ↦ ?_, fun hτ_eq _ _ _ _ _ hZ ↦ ?_, fun hτ_gt _ _ _ _ _ hZ ↦ ?_⟩
  · exact sa_rate_ae_of_lt_half hN₀1 hyStar_ioo hτ_pos hM_quad h.step_zero h.step_pm_one
      h.adapted_X hG_meas hcond hG_diff hb_lim hb_decay'
      (hGinf_contOn.continuousAt (Icc_mem_nhds hyStar_ioo.1 hyStar_ioo.2)) hGinf_fix hGinf_quad hAS
      hτ_lt
  · have hv_eq : (4 * xStar * (1 - xStar)).toNNReal =
        ⟨1 - yStar ^ 2, by nlinarith [hyStar_ioo.1, hyStar_ioo.2]⟩ := by
      rw [Real.toNNReal_of_nonneg (by nlinarith [hxStar_mem.1, hxStar_mem.2])]
      exact Subtype.ext (by dsimp [yStar]; ring)
    rw [hv_eq] at hZ
    exact sa_clt_of_eq_half hN₀1 hyStar_ioo hτ_pos hM_quad h.step_zero h.step_pm_one
      h.adapted_X hG_meas hcond hG_diff hb_lim hb_decay' hGinf_contOn hGinf_fix hGinf_quad hAS
      hτ_eq hZ
  · have hv_eq : (4 * xStar * (1 - xStar) / (2 * τ - 1)).toNNReal =
        ⟨(1 - yStar ^ 2) / (2 * τ - 1),
          div_nonneg (by nlinarith [hyStar_ioo.1, hyStar_ioo.2]) (by linarith)⟩ := by
      rw [Real.toNNReal_of_nonneg
        (div_nonneg (by nlinarith [hxStar_mem.1, hxStar_mem.2]) (by linarith))]
      exact Subtype.ext (by dsimp [yStar]; ring)
    rw [hv_eq] at hZ
    exact sa_clt_of_gt_half hN₀1 hyStar_ioo hτ_pos hM_quad h.step_zero h.step_pm_one
      h.adapted_X hG_meas hcond hG_diff hb_lim hb_decay' hGinf_contOn hGinf_fix hGinf_quad hAS
      hτ_gt hZ

/-- Subcritical case of Theorem 4.12 (`0 < τ < 1/2`): the first criterion of
`DriftBiasDecay 1 τ` already implies `(F4)` (`Summable (fun n ↦ ((n : ℝ) + 1)⁻¹ * (k n : ℝ)⁻¹)`),
yielding the subcritical almost-sure convergence rate without assuming `(F4)` separately. -/
theorem thm_main_8_lt_half_of_decay {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {k : ℕ → ℕ}
    (hk : ∀ n ≥ n₀, 1 ≤ k n ∧ k n ≤ n) (hk_top : Tendsto k atTop atTop)
    {U : (n : ℕ) → Ω → (Fin (k n) → ℕ)} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp_half : p ≠ 1 / 2) {f f' f'' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hf'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' t) (Icc 0 1) t)
    (hf''_cont : ContinuousOn f'' (Icc 0 1))
    (h : IsWithoutReplacementERW P ℱ X n₀ k U p q f)
    {xStar : ℝ} (hxStar_mem : xStar ∈ Icc (0 : ℝ) 1)
    (hxStar_uniq : ∀ x ∈ Icc (0 : ℝ) 1, reinforcementProb p f x = x ↔ x = xStar)
    (hτ_pos : 0 < 1 - (2 * p - 1) * f' xStar)
    (hτ_lt : 1 - (2 * p - 1) * f' xStar < 1 / 2)
    (hb_decay : DriftBiasDecay 1 (1 - (2 * p - 1) * f' xStar) (fun n ↦ (k n : ℝ)⁻¹)) :
    ∃ W : Ω → ℝ, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - (2 * p - 1) * f' xStar) *
        (walkPosition X n ω / n - (2 * xStar - 1))) atTop (𝓝 (W ω)) :=
  (thm_main_8.{_, 0, 0} hn₀ hk hk_top hp0 hp1 hp_half hf hf_deriv hf'_deriv hf''_cont h
    hxStar_mem hxStar_uniq hτ_pos hb_decay
    (summable_inv_succ_of_driftBiasDecay_lt_half hτ_pos hτ_lt hb_decay)).1 hτ_lt

/-- Theorem 4.12 under criteria `(G1)`–`(G3)`: there exists a unique fixed
point `xStar ∈ (0, 1)` with `τ := 1 - (2p - 1) f'(xStar) > 0` such that if
`DriftBiasDecay 1 τ (fun n ↦ (k n)⁻¹)` holds at `xStar`, all three fluctuation regimes hold. -/
theorem thm_main_8_of_criteria {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {k : ℕ → ℕ}
    (hk : ∀ n ≥ n₀, 1 ≤ k n ∧ k n ≤ n) (hk_top : Tendsto k atTop atTop)
    {U : (n : ℕ) → Ω → (Fin (k n) → ℕ)} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp_half : p ≠ 1 / 2) {f f' f'' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hf'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' t) (Icc 0 1) t)
    (hf''_cont : ContinuousOn f'' (Icc 0 1))
    (h : IsWithoutReplacementERW P ℱ X n₀ k U p q f)
    (hF4 : Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * (k n : ℝ)⁻¹))
    (hG :
      ((1 / 2 < p ∧ StrictAntiOn f (Icc 0 1)) ∨ (p < 1 / 2 ∧ StrictMonoOn f (Icc 0 1))) ∨
      (StrictConvexOn ℝ (Icc (0 : ℝ) 1) f ∨ StrictConcaveOn ℝ (Icc (0 : ℝ) 1) f) ∨
      ∃ c : ℝ, 0 ≤ c ∧ c * |2 * p - 1| < 1 ∧
        ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ c * |x - y|) :
    ∃ xStar ∈ Ioo (0 : ℝ) 1,
      (∀ x ∈ Icc (0 : ℝ) 1, reinforcementProb p f x = x ↔ x = xStar) ∧
      0 < 1 - (2 * p - 1) * f' xStar ∧
      (DriftBiasDecay 1 (1 - (2 * p - 1) * f' xStar) (fun n ↦ (k n : ℝ)⁻¹) →
        GrowingERWFluctuations P X xStar (1 - (2 * p - 1) * f' xStar)) := by
  obtain ⟨xStar, hxStar_ioo, hxStar_uniq, hτ_pos⟩ :=
    tau_pos_of_reinforcement_criteria hp0 hp1 hp_half hf hf_deriv hG
  refine ⟨xStar, hxStar_ioo, hxStar_uniq, hτ_pos, fun hb_decay ↦ ?_⟩
  have h8 := thm_main_8 hn₀ hk hk_top hp0 hp1 hp_half hf hf_deriv hf'_deriv hf''_cont h
    (Ioo_subset_Icc_self hxStar_ioo) hxStar_uniq hτ_pos hb_decay hF4
  exact ⟨h8.1, h8.2.1, h8.2.2⟩

end

end Papers.arxiv_2507_14626
