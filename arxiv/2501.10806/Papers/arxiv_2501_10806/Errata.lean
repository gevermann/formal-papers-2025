module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Chandak, "Nonexpansive Mappings
   in Two-Time-Scale Stochastic Approximation: Finite-Time Analysis", arXiv:2501.10806,
   https://arxiv.org/abs/2501.10806, DOI: https://doi.org/10.1137/25m1725000. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Formalization Notes and Sharpness Counterexamples for Non-Expansive Two-Time-Scale SA

This module collects complete counterexamples proved under standard Lean axioms documenting the
statement discrepancies identified in `article_arXiv.tex`, together
with sharpness witnesses for step-size positivity and full-row-rank hypotheses.

## Main declarations

* `Papers.arxiv_2501_10806.erratum_gamma2_div_zero_at_mu_zero`: when the contraction factor is
  `μ = 0` (valid in `0 ≤ μ < 1`), the source's denominator `μ * α` in `γ₂` vanishes while the
  repaired denominator `(1 - μ) * α` remains strictly positive.
* `Papers.arxiv_2501_10806.erratum_gamma2_sum_prod_bound_fails`: concrete parameter choice
  `a = 3 / 4`, `α = 1 / 2`, `K₁ = 256`, `μ = 399 / 400` satisfying the source's `γ₂` threshold
  `(2 * a / (μ * α)) ^ (1 / (1 - a)) ≤ K₁` for which the claimed geometric-sum bound
  `∑_{i=0}^{k-1} α_i^2 ∏_{j=i+1}^{k-1} (1 - (1 - μ) α_j) ≤ (2 / (1 - μ)) α_k` fails strictly at
  `k = 100 ^ 4 - 256`.
* `Papers.arxiv_2501_10806.erratum_gradient_zero_beta_fails`: sharpness witness showing that
  with `β = 0` (if positivity `β > 0` is omitted in `\label{assu:grad-all}`), the iterates stay
  stuck at `y_k = 1` with `‖∇J(y_k)‖^2 = 1`, refuting any `O((1 + log(k + 1)) / (k + 1)^(1 - b))`
  decay bound.
* `Papers.arxiv_2501_10806.erratum_gradient_LJ_formula_fails`,
  `Papers.arxiv_2501_10806.erratum_gradient_LJ_formula_fails_pos`: counterexamples (both at
  `L = 0, μ = 0` and at strictly positive `L = 1 / 2, μ = 1 / 4` with `J(y) = (3 / 4) * y ^ 2`)
  showing that `∇J(y) = y - g(x*(y), y)` has Lipschitz constant strictly exceeding the source
  formula `L * (L_0 + 1)` (which omits the `+ 1` from `- y`).
* `Papers.arxiv_2501_10806.erratum_minimax_no_saddle_point`: `H(x, y) = -(1 / 2) * x ^ 2 + y` on
  `[-1, 1] × ℝ` is `1`-smooth, `1`-strongly concave in `x`, and convex in `y` with convex bounded
  `X = [-1, 1]`, yet has no saddle point and satisfies `∇Φ(y) = 1` everywhere.
* `Papers.arxiv_2501_10806.erratum_minimax_constrained_vs_unconstrained_envelope`:
  `H(x, y) = -(1 / 2) * (x - 2) ^ 2 + (x - 1) * y` on `[-1, 1] × ℝ` has unique constrained saddle
  point `(1, 0)` where the constrained envelope has derivative `0`, while the unconstrained
  envelope `Φ(y) = max_{x ∈ ℝ} H(x, y) = (1 / 2) * y ^ 2 + y` has derivative `1 ≠ 0` at `y = 0`.
* `Papers.arxiv_2501_10806.skewMatrix2`, `Papers.arxiv_2501_10806.skewMatrix2_def`,
  `Papers.arxiv_2501_10806.skewMatrix2_apply`: the `2 × 2` skew-symmetric matrix
  `[[0, -1], [1, 0]]` and its entrywise API.
* `Papers.arxiv_2501_10806.erratum_linear_nonsymmetric_psd_not_cocoercive`: `skewMatrix2` is
  non-zero and positive semidefinite in the quadratic-form sense `0 ≤ ⟪Δ y, y⟫`, yet is not
  `c`-cocoercive for any `c > 0`, and `y ↦ y - γ Δ y` fails to be non-expansive for every `γ > 0`.
* `Papers.arxiv_2501_10806.sharpness_lagrangian_rank_deficient_not_strongly_monotone`: for
  `H₀(x) = -(1 / 2) * x ^ 2` and rank-deficient `A = 0`, `λ ↦ -A (x*(λ))` is identically `0` and
  hence not `c`-strongly monotone for any `c > 0`.

## Source correspondence

* `\label{thm:main}`, Section 2 (line 175) and Appendix A.4 (line 739) of
  `article_arXiv.tex`:
  `erratum_gamma2_div_zero_at_mu_zero`, `erratum_gamma2_sum_prod_bound_fails`.
* `\label{assu:grad-all}`, `\label{thm:gradient}` (lines 311–325), and Appendix C (line 1045):
  `erratum_gradient_zero_beta_fails`, `erratum_gradient_LJ_formula_fails`,
  `erratum_gradient_LJ_formula_fails_pos`.
* `\label{assu:minimax}`, `\label{coro:minimax}` (lines 344–350), and Appendix D.1
  (lines 1143–1158): `erratum_minimax_no_saddle_point`,
  `erratum_minimax_constrained_vs_unconstrained_envelope`.
* `\label{assu:linear}`, `\label{coro:linear}` (lines 367–379), and Appendix D.2
  (lines 1161–1164): `skewMatrix2`, `erratum_linear_nonsymmetric_psd_not_cocoercive`.
* `\label{lemma:Lagrangian}` (lines 412–418):
  `sharpness_lagrangian_rank_deficient_not_strongly_monotone`.

## Formalization Notes

This module is the formal errata and counterexample companion for `Papers/arxiv-2501.10806` (see
`README.md#formalization-notes`). Every theorem in this file records a verified statement
discrepancy or sharpness witness against `article_arXiv.tex`.
-/

public section

open scoped InnerProductSpace Real

namespace Papers.arxiv_2501_10806

/-! ### Private algebraic helpers for Erratum 1 -/

private lemma bernoulli_prod_one_sub {ι : Type*} (s : Finset ι) {c : ι → ℝ}
    (hc0 : ∀ i ∈ s, 0 ≤ c i) (hc1 : ∀ i ∈ s, c i ≤ 1) :
    1 - ∑ i ∈ s, c i ≤ ∏ i ∈ s, (1 - c i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    have ha0 : 0 ≤ c a := hc0 a (Finset.mem_insert_self a t)
    have ha1 : c a ≤ 1 := hc1 a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ c i := fun i hi ↦ hc0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∀ i ∈ t, c i ≤ 1 := fun i hi ↦ hc1 i (Finset.mem_insert_of_mem hi)
    have hsum_nonneg : 0 ≤ ∑ i ∈ t, c i := Finset.sum_nonneg ht0
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hstep : (1 - c a) * (1 - ∑ i ∈ t, c i) ≤ (1 - c a) * ∏ i ∈ t, (1 - c i) :=
      mul_le_mul_of_nonneg_left (ih ht0 ht1) (by linarith)
    nlinarith

private lemma inv_rpow_three_fourths_le_four_mul_diff (m : ℕ) (hm : 1 ≤ m) :
    ((m : ℝ) ^ ((3 : ℝ) / 4))⁻¹ ≤
      4 * (((m : ℝ) ^ ((1 : ℝ) / 4)) - (((m - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4))) := by
  set u : ℝ := (m : ℝ) ^ ((1 : ℝ) / 4)
  set v : ℝ := ((m - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hm1_nonneg : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hm_pos _
  have hv_nonneg : 0 ≤ v := Real.rpow_nonneg hm1_nonneg _
  have hvu : v ≤ u := by
    apply Real.rpow_le_rpow hm1_nonneg
    · exact_mod_cast Nat.sub_le m 1
    · norm_num
  have hu4 : u ^ 4 = (m : ℝ) := by
    rw [← Real.rpow_natCast u 4, ← Real.rpow_mul hm_pos.le]
    norm_num
  have hv4 : v ^ 4 = ((m - 1 : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast v 4, ← Real.rpow_mul hm1_nonneg]
    norm_num
  have hdiff4 : u ^ 4 - v ^ 4 = 1 := by
    rw [hu4, hv4, Nat.cast_sub hm, Nat.cast_one]
    ring
  have hpoly : u ^ 4 - v ^ 4 ≤ 4 * u ^ 3 * (u - v) := by
    have hfac : u ^ 4 - v ^ 4 = (u - v) * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3) := by ring
    have hsum_le : u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3 ≤ 4 * u ^ 3 := by
      have h1 : u ^ 2 * v ≤ u ^ 3 := by nlinarith
      have h2 : u * v ^ 2 ≤ u ^ 3 := by nlinarith
      have h3 : v ^ 3 ≤ u ^ 3 := by nlinarith
      linarith
    have hsub_nonneg : 0 ≤ u - v := sub_nonneg.mpr hvu
    calc
      u ^ 4 - v ^ 4 = (u - v) * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3) := hfac
      _ ≤ (u - v) * (4 * u ^ 3) := mul_le_mul_of_nonneg_left hsum_le hsub_nonneg
      _ = 4 * u ^ 3 * (u - v) := by ring
  have hu3 : u ^ 3 = (m : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hm_pos.le]
    norm_num
  have hu3_pos : 0 < u ^ 3 := pow_pos hu_pos 3
  rw [← hu3, inv_le_iff_one_le_mul₀ hu3_pos]
  linarith

private lemma rpow_fourth_of_pow_four {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 4) ^ ((1 : ℝ) / 4) = x := by
  rw [← Real.rpow_natCast x 4, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_three_fourths_of_pow_four {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 4) ^ ((3 : ℝ) / 4) = x ^ 3 := by
  rw [← Real.rpow_natCast x 4, ← Real.rpow_mul hx]
  norm_num

/-! ### Erratum 1: `γ₂` uses `μ` instead of `1 - μ` -/

/-- At contraction factor `μ = 0` (which satisfies `0 ≤ μ < 1`, e.g., for the constant map
`f(x, y) = 0`), the source's denominator `μ * α` in the threshold `γ₂` vanishes for every
`α > 0`, whereas the repaired denominator `(1 - μ) * α` is strictly positive. -/
theorem erratum_gamma2_div_zero_at_mu_zero (α : ℝ) (hα : 0 < α) :
    let μ : ℝ := 0
    (0 ≤ μ ∧ μ < 1) ∧ μ * α = 0 ∧ 0 < (1 - μ) * α := by
  refine ⟨⟨le_rfl, by norm_num⟩, by ring, ?_⟩
  linarith

/-- Concrete counterexample to the step-size threshold `γ₂` in Section 2 and Appendix A.4 of the
source paper. With `a = 3 / 4`, `α = 1 / 2`, `K₁ = 256`, and `μ = 399 / 400`, all step-size and
contraction hypotheses hold and `K₁` satisfies the source's literal threshold
`(2 * a / (μ * α)) ^ (1 / (1 - a)) ≤ K₁`, yet for `s = ProbabilityTheory.polyStepSize α K₁ a` at
`k = 100 ^ 4 - 256`, the claimed bound
`∑_{i=0}^{k-1} s(i)^2 ∏_{j=i+1}^{k-1} (1 - (1 - μ) s(j)) ≤ (2 / (1 - μ)) s(k)` fails strictly. -/
theorem erratum_gamma2_sum_prod_bound_fails :
    let a : ℝ := 3 / 4
    let α : ℝ := 1 / 2
    let K₁ : ℝ := 256
    let μ : ℝ := 399 / 400
    let s : ℕ → ℝ := ProbabilityTheory.polyStepSize α K₁ a
    let k : ℕ := 100 ^ 4 - 256
    (1 / 2 < a ∧ a < 1 ∧ 0 < α ∧ α ≤ 1 / 2 ∧ 1 ≤ K₁ ∧ 0 ≤ μ ∧ μ < 1) ∧
      (2 * a / (μ * α)) ^ (1 / (1 - a)) ≤ K₁ ∧
      (2 / (1 - μ)) * s k <
        ∑ i ∈ Finset.range k,
          s i ^ 2 * ∏ j ∈ Finset.Ico (i + 1) k, (1 - (1 - μ) * s j) := by
  intro a α K₁ μ s k
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [a, α, K₁, μ]
    norm_num
  · dsimp only [a, α, K₁, μ]
    have hexp : (1 : ℝ) / (1 - (3 : ℝ) / 4) = (4 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    norm_num
  · have hk_eq : k + 256 = 100 ^ 4 := by decide
    have hk_ge : 256 ≤ k := by decide
    have hK₁_pos : (0 : ℝ) < K₁ := by norm_num [K₁]
    have hs_pos : ∀ j : ℕ, 0 < s j := fun j ↦
      ProbabilityTheory.polyStepSize_pos (by norm_num [α]) hK₁_pos j
    have hs_nonneg : ∀ j : ℕ, 0 ≤ s j := fun j ↦ (hs_pos j).le
    have hμ'_pos : (0 : ℝ) < 1 - μ := by norm_num [μ]
    -- Step 1: Bound `∑ j ∈ Finset.range k, s j ≤ 200` via telescoping `u^4 - v^4 ≤ 4 u^3 (u - v)`.
    have hsum_s_le : ∑ j ∈ Finset.range k, s j ≤ 200 := by
      have hterm : ∀ j : ℕ,
          s j ≤ 2 * ((((j + 256 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) -
            (((j + 255 : ℕ) : ℝ) ^ ((1 : ℝ) / 4))) := by
        intro j
        have hstep := inv_rpow_three_fourths_le_four_mul_diff (j + 256) (by omega)
        have hsub : j + 256 - 1 = j + 255 := by omega
        rw [hsub] at hstep
        have hsj : s j = (1 / 2) * (((j + 256 : ℕ) : ℝ) ^ ((3 : ℝ) / 4))⁻¹ := by
          simp only [s, ProbabilityTheory.polyStepSize_apply, α, K₁, a, div_eq_mul_inv]
          push_cast
          norm_num
        rw [hsj]
        linarith
      have htele :
          ∑ j ∈ Finset.range k,
            ((((j + 256 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) -
              (((j + 255 : ℕ) : ℝ) ^ ((1 : ℝ) / 4))) =
            (((k + 255 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) - ((255 : ℝ) ^ ((1 : ℝ) / 4)) := by
        have h := Finset.sum_range_sub (fun j ↦ (((j + 255 : ℕ) : ℝ) ^ ((1 : ℝ) / 4))) k
        simpa [Nat.add_assoc] using h
      have hpow_le : (((k + 255 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ≤ 100 := by
        have h100 : (100 : ℝ) = ((100 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) :=
          (rpow_fourth_of_pow_four (by norm_num)).symm
        rw [h100]
        apply Real.rpow_le_rpow (Nat.cast_nonneg _)
        · have hnat : k + 255 ≤ 100 ^ 4 := by omega
          exact_mod_cast hnat
        · norm_num
      have h255_nonneg : (0 : ℝ) ≤ (255 : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_nonneg (by norm_num) _
      calc
        ∑ j ∈ Finset.range k, s j
            ≤ ∑ j ∈ Finset.range k,
                2 * ((((j + 256 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) -
                  (((j + 255 : ℕ) : ℝ) ^ ((1 : ℝ) / 4))) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
        _ = 2 * ∑ j ∈ Finset.range k,
                ((((j + 256 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) -
                  (((j + 255 : ℕ) : ℝ) ^ ((1 : ℝ) / 4))) := by
          rw [← Finset.mul_sum]
        _ = 2 * ((((k + 255 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) - ((255 : ℝ) ^ ((1 : ℝ) / 4))) := by
          rw [htele]
        _ ≤ 2 * 100 := by linarith
        _ = 200 := by norm_num
    -- Step 2: Every damping factor satisfies `(1 - μ) * s j ≤ 1`, and every suffix product ≥ 1/2.
    have hc_le_one : ∀ j : ℕ, (1 - μ) * s j ≤ 1 := by
      intro j
      have hbase : (1 : ℝ) ≤ (j : ℝ) + K₁ := by
        have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith [show (1 : ℝ) ≤ K₁ by norm_num [K₁]]
      have hrpow : (1 : ℝ) ≤ ((j : ℝ) + K₁) ^ a :=
        Real.one_le_rpow hbase (by norm_num [a])
      have hs_le : s j ≤ α := by
        dsimp only [s]
        rw [ProbabilityTheory.polyStepSize_apply]
        exact div_le_self (by norm_num [α]) hrpow
      calc
        (1 - μ) * s j ≤ 1 * α :=
          mul_le_mul (by norm_num [μ]) hs_le (hs_nonneg j) (by norm_num)
        _ ≤ 1 := by norm_num [α]
    have hprod_ge : ∀ i ∈ Finset.range k,
        (1 : ℝ) / 2 ≤ ∏ j ∈ Finset.Ico (i + 1) k, (1 - (1 - μ) * s j) := by
      intro i _
      have hbern := bernoulli_prod_one_sub (Finset.Ico (i + 1) k)
        (c := fun j ↦ (1 - μ) * s j)
        (fun j _ ↦ mul_nonneg hμ'_pos.le (hs_nonneg j))
        (fun j _ ↦ hc_le_one j)
      have hsub_le :
          ∑ j ∈ Finset.Ico (i + 1) k, (1 - μ) * s j ≤
            ∑ j ∈ Finset.range k, (1 - μ) * s j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
        · intro j _ _
          exact mul_nonneg hμ'_pos.le (hs_nonneg j)
      have htot : ∑ j ∈ Finset.range k, (1 - μ) * s j ≤ 1 / 2 := by
        rw [← Finset.mul_sum]
        have hμ'_val : (1 : ℝ) - μ = 1 / 400 := by norm_num [μ]
        rw [hμ'_val]
        calc
          ((1 : ℝ) / 400) * ∑ j ∈ Finset.range k, s j ≤ ((1 : ℝ) / 400) * 200 :=
            mul_le_mul_of_nonneg_left hsum_s_le (by norm_num)
          _ = 1 / 2 := by norm_num
      calc
        (1 : ℝ) / 2 = 1 - 1 / 2 := by norm_num
        _ ≤ 1 - ∑ j ∈ Finset.range k, (1 - μ) * s j := sub_le_sub_left htot 1
        _ ≤ 1 - ∑ j ∈ Finset.Ico (i + 1) k, (1 - μ) * s j := sub_le_sub_left hsub_le 1
        _ ≤ ∏ j ∈ Finset.Ico (i + 1) k, (1 - (1 - μ) * s j) := hbern
    -- Step 3: Restrict the outer sum to `Finset.range 256` and bound each term from below.
    have hterm_nonneg : ∀ i : ℕ,
        0 ≤ s i ^ 2 * ∏ j ∈ Finset.Ico (i + 1) k, (1 - (1 - μ) * s j) := by
      intro i
      apply mul_nonneg (sq_nonneg _)
      exact Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hc_le_one j)
    have hsub_outer :
        ∑ i ∈ Finset.range 256,
            s i ^ 2 * ∏ j ∈ Finset.Ico (i + 1) k, (1 - (1 - μ) * s j) ≤
          ∑ i ∈ Finset.range k,
            s i ^ 2 * ∏ j ∈ Finset.Ico (i + 1) k, (1 - (1 - μ) * s j) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.range_mono hk_ge
      · intro i _ _
        exact hterm_nonneg i
    have hsmall_term : ∀ i ∈ Finset.range 256,
        (1 : ℝ) / 125000 ≤
          s i ^ 2 * ∏ j ∈ Finset.Ico (i + 1) k, (1 - (1 - μ) * s j) := by
      intro i hi
      have hi_lt : i < 256 := Finset.mem_range.mp hi
      have hi_in_k : i ∈ Finset.range k := Finset.mem_range.mpr (lt_of_lt_of_le hi_lt hk_ge)
      have hdenom_le : ((i : ℝ) + K₁) ^ a ≤ 125 := by
        have h125 : (125 : ℝ) = ((5 : ℝ) ^ 4) ^ ((3 : ℝ) / 4) := by
          rw [rpow_three_fourths_of_pow_four (by norm_num)]
          norm_num
        rw [h125]
        apply Real.rpow_le_rpow (by positivity)
        · have hnat : (i : ℝ) < 256 := by exact_mod_cast hi_lt
          dsimp only [K₁]
          linarith
        · norm_num [a]
      have hsi_ge : (1 : ℝ) / 250 ≤ s i := by
        dsimp only [s]
        rw [ProbabilityTheory.polyStepSize_apply]
        have hden_pos : 0 < ((i : ℝ) + K₁) ^ a :=
          Real.rpow_pos_of_pos (by positivity) _
        rw [div_le_div_iff₀ (by norm_num) hden_pos]
        dsimp only [α]
        linarith
      have hsi_sq_ge : (1 : ℝ) / 62500 ≤ s i ^ 2 := by
        have hmul : ((1 : ℝ) / 250) * ((1 : ℝ) / 250) ≤ s i * s i :=
          mul_le_mul hsi_ge hsi_ge (by norm_num) (hs_nonneg i)
        calc
          (1 : ℝ) / 62500 = ((1 : ℝ) / 250) * ((1 : ℝ) / 250) := by norm_num
          _ ≤ s i * s i := hmul
          _ = s i ^ 2 := (sq (s i)).symm
      have hp_ge : (1 : ℝ) / 2 ≤ ∏ j ∈ Finset.Ico (i + 1) k, (1 - (1 - μ) * s j) :=
        hprod_ge i hi_in_k
      calc
        (1 : ℝ) / 125000 = ((1 : ℝ) / 62500) * ((1 : ℝ) / 2) := by norm_num
        _ ≤ s i ^ 2 * ∏ j ∈ Finset.Ico (i + 1) k, (1 - (1 - μ) * s j) :=
          mul_le_mul hsi_sq_ge hp_ge (by norm_num) (sq_nonneg _)
    have hsum_lower :
        (256 : ℝ) / 125000 ≤
          ∑ i ∈ Finset.range 256,
            s i ^ 2 * ∏ j ∈ Finset.Ico (i + 1) k, (1 - (1 - μ) * s j) := by
      calc
        (256 : ℝ) / 125000 = ∑ _i ∈ Finset.range 256, ((1 : ℝ) / 125000) := by
          simp [div_eq_mul_inv]
        _ ≤ ∑ i ∈ Finset.range 256,
              s i ^ 2 * ∏ j ∈ Finset.Ico (i + 1) k, (1 - (1 - μ) * s j) :=
          Finset.sum_le_sum hsmall_term
    -- Step 4: Evaluate the claimed upper bound `(2 / (1 - μ)) * s k = 1 / 2500`.
    have hlhs_val : (2 / (1 - μ)) * s k = 1 / 2500 := by
      have hk_cast : (k : ℝ) + K₁ = (100 : ℝ) ^ 4 := by
        have h : ((k + 256 : ℕ) : ℝ) = ((100 ^ 4 : ℕ) : ℝ) := by exact_mod_cast hk_eq
        dsimp only [K₁]
        push_cast at h ⊢
        linarith
      have hrpow_k : ((k : ℝ) + K₁) ^ a = (100 : ℝ) ^ 3 := by
        rw [hk_cast]
        exact rpow_three_fourths_of_pow_four (by norm_num)
      dsimp only [s]
      rw [ProbabilityTheory.polyStepSize_apply, hrpow_k]
      dsimp only [μ, α]
      norm_num
    calc
      (2 / (1 - μ)) * s k = 1 / 2500 := hlhs_val
      _ < (256 : ℝ) / 125000 := by norm_num
      _ ≤ ∑ i ∈ Finset.range 256,
            s i ^ 2 * ∏ j ∈ Finset.Ico (i + 1) k, (1 - (1 - μ) * s j) := hsum_lower
      _ ≤ ∑ i ∈ Finset.range k,
            s i ^ 2 * ∏ j ∈ Finset.Ico (i + 1) k, (1 - (1 - μ) * s j) := hsub_outer

/-! ### Erratum 2: Missing `β > 0` in the non-convex gradient theorem and missing `- y` in `L_J` -/

/-- Counterexample showing that omitting `β > 0` from the non-convex gradient assumptions
invalidates the convergence-rate conclusion: with `J(y) = (1 / 2) * y ^ 2`, `f(x, y) = 0`,
`g(x, y) = 0`, zero noise, `x₀ = 0`, `y₀ = 1`, `a = 2 / 5`, `b = 3 / 5`, `K₁ = 1`, `α = 1 / 100`,
and `β = 0`, all literal step-size and model inequalities hold, yet `y_k = 1` and
`‖∇J(y_k)‖ ^ 2 = 1` for every `k`, so no bound `C₃ * (1 + Real.log (k + 1)) / (k + 1) ^ (1 - b)`
can hold uniformly in `k`. -/
theorem erratum_gradient_zero_beta_fails :
    let J : ℝ → ℝ := fun y ↦ (1 / 2) * y ^ 2
    let gradJ : ℝ → ℝ := fun y ↦ y
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let g : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let a : ℝ := 2 / 5
    let b : ℝ := 3 / 5
    let K₁ : ℝ := 1
    let α : ℝ := 1 / 100
    let β : ℝ := 0
    let αs : ℕ → ℝ := ProbabilityTheory.polyStepSize α K₁ a
    let βs : ℕ → ℝ := ProbabilityTheory.polyStepSize β K₁ b
    let x : ℕ → ℝ := fun _ ↦ 0
    let y : ℕ → ℝ := fun _ ↦ 1
    (∀ u, HasDerivAt J (gradJ u) u ∧ 0 ≤ J u) ∧
      (∀ u, g 0 u - u = -gradJ u) ∧
      (a < b ∧ b < 1 ∧ 1 / 2 < b) ∧
      (∀ k, βs k ^ 2 ≤ αs k ^ 3 ∧ βs k * αs k ≤ β * α / (k + K₁)) ∧
      (∀ k, x (k + 1) = x k + αs k * (f (x k) (y k) - x k) ∧
        y (k + 1) = y k + βs k * (g (x k) (y k) - y k)) ∧
      ∀ C₃ : ℝ, ∃ k : ℕ,
        C₃ * (1 + Real.log ((k : ℝ) + 1)) / ((k : ℝ) + 1) ^ (1 - b) < ‖gradJ (y k)‖ ^ 2 := by
  intro J gradJ f g a b K₁ α β αs βs x y
  have hβs_zero : ∀ k, βs k = 0 := fun k ↦ by
    simp [βs, ProbabilityTheory.polyStepSize_apply, β]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    refine ⟨?_, by dsimp only [J]; positivity⟩
    have h := (hasDerivAt_pow 2 u).const_mul ((1 : ℝ) / 2)
    have hderiv : ((1 : ℝ) / 2) * (2 * u ^ (2 - 1)) = gradJ u := by
      dsimp only [gradJ]
      ring
    simpa [J, hderiv] using h
  · intro u
    simp [g, gradJ]
  · dsimp only [a, b]
    norm_num
  · intro k
    have hαs_nonneg : 0 ≤ αs k :=
      ProbabilityTheory.polyStepSize_nonneg (by norm_num [α]) (by norm_num [K₁]) k
    rw [hβs_zero k]
    refine ⟨?_, ?_⟩
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact pow_nonneg hαs_nonneg 3
    · simp [β]
  · intro k
    rw [hβs_zero k]
    simp [x, y, f, g]
  · intro C₃
    -- Choose `k` large enough that `((k + 1) : ℝ) ^ (2 / 5)` dominates `C₃ * (1 + log (k + 1))`.
    set B : ℝ := max C₃ 0
    obtain ⟨n, hn⟩ := exists_nat_gt (6 * B + 1)
    set m : ℕ := n + 1
    refine ⟨m ^ 5 - 1, ?_⟩
    have hm_pos : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le n)
    have hm5_pos : 1 ≤ m ^ 5 := one_le_pow₀ hm_pos
    have hk_cast : (((m ^ 5 - 1 : ℕ) : ℝ) + 1) = (m : ℝ) ^ 5 := by
      rw [Nat.cast_sub hm5_pos, Nat.cast_one, Nat.cast_pow]
      ring
    have hm_real_pos : (0 : ℝ) < (m : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm_pos)
    have hpow_eval : (((m ^ 5 - 1 : ℕ) : ℝ) + 1) ^ (1 - b) = (m : ℝ) ^ 2 := by
      rw [hk_cast, ← Real.rpow_natCast (m : ℝ) 5, ← Real.rpow_mul hm_real_pos.le]
      have hexp : ((5 : ℕ) : ℝ) * (1 - b) = ((2 : ℕ) : ℝ) := by norm_num [b]
      rw [hexp, Real.rpow_natCast]
    have hlog_le : Real.log (((m ^ 5 - 1 : ℕ) : ℝ) + 1) ≤ 5 * (m : ℝ) := by
      rw [hk_cast, Real.log_pow]
      have h1 : Real.log (m : ℝ) ≤ (m : ℝ) - 1 := Real.log_le_sub_one_of_pos hm_real_pos
      push_cast
      linarith
    have hnum_le : C₃ * (1 + Real.log (((m ^ 5 - 1 : ℕ) : ℝ) + 1)) ≤ B * (6 * (m : ℝ)) := by
      have hlog_nonneg : 0 ≤ Real.log (((m ^ 5 - 1 : ℕ) : ℝ) + 1) := by
        apply Real.log_nonneg
        have : (1 : ℝ) ≤ (m : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast hm_pos)
        linarith
      have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have hC3_le : C₃ ≤ B := le_max_left C₃ 0
      have hB_nonneg : 0 ≤ B := le_max_right C₃ 0
      calc
        C₃ * (1 + Real.log (((m ^ 5 - 1 : ℕ) : ℝ) + 1))
            ≤ B * (1 + Real.log (((m ^ 5 - 1 : ℕ) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hC3_le (by linarith)
        _ ≤ B * (6 * (m : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hB_nonneg
          linarith
    have hB_lt_m : 6 * B < (m : ℝ) := by
      have hm_cast : (m : ℝ) = (n : ℝ) + 1 := by simp [m]
      linarith
    have hgrad_sq : ‖gradJ (y (m ^ 5 - 1))‖ ^ 2 = 1 := by
      simp [gradJ, y]
    rw [hgrad_sq, hpow_eval, div_lt_one (pow_pos hm_real_pos 2)]
    have hB_nonneg : 0 ≤ B := le_max_right C₃ 0
    calc
      C₃ * (1 + Real.log (((m ^ 5 - 1 : ℕ) : ℝ) + 1)) ≤ B * (6 * (m : ℝ)) := hnum_le
      _ = (6 * B) * (m : ℝ) := by ring
      _ < (m : ℝ) * (m : ℝ) := mul_lt_mul_of_pos_right hB_lt_m hm_real_pos
      _ = (m : ℝ) ^ 2 := by ring

/-- Counterexample to the Lipschitz formula `L_J = L * (L_0 + 1)` in Appendix C (line 1045) of the
source paper. For `f(x, y) = 0` (`μ = 0`) and `g(x, y) = 0` (`L = 0`), the fixed-point map is
`x*(y) = 0` (`L_0 = 0`), and `G(x, y) = g(x, y) - y = -y` gives `∇J(y) = y`, which has Lipschitz
constant `1 > 0 = L * (L_0 + 1)` because the source proof omits the `- y` term in
`G(x, y) = g(x, y) - y`. -/
theorem erratum_gradient_LJ_formula_fails :
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let g : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let μ : ℝ := 0
    let L : ℝ := 0
    let L₀ : ℝ := L / (1 - μ)
    let xStar : ℝ → ℝ := fun _ ↦ 0
    let gradJ : ℝ → ℝ := fun y ↦ y - g (xStar y) y
    (∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖) ∧
      (∀ x₁ x₂ y₁ y₂,
        ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) ∧
      (∀ y, f (xStar y) y = xStar y) ∧
      L * (L₀ + 1) * ‖(1 : ℝ) - 0‖ < ‖gradJ 1 - gradJ 0‖ := by
  intro f g μ L L₀ xStar gradJ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x₁ x₂ y
    simp [f, μ]
  · intro x₁ x₂ y₁ y₂
    simp [f, g, L]
  · intro y
    simp [f, xStar]
  · simp [gradJ, g, L]

/-- Non-degenerate positive-parameter counterexample to the Lipschitz formula `L_J = L * (L_0 + 1)`
in Appendix C (line 1045) of the source paper. With strictly positive `μ = 1 / 4 ∈ (0, 1)` and
`L = 1 / 2 > 0`, `f(x, y) = (1 / 4) * x`, `g(x, y) = -(1 / 2) * y`, and `J(y) = (3 / 4) * y ^ 2`
(bounded below by `0`), all standing Section 4 hypotheses hold (`x*(y) = 0`, `L_0 = 2 / 3`), yet
`∇J(y) = y - g(x*(y), y) = (3 / 2) * y` satisfies
`L * (L_0 + 1) * ‖1 - 0‖ = 5 / 6 < 3 / 2 = ‖∇J(1) - ∇J(0)‖`. -/
theorem erratum_gradient_LJ_formula_fails_pos :
    let f : ℝ → ℝ → ℝ := fun x _ ↦ (1 / 4) * x
    let g : ℝ → ℝ → ℝ := fun _ y ↦ -(1 / 2) * y
    let J : ℝ → ℝ := fun y ↦ (3 / 4) * y ^ 2
    let μ : ℝ := 1 / 4
    let L : ℝ := 1 / 2
    let L₀ : ℝ := L / (1 - μ)
    let xStar : ℝ → ℝ := fun _ ↦ 0
    let gradJ : ℝ → ℝ := fun y ↦ y - g (xStar y) y
    (0 < μ ∧ μ < 1 ∧ 0 < L) ∧
      (∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖) ∧
      (∀ x₁ x₂ y₁ y₂,
        ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) ∧
      (∀ y, f (xStar y) y = xStar y) ∧
      (∀ y, HasDerivAt J (gradJ y) y ∧ 0 ≤ J y) ∧
      L * (L₀ + 1) * ‖(1 : ℝ) - 0‖ < ‖gradJ 1 - gradJ 0‖ := by
  intro f g J μ L L₀ xStar gradJ
  refine ⟨⟨by norm_num [μ], by norm_num [μ], by norm_num [L]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x₁ x₂ y
    rw [show f x₁ y - f x₂ y = (1 / 4 : ℝ) * (x₁ - x₂) by dsimp only [f]; ring, norm_mul]
    norm_num [μ]
  · intro x₁ x₂ y₁ y₂
    have hf : ‖f x₁ y₁ - f x₂ y₂‖ = (1 / 4 : ℝ) * ‖x₁ - x₂‖ := by
      rw [show f x₁ y₁ - f x₂ y₂ = (1 / 4 : ℝ) * (x₁ - x₂) by dsimp only [f]; ring, norm_mul]
      norm_num
    have hg : ‖g x₁ y₁ - g x₂ y₂‖ = (1 / 2 : ℝ) * ‖y₁ - y₂‖ := by
      rw [show g x₁ y₁ - g x₂ y₂ = -(1 / 2 : ℝ) * (y₁ - y₂) by dsimp only [g]; ring, norm_mul]
      norm_num
    rw [hf, hg]; dsimp only [L]; linarith [norm_nonneg (x₁ - x₂)]
  · intro y; simp [f, xStar]
  · intro y
    refine ⟨?_, by dsimp only [J]; positivity⟩
    have h := (hasDerivAt_pow 2 y).const_mul ((3 : ℝ) / 4)
    have hderiv : ((3 : ℝ) / 4) * ((2 : ℕ) * y ^ (2 - 1)) = gradJ y := by
      dsimp only [gradJ, g, xStar]; push_cast; ring
    exact hderiv ▸ h
  · dsimp only [gradJ, g, xStar, L, L₀, μ]
    norm_num

/-! ### Erratum 3: Missing saddle-point existence and constrained vs. unconstrained envelope -/

/-- Counterexample showing that the smoothness, strong concavity in `x`, convexity in `y`, and
bounded convex constraint set `X` assumed in the minimax corollary do not guarantee existence of a
saddle point or decay of `∇Φ(y)`: for `H(x, y) = -(1 / 2) * x ^ 2 + y` on `X = [-1, 1]`, the
envelope `Φ(y) = max_{x ∈ [-1, 1]} H(x, y) = y` has derivative `1` everywhere and `H` has no
saddle point on `[-1, 1] × ℝ`. -/
theorem erratum_minimax_no_saddle_point :
    let X : Set ℝ := Set.Icc (-1) 1
    let H : ℝ → ℝ → ℝ := fun x y ↦ -(1 / 2) * x ^ 2 + y
    let Φ : ℝ → ℝ := fun y ↦ y
    (Convex ℝ X ∧ Bornology.IsBounded X) ∧
      (∀ y, ∀ x ∈ X, H x y ≤ Φ y) ∧
      (∀ y, 0 ∈ X ∧ H 0 y = Φ y) ∧
      (∀ y, HasDerivAt Φ 1 y) ∧
      ¬ ∃ xStar ∈ X, ∃ yStar : ℝ,
        (∀ x ∈ X, H x yStar ≤ H xStar yStar) ∧ (∀ y : ℝ, H xStar yStar ≤ H xStar y) := by
  intro X H Φ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨convex_Icc (-1) 1, Metric.isBounded_Icc (-1) 1⟩
  · intro y x _
    dsimp only [H, Φ]
    nlinarith [sq_nonneg x]
  · intro y
    refine ⟨?_, ?_⟩
    · simp [X]
    · simp [H, Φ]
  · intro y
    exact hasDerivAt_id y
  · rintro ⟨xStar, _, yStar, _, hmin⟩
    have h := hmin (yStar - 1)
    dsimp only [H] at h
    linarith

/-- Counterexample demonstrating the mismatch in the minimax corollary between the constrained
problem `min_{y ∈ ℝ} max_{x ∈ X} H(x, y)` (on `X = [-1, 1]`) and the unconstrained envelope
`Φ_ℝ(y) = max_{x ∈ ℝ} H(x, y)` defined in the source statement and proof. For
`H(x, y) = -(1 / 2) * (x - 2) ^ 2 + (x - 1) * y`, the point `(1, 0)` is a saddle point on
`[-1, 1] × ℝ` where the constrained envelope `Φ_X(y) = -(1 / 2)` (near `y = 0`) has derivative `0`,
whereas the unconstrained envelope `Φ_ℝ(y) = (1 / 2) * y ^ 2 + y` has derivative `1 ≠ 0` at
`y = 0`. -/
theorem erratum_minimax_constrained_vs_unconstrained_envelope :
    let X : Set ℝ := Set.Icc (-1) 1
    let H : ℝ → ℝ → ℝ := fun x y ↦ -(1 / 2) * (x - 2) ^ 2 + (x - 1) * y
    let ΦX : ℝ → ℝ := fun _ ↦ -(1 / 2)
    let ΦUnc : ℝ → ℝ := fun y ↦ (1 / 2) * y ^ 2 + y
    -- `(1, 0)` is a constrained saddle point on `[-1, 1] × ℝ`.
    ((1 : ℝ) ∈ X ∧ (∀ x ∈ X, H x 0 ≤ H 1 0) ∧ (∀ y : ℝ, H 1 0 ≤ H 1 y)) ∧
      -- For `y ∈ (-1, 1)`, `max_{x ∈ [-1, 1]} H(x, y)` is attained at `x = 1` with value `ΦX y`.
      (∀ y ∈ Set.Ioo (-1 : ℝ) 1, (∀ x ∈ X, H x y ≤ ΦX y) ∧ H 1 y = ΦX y) ∧
      -- `ΦX` has derivative `0` at `y = 0`.
      HasDerivAt ΦX 0 0 ∧
      -- Unconstrained maximum `max_{x ∈ ℝ} H(x, y) = ΦUnc y` attained at `x = y + 2`.
      (∀ y x : ℝ, H x y ≤ ΦUnc y) ∧ (∀ y : ℝ, H (y + 2) y = ΦUnc y) ∧
      -- Yet `ΦUnc` has derivative `1 ≠ 0` at `y = 0`.
      HasDerivAt ΦUnc 1 0 := by
  intro X H ΦX ΦUnc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [X], ?_, ?_⟩
    · intro x hx
      have hx1 : x ≤ 1 := hx.2
      dsimp only [H]
      nlinarith
    · intro y
      dsimp only [H]
      linarith
  · intro y hy
    refine ⟨?_, ?_⟩
    · intro x hx
      have hx1 : x ≤ 1 := hx.2
      have hy_gt : -1 < y := hy.1
      dsimp only [H, ΦX]
      -- `H x y - (-1/2) = (x - 1) * (y + 1 - (x - 1)/2) ≤ 0` since `x ≤ 1` and `y + 1 > 0`.
      nlinarith
    · dsimp only [H, ΦX]
      ring
  · exact hasDerivAt_const 0 (-(1 / 2 : ℝ))
  · intro y x
    dsimp only [H, ΦUnc]
    nlinarith [sq_nonneg (x - (y + 2))]
  · intro y
    dsimp only [H, ΦUnc]
    ring
  · have h1 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) ((1 / 2 : ℝ) * (2 * (0 : ℝ) ^ 1)) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).const_mul ((1 : ℝ) / 2)
    have h2 : HasDerivAt (fun y : ℝ ↦ y) 1 0 := hasDerivAt_id 0
    have hadd := h1.fun_add h2
    have hval : (1 / 2 : ℝ) * (2 * (0 : ℝ) ^ 1) + 1 = 1 := by norm_num
    simpa [ΦUnc, hval] using hadd

/-! ### Erratum 4: Missing symmetry for PSD cocoercivity in Linear SA -/

/-- The `2 × 2` skew-symmetric matrix `[[0, -1], [1, 0]]`, used to show that a non-zero matrix
satisfying `0 ≤ ⟪Δ y, y⟫` for all `y` need not be cocoercive without symmetry. -/
@[expose] def skewMatrix2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then (-1 : ℝ) else if i = 1 ∧ j = 0 then (1 : ℝ) else 0

/-- Definitional equality for `skewMatrix2`. -/
lemma skewMatrix2_def :
    skewMatrix2 = Matrix.of (fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then (-1 : ℝ) else if i = 1 ∧ j = 0 then (1 : ℝ) else 0) := by
  rfl

/-- Entrywise evaluation of `skewMatrix2`. -/
@[simp, grind =]
lemma skewMatrix2_apply (i j : Fin 2) :
    skewMatrix2 i j =
      if i = 0 ∧ j = 1 then (-1 : ℝ) else if i = 1 ∧ j = 0 then (1 : ℝ) else 0 := by
  rw [skewMatrix2_def, Matrix.of_apply]

/-- Counterexample showing that omitting symmetry of `Δ` in the linear stochastic approximation
assumption makes the cocoercivity claim in Appendix D.2 false: `Δ = skewMatrix2` is non-zero and
satisfies `0 ≤ ⟪Δ y, y⟫` for all `y ∈ EuclideanSpace ℝ (Fin 2)`, yet `Δ` is not `c`-cocoercive for
any `c > 0`, and `y ↦ y - γ • Δ y` is not non-expansive for any `γ > 0`. -/
theorem erratum_linear_nonsymmetric_psd_not_cocoercive :
    let Δ : Matrix (Fin 2) (Fin 2) ℝ := skewMatrix2
    let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun y ↦ Matrix.toEuclideanLin Δ y
    Δ ≠ 0 ∧
      (∀ y : EuclideanSpace ℝ (Fin 2), 0 ≤ ⟪T y, y⟫_ℝ) ∧
      (∀ c : ℝ, 0 < c → ¬ IsCocoercive c T) ∧
      (∀ γ : ℝ, 0 < γ → ∃ y₁ y₂ : EuclideanSpace ℝ (Fin 2),
        ‖y₁ - y₂‖ < ‖(y₁ - γ • T y₁) - (y₂ - γ • T y₂)‖) := by
  intro Δ T
  have hT_apply : ∀ y : EuclideanSpace ℝ (Fin 2),
      (T y).ofLp 0 = -y.ofLp 1 ∧ (T y).ofLp 1 = y.ofLp 0 := by
    intro y
    constructor <;>
      simp [T, Δ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hinner_zero : ∀ y : EuclideanSpace ℝ (Fin 2), ⟪T y, y⟫_ℝ = 0 := by
    intro y
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    have h0 := (hT_apply y).1
    have h1 := (hT_apply y).2
    simp only [RCLike.inner_apply, conj_trivial]
    change y.ofLp 0 * (T y).ofLp 0 + y.ofLp 1 * (T y).ofLp 1 = 0
    rw [h0, h1]
    ring
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_coords : e₀.ofLp 0 = 1 ∧ e₀.ofLp 1 = 0 := by
    simp [e₀]
  have hTe₀_coords : (T e₀).ofLp 0 = 0 ∧ (T e₀).ofLp 1 = 1 := by
    have h := hT_apply e₀
    rw [he₀_coords.1, he₀_coords.2] at h
    simpa using h
  have hnorm_e₀ : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change ‖e₀.ofLp 0‖ ^ 2 + ‖e₀.ofLp 1‖ ^ 2 = 1
    rw [he₀_coords.1, he₀_coords.2]
    norm_num
  have hnorm_Te₀ : ‖T e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change ‖(T e₀).ofLp 0‖ ^ 2 + ‖(T e₀).ofLp 1‖ ^ 2 = 1
    rw [hTe₀_coords.1, hTe₀_coords.2]
    norm_num
  have hT_zero : T 0 = 0 := by
    simp [T]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hzero
    have h01 : Δ 0 1 = 0 := by rw [hzero]; rfl
    simp [Δ] at h01
  · intro y
    rw [hinner_zero y]
  · intro c hc hcoc
    have h := hcoc e₀ 0
    rw [hT_zero, sub_zero, sub_zero, hnorm_Te₀, hinner_zero e₀] at h
    linarith
  · intro γ hγ
    refine ⟨e₀, 0, ?_⟩
    rw [hT_zero, smul_zero, sub_zero, sub_zero, sub_zero]
    have hsq : ‖e₀‖ ^ 2 < ‖e₀ - γ • T e₀‖ ^ 2 := by
      have hexp : ‖e₀ - γ • T e₀‖ ^ 2 = ‖e₀‖ ^ 2 - 2 * γ * ⟪T e₀, e₀⟫_ℝ + γ ^ 2 * ‖T e₀‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow,
          real_inner_smul_right, real_inner_comm]
        ring
      rw [hexp, hinner_zero e₀, hnorm_Te₀]
      nlinarith
    nlinarith [norm_nonneg e₀, norm_nonneg (e₀ - γ • T e₀)]

/-! ### Sharpness witness for Lemma `lemma:Lagrangian`(a) (full row rank) -/

/-- Sharpness witness showing that the full-row-rank hypothesis on `A` in `lemma:Lagrangian`(a) is
necessary: for the `1`-strongly concave, `1`-smooth objective `H₀(x) = -(1 / 2) * x ^ 2` on `ℝ` and
the rank-deficient linear operator `A = 0 : ℝ →L[ℝ] ℝ`, the unique maximizer of
`x ↦ H₀(x) - ⟪λ, A x⟫` is `x*(λ) = 0` for every `λ`, and the induced dual operator
`λ ↦ -(A (x*(λ)))` is identically `0`, hence not `c`-strongly monotone for any `c > 0`. -/
theorem sharpness_lagrangian_rank_deficient_not_strongly_monotone :
    let H₀ : ℝ → ℝ := fun x ↦ -(1 / 2) * x ^ 2
    let gradH₀ : ℝ → ℝ := fun x ↦ -x
    let A : ℝ →L[ℝ] ℝ := 0
    let xStar : ℝ → ℝ := fun _ ↦ 0
    let dualOp : ℝ → ℝ := fun lam ↦ -(A (xStar lam))
    -- `H₀` has derivative `gradH₀`, which is `1`-Lipschitz and `-gradH₀` is `1`-strongly monotone.
    (∀ x, HasDerivAt H₀ (gradH₀ x) x) ∧
      (∀ x₁ x₂, ‖gradH₀ x₁ - gradH₀ x₂‖ ≤ 1 * ‖x₁ - x₂‖) ∧
      IsStronglyMonotoneOperator 1 (fun x ↦ -gradH₀ x) ∧
      -- `A` is not surjective (rank-deficient).
      ¬ Function.Surjective A ∧
      -- `xStar lam` uniquely solves `gradH₀ x = A^T lam` (here `0`).
      (∀ lam x, gradH₀ x = 0 ↔ x = xStar lam) ∧
      -- Yet `dualOp = fun lam ↦ -A (xStar lam)` is not `c`-strongly monotone for any `c > 0`.
      ∀ c : ℝ, 0 < c → ¬ IsStronglyMonotoneOperator c dualOp := by
  intro H₀ gradH₀ A xStar dualOp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have h := (hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ))
    have hderiv : -(1 / 2 : ℝ) * (2 * x ^ (2 - 1)) = gradH₀ x := by
      dsimp only [gradH₀]
      ring
    exact hderiv ▸ h
  · intro x₁ x₂
    dsimp only [gradH₀]
    have hsub : -x₁ - -x₂ = -(x₁ - x₂) := by ring
    rw [hsub, norm_neg, one_mul]
  · rw [isStronglyMonotoneOperator_iff]
    intro x₁ x₂
    dsimp only [gradH₀]
    rw [neg_neg, neg_neg, real_inner_self_eq_norm_sq, one_mul]
  · intro hsurj
    obtain ⟨x, hx⟩ := hsurj 1
    simp [A] at hx
  · intro lam x
    simp [gradH₀, xStar]
  · intro c hc hsm
    rw [isStronglyMonotoneOperator_iff] at hsm
    have h := hsm 1 0
    simp only [dualOp, A, zero_apply, neg_zero, sub_self, inner_zero_left,
      sub_zero, norm_one, one_pow, mul_one] at h
    linarith

end Papers.arxiv_2501_10806
