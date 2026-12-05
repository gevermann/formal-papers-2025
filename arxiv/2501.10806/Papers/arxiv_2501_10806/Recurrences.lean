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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2501_10806.StepSizes

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Series Bounds, Discrete Recurrences, and Summation by Parts

Deterministic series estimates, exponential Gronwall recurrence bounds, contraction recurrence
bounds for polynomial step sizes, weighted sum-of-products bounds, and antitone summation by
parts:

1. **Double sum and logarithmic sum bounds**: telescoping tail bound `tsum_one_div_add_rpow_le`,
   uniform double-sum bound `IsMainStepSize.exists_double_sum_bound`, harmonic-logarithm bound
   `sum_one_div_add_one_le_one_add_log`, and `IsGradStepSize.sum_mul_le`.
2. **Discrete recurrences and summation by parts**: exponential growth bounds
   `le_exp_tsum_mul_add_tsum_of_rec` and `le_exp_tsum_mul_exp_tsum_add_of_rec`, polynomial
   contraction recurrence `contraction_rec_bound`, weighted sum-of-products bound
   `sum_sq_mul_prod_one_sub_le`, and `sum_antitone_mul_sub_le`.

## Main declarations

* `Papers.arxiv_2501_10806.tsum_one_div_add_rpow_le`,
  `Papers.arxiv_2501_10806.IsMainStepSize.exists_double_sum_bound`
* `Papers.arxiv_2501_10806.sum_one_div_add_one_le_one_add_log`,
  `Papers.arxiv_2501_10806.IsGradStepSize.sum_mul_le`
* `Papers.arxiv_2501_10806.le_exp_tsum_mul_add_tsum_of_rec`,
  `Papers.arxiv_2501_10806.le_exp_tsum_mul_exp_tsum_add_of_rec`,
  `Papers.arxiv_2501_10806.contraction_rec_bound`,
  `Papers.arxiv_2501_10806.sum_sq_mul_prod_one_sub_le`,
  `Papers.arxiv_2501_10806.sum_antitone_mul_sub_le`

## Source correspondence

All references are to `article_arXiv.tex`:

* `\label{thm:main}` (lines 852–861): `tsum_one_div_add_rpow_le` and
  `IsMainStepSize.exists_double_sum_bound`.
* `\label{thm:gradient}` (lines 1102–1106): `sum_one_div_add_one_le_one_add_log`,
  `IsGradStepSize.sum_mul_le`, and `sum_antitone_mul_sub_le`.
* `\label{lemma:bounded-expectation}`: `le_exp_tsum_mul_add_tsum_of_rec`,
  `le_exp_tsum_mul_exp_tsum_add_of_rec`.
* `\label{lemma:wp1_and_bound}` and `\label{lemma:h-results}` (part a):
  `contraction_rec_bound`, `sum_sq_mul_prod_one_sub_le`.

## Formalization Notes

None.
-/

public section

open Filter Finset ProbabilityTheory

namespace Papers.arxiv_2501_10806

/-! ### 2. Double Sum Bound via Elementary Telescoping -/

section DoubleSum

/-- Elementary one-step MVT bound for `p > 1` and `x > 0`:
`(x + 1) ^ (-p) ≤ (x ^ (1 - p) - (x + 1) ^ (1 - p)) / (p - 1)`. -/
private lemma rpow_neg_add_one_le_sub_div {p x : ℝ} (hp : 1 < p) (hx : 0 < x) :
    1 / (x + 1) ^ p ≤ (x ^ (1 - p) - (x + 1) ^ (1 - p)) / (p - 1) := by
  let g : ℝ → ℝ := fun t ↦ -(t ^ (1 - p)) / (p - 1)
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hderiv : ∀ t ∈ Set.Icc x (x + 1), HasDerivAt g (t ^ (-p)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hx ht.1
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ (1 - p)) ((1 - p) * t ^ ((1 - p) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
    have hg : HasDerivAt g (-((1 - p) * t ^ ((1 - p) - 1)) / (p - 1)) t :=
      hd.neg.div_const (p - 1)
    convert hg using 1
    have hexp : (1 - p) - 1 = -p := by ring
    rw [hexp]
    field_simp [hp1.ne']
    ring
  have hcont : ContinuousOn g (Set.Icc x (x + 1)) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (Set.Ioo x (x + 1)) :=
    fun t ht ↦ (hderiv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g (by linarith : x < x + 1) hcont hdiff
  have hc_pos : 0 < c := lt_of_lt_of_le hx hc.1.le
  have hdc : deriv g c = c ^ (-p) := (hderiv c (Set.Ioo_subset_Icc_self hc)).deriv
  rw [hdc] at hslope
  have hval : c ^ (-p) = (x ^ (1 - p) - (x + 1) ^ (1 - p)) / (p - 1) := by
    rw [hslope]
    dsimp [g]
    field_simp [hp1.ne']
    ring
  have hmono : 1 / (x + 1) ^ p ≤ c ^ (-p) := by
    rw [Real.rpow_neg hc_pos.le, one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos p)
      (Real.rpow_le_rpow hc_pos.le hc.2.le (by linarith))
  linarith

/-- Elementary telescoping tail bound for `p`-series with `p > 1`:
`∑' j : ℕ, 1 / ((i + j + 1 : ℝ) ^ p) ≤`
`1 / ((i + 1 : ℝ) ^ p) + 1 / ((p - 1) * (i + 1 : ℝ) ^ (p - 1))`. -/
theorem tsum_one_div_add_rpow_le {p : ℝ} (hp : 1 < p) (i : ℕ) :
    ∑' j : ℕ, 1 / (((i : ℝ) + (j : ℝ) + 1) ^ p) ≤
      1 / (((i : ℝ) + 1) ^ p) + 1 / ((p - 1) * ((i : ℝ) + 1) ^ (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hsum : Summable (fun j : ℕ ↦ 1 / (((i : ℝ) + (j : ℝ) + 1) ^ p)) := by
    have hshift :
        (fun j : ℕ ↦ 1 / (((i : ℝ) + (j : ℝ) + 1) ^ p)) =
          fun j : ℕ ↦ 1 / |((j : ℝ) + ((i : ℝ) + 1))| ^ p := by
      ext j
      have hpos : 0 < (j : ℝ) + ((i : ℝ) + 1) := by positivity
      rw [abs_of_pos hpos]
      ring_nf
    rw [hshift]
    exact (Real.summable_one_div_nat_add_rpow ((i : ℝ) + 1) p).mpr hp
  refine hsum.tsum_le_of_sum_range_le fun n ↦ ?_
  cases n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ m =>
    rw [Finset.sum_range_succ']
    have h0 : 1 / (((i : ℝ) + ((0 : ℕ) : ℝ) + 1) ^ p) = 1 / (((i : ℝ) + 1) ^ p) := by
      simp
    rw [h0, add_comm]
    refine add_le_add_right ?_ _
    let F : ℕ → ℝ := fun k ↦ (((i : ℝ) + (k : ℝ) + 1) ^ (1 - p)) / (p - 1)
    have hstep : ∀ k : ℕ, 1 / (((i : ℝ) + ((k + 1 : ℕ) : ℝ) + 1) ^ p) ≤ F k - F (k + 1) := by
      intro k
      have hx : 0 < (i : ℝ) + (k : ℝ) + 1 := by positivity
      have h := rpow_neg_add_one_le_sub_div hp hx
      have heq1 : ((i : ℝ) + (k : ℝ) + 1) + 1 = (i : ℝ) + ((k + 1 : ℕ) : ℝ) + 1 := by
        push_cast
        ring
      rw [heq1] at h
      calc
        1 / ((i : ℝ) + ((k + 1 : ℕ) : ℝ) + 1) ^ p
            ≤ (((i : ℝ) + (k : ℝ) + 1) ^ (1 - p) -
                ((i : ℝ) + ((k + 1 : ℕ) : ℝ) + 1) ^ (1 - p)) / (p - 1) := h
        _ = F k - F (k + 1) := by dsimp [F]; ring
    have htele :
        ∑ k ∈ Finset.range m, (F k - F (k + 1)) = F 0 - F m := by
      induction m with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    have hFm_nn : 0 ≤ F m := by
      dsimp [F]
      exact div_nonneg (Real.rpow_nonneg (by positivity) _) hp1.le
    have hF0 : F 0 = 1 / ((p - 1) * ((i : ℝ) + 1) ^ (p - 1)) := by
      dsimp [F]
      have hi1 : 0 < (i : ℝ) + 1 := by positivity
      have hexp : (1 - p : ℝ) = -(p - 1) := by ring
      rw [Nat.cast_zero, add_zero, hexp, Real.rpow_neg hi1.le]
      field_simp [hp1.ne', (Real.rpow_pos_of_pos hi1 (p - 1)).ne']
    calc
      ∑ k ∈ Finset.range m, 1 / (((i : ℝ) + ((k + 1 : ℕ) : ℝ) + 1) ^ p)
          ≤ ∑ k ∈ Finset.range m, (F k - F (k + 1)) := Finset.sum_le_sum fun k _ ↦ hstep k
      _ = F 0 - F m := htele
      _ ≤ F 0 := sub_le_self _ hFm_nn
      _ = 1 / ((p - 1) * ((i : ℝ) + 1) ^ (p - 1)) := hF0

/-- Uniform double-sum bound under `IsMainStepSize`: there exists `D₅ > 0` such that for all `k`,
`∑ i ∈ Finset.range (k + 1), β_i * (∑ j ∈ Finset.Ico i k, β_j * α_j) ≤ D₅`. -/
theorem IsMainStepSize.exists_double_sum_bound {α β a b K₁ : ℝ}
    (h : IsMainStepSize α β a b K₁) :
    ∃ D₅ > 0, ∀ k : ℕ,
      ∑ i ∈ Finset.range (k + 1), polyStepSize β K₁ b i *
        (∑ j ∈ Finset.Ico i k, polyStepSize β K₁ b j * polyStepSize α K₁ a j) ≤ D₅ := by
  have hp : 1 < a + b := by linarith [h.half_lt_a, h.a_lt_b]
  have hp1 : 0 < a + b - 1 := sub_pos.mpr hp
  have hp2 : a + b < 2 := by linarith [h.a_lt_b, h.b_lt_one]
  have h4a : 1 < 4 * a - 1 := by linarith [h.half_lt_a]
  have h32 : 3 * a ≤ 2 * b := h.three_mul_le_two_mul
  have hsum_outer : Summable (fun i : ℕ ↦ 1 / (((i : ℝ) + 1) ^ (4 * a - 1))) := by
    have heq : (fun i : ℕ ↦ 1 / (((i : ℝ) + 1) ^ (4 * a - 1))) =
        fun i : ℕ ↦ 1 / |((i : ℝ) + 1)| ^ (4 * a - 1) := by
      ext i
      rw [abs_of_pos (by positivity : (0 : ℝ) < (i : ℝ) + 1)]
    rw [heq]
    exact (Real.summable_one_div_nat_add_rpow 1 (4 * a - 1)).mpr h4a
  let C : ℝ := (2 * α * β ^ 2) / (a + b - 1)
  have hC_pos : 0 < C := by
    dsimp [C]
    exact div_pos (mul_pos (mul_pos zero_lt_two h.alpha_pos) (sq_pos_of_pos h.beta_pos)) hp1
  let D₅ : ℝ := C * ∑' i : ℕ, 1 / (((i : ℝ) + 1) ^ (4 * a - 1))
  have htsum_pos : 0 < ∑' i : ℕ, 1 / (((i : ℝ) + 1) ^ (4 * a - 1)) := by
    refine hsum_outer.tsum_pos (fun i ↦ by positivity) 0 ?_
    positivity
  refine ⟨D₅, mul_pos hC_pos htsum_pos, fun k ↦ ?_⟩
  have hinner : ∀ i : ℕ,
      ∑ j ∈ Finset.Ico i k, polyStepSize β K₁ b j * polyStepSize α K₁ a j ≤
        (2 * α * β / (a + b - 1)) * (1 / (((i : ℝ) + 1) ^ (a + b - 1))) := by
    intro i
    have hterm : ∀ j : ℕ,
        polyStepSize β K₁ b j * polyStepSize α K₁ a j ≤
          (α * β) * (1 / (((j : ℝ) + 1) ^ (a + b))) := by
      intro j
      have hpos : 0 < (j : ℝ) + K₁ := by linarith [h.K₁_pos, Nat.cast_nonneg (α := ℝ) j]
      have hj1 : 0 < (j : ℝ) + 1 := by positivity
      rw [polyStepSize_apply, polyStepSize_apply, div_mul_div_comm, ← Real.rpow_add hpos,
        add_comm b a, mul_comm β α, mul_one_div]
      exact div_le_div_of_nonneg_left (mul_nonneg h.alpha_pos.le h.beta_pos.le)
        (Real.rpow_pos_of_pos hj1 (a + b))
        (Real.rpow_le_rpow hj1.le (by linarith [h.one_le_K₁]) (by linarith))
    have hsum_j : Summable (fun j : ℕ ↦ 1 / (((i : ℝ) + (j : ℝ) + 1) ^ (a + b))) := by
      have hshift :
          (fun j : ℕ ↦ 1 / (((i : ℝ) + (j : ℝ) + 1) ^ (a + b))) =
            fun j : ℕ ↦ 1 / |((j : ℝ) + ((i : ℝ) + 1))| ^ (a + b) := by
        ext j
        rw [abs_of_pos (by positivity : (0 : ℝ) < (j : ℝ) + ((i : ℝ) + 1))]
        ring_nf
      rw [hshift]
      exact (Real.summable_one_div_nat_add_rpow ((i : ℝ) + 1) (a + b)).mpr hp
    have hIco_le :
        ∑ j ∈ Finset.Ico i k, 1 / (((j : ℝ) + 1) ^ (a + b)) ≤
          ∑' j : ℕ, 1 / (((i : ℝ) + (j : ℝ) + 1) ^ (a + b)) := by
      rw [Finset.sum_Ico_eq_sum_range]
      have hcongr :
          ∑ j ∈ Finset.range (k - i), 1 / ((((i + j : ℕ) : ℝ) + 1) ^ (a + b)) =
            ∑ j ∈ Finset.range (k - i), 1 / (((i : ℝ) + (j : ℝ) + 1) ^ (a + b)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        push_cast
        rfl
      rw [hcongr]
      exact hsum_j.sum_le_tsum (Finset.range (k - i)) fun j _ ↦ by positivity
    have htail := tsum_one_div_add_rpow_le hp i
    have hi1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have hpow_le : ((i : ℝ) + 1) ^ (a + b - 1) ≤ ((i : ℝ) + 1) ^ (a + b) :=
      Real.rpow_le_rpow_of_exponent_le hi1 (by linarith)
    have hstep1 :
        1 / (((i : ℝ) + 1) ^ (a + b)) ≤ 1 / ((a + b - 1) * ((i : ℝ) + 1) ^ (a + b - 1)) := by
      have h1 : (a + b - 1) * ((i : ℝ) + 1) ^ (a + b - 1) ≤ 1 * ((i : ℝ) + 1) ^ (a + b) := by
        have hlt1 : a + b - 1 ≤ 1 := by linarith
        exact mul_le_mul hlt1 hpow_le (Real.rpow_nonneg (by positivity) _) zero_le_one
      rw [one_mul] at h1
      exact div_le_div_of_nonneg_left zero_le_one
        (mul_pos hp1 (Real.rpow_pos_of_pos (by positivity) _)) h1
    calc
      ∑ j ∈ Finset.Ico i k, polyStepSize β K₁ b j * polyStepSize α K₁ a j
          ≤ ∑ j ∈ Finset.Ico i k, (α * β) * (1 / (((j : ℝ) + 1) ^ (a + b))) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (α * β) * ∑ j ∈ Finset.Ico i k, 1 / (((j : ℝ) + 1) ^ (a + b)) := by
            rw [← Finset.mul_sum]
      _ ≤ (α * β) * ∑' j : ℕ, 1 / (((i : ℝ) + (j : ℝ) + 1) ^ (a + b)) :=
            mul_le_mul_of_nonneg_left hIco_le (mul_nonneg h.alpha_pos.le h.beta_pos.le)
      _ ≤ (α * β) *
            (1 / (((i : ℝ) + 1) ^ (a + b)) +
              1 / ((a + b - 1) * ((i : ℝ) + 1) ^ (a + b - 1))) :=
            mul_le_mul_of_nonneg_left htail (mul_nonneg h.alpha_pos.le h.beta_pos.le)
      _ ≤ (α * β) *
            (1 / ((a + b - 1) * ((i : ℝ) + 1) ^ (a + b - 1)) +
              1 / ((a + b - 1) * ((i : ℝ) + 1) ^ (a + b - 1))) :=
            mul_le_mul_of_nonneg_left (add_le_add_left hstep1 _)
              (mul_nonneg h.alpha_pos.le h.beta_pos.le)
      _ = (2 * α * β / (a + b - 1)) * (1 / (((i : ℝ) + 1) ^ (a + b - 1))) := by
            field_simp [hp1.ne', (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (i : ℝ) + 1)
              (a + b - 1)).ne']
            ring
  calc
    ∑ i ∈ Finset.range (k + 1), polyStepSize β K₁ b i *
        (∑ j ∈ Finset.Ico i k, polyStepSize β K₁ b j * polyStepSize α K₁ a j)
        ≤ ∑ i ∈ Finset.range (k + 1), C * (1 / (((i : ℝ) + 1) ^ (4 * a - 1))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
          have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
          have hβi : polyStepSize β K₁ b i ≤ β / ((i : ℝ) + 1) ^ b := by
            rw [polyStepSize_apply]
            exact div_le_div_of_nonneg_left h.beta_pos.le (Real.rpow_pos_of_pos hi_pos b)
              (Real.rpow_le_rpow hi_pos.le (by linarith [h.one_le_K₁])
                (by linarith [h.half_lt_a, h.a_lt_b]))
          have hsum_nn :
              0 ≤ ∑ j ∈ Finset.Ico i k, polyStepSize β K₁ b j * polyStepSize α K₁ a j :=
            Finset.sum_nonneg fun j _ ↦
              mul_nonneg (h.beta_seq_pos j).le (h.alpha_seq_pos j).le
          have hmul_le :
              polyStepSize β K₁ b i *
                  (∑ j ∈ Finset.Ico i k, polyStepSize β K₁ b j * polyStepSize α K₁ a j) ≤
                (β / ((i : ℝ) + 1) ^ b) *
                  ((2 * α * β / (a + b - 1)) * (1 / (((i : ℝ) + 1) ^ (a + b - 1)))) :=
            mul_le_mul hβi (hinner i) hsum_nn
              (div_nonneg h.beta_pos.le (Real.rpow_nonneg hi_pos.le b))
          have hcomb :
              (β / ((i : ℝ) + 1) ^ b) *
                  ((2 * α * β / (a + b - 1)) * (1 / (((i : ℝ) + 1) ^ (a + b - 1)))) =
                C * (1 / (((i : ℝ) + 1) ^ (a + 2 * b - 1))) := by
            dsimp [C]
            have hadd : b + (a + b - 1) = a + 2 * b - 1 := by ring
            rw [← hadd, Real.rpow_add hi_pos]
            have hb_ne : ((i : ℝ) + 1) ^ b ≠ 0 := (Real.rpow_pos_of_pos hi_pos b).ne'
            have hab_ne : ((i : ℝ) + 1) ^ (a + b - 1) ≠ 0 :=
              (Real.rpow_pos_of_pos hi_pos (a + b - 1)).ne'
            field_simp [hp1.ne', hb_ne, hab_ne]
          have hexp_le :
              ((i : ℝ) + 1) ^ (4 * a - 1) ≤ ((i : ℝ) + 1) ^ (a + 2 * b - 1) :=
            Real.rpow_le_rpow_of_exponent_le hi1 (by linarith)
          calc
            polyStepSize β K₁ b i *
                (∑ j ∈ Finset.Ico i k, polyStepSize β K₁ b j * polyStepSize α K₁ a j)
                ≤ C * (1 / (((i : ℝ) + 1) ^ (a + 2 * b - 1))) := hmul_le.trans_eq hcomb
            _ ≤ C * (1 / (((i : ℝ) + 1) ^ (4 * a - 1))) := by
                exact mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos hi_pos _) hexp_le)
                  hC_pos.le
    _ = C * ∑ i ∈ Finset.range (k + 1), 1 / (((i : ℝ) + 1) ^ (4 * a - 1)) := by
          rw [← Finset.mul_sum]
    _ ≤ D₅ := by
          exact mul_le_mul_of_nonneg_left
            (hsum_outer.sum_le_tsum (Finset.range (k + 1)) fun i _ ↦ by positivity) hC_pos.le

end DoubleSum

/-! ### 3. Logarithmic Sum Bound -/

section LogSum

/-- Elementary harmonic-logarithm bound:
`∑ i ∈ Finset.range (k + 1), 1 / ((i : ℝ) + 1) ≤ 1 + Real.log ((k : ℝ) + 1)`. -/
theorem sum_one_div_add_one_le_one_add_log (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), 1 / ((i : ℝ) + 1) ≤ 1 + Real.log ((k : ℝ) + 1) := by
  induction k with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hlog_step :
        1 / ((m : ℝ) + 2) ≤ Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1) := by
      have hratio : 0 < ((m : ℝ) + 2) / ((m : ℝ) + 1) := div_pos hm2 hm1
      have h1 : 1 - 1 / (((m : ℝ) + 2) / ((m : ℝ) + 1)) ≤
          Real.log (((m : ℝ) + 2) / ((m : ℝ) + 1)) := by
        have h := Real.one_sub_inv_le_log_of_pos hratio
        simpa only [one_div] using h
      rw [Real.log_div hm2.ne' hm1.ne'] at h1
      have hsimp : 1 - 1 / (((m : ℝ) + 2) / ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 2) := by
        field_simp [hm1.ne', hm2.ne']
        ring
      linarith
    have hcast : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by
      push_cast
      ring
    rw [hcast]
    linarith

/-- Logarithmic bound for `∑_{i=0}^k β_i α_i` under `IsGradStepSize`. -/
theorem IsGradStepSize.sum_mul_le {α β a b K₁ : ℝ} (h : IsGradStepSize α β a b K₁) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), polyStepSize β K₁ b i * polyStepSize α K₁ a i ≤
      (β * α) * (1 + Real.log ((k : ℝ) + 1)) := by
  have hβα_nn : 0 ≤ β * α := mul_nonneg h.beta_pos.le h.alpha_pos.le
  calc
    ∑ i ∈ Finset.range (k + 1), polyStepSize β K₁ b i * polyStepSize α K₁ a i
        ≤ ∑ i ∈ Finset.range (k + 1), (β * α) / ((i : ℝ) + K₁) :=
          Finset.sum_le_sum fun i _ ↦ h.mul_le_div i
    _ ≤ ∑ i ∈ Finset.range (k + 1), (β * α) * (1 / ((i : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [mul_one_div]
          exact div_le_div_of_nonneg_left hβα_nn (by positivity) (by linarith [h.one_le_K₁])
    _ = (β * α) * ∑ i ∈ Finset.range (k + 1), 1 / ((i : ℝ) + 1) := by
          rw [← Finset.mul_sum]
    _ ≤ (β * α) * (1 + Real.log ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (sum_one_div_add_one_le_one_add_log k) hβα_nn

end LogSum

/-! ### 4. Discrete Recurrences and Summation by Parts -/

section DiscreteRecurrences

/-- Exponential growth bound for `u (k + 1) ≤ (1 + c k) * u k + c k` with summable `c ≥ 0`:
`u k ≤ Real.exp (∑' i, c i) * (u 0 + ∑' i, c i)`. -/
theorem le_exp_tsum_mul_add_tsum_of_rec {u c : ℕ → ℝ}
    (hu0 : 0 ≤ u 0) (hc : ∀ k, 0 ≤ c k) (hc_sum : Summable c)
    (hrec : ∀ k, u (k + 1) ≤ (1 + c k) * u k + c k) (k : ℕ) :
    u k ≤ Real.exp (∑' i, c i) * (u 0 + ∑' i, c i) := by
  have hgron := discrete_gronwall (n₀ := 0) hu0 (fun n _ ↦ hrec n) (fun n _ ↦ hc n)
    (fun n _ ↦ hc n) (Nat.zero_le k)
  have hIco : Finset.Ico 0 k = Finset.range k := Nat.Ico_zero_eq_range k
  rw [hIco] at hgron
  have hsum_le : ∑ i ∈ Finset.range k, c i ≤ ∑' i, c i :=
    hc_sum.sum_le_tsum (Finset.range k) fun i _ ↦ hc i
  have hexp_le : Real.exp (∑ i ∈ Finset.range k, c i) ≤ Real.exp (∑' i, c i) :=
    Real.exp_le_exp.mpr hsum_le
  calc
    u k ≤ (u 0 + ∑ i ∈ Finset.range k, c i) * Real.exp (∑ i ∈ Finset.range k, c i) := hgron
    _ ≤ (u 0 + ∑' i, c i) * Real.exp (∑' i, c i) :=
          mul_le_mul (add_le_add_right hsum_le (u 0)) hexp_le (Real.exp_nonneg _)
            (add_nonneg hu0 (tsum_nonneg hc))
    _ = Real.exp (∑' i, c i) * (u 0 + ∑' i, c i) := mul_comm _ _

/-- Corollary of `le_exp_tsum_mul_add_tsum_of_rec` using `x ≤ exp x`:
`u k ≤ Real.exp (∑' i, c i) * (Real.exp (∑' i, c i) + u 0)`. -/
theorem le_exp_tsum_mul_exp_tsum_add_of_rec {u c : ℕ → ℝ}
    (hu0 : 0 ≤ u 0) (hc : ∀ k, 0 ≤ c k) (hc_sum : Summable c)
    (hrec : ∀ k, u (k + 1) ≤ (1 + c k) * u k + c k) (k : ℕ) :
    u k ≤ Real.exp (∑' i, c i) * (Real.exp (∑' i, c i) + u 0) := by
  have h1 := le_exp_tsum_mul_add_tsum_of_rec hu0 hc hc_sum hrec k
  have h2 : ∑' i, c i ≤ Real.exp (∑' i, c i) := by
    linarith [Real.add_one_le_exp (∑' i, c i)]
  calc
    u k ≤ Real.exp (∑' i, c i) * (u 0 + ∑' i, c i) := h1
    _ ≤ Real.exp (∑' i, c i) * (Real.exp (∑' i, c i) + u 0) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)

/-- Elementary Bernoulli inequality for `0 < p < 1` and `0 ≤ t`: `(1 + t) ^ p ≤ 1 + p * t`. -/
private lemma rpow_one_add_le_one_add_mul {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ht : 0 ≤ t) :
    (1 + t) ^ p ≤ 1 + p * t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · let g : ℝ → ℝ := fun s ↦ (1 + s) ^ p
    have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (p * (1 + s) ^ (p - 1)) s := by
      intro s hs
      have hs1 : 0 < 1 + s := by linarith [hs.1]
      have hadd : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 s := by
        simpa using (hasDerivAt_id s).const_add 1
      have hr := hadd.rpow_const (p := p) (Or.inl hs1.ne')
      convert hr using 1
      ring
    have hcont : ContinuousOn g (Set.Icc 0 t) :=
      fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ g (Set.Ioo 0 t) :=
      fun s hs ↦ (hderiv s (Set.Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g ht_pos hcont hdiff
    have hdc : deriv g c = p * (1 + c) ^ (p - 1) :=
      (hderiv c (Set.Ioo_subset_Icc_self hc)).deriv
    rw [hdc] at hslope
    have hc1 : (1 : ℝ) ≤ 1 + c := by linarith [hc.1]
    have hpow_le : (1 + c) ^ (p - 1) ≤ 1 := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le hc1 (show p - 1 ≤ 0 by linarith)
    have hslope_le : (g t - g 0) / (t - 0) ≤ p := by
      rw [← hslope]
      calc
        p * (1 + c) ^ (p - 1) ≤ p * 1 := mul_le_mul_of_nonneg_left hpow_le hp0.le
        _ = p := mul_one p
    have hmul : g t - g 0 ≤ p * t := by
      rw [sub_zero] at hslope_le
      exact (div_le_iff₀ ht_pos).mp hslope_le
    have hg0 : g 0 = 1 := by simp [g]
    dsimp [g] at hmul
    linarith

/-- Polynomial step-size ratio step: for `s = polyStepSize c K₁ p` with `0 < r`, `0 < c`,
`0 < p < 1`, `1 ≤ K₁`, and `(2 * p / (r * c)) ^ (1 / (1 - p)) ≤ K₁`, we have
`(1 - (r / 2) * s k) * s k ≤ s (k + 1)` for all `k : ℕ`. -/
private lemma polyStepSize_ratio_step {r c p K₁ : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hp0 : 0 < p) (hp1 : p < 1) (hK₁ : 1 ≤ K₁)
    (hK₁_ge : (2 * p / (r * c)) ^ (1 / (1 - p)) ≤ K₁) (k : ℕ) :
    (1 - (r / 2) * polyStepSize c K₁ p k) * polyStepSize c K₁ p k ≤
      polyStepSize c K₁ p (k + 1) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one hK₁
  have hbase : 0 < (k : ℝ) + K₁ := by positivity
  have hbase_ge : K₁ ≤ (k : ℝ) + K₁ := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hbase_rpow : 2 * p / (r * c) ≤ ((k : ℝ) + K₁) ^ (1 - p) := by
    have hpos_frac : 0 ≤ 2 * p / (r * c) := by positivity
    calc
      2 * p / (r * c)
          = ((2 * p / (r * c)) ^ (1 / (1 - p))) ^ (1 - p) := by
            rw [← Real.rpow_mul hpos_frac, one_div_mul_cancel h1p.ne', Real.rpow_one]
      _ ≤ K₁ ^ (1 - p) := Real.rpow_le_rpow (Real.rpow_nonneg hpos_frac _) hK₁_ge h1p.le
      _ ≤ ((k : ℝ) + K₁) ^ (1 - p) := Real.rpow_le_rpow hK₁_pos.le hbase_ge h1p.le
  have hp_div : p / ((k : ℝ) + K₁) ≤ (r / 2) * polyStepSize c K₁ p k := by
    rw [polyStepSize_apply]
    have hmul : 2 * p ≤ (r * c) * ((k : ℝ) + K₁) ^ (1 - p) := by
      have h1 := (div_le_iff₀ (mul_pos hr hc)).mp hbase_rpow
      linarith
    have hsplit : ((k : ℝ) + K₁) ^ (1 - p) = ((k : ℝ) + K₁) / ((k : ℝ) + K₁) ^ p := by
      rw [Real.rpow_sub hbase, Real.rpow_one]
    rw [hsplit] at hmul
    have hpow_pos : 0 < ((k : ℝ) + K₁) ^ p := Real.rpow_pos_of_pos hbase p
    rw [div_le_iff₀ hbase]
    have hmul2 : 2 * p * ((k : ℝ) + K₁) ^ p ≤ r * c * ((k : ℝ) + K₁) := by
      have := (le_div_iff₀ hpow_pos).mp (by
        calc
          2 * p ≤ r * c * (((k : ℝ) + K₁) / ((k : ℝ) + K₁) ^ p) := hmul
          _ = r * c * ((k : ℝ) + K₁) / ((k : ℝ) + K₁) ^ p := by ring)
      linarith
    have : p ≤ r / 2 * (c / ((k : ℝ) + K₁) ^ p) * ((k : ℝ) + K₁) := by
      have h3 : 2 * p ≤ r * c * ((k : ℝ) + K₁) / ((k : ℝ) + K₁) ^ p :=
        (le_div_iff₀ hpow_pos).mpr hmul2
      have h4 : r / 2 * (c / ((k : ℝ) + K₁) ^ p) * ((k : ℝ) + K₁) =
          (r * c * ((k : ℝ) + K₁) / ((k : ℝ) + K₁) ^ p) / 2 := by ring
      linarith
    exact this
  have hs_pos : 0 < polyStepSize c K₁ p k := polyStepSize_pos hc hK₁_pos k
  have hs1_pos : 0 < polyStepSize c K₁ p (k + 1) := polyStepSize_pos hc hK₁_pos (k + 1)
  have hratio :
      polyStepSize c K₁ p k / polyStepSize c K₁ p (k + 1) =
        (1 + 1 / ((k : ℝ) + K₁)) ^ p := by
    have hsplit : ((k + 1 : ℕ) : ℝ) + K₁ = ((k : ℝ) + K₁) * (1 + 1 / ((k : ℝ) + K₁)) := by
      push_cast
      field_simp [hbase.ne']
      ring
    rw [polyStepSize_apply, polyStepSize_apply, hsplit,
      Real.mul_rpow hbase.le (by positivity)]
    have hp1_pos : ((k : ℝ) + K₁) ^ p ≠ 0 := (Real.rpow_pos_of_pos hbase p).ne'
    have hp2_pos : (1 + 1 / ((k : ℝ) + K₁)) ^ p ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) p).ne'
    field_simp [hc.ne', hp1_pos, hp2_pos]
  have hbern :
      polyStepSize c K₁ p k / polyStepSize c K₁ p (k + 1) ≤
        1 + (r / 2) * polyStepSize c K₁ p k := by
    rw [hratio]
    calc
      (1 + 1 / ((k : ℝ) + K₁)) ^ p ≤ 1 + p * (1 / ((k : ℝ) + K₁)) :=
        rpow_one_add_le_one_add_mul hp0 hp1 (by positivity)
      _ = 1 + p / ((k : ℝ) + K₁) := by rw [mul_one_div]
      _ ≤ 1 + (r / 2) * polyStepSize c K₁ p k := by linarith
  have hprod :
      (1 - (r / 2) * polyStepSize c K₁ p k) * (1 + (r / 2) * polyStepSize c K₁ p k) ≤ 1 := by
    have hsq : 0 ≤ ((r / 2) * polyStepSize c K₁ p k) ^ 2 := sq_nonneg _
    nlinarith
  have hstep :
      polyStepSize c K₁ p k ≤
        (1 + (r / 2) * polyStepSize c K₁ p k) * polyStepSize c K₁ p (k + 1) :=
    (div_le_iff₀ hs1_pos).mp hbern
  have h1_nonneg : 0 ≤ 1 - (r / 2) * polyStepSize c K₁ p k ∨
      1 - (r / 2) * polyStepSize c K₁ p k ≤ 0 := le_total 0 _
  rcases h1_nonneg with hnn | hnp
  · calc
      (1 - (r / 2) * polyStepSize c K₁ p k) * polyStepSize c K₁ p k
          ≤ (1 - (r / 2) * polyStepSize c K₁ p k) *
              ((1 + (r / 2) * polyStepSize c K₁ p k) * polyStepSize c K₁ p (k + 1)) :=
            mul_le_mul_of_nonneg_left hstep hnn
      _ = ((1 - (r / 2) * polyStepSize c K₁ p k) * (1 + (r / 2) * polyStepSize c K₁ p k)) *
            polyStepSize c K₁ p (k + 1) := by ring
      _ ≤ 1 * polyStepSize c K₁ p (k + 1) :=
            mul_le_mul_of_nonneg_right hprod hs1_pos.le
      _ = polyStepSize c K₁ p (k + 1) := one_mul _
  · exact (mul_nonpos_of_nonpos_of_nonneg hnp hs_pos.le).trans hs1_pos.le

/-- Contraction recurrence bound for polynomial step sizes: under the ratio-step hypotheses plus
`r * s 0 ≤ 1` and `u (k + 1) ≤ (1 - r * s k) * u k + B * (s k) ^ 2` with `0 ≤ B`, we have
`u k ≤ max (u 0 / s 0) (2 * B / r) * s k` for all `k : ℕ`. -/
theorem contraction_rec_bound {u : ℕ → ℝ} {r c p K₁ B : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hp0 : 0 < p) (hp1 : p < 1) (hK₁ : 1 ≤ K₁)
    (hK₁_ge : (2 * p / (r * c)) ^ (1 / (1 - p)) ≤ K₁)
    (hrs0 : r * polyStepSize c K₁ p 0 ≤ 1)
    (hB : 0 ≤ B)
    (hrec : ∀ k, u (k + 1) ≤
      (1 - r * polyStepSize c K₁ p k) * u k + B * (polyStepSize c K₁ p k) ^ 2)
    (k : ℕ) :
    u k ≤ max (u 0 / polyStepSize c K₁ p 0) (2 * B / r) * polyStepSize c K₁ p k := by
  let s : ℕ → ℝ := polyStepSize c K₁ p
  let M : ℝ := max (u 0 / s 0) (2 * B / r)
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one hK₁
  have hs_pos : ∀ n, 0 < s n := polyStepSize_pos hc hK₁_pos
  have hs_anti : Antitone s := polyStepSize_antitone hc.le hK₁_pos hp0.le
  have hM_ge : 2 * B / r ≤ M := le_max_right _ _
  have hM_nn : 0 ≤ M := le_trans (div_nonneg (mul_nonneg zero_le_two hB) hr.le) hM_ge
  induction k with
  | zero =>
    have h1 : u 0 / s 0 ≤ M := le_max_left _ _
    exact (div_le_iff₀ (hs_pos 0)).mp h1
  | succ n ih =>
    have hrs_le : r * s n ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hs_anti (Nat.zero_le n)) hr.le).trans hrs0
    have h1_nn : 0 ≤ 1 - r * s n := sub_nonneg.mpr hrs_le
    have hstep := polyStepSize_ratio_step hr hc hp0 hp1 hK₁ hK₁_ge n
    have h2B : B ≤ (r / 2) * M := by
      have := (div_le_iff₀ hr).mp hM_ge
      linarith
    calc
      u (n + 1)
          ≤ (1 - r * s n) * u n + B * (s n) ^ 2 := hrec n
      _ ≤ (1 - r * s n) * (M * s n) + ((r / 2) * M) * (s n) ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left ih h1_nn
            have h2 := mul_le_mul_of_nonneg_right h2B (sq_nonneg (s n))
            linarith
      _ = M * ((1 - (r / 2) * s n) * s n) := by ring
      _ ≤ M * s (n + 1) := mul_le_mul_of_nonneg_left hstep hM_nn

/-- Weighted sum-of-products bound for polynomial step sizes: under the ratio-step hypotheses plus
`r * s 0 ≤ 1`,
`∑ i ∈ Finset.range k, (s i) ^ 2 * ∏ j ∈ Finset.Ico (i + 1) k, (1 - r * s j) ≤ (2 / r) * s k`. -/
theorem sum_sq_mul_prod_one_sub_le {r c p K₁ : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hp0 : 0 < p) (hp1 : p < 1) (hK₁ : 1 ≤ K₁)
    (hK₁_ge : (2 * p / (r * c)) ^ (1 / (1 - p)) ≤ K₁)
    (hrs0 : r * polyStepSize c K₁ p 0 ≤ 1) (k : ℕ) :
    ∑ i ∈ Finset.range k, (polyStepSize c K₁ p i) ^ 2 *
        ∏ j ∈ Finset.Ico (i + 1) k, (1 - r * polyStepSize c K₁ p j) ≤
      (2 / r) * polyStepSize c K₁ p k := by
  let s : ℕ → ℝ := polyStepSize c K₁ p
  let u : ℕ → ℝ := fun n ↦
    ∑ i ∈ Finset.range n, (s i) ^ 2 * ∏ j ∈ Finset.Ico (i + 1) n, (1 - r * s j)
  have hu0 : u 0 = 0 := by simp [u]
  have hu_rec : ∀ n, u (n + 1) ≤ (1 - r * s n) * u n + 1 * (s n) ^ 2 := by
    intro n
    have heq : u (n + 1) = (1 - r * s n) * u n + (s n) ^ 2 := by
      dsimp [u]
      rw [Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i + 1 ≤ n := Finset.mem_range.mp hi
      rw [Finset.prod_Ico_succ_top hi_le]
      ring
    linarith
  have hbound := contraction_rec_bound hr hc hp0 hp1 hK₁ hK₁_ge hrs0 zero_le_one hu_rec k
  have hmax : max (u 0 / s 0) (2 * 1 / r) = 2 / r := by
    rw [hu0, zero_div, mul_one]
    exact max_eq_right (div_nonneg zero_le_two hr.le)
  simpa only [u, s, hmax] using hbound

/-- Summation-by-parts upper bound: if `r` is antitone and nonnegative and `v` is nonnegative, then
`∑ i ∈ Finset.range (k + 1), r i * (v i - v (i + 1)) ≤ r 0 * v 0`. -/
theorem sum_antitone_mul_sub_le {r v : ℕ → ℝ}
    (hr_anti : Antitone r) (hr_nn : ∀ i, 0 ≤ r i) (hv_nn : ∀ i, 0 ≤ v i) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), r i * (v i - v (i + 1)) ≤ r 0 * v 0 := by
  have hid : ∀ n : ℕ,
      ∑ i ∈ Finset.range (n + 1), r i * (v i - v (i + 1)) =
        r 0 * v 0 - r n * v (n + 1) -
          ∑ i ∈ Finset.range n, (r i - r (i + 1)) * v (i + 1) := by
    intro n
    induction n with
    | zero =>
      simp [mul_sub]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring
  rw [hid k]
  have h1 : 0 ≤ r k * v (k + 1) := mul_nonneg (hr_nn k) (hv_nn (k + 1))
  have h2 : 0 ≤ ∑ i ∈ Finset.range k, (r i - r (i + 1)) * v (i + 1) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (sub_nonneg.mpr (hr_anti (Nat.le_succ i))) (hv_nn (i + 1))
  linarith

end DiscreteRecurrences

end Papers.arxiv_2501_10806
