module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared N. Lakhani, "Pseudo-Poisson
   Distributions with Nonlinear Conditional Rates", arXiv:2511.14741,
   https://arxiv.org/abs/2511.14741. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14741.LomaxBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Certified Interval and Analytic Bounds for Lomax Case I (`β' = -1`)

Provides analytic Taylor, Cauchy–Schwarz, Poisson peel-2, and certified rational interval
inequalities on `[5 / 4, 7]` supporting the sharp global Case I (`β' = -1`) correlation bound
in `LomaxCaseIBounds` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_14741

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Nat

/-! ### 1. Taylor, series, and Cauchy–Schwarz helpers -/

private def t6q (x : ℚ) : ℚ :=
  1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720

private def t7q (x : ℚ) : ℚ := t6q x + x ^ 7 / 4410

private def t8q (x : ℚ) : ℚ :=
  1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
    x ^ 6 / 720 + x ^ 7 / 5040 + x ^ 8 / 40320

private def t9q (x : ℚ) : ℚ := t8q x + x ^ 9 / 326592

private lemma t6q_le_exp {x : ℚ} (hx : 0 ≤ x) : (t6q x : ℝ) ≤ Real.exp (x : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (x : ℝ) by exact_mod_cast hx) 7
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h; push_cast [t6q]; linarith

private lemma exp_le_t7q {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp (x : ℝ) ≤ (t7q x : ℝ) := by
  have h := Real.exp_bound' (show (0 : ℝ) ≤ (x : ℝ) by exact_mod_cast h0)
    (show (x : ℝ) ≤ 1 by exact_mod_cast h1) (by norm_num : 0 < 7)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h; push_cast [t7q, t6q]; linarith

private lemma t8q_le_exp {x : ℚ} (hx : 0 ≤ x) : (t8q x : ℝ) ≤ Real.exp (x : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (x : ℝ) by exact_mod_cast hx) 9
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h; push_cast [t8q]; linarith

private lemma exp_le_t9q {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp (x : ℝ) ≤ (t9q x : ℝ) := by
  have h := Real.exp_bound' (show (0 : ℝ) ≤ (x : ℝ) by exact_mod_cast h0)
    (show (x : ℝ) ≤ 1 by exact_mod_cast h1) (by norm_num : 0 < 9)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h; push_cast [t9q, t8q]; linarith

private lemma t6q_pow8_le_exp {c : ℚ} (hc : 0 ≤ c) :
    ((t6q (c / 8) : ℝ) ^ 8) ≤ Real.exp (c : ℝ) := by
  have h0 : (0 : ℝ) ≤ (t6q (c / 8) : ℝ) := by dsimp [t6q]; push_cast; positivity
  have h := pow_le_pow_left₀ h0 (t6q_le_exp (div_nonneg hc (by norm_num))) 8
  rwa [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * ((c / 8 : ℚ) : ℝ) = (c : ℝ) by
    push_cast; ring] at h

private lemma exp_le_t7q_pow8 {c : ℚ} (h0 : 0 ≤ c) (h8 : c ≤ 8) :
    Real.exp (c : ℝ) ≤ (t7q (c / 8) : ℝ) ^ 8 := by
  have h := pow_le_pow_left₀ (Real.exp_pos _).le
    (exp_le_t7q (div_nonneg h0 (by norm_num)) (div_le_one_of_le₀ h8 (by norm_num))) 8
  rwa [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * ((c / 8 : ℚ) : ℝ) = (c : ℝ) by
    push_cast; ring] at h

/-- Closed form of `∑' i, (1 / ((i + 1) * (i + 2))) * (α' ^ i / i!)`. -/
theorem lomaxCaseI_tsum_one_two_inv_closed {α' : ℝ} (hα : α' ≠ 0) :
    ∑' i : ℕ, (1 / (((i : ℝ) + 1) * ((i : ℝ) + 2))) * (α' ^ i / (i ! : ℝ)) =
      (Real.exp α' - 1 - α') / α' ^ 2 := by
  have hsum := (hasSum_nat_add_iff' 2).mpr (Real.summable_pow_div_factorial α').hasSum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one] at hsum
  have hexp : ∑' n : ℕ, α' ^ n / (n ! : ℝ) = Real.exp α' := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)]
  rw [hexp] at hsum
  have hcongr : (fun i : ℕ ↦ (1 / (((i : ℝ) + 1) * ((i : ℝ) + 2))) * (α' ^ i / (i ! : ℝ))) =
      fun i : ℕ ↦ (α' ^ (i + 2) / ((i + 2).factorial : ℝ)) / α' ^ 2 := funext fun i ↦ by
    rw [Nat.factorial_succ (i + 1), Nat.factorial_succ i, pow_succ, pow_succ]; push_cast
    have h1 : (i : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (i : ℝ) + 2 ≠ 0 := by positivity
    have hif : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    field_simp [hα, h1, h2, hif]; ring
  rw [hcongr, tsum_div_const, hsum.tsum_eq]; ring

/-- Closed form `lomaxSeries 1 1 α' = (Real.exp α' - 1) / α'` for `α' ≠ 0`. -/
theorem lomaxCaseI_series_one_one_closed {α' : ℝ} (hα : α' ≠ 0) :
    lomaxSeries 1 1 α' = (Real.exp α' - 1) / α' := by
  rw [lomaxSeries_def]
  have hsum := (hasSum_nat_add_iff' 1).mpr (Real.summable_pow_div_factorial α').hasSum
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsum
  have hcongr : (fun i : ℕ ↦ (1 / ((i : ℝ) + 1)) ^ (1 : ℝ) * (α' ^ i / (i ! : ℝ))) =
      fun i : ℕ ↦ (α' ^ (i + 1) / ((i + 1).factorial : ℝ)) / α' := funext fun i ↦ by
    rw [Real.rpow_one, Nat.factorial_succ, pow_succ]; push_cast
    have hi : (i : ℝ) + 1 ≠ 0 := by positivity
    have hif : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    field_simp [hα, hi, hif]
  rw [hcongr, tsum_div_const, hsum.tsum_eq]
  have hexp : ∑' n : ℕ, α' ^ n / (n ! : ℝ) = Real.exp α' := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)]
  rw [hexp]

/-- Cauchy–Schwarz inequality for bounded observables under `poissonMeasure α'.toNNReal`. -/
theorem lomaxCaseI_cauchy_schwarz_poisson {α' : ℝ} (f g : ℕ → ℝ) (hf_bd : ∃ C, ∀ x, |f x| ≤ C)
    (hg_bd : ∃ C, ∀ x, |g x| ≤ C) :
    (∫ x : ℕ, f x * g x ∂poissonMeasure α'.toNNReal) ^ 2 ≤
      (∫ x : ℕ, f x ^ 2 ∂poissonMeasure α'.toNNReal) *
        (∫ x : ℕ, g x ^ 2 ∂poissonMeasure α'.toNNReal) := by
  let μ₀ := poissonMeasure α'.toNNReal
  rcases hf_bd with ⟨Cf, hCf⟩; rcases hg_bd with ⟨Cg, hCg⟩
  have hf_mem : MemLp f 2 μ₀ := MemLp.of_bound measurable_from_nat.aestronglyMeasurable Cf
    (Filter.Eventually.of_forall hCf)
  have hg_mem : MemLp g 2 μ₀ := MemLp.of_bound measurable_from_nat.aestronglyMeasurable Cg
    (Filter.Eventually.of_forall hCg)
  have hf2 := (memLp_two_iff_integrable_sq measurable_from_nat.aestronglyMeasurable).mp hf_mem
  have hg2 := (memLp_two_iff_integrable_sq measurable_from_nat.aestronglyMeasurable).mp hg_mem
  have hfg : Integrable (fun x ↦ f x * g x) μ₀ := hf_mem.integrable_mul hg_mem
  let A := ∫ x : ℕ, f x ^ 2 ∂μ₀
  let B := ∫ x : ℕ, f x * g x ∂μ₀
  have hnn : 0 ≤ ∫ x : ℕ, (A * g x - B * f x) ^ 2 ∂μ₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hcongr : (fun x : ℕ ↦ (A * g x - B * f x) ^ 2) =
      fun x : ℕ ↦ A ^ 2 * g x ^ 2 - 2 * A * B * (f x * g x) + B ^ 2 * f x ^ 2 :=
    funext fun x ↦ by ring
  have hsub_int : Integrable (fun x : ℕ ↦ A ^ 2 * g x ^ 2 - 2 * A * B * (f x * g x)) μ₀ :=
    (hg2.const_mul (A ^ 2)).sub (hfg.const_mul (2 * A * B))
  have hi := integral_add hsub_int (hf2.const_mul (B ^ 2))
  rw [integral_sub (hg2.const_mul _) (hfg.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul] at hi
  rw [hcongr] at hnn
  have hnn' : 0 ≤ A ^ 2 * ∫ x : ℕ, g x ^ 2 ∂μ₀ - 2 * A * B * (∫ x : ℕ, f x * g x ∂μ₀) +
      B ^ 2 * ∫ x : ℕ, f x ^ 2 ∂μ₀ := by linarith
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hz : ∀ x : ℕ, f x ^ 2 = 0 → f x * g x = 0 := fun x hx ↦ by
      rw [sq_eq_zero_iff.mp hx, zero_mul]
    have hB0 : B = 0 := by
      have hae : ∀ᵐ x ∂μ₀, f x ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf2).mp hA0.symm
      exact integral_eq_zero_of_ae (hae.mono fun x hx ↦ hz x hx)
    rw [show ∫ x, f x * g x ∂μ₀ = B from rfl, hB0, show ∫ x, f x ^ 2 ∂μ₀ = A from rfl, ← hA0]
    norm_num
  · have hsimp : A * (A * (∫ x : ℕ, g x ^ 2 ∂μ₀) - B ^ 2) =
        A ^ 2 * ∫ x : ℕ, g x ^ 2 ∂μ₀ - 2 * A * B * B + B ^ 2 * A := by ring
    change 0 ≤ A ^ 2 * ∫ x : ℕ, g x ^ 2 ∂μ₀ - 2 * A * B * B + B ^ 2 * A at hnn'
    rw [← hsimp] at hnn'
    nlinarith [(mul_nonneg_iff_of_pos_left hA_pos).mp hnn']

/-- Secant bound `Real.exp α' ≤ 1 + 2 * α'` on `[0, 5 / 4]`. -/
theorem lomaxCaseI_exp_le_one_add_two_mul {α' : ℝ} (h0 : 0 ≤ α') (h1 : α' ≤ 5 / 4) :
    Real.exp α' ≤ 1 + 2 * α' := by
  have hconv : Real.exp (5 / 4 : ℝ) ≤ (t7q (5 / 8) : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (Real.exp_pos _).le
      (exp_le_t7q (x := 5 / 8) (by norm_num) (by norm_num)) 2
    rwa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * ((5 / 8 : ℚ) : ℝ) = (5 / 4 : ℝ) by
      push_cast; ring] at h
  have hnum : ((t7q (5 / 8) : ℚ) : ℝ) ^ 2 ≤ 7 / 2 := by norm_num [t7q, t6q]
  have h54 : Real.exp (5 / 4 : ℝ) ≤ 1 + 2 * (5 / 4 : ℝ) := by linarith
  have hseg := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (5 / 4 : ℝ))
    (show (0 : ℝ) ≤ 1 - 4 / 5 * α' by linarith) (show (0 : ℝ) ≤ 4 / 5 * α' by linarith)
    (by ring)
  simp only [smul_eq_mul, mul_zero, Real.exp_zero, mul_one] at hseg
  rw [show (0 : ℝ) + 4 / 5 * α' * (5 / 4 : ℝ) = α' by ring] at hseg
  nlinarith

private lemma exp_tangent_le {a y : ℝ} : Real.exp a * (1 + (y - a)) ≤ Real.exp y := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y - a)) (Real.exp_pos a).le
  rw [← Real.exp_add, add_sub_cancel] at h
  linarith [h]

/-- Global Case I (`β' = -1`) tangent inequality `(1000 / 482)^2 * α' < 2 * exp α' - 1`. -/
theorem lomaxCaseI_two_exp_sub_one_gt (α' : ℝ) :
    (1000 / 482 : ℝ) ^ 2 * α' < 2 * Real.exp α' - 1 := by
  set c : ℝ := (1000 / 482 : ℝ) ^ 2
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  let y₁ : ℚ := 7663 / 10000
  let y₂ : ℚ := 7666 / 10000
  have hy12 : (y₁ : ℝ) ≤ (y₂ : ℝ) := by norm_num [y₁, y₂]
  have hy1_hi := exp_le_t9q (x := y₁) (by norm_num [y₁]) (by norm_num [y₁])
  have hy1_lo := t8q_le_exp (x := y₁) (by norm_num [y₁])
  have hy2_lo := t8q_le_exp (x := y₂) (by norm_num [y₂])
  have h1 : 2 * Real.exp (y₁ : ℝ) < c := by
    have : 2 * ((t9q y₁ : ℚ) : ℝ) < c := by norm_num [c, t9q, t8q, y₁]
    linarith
  have h2 : c < 2 * Real.exp (y₂ : ℝ) := by
    have : c < 2 * ((t8q y₂ : ℚ) : ℝ) := by norm_num [c, t8q, y₂]
    linarith
  have h3 : 0 < 2 * Real.exp (y₁ : ℝ) - 1 - c * (y₂ : ℝ) := by
    have : 0 < 2 * ((t8q y₁ : ℚ) : ℝ) - 1 - c * (y₂ : ℝ) := by norm_num [c, t8q, y₁, y₂]
    linarith
  rcases le_or_gt α' (y₁ : ℝ) with hy1 | hy1
  · have ht := mul_le_mul_of_nonneg_left (exp_tangent_le (a := (y₁ : ℝ)) (y := α')) zero_le_two
    have hs := mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr hy1)
    nlinarith
  · rcases le_or_gt α' (y₂ : ℝ) with hy2 | hy2
    · have hexp := Real.exp_le_exp.mpr hy1.le
      nlinarith
    · have ht := mul_le_mul_of_nonneg_left (exp_tangent_le (a := (y₂ : ℝ)) (y := α')) zero_le_two
      have hexp := Real.exp_le_exp.mpr hy12
      have hv2 : 0 < 2 * Real.exp (y₂ : ℝ) - 1 - c * (y₂ : ℝ) := by linarith
      have hs := mul_nonneg (sub_nonneg.mpr h2.le) (sub_nonneg.mpr hy2.le)
      nlinarith

/-- Penalty-adjusted tangent inequality on `[7 / 20, 7 / 10]` for Case I (`β' = -1`). -/
theorem lomaxCaseI_two_exp_sub_one_sub_pen_gt {α' : ℝ} (hlo : 7 / 20 ≤ α') (hhi : α' ≤ 7 / 10) :
    (1000 / 482 : ℝ) ^ 2 * α' +
      (if Real.exp α' ≤ 2 then (1 - α' - α' ^ 2 / 2) ^ 2 * (Real.exp α' - 1) / 4 else 0) <
      2 * Real.exp α' - 1 := by
  split_ifs with he2
  · have hsub : ∀ lo hi : ℚ, 0 ≤ lo → lo ≤ hi → hi ≤ 7 / 10 → (lo : ℝ) ≤ α' → α' ≤ (hi : ℝ) →
        (1000 / 482 : ℝ) ^ 2 * (hi : ℝ) +
          (1 - (lo : ℝ) - (lo : ℝ) ^ 2 / 2) ^ 2 * ((t7q hi : ℝ) - 1) / 4 <
          2 * (t6q hi : ℝ) - 1 ∧ 2 * (t7q hi : ℝ) ≤ (1000 / 482 : ℝ) ^ 2 →
        (1000 / 482 : ℝ) ^ 2 * α' +
          (1 - α' - α' ^ 2 / 2) ^ 2 * (Real.exp α' - 1) / 4 <
          2 * Real.exp α' - 1 := fun lo hi h0 hloh hhi7 halo hahi ⟨hmarg, hk⟩ ↦ by
      have hexp_hi_lb : (t6q hi : ℝ) ≤ Real.exp (hi : ℝ) := t6q_le_exp (by linarith)
      have hexp_hi_ub : Real.exp (hi : ℝ) ≤ (t7q hi : ℝ) :=
        exp_le_t7q (by linarith) (by linarith)
      have htan : Real.exp (hi : ℝ) * (1 + (α' - (hi : ℝ))) ≤ Real.exp α' := exp_tangent_le
      have h2_tan : 2 * Real.exp (hi : ℝ) - 1 - (1000 / 482 : ℝ) ^ 2 * (hi : ℝ) ≤
          2 * Real.exp α' - 1 - (1000 / 482 : ℝ) ^ 2 * α' := by
        have hslope : 2 * Real.exp (hi : ℝ) ≤ (1000 / 482 : ℝ) ^ 2 := by linarith
        have := mul_nonneg (sub_nonneg.mpr hslope) (sub_nonneg.mpr hahi)
        linarith
      have h1a : 0 ≤ 1 - α' - α' ^ 2 / 2 := by
        have hhi7r : (hi : ℝ) ≤ 7 / 10 := by simpa using (Rat.cast_le (K := ℝ)).mpr hhi7
        have : α' ≤ 7 / 10 := hahi.trans hhi7r
        nlinarith
      have h1lo : 1 - α' - α' ^ 2 / 2 ≤ 1 - (lo : ℝ) - (lo : ℝ) ^ 2 / 2 := by
        have : 0 ≤ (lo : ℝ) := by exact_mod_cast h0
        nlinarith
      have hsq : (1 - α' - α' ^ 2 / 2) ^ 2 ≤ (1 - (lo : ℝ) - (lo : ℝ) ^ 2 / 2) ^ 2 :=
        pow_le_pow_left₀ h1a h1lo 2
      have hexp_a_ub : Real.exp α' - 1 ≤ (t7q hi : ℝ) - 1 := by
        linarith [Real.exp_le_exp.mpr hahi]
      have hpen : (1 - α' - α' ^ 2 / 2) ^ 2 * (Real.exp α' - 1) / 4 ≤
          (1 - (lo : ℝ) - (lo : ℝ) ^ 2 / 2) ^ 2 * ((t7q hi : ℝ) - 1) / 4 := by
        have he_nn : 0 ≤ Real.exp α' - 1 := sub_nonneg.mpr (Real.one_le_exp (by linarith [hlo]))
        nlinarith [mul_le_mul hsq hexp_a_ub he_nn (by positivity)]
      linarith
    rcases le_or_gt α' (11 / 20 : ℝ) with h1 | h1
    · exact hsub (7 / 20) (11 / 20) (by norm_num) (by norm_num) (by norm_num)
        (by push_cast; exact hlo) (by push_cast; exact h1)
        ⟨by norm_num [t6q, t7q], by norm_num [t6q, t7q]⟩
    · rcases le_or_gt α' (13 / 20 : ℝ) with h2 | h2
      · exact hsub (11 / 20) (13 / 20) (by norm_num) (by norm_num) (by norm_num)
          (by push_cast; exact h1.le) (by push_cast; exact h2)
          ⟨by norm_num [t6q, t7q], by norm_num [t6q, t7q]⟩
      · exact hsub (13 / 20) (7 / 10) (by norm_num) (by norm_num) (by norm_num)
          (by push_cast; exact h2.le) (by push_cast; exact hhi)
          ⟨by norm_num [t6q, t7q], by norm_num [t6q, t7q]⟩
  · simpa [add_zero] using lomaxCaseI_two_exp_sub_one_gt α'

/-- Peel-2 Poisson upper bound for `E[(1 / (X₁ + 1)^2) * 1_{X₁ > 0}]`. -/
theorem lomaxCaseI_peel2_ub {α' : ℝ} (hα : 0 < α') :
    ∫ x₁ : ℕ, (if x₁ = 0 then (0 : ℝ) else (1 / ((x₁ : ℝ) + 1) ^ 2))
        ∂poissonMeasure α'.toNNReal ≤
      (Real.exp (-α') * α') / 24 + (Real.exp (-α') * α' ^ 2) / 288 +
        (5 / 4) * ((1 - (1 + α') * Real.exp (-α')) / α' ^ 2 - Real.exp (-α') / 2) := by
  let μ₀ := poissonMeasure α'.toNNReal
  let f : ℕ → ℝ := fun x₁ ↦ if x₁ = 0 then 0 else 1 / ((x₁ : ℝ) + 1) ^ 2
  let g₁ : ℕ → ℝ := fun x₁ ↦ if x₁ = 1 then 1 / 24 else if x₁ = 2 then 1 / 144 else 0
  let g₂ : ℕ → ℝ := fun x₁ ↦ if x₁ = 0 then 0 else 1 / (((x₁ : ℝ) + 1) * ((x₁ : ℝ) + 2))
  have hf_le : ∀ x₁ : ℕ, f x₁ ≤ g₁ x₁ + (5 / 4 : ℝ) * g₂ x₁ := fun x₁ ↦ by
    rcases x₁ with _ | x₁
    · simp [f, g₁, g₂]
    · rcases x₁ with _ | x₁
      · simp [f, g₁, g₂]; norm_num
      · rcases x₁ with _ | x₁
        · simp [f, g₁, g₂]; norm_num
        · dsimp [f, g₁, g₂]
          rw [zero_add, div_mul_div_comm, mul_one,
            div_le_div_iff₀ (by positivity) (by positivity)]
          have hx : (0 : ℝ) ≤ (x₁ : ℝ) := Nat.cast_nonneg x₁
          push_cast; nlinarith
  have hf_int : Integrable f μ₀ := Integrable.of_bound
    measurable_from_nat.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ by
      dsimp [f]; split_ifs
      · simp
      · rw [abs_of_nonneg (by positivity)]; exact div_le_one_of_le₀ (by
          have : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x; nlinarith) (by positivity))
  have hg1_int : Integrable g₁ μ₀ := Integrable.of_bound
    measurable_from_nat.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ by
      dsimp [g₁]; split_ifs <;> norm_num)
  have hg2_int : Integrable g₂ μ₀ := Integrable.of_bound
    measurable_from_nat.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ by
      dsimp [g₂]; split_ifs
      · simp
      · rw [abs_of_nonneg (by positivity)]; exact div_le_one_of_le₀ (by
          have : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x; nlinarith) (by positivity))
  have hg_mono : ∫ x : ℕ, f x ∂μ₀ ≤ ∫ x : ℕ, (g₁ x + (5 / 4 : ℝ) * g₂ x) ∂μ₀ :=
    integral_mono hf_int (hg1_int.add (hg2_int.const_mul (5 / 4))) hf_le
  rw [integral_add hg1_int (hg2_int.const_mul (5 / 4)), integral_const_mul] at hg_mono
  have hg1_val : ∫ x₁ : ℕ, g₁ x₁ ∂μ₀ =
      (Real.exp (-α') * α') / 24 + (Real.exp (-α') * α' ^ 2) / 288 := by
    rw [integral_poissonMeasure' hg1_int]
    rw [tsum_eq_sum (s := ({1, 2} : Finset ℕ)) fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [g₁, hn.1, hn.2]]
    simp [g₁, Real.coe_toNNReal _ hα.le, Nat.factorial]; ring
  have hg2_val : ∫ x₁ : ℕ, g₂ x₁ ∂μ₀ =
      (1 - (1 + α') * Real.exp (-α')) / α' ^ 2 - Real.exp (-α') / 2 := by
    rw [integral_poissonMeasure' hg2_int]
    let q : ℕ → ℝ := fun i ↦ Real.exp (-α') *
      ((1 / (((i : ℝ) + 1) * ((i : ℝ) + 2))) * (α' ^ i / (i ! : ℝ)))
    have hq_sum : Summable q :=
      ((Real.summable_pow_div_factorial α').of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦
        mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by
          have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i; nlinarith))).mul_left _
    have hsum_q : ∑' i : ℕ, q i = (1 - (1 + α') * Real.exp (-α')) / α' ^ 2 := by
      rw [tsum_mul_left, lomaxCaseI_tsum_one_two_inv_closed hα.ne', Real.exp_neg]
      have := Real.exp_ne_zero α'; field_simp [hα.ne']; ring
    have h0_eq :
        (∑' i : ℕ, (Real.exp (-↑α'.toNNReal) * ↑α'.toNNReal ^ i / (i ! : ℝ)) • g₂ i) + q 0 =
          ∑' i : ℕ, q i := by
      have hcongr :
          (fun i : ℕ ↦ (Real.exp (-↑α'.toNNReal) * ↑α'.toNNReal ^ i / (i ! : ℝ)) • g₂ i) =
            fun i ↦ q i - (if i = 0 then q 0 else 0) := funext fun i ↦ by
        rcases i with _ | i
        · simp [g₂, q]
        · simp [g₂, q, Real.coe_toNNReal _ hα.le]; ring
      have hq0_sum : Summable (fun i : ℕ ↦ if i = 0 then q 0 else 0) :=
        summable_of_ne_finset_zero (s := {0}) fun b hb ↦ by
          rw [Finset.mem_singleton] at hb; simp [hb]
      have hq0_t : ∑' i : ℕ, (if i = 0 then q 0 else 0) = q 0 := by
        rw [tsum_eq_single 0 (fun b hb ↦ by simp [hb])]; simp
      rw [hcongr, hq_sum.tsum_sub hq0_sum, hq0_t]
      ring
    have hq0_val : q 0 = Real.exp (-α') / 2 := by simp [q]; ring
    linarith [h0_eq, hsum_q, hq0_val]
  linarith [hg_mono, hg1_val, hg2_val]

/-! ### 2. Certified rational interval table for `[5 / 4, 7]` -/

private structure Q where
  n : ℤ
  dm1 : ℕ

private def qmk (n : ℤ) (d : ℕ) : Q := ⟨n, d - 1⟩

private def Q.ofInt (k : ℤ) : Q := ⟨k, 0⟩

private noncomputable def Q.toReal (a : Q) : ℝ := (a.n : ℝ) / ((a.dm1 : ℝ) + 1)

private def Q.neg (a : Q) : Q := ⟨-a.n, a.dm1⟩

private def Q.add (a b : Q) : Q :=
  ⟨a.n * ((b.dm1 : ℤ) + 1) + b.n * ((a.dm1 : ℤ) + 1), a.dm1 * b.dm1 + a.dm1 + b.dm1⟩

private def Q.sub (a b : Q) : Q := Q.add a (Q.neg b)

private def Q.mul (a b : Q) : Q := ⟨a.n * b.n, a.dm1 * b.dm1 + a.dm1 + b.dm1⟩

private def Q.pow (a : Q) : ℕ → Q
  | 0 => Q.ofInt 1
  | k + 1 => Q.mul a (Q.pow a k)

private def Q.pow2 (a : Q) : Q := Q.mul a a

private def Q.pow8 (a : Q) : Q := Q.pow2 (Q.pow2 (Q.pow2 a))

private def Q.divEight (a : Q) : Q := ⟨a.n, a.dm1 * 8 + 7⟩

private def Q.le (a b : Q) : Bool :=
  decide (a.n * ((b.dm1 : ℤ) + 1) ≤ b.n * ((a.dm1 : ℤ) + 1))

private def Q.lt (a b : Q) : Bool :=
  decide (a.n * ((b.dm1 : ℤ) + 1) < b.n * ((a.dm1 : ℤ) + 1))

private lemma Q.den_pos (a : Q) : (0 : ℝ) < (a.dm1 : ℝ) + 1 := by positivity

private lemma Q.toReal_ofInt (k : ℤ) : (Q.ofInt k).toReal = (k : ℝ) := by
  simp [Q.ofInt, Q.toReal]

private lemma Q.toReal_neg (a : Q) : (Q.neg a).toReal = -a.toReal := by
  simp [Q.neg, Q.toReal, neg_div]

private lemma Q.toReal_add (a b : Q) : (Q.add a b).toReal = a.toReal + b.toReal := by
  simp only [Q.add, Q.toReal]
  push_cast
  have ha : (a.dm1 : ℝ) + 1 ≠ 0 := (Q.den_pos a).ne'
  have hb : (b.dm1 : ℝ) + 1 ≠ 0 := (Q.den_pos b).ne'
  have hden : (a.dm1 : ℝ) * (b.dm1 : ℝ) + (a.dm1 : ℝ) + (b.dm1 : ℝ) + 1 =
      ((a.dm1 : ℝ) + 1) * ((b.dm1 : ℝ) + 1) := by ring
  rw [hden]; field_simp [ha, hb]

private lemma Q.toReal_sub (a b : Q) : (Q.sub a b).toReal = a.toReal - b.toReal := by
  rw [Q.sub, Q.toReal_add, Q.toReal_neg, sub_eq_add_neg]

private lemma Q.toReal_mul (a b : Q) : (Q.mul a b).toReal = a.toReal * b.toReal := by
  simp only [Q.mul, Q.toReal]
  push_cast
  have hden : (a.dm1 : ℝ) * (b.dm1 : ℝ) + (a.dm1 : ℝ) + (b.dm1 : ℝ) + 1 =
      ((a.dm1 : ℝ) + 1) * ((b.dm1 : ℝ) + 1) := by ring
  rw [hden, ← div_mul_div_comm]

private lemma Q.toReal_pow (a : Q) (k : ℕ) : (Q.pow a k).toReal = a.toReal ^ k := by
  induction k with
  | zero => simp [Q.pow, Q.toReal_ofInt]
  | succ k ih => simp [Q.pow, Q.toReal_mul, ih, pow_succ']

private lemma Q.toReal_pow8 (a : Q) : (Q.pow8 a).toReal = a.toReal ^ 8 := by
  simp only [Q.pow8, Q.pow2, Q.toReal_mul]; ring

private lemma Q.toReal_divEight (a : Q) : (Q.divEight a).toReal = a.toReal / 8 := by
  simp only [Q.divEight, Q.toReal]
  push_cast
  rw [show ((a.dm1 : ℝ) * 8 + 7) + 1 = ((a.dm1 : ℝ) + 1) * 8 by ring, div_div]

private lemma Q.le_iff (a b : Q) : Q.le a b = true ↔ a.toReal ≤ b.toReal := by
  simp only [Q.le, Q.toReal, decide_eq_true_eq, div_le_div_iff₀ (Q.den_pos a) (Q.den_pos b)]
  exact_mod_cast Iff.rfl

private lemma Q.lt_iff (a b : Q) : Q.lt a b = true ↔ a.toReal < b.toReal := by
  simp only [Q.lt, Q.toReal, decide_eq_true_eq, div_lt_div_iff₀ (Q.den_pos a) (Q.den_pos b)]
  exact_mod_cast Iff.rfl

private lemma Q.nonneg_of_le {a : Q} (h : Q.le (Q.ofInt 0) a = true) : 0 ≤ a.toReal := by
  have := (Q.le_iff (Q.ofInt 0) a).mp h
  simpa [Q.toReal_ofInt] using this

private lemma Q.pos_of_lt {a : Q} (h : Q.lt (Q.ofInt 0) a = true) : 0 < a.toReal := by
  have := (Q.lt_iff (Q.ofInt 0) a).mp h
  simpa [Q.toReal_ofInt] using this

private def t6Q (x : Q) : Q :=
  let D : ℤ := (x.dm1 : ℤ) + 1
  let d1 : ℕ := x.dm1 + 1
  let num : ℤ := 720 * D ^ 6 + 720 * x.n * D ^ 5 + 360 * x.n ^ 2 * D ^ 4 +
    120 * x.n ^ 3 * D ^ 3 + 30 * x.n ^ 4 * D ^ 2 + 6 * x.n ^ 5 * D + x.n ^ 6
  ⟨num, 720 * d1 ^ 6 - 1⟩

private def t7Q (x : Q) : Q :=
  let D : ℤ := (x.dm1 : ℤ) + 1
  let d1 : ℕ := x.dm1 + 1
  let num6 : ℤ := 720 * D ^ 6 + 720 * x.n * D ^ 5 + 360 * x.n ^ 2 * D ^ 4 +
    120 * x.n ^ 3 * D ^ 3 + 30 * x.n ^ 4 * D ^ 2 + 6 * x.n ^ 5 * D + x.n ^ 6
  ⟨num6 * 49 * D + 8 * x.n ^ 7, 35280 * d1 ^ 7 - 1⟩

private lemma t6Q_toReal (x : Q) :
    (t6Q x).toReal = 1 + x.toReal + x.toReal ^ 2 / 2 + x.toReal ^ 3 / 6 +
      x.toReal ^ 4 / 24 + x.toReal ^ 5 / 120 + x.toReal ^ 6 / 720 := by
  have hd1 : 1 ≤ 720 * (x.dm1 + 1) ^ 6 :=
    Nat.mul_pos (by decide) (pow_pos (Nat.succ_pos _) _)
  have hd_cast : (((720 * (x.dm1 + 1) ^ 6 - 1 : ℕ) : ℝ) + 1) =
      720 * ((x.dm1 : ℝ) + 1) ^ 6 := by
    rw [Nat.cast_sub hd1, Nat.cast_one, sub_add_cancel]; push_cast; ring
  simp only [t6Q, Q.toReal]
  rw [hd_cast]
  have hD : (x.dm1 : ℝ) + 1 ≠ 0 := (Q.den_pos x).ne'
  push_cast
  field_simp [hD]; ring

private lemma t7Q_toReal (x : Q) :
    (t7Q x).toReal = (t6Q x).toReal + x.toReal ^ 7 / 4410 := by
  have hd1 : 1 ≤ 35280 * (x.dm1 + 1) ^ 7 :=
    Nat.mul_pos (by decide) (pow_pos (Nat.succ_pos _) _)
  have hd_cast : (((35280 * (x.dm1 + 1) ^ 7 - 1 : ℕ) : ℝ) + 1) =
      35280 * ((x.dm1 : ℝ) + 1) ^ 7 := by
    rw [Nat.cast_sub hd1, Nat.cast_one, sub_add_cancel]; push_cast; ring
  rw [t6Q_toReal]
  simp only [t7Q, Q.toReal]
  rw [hd_cast]
  have hD : (x.dm1 : ℝ) + 1 ≠ 0 := (Q.den_pos x).ne'
  push_cast
  field_simp [hD]; ring

private lemma t6Q_le_exp {x : Q} (hx : 0 ≤ x.toReal) : (t6Q x).toReal ≤ Real.exp x.toReal := by
  have h := Real.sum_le_exp_of_nonneg hx 7
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h
  rw [t6Q_toReal]; linarith

private lemma exp_le_t7Q {x : Q} (h0 : 0 ≤ x.toReal) (h1 : x.toReal ≤ 1) :
    Real.exp x.toReal ≤ (t7Q x).toReal := by
  have h := Real.exp_bound' h0 h1 (by norm_num : 0 < 7)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h
  rw [t7Q_toReal, t6Q_toReal]; linarith

private lemma t6Q_pow8_le_exp {c : Q} (hc : 0 ≤ c.toReal) :
    ((t6Q (Q.divEight c)).toReal ^ 8) ≤ Real.exp c.toReal := by
  have h0 : 0 ≤ (t6Q (Q.divEight c)).toReal := by
    rw [t6Q_toReal, Q.toReal_divEight]; positivity
  have hc8 : 0 ≤ (Q.divEight c).toReal := by rw [Q.toReal_divEight]; positivity
  have h := pow_le_pow_left₀ h0 (t6Q_le_exp hc8) 8
  rwa [← Real.exp_nat_mul, Q.toReal_divEight,
    show ((8 : ℕ) : ℝ) * (c.toReal / 8) = c.toReal by push_cast; ring] at h

private lemma exp_le_t7Q_pow8 {c : Q} (h0 : 0 ≤ c.toReal) (h8 : c.toReal ≤ 8) :
    Real.exp c.toReal ≤ (t7Q (Q.divEight c)).toReal ^ 8 := by
  have h := pow_le_pow_left₀ (Real.exp_pos _).le
    (@exp_le_t7Q (Q.divEight c) (by rw [Q.toReal_divEight]; linarith)
      (by rw [Q.toReal_divEight]; linarith)) 8
  rwa [← Real.exp_nat_mul, Q.toReal_divEight,
    show ((8 : ℕ) : ℝ) * (c.toReal / 8) = c.toReal by push_cast; ring] at h

private def case1Aq (hi c3 c5 : Q) : Q :=
  let k1 := Q.pow (qmk 1000 482) 2
  Q.sub (Q.mul (Q.sub (Q.ofInt 1) c3) (Q.sub (qmk 13 10) c3))
    (Q.mul (Q.mul k1 hi) (Q.pow (Q.sub c5 c3) 2))

private def case1Bq (hi c3 c5 : Q) : Q :=
  let k1 := Q.pow (qmk 1000 482) 2
  Q.mul (Q.mul (Q.mul (Q.ofInt (-2)) k1) hi) (Q.mul c3 (Q.sub c5 c3))

private def case1Cq (hi c2 c3 : Q) : Q :=
  let k1 := Q.pow (qmk 1000 482) 2
  Q.sub (Q.mul c2 (Q.sub (Q.ofInt 2) c2)) (Q.mul (Q.mul k1 hi) (Q.pow c3 2))

private def case1PeelLhs (lo hi c2 c3 : Q) : Q :=
  let lo2 := Q.pow lo 2
  let peel1 := Q.mul c3 (Q.add (Q.mul hi (qmk 1 24)) (Q.mul (Q.pow hi 2) (qmk 1 288)))
  let peel2Num := Q.sub (Q.sub (Q.ofInt 1) (Q.mul (Q.add (Q.ofInt 1) lo) c2))
    (Q.mul (Q.mul c2 lo2) (qmk 1 2))
  Q.add (Q.mul peel1 lo2) (Q.mul (qmk 5 4) peel2Num)

private lemma case1Aq_toReal (hi c3 c5 : Q) :
    (case1Aq hi c3 c5).toReal = (1 - c3.toReal) * (13 / 10 - c3.toReal) -
      (1000 / 482 : ℝ) ^ 2 * hi.toReal * (c5.toReal - c3.toReal) ^ 2 := by
  have hk1 : (qmk 1000 482).toReal = 1000 / 482 := by simp [qmk, Q.toReal]; norm_num
  have h13 : (qmk 13 10).toReal = 13 / 10 := by simp [qmk, Q.toReal]; norm_num
  simp only [case1Aq, Q.toReal_sub, Q.toReal_mul, Q.toReal_pow, Q.toReal_ofInt, hk1, h13]
  push_cast; ring

private lemma case1Bq_toReal (hi c3 c5 : Q) :
    (case1Bq hi c3 c5).toReal =
      -2 * (1000 / 482 : ℝ) ^ 2 * hi.toReal * c3.toReal * (c5.toReal - c3.toReal) := by
  have hk1 : (qmk 1000 482).toReal = 1000 / 482 := by simp [qmk, Q.toReal]; norm_num
  simp only [case1Bq, Q.toReal_sub, Q.toReal_mul, Q.toReal_pow, Q.toReal_ofInt, hk1]
  push_cast; ring

private lemma case1Cq_toReal (hi c2 c3 : Q) :
    (case1Cq hi c2 c3).toReal =
      c2.toReal * (2 - c2.toReal) - (1000 / 482 : ℝ) ^ 2 * hi.toReal * c3.toReal ^ 2 := by
  have hk1 : (qmk 1000 482).toReal = 1000 / 482 := by simp [qmk, Q.toReal]; norm_num
  simp only [case1Cq, Q.toReal_sub, Q.toReal_mul, Q.toReal_pow, Q.toReal_ofInt, hk1]
  push_cast; ring

private lemma case1PeelLhs_toReal (lo hi c2 c3 : Q) :
    (case1PeelLhs lo hi c2 c3).toReal =
      c3.toReal * (hi.toReal / 24 + hi.toReal ^ 2 / 288) * lo.toReal ^ 2 +
        (5 / 4 : ℝ) * (1 - (1 + lo.toReal) * c2.toReal - c2.toReal * lo.toReal ^ 2 / 2) := by
  have h24 : (qmk 1 24).toReal = 1 / 24 := by simp [qmk, Q.toReal]; norm_num
  have h288 : (qmk 1 288).toReal = 1 / 288 := by simp [qmk, Q.toReal]; norm_num
  have h2 : (qmk 1 2).toReal = 1 / 2 := by simp [qmk, Q.toReal]; norm_num
  have h54 : (qmk 5 4).toReal = 5 / 4 := by simp [qmk, Q.toReal]; norm_num
  simp only [case1PeelLhs, Q.toReal_add, Q.toReal_sub, Q.toReal_mul, Q.toReal_pow,
    Q.toReal_ofInt, h24, h288, h2, h54]
  push_cast; ring

private def checkCase1Iv (iv : Q × Q × Q × Q × Q × Q) : Bool :=
  let (lo, hi, c2, c3, c4, c5) := iv
  let q0 := Q.ofInt 0
  let q1 := Q.ofInt 1
  let q4 := Q.ofInt 4
  let q7 := Q.ofInt 7
  let aq := case1Aq hi c3 c5
  let bq := case1Bq hi c3 c5
  let cq := case1Cq hi c2 c3
  Q.lt q0 lo && Q.lt lo hi && Q.le hi q7 && Q.le q0 c2 && Q.le c3 q1 &&
    Q.le (Q.mul c2 (Q.pow8 (t7Q (Q.divEight hi)))) q1 &&
    Q.le q1 (Q.mul c3 (Q.pow8 (t6Q (Q.divEight lo)))) &&
    Q.le (case1PeelLhs lo hi c2 c3) (Q.mul c4 (Q.pow lo 2)) &&
    Q.le q0 c4 && Q.le q0 c5 && Q.le (Q.mul (Q.sub q1 c2) c4) (Q.pow c5 2) &&
    Q.lt q0 aq && Q.lt (Q.pow bq 2) (Q.mul (Q.mul q4 aq) cq)

private lemma case1_of_checkCase1Iv {iv : Q × Q × Q × Q × Q × Q} (hc : checkCase1Iv iv = true)
    {a J u : ℝ} (ha1 : iv.1.toReal ≤ a) (ha2 : a ≤ iv.2.1.toReal) (hJ0 : 0 ≤ J)
    (hJ : J ≤ (Real.exp (-a) * a) / 24 + (Real.exp (-a) * a ^ 2) / 288 +
      (5 / 4) * ((1 - (1 + a) * Real.exp (-a)) / a ^ 2 - Real.exp (-a) / 2))
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1000 / 482 : ℝ) ^ 2 * a *
        (Real.exp (-a) * (1 - u) + Real.sqrt ((1 - Real.exp (-a)) * J) * u) ^ 2 <
      Real.exp (-a) * (2 - Real.exp (-a)) + (1 - Real.exp (-a)) * (13 / 10 - Real.exp (-a)) *
        u ^ 2 := by
  rcases iv with ⟨lo, hi, c2, c3, c4, c5⟩
  unfold checkCase1Iv at hc
  simp only [Bool.and_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlo0, hlohi⟩, hhi7⟩, hc20⟩, hc31⟩, hc2e⟩, hc3e⟩, hc4_def⟩,
    hc40⟩, hc50⟩, hc5_def⟩, haq⟩, hdisc⟩
  have hlo_pos : 0 < lo.toReal := Q.pos_of_lt hlo0
  have hlohi_r : lo.toReal < hi.toReal := (Q.lt_iff _ _).mp hlohi
  have hhi_pos : 0 < hi.toReal := hlo_pos.trans hlohi_r
  have ha_pos : 0 < a := hlo_pos.trans_le ha1
  have hhi_le : hi.toReal ≤ 7 := by
    have := (Q.le_iff _ _).mp hhi7
    simp only [Q.toReal_ofInt, Int.cast_ofNat] at this; exact this
  have ha_le8 : a ≤ 8 := ha2.trans (by linarith)
  have hexp_hi : Real.exp a ≤ (t7Q (Q.divEight hi)).toReal ^ 8 :=
    (Real.exp_le_exp.mpr ha2).trans (exp_le_t7Q_pow8 hhi_pos.le (by linarith))
  have hexp_lo : (t6Q (Q.divEight lo)).toReal ^ 8 ≤ Real.exp a :=
    (t6Q_pow8_le_exp hlo_pos.le).trans (Real.exp_le_exp.mpr ha1)
  have ht6_pos : 0 < (t6Q (Q.divEight lo)).toReal ^ 8 := by
    have h0 : 0 < (t6Q (Q.divEight lo)).toReal := by
      rw [t6Q_toReal, Q.toReal_divEight]; positivity
    exact pow_pos h0 8
  have hc2_nn : 0 ≤ c2.toReal := Q.nonneg_of_le hc20
  have hc3_le1 : c3.toReal ≤ 1 := by
    have := (Q.le_iff _ _).mp hc31
    simp only [Q.toReal_ofInt, Int.cast_one] at this; exact this
  have hc4_nn : 0 ≤ c4.toReal := Q.nonneg_of_le hc40
  have hc5_nn : 0 ≤ c5.toReal := Q.nonneg_of_le hc50
  have hp0_lo : c2.toReal ≤ Real.exp (-a) := by
    rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos a)]
    have hc2e_r := (Q.le_iff _ _).mp hc2e
    simp only [Q.toReal_mul, Q.toReal_pow8, Q.toReal_ofInt, Int.cast_one] at hc2e_r
    exact (mul_le_mul_of_nonneg_left hexp_hi hc2_nn).trans hc2e_r
  have hp0_hi : Real.exp (-a) ≤ c3.toReal := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos a)]
    have hc3e_r := (Q.le_iff _ _).mp hc3e
    simp only [Q.toReal_mul, Q.toReal_pow8, Q.toReal_ofInt, Int.cast_one] at hc3e_r
    have hc3_nn : 0 ≤ c3.toReal := by
      by_contra hc3n; push Not at hc3n
      have : c3.toReal * (t6Q (Q.divEight lo)).toReal ^ 8 < 0 := mul_neg_of_neg_of_pos hc3n ht6_pos
      linarith
    exact hc3e_r.trans (mul_le_mul_of_nonneg_left hexp_lo hc3_nn)
  have hp0_pos : 0 < Real.exp (-a) := Real.exp_pos _
  have hp0_lt1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha_pos)
  have hpeel1 : (Real.exp (-a) * a) / 24 + (Real.exp (-a) * a ^ 2) / 288 ≤
      c3.toReal * (hi.toReal / 24 + hi.toReal ^ 2 / 288) := by
    have ha_nn := ha_pos.le
    have hpoly : a / 24 + a ^ 2 / 288 ≤ hi.toReal / 24 + hi.toReal ^ 2 / 288 := by nlinarith
    calc (Real.exp (-a) * a) / 24 + (Real.exp (-a) * a ^ 2) / 288
        = Real.exp (-a) * (a / 24 + a ^ 2 / 288) := by ring
      _ ≤ c3.toReal * (hi.toReal / 24 + hi.toReal ^ 2 / 288) :=
          mul_le_mul hp0_hi hpoly (by positivity) (hp0_pos.le.trans hp0_hi)
  have hpeel2 : (1 - (1 + a) * Real.exp (-a)) / a ^ 2 - Real.exp (-a) / 2 ≤
      (1 - (1 + lo.toReal) * c2.toReal) / lo.toReal ^ 2 - c2.toReal / 2 := by
    have h1a_le : 0 ≤ 1 - (1 + a) * Real.exp (-a) := by
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp a) hp0_pos.le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
      linarith
    have hmul_lo : (1 + lo.toReal) * c2.toReal ≤ (1 + a) * Real.exp (-a) :=
      mul_le_mul (by linarith) hp0_lo hc2_nn (by positivity)
    have hinv_a : 1 / a ^ 2 ≤ 1 / lo.toReal ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hlo_pos) (pow_le_pow_left₀ hlo_pos.le ha1 2)
    have hdiv : (1 - (1 + a) * Real.exp (-a)) / a ^ 2 ≤
        (1 - (1 + lo.toReal) * c2.toReal) / lo.toReal ^ 2 :=
      calc (1 - (1 + a) * Real.exp (-a)) / a ^ 2
          = (1 - (1 + a) * Real.exp (-a)) * (1 / a ^ 2) := div_eq_mul_one_div _ _
        _ ≤ (1 - (1 + lo.toReal) * c2.toReal) * (1 / lo.toReal ^ 2) :=
            mul_le_mul (by linarith) hinv_a (by positivity) (by linarith)
        _ = (1 - (1 + lo.toReal) * c2.toReal) / lo.toReal ^ 2 := (div_eq_mul_one_div _ _).symm
    linarith
  have hJ_le : J ≤ c4.toReal := by
    have hc4_r0 := (Q.le_iff _ _).mp hc4_def
    rw [case1PeelLhs_toReal, Q.toReal_mul, Q.toReal_pow] at hc4_r0
    have hc4_r : c3.toReal * (hi.toReal / 24 + hi.toReal ^ 2 / 288) +
        (5 / 4 : ℝ) * ((1 - (1 + lo.toReal) * c2.toReal) / lo.toReal ^ 2 - c2.toReal / 2) ≤
        c4.toReal := by
      have hlo2_pos : 0 < lo.toReal ^ 2 := sq_pos_of_pos hlo_pos
      rw [← mul_le_mul_iff_left₀ hlo2_pos]
      calc (c3.toReal * (hi.toReal / 24 + hi.toReal ^ 2 / 288) +
            (5 / 4 : ℝ) * ((1 - (1 + lo.toReal) * c2.toReal) / lo.toReal ^ 2 - c2.toReal / 2)) *
            lo.toReal ^ 2
          = c3.toReal * (hi.toReal / 24 + hi.toReal ^ 2 / 288) * lo.toReal ^ 2 +
              (5 / 4 : ℝ) * (1 - (1 + lo.toReal) * c2.toReal - c2.toReal * lo.toReal ^ 2 / 2) := by
            field_simp [hlo_pos.ne']
        _ ≤ c4.toReal * lo.toReal ^ 2 := hc4_r0
    linarith
  have hrt_le : Real.sqrt ((1 - Real.exp (-a)) * J) ≤ c5.toReal := by
    have hprod_le : (1 - Real.exp (-a)) * J ≤ (1 - c2.toReal) * c4.toReal :=
      mul_le_mul (by linarith) hJ_le hJ0 (by linarith)
    have hc5_sq := (Q.le_iff _ _).mp hc5_def
    simp only [Q.toReal_mul, Q.toReal_sub, Q.toReal_pow, Q.toReal_ofInt, Int.cast_one] at hc5_sq
    exact Real.sqrt_le_iff.mpr ⟨hc5_nn, hprod_le.trans hc5_sq⟩
  have hcov_b : 0 ≤ Real.exp (-a) * (1 - u) + Real.sqrt ((1 - Real.exp (-a)) * J) * u ∧
      Real.exp (-a) * (1 - u) + Real.sqrt ((1 - Real.exp (-a)) * J) * u ≤
        c3.toReal + (c5.toReal - c3.toReal) * u := by
    refine ⟨add_nonneg (mul_nonneg hp0_pos.le (by linarith)) (mul_nonneg (Real.sqrt_nonneg _) hu0),
      ?_⟩
    have h1 := mul_le_mul_of_nonneg_right hp0_hi (by linarith : 0 ≤ 1 - u)
    have h2 := mul_le_mul_of_nonneg_right hrt_le hu0
    linarith
  let k1 : ℝ := (1000 / 482 : ℝ) ^ 2
  have hk1 : 0 ≤ k1 := by dsimp [k1]; positivity
  have hcov_sq : k1 * a * (Real.exp (-a) * (1 - u) + Real.sqrt ((1 - Real.exp (-a)) * J) * u) ^ 2 ≤
      k1 * hi.toReal * (c3.toReal + (c5.toReal - c3.toReal) * u) ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left ha2 hk1)
      (pow_le_pow_left₀ hcov_b.1 hcov_b.2 2) (sq_nonneg _) (mul_nonneg hk1 hhi_pos.le)
  have hvar1 : c2.toReal * (2 - c2.toReal) ≤ Real.exp (-a) * (2 - Real.exp (-a)) := by
    have hd : Real.exp (-a) * (2 - Real.exp (-a)) - c2.toReal * (2 - c2.toReal) =
        (Real.exp (-a) - c2.toReal) * (2 - Real.exp (-a) - c2.toReal) := by ring
    nlinarith [mul_nonneg (by linarith : 0 ≤ Real.exp (-a) - c2.toReal)
      (by linarith : 0 ≤ 2 - Real.exp (-a) - c2.toReal)]
  have hvar2 : (1 - c3.toReal) * (13 / 10 - c3.toReal) ≤
      (1 - Real.exp (-a)) * (13 / 10 - Real.exp (-a)) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hvar_lb : c2.toReal * (2 - c2.toReal) + (1 - c3.toReal) * (13 / 10 - c3.toReal) * u ^ 2 ≤
      Real.exp (-a) * (2 - Real.exp (-a)) +
        (1 - Real.exp (-a)) * (13 / 10 - Real.exp (-a)) * u ^ 2 :=
    add_le_add hvar1 (mul_le_mul_of_nonneg_right hvar2 (sq_nonneg u))
  let aq : ℝ :=
    (1 - c3.toReal) * (13 / 10 - c3.toReal) - k1 * hi.toReal * (c5.toReal - c3.toReal) ^ 2
  let bq : ℝ := -2 * k1 * hi.toReal * c3.toReal * (c5.toReal - c3.toReal)
  let cq : ℝ := c2.toReal * (2 - c2.toReal) - k1 * hi.toReal * c3.toReal ^ 2
  have haq_pos : 0 < aq := by
    have hq := Q.pos_of_lt haq
    rw [case1Aq_toReal] at hq; exact hq
  have hdisc_pos : 0 < 4 * aq * cq - bq ^ 2 := by
    have hq := (Q.lt_iff _ _).mp hdisc
    simp only [Q.toReal_pow, Q.toReal_mul, Q.toReal_ofInt, Int.cast_ofNat,
      case1Aq_toReal, case1Bq_toReal, case1Cq_toReal] at hq
    dsimp [aq, bq, cq, k1]; linarith
  have hquad_pos : 0 < aq * u ^ 2 + bq * u + cq := by
    have hid : 4 * aq * (aq * u ^ 2 + bq * u + cq) =
        (2 * aq * u + bq) ^ 2 + (4 * aq * cq - bq ^ 2) := by ring
    have h4 : 0 < 4 * aq * (aq * u ^ 2 + bq * u + cq) := by
      rw [hid]; exact add_pos_of_nonneg_of_pos (sq_nonneg _) hdisc_pos
    exact (mul_pos_iff_of_pos_left (by linarith : 0 < 4 * aq)).mp h4
  have hdiff_id : c2.toReal * (2 - c2.toReal) + (1 - c3.toReal) * (13 / 10 - c3.toReal) * u ^ 2 -
      k1 * hi.toReal * (c3.toReal + (c5.toReal - c3.toReal) * u) ^ 2 =
      aq * u ^ 2 + bq * u + cq := by
    dsimp [aq, bq, cq]; ring
  dsimp only [k1] at hcov_sq hdiff_id
  linarith

private abbrev Iv6Q := Q × Q × Q × Q × Q × Q

private def checkCase1Chain (cur hiEnd : Q) : List Iv6Q → Bool
  | [] => false
  | [iv] => Q.le iv.1 cur && Q.le hiEnd iv.2.1
  | iv :: rest => Q.le iv.1 cur && Q.le cur iv.2.1 && checkCase1Chain iv.2.1 hiEnd rest

private lemma mem_of_checkCase1Chain {cur hiEnd : Q}
    {xs : List Iv6Q} (hc : checkCase1Chain cur hiEnd xs = true)
    {a : ℝ} (ha1 : cur.toReal ≤ a) (ha2 : a ≤ hiEnd.toReal) :
    ∃ iv ∈ xs, iv.1.toReal ≤ a ∧ a ≤ iv.2.1.toReal := by
  induction xs generalizing cur with
  | nil => simp [checkCase1Chain] at hc
  | cons iv rest ih =>
    cases rest with
    | nil =>
      simp only [checkCase1Chain, Bool.and_eq_true] at hc
      exact ⟨iv, List.mem_singleton.mpr rfl,
        le_trans ((Q.le_iff _ _).mp hc.1) ha1, le_trans ha2 ((Q.le_iff _ _).mp hc.2)⟩
    | cons iv2 rest2 =>
      change (Q.le iv.1 cur && Q.le cur iv.2.1 &&
        checkCase1Chain iv.2.1 hiEnd (iv2 :: rest2)) = true at hc
      rw [Bool.and_eq_true, Bool.and_eq_true] at hc
      rcases le_or_gt a iv.2.1.toReal with hle | hgt
      · exact ⟨iv, List.mem_cons_self, le_trans ((Q.le_iff _ _).mp hc.1.1) ha1, hle⟩
      · obtain ⟨jw, hjw_mem, hjw1, hjw2⟩ := ih hc.2 hgt.le
        exact ⟨jw, List.mem_cons_of_mem iv hjw_mem, hjw1, hjw2⟩

private def case1Ivs1a : List Iv6Q := [
  (qmk 5 4, qmk 51 40, qmk 27943 100000, qmk 28651 100000, qmk 14373 100000, qmk 16091 50000),
  (qmk 51 40, qmk 13 10, qmk 27253 100000, qmk 3493 12500, qmk 7157 50000, qmk 3227 10000),
  (qmk 13 10, qmk 27 20, qmk 6481 25000, qmk 13627 50000, qmk 1627 10000, qmk 34717 100000),
  (qmk 27 20, qmk 7 5, qmk 24659 100000, qmk 1037 4000, qmk 16019 100000, qmk 34741 100000),
  (qmk 7 5, qmk 29 20, qmk 23457 100000, qmk 1233 5000, qmk 493 3125, qmk 139 400),
  (qmk 29 20, qmk 3 2, qmk 22313 100000, qmk 11729 50000, qmk 1943 12500, qmk 34751 100000),
  (qmk 3 2, qmk 31 20, qmk 2653 12500, qmk 11157 50000, qmk 383 2500, qmk 1737 5000),
  (qmk 31 20, qmk 63 40, qmk 207 1000, qmk 849 4000, qmk 2727 20000, qmk 32883 100000),
  (qmk 63 40, qmk 8 5, qmk 20189 100000, qmk 20701 100000, qmk 13569 100000, qmk 32909 100000)]

private def case1Ivs1b : List Iv6Q := [
  (qmk 8 5, qmk 13 8, qmk 19691 100000, qmk 2019 10000, qmk 13501 100000, qmk 1029 3125),
  (qmk 13 8, qmk 33 20, qmk 4801 25000, qmk 4923 25000, qmk 2687 20000, qmk 32947 100000),
  (qmk 33 20, qmk 67 40, qmk 1873 10000, qmk 3841 20000, qmk 6683 50000, qmk 32959 100000),
  (qmk 67 40, qmk 17 10, qmk 4567 25000, qmk 18731 100000, qmk 831 6250, qmk 16483 50000),
  (qmk 17 10, qmk 69 40, qmk 17817 100000, qmk 18269 100000, qmk 6613 50000, qmk 32969 100000),
  (qmk 69 40, qmk 7 4, qmk 17377 100000, qmk 8909 50000, qmk 2631 20000, qmk 32969 100000),
  (qmk 7 4, qmk 71 40, qmk 4237 25000, qmk 8689 50000, qmk 13083 100000, qmk 8241 25000),
  (qmk 71 40, qmk 9 5, qmk 16529 100000, qmk 16949 100000, qmk 3253 25000, qmk 32957 100000),
  (qmk 9 5, qmk 73 40, qmk 16121 100000, qmk 1653 10000, qmk 12939 100000, qmk 6589 20000)]

private def case1Ivs1c : List Iv6Q := [
  (qmk 73 40, qmk 37 20, qmk 15723 100000, qmk 8061 50000, qmk 2573 20000, qmk 1029 3125),
  (qmk 37 20, qmk 15 8, qmk 3067 20000, qmk 3931 25000, qmk 1279 10000, qmk 32907 100000),
  (qmk 15 8, qmk 19 10, qmk 3739 25000, qmk 1917 12500, qmk 3179 25000, qmk 6577 20000),
  (qmk 19 10, qmk 77 40, qmk 14587 100000, qmk 14957 100000, qmk 79 625, qmk 16429 50000),
  (qmk 77 40, qmk 39 20, qmk 14227 100000, qmk 3647 25000, qmk 12563 100000, qmk 32827 100000),
  (qmk 39 20, qmk 79 40, qmk 3469 25000, qmk 3557 25000, qmk 6243 50000, qmk 32793 100000),
  (qmk 79 40, Q.ofInt 2, qmk 13533 100000, qmk 13877 100000, qmk 1241 10000, qmk 16379 50000),
  (Q.ofInt 2, qmk 81 40, qmk 13199 100000, qmk 6767 50000, qmk 3083 25000, qmk 16359 50000),
  (qmk 81 40, qmk 41 20, qmk 12873 100000, qmk 33 250, qmk 6127 50000, qmk 1307 4000)]

private def case1Ivs1d : List Iv6Q := [
  (qmk 41 20, qmk 83 40, qmk 2511 20000, qmk 6437 50000, qmk 761 6250, qmk 32631 100000),
  (qmk 83 40, qmk 21 10, qmk 2449 20000, qmk 3139 25000, qmk 12097 100000, qmk 16291 50000),
  (qmk 21 10, qmk 17 8, qmk 11943 100000, qmk 6123 50000, qmk 6009 50000, qmk 8133 25000),
  (qmk 17 8, qmk 43 20, qmk 364 3125, qmk 1493 12500, qmk 11939 100000, qmk 32479 100000),
  (qmk 43 20, qmk 87 40, qmk 71 625, qmk 11649 100000, qmk 593 5000, qmk 4053 12500),
  (qmk 87 40, qmk 11 5, qmk 277 2500, qmk 11361 100000, qmk 5889 50000, qmk 32363 100000),
  (qmk 11 5, qmk 89 40, qmk 5403 50000, qmk 11081 100000, qmk 117 1000, qmk 6461 20000),
  (qmk 89 40, qmk 9 4, qmk 10539 100000, qmk 10807 100000, qmk 11619 100000, qmk 32241 100000),
  (qmk 9 4, qmk 91 40, qmk 10279 100000, qmk 527 5000, qmk 5769 50000, qmk 1287 4000)]

private def case1Ivs1e : List Iv6Q := [
  (qmk 91 40, qmk 23 10, qmk 401 4000, qmk 257 2500, qmk 5729 50000, qmk 32109 100000),
  (qmk 23 10, qmk 93 40, qmk 4889 50000, qmk 5013 50000, qmk 711 6250, qmk 32037 100000),
  (qmk 93 40, qmk 47 20, qmk 298 3125, qmk 9779 100000, qmk 11297 100000, qmk 31969 100000),
  (qmk 47 20, qmk 19 8, qmk 9301 100000, qmk 9537 100000, qmk 5607 50000, qmk 7973 25000),
  (qmk 19 8, qmk 12 5, qmk 9071 100000, qmk 4651 50000, qmk 5567 50000, qmk 31819 100000),
  (qmk 12 5, qmk 97 40, qmk 8847 100000, qmk 567 6250, qmk 11053 100000, qmk 15871 50000),
  (qmk 97 40, qmk 49 20, qmk 8629 100000, qmk 553 6250, qmk 10971 100000, qmk 15831 50000),
  (qmk 49 20, qmk 99 40, qmk 263 3125, qmk 863 10000, qmk 1089 10000, qmk 31581 100000),
  (qmk 99 40, qmk 5 2, qmk 513 6250, qmk 8417 100000, qmk 1081 10000, qmk 31501 100000)]

private def case1Ivs2a : List Iv6Q := [
  (qmk 5 2, qmk 201 80, qmk 4053 50000, qmk 8209 100000, qmk 2607 25000, qmk 7739 25000),
  (qmk 201 80, qmk 101 40, qmk 1601 20000, qmk 8107 100000, qmk 1299 12500, qmk 773 2500),
  (qmk 101 40, qmk 203 80, qmk 3953 50000, qmk 4003 50000, qmk 10353 100000, qmk 15439 50000),
  (qmk 203 80, qmk 51 20, qmk 244 3125, qmk 7907 100000, qmk 2579 25000, qmk 771 2500),
  (qmk 51 20, qmk 41 16, qmk 7711 100000, qmk 7809 100000, qmk 5139 50000, qmk 30799 100000),
  (qmk 41 16, qmk 103 40, qmk 1523 20000, qmk 241 3125, qmk 5121 50000, qmk 30761 100000),
  (qmk 103 40, qmk 207 80, qmk 47 625, qmk 238 3125, qmk 2041 20000, qmk 30721 100000),
  (qmk 207 80, qmk 13 5, qmk 7427 100000, qmk 7521 100000, qmk 5083 50000, qmk 15339 50000),
  (qmk 13 5, qmk 209 80, qmk 1467 20000, qmk 1857 25000, qmk 633 6250, qmk 7659 25000)]

private def case1Ivs2b : List Iv6Q := [
  (qmk 209 80, qmk 21 8, qmk 7243 100000, qmk 917 12500, qmk 10093 100000, qmk 15299 50000),
  (qmk 21 8, qmk 211 80, qmk 7153 100000, qmk 1811 25000, qmk 2011 20000, qmk 6111 20000),
  (qmk 211 80, qmk 53 20, qmk 1413 20000, qmk 3577 50000, qmk 313 3125, qmk 3051 10000),
  (qmk 53 20, qmk 213 80, qmk 6977 100000, qmk 3533 50000, qmk 499 5000, qmk 3047 10000),
  (qmk 213 80, qmk 107 40, qmk 689 10000, qmk 3489 50000, qmk 9943 100000, qmk 30427 100000),
  (qmk 107 40, qmk 43 16, qmk 1361 20000, qmk 6891 100000, qmk 619 6250, qmk 30381 100000),
  (qmk 43 16, qmk 27 10, qmk 42 625, qmk 3403 50000, qmk 9869 100000, qmk 15171 50000),
  (qmk 27 10, qmk 217 80, qmk 6637 100000, qmk 6721 100000, qmk 983 10000, qmk 6059 20000),
  (qmk 217 80, qmk 109 40, qmk 3277 50000, qmk 3319 50000, qmk 4897 50000, qmk 30253 100000)]

private def case1Ivs2c : List Iv6Q := [
  (qmk 109 40, qmk 219 80, qmk 6473 100000, qmk 1311 20000, qmk 1951 20000, qmk 15103 50000),
  (qmk 219 80, qmk 11 4, qmk 799 12500, qmk 3237 50000, qmk 243 2500, qmk 6033 20000),
  (qmk 11 4, qmk 221 80, qmk 6313 100000, qmk 6393 100000, qmk 9681 100000, qmk 30117 100000),
  (qmk 221 80, qmk 111 40, qmk 3117 50000, qmk 3157 50000, qmk 4823 50000, qmk 1203 4000),
  (qmk 111 40, qmk 223 80, qmk 6157 100000, qmk 1247 20000, qmk 9607 100000, qmk 15013 50000),
  (qmk 223 80, qmk 14 5, qmk 6081 100000, qmk 3079 50000, qmk 957 10000, qmk 29981 100000),
  (qmk 14 5, qmk 45 16, qmk 1201 20000, qmk 3041 50000, qmk 1907 20000, qmk 14969 50000),
  (qmk 45 16, qmk 113 40, qmk 593 10000, qmk 3003 50000, qmk 4749 50000, qmk 7473 25000),
  (qmk 113 40, qmk 227 80, qmk 5857 100000, qmk 5931 100000, qmk 9459 100000, qmk 14921 50000)]

private def case1Ivs2d : List Iv6Q := [
  (qmk 227 80, qmk 57 20, qmk 723 12500, qmk 2929 50000, qmk 589 6250, qmk 14899 50000),
  (qmk 57 20, qmk 229 80, qmk 357 6250, qmk 1157 20000, qmk 9387 100000, qmk 29751 100000),
  (qmk 229 80, qmk 23 8, qmk 5641 100000, qmk 5713 100000, qmk 187 2000, qmk 29703 100000),
  (qmk 23 8, qmk 231 80, qmk 5571 100000, qmk 2821 50000, qmk 9313 100000, qmk 5931 20000),
  (qmk 231 80, qmk 29 10, qmk 2751 50000, qmk 1393 25000, qmk 2319 25000, qmk 29607 100000),
  (qmk 29 10, qmk 233 80, qmk 5433 100000, qmk 5503 100000, qmk 4621 50000, qmk 7391 25000),
  (qmk 233 80, qmk 117 40, qmk 2683 50000, qmk 2717 50000, qmk 9203 100000, qmk 3689 12500),
  (qmk 117 40, qmk 47 16, qmk 5299 100000, qmk 5367 100000, qmk 573 6250, qmk 14733 50000),
  (qmk 47 16, qmk 59 20, qmk 5233 100000, qmk 53 1000, qmk 2283 25000, qmk 14709 50000)]

private def case1Ivs2e : List Iv6Q := [
  (qmk 59 20, qmk 237 80, qmk 323 6250, qmk 2617 50000, qmk 1819 20000, qmk 29369 100000),
  (qmk 237 80, qmk 119 40, qmk 319 6250, qmk 5169 100000, qmk 9059 100000, qmk 29321 100000),
  (qmk 119 40, qmk 239 80, qmk 5041 100000, qmk 1021 20000, qmk 4511 50000, qmk 2927 10000),
  (qmk 239 80, Q.ofInt 3, qmk 2489 50000, qmk 2521 50000, qmk 8987 100000, qmk 29223 100000),
  (Q.ofInt 3, qmk 241 80, qmk 1229 25000, qmk 4979 100000, qmk 8951 100000, qmk 14587 50000),
  (qmk 241 80, qmk 243 80, qmk 959 20000, qmk 4917 100000, qmk 2279 25000, qmk 1473 5000),
  (qmk 243 80, qmk 49 16, qmk 4677 100000, qmk 1199 25000, qmk 9041 100000, qmk 29357 100000),
  (qmk 49 16, qmk 247 80, qmk 4561 100000, qmk 2339 50000, qmk 1121 12500, qmk 3657 12500),
  (qmk 247 80, qmk 249 80, qmk 139 3125, qmk 2281 50000, qmk 8893 100000, qmk 29151 100000)]

private def case1Ivs3a : List Iv6Q := [
  (qmk 249 80, qmk 251 80, qmk 4339 100000, qmk 4449 100000, qmk 8817 100000, qmk 29043 100000),
  (qmk 251 80, qmk 253 80, qmk 4231 100000, qmk 217 5000, qmk 8747 100000, qmk 28943 100000),
  (qmk 253 80, qmk 51 16, qmk 4127 100000, qmk 529 12500, qmk 8671 100000, qmk 28833 100000),
  (qmk 51 16, qmk 257 80, qmk 161 4000, qmk 129 3125, qmk 8599 100000, qmk 3591 12500),
  (qmk 257 80, qmk 259 80, qmk 1963 50000, qmk 2013 50000, qmk 4263 50000, qmk 28621 100000),
  (qmk 259 80, qmk 261 80, qmk 3829 100000, qmk 3927 100000, qmk 1691 20000, qmk 7129 25000),
  (qmk 261 80, qmk 263 80, qmk 1867 50000, qmk 383 10000, qmk 262 3125, qmk 2841 10000),
  (qmk 263 80, qmk 53 16, qmk 1821 50000, qmk 747 20000, qmk 1039 12500, qmk 28301 100000),
  (qmk 53 16, qmk 267 80, qmk 111 3125, qmk 3643 100000, qmk 4121 50000, qmk 5639 20000)]

private def case1Ivs3b : List Iv6Q := [
  (qmk 267 80, qmk 269 80, qmk 433 12500, qmk 3553 100000, qmk 8173 100000, qmk 28089 100000),
  (qmk 269 80, qmk 271 80, qmk 3379 100000, qmk 693 20000, qmk 8101 100000, qmk 13989 50000),
  (qmk 271 80, qmk 273 80, qmk 659 20000, qmk 169 5000, qmk 1607 20000, qmk 6969 25000),
  (qmk 273 80, qmk 55 16, qmk 1607 50000, qmk 103 3125, qmk 1991 25000, qmk 6941 25000),
  (qmk 55 16, qmk 277 80, qmk 627 20000, qmk 643 20000, qmk 987 12500, qmk 3457 12500),
  (qmk 277 80, qmk 279 80, qmk 3057 100000, qmk 98 3125, qmk 783 10000, qmk 861 3125),
  (qmk 279 80, qmk 281 80, qmk 1491 50000, qmk 1529 50000, qmk 7761 100000, qmk 27441 100000),
  (qmk 281 80, qmk 283 80, qmk 727 25000, qmk 2983 100000, qmk 481 6250, qmk 3417 12500),
  (qmk 283 80, qmk 57 16, qmk 709 25000, qmk 2909 100000, qmk 763 10000, qmk 6807 25000)]

private def case1Ivs3c : List Iv6Q := [
  (qmk 57 16, qmk 287 80, qmk 1383 50000, qmk 2837 100000, qmk 1891 25000, qmk 339 1250),
  (qmk 287 80, qmk 289 80, qmk 1349 50000, qmk 2767 100000, qmk 3749 50000, qmk 27011 100000),
  (qmk 289 80, qmk 291 80, qmk 2631 100000, qmk 2699 100000, qmk 1487 20000, qmk 26907 100000),
  (qmk 291 80, qmk 59 16, qmk 2503 100000, qmk 329 12500, qmk 7623 100000, qmk 27263 100000),
  (qmk 59 16, qmk 299 80, qmk 2381 100000, qmk 313 12500, qmk 234 3125, qmk 27037 100000),
  (qmk 299 80, qmk 303 80, qmk 453 20000, qmk 1191 50000, qmk 1471 20000, qmk 6703 25000),
  (qmk 303 80, qmk 307 80, qmk 1077 50000, qmk 1133 50000, qmk 289 4000, qmk 26589 100000),
  (qmk 307 80, qmk 311 80, qmk 2049 100000, qmk 431 20000, qmk 1419 20000, qmk 26363 100000),
  (qmk 311 80, qmk 63 16, qmk 1949 100000, qmk 41 2000, qmk 6969 100000, qmk 26141 100000)]

private def case1Ivs3d : List Iv6Q := [
  (qmk 63 16, qmk 319 80, qmk 927 50000, qmk 39 2000, qmk 1369 20000, qmk 162 625),
  (qmk 319 80, qmk 323 80, qmk 441 25000, qmk 371 20000, qmk 3361 50000, qmk 12849 50000),
  (qmk 323 80, qmk 327 80, qmk 839 50000, qmk 353 20000, qmk 6603 100000, qmk 637 2500),
  (qmk 327 80, qmk 331 80, qmk 399 25000, qmk 1679 100000, qmk 3243 50000, qmk 1579 6250),
  (qmk 331 80, qmk 67 16, qmk 759 50000, qmk 1597 100000, qmk 6371 100000, qmk 25049 100000),
  (qmk 67 16, qmk 343 80, qmk 1373 100000, qmk 1519 100000, qmk 6597 100000, qmk 6377 25000),
  (qmk 343 80, qmk 351 80, qmk 1243 100000, qmk 687 50000, qmk 6351 100000, qmk 5009 20000),
  (qmk 351 80, qmk 359 80, qmk 281 25000, qmk 311 25000, qmk 6123 100000, qmk 12303 50000),
  (qmk 359 80, qmk 367 80, qmk 1017 100000, qmk 9 800, qmk 2949 50000, qmk 12081 50000)]

private def case1Ivs3e : List Iv6Q := [
  (qmk 367 80, qmk 75 16, qmk 23 2500, qmk 509 50000, qmk 1137 20000, qmk 11867 50000),
  (qmk 75 16, qmk 383 80, qmk 833 100000, qmk 921 100000, qmk 5477 100000, qmk 11653 50000),
  (qmk 383 80, qmk 399 80, qmk 341 50000, qmk 417 50000, qmk 1427 25000, qmk 2381 10000),
  (qmk 399 80, qmk 83 16, qmk 279 50000, qmk 683 100000, qmk 2643 50000, qmk 1433 6250),
  (qmk 83 16, qmk 439 80, qmk 413 100000, qmk 559 100000, qmk 2601 50000, qmk 22761 100000),
  (qmk 439 80, qmk 471 80, qmk 277 100000, qmk 207 50000, qmk 607 12500, qmk 11003 50000),
  (qmk 471 80, qmk 511 80, qmk 21 12500, qmk 139 50000, qmk 2159 50000, qmk 20763 100000),
  (qmk 511 80, Q.ofInt 7, qmk 91 100000, qmk 169 100000, qmk 461 12500, qmk 4799 25000)]

private def case1Ivs1 : List Iv6Q :=
  case1Ivs1a ++ case1Ivs1b ++ case1Ivs1c ++ case1Ivs1d ++ case1Ivs1e

private def case1Ivs2 : List Iv6Q :=
  case1Ivs2a ++ case1Ivs2b ++ case1Ivs2c ++ case1Ivs2d ++ case1Ivs2e

private def case1Ivs3 : List Iv6Q :=
  case1Ivs3a ++ case1Ivs3b ++ case1Ivs3c ++ case1Ivs3d ++ case1Ivs3e

private def case1Intervals : List Iv6Q := case1Ivs1 ++ case1Ivs2 ++ case1Ivs3

private lemma case1Intervals_ok : case1Intervals.all checkCase1Iv = true := by
  have ha1 : case1Ivs1a.all checkCase1Iv = true := by decide
  have hb1 : case1Ivs1b.all checkCase1Iv = true := by decide
  have hc1 : case1Ivs1c.all checkCase1Iv = true := by decide
  have hd1 : case1Ivs1d.all checkCase1Iv = true := by decide
  have he1 : case1Ivs1e.all checkCase1Iv = true := by decide
  have ha2 : case1Ivs2a.all checkCase1Iv = true := by decide
  have hb2 : case1Ivs2b.all checkCase1Iv = true := by decide
  have hc2 : case1Ivs2c.all checkCase1Iv = true := by decide
  have hd2 : case1Ivs2d.all checkCase1Iv = true := by decide
  have he2 : case1Ivs2e.all checkCase1Iv = true := by decide
  have ha3 : case1Ivs3a.all checkCase1Iv = true := by decide
  have hb3 : case1Ivs3b.all checkCase1Iv = true := by decide
  have hc3 : case1Ivs3c.all checkCase1Iv = true := by decide
  have hd3 : case1Ivs3d.all checkCase1Iv = true := by decide
  have he3 : case1Ivs3e.all checkCase1Iv = true := by decide
  simp [case1Intervals, case1Ivs1, case1Ivs2, case1Ivs3, List.all_append,
    ha1, hb1, hc1, hd1, he1, ha2, hb2, hc2, hd2, he2, ha3, hb3, hc3, hd3, he3]

private lemma case1Intervals_chain :
    checkCase1Chain (qmk 5 4) (Q.ofInt 7) case1Intervals = true := by
  decide

/-- Certified interval inequality on `[5 / 4, 7]` for the Case I (`β' = -1`) Cauchy–Schwarz
ratio. -/
theorem lomaxCaseI_interval_bound {a J u : ℝ} (ha1 : (5 / 4 : ℝ) ≤ a) (ha2 : a ≤ 7)
    (hJ0 : 0 ≤ J)
    (hJ : J ≤ (Real.exp (-a) * a) / 24 + (Real.exp (-a) * a ^ 2) / 288 +
      (5 / 4) * ((1 - (1 + a) * Real.exp (-a)) / a ^ 2 - Real.exp (-a) / 2))
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1000 / 482 : ℝ) ^ 2 * a *
        (Real.exp (-a) * (1 - u) + Real.sqrt ((1 - Real.exp (-a)) * J) * u) ^ 2 <
      Real.exp (-a) * (2 - Real.exp (-a)) + (1 - Real.exp (-a)) * (13 / 10 - Real.exp (-a)) *
        u ^ 2 := by
  obtain ⟨iv, hiv_mem, ha_lo, ha_hi⟩ :=
    mem_of_checkCase1Chain case1Intervals_chain
      (by simp only [qmk, Q.toReal]; norm_num; exact ha1)
      (by simp only [Q.toReal_ofInt, Int.cast_ofNat]; exact ha2)
  have hiv_ok : checkCase1Iv iv = true := List.all_eq_true.mp case1Intervals_ok iv hiv_mem
  exact case1_of_checkCase1Iv hiv_ok ha_lo ha_hi hJ0 hJ hu0 hu1

end Papers.arxiv_2511_14741
