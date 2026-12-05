module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07250.LocationBounds
public import Papers.arxiv_2510_07250.LocationHermite
public import Papers.arxiv_2510_07250.OptimalKernel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2510_07250.FaaDiBruno

/-!
# Location-Model Tail Integrals and Signed-Deficiency Decay (`arXiv:2510.07250`)

Supporting numerical, improper-integral, Hermite-series summability, and signed-deficiency decay
bounds (`ineq_numerical_nongaussian`, `integral_Ioi_exp_neg_inv_nat_rpow_le`,
`hermite_series_locationTarget_prop`, `aux_pf_thm1_part1_a`) for Section 2.2 of
`arXiv:2510.07250`.

## Source correspondence

- `proofs/proof-thm-1.tex` (`\label{ineq:numerical-nongaussian}`,
  `\label{lemma:aux-pf-thm1-part1}`(a))

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2510_07250

/-! ### Super-polynomial numerical inequality and improper tail-integral bound -/

/-- Super-polynomial growth bound (`ineq:numerical-nongaussian`): for `2 ≤ b` and `exp b ≤ x`,
`x ^ b ≤ exp x`. -/
theorem ineq_numerical_nongaussian {b : ℕ} (hb : 2 ≤ b) {x : ℝ}
    (hx : Real.exp (b : ℝ) ≤ x) : x ^ b ≤ Real.exp x := by
  have hx_pos : 0 < x := (Real.exp_pos _).trans_le hx
  have heb_pos : 0 < Real.exp (b : ℝ) := Real.exp_pos _
  have hb_real : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb2_exp : (b : ℝ) ^ 2 ≤ Real.exp (b : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg b) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_succ, Nat.cast_mul]
      at hsum
    nlinarith [sq_nonneg ((b : ℝ) - 2)]
  have hlog : Real.log x ≤ (b : ℝ) - 1 + x / Real.exp (b : ℝ) := by
    have hdiv_pos : 0 < x / Real.exp (b : ℝ) := div_pos hx_pos heb_pos
    have hl := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div hx_pos.ne' heb_pos.ne', Real.log_exp] at hl
    linarith
  have hmul_log : (b : ℝ) * Real.log x ≤ x := by
    have h1 : (b : ℝ) * ((b : ℝ) - 1) ≤ (b : ℝ) * ((b : ℝ) - 1) * (x / Real.exp (b : ℝ)) :=
      le_mul_of_one_le_right (by nlinarith) ((one_le_div heb_pos).mpr hx)
    have h2 : (b : ℝ) ^ 2 / Real.exp (b : ℝ) ≤ 1 := (div_le_one heb_pos).mpr hb2_exp
    calc (b : ℝ) * Real.log x
        ≤ (b : ℝ) * ((b : ℝ) - 1 + x / Real.exp (b : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg b)
      _ = (b : ℝ) * ((b : ℝ) - 1) + (b : ℝ) * (x / Real.exp (b : ℝ)) := by ring
      _ ≤ (b : ℝ) * ((b : ℝ) - 1) * (x / Real.exp (b : ℝ)) +
            (b : ℝ) * (x / Real.exp (b : ℝ)) := by linarith
      _ = ((b : ℝ) ^ 2 / Real.exp (b : ℝ)) * x := by ring
      _ ≤ 1 * x := mul_le_mul_of_nonneg_right h2 hx_pos.le
      _ = x := one_mul x
  calc x ^ b = (Real.exp (Real.log x)) ^ b := by rw [Real.exp_log hx_pos]
    _ = Real.exp ((b : ℝ) * Real.log x) := (Real.exp_nat_mul (Real.log x) b).symm
    _ ≤ Real.exp x := Real.exp_le_exp.mpr hmul_log

/-- Explicit descending-factorial antiderivative tail bound for `t ↦ exp (-e⁻¹ * t ^ (1/b))`
on `Ioi a` when `1 ≤ b` and `(e * b) ^ b ≤ a`. -/
theorem integral_Ioi_exp_neg_inv_nat_rpow_le {b : ℕ} (hb : 1 ≤ b) {a : ℝ}
    (ha : (Real.exp 1 * (b : ℝ)) ^ b ≤ a) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(Real.exp 1)⁻¹ * t ^ ((b : ℝ)⁻¹))) (Ioi a) volume ∧
    ∫ t in Ioi a, Real.exp (-(Real.exp 1)⁻¹ * t ^ ((b : ℝ)⁻¹)) ≤
      (b : ℝ) ^ 2 * Real.exp 1 * a * Real.exp (-(Real.exp 1)⁻¹ * a ^ ((b : ℝ)⁻¹)) := by
  let c : ℝ := (Real.exp 1)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.exp_pos 1)
  have hc_inv : c⁻¹ = Real.exp 1 := inv_inv _
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have ha_ge1 : 1 ≤ a := le_trans (one_le_pow₀ (by
    have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    exact one_le_mul_of_one_le_of_one_le he1 hb1)) ha
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha_ge1
  let f : ℝ → ℝ := fun t ↦ Real.exp (-c * t ^ ((b : ℝ)⁻¹))
  let S : ℝ → ℝ := fun t ↦ ∑ j ∈ Finset.range b,
    (Nat.descFactorial (b - 1) j : ℝ) * c⁻¹ ^ (j + 1) * t ^ (((b - 1 - j : ℕ) : ℝ) / (b : ℝ))
  let G : ℝ → ℝ := fun t ↦ -(b : ℝ) * S t * f t
  have hderiv : ∀ t ∈ Ici a, HasDerivAt G (f t) t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht
    have hS : HasDerivAt S (∑ j ∈ Finset.range b, (Nat.descFactorial (b - 1) j : ℝ) *
        c⁻¹ ^ (j + 1) * ((((b - 1 - j : ℕ) : ℝ) / (b : ℝ)) *
          t ^ (((b - 1 - j : ℕ) : ℝ) / (b : ℝ) - 1))) t := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      exact ((Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).const_mul _).congr_deriv rfl
    have hf : HasDerivAt f (f t * (-c * ((b : ℝ)⁻¹ * t ^ ((b : ℝ)⁻¹ - 1)))) t :=
      ((Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).const_mul (-c)).exp
    refine ((hS.const_mul (-(b : ℝ))).mul hf).congr_deriv ?_
    have hrg : Finset.range b = Finset.range ((b - 1) + 1) := by rw [Nat.sub_add_cancel hb]
    have hsplit1 : c * S t * t ^ ((b : ℝ)⁻¹ - 1) = 1 + ∑ j ∈ Finset.range (b - 1),
        (Nat.descFactorial (b - 1) (j + 1) : ℝ) * c⁻¹ ^ (j + 1) *
          t ^ (-((j + 1 : ℕ) : ℝ) / (b : ℝ)) := by
      dsimp [S]
      rw [Finset.mul_sum, Finset.sum_mul, hrg, Finset.sum_range_succ']
      simp only [Nat.descFactorial_zero, Nat.cast_one, one_mul, zero_add, pow_one, Nat.sub_zero]
      have hterm0 : c * (c⁻¹ * t ^ (((b - 1 : ℕ) : ℝ) / (b : ℝ))) *
          t ^ ((b : ℝ)⁻¹ - 1) = 1 := by
        rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul, ← Real.rpow_add ht_pos,
          Nat.cast_sub hb]
        simp only [Nat.cast_one]
        rw [show ((b : ℝ) - 1) / (b : ℝ) + ((b : ℝ)⁻¹ - 1) = 0 by field_simp [hb_pos.ne']; ring,
          Real.rpow_zero]
      rw [hterm0, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < b - 1 := Finset.mem_range.mp hj
      rw [pow_succ' c⁻¹ (j + 1),
        show c * ((Nat.descFactorial (b - 1) (j + 1) : ℝ) * (c⁻¹ * c⁻¹ ^ (j + 1)) *
            t ^ (((b - 1 - (j + 1) : ℕ) : ℝ) / (b : ℝ))) * t ^ ((b : ℝ)⁻¹ - 1) =
          (Nat.descFactorial (b - 1) (j + 1) : ℝ) * ((c * c⁻¹) * c⁻¹ ^ (j + 1)) *
            (t ^ (((b - 1 - (j + 1) : ℕ) : ℝ) / (b : ℝ)) * t ^ ((b : ℝ)⁻¹ - 1)) by ring,
        mul_inv_cancel₀ hc_pos.ne', one_mul, ← Real.rpow_add ht_pos,
        Nat.cast_sub (by omega : j + 1 ≤ b - 1), Nat.cast_sub hb]
      congr 2; push_cast; field_simp [hb_pos.ne']; ring
    have hsplit2 : (b : ℝ) * (∑ j ∈ Finset.range b, (Nat.descFactorial (b - 1) j : ℝ) *
        c⁻¹ ^ (j + 1) * ((((b - 1 - j : ℕ) : ℝ) / (b : ℝ)) *
          t ^ (((b - 1 - j : ℕ) : ℝ) / (b : ℝ) - 1))) =
        ∑ j ∈ Finset.range (b - 1), (Nat.descFactorial (b - 1) (j + 1) : ℝ) * c⁻¹ ^ (j + 1) *
          t ^ (-((j + 1 : ℕ) : ℝ) / (b : ℝ)) := by
      rw [hrg, Finset.sum_range_succ, mul_add, Finset.mul_sum]
      have hlast : (b : ℝ) * ((Nat.descFactorial (b - 1) (b - 1) : ℝ) * c⁻¹ ^ ((b - 1) + 1) *
          ((((b - 1 - (b - 1) : ℕ) : ℝ) / (b : ℝ)) *
            t ^ (((b - 1 - (b - 1) : ℕ) : ℝ) / (b : ℝ) - 1))) = 0 := by simp
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < b - 1 := Finset.mem_range.mp hj
      have hdesc : (b - 1 - j) * Nat.descFactorial (b - 1) j = Nat.descFactorial (b - 1) (j + 1) :=
        (Nat.descFactorial_succ (b - 1) j).symm
      have hdesc_r : ((b - 1 - j : ℕ) : ℝ) * (Nat.descFactorial (b - 1) j : ℝ) =
          (Nat.descFactorial (b - 1) (j + 1) : ℝ) := by exact_mod_cast hdesc
      rw [show (b : ℝ) * ((Nat.descFactorial (b - 1) j : ℝ) * c⁻¹ ^ (j + 1) *
          ((((b - 1 - j : ℕ) : ℝ) / (b : ℝ)) * t ^ (((b - 1 - j : ℕ) : ℝ) / (b : ℝ) - 1))) =
          (((b - 1 - j : ℕ) : ℝ) * (Nat.descFactorial (b - 1) j : ℝ)) * ((b : ℝ) / (b : ℝ)) *
            c⁻¹ ^ (j + 1) * t ^ (((b - 1 - j : ℕ) : ℝ) / (b : ℝ) - 1) by ring,
        hdesc_r, div_self hb_pos.ne', mul_one,
        Nat.cast_sub (by omega : j ≤ b - 1), Nat.cast_sub hb]
      congr 2; push_cast; field_simp [hb_pos.ne']; ring
    have hmain : c * S t * t ^ ((b : ℝ)⁻¹ - 1) - (b : ℝ) * (∑ j ∈ Finset.range b,
        (Nat.descFactorial (b - 1) j : ℝ) * c⁻¹ ^ (j + 1) *
          ((((b - 1 - j : ℕ) : ℝ) / (b : ℝ)) * t ^ (((b - 1 - j : ℕ) : ℝ) / (b : ℝ) - 1))) =
        1 := by linarith [hsplit1, hsplit2]
    calc -(b : ℝ) * (∑ j ∈ Finset.range b, (Nat.descFactorial (b - 1) j : ℝ) * c⁻¹ ^ (j + 1) *
            ((((b - 1 - j : ℕ) : ℝ) / (b : ℝ)) * t ^ (((b - 1 - j : ℕ) : ℝ) / (b : ℝ) - 1))) *
          f t + -(b : ℝ) * S t * (f t * (-c * ((b : ℝ)⁻¹ * t ^ ((b : ℝ)⁻¹ - 1))))
        = ((b : ℝ) * (b : ℝ)⁻¹ * (c * S t * t ^ ((b : ℝ)⁻¹ - 1)) -
            (b : ℝ) * (∑ j ∈ Finset.range b, (Nat.descFactorial (b - 1) j : ℝ) * c⁻¹ ^ (j + 1) *
              ((((b - 1 - j : ℕ) : ℝ) / (b : ℝ)) *
                t ^ (((b - 1 - j : ℕ) : ℝ) / (b : ℝ) - 1)))) * f t := by ring
      _ = (c * S t * t ^ ((b : ℝ)⁻¹ - 1) - (b : ℝ) * (∑ j ∈ Finset.range b,
            (Nat.descFactorial (b - 1) j : ℝ) * c⁻¹ ^ (j + 1) *
              ((((b - 1 - j : ℕ) : ℝ) / (b : ℝ)) *
                t ^ (((b - 1 - j : ℕ) : ℝ) / (b : ℝ) - 1)))) * f t := by
          rw [mul_inv_cancel₀ hb_pos.ne', one_mul]
      _ = f t := by rw [hmain, one_mul]
  have hG_top : Tendsto G atTop (𝓝 0) := by
    have ht_pow : Tendsto (fun t : ℝ ↦ c * t ^ ((b : ℝ)⁻¹)) atTop atTop :=
      (tendsto_rpow_atTop (inv_pos.mpr hb_pos)).const_mul_atTop hc_pos
    have hterm_top : ∀ j ∈ Finset.range b, Tendsto (fun t : ℝ ↦ (Nat.descFactorial (b - 1) j : ℝ) *
        c⁻¹ ^ (j + 1) * t ^ (((b - 1 - j : ℕ) : ℝ) / (b : ℝ)) * f t) atTop (𝓝 0) := fun j _ ↦ by
      have hu := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (b - 1 - j)).comp ht_pow
      have hlim := hu.const_mul ((Nat.descFactorial (b - 1) j : ℝ) * c⁻¹ ^ (j + 1) *
        c⁻¹ ^ (b - 1 - j))
      rw [mul_zero] at hlim
      refine hlim.congr' ((eventually_gt_atTop 0).mono fun t ht ↦ ?_)
      dsimp only [Function.comp_apply, f]
      have hp : (c * t ^ ((b : ℝ)⁻¹)) ^ (b - 1 - j) =
          c ^ (b - 1 - j) * t ^ (((b - 1 - j : ℕ) : ℝ) / (b : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast (t ^ ((b : ℝ)⁻¹)) (b - 1 - j),
          ← Real.rpow_mul ht.le, mul_comm (b : ℝ)⁻¹, ← div_eq_mul_inv]
      rw [hp, show (Nat.descFactorial (b - 1) j : ℝ) * c⁻¹ ^ (j + 1) * c⁻¹ ^ (b - 1 - j) *
          (c ^ (b - 1 - j) * t ^ (((b - 1 - j : ℕ) : ℝ) / (b : ℝ)) *
            Real.exp (-(c * t ^ ((b : ℝ)⁻¹)))) =
          (Nat.descFactorial (b - 1) j : ℝ) * c⁻¹ ^ (j + 1) *
            (c⁻¹ ^ (b - 1 - j) * c ^ (b - 1 - j)) * t ^ (((b - 1 - j : ℕ) : ℝ) / (b : ℝ)) *
            Real.exp (-c * t ^ ((b : ℝ)⁻¹)) by rw [neg_mul]; ring,
        ← mul_pow, inv_mul_cancel₀ hc_pos.ne', one_pow, mul_one]
    have hsum_top : Tendsto (fun t : ℝ ↦ S t * f t) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ ∑ j ∈ Finset.range b, (Nat.descFactorial (b - 1) j : ℝ) *
          c⁻¹ ^ (j + 1) * t ^ (((b - 1 - j : ℕ) : ℝ) / (b : ℝ)) * f t) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum (Finset.range b) hterm_top
      exact h0.congr fun t ↦ by dsimp [S]; rw [Finset.sum_mul]
    have hmul_top := hsum_top.const_mul (-(b : ℝ))
    rw [mul_zero] at hmul_top
    exact hmul_top.congr fun t ↦ by dsimp [G]; ring
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv (fun _ _ ↦ (Real.exp_pos _).le) hG_top
  have heq := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun _ _ ↦ (Real.exp_pos _).le) hG_top
  refine ⟨hint, heq.symm ▸ ?_⟩
  rw [zero_sub]; dsimp [G, S]
  rw [show -(-(b : ℝ) * (∑ j ∈ Finset.range b, (Nat.descFactorial (b - 1) j : ℝ) *
        c⁻¹ ^ (j + 1) * a ^ (((b - 1 - j : ℕ) : ℝ) / (b : ℝ))) * f a) =
      (b : ℝ) * (∑ j ∈ Finset.range b, (Nat.descFactorial (b - 1) j : ℝ) * c⁻¹ ^ (j + 1) *
        a ^ (((b - 1 - j : ℕ) : ℝ) / (b : ℝ))) * f a by ring]
  have hrpow_lb : Real.exp 1 * (b : ℝ) ≤ a ^ ((b : ℝ)⁻¹) := by
    have hpow := Real.rpow_le_rpow (by positivity) ha (inv_nonneg.mpr hb_pos.le)
    rwa [Real.pow_rpow_inv_natCast (by positivity) (by omega : b ≠ 0)] at hpow
  have hrpow_pos : 0 < a ^ ((b : ℝ)⁻¹) := Real.rpow_pos_of_pos ha_pos _
  have hterm_le : ∀ j ∈ Finset.range b, (Nat.descFactorial (b - 1) j : ℝ) * c⁻¹ ^ (j + 1) *
      a ^ (((b - 1 - j : ℕ) : ℝ) / (b : ℝ)) ≤ a / (b : ℝ) := fun j hj ↦ by
    have hjb : j < b := Finset.mem_range.mp hj
    have hdesc_le : (Nat.descFactorial (b - 1) j : ℝ) ≤ (b : ℝ) ^ j := by
      exact_mod_cast (Nat.descFactorial_le_pow (b - 1) j).trans
        (Nat.pow_le_pow_left (Nat.sub_le b 1) j)
    have hcj : ((b : ℝ) * c⁻¹) ^ j ≤ (a ^ ((b : ℝ)⁻¹)) ^ j :=
      pow_le_pow_left₀ (by positivity) (by rw [hc_inv, mul_comm]; exact hrpow_lb) j
    have harpow : (a ^ ((b : ℝ)⁻¹)) ^ j * a ^ (((b - 1 - j : ℕ) : ℝ) / (b : ℝ)) =
        a * (a ^ ((b : ℝ)⁻¹))⁻¹ := by
      rw [← Real.rpow_natCast (a ^ ((b : ℝ)⁻¹)) j, ← Real.rpow_mul ha_pos.le,
        ← Real.rpow_add ha_pos, Nat.cast_sub (by omega : j ≤ b - 1), Nat.cast_sub hb]
      simp only [Nat.cast_one]
      rw [show (b : ℝ)⁻¹ * (j : ℝ) + ((b : ℝ) - 1 - (j : ℝ)) / (b : ℝ) =
          1 + -((b : ℝ)⁻¹) by field_simp [hb_pos.ne']; ring,
        Real.rpow_add ha_pos, Real.rpow_one, Real.rpow_neg ha_pos.le]
    have hinv_le : (a ^ ((b : ℝ)⁻¹))⁻¹ ≤ (Real.exp 1 * (b : ℝ))⁻¹ :=
      (inv_le_inv₀ hrpow_pos (by positivity)).mpr hrpow_lb
    calc (Nat.descFactorial (b - 1) j : ℝ) * c⁻¹ ^ (j + 1) *
          a ^ (((b - 1 - j : ℕ) : ℝ) / (b : ℝ))
        = c⁻¹ * (((Nat.descFactorial (b - 1) j : ℝ) * c⁻¹ ^ j) *
            a ^ (((b - 1 - j : ℕ) : ℝ) / (b : ℝ))) := by rw [pow_succ']; ring
      _ ≤ Real.exp 1 * ((b : ℝ) ^ j * c⁻¹ ^ j *
            a ^ (((b - 1 - j : ℕ) : ℝ) / (b : ℝ))) := by rw [hc_inv]; gcongr
      _ = Real.exp 1 * (((b : ℝ) * c⁻¹) ^ j * a ^ (((b - 1 - j : ℕ) : ℝ) / (b : ℝ))) := by
          rw [mul_pow]
      _ ≤ Real.exp 1 * ((a ^ ((b : ℝ)⁻¹)) ^ j * a ^ (((b - 1 - j : ℕ) : ℝ) / (b : ℝ))) := by
          gcongr
      _ = Real.exp 1 * (a * (a ^ ((b : ℝ)⁻¹))⁻¹) := by rw [harpow]
      _ ≤ Real.exp 1 * (a * (Real.exp 1 * (b : ℝ))⁻¹) := by gcongr
      _ = a / (b : ℝ) := by field_simp [(Real.exp_pos 1).ne', hb_pos.ne']
  have hsum_le : ∑ j ∈ Finset.range b, (Nat.descFactorial (b - 1) j : ℝ) * c⁻¹ ^ (j + 1) *
      a ^ (((b - 1 - j : ℕ) : ℝ) / (b : ℝ)) ≤ a :=
    (Finset.sum_le_sum hterm_le).trans (by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hb_pos.ne'])
  have h1_le : (b : ℝ) * a ≤ (b : ℝ) ^ 2 * Real.exp 1 * a := by
    have hbe : (1 : ℝ) ≤ (b : ℝ) * Real.exp 1 :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hb)
        (by linarith [Real.add_one_le_exp (1 : ℝ)])
    calc (b : ℝ) * a = ((b : ℝ) * a) * 1 := (mul_one _).symm
      _ ≤ ((b : ℝ) * a) * ((b : ℝ) * Real.exp 1) := mul_le_mul_of_nonneg_left hbe (by positivity)
      _ = (b : ℝ) ^ 2 * Real.exp 1 * a := by ring
  calc (b : ℝ) * (∑ j ∈ Finset.range b, _) * f a
      ≤ (b : ℝ) * a * f a := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum_le hb_pos.le) (Real.exp_pos _).le
    _ ≤ ((b : ℝ) ^ 2 * Real.exp 1 * a) * f a :=
        mul_le_mul_of_nonneg_right h1_le (Real.exp_pos _).le

/-! ### Hermite series summability and signed-deficiency bound -/

private lemma tsum_integrable_and_integral_eq {a : ℕ → ℝ → ℝ} (hm : ∀ k, Measurable (a k))
    (hnn : ∀ k y, 0 ≤ a k y) (hint : ∀ k, Integrable (a k) volume)
    (hsum : Summable fun k ↦ ∫ y : ℝ, a k y) :
    (∀ᵐ y : ℝ, Summable fun k ↦ a k y) ∧
    Integrable (fun y : ℝ ↦ ∑' k : ℕ, a k y) volume ∧
    ∫ y : ℝ, ∑' k : ℕ, a k y = ∑' k : ℕ, ∫ y : ℝ, a k y := by
  have h_lint : ∫⁻ y : ℝ, ∑' k : ℕ, ENNReal.ofReal (a k y) =
      ENNReal.ofReal (∑' k : ℕ, ∫ y : ℝ, a k y) := by
    rw [lintegral_tsum fun k ↦ (hm k).ennreal_ofReal.aemeasurable,
      ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg (hnn k)) hsum]
    exact tsum_congr fun k ↦ (ofReal_integral_eq_lintegral_ofReal (hint k)
      (ae_of_all _ (hnn k))).symm
  have hm_tsum : Measurable fun y : ℝ ↦ ∑' k : ℕ, ENNReal.ofReal (a k y) := by
    simp_rw [tsum_eq_iSup_sum]
    exact .iSup fun s ↦ s.measurable_fun_sum fun i _ ↦ (hm i).ennreal_ofReal
  have hae_top : ∀ᵐ y : ℝ, (∑' k : ℕ, ENNReal.ofReal (a k y)) ≠ ⊤ :=
    ae_lt_top hm_tsum (h_lint ▸ ENNReal.ofReal_lt_top).ne |>.mono fun _ h ↦ h.ne
  have hae_sum : ∀ᵐ y : ℝ, Summable fun k : ℕ ↦ a k y := hae_top.mono fun y hy ↦ by
    simpa only [ENNReal.toReal_ofReal (hnn _ y)] using ENNReal.summable_toReal hy
  have h_aem : AEStronglyMeasurable (fun y : ℝ ↦ ∑' k : ℕ, a k y) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ (Finset.measurable_sum (Finset.range N) fun k _ ↦ hm k).aestronglyMeasurable)
      (hae_sum.mono fun y hy ↦ hy.hasSum.tendsto_sum_nat)
  have h_fin : HasFiniteIntegral (fun y : ℝ ↦ ∑' k : ℕ, a k y) volume := by
    have h_en : ∀ y : ℝ, ‖∑' k : ℕ, a k y‖ₑ ≤ ∑' k : ℕ, ENNReal.ofReal (a k y) := fun y ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (tsum_nonneg (hnn · y))]
      by_cases htop : (∑' k : ℕ, ENNReal.ofReal (a k y)) = ⊤
      · exact htop ▸ le_top
      · have hs : Summable fun k : ℕ ↦ a k y := by
          simpa only [ENNReal.toReal_ofReal (hnn _ y)] using ENNReal.summable_toReal htop
        exact (ENNReal.ofReal_tsum_of_nonneg (hnn · y) hs).le
    exact (lintegral_mono h_en).trans_lt (h_lint ▸ ENNReal.ofReal_lt_top)
  refine ⟨hae_sum, ⟨h_aem, h_fin⟩, ?_⟩
  exact (integral_tsum_of_summable_integral_norm hint (hsum.congr fun k ↦
    (integral_congr_ae (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn k y)])).symm)).symm

private lemma nat_factorial_le_pow : ∀ r : ℕ, (r ! : ℝ) ≤ (r : ℝ) ^ r
  | 0 => by norm_num
  | r + 1 => by
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    refine mul_le_mul_of_nonneg_left ((nat_factorial_le_pow r).trans ?_) (by positivity)
    exact pow_le_pow_left₀ (Nat.cast_nonneg r) (by exact_mod_cast Nat.le_succ r) r

/-- Almost-everywhere summability, integrability, and sharp `constCB` tail bound for the Hermite
projection remainder series of `locationTargetDensity ψ τ`. -/
theorem hermite_series_locationTarget_prop {ψ : ℝ → ℝ} {cPsi : ℕ} {cTildePsi σ τ : ℝ}
    (hLog : LogDensityAssumptions ψ cPsi cTildePsi) (hσ : 0 < σ) (hτ : 0 < τ)
    (hτ_ge : 4 * Real.sqrt 2 * Real.exp 1 * σ * cTildePsi ≤ τ)
    {N : ℕ} (hN_ge : constCB cPsi ≤ 2 * (N : ℝ) + 1) (θ : ℝ) :
    let a : ℕ → ℝ → ℝ := fun k y ↦ |∫ x : ℝ,
      locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * x) *
        normHermite (2 * (N + 1 + k)) x * Real.exp (-x ^ 2)|
    (∀ᵐ y : ℝ, Summable fun k : ℕ ↦ a k y) ∧
    Integrable (fun y : ℝ ↦ ∑' k : ℕ, a k y) volume ∧
    (1 / 2 : ℝ) * ∫ y : ℝ, ∑' k : ℕ, a k y ≤
      constCB cPsi *
        Real.exp (-(2 * Real.exp 1)⁻¹ * (2 * (N : ℝ) + 1) ^ ((2 * (1 + (cPsi : ℝ)))⁻¹)) := by
  intro a
  let b : ℕ := 2 * (1 + cPsi)
  have hb2 : 2 ≤ b := by omega
  have hb1 : 1 ≤ b := by omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  let M : ℕ := max cPsi 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM_le : (M : ℝ) ≤ 1 + (cPsi : ℝ) := by exact_mod_cast (by omega : max cPsi 1 ≤ 1 + cPsi)
  have hterm : ∀ k : ℕ, Integrable (a k) volume ∧ ∫ y : ℝ, a k y ≤
      4 * Real.exp (1 + (cPsi : ℝ)) *
        Real.exp (-(Real.exp 1)⁻¹ * ((2 * (N + 1 + k) : ℕ) : ℝ) ^ ((b : ℝ)⁻¹)) := fun k ↦ by
    let n : ℕ := 2 * (N + 1 + k)
    have hn : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    let r : ℕ := Nat.floor ((n : ℝ) ^ ((b : ℝ)⁻¹) / (Real.exp 1 * (M : ℝ)))
    obtain ⟨hint_n, hbd_n⟩ := hermite_proj_locationTarget_le hLog hσ hτ hτ_ge θ hn r
    refine ⟨hint_n, hbd_n.trans ?_⟩
    have hfac_exp : (r ! : ℝ) * ((cPsi * r)! : ℝ) / (Real.sqrt n) ^ r ≤
        Real.exp (1 + (cPsi : ℝ)) * Real.exp (-(Real.exp 1)⁻¹ * (n : ℝ) ^ ((b : ℝ)⁻¹)) := by
      rcases eq_or_ne r 0 with hr0 | hr_ne
      · rw [hr0, Nat.factorial_zero, Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
          pow_zero, div_one, ← Real.exp_add]
        have hlt : (n : ℝ) ^ ((b : ℝ)⁻¹) / (Real.exp 1 * (M : ℝ)) < 1 := by
          simpa [r, hr0] using
            Nat.lt_floor_add_one ((n : ℝ) ^ ((b : ℝ)⁻¹) / (Real.exp 1 * (M : ℝ)))
        have h1 : (Real.exp 1)⁻¹ * (n : ℝ) ^ ((b : ℝ)⁻¹) < (M : ℝ) := by
          rw [div_lt_one (by positivity)] at hlt
          rw [← div_eq_inv_mul, div_lt_iff₀ (Real.exp_pos 1)]; linarith
        exact Real.one_le_exp (by linarith)
      · have hsqrt_n : Real.sqrt (n : ℝ) = ((n : ℝ) ^ ((b : ℝ)⁻¹)) ^ (1 + cPsi) := by
          refine (Real.sqrt_eq_iff_eq_sq hn_pos.le (by positivity)).mpr ?_
          rw [← pow_mul, show (1 + cPsi) * 2 = b by dsimp [b]; omega]
          exact (Real.rpow_inv_natCast_pow hn_pos.le (by omega)).symm
        have hfac1 : (r ! : ℝ) ≤ ((M : ℝ) * (r : ℝ)) ^ r :=
          (nat_factorial_le_pow r).trans (pow_le_pow_left₀ (Nat.cast_nonneg r)
            (le_mul_of_one_le_left (Nat.cast_nonneg r) (by exact_mod_cast hM1)) r)
        have hfac2 : ((cPsi * r)! : ℝ) ≤ ((M : ℝ) * (r : ℝ)) ^ (cPsi * r) := by
          refine (nat_factorial_le_pow (cPsi * r)).trans (pow_le_pow_left₀ (by positivity) ?_ _)
          exact_mod_cast Nat.mul_le_mul_right r (le_max_left cPsi 1)
        have hnum : (r ! : ℝ) * ((cPsi * r)! : ℝ) ≤ ((M : ℝ) * (r : ℝ)) ^ ((1 + cPsi) * r) := by
          rw [show (1 + cPsi) * r = r + cPsi * r by ring, pow_add]
          exact mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
        have hden : (Real.sqrt n) ^ r = ((n : ℝ) ^ ((b : ℝ)⁻¹)) ^ ((1 + cPsi) * r) := by
          rw [hsqrt_n, ← pow_mul]
        have hrat : (M : ℝ) * (r : ℝ) / (n : ℝ) ^ ((b : ℝ)⁻¹) ≤ Real.exp (-1) := by
          have hfl : (r : ℝ) ≤ (n : ℝ) ^ ((b : ℝ)⁻¹) / (Real.exp 1 * (M : ℝ)) :=
            Nat.floor_le (by positivity)
          rw [Real.exp_neg, div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
          calc (M : ℝ) * (r : ℝ)
              ≤ (M : ℝ) * ((n : ℝ) ^ ((b : ℝ)⁻¹) / (Real.exp 1 * (M : ℝ))) :=
                mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg M)
            _ = (Real.exp 1)⁻¹ * (n : ℝ) ^ ((b : ℝ)⁻¹) := by
                have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
                field_simp [hM0]
        have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ ((b : ℝ)⁻¹) / (Real.exp 1 * (M : ℝ)))
        have hr_lb : (n : ℝ) ^ ((b : ℝ)⁻¹) / (Real.exp 1 * (M : ℝ)) - 1 < (r : ℝ) := by
          change _ < (r : ℝ) + 1 at hlt; linarith
        have hexp_arg : -(((1 + (cPsi : ℝ)) * (r : ℝ))) ≤
            (1 + (cPsi : ℝ)) + -(Real.exp 1)⁻¹ * (n : ℝ) ^ ((b : ℝ)⁻¹) := by
          have h1 : (1 + (cPsi : ℝ)) *
              ((n : ℝ) ^ ((b : ℝ)⁻¹) / (Real.exp 1 * (M : ℝ)) - 1) ≤
              (1 + (cPsi : ℝ)) * (r : ℝ) :=
            mul_le_mul_of_nonneg_left hr_lb.le (by positivity)
          have h2 : (Real.exp 1)⁻¹ * (n : ℝ) ^ ((b : ℝ)⁻¹) ≤
              ((1 + (cPsi : ℝ)) / (M : ℝ)) * ((Real.exp 1)⁻¹ * (n : ℝ) ^ ((b : ℝ)⁻¹)) :=
            le_mul_of_one_le_left (by positivity) ((one_le_div (by exact_mod_cast hM1)).mpr hM_le)
          have h3 : (1 + (cPsi : ℝ)) * ((n : ℝ) ^ ((b : ℝ)⁻¹) / (Real.exp 1 * (M : ℝ)) - 1) =
              ((1 + (cPsi : ℝ)) / (M : ℝ)) * ((Real.exp 1)⁻¹ * (n : ℝ) ^ ((b : ℝ)⁻¹)) -
                (1 + (cPsi : ℝ)) := by
            have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
            field_simp [hM0, (Real.exp_pos 1).ne']
          linarith
        calc (r ! : ℝ) * ((cPsi * r)! : ℝ) / (Real.sqrt n) ^ r
            = (r ! : ℝ) * ((cPsi * r)! : ℝ) /
                ((n : ℝ) ^ ((b : ℝ)⁻¹)) ^ ((1 + cPsi) * r) := by rw [hden]
          _ ≤ ((M : ℝ) * (r : ℝ)) ^ ((1 + cPsi) * r) /
                ((n : ℝ) ^ ((b : ℝ)⁻¹)) ^ ((1 + cPsi) * r) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = ((M : ℝ) * (r : ℝ) / (n : ℝ) ^ ((b : ℝ)⁻¹)) ^ ((1 + cPsi) * r) := (div_pow _ _ _).symm
          _ ≤ (Real.exp (-1)) ^ ((1 + cPsi) * r) := pow_le_pow_left₀ (by positivity) hrat _
          _ = Real.exp (-((1 + (cPsi : ℝ)) * (r : ℝ))) := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          _ ≤ Real.exp ((1 + (cPsi : ℝ)) + -(Real.exp 1)⁻¹ * (n : ℝ) ^ ((b : ℝ)⁻¹)) :=
              Real.exp_le_exp.mpr hexp_arg
          _ = Real.exp (1 + (cPsi : ℝ)) * Real.exp (-(Real.exp 1)⁻¹ * (n : ℝ) ^ ((b : ℝ)⁻¹)) :=
              Real.exp_add _ _
    calc 4 * (r ! : ℝ) * ((cPsi * r)! : ℝ) / (Real.sqrt n) ^ r
        = 4 * ((r ! : ℝ) * ((cPsi * r)! : ℝ) / (Real.sqrt n) ^ r) := by ring
      _ ≤ 4 * (Real.exp (1 + (cPsi : ℝ)) *
            Real.exp (-(Real.exp 1)⁻¹ * (n : ℝ) ^ ((b : ℝ)⁻¹))) :=
          mul_le_mul_of_nonneg_left hfac_exp (by norm_num)
      _ = 4 * Real.exp (1 + (cPsi : ℝ)) *
            Real.exp (-(Real.exp 1)⁻¹ * ((2 * (N + 1 + k) : ℕ) : ℝ) ^ ((b : ℝ)⁻¹)) := by
          dsimp [n]; rw [neg_mul]; ring
  let a0 : ℝ := 2 * (N : ℝ) + 1
  have ha0_ge : (Real.exp 1 * (b : ℝ)) ^ b ≤ a0 := by
    have hmul : (Real.exp 1 * (b : ℝ)) ^ b =
        (2 * Real.exp 1 * (1 + (cPsi : ℝ))) ^ (2 * (1 + cPsi)) := by
      dsimp [b]; congr 1; push_cast; ring
    rw [hmul]
    exact (two_mul_exp_mul_pow_le_constCB cPsi).trans hN_ge
  obtain ⟨hIoi_int, hIoi_bd⟩ := integral_Ioi_exp_neg_inv_nat_rpow_le hb1 ha0_ge
  let g_tail : ℝ → ℝ := fun t ↦ Real.exp (-(Real.exp 1)⁻¹ * t ^ ((b : ℝ)⁻¹))
  have hfin_sum : ∀ M0 : ℕ, ∑ k ∈ Finset.range M0, g_tail ((2 * (N + 1 + k) : ℕ) : ℝ) ≤
      ∫ t in Ioi a0, g_tail t := fun M0 ↦ by
    let I : ℕ → Set ℝ := fun k ↦ Ioc (a0 + 2 * (k : ℝ)) (a0 + 1 + 2 * (k : ℝ))
    have hI_meas : ∀ k ∈ Finset.range M0, MeasurableSet (I k) := fun _ _ ↦ measurableSet_Ioc
    have hI_disj : (Finset.range M0 : Set ℕ).PairwiseDisjoint I := fun i _ j _ hij ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · refine Set.Ioc_disjoint_Ioc_of_le ?_
        have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
        linarith
      · refine (Set.Ioc_disjoint_Ioc_of_le ?_).symm
        have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hlt
        linarith
    have hI_sub : (⋃ k ∈ Finset.range M0, I k) ⊆ Ioi a0 :=
      Set.iUnion₂_subset fun k _ t ht ↦
        lt_of_le_of_lt (by linarith [show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity]) ht.1
    have hI_int : ∀ k ∈ Finset.range M0, IntegrableOn g_tail (I k) volume := fun k _ ↦
      hIoi_int.mono_set fun t ht ↦
        lt_of_le_of_lt (by linarith [show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity]) ht.1
    have hstep_k : ∀ k ∈ Finset.range M0,
        g_tail ((2 * (N + 1 + k) : ℕ) : ℝ) ≤ ∫ t in I k, g_tail t :=
      fun k hk ↦ by
        have hvol : ∫ _ in I k, g_tail ((2 * (N + 1 + k) : ℕ) : ℝ) =
            g_tail ((2 * (N + 1 + k) : ℕ) : ℝ) := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
            show a0 + 1 + 2 * (k : ℝ) - (a0 + 2 * (k : ℝ)) = 1 by ring,
            ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
        rw [← hvol]
        refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (hI_int k hk) measurableSet_Ioc fun t ht ↦ ?_
        have htle : t ≤ ((2 * (N + 1 + k) : ℕ) : ℝ) := by
          have := ht.2; dsimp [a0] at this; push_cast; linarith
        have ht0 : 0 ≤ t := (lt_of_le_of_lt (by dsimp [a0]; positivity) ht.1).le
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
          (Real.rpow_le_rpow ht0 htle (by positivity)) (by simp [(Real.exp_pos 1).le]))
    calc ∑ k ∈ Finset.range M0, g_tail ((2 * (N + 1 + k) : ℕ) : ℝ)
        ≤ ∑ k ∈ Finset.range M0, ∫ t in I k, g_tail t := Finset.sum_le_sum hstep_k
      _ = ∫ t in ⋃ k ∈ Finset.range M0, I k, g_tail t :=
          (integral_biUnion_finset (Finset.range M0) hI_meas hI_disj hI_int).symm
      _ ≤ ∫ t in Ioi a0, g_tail t :=
          setIntegral_mono_set hIoi_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
            (Filter.Eventually.of_forall hI_sub)
  have hsum_g : Summable fun k : ℕ ↦ g_tail ((2 * (N + 1 + k) : ℕ) : ℝ) :=
    summable_of_sum_range_le (fun _ ↦ (Real.exp_pos _).le) hfin_sum
  have htsum_g : ∑' k : ℕ, g_tail ((2 * (N + 1 + k) : ℕ) : ℝ) ≤ ∫ t in Ioi a0, g_tail t :=
    Real.tsum_le_of_sum_range_le (fun _ ↦ (Real.exp_pos _).le) hfin_sum
  have hsum_a : Summable fun k : ℕ ↦ ∫ y : ℝ, a k y :=
    (hsum_g.mul_left (4 * Real.exp (1 + (cPsi : ℝ)))).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun k ↦ (hterm k).2
  have hm_a : ∀ k : ℕ, Measurable (a k) := fun k ↦ by
    have hm_prod : Measurable (Function.uncurry fun y x : ℝ ↦
        locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * x) *
          normHermite (2 * (N + 1 + k)) x * Real.exp (-x ^ 2)) := by
      have hm1 : Measurable (Function.uncurry fun y x : ℝ ↦
          locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * x)) :=
        (measurable_uncurry_locationTargetDensity hLog.smooth.continuous.measurable τ).comp
          (measurable_fst.prodMk (measurable_const.add (measurable_const.mul measurable_snd)))
      have hm2 : Continuous fun x : ℝ ↦ normHermite (2 * (N + 1 + k)) x := by
        simp_rw [funext (fun x ↦ show normHermite (2 * (N + 1 + k)) x =
          (Real.sqrt 2) ^ (2 * (N + 1 + k)) *
            Polynomial.aeval (x * Real.sqrt 2) (Polynomial.hermite (2 * (N + 1 + k))) /
            Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ (2 * (N + 1 + k)) *
              (((2 * (N + 1 + k))! : ℕ) : ℝ)) from rfl)]
        exact (continuous_const.mul ((Polynomial.hermite _).continuous_aeval.comp
          (continuous_id.mul continuous_const))).div_const _
      exact (hm1.mul (hm2.measurable.comp measurable_snd)).mul
        ((Real.continuous_exp.comp (continuous_id.pow 2).neg).measurable.comp measurable_snd)
    exact continuous_abs.measurable.comp hm_prod.stronglyMeasurable.integral_prod_right.measurable
  obtain ⟨hae_sum, hint_sum, heq_sum⟩ :=
    tsum_integrable_and_integral_eq hm_a (fun _ _ ↦ abs_nonneg _) (fun k ↦ (hterm k).1) hsum_a
  refine ⟨hae_sum, hint_sum, ?_⟩
  have hnum_ineq : a0 * Real.exp (-(2 * Real.exp 1)⁻¹ * a0 ^ ((b : ℝ)⁻¹)) ≤
      (2 * Real.exp 1) ^ (2 * (1 + cPsi)) := by
    let x0 : ℝ := (2 * Real.exp 1)⁻¹ * a0 ^ ((b : ℝ)⁻¹)
    have hx0_ge : Real.exp (b : ℝ) ≤ x0 := by
      have h1 : (2 * Real.exp 1) ^ b * Real.exp (b ^ 2 : ℝ) ≤ a0 := by
        have hsq : (b : ℝ) ^ 2 = 4 * (1 + (cPsi : ℝ)) ^ 2 := by dsimp [b]; push_cast; ring
        have h2b : 2 * (1 + cPsi) = b := rfl
        simpa only [hsq, h2b] using (two_mul_exp_pow_le_constCB cPsi).trans hN_ge
      have h2 := Real.rpow_le_rpow (by positivity) h1 (inv_nonneg.mpr hb_pos.le)
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
        Real.pow_rpow_inv_natCast (by positivity) (by omega : b ≠ 0),
        ← Real.exp_mul, show ((b : ℝ) ^ 2) * (b : ℝ)⁻¹ = (b : ℝ) by
          rw [sq, mul_assoc, mul_inv_cancel₀ hb_pos.ne', mul_one]] at h2
      dsimp [x0]; rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      linarith
    have hx_pow := ineq_numerical_nongaussian hb2 hx0_ge
    have hx_mul : ((2 * Real.exp 1)⁻¹) ^ b * a0 ≤ Real.exp x0 := by
      have ha0_pos : 0 < a0 := lt_of_lt_of_le (by positivity) ha0_ge
      rwa [show x0 ^ b = ((2 * Real.exp 1)⁻¹) ^ b * a0 by
        dsimp [x0]; rw [mul_pow, Real.rpow_inv_natCast_pow ha0_pos.le (by omega)]] at hx_pow
    rw [show -(2 * Real.exp 1)⁻¹ * a0 ^ ((b : ℝ)⁻¹) = -x0 by dsimp [x0]; ring]
    calc a0 * Real.exp (-x0)
        = ((2 * Real.exp 1) ^ b * ((2 * Real.exp 1)⁻¹) ^ b) * a0 * Real.exp (-x0) := by
          rw [← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, one_mul]
      _ = (2 * Real.exp 1) ^ b * (((2 * Real.exp 1)⁻¹) ^ b * a0) * Real.exp (-x0) := by ring
      _ ≤ (2 * Real.exp 1) ^ b * Real.exp x0 * Real.exp (-x0) := by gcongr
      _ = (2 * Real.exp 1) ^ (2 * (1 + cPsi)) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hexp_half : Real.exp (-(Real.exp 1)⁻¹ * a0 ^ ((b : ℝ)⁻¹)) =
      Real.exp (-(2 * Real.exp 1)⁻¹ * a0 ^ ((b : ℝ)⁻¹)) *
        Real.exp (-(2 * Real.exp 1)⁻¹ * a0 ^ ((b : ℝ)⁻¹)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpi_bd : (2 : ℝ) * (b : ℝ) ^ 2 * Real.exp (2 + (cPsi : ℝ)) ≤
      16 * Real.pi ^ 2 * Real.exp (4 * (1 + (cPsi : ℝ)) ^ 2) := by
    have h8 : (8 : ℝ) ≤ 16 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have h1c : (1 + (cPsi : ℝ)) ^ 2 ≤ Real.exp (2 * (1 + (cPsi : ℝ))) := by
      have hm : 1 + (cPsi : ℝ) ≤ Real.exp (1 + (cPsi : ℝ)) := by
        linarith [Real.add_one_le_exp (1 + (cPsi : ℝ))]
      simpa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (1 + (cPsi : ℝ)) = 2 * (1 + (cPsi : ℝ))
        by ring] using pow_le_pow_left₀ (by positivity) hm 2
    have hpoly : 2 * (1 + (cPsi : ℝ)) + (2 + (cPsi : ℝ)) ≤ 4 * (1 + (cPsi : ℝ)) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ cPsi by positivity]
    calc (2 : ℝ) * (b : ℝ) ^ 2 * Real.exp (2 + (cPsi : ℝ))
        = 8 * ((1 + (cPsi : ℝ)) ^ 2 * Real.exp (2 + (cPsi : ℝ))) := by
          dsimp [b]; push_cast; ring
      _ ≤ (16 * Real.pi ^ 2) * (Real.exp (2 * (1 + (cPsi : ℝ))) * Real.exp (2 + (cPsi : ℝ))) :=
          mul_le_mul h8 (mul_le_mul_of_nonneg_right h1c (Real.exp_pos _).le)
            (by positivity) (by positivity)
      _ ≤ 16 * Real.pi ^ 2 * Real.exp (4 * (1 + (cPsi : ℝ)) ^ 2) := by
          rw [← Real.exp_add]; gcongr
  have h2pow_le : (2 * Real.exp 1) ^ (2 * (1 + cPsi)) ≤ (2 * Real.exp 1) ^ (4 * (1 + cPsi)) :=
    pow_le_pow_right₀ (by linarith [Real.add_one_le_exp (1 : ℝ)] : 1 ≤ 2 * Real.exp 1)
      (by omega)
  calc (1 / 2 : ℝ) * ∫ y : ℝ, ∑' k : ℕ, a k y
      = (1 / 2 : ℝ) * ∑' k : ℕ, ∫ y : ℝ, a k y := by rw [heq_sum]
    _ ≤ (1 / 2 : ℝ) * ∑' k : ℕ,
          (4 * Real.exp (1 + (cPsi : ℝ)) * g_tail ((2 * (N + 1 + k) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hsum_a.tsum_le_tsum (fun k ↦ (hterm k).2)
          (hsum_g.mul_left _)) (by norm_num)
    _ = 2 * Real.exp (1 + (cPsi : ℝ)) * ∑' k : ℕ, g_tail ((2 * (N + 1 + k) : ℕ) : ℝ) := by
        rw [tsum_mul_left]; ring
    _ ≤ 2 * Real.exp (1 + (cPsi : ℝ)) * ∫ t in Ioi a0, g_tail t :=
        mul_le_mul_of_nonneg_left htsum_g (by positivity)
    _ ≤ 2 * Real.exp (1 + (cPsi : ℝ)) *
          ((b : ℝ) ^ 2 * Real.exp 1 * a0 * Real.exp (-(Real.exp 1)⁻¹ * a0 ^ ((b : ℝ)⁻¹))) :=
        mul_le_mul_of_nonneg_left hIoi_bd (by positivity)
    _ = (2 * (b : ℝ) ^ 2 * (Real.exp (1 + (cPsi : ℝ)) * Real.exp 1)) *
          (a0 * Real.exp (-(2 * Real.exp 1)⁻¹ * a0 ^ ((b : ℝ)⁻¹))) *
          Real.exp (-(2 * Real.exp 1)⁻¹ * a0 ^ ((b : ℝ)⁻¹)) := by
        rw [hexp_half]; ring
    _ = (2 * (b : ℝ) ^ 2 * Real.exp (2 + (cPsi : ℝ))) *
          (a0 * Real.exp (-(2 * Real.exp 1)⁻¹ * a0 ^ ((b : ℝ)⁻¹))) *
          Real.exp (-(2 * Real.exp 1)⁻¹ * a0 ^ ((b : ℝ)⁻¹)) := by
        rw [← Real.exp_add, show 1 + (cPsi : ℝ) + 1 = 2 + (cPsi : ℝ) by ring]
    _ ≤ (16 * Real.pi ^ 2 * Real.exp (4 * (1 + (cPsi : ℝ)) ^ 2)) *
          (2 * Real.exp 1) ^ (4 * (1 + cPsi)) *
          Real.exp (-(2 * Real.exp 1)⁻¹ * a0 ^ ((b : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hpi_bd (hnum_ineq.trans h2pow_le) (by positivity)
          (by positivity)) (Real.exp_pos _).le
    _ = constCB cPsi *
          Real.exp (-(2 * Real.exp 1)⁻¹ * (2 * (N : ℝ) + 1) ^ ((2 * (1 + (cPsi : ℝ)))⁻¹)) := by
        rw [constCB_eq]; dsimp [a0, b]; push_cast; ring

/-- Lemma `aux-pf-thm1-part1`(a): signed-deficiency decay for `locationTargetDensity ψ τ`. -/
theorem aux_pf_thm1_part1_a {ψ : ℝ → ℝ} {cPsi : ℕ} {cTildePsi σ τ : ℝ}
    (hLog : LogDensityAssumptions ψ cPsi cTildePsi) (hσ : 0 < σ) (hτ : 0 < τ)
    (hτ_ge : 4 * Real.sqrt 2 * Real.exp 1 * σ * cTildePsi ≤ τ)
    {N : ℕ} (hN_ge : constCB cPsi ≤ 2 * (N : ℝ) + 1) :
    signedDeficiency Set.univ σ (truncSignedKernel N σ (locationTargetDensity ψ τ))
        (locationTargetDensity ψ τ) ≤
      constCB cPsi *
        Real.exp (-(2 * Real.exp 1)⁻¹ * (2 * (N : ℝ) + 1) ^ ((2 * (1 + (cPsi : ℝ)))⁻¹)) := by
  have hreg := targetRegularity_locationTarget hLog hσ hτ
  have hv_meas := measurable_uncurry_locationTargetDensity hLog.smooth.continuous.measurable τ
  have hser := fun θ : ℝ ↦ hermite_series_locationTarget_prop hLog hσ hτ hτ_ge hN_ge θ
  let B : ℝ := constCB cPsi *
    Real.exp (-(2 * Real.exp 1)⁻¹ * (2 * (N : ℝ) + 1) ^ ((2 * (1 + (cPsi : ℝ)))⁻¹))
  have hB0 : 0 ≤ B := mul_nonneg (constCB_pos cPsi).le (Real.exp_pos _).le
  have hbdd : BddAbove ((fun θ : ℝ ↦ ∫ y : ℝ, ∑' k : ℕ, |∫ x : ℝ,
      locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * x) *
        normHermite (2 * (N + 1 + k)) x * Real.exp (-x ^ 2)|) '' Set.univ) :=
    ⟨2 * B, by rintro _ ⟨θ, _, rfl⟩; linarith [(hser θ).2.2]⟩
  have hsup_le : sSup ((fun θ : ℝ ↦ ∫ y : ℝ, ∑' k : ℕ, |∫ x : ℝ,
      locationTargetDensity ψ τ y (θ + Real.sqrt 2 * σ * x) *
        normHermite (2 * (N + 1 + k)) x * Real.exp (-x ^ 2)|) '' Set.univ) ≤ 2 * B :=
    Real.sSup_le (by rintro _ ⟨θ, _, rfl⟩; linarith [(hser θ).2.2]) (by positivity)
  refine (lemma_tv_deficiency_decompose hσ hreg hv_meas N (fun θ _ ↦ (hser θ).1)
    (fun θ _ ↦ (hser θ).2.1) hbdd).trans ?_
  exact (mul_le_mul_of_nonneg_left hsup_le (by norm_num)).trans_eq (by ring)

/-- Geometric series bound `∑ k ∈ Finset.Icc 1 N, (1 / 4 : ℝ) ^ k ≤ 1`. -/
theorem geom_Icc_four_le_one (N : ℕ) : ∑ k ∈ Finset.Icc 1 N, (1 / 4 : ℝ) ^ k ≤ 1 := by
  have hsub : Finset.Icc 1 N ⊆ (Finset.range (N + 1)).erase 0 := fun k hk ↦ Finset.mem_erase.mpr
    ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) hsub
    (fun _ _ _ ↦ pow_nonneg (by norm_num) _)
  rw [Finset.sum_erase_eq_sub (Finset.mem_range.mpr (Nat.succ_pos N)), pow_zero] at hle
  have hm := mul_geom_sum (1 / 4 : ℝ) (N + 1)
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (N + 1)]

end Papers.arxiv_2510_07250
