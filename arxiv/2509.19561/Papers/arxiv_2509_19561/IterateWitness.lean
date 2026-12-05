module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Choudhary, Jalal Fadili, Vyacheslav
   Kungurtsev, "Inexact and Stochastic Gradient Optimization Algorithms with Inertia and Hessian
   Driven Damping", arXiv:2509.19561v2, https://arxiv.org/abs/2509.19561. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19561.IterateConvergence

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Counterexample and Non-Vacuity Witness for LIL-Based Iterate Convergence (`thm:conv_it`)

Formalization of the step-lower-bound sharpness counterexample and non-degenerate stochastic
non-vacuity witness for Theorem `thm:conv_it` in `arXiv:2509.19561v2`
(`sec_conviterateslil.tex:70-99`) on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.«arxiv-2509.19561».counterexample_thm_conv_it_grad_sum_without_step_lower_bound`:
  sharpness counterexample for `thm:conv_it` (ii) (`sec_conviterateslil.tex:70-99`, line `81`),
  showing that `∑ s_k k^2 ‖∇f(y_k)‖^2 < ∞` can fail almost surely when `⨅ k, s_k = 0` despite
  all remaining hypotheses of `stoch_iterate_convergence` and `HasPopRiskGradSecondMoment`.
* `Papers.«arxiv-2509.19561».nontrivial_stoch_iterate_convergence_witness`:
  non-degenerate joint witness on `H = ℝ` with `f z = z^2 / 2 ≠ 0`, `x_0 = 1 ≠ 0`, nonzero
  Rademacher gradient noise (`0 < ∫ ‖M^x_1‖^2 ∂μ`, `∀ ω, 0 < condStd (ℱ 1) μ (M^x_1) ω`,
  `0 < √(∫ ‖∇F(0, ξ)‖^2 ∂μ₀)`), `s_k = 1 / 4`, `α = 4`, `η = 1 / 2`, and `N_k = (k + 3)^6`,
  proving every hypothesis and directly instantiating `stoch_iterate_convergence_const_step` to
  obtain all nine conclusions of `thm:conv_it`.
-/

public noncomputable section

namespace Papers.arxiv_2509_19561

open Asymptotics Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace

/-! ### Counterexample to `thm:conv_it` (ii) Without Positive Step-Size Lower Bound -/

section CounterexampleThmConvIt

private lemma summable_k_mul_sqrt_log_log_div_pow_six :
    Summable (fun k : ℕ ↦ (k : ℝ) *
      √(Real.log (Real.log (((k + 3) ^ 6 : ℕ) : ℝ)) / (((k + 3) ^ 6 : ℕ) : ℝ))) := by
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg _))
    (fun k ↦ ?_) (((summable_nat_add_iff 3).2 (Real.summable_nat_rpow_inv.2
      (by norm_num : (1 : ℝ) < 3 / 2))).mul_left √6)
  set m : ℝ := ((k + 3 : ℕ) : ℝ)
  have hm3 : (3 : ℝ) ≤ m := by simp only [m]; exact_mod_cast Nat.le_add_left 3 k
  have hm_pos : 0 < m := by linarith
  have hlog_pow : Real.log (m ^ 6) = 6 * Real.log m := by
    simpa only [Nat.cast_ofNat] using Real.log_pow m 6
  have hlog_pos : 0 < Real.log (m ^ 6) := by
    rw [hlog_pow, mul_pos_iff_of_pos_left (by norm_num), Real.log_pos_iff hm_pos.le]; linarith
  have hll_le : Real.log (Real.log (m ^ 6)) ≤ 6 * m :=
    (Real.log_le_sub_one_of_pos hlog_pos).trans
      (by linarith [Real.log_le_sub_one_of_pos hm_pos, hlog_pow])
  have hdiv_le : Real.log (Real.log (((k + 3) ^ 6 : ℕ) : ℝ)) / (((k + 3) ^ 6 : ℕ) : ℝ) ≤
      6 / m ^ 5 := by
    rw [show (((k + 3) ^ 6 : ℕ) : ℝ) = m ^ 6 by simp only [m, Nat.cast_pow],
      div_le_div_iff₀ (pow_pos hm_pos 6) (pow_pos hm_pos 5)]
    exact (mul_le_mul_of_nonneg_right hll_le (pow_nonneg hm_pos.le 5)).trans_eq (by ring)
  have hsqrt_le : √(Real.log (Real.log (((k + 3) ^ 6 : ℕ) : ℝ)) / (((k + 3) ^ 6 : ℕ) : ℝ)) ≤
      √6 * (m ^ (5 / 2 : ℝ))⁻¹ := by
    refine (Real.sqrt_le_sqrt hdiv_le).trans_eq ?_
    rw [Real.sqrt_div (by norm_num), div_eq_mul_inv]
    congr 2; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast m 5, ← Real.rpow_mul hm_pos.le]; norm_num
  refine (mul_le_mul (show (k : ℝ) ≤ m by simp only [m]; push_cast; linarith) hsqrt_le
    (Real.sqrt_nonneg _) hm_pos.le).trans_eq ?_
  have hrpow : m ^ (3 / 2 : ℝ) * m = m ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_add_one hm_pos.ne']; norm_num
  have hne5 : m ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
  have hne3 : m ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
  dsimp only [m]; field_simp [hne5, hne3]; linarith

private lemma condSqNorm_zero_le {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    (m : MeasurableSpace Ω') (μ' : Measure[mΩ'] Ω') (b : Ω' → ℝ) (N : ℕ) :
    condSqNorm m μ' (0 : Ω' → ℝ) ≤ᵐ[μ'] fun ω ↦ b ω ^ 2 / (N : ℝ) :=
  ae_of_all μ' fun _ ↦ by
    rw [condSqNorm_apply, show (fun ω' : Ω' ↦ ‖(0 : Ω' → ℝ) ω'‖ ^ 2) = 0 from
      funext fun _ ↦ by simp only [Pi.zero_apply, norm_zero, zero_pow two_ne_zero],
      condExp_zero, Pi.zero_apply, max_self]
    exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

private lemma real_halfSq_add_mul_hasGradientAt (z ξ : ℝ) :
    HasGradientAt (fun u : ℝ ↦ u ^ 2 / 2 + ξ * u) (z + ξ) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2 + ξ * u) (z + ξ) z :=
    (((hasDerivAt_pow 2 z).div_const 2).fun_add ((hasDerivAt_id z).const_mul ξ)).congr_deriv
      (by norm_num)
  have hclm : InnerProductSpace.toDual ℝ ℝ (z + ξ) =
      ContinuousLinearMap.toSpanSingleton ℝ (z + ξ) :=
    ContinuousLinearMap.ext fun w ↦ by
      simp [InnerProductSpace.toDual_apply_apply, RCLike.inner_apply]; ring
  rw [hclm]; exact hasDerivAt_iff_hasFDerivAt.1 hd

private lemma real_halfSq_add_mul_convexOn (ξ : ℝ) :
    ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2 / 2 + ξ * z) := by
  refine ⟨convex_univ, fun x _ z _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid : (a * x + b * z) ^ 2 / 2 + ξ * (a * x + b * z) =
      a * (x ^ 2 / 2 + ξ * x) + b * (z ^ 2 / 2 + ξ * z) - (a * b * (x - z) ^ 2) / 2 := by
    calc (a * x + b * z) ^ 2 / 2 + ξ * (a * x + b * z)
        = (a + b) * (a * (x ^ 2 / 2) + b * (z ^ 2 / 2)) +
            ξ * (a * x + b * z) - (a * b * (x - z) ^ 2) / 2 := by ring
      _ = a * (x ^ 2 / 2 + ξ * x) + b * (z ^ 2 / 2 + ξ * z) -
            (a * b * (x - z) ^ 2) / 2 := by rw [hab, one_mul]; ring
  linarith [show 0 ≤ a * b * (x - z) ^ 2 / 2 by positivity]

private def cexStep (k : ℕ) : ℝ :=
  if k = 0 then (1 / 2000 : ℝ) else 1 / (2000 * (k : ℝ) ^ 3)
private def cexBeta (k : ℕ) : ℝ := (1 / 2 : ℝ) * √(cexStep k) / 2
private lemma cexStep_of_ne_zero {k : ℕ} (hk : k ≠ 0) : cexStep k = 1 / (2000 * (k : ℝ) ^ 3) := by
  simp only [cexStep, hk, ↓reduceIte]
private lemma cexStep_pos (k : ℕ) : 0 < cexStep k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [cexStep, ↓reduceIte]; positivity
  · simp only [cexStep, hk, ↓reduceIte]; positivity
private lemma cexStep_le_init (k : ℕ) : cexStep k ≤ 1 / 2000 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [cexStep, ↓reduceIte, le_rfl]
  · rw [cexStep_of_ne_zero hk, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hpow : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast Nat.pos_of_ne_zero hk)
    nlinarith
private lemma cexStep_succ_le (k : ℕ) : cexStep (k + 1) ≤ cexStep k := by
  cases k with
  | zero => simp only [cexStep, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; norm_num
  | succ m =>
      rw [cexStep_of_ne_zero (by omega), cexStep_of_ne_zero (by omega)]
      have hle : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (m + 1)
      have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      gcongr
private lemma cexBeta_mul_sqrt (k : ℕ) : cexBeta k * √(cexStep k) = (1 / 4 : ℝ) * cexStep k := by
  unfold cexBeta; rw [div_mul_eq_mul_div, mul_assoc, Real.mul_self_sqrt (cexStep_pos k).le]; ring
private def cexYStep (xPrev xCurr : ℝ) (k : ℕ) : ℝ :=
  xCurr + alphaCoeff 3 k * (xCurr - xPrev) - ((1 / 4 : ℝ) * cexStep k) * xCurr +
    ((1 / 4 : ℝ) * cexStep (k - 1) * (1 - 1 / (k : ℝ))) * xPrev
private def cexPair : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | m + 1 => let p := cexPair m; (p.2, (1 - cexStep (m + 1)) * cexYStep p.1 p.2 (m + 1))
private def cexX (k : ℕ) : ℝ := (cexPair k).1
private def cexY : ℕ → ℝ
  | 0 => 0
  | m + 1 => cexYStep (cexX m) (cexX (m + 1)) (m + 1)
private lemma cexX_step {k : ℕ} (hk : 1 ≤ k) : cexX (k + 1) = (1 - cexStep k) * cexY k := by
  cases k with | zero => omega | succ _ => rfl
private lemma cexY_step {k : ℕ} (hk : 1 ≤ k) : cexY k = cexYStep (cexX (k - 1)) (cexX k) k := by
  cases k with | zero => omega | succ _ => rfl

private lemma cex_inv_sq_sum_le_two (k : ℕ) : ∑ j ∈ Finset.Ico 1 k, (1 / (j : ℝ) ^ 2) ≤ 2 := by
  have hsub : ∀ m : ℕ, 1 ≤ m → ∑ j ∈ Finset.Ico 1 (m + 1), (1 / (j : ℝ) ^ 2) ≤ 2 - 1 / (m : ℝ) := by
    intro m hm; induction m with
    | zero => omega
    | succ n ih =>
        rcases eq_or_ne n 0 with rfl | hn
        · norm_num
        · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
          rw [show Finset.Ico 1 (n + 2) = insert (n + 1) (Finset.Ico 1 (n + 1)) by
            ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
              Finset.sum_insert (by simp)]
          have hstep : 1 / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
            rw [show 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) =
              1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) by push_cast; field_simp; ring]
            exact one_div_le_one_div_of_le (mul_pos (Nat.cast_pos.2 hn1) (by positivity))
              (by push_cast; nlinarith)
          linarith [ih hn1]
  cases k with
  | zero => norm_num
  | succ m =>
      rcases eq_or_ne m 0 with rfl | hm
      · norm_num
      · linarith [hsub m (Nat.pos_of_ne_zero hm), show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity]

private lemma cex_abs_le_of_sub_one_le {a : ℝ} (h : |a - 1| ≤ 2 / 5) : |a| ≤ 7 / 5 := by
  have := abs_add_le (a - 1) 1; rw [sub_add_cancel, abs_one] at this; linarith

private lemma cexY_sub_cexX_abs_le {k : ℕ} (hk : 1 ≤ k) (hxk : |cexX k| ≤ 2)
    (hxp : |cexX (k - 1)| ≤ 2) :
    |cexY k - cexX k| ≤
      |alphaCoeff 3 k| * |cexX k - cexX (k - 1)| + cexStep k + cexStep (k - 1) := by
  rw [cexY_step hk]; unfold cexYStep
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1k_pos : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  have h1k : 0 ≤ 1 - 1 / (k : ℝ) ∧ 1 - 1 / (k : ℝ) ≤ 1 :=
    ⟨sub_nonneg.2 ((div_le_one (by linarith)).2 hk1), by linarith⟩
  have ht1 : |-((1 / 4 : ℝ) * cexStep k) * cexX k| ≤ cexStep k := by
    have := cexStep_pos k; rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    nlinarith [abs_nonneg (cexX k)]
  have ht2 : |((1 / 4 : ℝ) * cexStep (k - 1) * (1 - 1 / (k : ℝ))) * cexX (k - 1)| ≤
      cexStep (k - 1) := by
    have := cexStep_pos (k - 1); rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) h1k.1)]
    have h2 := mul_le_of_le_one_right (by positivity : 0 ≤ (1 / 4 : ℝ) * cexStep (k - 1)) h1k.2
    nlinarith [abs_nonneg (cexX (k - 1))]
  rw [show cexX k + alphaCoeff 3 k * (cexX k - cexX (k - 1)) - ((1 / 4 : ℝ) * cexStep k) * cexX k +
        ((1 / 4 : ℝ) * cexStep (k - 1) * (1 - 1 / (k : ℝ))) * cexX (k - 1) - cexX k =
      alphaCoeff 3 k * (cexX k - cexX (k - 1)) + (-((1 / 4 : ℝ) * cexStep k) * cexX k) +
        ((1 / 4 : ℝ) * cexStep (k - 1) * (1 - 1 / (k : ℝ))) * cexX (k - 1) by ring]
  have htri := (abs_add_le
    (alphaCoeff 3 k * (cexX k - cexX (k - 1)) + (-((1 / 4 : ℝ) * cexStep k) * cexX k))
    (((1 / 4 : ℝ) * cexStep (k - 1) * (1 - 1 / (k : ℝ))) * cexX (k - 1))).trans
    (add_le_add (abs_add_le (alphaCoeff 3 k * (cexX k - cexX (k - 1)))
      (-((1 / 4 : ℝ) * cexStep k) * cexX k)) le_rfl)
  rw [abs_mul] at htri; linarith

private lemma cexX_diff_abs_le {k : ℕ} (hk : 1 ≤ k) (hxk : |cexX k| ≤ 2)
    (hxp : |cexX (k - 1)| ≤ 2) :
    |cexX (k + 1) - cexX k| ≤
      |alphaCoeff 3 k| * |cexX k - cexX (k - 1)| + 3 * cexStep k + cexStep (k - 1) := by
  rw [cexX_step hk, show (1 - cexStep k) * cexY k - cexX k =
      (1 - cexStep k) * (cexY k - cexX k) + (-(cexStep k * cexX k)) by ring]
  have hs_pos := cexStep_pos k; have hs_le := cexStep_le_init k
  have h1 : |(1 - cexStep k) * (cexY k - cexX k)| ≤ |cexY k - cexX k| := by
    rw [abs_mul, abs_of_nonneg (by linarith)]; exact mul_le_of_le_one_left (abs_nonneg _)
      (by linarith)
  have h2 : |-(cexStep k * cexX k)| ≤ 2 * cexStep k := by
    rw [abs_neg, abs_mul, abs_of_pos hs_pos]; nlinarith
  linarith [abs_add_le ((1 - cexStep k) * (cexY k - cexX k)) (-(cexStep k * cexX k)),
    cexY_sub_cexX_abs_le hk hxk hxp]

private lemma cexX_two_sub_one_le : |cexX 2 - cexX 1| ≤ 1 / 500 := by
  have h := cexX_diff_abs_le (k := 1) le_rfl (by change |(1 : ℝ)| ≤ 2; norm_num)
    (by change |(1 : ℝ)| ≤ 2; norm_num)
  have h10 : cexX 1 = 1 ∧ cexX 0 = 1 := ⟨rfl, rfl⟩
  rw [h10.1, h10.2, sub_self, abs_zero, mul_zero, zero_add, cexStep_of_ne_zero (by omega),
    show cexStep 0 = 1 / 2000 by simp only [cexStep, ↓reduceIte]] at h
  rw [h10.1]; linarith

private lemma cexX_vel_step_ge_four {k : ℕ} (hk4 : 4 ≤ k) (hxk : |cexX k| ≤ 2)
    (hxp : |cexX (k - 1)| ≤ 2) (hvm : (k : ℝ) ^ 2 * |cexX k - cexX (k - 1)| ≤ 1 / 10) :
    ((k + 1 : ℕ) : ℝ) ^ 2 * |cexX (k + 1) - cexX k| ≤ 1 / 10 := by
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkR : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
  have hdiff := cexX_diff_abs_le hk1 hxk hxp
  rw [show alphaCoeff 3 k = ((k : ℝ) - 3) / (k : ℝ) by rw [alphaCoeff_of_pos 3 hk1]; field_simp,
    abs_of_nonneg (div_nonneg (by linarith) hkpos.le)] at hdiff
  have hsp : cexStep (k - 1) ≤ 8 / (2000 * (k : ℝ) ^ 3) := by
    have hkm1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    rw [cexStep_of_ne_zero (by omega), div_le_div_iff₀ (by positivity) (by positivity),
      Nat.cast_sub hk1, Nat.cast_one]
    have := pow_le_pow_left₀ hkpos.le (show (k : ℝ) ≤ 2 * ((k : ℝ) - 1) by linarith) 3
    linarith [show (2 * ((k : ℝ) - 1)) ^ 3 = 8 * ((k : ℝ) - 1) ^ 3 by ring]
  have hprev_le : |cexX k - cexX (k - 1)| ≤ 1 / (10 * (k : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hcoeff_nn : 0 ≤ ((k : ℝ) - 3) / (k : ℝ) := div_nonneg (by linarith) hkpos.le
  have htermA : ((k + 1 : ℕ) : ℝ) ^ 2 *
      (((k : ℝ) - 3) / (k : ℝ) * |cexX k - cexX (k - 1)|) ≤ 1 / 10 - 1 / (10 * (k : ℝ)) := by
    refine (show ((k + 1 : ℕ) : ℝ) ^ 2 * (((k : ℝ) - 3) / (k : ℝ) * |cexX k - cexX (k - 1)|) ≤
      ((k + 1 : ℕ) : ℝ) ^ 2 * (((k : ℝ) - 3) / (k : ℝ) * (1 / (10 * (k : ℝ) ^ 2))) by
        gcongr).trans ?_
    rw [show 1 / 10 - 1 / (10 * (k : ℝ)) = ((k : ℝ) - 1) / (10 * (k : ℝ)) by field_simp,
      show ((k + 1 : ℕ) : ℝ) ^ 2 * (((k : ℝ) - 3) / (k : ℝ) * (1 / (10 * (k : ℝ) ^ 2))) =
        (((k : ℝ) + 1) ^ 2 * ((k : ℝ) - 3)) / (10 * (k : ℝ) ^ 3) by push_cast; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsum_s : 3 * cexStep k + cexStep (k - 1) ≤ 11 / (2000 * (k : ℝ) ^ 3) := by
    rw [cexStep_of_ne_zero (by omega)]
    linarith [hsp, show 3 * (1 / (2000 * (k : ℝ) ^ 3)) + 8 / (2000 * (k : ℝ) ^ 3) =
      11 / (2000 * (k : ℝ) ^ 3) by ring]
  have htermB :
      ((k + 1 : ℕ) : ℝ) ^ 2 * (3 * cexStep k + cexStep (k - 1)) ≤ 1 / (10 * (k : ℝ)) := by
    have hkp1_le : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by push_cast; nlinarith
    have hnn : 0 ≤ 3 * cexStep k + cexStep (k - 1) :=
      add_nonneg (by linarith [cexStep_pos k]) (cexStep_pos (k - 1)).le
    calc ((k + 1 : ℕ) : ℝ) ^ 2 * (3 * cexStep k + cexStep (k - 1))
        ≤ (4 * (k : ℝ) ^ 2) * (11 / (2000 * (k : ℝ) ^ 3)) := by gcongr
      _ = 44 / (2000 * (k : ℝ)) := by field_simp; ring
      _ ≤ 1 / (10 * (k : ℝ)) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  nlinarith [sq_nonneg ((k + 1 : ℕ) : ℝ)]

private lemma cexX_invariant :
    ∀ k : ℕ, (|cexX k - 1| ≤ (1 / 5 : ℝ) * ∑ j ∈ Finset.Ico 1 k, (1 / (j : ℝ) ^ 2)) ∧
      (1 ≤ k → (k : ℝ) ^ 2 * |cexX k - cexX (k - 1)| ≤ 1 / 10) := fun k ↦ by
  induction k with
  | zero => exact ⟨by change |(1 : ℝ) - 1| ≤ _; norm_num, fun h ↦ by omega⟩
  | succ m ih =>
      rcases ih with ⟨hsum_m, hvel_m⟩
      cases m with
      | zero => exact ⟨by change |(1 : ℝ) - 1| ≤ _; norm_num,
          fun _ ↦ by change _ * |(1 : ℝ) - 1| ≤ _; norm_num⟩
      | succ n =>
          set k := n + 1; have hk1 : 1 ≤ k := Nat.succ_pos n
          have hxk_75 : |cexX k| ≤ 7 / 5 :=
            cex_abs_le_of_sub_one_le (by linarith [cex_inv_sq_sum_le_two k])
          have hxk : |cexX k| ≤ 2 := hxk_75.trans (by norm_num)
          have hxp : |cexX (k - 1)| ≤ 2 := by
            have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
            have hdv : |cexX k - cexX (k - 1)| ≤ 1 / 10 := by
              nlinarith [hvel_m hk1, abs_nonneg (cexX k - cexX (k - 1))]
            have htri := abs_add_le (cexX k) (-(cexX k - cexX (k - 1)))
            rw [show cexX k + -(cexX k - cexX (k - 1)) = cexX (k - 1) by ring, abs_neg] at htri
            linarith
          have hvel_succ : ((k + 1 : ℕ) : ℝ) ^ 2 * |cexX (k + 1) - cexX k| ≤ 1 / 10 := by
            rcases eq_or_ne k 1 with hk1_eq | _
            · rw [hk1_eq]; norm_num; linarith [cexX_two_sub_one_le]
            · rcases eq_or_ne k 2 with hk2_eq | _
              · have hdiff := cexX_diff_abs_le hk1 hxk hxp; rw [hk2_eq] at hdiff ⊢
                rw [alphaCoeff_of_pos 3 (by norm_num), cexStep_of_ne_zero (by omega),
                  cexStep_of_ne_zero (by omega)] at hdiff
                norm_num at hdiff ⊢; linarith [cexX_two_sub_one_le]
              · rcases eq_or_ne k 3 with hk3_eq | _
                · have hdiff := cexX_diff_abs_le hk1 hxk hxp; rw [hk3_eq] at hdiff ⊢
                  rw [alphaCoeff_of_pos 3 (by norm_num), cexStep_of_ne_zero (by omega),
                    cexStep_of_ne_zero (by omega)] at hdiff
                  norm_num at hdiff ⊢; linarith
                · exact cexX_vel_step_ge_four (by omega) hxk hxp (hvel_m hk1)
          refine ⟨?_, fun _ ↦ hvel_succ⟩
          rw [show Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) by
            ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
              Finset.sum_insert (by simp)]
          have hstep_le : |cexX (k + 1) - cexX k| ≤ (1 / 5 : ℝ) * (1 / (k : ℝ) ^ 2) := by
            have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk1
            have hk_le : (k : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
            rw [mul_one_div, le_div_iff₀ (sq_pos_of_pos hkpos)]
            nlinarith [abs_nonneg (cexX (k + 1) - cexX k)]
          have htri : |cexX (k + 1) - 1| ≤ |cexX (k + 1) - cexX k| + |cexX k - 1| := by
            simpa [sub_add_sub_cancel] using abs_add_le (cexX (k + 1) - cexX k) (cexX k - 1)
          linarith

private lemma half_le_cexY {k : ℕ} (hk : 1 ≤ k) : (1 / 2 : ℝ) ≤ cexY k := by
  have hinv_k := cexX_invariant k
  have hxk_sub : |cexX k - 1| ≤ 2 / 5 := by linarith [cex_inv_sq_sum_le_two k, hinv_k.1]
  have hxk : |cexX k| ≤ 2 := by linarith [cex_abs_le_of_sub_one_le hxk_sub]
  have hxp : |cexX (k - 1)| ≤ 2 :=
    by linarith [cex_abs_le_of_sub_one_le (show |cexX (k - 1) - 1| ≤ 2 / 5 by
      linarith [cex_inv_sq_sum_le_two (k - 1), (cexX_invariant (k - 1)).1])]
  have hdy := cexY_sub_cexX_abs_le hk hxk hxp
  have hdy_le : |cexY k - cexX k| ≤ 1 / 10 := by
    rcases eq_or_ne k 1 with rfl | hk1
    · have h10 : cexX 1 = 1 ∧ cexX 0 = 1 := ⟨rfl, rfl⟩
      rw [h10.1, h10.2, sub_self, abs_zero, mul_zero, zero_add] at hdy
      rw [h10.1]; linarith [cexStep_le_init 1, cexStep_le_init 0]
    · have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
      have ha_abs : |alphaCoeff 3 k| ≤ 1 := by
        rw [alphaCoeff_of_pos 3 hk, abs_le]
        have h3k : (3 : ℝ) / (k : ℝ) ≤ 3 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        exact ⟨by linarith, by linarith [show (0 : ℝ) ≤ 3 / (k : ℝ) by positivity]⟩
      have hdiff_le : |cexX k - cexX (k - 1)| ≤ 1 / 40 := by
        have h4le : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        nlinarith [hinv_k.2 hk, abs_nonneg (cexX k - cexX (k - 1))]
      have hmul : |alphaCoeff 3 k| * |cexX k - cexX (k - 1)| ≤ 1 / 40 :=
        (mul_le_mul ha_abs hdiff_le (abs_nonneg _) zero_le_one).trans (by norm_num)
      linarith [cexStep_le_init k, cexStep_le_init (k - 1)]
  linarith [(abs_le.1 hxk_sub).1, (abs_le.1 hdy_le).1]

/-- Sharpness counterexample for `thm:conv_it` (ii) (`arXiv:2509.19561v2`,
`sec_conviterateslil.tex:70-99`, line `81`): without a positive step-size lower bound
`0 < ⨅ k, s k`, `∑ s_k k^2 ‖∇f(y_k)‖^2 < ∞` can fail almost surely even under full
`IsPopulationRiskProblem`, `HasPopRiskGradSecondMoment`, `IsStochIGAHD`, bounded iterates,
`∀ᶠ k, 3 ≤ N_k`, and both LIL minibatch sums finite. -/
theorem counterexample_thm_conv_it_grad_sum_without_step_lower_bound :
    ∃ (Ξ Ω : Type) (_ : MeasurableSpace Ξ) (mΩ : MeasurableSpace Ω)
      (μ₀ : Measure Ξ) (μ : Measure[mΩ] Ω)
      (_ : IsProbabilityMeasure μ₀) (_ : IsProbabilityMeasure μ)
      (F : ℝ → Ξ → ℝ) (gradF : ℝ → Ξ → ℝ) (f : ℝ → ℝ) (gradf : ℝ → ℝ) (l : Ξ → ℝ)
      (ℱ : Filtration ℕ mΩ) (𝒢 : ℕ → MeasurableSpace Ω)
      (x y Gx GxPrev Gy Mx MxPrev My : ℕ → Ω → ℝ) (s β : ℕ → ℝ) (Nx NxPrev Ny : ℕ → ℕ),
      IsPopulationRiskProblem μ₀ F gradF f gradf l ∧
      HasPopRiskGradSecondMoment μ₀ gradF ∧
      (argminSet f).Nonempty ∧
      IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β 3 (∫ ξ, l ξ ∂μ₀) ∧
      (∀ k, β k = (1 / 2 : ℝ) * √(s k) / 2) ∧
      (∀ k, 0 < Nx k ∧ 0 < NxPrev k ∧ 0 < Ny k) ∧
      (∀ᶠ k in atTop, 3 ≤ min (Nx k) (min (NxPrev k) (Ny k))) ∧
      (∀ k, condSqNorm (ℱ k) μ (Mx k) ≤ᵐ[μ]
        fun ω ↦ (√(∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀) + ‖x k ω‖ * √(∫ ξ, l ξ ^ 2 ∂μ₀)) ^ 2 /
          (Nx k : ℝ)) ∧
      (∀ k, condSqNorm (ℱ k) μ (MxPrev k) ≤ᵐ[μ]
        fun ω ↦ (√(∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀) + ‖x (k - 1) ω‖ * √(∫ ξ, l ξ ^ 2 ∂μ₀)) ^ 2 /
          (NxPrev k : ℝ)) ∧
      (∀ k, condSqNorm (𝒢 k) μ (My k) ≤ᵐ[μ]
        fun ω ↦ (√(∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀) + ‖y k ω‖ * √(∫ ξ, l ξ ^ 2 ∂μ₀)) ^ 2 /
          (Ny k : ℝ)) ∧
      Summable (fun k : ℕ ↦ s k * (k : ℝ) *
        √(Real.log (Real.log (min (Nx k) (min (NxPrev k) (Ny k)) : ℝ)) /
          (min (Nx k) (min (NxPrev k) (Ny k)) : ℝ))) ∧
      Summable (fun k : ℕ ↦ s (k - 1) * (k : ℝ) *
        √(Real.log (Real.log (min (Nx k) (min (NxPrev k) (Ny k)) : ℝ)) /
          (min (Nx k) (min (NxPrev k) (Ny k)) : ℝ))) ∧
      (∀ᵐ ω ∂μ, ∃ R : ℝ, ∀ k : ℕ, ‖x k ω‖ ≤ R) ∧
      (⨅ k : ℕ, s k) = 0 ∧
      ∀ᵐ ω ∂μ, ¬ Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2) := by
  let mU : MeasurableSpace Unit := inferInstance
  let μU : Measure Unit := Measure.dirac ()
  let ℱ : Filtration ℕ mU := ⟨fun _ ↦ mU, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  let x : ℕ → Unit → ℝ := fun k _ ↦ cexX k
  let y : ℕ → Unit → ℝ := fun k _ ↦ cexY k
  let N : ℕ → ℕ := fun k ↦ (k + 3) ^ 6
  let l : Unit → ℝ := fun _ ↦ 1
  have hl_eq : ∫ ξ, l ξ ∂μU = 1 := by simp [l, μU]
  refine ⟨Unit, Unit, mU, mU, μU, μU, inferInstance, inferInstance,
    fun z _ ↦ z ^ 2 / 2, fun z _ ↦ z, fun z ↦ z ^ 2 / 2, id, l, ℱ, fun _ ↦ mU,
    x, y, x, fun k _ ↦ cexX (k - 1), y, 0, 0, 0, cexStep, cexBeta, N, N, N, ?_,
    hasPopRiskGradSecondMoment_iff.2 (memLp_const 0),
    ⟨0, mem_argminSet_iff_forall_le.2 fun z ↦ by norm_num; positivity⟩, ?_, fun _ ↦ rfl,
    fun k ↦ ⟨Nat.pow_pos (by omega), Nat.pow_pos (by omega), Nat.pow_pos (by omega)⟩,
    Eventually.of_forall fun k ↦ by
      simp only [min_self, N]; exact (Nat.le_add_left 3 k).trans (Nat.le_self_pow (by decide) _),
    fun k ↦ condSqNorm_zero_le _ _ _ _, fun k ↦ condSqNorm_zero_le _ _ _ _,
    fun k ↦ condSqNorm_zero_le _ _ _ _, ?_, ?_, ae_of_all μU fun _ ↦ ⟨7 / 5, fun k ↦
      cex_abs_le_of_sub_one_le (by linarith [cex_inv_sq_sum_le_two k, (cexX_invariant k).1])⟩,
    ?_, ae_of_all μU fun _ ↦ ?_⟩
  · exact ⟨fun _ ↦ by simp [μU], fun _ ↦ by simp [μU], fun _ ↦ integrable_const _,
      integrable_const _, fun _ ↦ aestronglyMeasurable_const,
      fun z _ ↦ by simpa using real_halfSq_add_mul_hasGradientAt z 0,
      fun _ ↦ by simpa using real_halfSq_add_mul_convexOn 0,
      fun _ ↦ zero_le_one, memLp_const _, fun _ _ _ ↦ by simp [l]⟩
  · rw [hl_eq]
    refine ⟨le_rfl, rfl, fun k ↦ ⟨cexStep_pos k, by linarith [cexStep_le_init k]⟩,
      cexStep_succ_le, fun k ↦ ?_,
      fun k hk _ ↦ by dsimp only [x, y]; rw [cexY_step hk]; unfold cexYStep; simp only [smul_eq_mul,
        cexBeta_mul_sqrt],
      fun k hk _ ↦ by dsimp only [x, y]; rw [cexX_step hk]; simp only [smul_eq_mul]; ring,
      fun _ _ ↦ by simp, fun _ _ ↦ by dsimp only [x]; simp, fun _ _ ↦ by simp,
      fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const,
      fun _ ↦ stronglyMeasurable_zero, fun _ ↦ stronglyMeasurable_zero,
      fun _ ↦ stronglyMeasurable_zero, memLp_const _, fun _ ↦ ⟨MemLp.zero, MemLp.zero, MemLp.zero⟩,
      fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by
        simp only [Pi.zero_apply, inner_zero_left]
        rw [show (fun _ : Unit ↦ (0 : ℝ)) = 0 from rfl, condExp_zero]⟩
    have hsq : 0 < √(cexStep k) := Real.sqrt_pos.2 (cexStep_pos k)
    exact ⟨by unfold cexBeta; positivity, by unfold cexBeta; linarith⟩
  · refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (mul_nonneg (cexStep_pos k).le (Nat.cast_nonneg k)) (Real.sqrt_nonneg _))
      (fun k ↦ ?_) summable_k_mul_sqrt_log_log_div_pow_six
    have hk1 : cexStep k ≤ 1 := by linarith [cexStep_le_init k]
    simp only [min_self, N]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk1 (Nat.cast_nonneg k)) (Real.sqrt_nonneg _)
  · refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (mul_nonneg (cexStep_pos (k - 1)).le (Nat.cast_nonneg k))
        (Real.sqrt_nonneg _))
      (fun k ↦ ?_) summable_k_mul_sqrt_log_log_div_pow_six
    have hk1 : cexStep (k - 1) ≤ 1 := by linarith [cexStep_le_init (k - 1)]
    simp only [min_self, N]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk1 (Nat.cast_nonneg k)) (Real.sqrt_nonneg _)
  · refine le_antisymm ?_ (le_ciInf fun k ↦ (cexStep_pos k).le)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hk_pos : 1 ≤ k :=
      Nat.pos_of_ne_zero (by rintro rfl; linarith [show (0 : ℝ) < 1 / ε by positivity])
    have hstep_le : cexStep k ≤ ε := by
      rw [cexStep_of_ne_zero (Nat.pos_iff_ne_zero.1 hk_pos), div_le_iff₀ (by positivity)]
      have h1 : 1 ≤ ε * (k : ℝ) := by linarith [(div_lt_iff₀ hε).1 hk]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      nlinarith [show (k : ℝ) ≤ 2000 * (k : ℝ) ^ 3 by nlinarith]
    exact (ciInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact (cexStep_pos j).le⟩ k).trans (by linarith)
  · intro hsum
    have hlow : ∀ k : ℕ, (1 / 8000 : ℝ) * (1 / (k : ℝ)) ≤
        cexStep k * (k : ℝ) ^ 2 * ‖id (y k ())‖ ^ 2 := fun k ↦ by
      rcases eq_or_ne k 0 with rfl | hk
      · norm_num
      · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
        have hgsq : (1 / 4 : ℝ) ≤ ‖id (y k ())‖ ^ 2 := by
          dsimp only [y]; rw [id_eq, Real.norm_eq_abs, sq_abs]
          nlinarith [half_le_cexY (Nat.pos_of_ne_zero hk)]
        rw [cexStep_of_ne_zero hk,
          show 1 / (2000 * (k : ℝ) ^ 3) * (k : ℝ) ^ 2 = 1 / (2000 * (k : ℝ)) by field_simp]
        have := mul_le_mul_of_nonneg_left hgsq (show (0 : ℝ) ≤ 1 / (2000 * (k : ℝ)) by positivity)
        linarith [show (1 / 8000 : ℝ) * (1 / (k : ℝ)) = 1 / (2000 * (k : ℝ)) * (1 / 4 : ℝ) by ring]
    have hscaled :=
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hlow hsum).mul_left 8000
    exact Real.not_summable_one_div_natCast (by simpa [mul_assoc] using hscaled)

end CounterexampleThmConvIt

/-! ### Non-Degenerate Stochastic Witness Inhabiting `thm:conv_it` -/

section NontrivialStochWitness

private def witFiltration : Filtration ℕ (inferInstance : MeasurableSpace ℝ) where
  seq k := if k ≤ 1 then ⊥ else inferInstance
  mono' _ _ hkl := by dsimp only; split_ifs <;> first | exact le_rfl | exact bot_le | omega
  le' k := by split_ifs <;> [exact bot_le; exact le_rfl]

private def witMx (k : ℕ) (ω : ℝ) : ℝ := if k = 1 then (1 / 64 : ℝ) * ω else 0
private def witYStep (xPrev xCurr : ℝ) (k : ℕ) (ω : ℝ) : ℝ :=
  xCurr + alphaCoeff 4 k * (xCurr - xPrev) - (1 / 16 : ℝ) * (xCurr + witMx k ω) +
    ((1 / 16 : ℝ) * (1 - 1 / (k : ℝ))) * xPrev
private def witPair : ℕ → ℝ → ℝ × ℝ
  | 0, _ => (1, 1)
  | m + 1, ω =>
      let p := witPair m ω; let yV := witYStep p.1 p.2 (m + 1) ω; (p.2, yV - (1 / 4 : ℝ) * yV)
private def witX (k : ℕ) (ω : ℝ) : ℝ := (witPair k ω).1
private def witY : ℕ → ℝ → ℝ
  | 0, _ => 0
  | m + 1, ω => witYStep (witX m ω) (witX (m + 1) ω) (m + 1) ω
private lemma witX_step {k : ℕ} (hk : 1 ≤ k) (ω : ℝ) :
    witX (k + 1) ω = witY k ω - (1 / 4 : ℝ) * witY k ω := by
  cases k with | zero => omega | succ _ => rfl
private lemma witY_step {k : ℕ} (hk : 1 ≤ k) (ω : ℝ) :
    witY k ω = witYStep (witX (k - 1) ω) (witX k ω) k ω := by
  cases k with | zero => omega | succ _ => rfl
private lemma continuous_witMx (k : ℕ) : Continuous (witMx k) := by
  unfold witMx; split_ifs; exacts [continuous_const.mul continuous_id, continuous_zero]
private lemma continuous_witPair (k : ℕ) :
    Continuous (fun ω ↦ (witPair k ω).1) ∧ Continuous (fun ω ↦ (witPair k ω).2) := by
  induction k with
  | zero => exact ⟨continuous_const, continuous_const⟩
  | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have hy : Continuous (fun ω ↦ witYStep (witPair m ω).1 (witPair m ω).2 (m + 1) ω) :=
        ((ih.2.add (continuous_const.mul (ih.2.sub ih.1))).sub
          (continuous_const.mul (ih.2.add (continuous_witMx (m + 1))))).add
          (continuous_const.mul ih.1)
      exact hy.sub (continuous_const.mul hy)

/-- Non-degenerate stochastic witness for `thm:conv_it` (`arXiv:2509.19561v2`,
`sec_conviterateslil.tex:70-99`): on `H = ℝ` with `f z = z^2 / 2 ≠ 0`, `x_0 = 1 ≠ 0`,
`TauCeti.Probability.rademacherMeasure`, nonzero gradient noise (`0 < ∫ ‖M^x_1‖^2 ∂μ`,
`∀ ω, 0 < condStd (ℱ 1) μ (M^x_1) ω`, `0 < √(∫ ‖∇F(0, ξ)‖^2 ∂μ₀)`, `∃ ω, M^x_1 ω ≠ 0`),
`s_k = 1 / 4`, `α = 4`, `η = 1 / 2`, and `N_k = (k + 3)^6`, proves every hypothesis and directly
applies `stoch_iterate_convergence_const_step` to obtain all nine conclusions of `thm:conv_it`. -/
theorem nontrivial_stoch_iterate_convergence_witness :
    ∃ (Ξ Ω : Type) (_ : MeasurableSpace Ξ) (mΩ : MeasurableSpace Ω)
      (μ₀ : Measure Ξ) (μ : Measure[mΩ] Ω)
      (_ : IsProbabilityMeasure μ₀) (_ : IsProbabilityMeasure μ)
      (F : ℝ → Ξ → ℝ) (gradF : ℝ → Ξ → ℝ) (f : ℝ → ℝ) (gradf : ℝ → ℝ) (l : Ξ → ℝ)
      (ℱ : Filtration ℕ mΩ) (𝒢 : ℕ → MeasurableSpace Ω)
      (x y Gx GxPrev Gy Mx MxPrev My : ℕ → Ω → ℝ) (s β : ℕ → ℝ) (Nx NxPrev Ny : ℕ → ℕ),
      f ≠ 0 ∧
      (∀ ω, x 0 ω ≠ 0) ∧
      (∃ ω, Mx 1 ω ≠ 0) ∧
      0 < ∫ ω, ‖Mx 1 ω‖ ^ 2 ∂μ ∧
      (∀ ω, 0 < condStd (ℱ 1) μ (Mx 1) ω) ∧
      0 < √(∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀) ∧
      IsPopulationRiskProblem μ₀ F gradF f gradf l ∧
      HasPopRiskGradSecondMoment μ₀ gradF ∧
      (argminSet f).Nonempty ∧
      IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β 4 (∫ ξ, l ξ ∂μ₀) ∧
      (3 : ℝ) < 4 ∧
      (∀ k, s k = (1 / 4 : ℝ)) ∧
      ((0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1) ∧
      (∀ k, β k = (1 / 2 : ℝ) * √(s k) / 2) ∧
      (∀ k, 0 < Nx k ∧ 0 < NxPrev k ∧ 0 < Ny k) ∧
      (∀ᶠ k in atTop, 3 ≤ min (Nx k) (min (NxPrev k) (Ny k))) ∧
      (∀ k, condSqNorm (ℱ k) μ (Mx k) ≤ᵐ[μ]
        fun ω ↦ (√(∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀) + ‖x k ω‖ * √(∫ ξ, l ξ ^ 2 ∂μ₀)) ^ 2 /
          (Nx k : ℝ)) ∧
      (∀ k, condSqNorm (ℱ k) μ (MxPrev k) ≤ᵐ[μ]
        fun ω ↦ (√(∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀) + ‖x (k - 1) ω‖ * √(∫ ξ, l ξ ^ 2 ∂μ₀)) ^ 2 /
          (NxPrev k : ℝ)) ∧
      (∀ k, condSqNorm (𝒢 k) μ (My k) ≤ᵐ[μ]
        fun ω ↦ (√(∫ ξ, ‖gradF 0 ξ‖ ^ 2 ∂μ₀) + ‖y k ω‖ * √(∫ ξ, l ξ ^ 2 ∂μ₀)) ^ 2 /
          (Ny k : ℝ)) ∧
      Summable (fun k : ℕ ↦ (1 / 4 : ℝ) * (k : ℝ) *
        √(Real.log (Real.log (min (Nx k) (min (NxPrev k) (Ny k)) : ℝ)) /
          (min (Nx k) (min (NxPrev k) (Ny k)) : ℝ))) ∧
      Summable (fun k : ℕ ↦ s (k - 1) * (k : ℝ) *
        √(Real.log (Real.log (min (Nx k) (min (NxPrev k) (Ny k)) : ℝ)) /
          (min (Nx k) (min (NxPrev k) (Ny k)) : ℝ))) ∧
      (∀ᵐ ω ∂μ, ∃ R : ℝ, ∀ k : ℕ, ‖x k ω‖ ≤ R) ∧
      (∀ᵐ ω ∂μ, ∀ xStar ∈ argminSet f,
        (∃ C ≥ 0, ∀ k ≥ 1, f (x k ω) - f xStar ≤ C / (s k * (k : ℝ) ^ 2)) ∧
          (fun k : ℕ ↦ f (x k ω) - f xStar) =O[atTop] (fun k : ℕ ↦ 1 / (s k * (k : ℝ) ^ 2))) ∧
      (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ s k ^ 2 * (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2)) ∧
      (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ s k * (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2)) ∧
      (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradf (x k ω)‖ ^ 2)) ∧
      (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖gradf (y k ω)‖ ^ 2)) ∧
      (∀ᵐ ω ∂μ, ∀ xStar ∈ argminSet f,
        Summable (fun k : ℕ ↦ s k * (k : ℝ) * (f (x k ω) - f xStar))) ∧
      (∀ᵐ ω ∂μ, BddAbove (Set.range fun k : ℕ ↦ (k : ℝ) * ‖x k ω - x (k - 1) ω‖)) ∧
      (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ (k : ℝ) * ‖x k ω - x (k - 1) ω‖ ^ 2)) ∧
      ∃ xLim : Ω → ℝ, AEStronglyMeasurable xLim μ ∧
        ∀ᵐ ω ∂μ, xLim ω ∈ argminSet f ∧
          Tendsto (fun k : ℕ ↦ toWeakSpace ℝ ℝ (x k ω)) atTop
            (𝓝 (toWeakSpace ℝ ℝ (xLim ω))) := by
  let μR : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let mR : MeasurableSpace ℝ := inferInstance
  let 𝒢 : ℕ → MeasurableSpace ℝ := fun k ↦ if k = 0 then ⊥ else mR
  let s : ℕ → ℝ := fun _ ↦ 1 / 4
  let β : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * √(s k) / 2
  let N : ℕ → ℕ := fun k ↦ (k + 3) ^ 6
  let l : ℝ → ℝ := fun _ ↦ 1
  have hl_eq : ∫ ξ, l ξ ∂μR = 1 := by simp [l]
  have hl_sq : ∫ ξ, l ξ ^ 2 ∂μR = 1 := by simp [l]
  have hgrad0_sq : ∫ ξ, ‖(0 : ℝ) + ξ‖ ^ 2 ∂μR = 1 := by simp [μR, Real.norm_eq_abs, sq_abs]
  have hpop : IsPopulationRiskProblem μR (fun z ξ ↦ z ^ 2 / 2 + ξ * z) (fun z ξ ↦ z + ξ)
      (fun z ↦ z ^ 2 / 2) id l :=
    ⟨fun z ↦ by rw [TauCeti.Probability.integral_rademacherMeasure]; simp [smul_eq_mul]; ring,
     fun z ↦ by rw [TauCeti.Probability.integral_rademacherMeasure]; simp [smul_eq_mul]; ring,
     fun _ ↦ TauCeti.Probability.integrable_rademacherMeasure _,
     TauCeti.Probability.integrable_rademacherMeasure _,
     fun _ ↦ (TauCeti.Probability.integrable_rademacherMeasure _).aestronglyMeasurable,
     real_halfSq_add_mul_hasGradientAt, real_halfSq_add_mul_convexOn,
     fun _ ↦ zero_le_one, memLp_const _, fun _ _ _ ↦ by simp [l]⟩
  have h0 : HasPopRiskGradSecondMoment μR (fun z ξ : ℝ ↦ z + ξ) :=
    hasPopRiskGradSecondMoment_iff.2 ((memLp_two_iff_integrable_sq_norm
      (TauCeti.Probability.integrable_rademacherMeasure _).aestronglyMeasurable).2
      (TauCeti.Probability.integrable_rademacherMeasure _))
  have hsqrt4 : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hβ_eq : ∀ k, β k = 1 / 8 := fun k ↦ by dsimp only [β, s]; rw [hsqrt4]; norm_num
  have hβ_sqrt : ∀ k, β k * √(s k) = 1 / 16 := fun k ↦ by
    rw [hβ_eq k]; dsimp only [s]; rw [hsqrt4]; norm_num
  have hhalg : IsStochIGAHD witFiltration 𝒢 μR id witX witY
      (fun k ω ↦ witX k ω + witMx k ω) (fun k ω ↦ witX (k - 1) ω) witY witMx 0 0
      s β 4 (∫ ξ, l ξ ∂μR) := by
    rw [hl_eq]
    refine ⟨by norm_num, by ext ω; rfl, fun _ ↦ ⟨by norm_num [s], by norm_num [s]⟩, fun _ ↦ le_rfl,
      fun k ↦ by rw [hβ_eq k]; dsimp only [s]; rw [hsqrt4]; norm_num,
      fun k hk _ ↦ by
        rw [witY_step hk]; unfold witYStep; simp only [smul_eq_mul, hβ_sqrt k, hβ_sqrt (k - 1)],
      fun k hk _ ↦ by rw [witX_step hk]; simp only [smul_eq_mul, s],
      fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
      fun _ ↦ by dsimp only [witFiltration, 𝒢]; constructor <;> split_ifs <;>
        first | exact le_rfl | exact bot_le | omega,
      fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun _ ↦ stronglyMeasurable_zero,
      fun _ ↦ stronglyMeasurable_zero, memLp_const _, fun k ↦ ⟨?_, MemLp.zero, MemLp.zero⟩,
      fun k ↦ ?_, fun _ ↦ by simp, fun _ ↦ by simp, fun k ↦ by
        rw [show (fun ω : ℝ ↦ ⟪witMx k ω, (0 : ℕ → ℝ → ℝ) k ω⟫_ℝ) = 0 by ext; simp]; simp⟩
    · rcases k with _ | _ | m <;>
        [exact stronglyMeasurable_const; exact stronglyMeasurable_const; skip]
      rw [show (witFiltration (m + 2) : MeasurableSpace ℝ) = mR by
        change (if m + 2 ≤ 1 then ⊥ else mR) = mR
        exact ite_eq_right_iff.2 fun h ↦ absurd h (by omega)]
      exact (continuous_witPair (m + 2)).1.stronglyMeasurable
    · rcases k with _ | m
      · exact stronglyMeasurable_const
      · rw [show 𝒢 (m + 1) = mR from ite_eq_right_iff.2 fun h ↦ absurd h (by omega)]
        have hm1 := (continuous_witPair (m + 1)).1; have hm := (continuous_witPair m).1
        exact (((hm1.add (continuous_const.mul (hm1.sub hm))).sub
          (continuous_const.mul (hm1.add (continuous_witMx (m + 1))))).add
          (continuous_const.mul hm)).stronglyMeasurable
    · rcases k with _ | m
      · rw [show witMx 0 = 0 from funext fun _ ↦ by simp [witMx]]; exact stronglyMeasurable_zero
      · rw [show 𝒢 (m + 1) = mR from ite_eq_right_iff.2 fun h ↦ absurd h (by omega)]
        exact (continuous_witMx (m + 1)).stronglyMeasurable
    · exact (memLp_two_iff_integrable_sq_norm
        (TauCeti.Probability.integrable_rademacherMeasure _).aestronglyMeasurable).2
        (TauCeti.Probability.integrable_rademacherMeasure _)
    · rcases eq_or_ne k 1 with rfl | hk1
      · rw [show witFiltration 1 = ⊥ from rfl, condExp_bot]; filter_upwards with _
        change ∫ ω, (1 / 64 : ℝ) * ω ∂μR = 0
        rw [integral_const_mul, TauCeti.Probability.integral_id_rademacherMeasure, mul_zero]
      · rw [show witMx k = 0 from funext fun _ ↦ ite_eq_right_iff.2 (absurd · hk1), condExp_zero]
  have hmin : (argminSet (fun z : ℝ ↦ z ^ 2 / 2)).Nonempty :=
    ⟨0, mem_argminSet_iff_forall_le.2 fun z ↦ by norm_num; positivity⟩
  have hprob : ConvexSmoothProblem (fun z : ℝ ↦ z ^ 2 / 2) id 1 :=
    hl_eq ▸ hpop.toConvexSmoothProblem hmin
  have hint_sq : ∫ ω', ‖witMx 1 ω'‖ ^ 2 ∂μR = 1 / 4096 := by
    rw [show (fun ω' : ℝ ↦ ‖witMx 1 ω'‖ ^ 2) = fun ω' : ℝ ↦ (1 / 4096 : ℝ) * ω' ^ 2 from by
      ext ω'; simp [witMx, Real.norm_eq_abs, mul_pow, sq_abs]; norm_num, integral_const_mul]
    simp [μR]
  have hcondSq_mx1 : ∀ ω, condSqNorm (witFiltration 1) μR (witMx 1) ω = 1 / 4096 := fun ω ↦ by
    rw [condSqNorm_apply, show witFiltration 1 = ⊥ from rfl, condExp_bot, hint_sq,
      max_eq_right (by norm_num)]
  have hN_pos : ∀ k, 0 < N k := fun k ↦ Nat.pow_pos (by omega)
  have hN_ge : ∀ᶠ k in atTop, 3 ≤ min (N k) (min (N k) (N k)) :=
    Eventually.of_forall fun k ↦ by
      simp only [min_self, N]; exact (Nat.le_add_left 3 k).trans (Nat.le_self_pow (by decide) _)
  have hMx_bd : ∀ k, condSqNorm (witFiltration k) μR (witMx k) ≤ᵐ[μR] fun ω ↦
      (√(∫ ξ, ‖(0 : ℝ) + ξ‖ ^ 2 ∂μR) + ‖witX k ω‖ * √(∫ ξ, l ξ ^ 2 ∂μR)) ^ 2 / (N k : ℝ) := by
    intro k
    rcases eq_or_ne k 1 with rfl | hk1
    · refine ae_of_all μR fun ω ↦ by
        dsimp only
        rw [hcondSq_mx1 ω, hgrad0_sq, hl_sq, Real.sqrt_one, mul_one,
          show (N 1 : ℝ) = 4096 by dsimp only [N]; norm_num,
          div_le_div_iff₀ (by norm_num) (by norm_num)]
        nlinarith [norm_nonneg (witX 1 ω)]
    · rw [show witMx k = 0 from funext fun _ ↦ ite_eq_right_iff.2 fun h ↦ absurd h hk1]
      exact condSqNorm_zero_le _ _ _ _
  have hMxPrev_bd : ∀ k, condSqNorm (witFiltration k) μR ((0 : ℕ → ℝ → ℝ) k) ≤ᵐ[μR] fun ω ↦
      (√(∫ ξ, ‖(0 : ℝ) + ξ‖ ^ 2 ∂μR) +
        ‖witX (k - 1) ω‖ * √(∫ ξ, l ξ ^ 2 ∂μR)) ^ 2 / (N k : ℝ) := fun k ↦ by
    change condSqNorm (witFiltration k) μR (0 : ℝ → ℝ) ≤ᵐ[μR] _
    exact condSqNorm_zero_le _ _ _ _
  have hMy_bd : ∀ k, condSqNorm (𝒢 k) μR ((0 : ℕ → ℝ → ℝ) k) ≤ᵐ[μR] fun ω ↦
      (√(∫ ξ, ‖(0 : ℝ) + ξ‖ ^ 2 ∂μR) + ‖witY k ω‖ * √(∫ ξ, l ξ ^ 2 ∂μR)) ^ 2 / (N k : ℝ) :=
    fun k ↦ by
      change condSqNorm (𝒢 k) μR (0 : ℝ → ℝ) ≤ᵐ[μR] _
      exact condSqNorm_zero_le _ _ _ _
  have hsum : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) * (k : ℝ) *
      √(Real.log (Real.log (min (N k) (min (N k) (N k)) : ℝ)) /
        (min (N k) (min (N k) (N k)) : ℝ))) :=
    (summable_k_mul_sqrt_log_log_div_pow_six.mul_left (1 / 4)).congr fun k ↦ by
      simp only [min_self, N]; ring
  have hsum_prev : Summable (fun k : ℕ ↦ s (k - 1) * (k : ℝ) *
      √(Real.log (Real.log (min (N k) (min (N k) (N k)) : ℝ)) /
        (min (N k) (min (N k) (N k)) : ℝ))) :=
    (summable_k_mul_sqrt_log_log_div_pow_six.mul_left (1 / 4)).congr fun k ↦ by
      simp only [min_self, N, s]; ring
  have hx_bdd : ∀ᵐ ω ∂μR, ∃ R : ℝ, ∀ k : ℕ, ‖witX k ω‖ ≤ R := ae_of_all μR fun ω ↦ by
    have hdet : DetSepErrorSummable s (fun k ↦ witMx k ω) 0 0 :=
      detSepErrorSummable_iff.2 ⟨summable_of_ne_finset_zero (s := {1}) fun k hk ↦ by
        simp [witMx, show k ≠ 1 by simpa using hk],
        by simp [summable_zero], by simp [summable_zero]⟩
    obtain ⟨C, _, hC⟩ := pathwise_iterates_norm_bdd_of_eta (xStar := (0 : ℝ)) hprob
      ((hl_eq ▸ hhalg).toIsPathwiseIGAHD ω) hdet (by norm_num : (3 : ℝ) < 4) (fun _ ↦ rfl)
      ⟨by norm_num, by norm_num⟩ (fun _ ↦ rfl)
      (mem_argminSet_iff_forall_le.2 fun z ↦ by norm_num; positivity)
    exact ⟨C, fun k ↦ by simpa only [sub_zero] using hC k⟩
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9⟩ :=
    stoch_iterate_convergence_const_step hpop hmin hhalg (by norm_num : (3 : ℝ) < 4)
      (fun _ ↦ rfl) ⟨by norm_num, by norm_num⟩ (fun _ ↦ rfl) hN_pos hN_pos hN_pos hN_ge
      hMx_bd hMxPrev_bd hMy_bd hsum hx_bdd
  refine ⟨ℝ, ℝ, mR, mR, μR, μR, inferInstance, inferInstance,
    fun z ξ ↦ z ^ 2 / 2 + ξ * z, fun z ξ ↦ z + ξ, fun z ↦ z ^ 2 / 2, id, l, witFiltration, 𝒢,
    witX, witY, fun k ω ↦ witX k ω + witMx k ω, fun k ω ↦ witX (k - 1) ω, witY, witMx, 0, 0,
    s, β, N, N, N, ?_, ?_, ⟨1, by simp [witMx]⟩, ?_, ?_, ?_, hpop, h0, hmin, hhalg,
    by norm_num, fun _ ↦ rfl, ⟨by norm_num, by norm_num⟩, fun _ ↦ rfl,
    fun k ↦ ⟨hN_pos k, hN_pos k, hN_pos k⟩, hN_ge, hMx_bd, hMxPrev_bd, hMy_bd, hsum, hsum_prev,
    hx_bdd, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9⟩
  · intro hf; have := congrFun hf 1; norm_num at this
  · intro ω; norm_num [witX, witPair]
  · rw [hint_sq]; norm_num
  · intro ω; rw [condStd_apply, hcondSq_mx1 ω]; positivity
  · rw [hgrad0_sq, Real.sqrt_one]; exact one_pos

end NontrivialStochWitness

end Papers.arxiv_2509_19561

end
