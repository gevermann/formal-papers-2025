module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Dilcher, Christophe Vignat, "Further
   Classes of Series Involving Central Binomial Coefficients", arXiv:2511.00109,
   https://arxiv.org/abs/2511.00109v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.NumberTheory.SelbergClass.HurwitzChebyshev
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2511_00109.BellPolygamma
public import Papers.arxiv_2511_00109.LinearZeta

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Papers.arxiv_2511_00109.Basic
import Papers.arxiv_2511_00109.BellSeries
import Papers.arxiv_2511_00109.BetaVariants
import Papers.arxiv_2511_00109.MissingAndPowers
import Papers.arxiv_2511_00109.SquaresAndCubes
import Papers.arxiv_2511_00109.TransformIntegrals

/-!
# Confirmed Source Discrepancy Counterexamples (`arXiv:2511.00109v1`)

This module proves genuine-carrier counterexamples under all standing and local assumptions of
`further6.tex` (`arXiv:2511.00109v1`) for every mathematically
false printed equation, coefficient, or omitted convergence domain in the paper, together with
pointers to the sharp corrected theorems formalized elsewhere in `Papers.arxiv_2511_00109`. All
proofs hold under standard Lean axioms.

## Counterexamples formalized

1. **Equation `(2.4)` (`further6.tex`, line 179)**: `erratum_eq_2_4_rhs_false` (printed Beta
   evaluation uses $\Gamma(\frac{z}{2} - \frac{1}{2}) / (2\Gamma(\frac{1}{2} + 1))$ instead of
   $\Gamma(\frac{z}{2} + \frac{1}{2}) / (2\Gamma(\frac{z}{2} + 1))$; repaired in
   `Basic.integral_rpow_div_sqrt_one_sub_sq`).
2. **Equations `(3.2)` (`line 275`) and `(5.12)` (`line 756`)**:
   `erratum_eq_3_2_harmonic_zero_false`, `erratum_eq_5_12_genHarmonic_zero_false`, and
   `erratum_eq_5_12_lemma_5_2_false` (printed definitions $H_0 := 1$ and $H_0^{(k)} := 1$
   contradict `(3.5)`, `(5.15)`, and `(5.20)` at $m = 0$; repaired by `harmonic 0 = 0` and
   `Harmonic.genHarmonic 0 k = 0`).
3. **Equation `(4.22)` (`line 595`)**: `erratum_eq_4_22_punctured_nhd_false` (evaluating `(4.15)` at
   $z = -2\mu$ omits the regular term $(\psi(\frac{1}{2} - \mu)^2 + \psi'(\frac{1}{2} - \mu)) /
   \Gamma(1 - \mu)$ that vanishes only in the limit $\mu \to m$; repaired in
   `SquaresAndCubes.gamma_digamma_polygamma_ratio_neg_two_mul_eq`).
4. **Equation `(5.2)` (`line 640`)**: `erratum_eq_5_2_bell_missing_factorial_false` (printed
   multinomial coefficient omits the factorial on $j_1$, producing division by $0$ at $j_1 = 0$
   and an incorrect value even over nonzero-$j_1$ partitions; repaired in
   `BellPolygamma.completeBellPoly_eq_factorial_mul_sum_field`).
5. **Equation `(5.8)` (`lines 710–711`)**: `erratum_eq_5_8_log_sign_false` (printed
   $+\log\Gamma(\frac{z+w+2}{2})$ should be $-\log\Gamma(\frac{z+w+2}{2})$).
6. **Section 5 Remark (`lines 915, 925`)**: `erratum_sec5_remark_bellOne_false` and
   `erratum_sec5_remark_bellZero_false` (printed linear-in-zeta coefficients $(j - 1)/2^j$ and
   $\pi/8$ differ from the true coefficients $(1 - 2^{1-j})/j$ and $(\pi/2)(1 - 2^{1-j})/j$;
   repaired in `LinearZeta` and `BellSeries`).
7. **Equation `(6.1)` (`lines 940–946`, Boyadzhiev)**: `erratum_eq_6_1_boyadzhiev_false` (the
   right-hand series can diverge for $|z| < 1$ when $\|2z / (z + 1)\| \ge 1$; repaired in
   `TransformIntegrals.hasSum_boyadzhiev`).
8. **Theorem 6.1 (`(6.2)`, `lines 953–957`) and Theorem 6.3 (`(6.7)`, `lines 1029–1033`)**:
   `erratum_thm_6_1_false` and `erratum_thm_6_3_false` (omitted convergence hypotheses $|z| \le 1$
   resp. $|z| < |2k + w|$; repaired in `IntegralReps` and `BetaVariants`).
9. **Subsection 7.4 Example 1 (`lines 1169–1170`)**: `erratum_sec7_4_ex1_false` (printed rational
   term $-4/9$ should be $-16/9$; repaired in
   `BetaVariants.hasSum_centralBinom_div_succ_sq_mul_two_mul_sub_one`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators Nat Real

namespace Papers.arxiv_2511_00109

/-! ### Private Helpers -/

private lemma not_summable_of_one_le_norm {f : ℕ → ℂ} {N : ℕ} (hf : ∀ n, N ≤ n → 1 ≤ ‖f n‖) :
    ¬ Summable f := by
  intro hs
  have ht : Tendsto (fun n : ℕ ↦ ‖f n‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hs.tendsto_atTop_zero.norm
  obtain ⟨n, hnN, hn1⟩ := ((eventually_ge_atTop N).and (ht (Iio_mem_nhds one_pos))).exists
  exact (not_le_of_gt hn1) (hf n hnN)

private lemma two_mul_add_one_le_centralBinom {k : ℕ} (hk : 2 ≤ k) :
    2 * k + 1 ≤ Nat.centralBinom k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep := Nat.succ_mul_centralBinom_succ k
    have hmul : (k + 1) * (2 * Nat.centralBinom k) ≤ (k + 1) * Nat.centralBinom (k + 1) := by
      rw [hstep]
      have hk2 : 2 * (k + 1) ≤ 2 * (2 * k + 1) := by omega
      calc (k + 1) * (2 * Nat.centralBinom k)
          = 2 * (k + 1) * Nat.centralBinom k := by ring
        _ ≤ 2 * (2 * k + 1) * Nat.centralBinom k := Nat.mul_le_mul_right _ hk2
    have h2 : 2 * Nat.centralBinom k ≤ Nat.centralBinom (k + 1) :=
      Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)
    omega

private lemma neg_one_half_add_nat_ne_zero (n : ℕ) : (-1 / 2 : ℂ) + (n : ℂ) ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.neg_re, Complex.one_re,
    Complex.natCast_re, Complex.zero_re] at hr
  have h2 : (2 * (n : ℤ) - 1 : ℝ) = 0 := by push_cast; linarith
  have hZ : 2 * (n : ℤ) - 1 = 0 := by exact_mod_cast h2
  omega

private lemma complex_polygamma_one_neg_one_half :
    Complex.polygamma 1 (-1 / 2 : ℂ) = (Real.pi : ℂ) ^ 2 / 2 + 4 := by
  have hev : (fun w : ℂ ↦ Complex.polygamma 0 (w + 1)) =ᶠ[𝓝 (-1 / 2 : ℂ)]
      fun w : ℂ ↦ Complex.polygamma 0 w + w⁻¹ := by
    filter_upwards [Complex.isOpen_forall_add_natCast_ne_zero.mem_nhds
      neg_one_half_add_nat_ne_zero] with w hw
    have hne : ∀ m : ℕ, w ≠ -(m : ℂ) := fun m h ↦ hw m (by linear_combination h)
    simpa only [Complex.polygamma_zero] using Complex.digamma_apply_add_one w hne
  have hd_lhs : HasDerivAt (fun w : ℂ ↦ Complex.polygamma 0 (w + 1))
      (Complex.polygamma 1 (1 / 2 : ℂ)) (-1 / 2 : ℂ) := by
    have h12 : ∀ n : ℕ, (1 / 2 : ℂ) + (n : ℂ) ≠ 0 := fun n h ↦ by
      have hcast : (1 / 2 : ℂ) + (n : ℂ) = (((1 / 2 + (n : ℝ) : ℝ) : ℂ)) := by push_cast; ring
      rw [hcast, Complex.ofReal_eq_zero] at h
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlin : HasDerivAt (fun w : ℂ ↦ w + 1) 1 (-1 / 2 : ℂ) := (hasDerivAt_id _).add_const 1
    have hpg : HasDerivAt (Complex.polygamma 0) (Complex.polygamma 1 (1 / 2 : ℂ)) (1 / 2 : ℂ) := by
      rw [Complex.polygamma_succ]
      exact (Complex.differentiableAt_polygamma 0 h12).hasDerivAt
    simpa only [Function.comp_def, mul_one] using
      hpg.comp_of_eq (-1 / 2 : ℂ) hlin (by norm_num : (1 / 2 : ℂ) = -1 / 2 + 1)
  have hd_rhs : HasDerivAt (fun w : ℂ ↦ Complex.polygamma 0 w + w⁻¹)
      (Complex.polygamma 1 (-1 / 2 : ℂ) - 4) (-1 / 2 : ℂ) := by
    have hpg : HasDerivAt (Complex.polygamma 0) (Complex.polygamma 1 (-1 / 2 : ℂ))
        (-1 / 2 : ℂ) := by
      rw [Complex.polygamma_succ]
      exact (Complex.differentiableAt_polygamma 0 neg_one_half_add_nat_ne_zero).hasDerivAt
    have hinv : HasDerivAt (fun w : ℂ ↦ w⁻¹) (-((-1 / 2 : ℂ) ^ 2)⁻¹) (-1 / 2 : ℂ) :=
      hasDerivAt_inv (by norm_num : (-1 / 2 : ℂ) ≠ 0)
    refine (hpg.add hinv).congr_deriv ?_
    norm_num; ring
  have heq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  have hp12 : Complex.polygamma 1 (1 / 2 : ℂ) = (Real.pi : ℂ) ^ 2 / 2 := by
    have hne : ∀ n : ℕ, (((1 / 2 : ℝ) : ℂ) + (n : ℂ)) ≠ 0 := fun n h ↦ by
      have hcast : (((1 / 2 : ℝ) : ℂ) + (n : ℂ)) = (((1 / 2 + (n : ℝ) : ℝ) : ℂ)) := by
        push_cast; ring
      rw [hcast, Complex.ofReal_eq_zero] at h
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hc := Complex.polygamma_ofReal 1 hne
    rw [show (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) by norm_num] at hc
    rw [hc, Real.polygamma_one_one_half]
    push_cast
    rfl
  rw [hp12] at heq
  linear_combination -heq

/-! ### Counterexamples to False Source Claims (`arXiv:2511.00109v1`) -/

/-- **Erratum 1 (`further6.tex` eq. `(2.4)`, line 179)**: the printed RHS replaces `z/2 + 1/2` by
`z/2 - 1/2` and `z/2 + 1` by `1/2 + 1`, failing at `z = 2` (where `-1 < z` and `0 < z/2 - 1/2`,
so all Gamma arguments are strictly positive). -/
theorem erratum_eq_2_4_rhs_false :
    ∃ z : ℝ, -1 < z ∧ 0 < z / 2 - 1 / 2 ∧
      ∫ t in Ioo (0 : ℝ) 1, t ^ z / Real.sqrt (1 - t ^ 2) ≠
        Real.Gamma (z / 2 - 1 / 2) * Real.Gamma (1 / 2) / (2 * Real.Gamma (1 / 2 + 1)) := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  rw [integral_rpow_div_sqrt_one_sub_sq (by norm_num : (-1 : ℝ) < 2)]
  have hG12 : Real.Gamma (1 / 2 : ℝ) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  have hG32 : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG12]
    ring
  have hG2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hpisq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  rw [show ((2 : ℝ) + 1) / 2 = 3 / 2 by norm_num, show ((2 : ℝ) + 2) / 2 = 2 by norm_num,
    show (2 : ℝ) / 2 - 1 / 2 = 1 / 2 by norm_num, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
    hG12, hG32, hG2]
  have hlhs : Real.sqrt Real.pi / 2 * (Real.sqrt Real.pi / 2) / 1 = Real.pi / 4 := by
    calc Real.sqrt Real.pi / 2 * (Real.sqrt Real.pi / 2) / 1
        = (Real.sqrt Real.pi * Real.sqrt Real.pi) / 4 := by ring
      _ = Real.pi / 4 := by rw [hpisq]
  have hrhs : Real.sqrt Real.pi * Real.sqrt Real.pi / (2 * (Real.sqrt Real.pi / 2)) =
      Real.sqrt Real.pi := by
    field_simp [hsqrt_ne]
  rw [hlhs, hrhs]
  have hpi4 : Real.pi / 4 < 1 := by linarith [Real.pi_lt_four]
  have hpi1 : 1 < Real.sqrt Real.pi := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three])
  linarith

/-- **Erratum 2a (`further6.tex` eq. `(3.2)`, line 275)**: defining $H_0 := 1$ contradicts
`(3.5)` ($\psi(m + 1) = H_m - \gamma$) at $m = 0$. -/
theorem erratum_eq_3_2_harmonic_zero_false :
    ∀ H₀ : ℝ, H₀ = 1 →
      Real.digamma ((0 : ℕ) + 1 : ℝ) ≠ H₀ - Real.eulerMascheroniConstant := by
  rintro H₀ rfl
  rw [real_digamma_nat_add_one 0, harmonic_zero, Rat.cast_zero]
  linarith

/-- **Erratum 2b (`further6.tex` eq. `(5.12)`, line 756)**: defining $H_0^{(k)} := 1$ contradicts
`(5.20)` ($\zeta(k, m + 1) = \zeta(k) - H_m^{(k)}$) at $m = 0, k = 2$. -/
theorem erratum_eq_5_12_genHarmonic_zero_false :
    ∀ H₀ : ℝ, H₀ = 1 →
      SelbergClass.hurwitzZetaNat 2 ((0 : ℕ) + 1 : ℂ) ≠ riemannZeta 2 - (H₀ : ℂ) := by
  rintro H₀ rfl
  have h := hurwitzZetaNat_nat_add_one (by decide : 2 ≤ 2) 0
  rw [Harmonic.genHarmonic_zero_left, Complex.ofReal_zero, sub_zero] at h
  simp only [Nat.cast_zero, zero_add] at h ⊢
  rw [h, Complex.ofReal_one]
  intro heq
  have hz2 : riemannZeta ((2 : ℕ) : ℂ) = riemannZeta 2 := by norm_num
  rw [hz2] at heq
  have h0 : (0 : ℂ) = 1 := by linear_combination -heq
  norm_num at h0

/-- **Erratum 2c (`further6.tex` eq. `(5.12)`, line 756)**: defining $H_0^{(k)} := 1$ also
contradicts Lemma 5.2 `(5.15)` at $m = 0, k = 2$. -/
theorem erratum_eq_5_12_lemma_5_2_false :
    ∀ H₀ : ℝ, H₀ = 1 →
      (-1 : ℂ) ^ 2 * gDeriv 2 (2 * ((0 : ℕ) : ℂ)) / ((2 - 1).factorial : ℂ) ≠
        (1 - (2 : ℂ) ^ (1 - (2 : ℤ))) * riemannZeta 2 +
          (2 : ℂ) ^ (1 - (2 : ℤ)) * (H₀ : ℂ) - (H₀ : ℂ) := by
  rintro H₀ rfl
  have h := gDeriv_two_mul (by decide : 2 ≤ 2) 0
  rw [Harmonic.genHarmonic_zero_left, Complex.ofReal_zero] at h
  simp only [Nat.cast_zero, mul_zero, sub_zero] at h ⊢
  rw [h, Complex.ofReal_one]
  intro heq
  have hz2 : riemannZeta ((2 : ℕ) : ℂ) = riemannZeta 2 := by norm_num
  rw [hz2] at heq
  have h2 : (2 : ℂ) ^ (1 - (2 : ℤ)) = (1 / 2 : ℂ) := by norm_num
  rw [h2] at heq
  have h0 : (0 : ℂ) = (-1 / 2 : ℂ) := by linear_combination heq
  norm_num at h0

/-- **Erratum 3 (`further6.tex` eq. `(4.22)`, lines 593–598)**: substituting $z = -2\mu$ into the
RHS of `(4.15)` omits $(\psi(\frac{1}{2} - \mu)^2 + \psi'(\frac{1}{2} - \mu)) / \Gamma(1 - \mu)$
prematurely, so `(4.22)` is false on every punctured neighborhood of $m = 1$. -/
theorem erratum_eq_4_22_punctured_nhd_false :
    ∀ δ : ℝ, 0 < δ → ∃ μ : ℝ, μ ≠ 1 ∧ |μ - 1| < δ ∧
      (∀ n : ℕ, (-2 * (μ : ℂ) + 1) / 2 + (n : ℂ) ≠ 0) ∧
      (∀ n : ℕ, (-2 * (μ : ℂ) + 2) / 2 + (n : ℂ) ≠ 0) ∧
      (Real.sqrt Real.pi : ℂ) / 16 *
          (Complex.Gamma ((-2 * (μ : ℂ) + 1) / 2) / Complex.Gamma ((-2 * (μ : ℂ) + 2) / 2)) *
          ((Complex.digamma ((-2 * (μ : ℂ) + 1) / 2) -
            Complex.digamma ((-2 * (μ : ℂ) + 2) / 2)) ^ 2 +
            Complex.polygamma 1 ((-2 * (μ : ℂ) + 1) / 2) -
            Complex.polygamma 1 ((-2 * (μ : ℂ) + 2) / 2)) ≠
        (Real.sqrt Real.pi : ℂ) / 16 * Complex.Gamma (1 / 2 - (μ : ℂ)) *
          (-2 * Complex.digamma (1 / 2 - (μ : ℂ)) *
            (Complex.digamma (1 - (μ : ℂ)) / Complex.Gamma (1 - (μ : ℂ))) +
            (Complex.digamma (1 - (μ : ℂ)) ^ 2 - Complex.polygamma 1 (1 - (μ : ℂ))) /
              Complex.Gamma (1 - (μ : ℂ))) := by
  intro δ hδ
  let g : ℂ → ℂ := fun u ↦
    Complex.digamma (1 / 2 - u) ^ 2 + Complex.polygamma 1 (1 / 2 - u)
  have hg_cont : ContinuousAt g (1 : ℂ) := by
    have hlin : ContinuousAt (fun u : ℂ ↦ 1 / 2 - u) (1 : ℂ) :=
      continuousAt_const.sub continuousAt_id
    have hdig : ContinuousAt (Complex.digamma : ℂ → ℂ) (-1 / 2 : ℂ) := by
      have heq : (Complex.digamma : ℂ → ℂ) = Complex.polygamma 0 :=
        funext fun z ↦ (Complex.polygamma_zero z).symm
      rw [heq]
      exact (Complex.differentiableAt_polygamma 0 neg_one_half_add_nat_ne_zero).continuousAt
    have hpg : ContinuousAt (Complex.polygamma 1) (-1 / 2 : ℂ) :=
      (Complex.differentiableAt_polygamma 1 neg_one_half_add_nat_ne_zero).continuousAt
    have hlin_eq : (1 / 2 : ℂ) - (1 : ℂ) = (-1 / 2 : ℂ) := by norm_num
    exact ((hdig.comp_of_eq hlin hlin_eq).pow 2).add (hpg.comp_of_eq hlin hlin_eq)
  have hg1_ne : g (1 : ℂ) ≠ 0 := by
    have hdig : Complex.digamma (-1 / 2 : ℂ) =
        ((-2 * Real.log 2 - Real.eulerMascheroniConstant + 2 : ℝ) : ℂ) := by
      have h := digamma_nat_add_one_half 0
      simp only [Nat.cast_zero, zero_add, mul_zero, harmonic_zero, Rat.cast_zero,
        sub_zero] at h
      have hadd := Complex.digamma_apply_add_one (-1 / 2 : ℂ) fun m hm ↦
        neg_one_half_add_nat_ne_zero m (by linear_combination hm)
      rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, h] at hadd
      have hsub : Complex.digamma (-1 / 2 : ℂ) =
          -2 * (Real.log 2 : ℂ) - (Real.eulerMascheroniConstant : ℂ) + 2 := by
        have hinv : (-1 / 2 : ℂ)⁻¹ = -2 := by norm_num
        rw [hinv] at hadd
        linear_combination -hadd
      push_cast
      exact hsub
    have hre : (g (1 : ℂ)).re =
        (-2 * Real.log 2 - Real.eulerMascheroniConstant + 2) ^ 2 + Real.pi ^ 2 / 2 + 4 := by
      simp only [g, show (1 / 2 : ℂ) - 1 = (-1 / 2 : ℂ) by norm_num, hdig,
        complex_polygamma_one_neg_one_half]
      rw [← Complex.ofReal_pow, show ((Real.pi : ℂ) ^ 2 / 2 + 4 : ℂ) =
        (((Real.pi ^ 2 / 2 + 4 : ℝ) : ℂ)) by push_cast; rfl, ← Complex.ofReal_add,
        Complex.ofReal_re]
      ring
    intro h0
    have hr0 := congrArg Complex.re h0
    rw [Complex.zero_re, hre] at hr0
    have hsq1 : 0 ≤ (-2 * Real.log 2 - Real.eulerMascheroniConstant + 2) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ Real.pi ^ 2 / 2 := by positivity
    linarith
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.continuousAt_iff.mp hg_cont (‖g (1 : ℂ)‖) (norm_pos_iff.mpr hg1_ne)
  let ε : ℝ := min (min (δ / 2) (r / 2)) (1 / 4)
  have hε_pos : 0 < ε := by positivity
  have hε_half : ε ≤ 1 / 4 := min_le_right _ _
  have hε_r : ε < r := by
    have h1 : ε ≤ r / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hε_δ : ε < δ := by
    have h1 : ε ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  refine ⟨1 - ε, by linarith, by simpa [abs_of_pos hε_pos] using hε_δ, ?_, ?_, ?_⟩
  · intro n h
    have hcast : (-2 * ((1 - ε : ℝ) : ℂ) + 1) / 2 + (n : ℂ) =
        (((-2 * (1 - ε) + 1) / 2 + (n : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_eq_zero] at h
    cases n with
    | zero => simp only [Nat.cast_zero] at h; linarith
    | succ m =>
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      rw [Nat.cast_succ] at h; linarith
  · intro n h
    have hcast : (-2 * ((1 - ε : ℝ) : ℂ) + 2) / 2 + (n : ℂ) =
        (((-2 * (1 - ε) + 2) / 2 + (n : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_eq_zero] at h
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  · rw [gamma_digamma_polygamma_ratio_neg_two_mul_eq ((1 - ε : ℝ) : ℂ)]
    intro hdiff
    have hterm_zero :
        (Real.sqrt Real.pi : ℂ) / 16 * Complex.Gamma (1 / 2 - ((1 - ε : ℝ) : ℂ)) *
          (g ((1 - ε : ℝ) : ℂ) / Complex.Gamma (1 - ((1 - ε : ℝ) : ℂ))) = 0 := by
      dsimp [g]
      linear_combination hdiff
    have hsqrt_ne : (Real.sqrt Real.pi : ℂ) / 16 ≠ 0 :=
      div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)) (by norm_num)
    have hGh_ne : Complex.Gamma (1 / 2 - ((1 - ε : ℝ) : ℂ)) ≠ 0 := by
      apply Complex.Gamma_ne_zero
      intro n h
      have hcast : (1 / 2 - ((1 - ε : ℝ) : ℂ)) + (n : ℂ) =
          (((1 / 2 - (1 - ε) + (n : ℝ) : ℝ) : ℂ)) := by
        push_cast; ring
      have h1 : (1 / 2 - ((1 - ε : ℝ) : ℂ)) + (n : ℂ) = 0 := by linear_combination h
      rw [hcast, Complex.ofReal_eq_zero] at h1
      cases n with
      | zero => simp only [Nat.cast_zero] at h1; linarith
      | succ m =>
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        rw [Nat.cast_succ] at h1; linarith
    have hG1_ne : Complex.Gamma (1 - ((1 - ε : ℝ) : ℂ)) ≠ 0 := by
      apply Complex.Gamma_ne_zero_of_re_pos
      simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
      linarith
    have hg_ne : g ((1 - ε : ℝ) : ℂ) ≠ 0 := by
      have hdist : dist (((1 - ε : ℝ) : ℂ)) (1 : ℂ) < r := by
        rw [Complex.dist_eq, show (((1 - ε : ℝ) : ℂ)) - 1 = ((-ε : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hε_pos]
        exact hε_r
      have hnorm := hr_ball hdist
      rw [Complex.dist_eq] at hnorm
      intro hg0
      rw [hg0, zero_sub, norm_neg] at hnorm
      exact (lt_irrefl _) hnorm
    exact mul_ne_zero (mul_ne_zero hsqrt_ne hGh_ne) (div_ne_zero hg_ne hG1_ne) hterm_zero

/-- **Erratum 4 (`further6.tex` eq. `(5.2)`, line 640)**: omitting the factorial on `j₁` both
causes division by zero at `j₁ = 0` (`(0, 0, 1)`) and yields the wrong value `2 ≠ 1` even on
nonzero-`j₁` partitions at `n = 3`, `x = (1, 0, 0, ...)`. -/
theorem erratum_eq_5_2_bell_missing_factorial_false :
    let part :=
      (Fintype.piFinset fun i : Finset.Icc 1 3 ↦ Finset.range (3 / i.1 + 1)).filter
        (fun l ↦ ∑ i : Finset.Icc 1 3, i.1 * l i = 3)
    let x : ℕ → ℚ := fun i ↦ if i = 1 then 1 else 0
    (∃ l ∈ part, l ⟨1, by decide⟩ = 0) ∧
      ((3 : ℕ).factorial : ℚ) *
          ∑ l ∈ part.filter (fun l ↦ l ⟨1, by decide⟩ ≠ 0),
            ((l ⟨1, by decide⟩ : ℚ) *
                ((l ⟨2, by decide⟩).factorial : ℚ) *
                ((l ⟨3, by decide⟩).factorial : ℚ))⁻¹ *
              ∏ i : Finset.Icc 1 3, (x i.1 / (i.1.factorial : ℚ)) ^ l i ≠
        Combinatorics.completeBellPoly 3 x := by
  intro part x
  let l0 : Finset.Icc 1 3 → ℕ := fun i ↦ if i.1 = 3 then 1 else 0
  let l3 : Finset.Icc 1 3 → ℕ := fun i ↦ if i.1 = 1 then 3 else 0
  have hl0_mem : l0 ∈ part := by decide
  have hl0_1 : l0 ⟨1, by decide⟩ = 0 := rfl
  refine ⟨⟨l0, hl0_mem, hl0_1⟩, ?_⟩
  have huniv : (Finset.univ : Finset (Finset.Icc 1 3)) =
      {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
  have hl3_mem : l3 ∈ part.filter (fun l ↦ l ⟨1, by decide⟩ ≠ 0) := by decide
  have hsum_single :
      ∑ l ∈ part.filter (fun l ↦ l ⟨1, by decide⟩ ≠ 0),
          ((l ⟨1, by decide⟩ : ℚ) *
              ((l ⟨2, by decide⟩).factorial : ℚ) *
              ((l ⟨3, by decide⟩).factorial : ℚ))⁻¹ *
            ∏ i : Finset.Icc 1 3, (x i.1 / (i.1.factorial : ℚ)) ^ l i =
        ((l3 ⟨1, by decide⟩ : ℚ) *
            ((l3 ⟨2, by decide⟩).factorial : ℚ) *
            ((l3 ⟨3, by decide⟩).factorial : ℚ))⁻¹ *
          ∏ i : Finset.Icc 1 3, (x i.1 / (i.1.factorial : ℚ)) ^ l3 i := by
    refine Finset.sum_eq_single l3 ?_ fun hnot ↦ absurd hl3_mem hnot
    intro l hl hne
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, part] at hl
    rcases hl with ⟨⟨_, hsum⟩, h1ne⟩
    have hsum_exp :
        1 * l ⟨1, by decide⟩ + 2 * l ⟨2, by decide⟩ + 3 * l ⟨3, by decide⟩ = 3 := by
      calc 1 * l ⟨1, by decide⟩ + 2 * l ⟨2, by decide⟩ + 3 * l ⟨3, by decide⟩
          = ∑ i : Finset.Icc 1 3, i.1 * l i := by
            rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
              Finset.sum_singleton]
            ring
        _ = 3 := hsum
    have h3_zero : l ⟨3, by decide⟩ = 0 := by omega
    by_cases h2_zero : l ⟨2, by decide⟩ = 0
    · exfalso
      apply hne
      ext ⟨i, hi⟩
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hi3⟩
      have h1_three : l ⟨1, by decide⟩ = 3 := by omega
      interval_cases i
      · exact h1_three
      · exact h2_zero
      · exact h3_zero
    · have hprod_zero :
          ∏ i : Finset.Icc 1 3, (x i.1 / (i.1.factorial : ℚ)) ^ l i = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨2, by decide⟩ : Finset.Icc 1 3)) ?_
        have hx2 : x 2 = 0 := by simp [x]
        rw [hx2, zero_div, zero_pow h2_zero]
      rw [hprod_zero, mul_zero]
  rw [hsum_single, completeBellPoly_three']
  have hl3_val :
      ((3 : ℕ).factorial : ℚ) *
          (((l3 ⟨1, by decide⟩ : ℚ) *
              ((l3 ⟨2, by decide⟩).factorial : ℚ) *
              ((l3 ⟨3, by decide⟩).factorial : ℚ))⁻¹ *
            ∏ i : Finset.Icc 1 3, (x i.1 / (i.1.factorial : ℚ)) ^ l3 i) = 2 := by
    have hprod_l3 :
        ∏ i : Finset.Icc 1 3, (x i.1 / (i.1.factorial : ℚ)) ^ l3 i = 1 := by
      rw [huniv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton]
      simp [x, l3]
    rw [hprod_l3]
    simp only [l3, ite_true]
    norm_num [Nat.factorial]
  rw [hl3_val]
  have hx_bell : x 1 ^ 3 + 3 * x 1 * x 2 + x 3 = 1 := by simp [x]
  rw [hx_bell]
  norm_num

/-- **Erratum 5 (`further6.tex` eq. `(5.8)`, lines 710–711)**: the printed RHS has
`+ log Γ((z + w + 2)/2)` instead of `- log Γ((z + w + 2)/2)`, failing at `z = 1, w = 0`. -/
theorem erratum_eq_5_8_log_sign_false :
    ∃ z w : ℂ, (∀ n : ℕ, z + w + (n : ℂ) + 1 ≠ 0) ∧
      Complex.log ((Real.sqrt Real.pi : ℂ) *
        Complex.Gamma ((z + w + 1) / 2) / Complex.Gamma ((z + w + 2) / 2)) ≠
      Complex.log (Real.sqrt Real.pi : ℂ) +
        Complex.log (Complex.Gamma ((z + w + 1) / 2)) +
        Complex.log (Complex.Gamma ((z + w + 2) / 2)) := by
  refine ⟨1, 0, fun n h ↦ ?_, ?_⟩
  · have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re, Complex.natCast_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hG1 : Complex.Gamma (((1 : ℂ) + 0 + 1) / 2) = ((1 : ℝ) : ℂ) := by
    rw [show ((1 : ℂ) + 0 + 1) / 2 = 1 by norm_num, Complex.Gamma_one]; rfl
  have hG32 : Complex.Gamma (((1 : ℂ) + 0 + 2) / 2) = ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) := by
    rw [show ((1 : ℂ) + 0 + 2) / 2 = (1 / 2 : ℂ) + 1 by norm_num,
      Complex.Gamma_add_one _ (by norm_num), Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow,
      show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) by norm_num,
      ← Complex.ofReal_cpow Real.pi_pos.le (1 / 2 : ℝ)]
    push_cast; ring
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt2_pos : 0 < Real.sqrt Real.pi / 2 := by positivity
  have harg : (Real.sqrt Real.pi : ℂ) * ((1 : ℝ) : ℂ) / ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) =
      ((2 : ℝ) : ℂ) := by
    have hne : (Real.sqrt Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
    push_cast
    field_simp [hne]
  rw [hG1, hG32, harg, Complex.ofReal_one, Complex.log_one, add_zero,
    ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2),
    ← Complex.ofReal_log hsqrt_pos.le,
    ← Complex.ofReal_log hsqrt2_pos.le, ← Complex.ofReal_add,
    ← Real.log_mul hsqrt_pos.ne' hsqrt2_pos.ne']
  have hprod : Real.sqrt Real.pi * (Real.sqrt Real.pi / 2) = Real.pi / 2 := by
    calc Real.sqrt Real.pi * (Real.sqrt Real.pi / 2)
        = (Real.sqrt Real.pi * Real.sqrt Real.pi) / 2 := by ring
      _ = Real.pi / 2 := by rw [Real.mul_self_sqrt Real.pi_pos.le]
  rw [hprod]
  intro heq
  have hre := congrArg Complex.re heq
  simp only [Complex.ofReal_re] at hre
  have hlt : Real.log (Real.pi / 2) < Real.log 2 :=
    Real.log_lt_log (by positivity) (by linarith [Real.pi_lt_four])
  linarith

/-- **Erratum 6a (`further6.tex` Section 5 Remark, line 915)**: the printed linear-in-zeta
coefficient `-(j - 1) / 2^j` differs from `-(1 - 2^(1 - j)) / j` at `p = 4, j = 4, i = 0`
(`-7 / 32 ≠ -3 / 16`). -/
theorem erratum_sec5_remark_bellOne_false :
    (bellOneCoeffPoly 4).coeff (Finsupp.single none 0 + Finsupp.single (some 4) 1) ≠
      -((4 : ℚ) - 1) / 2 ^ 4 * ((-1 : ℚ) ^ 0 / ((0 : ℕ).factorial : ℚ)) := by
  rw [coeff_linear_zeta_bellOne 4 4 0 (by decide) (by decide) (by decide)]
  norm_num

/-- **Erratum 6b (`further6.tex` Section 5 Remark, line 925)**: the printed linear-in-zeta
coefficient `π / 8` differs from `(π / 2) * (1 - 2^(1 - j)) / j` at `p = 4, j = 4`
(`7π / 64 ≠ π / 8`). -/
theorem erratum_sec5_remark_bellZero_false :
    (Real.pi / 2) *
        ((bellZeroCoeffPoly 4).coeff (Finsupp.single none 0 + Finsupp.single (some 4) 1) : ℝ) ≠
      Real.pi / 8 * ((0 : ℕ).factorial : ℝ)⁻¹ := by
  rw [coeff_linear_zeta_bellZero 4 4 (by decide) (by decide)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  norm_num [Nat.factorial]
  intro h
  exact hpi (by linarith)

/-- **Erratum 7 (`further6.tex` eq. `(6.1)`, lines 940–946)**: Boyadzhiev's RHS series fails to
converge under `‖z‖ < 1` alone (at `z = -2 / 3`, `a_k = 1`, where `‖2z / (z + 1)‖ = 4 ≥ 1`). -/
theorem erratum_eq_6_1_boyadzhiev_false :
    ∃ (a : ℕ → ℂ) (M : ℝ) (z : ℂ), (∀ k, ‖a k‖ ≤ M) ∧ ‖z‖ < 1 ∧ z + 1 ≠ 0 ∧
      ¬ Summable (fun n : ℕ ↦ (z / (z + 1)) ^ n * (Real.centralBinomHalf n : ℂ) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * a k) ∧
      ∀ L : ℂ, ¬ HasSum (fun n : ℕ ↦ (z / (z + 1)) ^ n * (Real.centralBinomHalf n : ℂ) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * a k) L := by
  refine ⟨fun _ ↦ 1, 1, (-2 / 3 : ℂ), fun _ ↦ by norm_num, by norm_num, by norm_num, ?_⟩
  have hterm : ∀ n : ℕ,
      (((-2 / 3 : ℂ) / ((-2 / 3 : ℂ) + 1)) ^ n * (Real.centralBinomHalf n : ℂ) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (1 : ℂ)) =
        (-1 : ℂ) ^ n * (Nat.centralBinom n : ℂ) := fun n ↦ by
    have hsum : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (1 : ℂ)) = (2 : ℂ) ^ n := by
      simp only [mul_one]
      exact_mod_cast Nat.sum_range_choose n
    have hrat : ((-2 / 3 : ℂ) / ((-2 / 3 : ℂ) + 1)) = (-2 : ℂ) := by norm_num
    rw [hrat, hsum, Real.centralBinomHalf_def]
    push_cast
    have h4 : (-2 : ℂ) ^ n * ((Nat.centralBinom n : ℂ) / (4 : ℂ) ^ n) * (2 : ℂ) ^ n =
        ((-2 : ℂ) * (2 : ℂ) / (4 : ℂ)) ^ n * (Nat.centralBinom n : ℂ) := by
      rw [div_pow, mul_pow]
      ring
    rw [h4, show (-2 : ℂ) * 2 / 4 = -1 by norm_num]
  have hnsum : ¬ Summable (fun n : ℕ ↦
      ((-2 / 3 : ℂ) / ((-2 / 3 : ℂ) + 1)) ^ n * (Real.centralBinomHalf n : ℂ) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (1 : ℂ)) := by
    apply not_summable_of_one_le_norm (N := 0)
    intro n _
    rw [hterm n, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
    exact_mod_cast Nat.centralBinom_pos n
  exact ⟨hnsum, fun L hL ↦ hnsum hL.summable⟩

/-- **Erratum 8a (`further6.tex` Theorem 6.1, `(6.2)`, lines 953–957)**: omitting `|z| ≤ 1` fails
at `p = 0, z = -4` (where `1 - (-4) x^2 ≥ 1 > 0` makes the RHS integral completely well-defined,
yet the LHS diverges). -/
theorem erratum_thm_6_1_false :
    ∃ (p : ℕ) (z : ℂ),
      (∀ x ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ) < 1 - z.re * x ^ 2) ∧
      ¬ Summable (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1) ^ (p + 1)) * z ^ k) ∧
      ∀ L : ℂ, ¬ HasSum (fun k : ℕ ↦
        (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1) ^ (p + 1)) * z ^ k) L := by
  refine ⟨0, (-4 : ℂ), fun x hx ↦ ?_, ?_⟩
  · have hx0 : 0 ≤ x ^ 2 := sq_nonneg x
    simp only [Complex.neg_re, Complex.re_ofNat]
    linarith
  have hterm : ∀ k : ℕ,
      (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * (k : ℂ) + 1) ^ (0 + 1)) * (-4 : ℂ) ^ k =
        (-1 : ℂ) ^ k * ((Nat.centralBinom k : ℂ) / (2 * (k : ℂ) + 1)) := fun k ↦ by
    have h4 : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    rw [zero_add, pow_one, show (-4 : ℂ) = (-1 : ℂ) * 4 by norm_num, mul_pow]
    field_simp [h4]
  have hnsum : ¬ Summable (fun k : ℕ ↦
      (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1) ^ (0 + 1)) * (-4 : ℂ) ^ k) := by
    apply not_summable_of_one_le_norm (N := 2)
    intro k hk
    rw [hterm k, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div,
      Complex.norm_natCast]
    have hden_pos : (0 : ℝ) < ‖2 * (k : ℂ) + 1‖ := by
      have hcast : 2 * (k : ℂ) + 1 = (((2 * (k : ℝ) + 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [hcast, Complex.norm_of_nonneg (by positivity)]
      positivity
    rw [one_le_div hden_pos]
    have hcast : 2 * (k : ℂ) + 1 = (((2 * (k : ℝ) + 1 : ℝ) : ℂ)) := by push_cast; ring
    rw [hcast, Complex.norm_of_nonneg (by positivity)]
    exact_mod_cast two_mul_add_one_le_centralBinom hk
  exact ⟨hnsum, fun L hL ↦ hnsum hL.summable⟩

/-- **Erratum 8b (`further6.tex` Theorem 6.3, `(6.7)`, lines 1029–1033)**: omitting the disc
condition `‖z‖ < ‖2k + w‖` fails at `w = 1, z = -3 / 2` (where `0 < (w - z).re` makes Euler's
Beta RHS finite and nonzero, yet the outer `p`-series diverges). -/
theorem erratum_thm_6_3_false :
    ∃ w z : ℂ, (∀ k : ℕ, 2 * (k : ℂ) + w ≠ 0) ∧ 0 < (w - z).re ∧
      (1 / 2 : ℂ) * Complex.betaIntegral (1 / 2) ((w - z) / 2) ≠ 0 ∧
      ¬ Summable (fun p : ℕ ↦
        (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + w) ^ (p + 1))) * z ^ p) ∧
      ∀ L : ℂ, ¬ HasSum (fun p : ℕ ↦
        (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + w) ^ (p + 1))) * z ^ p) L := by
  refine ⟨(1 : ℂ), (-3 / 2 : ℂ), fun k h ↦ ?_, by norm_num, ?_, ?_⟩
  · have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.natCast_re, Complex.one_re, Complex.zero_re, zero_mul, sub_zero] at hr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · have hre : 0 < (((1 : ℂ) - (-3 / 2 : ℂ)) / 2).re := by norm_num
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) hre]
    have hG1 : Complex.Gamma (1 / 2 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
    have hG2 : Complex.Gamma (((1 : ℂ) - (-3 / 2 : ℂ)) / 2) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos hre
    have hG3 : Complex.Gamma (1 / 2 + ((1 : ℂ) - (-3 / 2 : ℂ)) / 2) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by norm_num)
    exact mul_ne_zero (by norm_num) (div_ne_zero (mul_ne_zero hG1 hG2) hG3)
  · have hinner_ge (p : ℕ) :
        1 ≤ ‖∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * (k : ℂ) + 1) ^ (p + 1))‖ := by
      have hs : Summable fun k : ℕ ↦
          (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * (k : ℝ) + 1) ^ (p + 1)) := by
        simpa [add_zero] using summable_centralBinom_div_pow_real p 0
      have hts : (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * (k : ℂ) + 1) ^ (p + 1))) =
          ((∑' k : ℕ, (Nat.centralBinom k : ℝ) /
            (4 ^ k * (2 * (k : ℝ) + 1) ^ (p + 1)) : ℝ) : ℂ) := by
        have hcs := (Complex.ofRealCLM.hasSum hs.hasSum).tsum_eq
        have hcongr : (fun k : ℕ ↦
            Complex.ofRealCLM ((Nat.centralBinom k : ℝ) /
              (4 ^ k * (2 * (k : ℝ) + 1) ^ (p + 1)))) =
            fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * (k : ℂ) + 1) ^ (p + 1)) := by
          ext k; simp [Complex.ofRealCLM_apply]
        rw [hcongr] at hcs
        simpa only [Complex.ofRealCLM_apply] using hcs
      rw [hts, Complex.norm_real, Real.norm_eq_abs]
      have hterm0 : (Nat.centralBinom 0 : ℝ) / (4 ^ 0 * (2 * ((0 : ℕ) : ℝ) + 1) ^ (p + 1)) =
          1 := by
        simp [Nat.centralBinom]
      have h1_le : 1 ≤ ∑' k : ℕ,
          (Nat.centralBinom k : ℝ) / (4 ^ k * (2 * (k : ℝ) + 1) ^ (p + 1)) := by
        calc (1 : ℝ)
            = (Nat.centralBinom 0 : ℝ) / (4 ^ 0 * (2 * ((0 : ℕ) : ℝ) + 1) ^ (p + 1)) :=
              hterm0.symm
          _ ≤ _ := hs.le_tsum 0 fun k _ ↦ by positivity
      exact h1_le.trans (le_abs_self _)
    have hnsum : ¬ Summable (fun p : ℕ ↦
        (∑' k : ℕ, (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * k + 1) ^ (p + 1))) *
          (-3 / 2 : ℂ) ^ p) := by
      apply not_summable_of_one_le_norm (N := 0)
      intro p _
      rw [norm_mul, norm_pow, show ‖(-3 / 2 : ℂ)‖ = (3 / 2 : ℝ) by norm_num]
      have hpow : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
      exact one_le_mul_of_one_le_of_one_le (hinner_ge p) hpow
    exact ⟨hnsum, fun L hL ↦ hnsum hL.summable⟩

/-- **Erratum 9 (`further6.tex` Subsection 7.4 Example 1, lines 1169–1170)**: evaluating `(6.18)`
at `z = 1, ν = 1` gives `4 log 2 / 3 - 16 / 9`, not the printed `4 log 2 / 3 - 4 / 9`. -/
theorem erratum_sec7_4_ex1_false :
    ∑' k : ℕ, (Nat.centralBinom k : ℝ) / (4 ^ k * ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) - 1)) ≠
      4 * Real.log 2 / 3 - 4 / 9 := by
  rw [tsum_centralBinom_div_succ_sq_mul_two_mul_sub_one]
  intro h
  linarith

end Papers.arxiv_2511_00109

end
