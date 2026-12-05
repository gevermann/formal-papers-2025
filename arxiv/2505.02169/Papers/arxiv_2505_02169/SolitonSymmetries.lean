module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav V. Kravchenko, "Spectral
   parameter power series for Zakharov-Shabat direct and inverse scattering problems",
   arXiv:2505.02169 (v1), https://arxiv.org/abs/2505.02169, DOI:
   https://doi.org/10.1002/mma.11205. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Papers.arxiv_2505_02169.ScatteringData

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Exponential-Decay Helpers, Complex Euler Transformation, and ZS Symmetries

This module provides shared analytic infrastructure used in Section 6 of Vladislav V. Kravchenko,
*Spectral parameter power series for Zakharov-Shabat direct and inverse scattering problems*
(`arXiv:2505.02169v1`), under standard Lean axioms:

1. Hyperbolic and first-moment exponential-decay integrability helpers.
2. `complex_ordinaryHypergeometric_euler_transform`: complex Euler transformation for
   `₂F₁(a, b; c; z)` in the unit disk `‖z‖ < 1`.
3. Spatial-translation and potential-negation symmetries for the Zakharov-Shabat Jost solutions and
   scattering coefficients `a(ρ)` and `b(r)`.
-/

public section

namespace Papers.arxiv_2505_02169

open MeasureTheory Filter Set Complex Finset Polynomial
open scoped Nat Topology

/-! ### 1. Hyperbolic, exponential-moment, and ODE derivative helpers -/

theorem two_le_exp_abs_add_neg (u : ℝ) : Real.exp |u| ≤ 2 * Real.cosh u := by
  rw [Real.cosh_eq, show 2 * ((Real.exp u + Real.exp (-u)) / 2) = Real.exp u + Real.exp (-u) by
    ring]
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]; linarith [Real.exp_pos (-u)]
  · rw [abs_of_nonpos hu]; linarith [Real.exp_pos u]

theorem inv_cosh_le_two_exp_neg_abs (u : ℝ) : (Real.cosh u)⁻¹ ≤ 2 * Real.exp (-|u|) := by
  have hpos : 0 < Real.cosh u := Real.cosh_pos u
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos |u|)]
  calc (Real.cosh u)⁻¹ * Real.exp |u|
      ≤ (Real.cosh u)⁻¹ * (2 * Real.cosh u) :=
        mul_le_mul_of_nonneg_left (two_le_exp_abs_add_neg u) (inv_nonneg.mpr hpos.le)
    _ = 2 := by field_simp [hpos.ne']

theorem integrable_of_le_exp_neg_abs {f : ℝ → ℝ} (hf : Continuous f) {C c : ℝ} (hc : 0 < c)
    (hbd : ∀ x : ℝ, |f x| ≤ C * Real.exp (-c * |x|)) :
    Integrable f volume ∧ Integrable (fun x : ℝ ↦ (1 + |x|) * |f x|) volume := by
  have ha : 0 < c / 2 := half_pos hc
  let M : ℝ := max 1 (1 / (c / 2)) * max C 0
  have hint : Integrable (fun x : ℝ ↦ (1 + |x|) * |f x|) volume := by
    refine ((TauCeti.integrable_exp_neg_mul_abs ha).const_mul M).mono'
      ((continuous_const.add continuous_abs).mul hf.abs).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hx1 : 1 + |x| ≤ max 1 (1 / (c / 2)) * Real.exp (c / 2 * |x|) := by
      have h1 : 1 ≤ max 1 (1 / (c / 2)) := le_max_left _ _
      have h2 : |x| ≤ max 1 (1 / (c / 2)) * (c / 2 * |x|) := by
        calc |x| = (1 / (c / 2)) * (c / 2 * |x|) := by field_simp [ha.ne']
          _ ≤ max 1 (1 / (c / 2)) * (c / 2 * |x|) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      nlinarith [Real.add_one_le_exp (c / 2 * |x|), Real.exp_pos (c / 2 * |x|)]
    have hfx : |f x| ≤ max C 0 * Real.exp (-c * |x|) :=
      (hbd x).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
    calc (1 + |x|) * |f x|
        ≤ (max 1 (1 / (c / 2)) * Real.exp (c / 2 * |x|)) *
            (max C 0 * Real.exp (-c * |x|)) := mul_le_mul hx1 hfx (abs_nonneg _) (by positivity)
      _ = M * Real.exp (-(c / 2 * |x|)) := by
          dsimp [M]; rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
  refine ⟨hint.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_), hint⟩
  rw [Real.norm_eq_abs]
  nlinarith [abs_nonneg x, abs_nonneg (f x)]

theorem integrable_sq_moment_of_le_exp_neg_abs {f : ℝ → ℝ} (hf : Continuous f) {C c : ℝ}
    (hc : 0 < c) (hbd : ∀ x : ℝ, |f x| ≤ C * Real.exp (-c * |x|)) :
    Integrable (fun x : ℝ ↦ (1 + |x|) * (f x) ^ 2) volume := by
  refine (integrable_of_le_exp_neg_abs (by fun_prop : Continuous fun x ↦ f x ^ 2)
    (C := (max C 0) ^ 2) (by positivity : 0 < 2 * c) fun x ↦ ?_).2.congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [abs_of_nonneg (sq_nonneg (f x))])
  have hx : |f x| ≤ max C 0 * Real.exp (-c * |x|) :=
    (hbd x).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le)
  rw [abs_of_nonneg (sq_nonneg (f x))]
  calc f x ^ 2 = |f x| ^ 2 := (sq_abs (f x)).symm
    _ ≤ (max C 0 * Real.exp (-c * |x|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
    _ = (max C 0) ^ 2 * Real.exp (-(2 * c) * |x|) := by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf

theorem hasDerivAt_cexp_mul_prod {ρ : ℂ} {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (-I * ρ * (t : ℂ)) • (f t, g t))
      (Complex.exp (-I * ρ * (x : ℂ)) • (-I * ρ * f x + f', -I * ρ * g x + g')) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -I * ρ * (t : ℂ)) (-I * ρ) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-I * ρ)
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-I * ρ * (t : ℂ)))
      (-I * ρ * Complex.exp (-I * ρ * (x : ℂ))) x := by
    simpa [mul_comm] using hlin.cexp
  refine HasDerivAt.prodMk ?_ ?_
  · convert hexp.mul hf using 1
    simp [smul_eq_mul]; ring
  · convert hexp.mul hg using 1
    simp [smul_eq_mul]; ring

/-! ### 2. Complex Euler transformation for `₂F₁` -/

private lemma sum_choose_euler_ascPochhammer {R : Type*} [CommRing R] (a b c : R) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : R) *
      (ascPochhammer R (n - k)).eval (a + b - c) * (ascPochhammer R (n - k)).eval (c + k) *
      (ascPochhammer R k).eval (c - a) * (ascPochhammer R k).eval (c - b) =
      (ascPochhammer R n).eval a * (ascPochhammer R n).eval b := by
  have hterm : ∀ k ∈ range (n + 1),
      (n.choose k : R) * (ascPochhammer R (n - k)).eval (a + b - c) *
        (ascPochhammer R (n - k)).eval (c + k) * (ascPochhammer R k).eval (c - a) *
        (ascPochhammer R k).eval (c - b) =
      ∑ i ∈ range (k + 1), (n.choose i : R) * ((n - i).choose (k - i) : R) *
        (ascPochhammer R (n - i)).eval (a + b - c) * (ascPochhammer R i).eval (1 - a - n) *
        (-1 : R) ^ k * (ascPochhammer R k).eval (c - a) *
        (ascPochhammer R (n - k)).eval (c + k) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcb : (ascPochhammer R k).eval (c - b) =
        (-1 : R) ^ k * ∑ i ∈ range (k + 1), (k.choose i : R) *
          (ascPochhammer R i).eval (1 - a - n) *
          (ascPochhammer R (k - i)).eval (a + b - c + (n - k : ℕ)) := by
      have hrev := Hypergeometric.ascPochhammer_eval_one_sub_sub_nat k (c - b)
      rw [show 1 - (c - b) - k = (1 - a - n) + (a + b - c + ((n - k : ℕ) : R)) by
        rw [Nat.cast_sub hkn]; ring, ascPochhammer_eval_add_eq_sum] at hrev
      calc (ascPochhammer R k).eval (c - b) = (-1 : R) ^ k * ((-1 : R) ^ k *
            (ascPochhammer R k).eval (c - b)) := by rw [← mul_assoc, ← mul_pow]; simp
        _ = _ := by rw [← hrev]
    rw [hcb, ← mul_assoc, mul_sum]; refine sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcomb : (n.choose k : R) * (k.choose i : R) =
        (n.choose i : R) * ((n - i).choose (k - i) : R) := by
      simpa only [Nat.cast_mul] using
        congrArg (Nat.cast : ℕ → R) (Nat.choose_mul (n := n) (k := k) (s := i) hik)
    have hpoch : (ascPochhammer R (n - k)).eval (a + b - c) *
        (ascPochhammer R (k - i)).eval (a + b - c + (n - k : ℕ)) =
        (ascPochhammer R (n - i)).eval (a + b - c) := by
      rw [← Hypergeometric.ascPochhammer_eval_add, show (n - k) + (k - i) = n - i by omega]
    linear_combination ((ascPochhammer R (n - i)).eval (a + b - c) *
      (ascPochhammer R i).eval (1 - a - n) * (-1 : R) ^ k * (ascPochhammer R k).eval (c - a) *
      (ascPochhammer R (n - k)).eval (c + k)) * hcomb +
      ((n.choose k : R) * (k.choose i : R) * (ascPochhammer R i).eval (1 - a - n) *
      (-1 : R) ^ k * (ascPochhammer R k).eval (c - a) *
      (ascPochhammer R (n - k)).eval (c + k)) * hpoch
  rw [sum_congr rfl hterm]; simp_rw [range_eq_Ico]
  rw [← sum_Ico_Ico_comm]; simp_rw [← range_eq_Ico]
  have houter : ∀ i ∈ range (n + 1),
      ∑ k ∈ Ico i (n + 1), (n.choose i : R) * ((n - i).choose (k - i) : R) *
        (ascPochhammer R (n - i)).eval (a + b - c) * (ascPochhammer R i).eval (1 - a - n) *
        (-1 : R) ^ k * (ascPochhammer R k).eval (c - a) *
        (ascPochhammer R (n - k)).eval (c + k) =
      (ascPochhammer R n).eval a *
        ((n.choose i : R) * (ascPochhammer R i).eval (c - a) *
          (ascPochhammer R (n - i)).eval (a + b - c)) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [sum_Ico_eq_sum_range, show n + 1 - i = (n - i) + 1 by omega]
    have hfactor : ∑ m ∈ range (n - i + 1), (n.choose i : R) * ((n - i).choose (i + m - i) : R) *
        (ascPochhammer R (n - i)).eval (a + b - c) * (ascPochhammer R i).eval (1 - a - n) *
        (-1 : R) ^ (i + m) * (ascPochhammer R (i + m)).eval (c - a) *
        (ascPochhammer R (n - (i + m))).eval (c + ↑(i + m)) =
        (n.choose i : R) * (ascPochhammer R (n - i)).eval (a + b - c) *
          ((-1 : R) ^ i * (ascPochhammer R i).eval (1 - a - n)) *
          (ascPochhammer R i).eval (c - a) *
          ∑ m ∈ range (n - i + 1), ((n - i).choose m : R) * (-1 : R) ^ m *
            (ascPochhammer R m).eval ((c + i) - a) *
            (ascPochhammer R (n - i - m)).eval ((c + i) + m) := by
      rw [mul_sum]; refine sum_congr rfl fun m _ ↦ ?_
      rw [Nat.add_sub_cancel_left, show n - (i + m) = n - i - m by omega, pow_add,
        Hypergeometric.ascPochhammer_eval_add i m (c - a),
        show c - a + (i : R) = (c + i) - a by ring, Nat.cast_add,
        show c + ((i : R) + m) = (c + i) + m by ring]; ring
    have ha : ((-1 : R) ^ i * (ascPochhammer R i).eval (1 - a - n)) *
        (ascPochhammer R (n - i)).eval a = (ascPochhammer R n).eval a := by
      have hrev := Hypergeometric.ascPochhammer_eval_one_sub_sub_nat i (a + (n - i : ℕ))
      rw [show 1 - (a + ((n - i : ℕ) : R)) - (i : R) = 1 - a - n by rw [Nat.cast_sub hin]; ring]
        at hrev
      calc ((-1 : R) ^ i * (ascPochhammer R i).eval (1 - a - n)) * (ascPochhammer R (n - i)).eval a
          = (-1 : R) ^ i * ((-1 : R) ^ i * (ascPochhammer R i).eval (a + (n - i : ℕ))) *
              (ascPochhammer R (n - i)).eval a := by rw [hrev]
        _ = (ascPochhammer R (n - i)).eval a * (ascPochhammer R i).eval (a + (n - i : ℕ)) := by
            rw [← mul_assoc, ← mul_pow]; simp [mul_comm]
        _ = (ascPochhammer R n).eval a := by
            rw [← Hypergeometric.ascPochhammer_eval_add, Nat.sub_add_cancel hin]
    rw [hfactor, sum_choose_neg_one_pow_ascPochhammer a (c + i) (n - i)]
    linear_combination (n.choose i : R) * (ascPochhammer R i).eval (c - a) *
      (ascPochhammer R (n - i)).eval (a + b - c) * ha
  rw [sum_congr rfl houter, ← mul_sum, ← ascPochhammer_eval_add_eq_sum (c - a) (a + b - c) n,
    show (c - a) + (a + b - c) = b by ring]

private lemma ascPochhammer_eval_ne_zero {K : Type*} [Field K] {c : K} {n : ℕ}
    (hc : ∀ k < n, c + k ≠ 0) : (ascPochhammer K n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, hk, hkc⟩
  exact hc k hk (by linear_combination hkc)

private lemma neg_one_pow_mul_ringChoose_neg (b : ℂ) (n : ℕ) :
    (-1 : ℂ) ^ n * Ring.choose (-b) n = (ascPochhammer ℂ n).eval b / (n ! : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp ih
    have hchoose : ((n + 1 : ℕ) : ℂ) * Ring.choose (-b) (n + 1) =
        Ring.choose (-b) n * (-b - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-b) (Nat.le_add_right n 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℂ) ^ n * (n ! : ℂ) * (-hchoose) + (b + (n : ℂ)) * hprev

private lemma summable_norm_ordinaryHypergeometric_ce (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖ordinaryHypergeometricCoefficient a b c n * z ^ n‖) := by
  have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ a b c
  have hmem : z ∈ Metric.eball (0 : ℂ) (ordinaryHypergeometricSeries ℂ a b c).radius :=
    Metric.eball_subset_eball hrad (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr hz)
  refine ((ordinaryHypergeometricSeries ℂ a b c).summable_norm_apply hmem).congr fun n ↦ ?_
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul]

/-- **Complex Euler transformation**: for `a b c z : ℂ` with `∀ n : ℕ, c + n ≠ 0` and
`‖z‖ < 1`, `₂F₁(a, b; c; z) = (1 - z) ^ (c - a - b) * ₂F₁(c - a, c - b; c; z)`. -/
theorem complex_ordinaryHypergeometric_euler_transform (a b : ℂ) {c z : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hz : ‖z‖ < 1) :
    ordinaryHypergeometric a b c z =
      (1 - z) ^ (c - a - b) * ordinaryHypergeometric (c - a) (c - b) c z := by
  let f : ℕ → ℂ := fun j ↦ (ascPochhammer ℂ j).eval (a + b - c) / (j ! : ℂ) * z ^ j
  let g : ℕ → ℂ := fun k ↦ ordinaryHypergeometricCoefficient (c - a) (c - b) c k * z ^ k
  have hf_sum : HasSum f ((1 - z) ^ (c - a - b)) := by
    have hz_ball : -z ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, norm_neg]
      exact ENNReal.ofReal_lt_one.mpr hz
    have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := c - a - b)).hasSum hz_ball
    rw [zero_add, ← sub_eq_add_neg] at h
    refine h.congr_fun fun n ↦ ?_
    simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul, f]
    rw [neg_eq_neg_one_mul z, mul_pow, ← mul_assoc, mul_comm (Ring.choose (c - a - b) n),
      show c - a - b = -(a + b - c) by ring, neg_one_pow_mul_ringChoose_neg]
  have hf_norm : Summable (fun j ↦ ‖f j‖) := by
    refine (summable_norm_ordinaryHypergeometric_ce (a + b - c) 1 1 hz).congr fun n ↦ ?_
    have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    simp only [f, ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
    congr 1; field_simp [hn_ne]
  have hg_norm : Summable (fun k ↦ ‖g k‖) :=
    summable_norm_ordinaryHypergeometric_ce (c - a) (c - b) c hz
  rw [(hasSum_ordinaryHypergeometric a b c hz).tsum_eq.symm, ← hf_sum.tsum_eq,
    (hasSum_ordinaryHypergeometric (c - a) (c - b) c hz).tsum_eq.symm,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hg_norm]
  refine tsum_congr fun n ↦ ?_
  rw [← Finset.sum_range_reflect (fun j ↦ f j * g (n - j)) (n + 1)]
  simp only [Nat.add_succ_sub_one, add_zero]
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hcn_ne : (ascPochhammer ℂ n).eval c ≠ 0 := ascPochhammer_eval_ne_zero fun j _ ↦ hc j
  symm
  calc (∑ k ∈ range (n + 1), f (n - k) * g (n - (n - k)))
      = ∑ k ∈ range (n + 1), ((n.choose k : ℂ) *
          (ascPochhammer ℂ (n - k)).eval (a + b - c) *
          (ascPochhammer ℂ (n - k)).eval (c + k) *
          (ascPochhammer ℂ k).eval (c - a) * (ascPochhammer ℂ k).eval (c - b)) *
          (z ^ n / ((n ! : ℂ) * (ascPochhammer ℂ n).eval c)) := by
        refine sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Nat.sub_sub_self hkn]
        have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
        have hnk_ne : ((n - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
        have hck_ne : (ascPochhammer ℂ k).eval c ≠ 0 := ascPochhammer_eval_ne_zero fun j _ ↦ hc j
        have hchoose : (n.choose k : ℂ) * (k ! : ℂ) * ((n - k)! : ℂ) = (n ! : ℂ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
        have hpoch : (ascPochhammer ℂ k).eval c * (ascPochhammer ℂ (n - k)).eval (c + k) =
            (ascPochhammer ℂ n).eval c := by
          rw [← Hypergeometric.ascPochhammer_eval_add k (n - k) c, Nat.add_sub_cancel' hkn]
        have hpow : z ^ (n - k) * z ^ k = z ^ n := by rw [← pow_add, Nat.sub_add_cancel hkn]
        simp only [f, g, ordinaryHypergeometricCoefficient]
        calc eval (a + b - c) (ascPochhammer ℂ (n - k)) / ↑(n - k)! * z ^ (n - k) *
              ((↑k !)⁻¹ * eval (c - a) (ascPochhammer ℂ k) *
                eval (c - b) (ascPochhammer ℂ k) * (eval c (ascPochhammer ℂ k))⁻¹ * z ^ k)
            = eval (a + b - c) (ascPochhammer ℂ (n - k)) *
                eval (c - a) (ascPochhammer ℂ k) * eval (c - b) (ascPochhammer ℂ k) /
                (((n - k)! : ℂ) * (k ! : ℂ) * eval c (ascPochhammer ℂ k)) *
                (z ^ (n - k) * z ^ k) := by
              field_simp [hk_ne, hnk_ne, hck_ne]
          _ = ↑(n.choose k) * eval (a + b - c) (ascPochhammer ℂ (n - k)) *
                eval (c + ↑k) (ascPochhammer ℂ (n - k)) * eval (c - a) (ascPochhammer ℂ k) *
                eval (c - b) (ascPochhammer ℂ k) *
                (z ^ n / (↑n ! * eval c (ascPochhammer ℂ n))) := by
              rw [hpow]
              field_simp [hk_ne, hnk_ne, hck_ne, hcn_ne, hn_ne]
              rw [← hchoose, ← hpoch]; ring
    _ = ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b) *
          (z ^ n / ((n ! : ℂ) * (ascPochhammer ℂ n).eval c)) := by
        rw [← sum_mul, sum_choose_euler_ascPochhammer a b c n]
    _ = ordinaryHypergeometricCoefficient a b c n * z ^ n := by
        simp only [ordinaryHypergeometricCoefficient]; field_simp [hn_ne, hcn_ne]

/-! ### 3. Spatial-translation and potential-negation symmetries -/

theorem zsJostPhi_comp_sub {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_int : Integrable q volume)
    (c : ℝ) {ρ : ℂ} (hρ : 0 ≤ ρ.im) (x : ℝ) :
    zsJostPhi (fun t ↦ q (t - c)) ρ x =
      Complex.exp (-I * ρ * (c : ℂ)) • zsJostPhi q ρ (x - c) := by
  let n : ℝ → ℂ × ℂ := fun t ↦ Complex.exp (-I * ρ * (c : ℂ)) • zsJostPhi q ρ (t - c)
  suffices h : n = zsJostPhi (fun t ↦ q (t - c)) ρ from (congr_fun h x).symm
  have hsol : IsZSSolution (fun t ↦ q (t - c)) ρ n := isZSSolution_iff.mpr fun t ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ s - c) 1 t := (hasDerivAt_id t).sub_const c
    have hq := (isZSSolution_iff.mp (isZSSolution_zsJostPhi hq_cont hq_int hρ)) (t - c)
    refine ⟨?_, ?_⟩
    · convert (hq.1.scomp t hsub).const_mul (Complex.exp (-I * ρ * (c : ℂ))) using 1
      · ext s; simp [n, smul_eq_mul]
      · simp [n, smul_eq_mul]; ring
    · convert (hq.2.scomp t hsub).const_mul (Complex.exp (-I * ρ * (c : ℂ))) using 1
      · ext s; simp [n, smul_eq_mul]
      · simp [n, smul_eq_mul]; ring
  have hlim : Tendsto (fun t : ℝ ↦ Complex.exp (I * ρ * (t : ℂ)) • n t)
      atBot (𝓝 ((1 : ℂ), (0 : ℂ))) := by
    have heq : (fun t : ℝ ↦ Complex.exp (I * ρ * (t : ℂ)) • n t) =
        fun t : ℝ ↦ Complex.exp (I * ρ * ((t - c : ℝ) : ℂ)) • zsJostPhi q ρ (t - c) := by
      ext t <;> simp only [n, smul_smul, ← Complex.exp_add, ofReal_sub] <;> congr 2 <;> ring_nf
    rw [heq]
    refine (tendsto_zsJostPhi_atBot hq_cont hq_int hρ).comp ?_
    exact Filter.tendsto_atBot.mpr fun b ↦
      Filter.eventually_atBot.mpr ⟨b + c, fun y hy ↦ by linarith⟩
  exact eq_zsJostPhi_of_isZSSolution (hq_cont.comp (continuous_id.sub continuous_const))
    (hq_int.comp_sub_right c) hρ hsol hlim

theorem zsJostPsi_comp_sub {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_int : Integrable q volume)
    (c : ℝ) {ρ : ℂ} (hρ : 0 ≤ ρ.im) (x : ℝ) :
    zsJostPsi (fun t ↦ q (t - c)) ρ x =
      Complex.exp (I * ρ * (c : ℂ)) • zsJostPsi q ρ (x - c) := by
  have heq : (fun s : ℝ ↦ (fun t ↦ q (t - c)) (-s)) = fun s ↦ (fun u ↦ q (-u)) (s - (-c)) :=
    funext fun s ↦ congrArg q (by ring)
  have hq_cont_neg : Continuous (fun u ↦ q (-u)) := hq_cont.comp continuous_neg
  have hq_int_neg : Integrable (fun u ↦ q (-u)) volume := hq_int.comp_neg
  rw [zsJostPsi_apply, heq, zsJostPhi_comp_sub hq_cont_neg hq_int_neg (-c) hρ (-x), zsJostPsi_apply]
  have harg : -x - -c = -(x - c) := by ring
  rw [harg]
  ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_neg]

theorem scatteringA_comp_sub {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_int : Integrable q volume)
    (c : ℝ) {ρ : ℂ} (hρ : 0 ≤ ρ.im) :
    scatteringA (fun t ↦ q (t - c)) ρ = scatteringA q ρ := by
  rw [scatteringA_apply, zsJostPhi_comp_sub hq_cont hq_int c hρ 0,
    zsJostPsi_comp_sub hq_cont hq_int c hρ 0, zsWronskian_smul_left, zsWronskian_smul_right,
    ← mul_assoc, ← Complex.exp_add, show -I * ρ * (c : ℂ) + I * ρ * (c : ℂ) = 0 by ring,
    Complex.exp_zero, one_mul, zero_sub]
  exact zsWronskian_zsJostPhi_zsJostPsi hq_cont hq_int hρ (-c)

theorem scatteringB_comp_sub {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_int : Integrable q volume)
    (c r : ℝ) :
    scatteringB (fun t ↦ q (t - c)) r =
      Complex.exp (-2 * I * (r : ℂ) * (c : ℂ)) * scatteringB q r := by
  rw [scatteringB_apply, zsTilde_apply,
    zsJostPsi_comp_sub hq_cont hq_int c (by simp : 0 ≤ (-(r : ℂ)).im) 0,
    zsJostPhi_comp_sub hq_cont hq_int c (by simp : 0 ≤ (r : ℂ).im) 0]
  have hsmul : ((Complex.exp (I * -(r : ℂ) * (c : ℂ)) • zsJostPsi q (-(r : ℂ)) (0 - c)).2,
      -(Complex.exp (I * -(r : ℂ) * (c : ℂ)) • zsJostPsi q (-(r : ℂ)) (0 - c)).1) =
      Complex.exp (-I * (r : ℂ) * (c : ℂ)) • zsTilde (zsJostPsi q) r (-c) := by
    ext <;> simp [zsTilde_apply]
  rw [hsmul, zsWronskian_smul_left, zsWronskian_smul_right, zero_sub,
    zsWronskian_zsTilde_zsJostPsi_zsJostPhi hq_cont hq_int r (-c), ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

private theorem zsVolterraIter_neg (q : ℝ → ℝ) (ρ : ℂ) :
    ∀ (k : ℕ) (x : ℝ), zsVolterraIter (-q) ρ k x =
      ((zsVolterraIter q ρ k x).1, -(zsVolterraIter q ρ k x).2)
  | 0, _ => by simp
  | k + 1, x => by
    have ih := zsVolterraIter_neg q ρ k
    ext
    · simp only [zsVolterraIter_succ, ih, Pi.neg_apply, ofReal_neg, neg_mul, mul_neg, neg_neg]
    · simp only [zsVolterraIter_succ, ih, Pi.neg_apply, ofReal_neg, neg_mul, mul_neg,
        MeasureTheory.integral_neg, neg_neg]

theorem zsJostPhi_neg_potential (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) :
    zsJostPhi (-q) ρ x = ((zsJostPhi q ρ x).1, -(zsJostPhi q ρ x).2) := by
  rw [zsJostPhi_apply, zsJostPhi_apply]
  let e : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
    ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℂ) (ContinuousLinearEquiv.neg ℝ)
  have htsum : (∑' k : ℕ, zsVolterraIter (-q) ρ k x) =
      e (∑' k : ℕ, zsVolterraIter q ρ k x) := by
    rw [e.map_tsum]
    exact tsum_congr fun k ↦ zsVolterraIter_neg q ρ k x
  rw [htsum]; ext <;> simp [e]

theorem zsJostPsi_neg_potential (q : ℝ → ℝ) (ρ : ℂ) (x : ℝ) :
    zsJostPsi (-q) ρ x = (-(zsJostPsi q ρ x).1, (zsJostPsi q ρ x).2) := by
  have heq : (fun s : ℝ ↦ (-q) (-s)) = -(fun s : ℝ ↦ q (-s)) := rfl
  rw [zsJostPsi_apply, heq, zsJostPhi_neg_potential, zsJostPsi_apply]

theorem scatteringA_neg_potential (q : ℝ → ℝ) (ρ : ℂ) : scatteringA (-q) ρ = scatteringA q ρ := by
  rw [scatteringA_apply, scatteringA_apply, zsJostPhi_neg_potential, zsJostPsi_neg_potential,
    zsWronskian_apply, zsWronskian_apply]; ring

theorem scatteringB_neg_potential (q : ℝ → ℝ) (r : ℝ) :
    scatteringB (-q) r = -scatteringB q r := by
  rw [scatteringB_apply, scatteringB_apply, zsTilde_apply, zsTilde_apply, zsJostPhi_neg_potential,
    zsJostPsi_neg_potential, zsWronskian_apply, zsWronskian_apply]; ring

end Papers.arxiv_2505_02169
