module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simão Correia, José Natário, Jorge Drumond
   Silva, "Elastic rigid rod in an expanding universe", arXiv:2507.21227 (v1),
   https://arxiv.org/abs/2507.21227. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21227.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Remark 4.3: Linearized Klein–Gordon IBVP in Constant Curvature

Fourier sine series solution, steady-state decomposition, resonance obstruction at `K = π² / 2`,
and boundedness dichotomy for `-ü + u'' = K (1 - 2u)` on `[0, ∞) × [0, 1]` with zero initial
and Dirichlet boundary data (`\label{KleinGordon}`), from Simão Correia, José Natário, and
Jorge Drumond Silva, *"Elastic rigid rod in an expanding universe"*, `arXiv:2507.21227v1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21227

open Filter Function MeasureTheory Set Topology
open scoped Interval

/-! ### 1. Elementary Integrals, Sine Orthogonality, and Second-Order ODE Helpers -/

private lemma integral_sin_mode (n : ℕ) :
    ∫ y in (0 : ℝ)..1, Real.sin (((n + 1 : ℝ) * Real.pi) * y) =
      if Odd n then 0 else 2 / ((n + 1 : ℝ) * Real.pi) := by
  rw [intervalIntegral.integral_comp_mul_left Real.sin
    (mul_ne_zero (by positivity) Real.pi_ne_zero)]
  simp only [smul_eq_mul, mul_zero, mul_one, integral_sin, Real.cos_zero,
    show Real.cos ((n + 1 : ℝ) * Real.pi) = (-1 : ℝ) ^ (n + 1) from by
      rw [← Nat.cast_add_one, Real.cos_nat_mul_pi] ]
  split_ifs with hn
  · rw [(hn.add_odd odd_one).neg_one_pow]; ring
  · rw [((Nat.not_odd_iff_even.mp hn).add_odd odd_one).neg_one_pow]; ring

private lemma integral_cos_int_mul_pi {k : ℤ} (hk : k ≠ 0) :
    ∫ y in (0 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * y) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left Real.cos
    (mul_ne_zero (Int.cast_ne_zero.mpr hk) Real.pi_ne_zero)]
  simp [integral_cos, Real.sin_int_mul_pi]

/-- Fourier sine orthogonality `∫_0^1 sin((m + 1)πy) sin((n + 1)πy) dy = δ_{mn} / 2`. -/
theorem integral_sin_mul_sin (m n : ℕ) :
    ∫ y in (0 : ℝ)..1,
      Real.sin (((m + 1 : ℝ) * Real.pi) * y) * Real.sin (((n + 1 : ℝ) * Real.pi) * y) =
      if m = n then 1 / 2 else 0 := by
  split_ifs with hmn
  · subst hmn; have hc : (m + 1 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by positivity) Real.pi_ne_zero
    simp_rw [← sq]; rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.sin x ^ 2) hc]
    simp [integral_sin_sq, show Real.sin ((m + 1 : ℝ) * Real.pi) = 0 from by
      rw [← Nat.cast_add_one, Real.sin_nat_mul_pi] ]; field_simp [hc]
  · have hci (k : ℤ) : IntervalIntegrable (fun y ↦ Real.cos ((k : ℝ) * Real.pi * y))
        volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
    have heq : (fun y ↦ Real.sin (((m + 1 : ℝ) * Real.pi) * y) * Real.sin (((n + 1 : ℝ) *
          Real.pi) * y)) = fun y ↦ (Real.cos ((((m : ℤ) - n : ℤ) : ℝ) * Real.pi * y) -
        Real.cos ((((m + n + 2 : ℕ) : ℤ) : ℝ) * Real.pi * y)) / 2 := funext fun y ↦ by
      have hp := Real.two_mul_sin_mul_sin (((m + 1 : ℝ) * Real.pi) * y)
        (((n + 1 : ℝ) * Real.pi) * y)
      rw [show ((m + 1 : ℝ) * Real.pi) * y - ((n + 1 : ℝ) * Real.pi) * y =
          (((m : ℤ) - n : ℤ) : ℝ) * Real.pi * y by push_cast; ring,
        show ((m + 1 : ℝ) * Real.pi) * y + ((n + 1 : ℝ) * Real.pi) * y =
          (((m + n + 2 : ℕ) : ℤ) : ℝ) * Real.pi * y by push_cast; ring] at hp; linarith
    rw [heq, intervalIntegral.integral_div, intervalIntegral.integral_sub (hci _) (hci _),
      integral_cos_int_mul_pi (k := (m : ℤ) - n) (sub_ne_zero.mpr (by exact_mod_cast hmn)),
      integral_cos_int_mul_pi (k := (m + n + 2 : ℕ)) (by omega)]; norm_num

private lemma trig_cos_ode (A B a b : ℝ) :
    ContDiff ℝ 2 (fun t ↦ A + B * Real.cos (a * (t - b))) ∧
      deriv (fun t ↦ A + B * Real.cos (a * (t - b))) 0 = a * B * Real.sin (a * b) ∧
      ∀ t : ℝ, deriv (deriv (fun t ↦ A + B * Real.cos (a * (t - b)))) t +
        a ^ 2 * (A + B * Real.cos (a * (t - b))) = a ^ 2 * A := by
  let f : ℝ → ℝ := fun t ↦ A + B * Real.cos (a * (t - b))
  have hd : deriv f = fun t ↦ -a * B * Real.sin (a * (t - b)) := funext fun t ↦
    HasDerivAt.deriv (((hasDerivAt_const t A).add
      ((((hasDerivAt_id' t).sub_const b).const_mul a).cos.const_mul B)).congr_deriv (by ring))
  refine ⟨by fun_prop, by simp [f, hd, Real.sin_neg], fun t ↦ ?_⟩
  have hd2 : HasDerivAt (deriv f) (-a ^ 2 * B * Real.cos (a * (t - b))) t := by
    rw [hd]; exact ((((hasDerivAt_id' t).sub_const b).const_mul a).sin.const_mul
      (-a * B)).congr_deriv (by ring)
  rw [hd2.deriv]; ring

private lemma trig_cosh_ode (A B a b : ℝ) :
    ContDiff ℝ 2 (fun t ↦ A + B * Real.cosh (a * (t - b))) ∧
      deriv (fun t ↦ A + B * Real.cosh (a * (t - b))) 0 = -a * B * Real.sinh (a * b) ∧
      ∀ t : ℝ, deriv (deriv (fun t ↦ A + B * Real.cosh (a * (t - b)))) t -
        a ^ 2 * (A + B * Real.cosh (a * (t - b))) = -a ^ 2 * A := by
  let f : ℝ → ℝ := fun t ↦ A + B * Real.cosh (a * (t - b))
  have hd : deriv f = fun t ↦ a * B * Real.sinh (a * (t - b)) := funext fun t ↦
    HasDerivAt.deriv (((hasDerivAt_const t A).add
      ((((hasDerivAt_id' t).sub_const b).const_mul a).cosh.const_mul B)).congr_deriv (by ring))
  refine ⟨by fun_prop, by simp [f, hd, Real.sinh_neg], fun t ↦ ?_⟩
  have hd2 : HasDerivAt (deriv f) (a ^ 2 * B * Real.cosh (a * (t - b))) t := by
    rw [hd]; exact ((((hasDerivAt_id' t).sub_const b).const_mul a).sinh.const_mul
      (a * B)).congr_deriv (by ring)
  rw [hd2.deriv]; ring

/-! ### 2. Modal Frequencies and Klein–Gordon Sine Coefficients -/

/-- Effective modal squared frequency `ω_n² = (n + 1)² π² - 2K` of the `n`-th sine mode. -/
def kgFreqSq (K : ℝ) (n : ℕ) : ℝ := ((n + 1 : ℝ) * Real.pi) ^ 2 - 2 * K
theorem kgFreqSq_def (K : ℝ) (n : ℕ) :
    kgFreqSq K n = ((n + 1 : ℝ) * Real.pi) ^ 2 - 2 * K := by rfl
theorem kgFreqSq_pos_of_lt {K : ℝ} (hK : K < Real.pi ^ 2 / 2) (n : ℕ) : 0 < kgFreqSq K n := by
  rw [kgFreqSq_def]; have : Real.pi ≤ (n + 1 : ℝ) * Real.pi := by
    nlinarith [Real.pi_pos, (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
  nlinarith [Real.pi_pos]

/-- Modal Fourier sine coefficient `A_n(τ)` solving `A_n'' + ((n+1)² π² - 2K) A_n = -2K ∫ sin`
with `A_n(0) = A_n'(0) = 0`. -/
def kgModeCoeff (K : ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  if Odd n then 0
  else if 0 < kgFreqSq K n then -(4 * K / ((n + 1 : ℝ) * Real.pi * kgFreqSq K n)) *
    (1 - Real.cos (Real.sqrt (kgFreqSq K n) * τ))
  else if kgFreqSq K n = 0 then -(2 * K / ((n + 1 : ℝ) * Real.pi)) * τ ^ 2
  else -(4 * K / ((n + 1 : ℝ) * Real.pi * (-kgFreqSq K n))) *
    (Real.cosh (Real.sqrt (-kgFreqSq K n) * τ) - 1)
theorem kgModeCoeff_def (K : ℝ) (n : ℕ) (τ : ℝ) : kgModeCoeff K n τ =
    if Odd n then 0
    else if 0 < kgFreqSq K n then -(4 * K / ((n + 1 : ℝ) * Real.pi * kgFreqSq K n)) *
      (1 - Real.cos (Real.sqrt (kgFreqSq K n) * τ))
    else if kgFreqSq K n = 0 then -(2 * K / ((n + 1 : ℝ) * Real.pi)) * τ ^ 2
    else -(4 * K / ((n + 1 : ℝ) * Real.pi * (-kgFreqSq K n))) *
      (Real.cosh (Real.sqrt (-kgFreqSq K n) * τ) - 1) := by rfl
@[simp] theorem kgModeCoeff_of_odd {K : ℝ} {n : ℕ} (hn : Odd n) (τ : ℝ) :
    kgModeCoeff K n τ = 0 := by rw [kgModeCoeff_def]; split_ifs; rfl
theorem kgModeCoeff_of_even_pos {K : ℝ} {n : ℕ} (hn : ¬ Odd n) (hf : 0 < kgFreqSq K n) (τ : ℝ) :
    kgModeCoeff K n τ = -(4 * K / ((n + 1 : ℝ) * Real.pi * kgFreqSq K n)) *
      (1 - Real.cos (Real.sqrt (kgFreqSq K n) * τ)) := by rw [kgModeCoeff_def]; split_ifs; rfl
theorem kgModeCoeff_of_even_zero {K : ℝ} {n : ℕ} (hn : ¬ Odd n) (hf : kgFreqSq K n = 0)
    (τ : ℝ) : kgModeCoeff K n τ = -(2 * K / ((n + 1 : ℝ) * Real.pi)) * τ ^ 2 := by
  rw [kgModeCoeff_def]; split_ifs <;> first | rfl | linarith
theorem kgModeCoeff_of_even_neg {K : ℝ} {n : ℕ} (hn : ¬ Odd n) (hf : kgFreqSq K n < 0) (τ : ℝ) :
    kgModeCoeff K n τ = -(4 * K / ((n + 1 : ℝ) * Real.pi * (-kgFreqSq K n))) *
      (Real.cosh (Real.sqrt (-kgFreqSq K n) * τ) - 1) := by
  rw [kgModeCoeff_def]; split_ifs <;> first | rfl | linarith
@[simp] theorem kgModeCoeff_zero (K : ℝ) (n : ℕ) : kgModeCoeff K n 0 = 0 := by
  rw [kgModeCoeff_def]; split_ifs <;> simp

private lemma kgModeCoeff_core (K : ℝ) (n : ℕ) :
    ContDiff ℝ 2 (kgModeCoeff K n) ∧ deriv (kgModeCoeff K n) 0 = 0 ∧
      ∀ τ : ℝ, deriv (deriv (kgModeCoeff K n)) τ + kgFreqSq K n * kgModeCoeff K n τ =
        -(2 * K * ∫ y in (0 : ℝ)..1, Real.sin (((n + 1 : ℝ) * Real.pi) * y)) := by
  rw [integral_sin_mode]
  by_cases hn : Odd n
  · simp [show kgModeCoeff K n = fun _ ↦ 0 from funext fun t ↦ kgModeCoeff_of_odd hn t, hn,
      contDiff_const]
  · have hpi : (n + 1 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by positivity) Real.pi_ne_zero
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    by_cases hpos : 0 < kgFreqSq K n
    · let c := -(4 * K / ((n + 1 : ℝ) * Real.pi * kgFreqSq K n))
      obtain ⟨hc, hd0, hode⟩ := trig_cos_ode c (-c) (Real.sqrt (kgFreqSq K n)) 0
      have hf : kgModeCoeff K n = fun t ↦ c + (-c) * Real.cos (Real.sqrt (kgFreqSq K n) * (t - 0))
          := funext fun t ↦ by rw [kgModeCoeff_of_even_pos hn hpos]; simp [c]; ring
      refine ⟨hf ▸ hc, by rw [hf, hd0]; simp, fun τ ↦ ?_⟩
      have hτ := hode τ; rw [Real.sq_sqrt hpos.le] at hτ
      rw [hf]; dsimp only; rw [hτ]; dsimp [c]; field_simp [hpi, hpos.ne']; ring
    · by_cases hzero : kgFreqSq K n = 0
      · let c := -(2 * K / ((n + 1 : ℝ) * Real.pi))
        have hf : kgModeCoeff K n = fun t ↦ c * t ^ 2 := funext fun t ↦
          kgModeCoeff_of_even_zero hn hzero t
        have hd : deriv (kgModeCoeff K n) = fun t ↦ 2 * c * t := funext fun t ↦ by
          rw [hf]; exact HasDerivAt.deriv ((((hasDerivAt_id' t).pow 2).const_mul c).congr_deriv
            (by simp; ring))
        refine ⟨by rw [hf]; fun_prop, by simp [hd], fun τ ↦ ?_⟩
        rw [hd, show deriv (fun t ↦ 2 * c * t) τ = 2 * c from HasDerivAt.deriv
          (((hasDerivAt_id' τ).const_mul (2 * c)).congr_deriv (by simp)), hzero, zero_mul,
          add_zero]; dsimp [c]; ring
      · have hneg := lt_of_le_of_ne (not_lt.mp hpos) hzero
        let c := -(4 * K / ((n + 1 : ℝ) * Real.pi * (-kgFreqSq K n)))
        obtain ⟨hc, hd0, hode⟩ := trig_cosh_ode (-c) c (Real.sqrt (-kgFreqSq K n)) 0
        have hf : kgModeCoeff K n = fun t ↦ -c + c * Real.cosh (Real.sqrt (-kgFreqSq K n) *
            (t - 0)) := funext fun t ↦ by rw [kgModeCoeff_of_even_neg hn hneg]; simp [c]; ring
        refine ⟨hf ▸ hc, by rw [hf, hd0]; simp, fun τ ↦ ?_⟩
        have hτ := hode τ; rw [Real.sq_sqrt (neg_pos.mpr hneg).le] at hτ
        calc deriv (deriv (kgModeCoeff K n)) τ + kgFreqSq K n * kgModeCoeff K n τ
            = -(-kgFreqSq K n * -c) := by rw [hf]; dsimp only; linear_combination hτ
          _ = -(2 * K * (2 / ((n + 1 : ℝ) * Real.pi))) := by
              dsimp [c]; field_simp [hpi, hzero]; ring

theorem contDiff_kgModeCoeff (K : ℝ) (n : ℕ) : ContDiff ℝ 2 (kgModeCoeff K n) :=
  (kgModeCoeff_core K n).1
theorem hasDerivAt_kgModeCoeff (K : ℝ) (n : ℕ) (τ : ℝ) :
    HasDerivAt (kgModeCoeff K n) (deriv (kgModeCoeff K n) τ) τ :=
  ((contDiff_kgModeCoeff K n).differentiable (by norm_num) τ).hasDerivAt
theorem deriv_kgModeCoeff_zero (K : ℝ) (n : ℕ) : deriv (kgModeCoeff K n) 0 = 0 :=
  (kgModeCoeff_core K n).2.1
/-- Modal ODE `A_n''(τ) + ((n+1)² π² - 2K) A_n(τ) = -2K ∫_0^1 sin((n+1)πy) dy`. -/
theorem kgModeCoeff_ode (K : ℝ) (n : ℕ) (τ : ℝ) :
    deriv (deriv (kgModeCoeff K n)) τ + kgFreqSq K n * kgModeCoeff K n τ =
      -(2 * K * ∫ y in (0 : ℝ)..1, Real.sin (((n + 1 : ℝ) * Real.pi) * y)) :=
  (kgModeCoeff_core K n).2.2 τ

/-! ### 3. Uniform `O(1/(n+1)³)` Bounds, Series Convergence, and Modal Klein–Gordon PDE -/

private lemma abs_mul_sin_le {a b : ℝ} (ha : |a| ≤ b) (t : ℝ) : |a * Real.sin t| ≤ b := by
  rw [abs_mul]; exact (mul_le_mul ha (Real.abs_sin_le_one _) (abs_nonneg _)
    ((abs_nonneg _).trans ha)).trans_eq (mul_one _)

private lemma abs_mode_pos_le {K : ℝ} {n : ℕ} (hn : ¬ Odd n) {q : ℝ} (hq : 0 < q)
    (hf : q ≤ kgFreqSq K n) (τ : ℝ) :
    |kgModeCoeff K n τ| ≤ 8 * |K| / ((n + 1 : ℝ) * Real.pi * q) := by
  have hden : 0 < (n + 1 : ℝ) * Real.pi * kgFreqSq K n := by have := hq.trans_le hf; positivity
  rw [kgModeCoeff_of_even_pos hn (hq.trans_le hf), abs_mul, abs_neg, abs_div, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hden]
  have hcos : |1 - Real.cos (Real.sqrt (kgFreqSq K n) * τ)| ≤ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    linarith [Real.neg_one_le_cos (Real.sqrt (kgFreqSq K n) * τ)]
  calc 4 * |K| / ((n + 1 : ℝ) * Real.pi * kgFreqSq K n) *
        |1 - Real.cos (Real.sqrt (kgFreqSq K n) * τ)|
      ≤ (4 * |K| / ((n + 1 : ℝ) * Real.pi * q)) * 2 := by gcongr
    _ = 8 * |K| / ((n + 1 : ℝ) * Real.pi * q) := by ring

/-- Global uniform `O(1 / (n + 1)³)` bound on `kgModeCoeff` when `K < π² / 2`. -/
theorem kgModeCoeff_bound_of_lt {K : ℝ} (hK : K < Real.pi ^ 2 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ τ : ℝ, |kgModeCoeff K n τ| ≤ C / ((n + 1 : ℝ) ^ 3) := by
  let q := Real.pi ^ 2 - 2 * max K 0
  have hq : 0 < q := by rcases max_choice K 0 with h | h <;> dsimp [q] <;> rw [h] <;>
    linarith [sq_pos_of_pos Real.pi_pos]
  refine ⟨8 * |K| / (Real.pi * q), by positivity, fun n τ ↦ ?_⟩
  by_cases hn : Odd n
  · rw [kgModeCoeff_of_odd hn, abs_zero]; positivity
  · have : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by nlinarith [(Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
    have hf : q * (n + 1 : ℝ) ^ 2 ≤ kgFreqSq K n := by
      rw [kgFreqSq_def]; dsimp [q]; nlinarith [le_max_left K 0, le_max_right K 0]
    exact (abs_mode_pos_le hn (by positivity) hf τ).trans_eq
      (by field_simp [Real.pi_ne_zero, hq.ne'])

/-- Local uniform `O(1 / (n + 1)³)` bound on `kgModeCoeff` on `|τ| ≤ T₀` for any `K, T₀ : ℝ`. -/
theorem summable_kgSeries_bound (K T₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ τ : ℝ, |τ| ≤ T₀ →
      |kgModeCoeff K n τ| ≤ C / ((n + 1 : ℝ) ^ 3) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * |K| + 1)
  have hfin (n : ℕ) : ∃ B ≥ 0, ∀ τ : ℝ, |τ| ≤ |T₀| →
      |kgModeCoeff K n τ| * (n + 1 : ℝ) ^ 3 ≤ B := by
    obtain ⟨τm, -, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0, neg_nonpos.mpr (abs_nonneg T₀),
      abs_nonneg T₀⟩ ((contDiff_kgModeCoeff K n).continuous.abs.mul continuous_const).continuousOn
    exact ⟨max (|kgModeCoeff K n τm| * (n + 1 : ℝ) ^ 3) 0, le_max_right _ _,
      fun τ hτ ↦ (hm (abs_le.mp hτ)).trans (le_max_left _ _)⟩
  choose B hBp hBb using hfin
  have hs : 0 ≤ ∑ k ∈ Finset.range N₀, B k := Finset.sum_nonneg fun k _ ↦ hBp k
  refine ⟨16 * |K| / Real.pi ^ 3 + ∑ n ∈ Finset.range N₀, B n, by positivity, fun n τ hτ ↦ ?_⟩
  by_cases hn : N₀ ≤ n
  · by_cases hodd : Odd n
    · rw [kgModeCoeff_of_odd hodd, abs_zero]; positivity
    · have hfreq : ((n + 1 : ℝ) * Real.pi) ^ 2 / 2 ≤ kgFreqSq K n := by
        rw [kgFreqSq_def]; have : (N₀ : ℝ) ≤ n := by exact_mod_cast hn
        have : 4 * |K| + 1 ≤ (n + 1 : ℝ) ^ 2 := by nlinarith
        have : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
        nlinarith [sq_nonneg (n + 1 : ℝ), abs_nonneg K, le_abs_self K, neg_abs_le K]
      exact (abs_mode_pos_le hodd (by positivity) hfreq τ).trans (by
        rw [show 8 * |K| / ((n + 1 : ℝ) * Real.pi * (((n + 1 : ℝ) * Real.pi) ^ 2 / 2)) =
          (16 * |K| / Real.pi ^ 3) / (n + 1 : ℝ) ^ 3 by field_simp [Real.pi_ne_zero]; ring]
        gcongr; exact le_add_of_nonneg_right hs)
  · exact (le_div_iff₀ (by positivity)).mpr ((hBb n τ (hτ.trans (le_abs_self T₀))).trans
      (le_add_of_nonneg_of_le (by positivity) (Finset.single_le_sum (fun k _ ↦ hBp k)
        (Finset.mem_range.mpr (Nat.lt_of_not_ge hn)))))

private lemma summable_inv_succ_cube (C : ℝ) : Summable (fun n : ℕ ↦ C / ((n + 1 : ℝ) ^ 3)) := by
  simpa [Nat.cast_add, Nat.cast_one, div_eq_mul_inv] using ((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3))).mul_left C

/-- Explicit Fourier sine series solution `u(τ, λ) = ∑' n, kgModeCoeff K n τ * sin((n+1)πλ)` of
the linearized Klein–Gordon IBVP (`\label{KleinGordon}`). -/
def kgSeries (K : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑' n : ℕ, kgModeCoeff K n p.1 * Real.sin (((n + 1 : ℝ) * Real.pi) * p.2)
theorem kgSeries_def (K : ℝ) (p : ℝ × ℝ) : kgSeries K p =
    ∑' n : ℕ, kgModeCoeff K n p.1 * Real.sin (((n + 1 : ℝ) * Real.pi) * p.2) := by rfl

theorem summable_kgSeries (K : ℝ) (p : ℝ × ℝ) :
    Summable (fun n : ℕ ↦ kgModeCoeff K n p.1 * Real.sin (((n + 1 : ℝ) * Real.pi) * p.2)) := by
  obtain ⟨C, _, hC⟩ := summable_kgSeries_bound K |p.1|
  exact .of_norm_bounded (summable_inv_succ_cube C) fun n ↦
    (Real.norm_eq_abs _).trans_le (abs_mul_sin_le (hC n p.1 le_rfl) _)

theorem continuous_kgSeries (K : ℝ) : Continuous (kgSeries K) := by
  rw [continuous_iff_continuousAt]; intro p; let T₀ := |p.1| + 1
  obtain ⟨C, _, hC⟩ := summable_kgSeries_bound K T₀
  have hcontOn : ContinuousOn (kgSeries K) (Set.Ioo (-T₀) T₀ ×ˢ Set.univ) :=
    continuousOn_tsum (fun n ↦ (((contDiff_kgModeCoeff K n).continuous.comp continuous_fst).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_snd))).continuousOn)
      (summable_inv_succ_cube C) fun n q hq ↦ (Real.norm_eq_abs _).trans_le
        (abs_mul_sin_le (hC n q.1 (abs_le.mpr ⟨hq.1.1.le, hq.1.2.le⟩)) _)
  exact hcontOn.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
    ⟨⟨by linarith [neg_abs_le p.1], by linarith [le_abs_self p.1]⟩, trivial⟩)

@[simp] theorem kgSeries_init_zero (K y : ℝ) : kgSeries K (0, y) = 0 := by simp [kgSeries_def]
@[simp] theorem kgSeries_bdry_left (K τ : ℝ) : kgSeries K (τ, 0) = 0 := by simp [kgSeries_def]
@[simp] theorem kgSeries_bdry_right (K τ : ℝ) : kgSeries K (τ, 1) = 0 := by
  simp [kgSeries_def, show ∀ n : ℕ, Real.sin ((n + 1 : ℝ) * Real.pi) = 0 from
    fun n ↦ by rw [← Nat.cast_add_one, Real.sin_nat_mul_pi] ]

/-- Fourier sine projection of `kgSeries K (τ, ·)` recovers `kgModeCoeff K m τ`. -/
theorem kgSeries_mode_projection (K τ : ℝ) (m : ℕ) :
    2 * ∫ y in (0 : ℝ)..1, kgSeries K (τ, y) * Real.sin (((m + 1 : ℝ) * Real.pi) * y) =
      kgModeCoeff K m τ := by
  obtain ⟨C, _, hC⟩ := summable_kgSeries_bound K |τ|; let ω := (m + 1 : ℝ) * Real.pi
  let F : ℕ → ℝ → ℝ := fun n y ↦
    (kgModeCoeff K n τ * Real.sin (((n + 1 : ℝ) * Real.pi) * y)) * Real.sin (ω * y)
  rw [show (fun y ↦ kgSeries K (τ, y) * Real.sin (ω * y)) = fun y ↦ ∑' n : ℕ, F n y from
      funext fun y ↦ by rw [kgSeries_def, ← (summable_kgSeries K (τ, y)).tsum_mul_right],
    intervalIntegral.integral_of_le zero_le_one]
  have hFi : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioc 0 1)) := fun n ↦
    ((by fun_prop : Continuous (F n)).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hFs : Summable fun n : ℕ ↦ ∫ y in Set.Ioc (0 : ℝ) 1, ‖F n y‖ := by
    refine .of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_inv_succ_cube C)
    have hbd : ∀ y ∈ Set.Ioc (0 : ℝ) 1, ‖F n y‖ ≤ C / ((n + 1 : ℝ) ^ 3) := fun _ _ ↦
      (Real.norm_eq_abs _).trans_le (abs_mul_sin_le (abs_mul_sin_le (hC n τ le_rfl) _) _)
    exact (setIntegral_mono_on (hFi n).norm (integrableOn_const (by simp))
      measurableSet_Ioc hbd).trans_eq (by simp)
  rw [← integral_tsum_of_summable_integral_norm hFi hFs]
  have ht : ∀ n : ℕ, (∫ y in Set.Ioc (0 : ℝ) 1, F n y) =
      if n = m then kgModeCoeff K m τ / 2 else 0 := fun n ↦ by
    rw [← intervalIntegral.integral_of_le zero_le_one, show F n = fun y ↦ kgModeCoeff K n τ *
        (Real.sin (((n + 1 : ℝ) * Real.pi) * y) * Real.sin (ω * y)) by ext y; dsimp [F]; ring,
      intervalIntegral.integral_const_mul, integral_sin_mul_sin n m]
    split_ifs with h <;> [subst h; simp]; ring
  simp_rw [ht, tsum_ite_eq]; ring

/-- Modal weak Klein–Gordon PDE verification for `kgSeries K` against every Fourier sine mode. -/
theorem kgSeries_modal_kleinGordon (K : ℝ) (m : ℕ) :
    let uₘ : ℝ → ℝ := fun τ ↦
      2 * ∫ y in (0 : ℝ)..1, kgSeries K (τ, y) * Real.sin (((m + 1 : ℝ) * Real.pi) * y)
    uₘ 0 = 0 ∧ deriv uₘ 0 = 0 ∧
      (∀ τ : ℝ, kgSeries K (τ, 0) = 0 ∧ kgSeries K (τ, 1) = 0) ∧
      ∀ τ : ℝ, -(deriv (deriv uₘ) τ) - ((m + 1 : ℝ) * Real.pi) ^ 2 * uₘ τ =
        2 * ∫ y in (0 : ℝ)..1,
          K * (1 - 2 * kgSeries K (τ, y)) * Real.sin (((m + 1 : ℝ) * Real.pi) * y) := by
  intro uₘ; have huₘ : uₘ = kgModeCoeff K m := funext fun τ ↦ kgSeries_mode_projection K τ m
  refine ⟨by rw [huₘ, kgModeCoeff_zero], by rw [huₘ, deriv_kgModeCoeff_zero],
    fun τ ↦ ⟨kgSeries_bdry_left K τ, kgSeries_bdry_right K τ⟩, fun τ ↦ ?_⟩
  let ω := (m + 1 : ℝ) * Real.pi
  have hc : Continuous (fun y ↦ kgSeries K (τ, y)) :=
    (continuous_kgSeries K).comp (continuous_const.prodMk continuous_id)
  have hi1 : IntervalIntegrable (fun y ↦ K * Real.sin (ω * y)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hi2 : IntervalIntegrable (fun y ↦ (2 * K) * (kgSeries K (τ, y) * Real.sin (ω * y)))
      volume 0 1 := (continuous_const.mul (hc.mul (by fun_prop))).intervalIntegrable 0 1
  have hrhs : (2 * ∫ y in (0 : ℝ)..1, K * (1 - 2 * kgSeries K (τ, y)) * Real.sin (ω * y)) =
      2 * K * (∫ y in (0 : ℝ)..1, Real.sin (ω * y)) - 2 * K * uₘ τ := by
    rw [show (fun y ↦ K * (1 - 2 * kgSeries K (τ, y)) * Real.sin (ω * y)) = fun y ↦
        K * Real.sin (ω * y) - (2 * K) * (kgSeries K (τ, y) * Real.sin (ω * y)) by ext y; ring,
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]; dsimp [uₘ]; ring
  rw [hrhs, huₘ]; have hode := kgModeCoeff_ode K m τ; rw [kgFreqSq_def] at hode; linarith

/-! ### 4. Steady-State Decomposition (`K < π² / 2`) and Resonance Obstruction (`K = π² / 2`) -/

/-- Exact steady-state solution `u₀(λ)` of `u₀'' + 2Ku₀ = K`, `u₀(0) = u₀(1) = 0`, for
`K < π² / 2`. -/
def kgSteadyState (K y : ℝ) : ℝ :=
  if 0 < K then
    (1 / 2) * (1 - Real.cos (Real.sqrt (2 * K) * (y - 1 / 2)) / Real.cos (Real.sqrt (2 * K) / 2))
  else if K = 0 then 0
  else (1 / 2) *
    (1 - Real.cosh (Real.sqrt (-2 * K) * (y - 1 / 2)) / Real.cosh (Real.sqrt (-2 * K) / 2))
theorem kgSteadyState_def (K y : ℝ) : kgSteadyState K y =
    if 0 < K then
      (1 / 2) * (1 - Real.cos (Real.sqrt (2 * K) * (y - 1 / 2)) / Real.cos (Real.sqrt (2 * K) / 2))
    else if K = 0 then 0
    else (1 / 2) *
      (1 - Real.cosh (Real.sqrt (-2 * K) * (y - 1 / 2)) / Real.cosh (Real.sqrt (-2 * K) / 2)) := by
  rfl

private lemma kgSteadyState_core {K : ℝ} (hK : K < Real.pi ^ 2 / 2) :
    ContDiff ℝ 2 (kgSteadyState K) ∧ kgSteadyState K 0 = 0 ∧ kgSteadyState K 1 = 0 ∧
      ∀ y : ℝ, deriv (deriv (kgSteadyState K)) y + 2 * K * kgSteadyState K y = K := by
  by_cases hK0 : 0 < K
  · have hlt : Real.sqrt (2 * K) < Real.pi := by rw [Real.sqrt_lt' Real.pi_pos]; linarith
    have hc0 : Real.cos (Real.sqrt (2 * K) / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.sqrt_nonneg (2 * K), Real.pi_pos], by linarith⟩).ne'
    let a := Real.sqrt (2 * K); let c := Real.cos (a / 2)
    obtain ⟨hc, _, hode⟩ := trig_cos_ode (1 / 2) (-(1 / (2 * c))) a (1 / 2)
    have hf : kgSteadyState K = fun z ↦ 1 / 2 + -(1 / (2 * c)) * Real.cos (a * (z - 1 / 2)) :=
      funext fun z ↦ by simp [kgSteadyState_def, hK0, a, c]; ring
    have hv : 1 / 2 + -(1 / (2 * c)) * c = 0 := by field_simp [show c ≠ 0 from hc0]; ring
    refine ⟨hf ▸ hc, ?_, ?_, fun y ↦ ?_⟩
    · rw [hf]; dsimp only; rw [show a * (0 - 1 / 2) = -(a / 2) by ring, Real.cos_neg]; exact hv
    · rw [hf]; dsimp only; rw [show a * (1 - 1 / 2) = a / 2 by ring]; exact hv
    · have hy := hode y; rw [Real.sq_sqrt (by linarith)] at hy; rw [hf]; dsimp only; linarith
  · by_cases hKz : K = 0
    · subst hKz; simp [show kgSteadyState 0 = fun _ ↦ 0 from funext fun _ ↦ by
        simp [kgSteadyState_def], contDiff_const]
    · have hc0 : Real.cosh (Real.sqrt (-2 * K) / 2) ≠ 0 := (Real.cosh_pos _).ne'
      let a := Real.sqrt (-2 * K); let c := Real.cosh (a / 2)
      obtain ⟨hc, _, hode⟩ := trig_cosh_ode (1 / 2) (-(1 / (2 * c))) a (1 / 2)
      have hf : kgSteadyState K = fun z ↦ 1 / 2 + -(1 / (2 * c)) * Real.cosh (a * (z - 1 / 2)) :=
        funext fun z ↦ by simp [kgSteadyState_def, hK0, hKz, a, c]; ring
      have hv : 1 / 2 + -(1 / (2 * c)) * c = 0 := by field_simp [show c ≠ 0 from hc0]; ring
      refine ⟨hf ▸ hc, ?_, ?_, fun y ↦ ?_⟩
      · rw [hf]; dsimp only; rw [show a * (0 - 1 / 2) = -(a / 2) by ring, Real.cosh_neg]; exact hv
      · rw [hf]; dsimp only; rw [show a * (1 - 1 / 2) = a / 2 by ring]; exact hv
      · have hy := hode y; rw [Real.sq_sqrt (by linarith)] at hy; rw [hf]; dsimp only; linarith

theorem kgSteadyState_bdry {K : ℝ} (hK : K < Real.pi ^ 2 / 2) :
    kgSteadyState K 0 = 0 ∧ kgSteadyState K 1 = 0 :=
  ⟨(kgSteadyState_core hK).2.1, (kgSteadyState_core hK).2.2.1⟩

/-- Steady-state ODE `u₀'' + 2Ku₀ = K` on `[0, 1]` with `u₀(0) = u₀(1) = 0` for `K < π² / 2`. -/
theorem kgSteadyState_ode {K : ℝ} (hK : K < Real.pi ^ 2 / 2) :
    ContDiffOn ℝ 2 (kgSteadyState K) rodInterval ∧ kgSteadyState K 0 = 0 ∧
      kgSteadyState K 1 = 0 ∧ ∀ y ∈ rodInterval,
        derivWithin (derivWithin (kgSteadyState K) rodInterval) rodInterval y +
          2 * K * kgSteadyState K y = K := by
  obtain ⟨hc, h0, h1, hode⟩ := kgSteadyState_core hK
  have hdw1 : Set.EqOn (derivWithin (kgSteadyState K) rodInterval) (deriv (kgSteadyState K))
      rodInterval := fun z hz ↦ ((hc.differentiable (by norm_num)
    z).hasDerivAt.hasDerivWithinAt).derivWithin (uniqueDiffOn_rodInterval z hz)
  refine ⟨hc.contDiffOn, h0, h1, fun y hy ↦ ?_⟩
  rw [derivWithin_congr hdw1 (hdw1 hy), (((hc.deriv' (n := 1)).differentiable one_ne_zero
    y).hasDerivAt.hasDerivWithinAt).derivWithin (uniqueDiffOn_rodInterval y hy)]; exact hode y

private lemma intervalIntegrable_rod {f : ℝ → ℝ} (hf : ContinuousOn f rodInterval) :
    IntervalIntegrable f volume 0 1 :=
  (hf.mono (by rw [Set.uIcc_of_le zero_le_one, ← rodInterval_def])).intervalIntegrable

private lemma ibp_rod {u u' v : ℝ → ℝ} (hu : ∀ y, HasDerivAt u (u' y) y) (hu' : Continuous u')
    (hv : ContDiffOn ℝ 1 v rodInterval) :
    ∫ y in (0 : ℝ)..1, derivWithin v rodInterval y * u y =
      u 1 * v 1 - u 0 * v 0 - ∫ y in (0 : ℝ)..1, v y * u' y := by
  simp_rw [mul_comm (derivWithin v rodInterval _) _, mul_comm (v _) _]
  refine intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (fun y _ ↦ (hu y).hasDerivWithinAt) (fun y hy ↦ ?_) (hu'.intervalIntegrable 0 1)
    (intervalIntegrable_rod (hv.continuousOn_derivWithin uniqueDiffOn_rodInterval le_rfl))
  rw [Set.uIcc_of_le zero_le_one, ← rodInterval_def] at hy ⊢
  exact hasDerivWithinAt_derivWithin_iff.mpr (hv.differentiableOn one_ne_zero y hy)

private lemma integral_derivWithin_sq_mul_sin {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u rodInterval)
    (h0 : u 0 = 0) (h1 : u 1 = 0) (m : ℕ) :
    ∫ y in (0 : ℝ)..1,
      derivWithin (derivWithin u rodInterval) rodInterval y * Real.sin ((m : ℝ) * Real.pi * y) =
      -((m : ℝ) * Real.pi) ^ 2 * ∫ y in (0 : ℝ)..1, u y * Real.sin ((m : ℝ) * Real.pi * y) := by
  let ω := (m : ℝ) * Real.pi
  have hibp1 := ibp_rod (u := fun y ↦ Real.sin (ω * y)) (u' := fun y ↦ ω * Real.cos (ω * y))
    (fun y ↦ ((hasDerivAt_id' y).const_mul ω).sin.congr_deriv (by ring))
    (by fun_prop) (hu.derivWithin (m := 1) uniqueDiffOn_rodInterval (by norm_num))
  have hibp2 := ibp_rod (u := fun y ↦ Real.cos (ω * y)) (u' := fun y ↦ -ω * Real.sin (ω * y))
    (fun y ↦ ((hasDerivAt_id' y).const_mul ω).cos.congr_deriv (by ring))
    (by fun_prop) (hu.of_le one_le_two)
  rw [show Real.sin (ω * 1) = 0 by rw [mul_one]; exact Real.sin_nat_mul_pi m,
    show Real.sin (ω * 0) = 0 by simp, zero_mul, zero_mul, sub_zero, zero_sub] at hibp1
  rw [h1, h0, mul_zero, mul_zero, sub_zero, zero_sub] at hibp2
  rw [hibp1]; simp_rw [mul_left_comm (derivWithin u rodInterval _) ω,
    intervalIntegral.integral_const_mul, hibp2, mul_left_comm (u _) (-ω),
    intervalIntegral.integral_const_mul]; ring

private lemma steady_ode_mode_eq {K : ℝ} {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u rodInterval)
    (h0 : u 0 = 0) (h1 : u 1 = 0) (hpde : ∀ y ∈ rodInterval,
      derivWithin (derivWithin u rodInterval) rodInterval y + 2 * K * u y = K) (n : ℕ) :
    kgFreqSq K n * (2 * ∫ y in (0 : ℝ)..1, u y * Real.sin (((n + 1 : ℝ) * Real.pi) * y)) =
      -(2 * K * ∫ y in (0 : ℝ)..1, Real.sin (((n + 1 : ℝ) * Real.pi) * y)) := by
  let ω := (n + 1 : ℝ) * Real.pi
  have hibp := integral_derivWithin_sq_mul_sin hu h0 h1 (n + 1)
  rw [show (((n + 1 : ℕ) : ℝ) * Real.pi) = ω by push_cast; rfl] at hibp
  have hc2 := (hu.derivWithin (m := 1) uniqueDiffOn_rodInterval
    (by norm_num)).continuousOn_derivWithin uniqueDiffOn_rodInterval le_rfl
  have hs : ContinuousOn (fun y ↦ Real.sin (ω * y)) rodInterval := by fun_prop
  have hi1 : IntervalIntegrable (fun y ↦ derivWithin (derivWithin u rodInterval) rodInterval y *
      Real.sin (ω * y)) volume 0 1 := intervalIntegrable_rod (hc2.mul hs)
  have hi2 : IntervalIntegrable (fun y ↦ (2 * K) * (u y * Real.sin (ω * y))) volume 0 1 :=
    intervalIntegrable_rod (continuousOn_const.mul (hu.continuousOn.mul hs))
  have heq := intervalIntegral.integral_congr (μ := volume) (show Set.EqOn (fun y ↦
      derivWithin (derivWithin u rodInterval) rodInterval y * Real.sin (ω * y) +
      (2 * K) * (u y * Real.sin (ω * y))) (fun y ↦ K * Real.sin (ω * y)) (Set.uIcc 0 1) from
    fun y hy ↦ by
      rw [Set.uIcc_of_le zero_le_one, ← rodInterval_def] at hy; dsimp only
      linear_combination Real.sin (ω * y) * hpde y hy)
  rw [intervalIntegral.integral_add hi1 hi2, hibp, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at heq; rw [kgFreqSq_def]; linarith

/-- Erratum disproof (Remark 4.3): at the first resonance `K = π² / 2`, there is NO `C^2` steady
state `u₀` on `[0, 1]` solving `u₀'' + 2Ku₀ = K` with `u₀(0) = u₀(1) = 0`. -/
theorem no_steady_state_at_half_pi_sq :
    ¬ ∃ u₀ : ℝ → ℝ, ContDiffOn ℝ 2 u₀ rodInterval ∧ u₀ 0 = 0 ∧ u₀ 1 = 0 ∧
      ∀ y ∈ rodInterval, derivWithin (derivWithin u₀ rodInterval) rodInterval y +
        2 * (Real.pi ^ 2 / 2) * u₀ y = Real.pi ^ 2 / 2 := by
  rintro ⟨u₀, hu₀, h0, h1, hpde⟩
  have h := steady_ode_mode_eq hu₀ h0 h1 hpde 0
  rw [kgFreqSq_def, integral_sin_mode] at h
  simp only [CharP.cast_eq_zero, zero_add, one_mul, Nat.not_odd_zero, ↓reduceIte] at h
  rw [show Real.pi ^ 2 - 2 * (Real.pi ^ 2 / 2) = 0 by ring, zero_mul] at h
  field_simp [Real.pi_ne_zero] at h; nlinarith [Real.pi_pos]

/-- Purely oscillatory modal coefficient `c_n(τ)` solving `c_n'' + ((n+1)² π² - 2K) c_n = 0`. -/
def kgOscCoeff (K : ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  if Odd n then 0
  else if 0 < kgFreqSq K n then
    (4 * K / ((n + 1 : ℝ) * Real.pi * kgFreqSq K n)) * Real.cos (Real.sqrt (kgFreqSq K n) * τ)
  else 0
theorem kgOscCoeff_def (K : ℝ) (n : ℕ) (τ : ℝ) :
    kgOscCoeff K n τ = if Odd n then 0 else if 0 < kgFreqSq K n then
      (4 * K / ((n + 1 : ℝ) * Real.pi * kgFreqSq K n)) * Real.cos (Real.sqrt (kgFreqSq K n) * τ)
    else 0 := by rfl

/-- Modal oscillatory ODE `c_n''(τ) + ((n + 1)² π² - 2K) c_n(τ) = 0`. -/
theorem kgOscCoeff_ode (K : ℝ) (n : ℕ) (τ : ℝ) :
    deriv (deriv (kgOscCoeff K n)) τ +
      (((n + 1 : ℝ) * Real.pi) ^ 2 - 2 * K) * kgOscCoeff K n τ = 0 := by
  by_cases hcond : ¬ Odd n ∧ 0 < kgFreqSq K n
  · rcases hcond with ⟨hn, hpos⟩; let c := 4 * K / ((n + 1 : ℝ) * Real.pi * kgFreqSq K n)
    obtain ⟨_, _, hode⟩ := trig_cos_ode 0 c (Real.sqrt (kgFreqSq K n)) 0
    have hfn : kgOscCoeff K n = fun t ↦ 0 + c * Real.cos (Real.sqrt (kgFreqSq K n) * (t - 0)) :=
      funext fun t ↦ by simp [kgOscCoeff_def, hn, hpos, c]
    have hτ := hode τ; rw [Real.sq_sqrt hpos.le] at hτ
    rw [← kgFreqSq_def, hfn]; dsimp only; exact hτ.trans (mul_zero _)
  · have hz : kgOscCoeff K n = fun _ ↦ 0 := funext fun t ↦ by
      rw [kgOscCoeff_def]; split_ifs with h1 h2 <;> first | rfl | exact absurd ⟨h1, h2⟩ hcond
    simp [hz]

private def kgSteadyCoeff (K : ℝ) (n : ℕ) : ℝ :=
  if Odd n then 0 else -(4 * K / ((n + 1 : ℝ) * Real.pi * kgFreqSq K n))

private lemma kgModeCoeff_eq_steady_add_osc {K : ℝ} (hK : K < Real.pi ^ 2 / 2) (n : ℕ) (τ : ℝ) :
    kgModeCoeff K n τ = kgSteadyCoeff K n + kgOscCoeff K n τ := by
  by_cases hn : Odd n
  · simp [kgSteadyCoeff, kgOscCoeff_def, hn]
  · have hpos := kgFreqSq_pos_of_lt hK n
    rw [kgModeCoeff_of_even_pos hn hpos, kgSteadyCoeff, kgOscCoeff_def]
    simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hn, ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
    ring

private lemma kgSteadyCoeff_bound {K : ℝ} (hK : K < Real.pi ^ 2 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |kgSteadyCoeff K n| ≤ C / ((n + 1 : ℝ) ^ 3) := by
  obtain ⟨C, hC, hbd⟩ := kgModeCoeff_bound_of_lt hK; refine ⟨C, hC, fun n ↦ ?_⟩
  by_cases hn : Odd n
  · simp only [kgSteadyCoeff, ite_eq_left_iff.mpr fun h ↦ absurd hn h, abs_zero]; positivity
  · have hpos := kgFreqSq_pos_of_lt hK n; have hτ := hbd n (Real.pi / Real.sqrt (kgFreqSq K n))
    rw [kgModeCoeff_of_even_pos hn hpos, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne',
      Real.cos_pi] at hτ
    have habs : |-(4 * K / ((n + 1 : ℝ) * Real.pi * kgFreqSq K n)) * (1 - -1)| =
        2 * |kgSteadyCoeff K n| := by
      simp only [kgSteadyCoeff, ite_eq_right_iff.mpr fun h ↦ absurd h hn, abs_mul, abs_neg]
      norm_num; ring
    rw [habs] at hτ; linarith [abs_nonneg (kgSteadyCoeff K n)]

private lemma steadyCoeff_eq_integral {K : ℝ} (hK : K < Real.pi ^ 2 / 2) (n : ℕ) :
    2 * ∫ y in (0 : ℝ)..1, kgSteadyState K y * Real.sin (((n + 1 : ℝ) * Real.pi) * y) =
      kgSteadyCoeff K n := by
  obtain ⟨hc2, h0, h1, hpde⟩ := kgSteadyState_ode hK
  have hf := steady_ode_mode_eq hc2 h0 h1 hpde n
  have hne : kgFreqSq K n ≠ 0 := (kgFreqSq_pos_of_lt hK n).ne'; rw [integral_sin_mode] at hf
  by_cases hn : Odd n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h, mul_zero, neg_zero] at hf
    rw [kgSteadyCoeff, ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    exact (mul_eq_zero.mp hf).resolve_left hne
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn] at hf
    rw [kgSteadyCoeff, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    have hpi : ((n + 1 : ℝ) * Real.pi) ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    rw [hf]; field_simp [hne, hpi]; ring

section OddFourier

local instance instFactTwoPos : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

private lemma fourier_two_coe (k : ℤ) (x : ℝ) :
    @fourier 2 k (x : AddCircle (2 : ℝ)) = (Real.cos ((k : ℝ) * Real.pi * x) : ℂ) +
      Complex.I * (Real.sin ((k : ℝ) * Real.pi * x) : ℂ) := by
  rw [fourier_coe_apply]
  trans Complex.exp ((((k : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I)
  · congr 1; push_cast; ring
  · rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring

private def oddExt (u : ℝ → ℝ) (x : ℝ) : ℂ := if x < 0 then (-u (-x) : ℂ) else (u x : ℂ)

private lemma oddExt_continuousOn {u : ℝ → ℝ} (hc : Continuous u) (h0 : u 0 = 0) :
    ContinuousOn (oddExt u) (Set.Icc (-1) 1) := by
  rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (-1 : ℝ) ≤ 0) zero_le_one]
  refine ContinuousOn.union_of_isClosed (((Complex.continuous_ofReal.comp
    (hc.comp continuous_neg)).neg).continuousOn.congr fun x hx ↦ ?_)
    ((Complex.continuous_ofReal.comp hc).continuousOn.congr fun x hx ↦ by
      simp [oddExt, not_lt.mpr hx.1]) isClosed_Icc isClosed_Icc
  rcases lt_or_eq_of_le hx.2 with hlt | rfl <;> simp [oddExt, *]

private lemma exists_odd_addCircle_coeff {u : ℝ → ℝ} (hc : Continuous u) (h0 : u 0 = 0)
    (h1 : u 1 = 0) : ∃ G : C(AddCircle (2 : ℝ), ℂ),
      (∀ x ∈ Set.Ioc (-1 : ℝ) 1, G (x : AddCircle (2 : ℝ)) = oddExt u x) ∧
      ∀ k : ℤ, fourierCoeff G k = -Complex.I *
        ((∫ x in (0 : ℝ)..1, u x * Real.sin ((k : ℝ) * Real.pi * x) : ℝ) : ℂ) := by
  have hper : oddExt u (-1) = oddExt u (-1 + 2) := by
    simp [oddExt, show (-1 : ℝ) < 0 by norm_num, show (-1 : ℝ) + 2 = 1 by norm_num, h1]
  let G : C(AddCircle (2 : ℝ), ℂ) := ⟨AddCircle.liftIoc 2 (-1) (oddExt u),
    AddCircle.liftIoc_continuous hper
      (by rw [show (-1 : ℝ) + 2 = 1 by norm_num]; exact oddExt_continuousOn hc h0)⟩
  have hG : ∀ x ∈ Set.Ioc (-1 : ℝ) 1, G (x : AddCircle (2 : ℝ)) = oddExt u x := fun x hx ↦
    AddCircle.liftIoc_coe_apply (p := 2) (a := (-1 : ℝ)) (f := oddExt u)
      ⟨hx.1, by linarith [hx.2]⟩
  refine ⟨G, hG, fun k ↦ ?_⟩
  let f : ℝ → ℂ := fun x ↦ @fourier 2 (-k) (x : AddCircle (2 : ℝ)) * oddExt u x
  have hcf : ContinuousOn f (Set.Icc (-1) 1) := ((map_continuous (fourier (-k))).comp
    (AddCircle.continuous_mk' 2)).continuousOn.mul (oddExt_continuousOn hc h0)
  have hi (a b : ℝ) (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
      IntervalIntegrable f volume a b := (hcf.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hi_n : IntervalIntegrable (fun x ↦ f (-x)) volume 0 1 := ContinuousOn.intervalIntegrable
    (hcf.comp continuousOn_neg fun x hx ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hx; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  rw [fourierCoeff_eq_intervalIntegral G k (-1), one_div, Complex.real_smul,
    show (-1 : ℝ) + 2 = 1 by norm_num, show ∫ x in (-1 : ℝ)..1, @fourier 2 (-k)
      (x : AddCircle (2 : ℝ)) • G x = ∫ x in (-1 : ℝ)..1, f x from
      intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ by
        rw [Set.uIoc_of_le (by norm_num)] at hx
        exact congrArg (@fourier 2 (-k) (x : AddCircle (2 : ℝ)) * ·) (hG x hx)),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-1) 0 (by simp) (by simp))
      (hi 0 1 (by simp) (by simp)),
    show ∫ x in (-1 : ℝ)..0, f x = ∫ x in (0 : ℝ)..1, f (-x) by
      simp [intervalIntegral.integral_comp_neg], ← intervalIntegral.integral_add hi_n
      (hi 0 1 (by simp) (by simp)), show ∫ x in (0 : ℝ)..1, (f (-x) + f x) = ∫ x in (0 : ℝ)..1,
      -2 * Complex.I * ((u x * Real.sin ((k : ℝ) * Real.pi * x) : ℝ) : ℂ) from
      intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hx
        simp only [f, oddExt, ite_eq_left_iff.mpr fun h ↦ absurd (neg_lt_zero.mpr hx.1) h,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx.1.le), neg_neg, fourier_two_coe,
          Int.cast_neg, show -(k : ℝ) * Real.pi * (-x) = (k : ℝ) * Real.pi * x by ring,
          show -(k : ℝ) * Real.pi * x = -((k : ℝ) * Real.pi * x) by ring, Real.cos_neg,
          Real.sin_neg]; push_cast; ring),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]; push_cast; ring

private lemma kgSteadyState_fourier_sum {K : ℝ} (hK : K < Real.pi ^ 2 / 2)
    {y : ℝ} (hy : y ∈ rodInterval) :
    ∑' n : ℕ, kgSteadyCoeff K n * Real.sin (((n + 1 : ℝ) * Real.pi) * y) = kgSteadyState K y := by
  obtain ⟨G, hG, hcoeff⟩ := exists_odd_addCircle_coeff (kgSteadyState_core hK).1.continuous
    (kgSteadyState_bdry hK).1 (kgSteadyState_bdry hK).2
  have hcoeff_neg : ∀ k : ℤ, fourierCoeff G (-k) = -fourierCoeff G k := fun k ↦ by
    simp only [hcoeff, Int.cast_neg, neg_mul, Real.sin_neg, mul_neg,
      intervalIntegral.integral_neg, Complex.ofReal_neg]
  have hcoeff_pos : ∀ n : ℕ, fourierCoeff G ((n + 1 : ℕ) : ℤ) =
      -Complex.I * ((kgSteadyCoeff K n / 2 : ℝ) : ℂ) := fun n ↦ by
    rw [hcoeff]; congr 2; rw [← steadyCoeff_eq_integral hK n]
    simp_rw [Int.cast_natCast, Nat.cast_add_one, mul_assoc]; ring
  obtain ⟨C, _, hC⟩ := kgSteadyCoeff_bound hK
  have hsp : Summable (fun n : ℕ ↦ fourierCoeff G (n + 1 : ℤ)) :=
    .of_norm_bounded (summable_inv_succ_cube C) fun n ↦ by
      rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, hcoeff_pos n, norm_mul,
        norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (two_pos : (0 : ℝ) < 2)]
      exact (div_le_self (abs_nonneg _) one_le_two).trans (hC n)
  have hsn : Summable (fun n : ℕ ↦ fourierCoeff G (-(n + 1 : ℤ))) := by
    simpa only [hcoeff_neg] using hsp.neg
  have hpt := has_pointwise_sum_fourier_series_of_summable
    (Summable.of_add_one_of_neg_add_one hsp hsn) (y : AddCircle (2 : ℝ))
  have hym := mem_rodInterval_iff.mp hy
  have hGy : G (y : AddCircle (2 : ℝ)) = (kgSteadyState K y : ℂ) := by
    rw [hG y ⟨by linarith [hym.1], hym.2⟩]; simp [oddExt, not_lt.mpr hym.1]
  let ψ : ℤ → ℂ := fun i ↦ fourierCoeff G i • @fourier 2 i (y : AddCircle (2 : ℝ))
  have hp : Summable (fun n : ℕ ↦ ψ ((n : ℤ) + 1)) :=
    hpt.summable.comp_injective fun _ _ h ↦ by omega
  have hn : Summable (fun n : ℕ ↦ ψ (-((n : ℤ) + 1))) :=
    hpt.summable.comp_injective fun _ _ h ↦ by omega
  have hpair : ∀ n : ℕ, ψ ((n : ℤ) + 1) + ψ (-((n : ℤ) + 1)) =
      ((kgSteadyCoeff K n * Real.sin (((n + 1 : ℝ) * Real.pi) * y) : ℝ) : ℂ) := fun n ↦ by
    simp only [ψ]; rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, hcoeff_neg,
      hcoeff_pos n, smul_eq_mul, smul_eq_mul, fourier_two_coe, fourier_two_coe]
    simp only [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg, Real.sin_neg]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hsum : (kgSteadyState K y : ℂ) =
      ∑' n : ℕ, ((kgSteadyCoeff K n * Real.sin (((n + 1 : ℝ) * Real.pi) * y) : ℝ) : ℂ) := by
    calc (kgSteadyState K y : ℂ) = G (y : AddCircle (2 : ℝ)) := hGy.symm
      _ = ∑' i : ℤ, ψ i := hpt.tsum_eq.symm
      _ = ∑' n : ℕ, (ψ ((n : ℤ) + 1) + ψ (-((n : ℤ) + 1))) := by
          rw [tsum_of_add_one_of_neg_add_one (f := ψ) hp hn]
          simp only [ψ, hcoeff 0, Int.cast_zero, zero_mul, Real.sin_zero, mul_zero,
            intervalIntegral.integral_zero, Complex.ofReal_zero, zero_smul, add_zero]
          exact (hp.tsum_add hn).symm
      _ = _ := tsum_congr hpair
  rw [← Complex.ofReal_tsum] at hsum; exact (Complex.ofReal_inj.mp hsum).symm

end OddFourier

/-- Steady-state plus purely oscillatory separation of `kgSeries K` for `K < π² / 2` on `[0, 1]`. -/
theorem kgSeries_eq_steady_add_oscillatory {K : ℝ} (hK : K < Real.pi ^ 2 / 2)
    (τ : ℝ) {y : ℝ} (hy : y ∈ rodInterval) :
    kgSeries K (τ, y) = kgSteadyState K y +
      ∑' n : ℕ, kgOscCoeff K n τ * Real.sin (((n + 1 : ℝ) * Real.pi) * y) := by
  obtain ⟨C, _, hC⟩ := kgSteadyCoeff_bound hK
  have hs1 : Summable (fun n : ℕ ↦ kgSteadyCoeff K n * Real.sin (((n + 1 : ℝ) * Real.pi) * y)) :=
    .of_norm_bounded (summable_inv_succ_cube C) fun n ↦
      (Real.norm_eq_abs _).trans_le (abs_mul_sin_le (hC n) _)
  have hs2 := (summable_kgSeries K (τ, y)).sub hs1
  simp_rw [← sub_mul, kgModeCoeff_eq_steady_add_osc hK, add_sub_cancel_left] at hs2
  have hadd : (fun n : ℕ ↦ kgModeCoeff K n τ * Real.sin (((n + 1 : ℝ) * Real.pi) * y)) =
      fun n ↦ kgSteadyCoeff K n * Real.sin (((n + 1 : ℝ) * Real.pi) * y) +
        kgOscCoeff K n τ * Real.sin (((n + 1 : ℝ) * Real.pi) * y) :=
    funext fun n ↦ by rw [kgModeCoeff_eq_steady_add_osc hK n τ]; ring
  rw [kgSeries_def, hadd, hs1.tsum_add hs2, kgSteadyState_fourier_sum hK hy]

/-! ### 5. Temporal Boundedness vs. Unboundedness Dichotomy -/

/-- For `K < π² / 2`, the linearized Klein–Gordon series solution is globally bounded in time. -/
theorem kgSeries_bdd_of_lt_half_pi_sq {K : ℝ} (hK : K < Real.pi ^ 2 / 2) :
    ∃ M : ℝ, ∀ τ : ℝ, 0 ≤ τ → spatialSupNorm (kgSeries K) τ ≤ M := by
  obtain ⟨C, _, hC⟩ := kgModeCoeff_bound_of_lt hK
  refine ⟨∑' n : ℕ, C / ((n + 1 : ℝ) ^ 3), fun τ _ ↦ ?_⟩
  rw [spatialSupNorm_le_iff
    ((continuous_kgSeries K).comp (continuous_const.prodMk continuous_id)).continuousOn]
  refine fun y _ ↦ (kgSeries_def K (τ, y) ▸ Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm
    (summable_kgSeries K (τ, y)).norm).trans ((summable_kgSeries K (τ, y)).norm.tsum_le_tsum
      (fun n ↦ (Real.norm_eq_abs _).trans_le (abs_mul_sin_le (hC n τ) _))
      (summable_inv_succ_cube C))

/-- For `K ≥ π² / 2`, the linearized Klein–Gordon series solution is unbounded as `τ → ∞`
(growing quadratically at `K = π² / 2` and exponentially for `K > π² / 2`). -/
theorem kgSeries_unbdd_of_half_pi_sq_le {K : ℝ} (hK : Real.pi ^ 2 / 2 ≤ K) :
    ∀ M : ℝ, ∃ τ : ℝ, 0 ≤ τ ∧ M < spatialSupNorm (kgSeries K) τ := by
  have hproj : ∀ τ : ℝ, |kgModeCoeff K 0 τ| ≤ 2 * spatialSupNorm (kgSeries K) τ := fun τ ↦ by
    rw [← kgSeries_mode_projection K τ 0, abs_mul, abs_of_pos two_pos]
    have hc : ContinuousOn (fun y ↦ kgSeries K (τ, y)) rodInterval :=
      ((continuous_kgSeries K).comp (continuous_const.prodMk continuous_id)).continuousOn
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := spatialSupNorm (kgSeries K) τ)
      (f := fun y ↦ kgSeries K (τ, y) * Real.sin ((((0 : ℕ) + 1 : ℝ) * Real.pi) * y))
      fun y hy ↦ (Real.norm_eq_abs _).trans_le (abs_mul_sin_le (abs_le_spatialSupNorm hc
        (mem_rodInterval_iff.mpr (by rw [Set.uIoc_of_le zero_le_one] at hy
                                     exact ⟨hy.1.le, hy.2⟩))) _)
    rw [Real.norm_eq_abs, show |(1 : ℝ) - 0| = 1 by norm_num, mul_one] at hn; linarith
  intro M; have hfreq0 : kgFreqSq K 0 ≤ 0 := by rw [kgFreqSq_def]; norm_num; linarith
  rcases eq_or_lt_of_le hfreq0 with hzero | hneg
  · let τ : ℝ := max M 0 + 2; refine ⟨τ, by positivity, ?_⟩
    have hm : kgModeCoeff K 0 τ = -Real.pi * τ ^ 2 := by
      rw [kgModeCoeff_of_even_zero Nat.not_odd_zero hzero,
        show K = Real.pi ^ 2 / 2 by rw [kgFreqSq_def] at hzero; norm_num at hzero; linarith]
      field_simp [Real.pi_ne_zero]; ring
    have hb := hproj τ
    rw [hm, abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_of_nonneg (sq_nonneg τ)] at hb
    nlinarith [Real.two_le_pi, le_max_right M 0, le_max_left M 0]
  · let γ := Real.sqrt (-kgFreqSq K 0); have hγ : 0 < γ := Real.sqrt_pos.mpr (neg_pos.mpr hneg)
    let c₀ := 4 * K / ((0 + 1 : ℝ) * Real.pi * (-kgFreqSq K 0))
    have hc₀ : 0 < c₀ := by
      have : 0 < K := lt_of_lt_of_le (by positivity) hK
      have := neg_pos.mpr hneg; dsimp [c₀]; positivity
    let τ := (4 * (max M 0 + 1) / c₀ + 1) / γ; refine ⟨τ, by dsimp [τ]; positivity, ?_⟩
    have hγτ : γ * τ = 4 * (max M 0 + 1) / c₀ + 1 := mul_div_cancel₀ _ hγ.ne'
    have hcosh : (γ * τ - 1) / 2 ≤ Real.cosh (γ * τ) - 1 := by
      rw [Real.cosh_eq]; linarith [Real.add_one_le_exp (γ * τ), (Real.exp_pos (-(γ * τ))).le]
    have hm : |kgModeCoeff K 0 τ| = c₀ * (Real.cosh (γ * τ) - 1) := by
      rw [kgModeCoeff_of_even_neg Nat.not_odd_zero hneg, show 4 * K / (((0 : ℕ) + 1 : ℝ) *
          Real.pi * (-kgFreqSq K 0)) = c₀ by dsimp [c₀]; norm_num, abs_mul, abs_neg,
        abs_of_pos hc₀, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh _))]
    have hlow : 2 * (max M 0 + 1) ≤ c₀ * (Real.cosh (γ * τ) - 1) :=
      (show 2 * (max M 0 + 1) = c₀ * ((γ * τ - 1) / 2) by
        rw [hγτ]; field_simp [hc₀.ne']; ring).trans_le (mul_le_mul_of_nonneg_left hcosh hc₀.le)
    linarith [hproj τ, hm, le_max_left M 0]

/-- Sharp stability dichotomy (Remark 4.3): `kgSeries K` is globally bounded on `[0, ∞) × [0, 1]`
if and only if `K < π² / 2`. -/
theorem kgSeries_bounded_iff (K : ℝ) :
    (∃ M : ℝ, ∀ τ : ℝ, 0 ≤ τ → spatialSupNorm (kgSeries K) τ ≤ M) ↔ K < Real.pi ^ 2 / 2 :=
  ⟨fun ⟨M, hM⟩ ↦ (by by_contra! h; obtain ⟨τ, hτ, _⟩ := kgSeries_unbdd_of_half_pi_sq_le h M
                     linarith [hM τ hτ]), kgSeries_bdd_of_lt_half_pi_sq⟩

end Papers.arxiv_2507_21227
