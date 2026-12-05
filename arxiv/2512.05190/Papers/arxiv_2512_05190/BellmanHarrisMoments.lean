module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farshid Jafarpour, "Exactly Solvable
   Population Model with Square-Root Growth Noise and Cell-Size Regulation", arXiv:2512.05190
   (v2), https://arxiv.org/abs/2512.05190, DOI: https://doi.org/10.1103/tld7-xr8p. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2512_05190.BellmanHarris
public import Papers.arxiv_2512_05190.DeterministicDivision
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic

import PaperLib.Combinatorics.Enumerative.Stirling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Group.Convolution.Power

/-!
# Bellman–Harris Moments and Compound Poisson–Exponential Distribution

Formalization of the exponential growth prefactor identity and asymptotic expansion, the
Bellman–Harris branching moment recursion, the closed-form Laguerre polynomial moments, and the
compound Poisson–exponential stationary population-size law from Farshid Jafarpour,
"Exactly Solvable Population Model with Square-Root Growth Noise and Cell-Size Regulation"
(`arXiv:2512.05190v2`).

## Source correspondence

- `main.tex`, Section 3.3 (`\label{eq:exp_prefactor}` Eq. 22,
  Eq. 23, `\label{eq:mom_rec}` Eq. 24, Eq. 25, `\label{eq:MRD}` Eq. 26) and Appendix A
  (`\label{sec:mom_rec}`, Eqs. 60–62).
-/

namespace Papers.arxiv_2512_05190

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped Asymptotics ENNReal NNReal

public section

/-! ### Exponential Growth Prefactor and Deterministic Population Mean Size -/

/-- For `0 < σ`, the exponential population-growth prefactor `c = -1 / (4 * \tilde ρ'(1))` equals
the reciprocal of the steady-state population mean cell size `detMeanSize σ`. -/
theorem expGrowthPrefactor_eq_inv_detMeanSize {σ : ℝ} (hσ : 0 < σ) :
    expGrowthPrefactor σ = (detMeanSize σ)⁻¹ := by
  rw [expGrowthPrefactor_eq hσ.ne', detMeanSize_eq hσ]; congr 1; ring

/-- Small-`σ` expansion of the exponential growth prefactor:
`expGrowthPrefactor σ = (2 * Real.log 2 - σ ^ 2)⁻¹ + O(exp (-1 / σ ^ 2))` as `σ → 0⁺`. -/
theorem isBigO_expGrowthPrefactor_sub :
    (fun σ : ℝ ↦ expGrowthPrefactor σ - (2 * Real.log 2 - σ ^ 2)⁻¹) =O[𝓝[>] 0]
      (fun σ : ℝ ↦ Real.exp (-1 / σ ^ 2)) := by
  obtain ⟨C, hC⟩ := isBigO_detMeanSize_sub.bound
  have hlog : (5 / 4 : ℝ) < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hsq_tend : Tendsto (fun σ : ℝ ↦ σ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2 : Continuous fun σ : ℝ ↦ σ ^ 2).tendsto 0).mono_left
      nhdsWithin_le_nhds
  refine Asymptotics.IsBigO.of_bound (2 * max C 1) ?_
  filter_upwards [self_mem_nhdsWithin, hC,
    hsq_tend (Iio_mem_nhds (by positivity : 0 < 1 / (4 * max C 1))),
    hsq_tend (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
    with σ (hσ0 : 0 < σ) hbound (hσC : σ ^ 2 < 1 / (4 * max C 1)) (hσq : σ ^ 2 < 1 / 4)
  have hbound' : |detMeanSize σ - (2 * Real.log 2 - σ ^ 2)| ≤
      max C 1 * Real.exp (-1 / σ ^ 2) := by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_nonneg _)] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.exp_nonneg _))
  have hexp_le : Real.exp (-1 / σ ^ 2) ≤ σ ^ 2 := by
    rw [show -1 / σ ^ 2 = -(1 / σ ^ 2) by ring, Real.exp_neg]
    exact (inv_anti₀ (div_pos one_pos (sq_pos_of_pos hσ0)) (by
      linarith [Real.add_one_le_exp (1 / σ ^ 2)])).trans_eq (by field_simp [hσ0.ne'])
  have hCexp : max C 1 * Real.exp (-1 / σ ^ 2) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans
      ((mul_lt_mul_of_pos_left hσC (by positivity)).trans_eq (by field_simp)).le
  have hden0 : 1 ≤ 2 * Real.log 2 - σ ^ 2 := by linarith
  have hmean_ge : 1 / 2 ≤ detMeanSize σ := by linarith [(abs_le.mp hbound').1]
  rw [expGrowthPrefactor_eq_inv_detMeanSize hσ0, Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.exp_nonneg _),
    show (detMeanSize σ)⁻¹ - (2 * Real.log 2 - σ ^ 2)⁻¹ =
      -(detMeanSize σ - (2 * Real.log 2 - σ ^ 2)) / (detMeanSize σ * (2 * Real.log 2 - σ ^ 2)) by
      field_simp [(by linarith : detMeanSize σ ≠ 0), (by linarith : 2 * Real.log 2 - σ ^ 2 ≠ 0)]
      ring, abs_div, abs_neg]
  exact (div_le_div₀ (by positivity) hbound' (by norm_num)
    (by rw [abs_of_pos (by positivity)]; nlinarith :
      (1 / 2 : ℝ) ≤ |detMeanSize σ * (2 * Real.log 2 - σ ^ 2)|)).trans_eq (by ring)

/-! ### Bellman–Harris Branching Moment Recursion -/

/-- First-generation Bellman–Harris branching moment decomposition: if `W = X * (W₁ + W₂) *
exp (-Λ * T)` where `X ∈ {0, 1}`, `(X, T)` is independent of `(W₁, W₂)`, `W₁` and `W₂` are
independent with moments `a k = ∫ x, W₁ x ^ k ∂P = ∫ x, W₂ x ^ k ∂P`, and
`∫ x, X x * exp (-m * Λ * T x) ∂P = ρ_tilde (m * Λ)`, then
`∫ x, W x ^ m ∂P = ρ_tilde (m * Λ) * ∑ j ∈ range (m + 1), m.choose j * a j * a (m - j)`. -/
theorem bellmanHarris_branching_moment_sum {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X T W₁ W₂ : Ω → ℝ} {ρ_tilde : ℝ → ℝ} {a : ℕ → ℝ} {Λ : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hX : ∀ x : Ω, X x = 0 ∨ X x = 1)
    (hW1_int : ∀ k ≤ m, Integrable (fun x ↦ W₁ x ^ k) P)
    (hW2_int : ∀ k ≤ m, Integrable (fun x ↦ W₂ x ^ k) P)
    (hXT_int : Integrable (fun x ↦ X x * Real.exp (-(m : ℝ) * Λ * T x)) P)
    (hW1_mom : ∀ k ≤ m, ∫ x, W₁ x ^ k ∂P = a k) (hW2_mom : ∀ k ≤ m, ∫ x, W₂ x ^ k ∂P = a k)
    (hXT_mom : ∫ x, X x * Real.exp (-(m : ℝ) * Λ * T x) ∂P = ρ_tilde ((m : ℝ) * Λ))
    (hindep_W : IndepFun W₁ W₂ P)
    (hindep_XT : IndepFun (fun x ↦ X x * Real.exp (-(m : ℝ) * Λ * T x))
      (fun x ↦ (W₁ x + W₂ x) ^ m) P) :
    ∫ x, (X x * (W₁ x + W₂ x) * Real.exp (-Λ * T x)) ^ m ∂P =
      ρ_tilde ((m : ℝ) * Λ) *
        ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * a j * a (m - j) := by
  have hpoint : (fun x ↦ (X x * (W₁ x + W₂ x) * Real.exp (-Λ * T x)) ^ m) =
      fun x ↦ (X x * Real.exp (-(m : ℝ) * Λ * T x)) * (W₁ x + W₂ x) ^ m := by
    ext x
    have hXm : X x ^ m = X x := by
      rcases hX x with h0 | h1 <;> [rw [h0, zero_pow (by omega)]; rw [h1, one_pow]]
    have hexp : Real.exp (-Λ * T x) ^ m = Real.exp (-(m : ℝ) * Λ * T x) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [mul_right_comm (X x) (W₁ x + W₂ x), mul_pow, mul_pow, hXm, hexp]
  have hterm_int : ∀ j ∈ Finset.range (m + 1),
      Integrable (fun x ↦ (m.choose j : ℝ) * (W₁ x ^ j * W₂ x ^ (m - j))) P := fun j hj ↦
    ((hindep_W.comp (measurable_id.pow_const j) (measurable_id.pow_const (m - j))).integrable_mul
      (hW1_int j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      (hW2_int (m - j) (by have := Finset.mem_range.mp hj; omega))).const_mul _
  have hbin : (fun x ↦ (W₁ x + W₂ x) ^ m) =
      fun x ↦ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (W₁ x ^ j * W₂ x ^ (m - j)) := by
    ext x; rw [add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_int : Integrable (fun x ↦ (W₁ x + W₂ x) ^ m) P := by
    rw [hbin]; exact integrable_finsetSum _ hterm_int
  rw [hpoint, show ∫ x, (X x * Real.exp (-(m : ℝ) * Λ * T x)) * (W₁ x + W₂ x) ^ m ∂P =
      (∫ x, X x * Real.exp (-(m : ℝ) * Λ * T x) ∂P) * ∫ x, (W₁ x + W₂ x) ^ m ∂P from by
      simpa only [Pi.mul_apply] using hindep_XT.integral_mul_eq_mul_integral hXT_int.1 hsum_int.1,
    hXT_mom, hbin, integral_finsetSum _ hterm_int]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hind := hindep_W.comp (measurable_id.pow_const j) (measurable_id.pow_const (m - j))
  rw [integral_const_mul, show ∫ x, W₁ x ^ j * W₂ x ^ (m - j) ∂P =
      (∫ x, W₁ x ^ j ∂P) * ∫ x, W₂ x ^ (m - j) ∂P from by
      simpa only [Pi.mul_apply, Function.comp_apply, id_eq] using
        hind.integral_mul_eq_mul_integral (hW1_int j hjm).1 (hW2_int (m - j) (by omega)).1,
    hW1_mom j hjm, hW2_mom (m - j) (by omega)]; ring

/-- Bellman–Harris moment recursion obtained by isolating the `j = 0` and `j = m` boundary terms
in the binomial moment sum. -/
theorem bellmanHarris_branching_moment_rec {ρ_tilde : ℝ → ℝ} {a : ℕ → ℝ} {Λ : ℝ} {m : ℕ}
    (hm : 2 ≤ m) (ha0 : a 0 = 1) (hden : 1 - 2 * ρ_tilde ((m : ℝ) * Λ) ≠ 0)
    (hsum : a m = ρ_tilde ((m : ℝ) * Λ) *
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * a j * a (m - j)) :
    a m = (ρ_tilde ((m : ℝ) * Λ) / (1 - 2 * ρ_tilde ((m : ℝ) * Λ))) *
      ∑ j ∈ Finset.Ico 1 m, (m.choose j : ℝ) * a j * a (m - j) := by
  have hsplit : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * a j * a (m - j) =
      2 * a m + ∑ j ∈ Finset.Ico 1 m, (m.choose j : ℝ) * a j * a (m - j) := by
    rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, ha0,
      Nat.choose_self, Nat.sub_self, mul_one]; ring
  rw [hsplit] at hsum; rw [div_mul_eq_mul_div, eq_div_iff hden]; linarith

/-! ### Closed-Form Laguerre Moments -/

/-- Closed-form Laguerre polynomial moments `a_m` of the asymptotic rescaled population-size
variable `W`. -/
noncomputable def bhMomentClosed (σ : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m,
    ((m - 1).choose (k - 1) : ℝ) * (m.factorial : ℝ) / (k.factorial : ℝ) * σ ^ (2 * (m - k))

@[simp]
lemma bhMomentClosed_apply (σ : ℝ) (m : ℕ) :
    bhMomentClosed σ m =
      ∑ k ∈ Finset.Icc 1 m,
        ((m - 1).choose (k - 1) : ℝ) * (m.factorial : ℝ) / (k.factorial : ℝ) *
          σ ^ (2 * (m - k)) := by unfold bhMomentClosed; rfl

/-- Normalization `a_1 = 1` of the closed-form Laguerre moments. -/
theorem bhMomentClosed_one (σ : ℝ) : bhMomentClosed σ 1 = 1 := by simp [bhMomentClosed_apply]

private lemma bhMomentClosed_nonneg (σ : ℝ) (m : ℕ) : 0 ≤ bhMomentClosed σ m :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (by rw [pow_mul]; positivity)

private lemma sum_Icc_choose_mul_choose {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ m) :
    ∑ j ∈ Finset.Icc a (m - b), (j - 1).choose (a - 1) * (m - j - 1).choose (b - 1) =
      (m - 1).choose (a + b - 1) := by
  revert b; induction m with
  | zero => intro b hb hab; omega
  | succ m ih =>
    intro b hb hab
    rcases eq_or_lt_of_le hab with heq | hlt
    · rw [show m + 1 - b = a by omega, Finset.Icc_self, Finset.sum_singleton,
        show m + 1 - a - 1 = b - 1 by omega, Nat.choose_self, Nat.choose_self, mul_one,
        show a + b - 1 = m by omega, show m + 1 - 1 = m by omega, Nat.choose_self]
    · have hsplit : Finset.Icc a (m + 1 - b) = insert (m + 1 - b) (Finset.Icc a (m - b)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        show m + 1 - (m + 1 - b) - 1 = b - 1 by omega, Nat.choose_self, mul_one,
        show m + 1 - b - 1 = m - b by omega]
      rcases eq_or_lt_of_le hb with rfl | hb1
      · have ih1 := ih le_rfl (by omega : a + 1 ≤ m)
        simp only [Nat.sub_self, Nat.choose_zero_right, mul_one] at ih1 ⊢
        rw [ih1, show m + 1 - 1 = (m - 1) + 1 by omega,
          show a + 1 - 1 = (a - 1) + 1 by omega, Nat.choose_succ_succ, add_comm]
      · have hstep : ∑ j ∈ Finset.Icc a (m - b),
            (j - 1).choose (a - 1) * (m + 1 - j - 1).choose (b - 1) =
            (∑ j ∈ Finset.Icc a (m - b),
              (j - 1).choose (a - 1) * (m - j - 1).choose (b - 1)) +
            ∑ j ∈ Finset.Icc a (m - b),
              (j - 1).choose (a - 1) * (m - j - 1).choose (b - 2) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjm : j ≤ m - b := (Finset.mem_Icc.mp hj).2
          rw [show m + 1 - j - 1 = (m - j - 1) + 1 by omega,
            show b - 1 = (b - 2) + 1 by omega, Nat.choose_succ_succ, mul_add]; ring
        have ihA := ih (by omega : 1 ≤ b) (by omega : a + b ≤ m)
        have ihB := ih (by omega : 1 ≤ b - 1) (by omega : a + (b - 1) ≤ m)
        rw [show Finset.Icc a (m - (b - 1)) = insert (m - (b - 1)) (Finset.Icc a (m - b)) by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
          show m - (b - 1) - 1 = m - b by omega,
          show m - (m - (b - 1)) - 1 = b - 2 by omega, show b - 1 - 1 = b - 2 by omega,
          Nat.choose_self, mul_one] at ihB
        rw [show m + 1 - 1 = (m - 1) + 1 by omega,
          show a + b - 1 = (a + (b - 1) - 1) + 1 by omega, Nat.choose_succ_succ,
          show (a + (b - 1) - 1).succ = a + b - 1 by omega]; omega

private lemma sum_Ioo_factorial_inv (k : ℕ) (hk : 2 ≤ k) :
    ∑ a ∈ Finset.Ioo 0 k, (1 : ℝ) / ((a.factorial : ℝ) * ((k - a).factorial : ℝ)) =
      ((2 : ℝ) ^ k - 2) / (k.factorial : ℝ) := by
  have hbin : (∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ)) = (2 : ℝ) ^ k := by
    exact_mod_cast Nat.sum_range_choose k
  rw [Finset.sum_range_succ, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega)] at hbin
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one] at hbin
  rw [show Finset.Ico 1 k = Finset.Ioo 0 k by ext a; simp; omega] at hbin
  have hterm : ∀ a ∈ Finset.Ioo 0 k, (k.choose a : ℝ) = (k.factorial : ℝ) *
      (1 / ((a.factorial : ℝ) * ((k - a).factorial : ℝ))) := fun a ha ↦ by
    have hc : ((k.choose a * a.factorial * (k - a).factorial : ℕ) : ℝ) = (k.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Finset.mem_Ioo.mp ha).2.le
    push_cast at hc; rw [← hc]
    field_simp [(by positivity : (a.factorial : ℝ) ≠ 0),
      (by positivity : ((k - a).factorial : ℝ) ≠ 0)]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hbin
  field_simp [(by positivity : (k.factorial : ℝ) ≠ 0)]; linarith

/-- Verification that `bhMomentClosed σ m` solves the Bellman–Harris moment recursion for all
`m ≥ 2` and `σ ≠ 0`. -/
theorem bhMomentClosed_rec {σ : ℝ} (hσ : σ ≠ 0) {m : ℕ} (hm : 2 ≤ m) :
    bhMomentClosed σ m =
      (genTimeLaplace σ 1 2 m / (1 - 2 * genTimeLaplace σ 1 2 m)) *
        ∑ j ∈ Finset.Ico 1 m, (m.choose j : ℝ) * bhMomentClosed σ j *
          bhMomentClosed σ (m - j) := by
  have hpow_pos : ∀ r : ℕ, 0 < σ ^ (2 * r) := fun r ↦ by rw [pow_mul]; positivity
  let P1 : ℝ := bhMomentClosed σ m
  let P2 : ℝ := ∑ k ∈ Finset.Icc 1 m,
    ((m - 1).choose (k - 1) : ℝ) * (m.factorial : ℝ) / (k.factorial : ℝ) *
      (2 : ℝ) ^ k * σ ^ (2 * (m - k))
  have hrho : genTimeLaplace σ 1 2 m = P1 / P2 := by
    rw [genTimeLaplace_natCast hσ (by omega : 1 ≤ m)]
    have hshift (c : ℝ) : (∑ k ∈ Finset.range m, ((m - 1).choose k : ℝ) * c ^ (k + 1) /
          (((k + 1).factorial : ℝ) * σ ^ (2 * k))) * ((m.factorial : ℝ) * σ ^ (2 * (m - 1))) =
        ∑ k ∈ Finset.Icc 1 m, ((m - 1).choose (k - 1) : ℝ) * (m.factorial : ℝ) /
          (k.factorial : ℝ) * c ^ k * σ ^ (2 * (m - k)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega), by
          have := Finset.mem_Icc.mp hk; omega⟩)
        (fun k hk ↦ by
          have hkm : k ≤ m - 1 := by have := Finset.mem_range.mp hk; omega
          simp only [Nat.add_sub_cancel]
          rw [show σ ^ (2 * (m - 1)) = σ ^ (2 * k) * σ ^ (2 * (m - (k + 1))) by
            rw [← pow_add]; congr 1; omega]
          field_simp [hσ, (by positivity : ((k + 1).factorial : ℝ) ≠ 0)])
    have hs1 := hshift 1; simp only [one_pow, mul_one] at hs1
    have hscale : (0 : ℝ) < (m.factorial : ℝ) * σ ^ (2 * (m - 1)) :=
      mul_pos (by positivity) (hpow_pos (m - 1))
    dsimp only [P1, P2]; rw [bhMomentClosed_apply, ← hs1, ← hshift 2]; field_simp [hscale.ne']
  have hdiff_eq : P2 - 2 * P1 = ∑ k ∈ Finset.Icc 2 m,
      ((m - 1).choose (k - 1) : ℝ) * (m.factorial : ℝ) *
        (((2 : ℝ) ^ k - 2) / (k.factorial : ℝ)) * σ ^ (2 * (m - k)) := by
    dsimp [P2, P1]
    rw [bhMomentClosed_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
      show Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, Nat.factorial_one, div_one,
      pow_one, one_mul]
    rw [show (m.factorial : ℝ) * 2 * σ ^ (2 * (m - 1)) -
        2 * ((m.factorial : ℝ) * σ ^ (2 * (m - 1))) = 0 by ring, zero_add]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hconv : ∑ j ∈ Finset.Ico 1 m, (m.choose j : ℝ) * bhMomentClosed σ j *
      bhMomentClosed σ (m - j) = P2 - 2 * P1 := by
    rw [hdiff_eq]
    let S1 := (Finset.Ico 1 m).sigma fun j ↦ (Finset.Icc 1 j).sigma fun _ ↦ Finset.Icc 1 (m - j)
    let S2 := (Finset.Icc 2 m).sigma fun k ↦
      (Finset.Ioo 0 k).sigma fun a ↦ Finset.Icc a (m - (k - a))
    let f1 (j a b : ℕ) : ℝ := (m.choose j : ℝ) * (((j - 1).choose (a - 1) : ℝ) *
      (j.factorial : ℝ) / (a.factorial : ℝ) * σ ^ (2 * (j - a))) *
      (((m - j - 1).choose (b - 1) : ℝ) * ((m - j).factorial : ℝ) /
        (b.factorial : ℝ) * σ ^ (2 * (m - j - b)))
    let T (j a k : ℕ) : ℝ := (m.factorial : ℝ) * (((j - 1).choose (a - 1) : ℝ) *
      ((m - j - 1).choose (k - a - 1) : ℝ)) / ((a.factorial : ℝ) * ((k - a).factorial : ℝ)) *
      σ ^ (2 * (m - k))
    have hlhs_s1 : (∑ j ∈ Finset.Ico 1 m,
          (m.choose j : ℝ) * bhMomentClosed σ j * bhMomentClosed σ (m - j)) =
        ∑ x ∈ S1, f1 x.1 x.2.1 x.2.2 := by
      simp only [S1, f1, Finset.sum_sigma, bhMomentClosed_apply, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have hbij : ∑ x ∈ S1, f1 x.1 x.2.1 x.2.2 = ∑ y ∈ S2, T y.2.2 y.2.1 y.1 := by
      refine Finset.sum_bij (fun x _ ↦ ⟨x.2.1 + x.2.2, ⟨x.2.1, x.1⟩⟩)
        (fun ⟨j, a, b⟩ hx ↦ by
          simp only [S1, S2, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_Ioo]
            at hx ⊢; omega)
        (fun ⟨j1, a1, b1⟩ _ ⟨j2, a2, b2⟩ _ h ↦ by
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          obtain ⟨hab, rfl, rfl⟩ := h; obtain rfl : b1 = b2 := by omega
          rfl)
        (fun ⟨k, a, b⟩ hy ↦ by
          simp only [S2, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioo] at hy
          rcases hy with ⟨⟨hk2, hkm⟩, ⟨ha0, hak⟩, hab, hbm⟩
          refine ⟨⟨b, ⟨a, k - a⟩⟩, ?_, by simp [Nat.add_sub_cancel' hak.le]⟩
          simp only [S1, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_Icc]; omega)
        (fun ⟨j, a, b⟩ hx ↦ by
          simp only [S1, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_Icc] at hx
          rcases hx with ⟨⟨_, hjm⟩, ⟨ha1, haj⟩, hb1, hbmj⟩
          have hch : ((m.choose j * j.factorial * (m - j).factorial : ℕ) : ℝ) =
              (m.factorial : ℝ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm.le
          push_cast at hch
          rw [show f1 j a b = ((m.choose j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ)) *
              (((j - 1).choose (a - 1) : ℝ) * ((m - j - 1).choose (b - 1) : ℝ)) /
              ((a.factorial : ℝ) * (b.factorial : ℝ)) *
              (σ ^ (2 * (j - a)) * σ ^ (2 * (m - j - b))) by dsimp [f1]; ring, hch,
            show σ ^ (2 * (j - a)) * σ ^ (2 * (m - j - b)) = σ ^ (2 * (m - (a + b))) by
              rw [← pow_add]; congr 1; omega]
          dsimp [T]; simp only [Nat.add_sub_cancel_left])
    rw [hlhs_s1, hbij]; simp only [S2, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1; have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    have hinner : ∀ a ∈ Finset.Ioo 0 k, (∑ j ∈ Finset.Icc a (m - (k - a)), T j a k) =
        (((m - 1).choose (k - 1) : ℝ) * (m.factorial : ℝ) * σ ^ (2 * (m - k))) *
          (1 / ((a.factorial : ℝ) * ((k - a).factorial : ℝ))) := fun a ha ↦ by
      have ha1 : 1 ≤ a := (Finset.mem_Ioo.mp ha).1; have hak : a < k := (Finset.mem_Ioo.mp ha).2
      have hvand : (∑ j ∈ Finset.Icc a (m - (k - a)),
          ((j - 1).choose (a - 1) : ℝ) * ((m - j - 1).choose (k - a - 1) : ℝ)) =
          ((m - 1).choose (k - 1) : ℝ) := by
        exact_mod_cast (sum_Icc_choose_mul_choose ha1 (by omega : 1 ≤ k - a)
          (by omega : a + (k - a) ≤ m)).trans (by rw [show a + (k - a) - 1 = k - 1 by omega])
      rw [show (∑ j ∈ Finset.Icc a (m - (k - a)), T j a k) = (m.factorial : ℝ) /
          ((a.factorial : ℝ) * ((k - a).factorial : ℝ)) * σ ^ (2 * (m - k)) *
          ∑ j ∈ Finset.Icc a (m - (k - a)), ((j - 1).choose (a - 1) : ℝ) *
            ((m - j - 1).choose (k - a - 1) : ℝ) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [T]; ring, hvand]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, sum_Ioo_factorial_inv k hk2]; ring
  have hdiff_pos : 0 < P2 - 2 * P1 := by
    rw [hdiff_eq]
    refine Finset.sum_pos' (fun k hk ↦ ?_) ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩, ?_⟩
    · have hk2 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) (Finset.mem_Icc.mp hk).1
      exact mul_nonneg (mul_nonneg (by positivity)
        (div_nonneg (by norm_num at hk2; linarith) (by positivity))) (hpow_pos (m - k)).le
    · have hch : 0 < ((m - 1).choose 1 : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega : 1 ≤ m - 1))
      exact mul_pos (mul_pos (mul_pos hch (by positivity))
        (div_pos (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 2 - 2) (by positivity))) (hpow_pos (m - 2))
  have hP2_pos : 0 < P2 := by
    have hterm := Finset.single_le_sum (s := Finset.Icc 1 m) (f := fun k ↦
        ((m - 1).choose (k - 1) : ℝ) * (m.factorial : ℝ) / (k.factorial : ℝ) * σ ^ (2 * (m - k)))
      (fun k _ ↦ mul_nonneg (by positivity) (hpow_pos (m - k)).le)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rw [← bhMomentClosed_apply] at hterm
    have h1 : 0 < ((m - 1).choose (1 - 1) : ℝ) * (m.factorial : ℝ) / ((1 : ℕ).factorial : ℝ) *
        σ ^ (2 * (m - 1)) := by simpa using mul_pos (by positivity) (hpow_pos (m - 1))
    dsimp [P1] at hdiff_pos; linarith
  rw [hconv, hrho]; dsimp only [P1] at hdiff_pos ⊢
  rw [show 1 - 2 * (bhMomentClosed σ m / P2) = (P2 - 2 * bhMomentClosed σ m) / P2 by
    field_simp [hP2_pos.ne'], div_div_div_cancel_right₀ hP2_pos.ne',
    div_mul_cancel₀ _ hdiff_pos.ne']

/-! ### Compound Poisson–Exponential Measures -/

/-- Convolution powers of an exponential (`Gamma(1, b)`) measure are `Dirac 0` at `n = 0` and
`Gamma(n, b)` for `n ≥ 1`. -/
theorem convolutionPower_gammaMeasure_one {b : ℝ} (hb : 0 < b) :
    ∀ n : ℕ, (gammaMeasure 1 b).convolutionPower n =
      if n = 0 then Measure.dirac 0 else gammaMeasure (n : ℝ) b
  | 0 => by simp [Measure.convolutionPower_zero]
  | 1 => by simp
  | k + 2 => by
      rw [Measure.convolutionPower_succ, convolutionPower_gammaMeasure_one hb (k + 1),
        ite_eq_right_iff.mpr (by omega),
        TauCeti.Probability.gammaMeasure_conv_gammaMeasure (by positivity) one_pos hb,
        ite_eq_right_iff.mpr (by omega)]
      push_cast; ring_nf

/-- Poisson-mixture expansion of a compound Poisson–exponential measure with rate `r` and jump
measure `Gamma(1, b)`. -/
theorem compoundPoisson_gammaMeasure_one_eq_sum (r : ℝ≥0) {b : ℝ} (hb : 0 < b) :
    TauCeti.Probability.compoundPoissonMeasure r (gammaMeasure 1 b) =
      Measure.sum fun n : ℕ ↦
        ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) •
          (if n = 0 then Measure.dirac 0 else gammaMeasure (n : ℝ) b) := by
  rw [TauCeti.Probability.compoundPoissonMeasure_eq_sum]
  exact congrArg Measure.sum (funext fun n ↦ by rw [convolutionPower_gammaMeasure_one hb n])

/-- Point mass at `0` of a compound Poisson–exponential measure equals `exp (-r)`. -/
theorem compoundPoisson_gammaMeasure_one_real_singleton_zero (r : ℝ≥0) {b : ℝ} (hb : 0 < b) :
    (TauCeti.Probability.compoundPoissonMeasure r (gammaMeasure 1 b)).real {0} =
      Real.exp (-(r : ℝ)) := by
  rw [measureReal_def, compoundPoisson_gammaMeasure_one_eq_sum r hb,
    Measure.sum_apply _ (measurableSet_singleton 0), tsum_eq_single 0]
  · simp [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  · intro n hn
    simp only [smul_apply, smul_eq_mul, ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
    have hae := ae_iff.mp ((TauCeti.Probability.ae_pos_gammaMeasure (n : ℝ) b).mono
      fun _ hx ↦ hx.ne')
    simp only [not_not, Set.ofPred_eq_eq_singleton] at hae; rw [hae, mul_zero]

/-- Lebesgue density on `(0, ∞)` of a compound Poisson–exponential measure in terms of
`Real.besselI 1`. -/
theorem compoundPoisson_gammaMeasure_one_restrict_Ioi (r : ℝ≥0) {b : ℝ} (hb : 0 < b) :
    (TauCeti.Probability.compoundPoissonMeasure r (gammaMeasure 1 b)).restrict (Set.Ioi 0) =
      (volume.restrict (Set.Ioi 0)).withDensity fun w ↦
        ENNReal.ofReal (Real.exp (-((r : ℝ) + b * w)) * √((r : ℝ) * b) / √w *
          Real.besselI 1 (2 * √((r : ℝ) * b * w))) := by
  ext S hS
  rw [Measure.restrict_apply hS, compoundPoisson_gammaMeasure_one_eq_sum r hb,
    Measure.sum_apply _ (hS.inter measurableSet_Ioi),
    tsum_eq_zero_add' CompleteLattice.summable]
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, smul_apply,
    Measure.dirac_apply' _ (hS.inter measurableSet_Ioi), Set.mem_inter_iff, Set.mem_Ioi,
    lt_irrefl, and_false, Set.indicator_of_notMem, not_false_eq_true, smul_eq_mul, mul_zero,
    zero_add]
  have hterm (j : ℕ) :
      ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ)) *
        gammaMeasure ((j + 1 : ℕ) : ℝ) b (S ∩ Set.Ioi 0) =
      ∫⁻ w in S ∩ Set.Ioi 0,
        ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ) *
          gammaPDFReal ((j + 1 : ℕ) : ℝ) b w) := by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
      withDensity_apply _ (hS.inter measurableSet_Ioi), ← lintegral_const_mul _ (by fun_prop)]
    exact setLIntegral_congr_fun (hS.inter measurableSet_Ioi) fun _ _ ↦
      (ENNReal.ofReal_mul (by positivity)).symm
  simp_rw [hterm]
  rw [← lintegral_tsum (fun j ↦ (by fun_prop : Measurable fun w ↦
    ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ) *
      gammaPDFReal ((j + 1 : ℕ) : ℝ) b w)).aemeasurable),
    withDensity_apply _ hS, Measure.restrict_restrict hS]
  refine setLIntegral_congr_fun (hS.inter measurableSet_Ioi) fun w hw ↦ ?_
  have hw_pos : 0 < w := hw.2
  let C : ℝ := Real.exp (-((r : ℝ) + b * w)) * √((r : ℝ) * b) / √w
  have hb_sum : HasSum (fun j : ℕ ↦
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ) *
        gammaPDFReal ((j + 1 : ℕ) : ℝ) b w)
      (C * Real.besselI 1 (2 * √((r : ℝ) * b * w))) := by
    refine Eq.mp (congrArg (fun f ↦ HasSum f _) ?_)
      (by simpa only [Nat.cast_one] using
        (Real.hasSum_besselI_natCast 1 (2 * √((r : ℝ) * b * w))).mul_left C)
    ext j
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hw_pos.le, Real.rpow_natCast]
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast]
    rw [Real.Gamma_nat_eq_factorial,
      show 2 * √((r : ℝ) * b * w) / 2 = √((r : ℝ) * b) * √w by
        rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sqrt_mul (by positivity)],
      mul_pow, pow_add, pow_mul (√((r : ℝ) * b)) 2 j, Real.sq_sqrt (by positivity), pow_one,
      pow_add, pow_mul (√w) 2 j, Real.sq_sqrt hw_pos.le, pow_one]
    dsimp [C]
    rw [show Real.exp (-((r : ℝ) + b * w)) = Real.exp (-(r : ℝ)) * Real.exp (-(b * w)) by
        rw [← Real.exp_add]; congr 1; ring,
      show Real.exp (-(r : ℝ)) * Real.exp (-(b * w)) * √((r : ℝ) * b) / √w *
          (((r : ℝ) * b) ^ j * √((r : ℝ) * b) * (w ^ j * √w) /
            ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))) =
        Real.exp (-(r : ℝ)) * Real.exp (-(b * w)) * (√((r : ℝ) * b) * √((r : ℝ) * b)) *
          ((r : ℝ) * b) ^ j * w ^ j * (√w / √w) /
          ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)) by ring,
      Real.mul_self_sqrt (by positivity), div_self (Real.sqrt_pos.mpr hw_pos).ne',
      mul_one, mul_pow, pow_succ (r : ℝ), pow_succ b]; ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hw_pos.le]; positivity) hb_sum.summable,
    hb_sum.tsum_eq]

/-- Almost sure nonnegativity under a compound Poisson–exponential measure. -/
theorem ae_nonneg_compoundPoisson_gammaMeasure_one (r : ℝ≥0) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ w ∂TauCeti.Probability.compoundPoissonMeasure r (gammaMeasure 1 b), 0 ≤ w := by
  rw [compoundPoisson_gammaMeasure_one_eq_sum r hb, Measure.ae_sum_iff]
  intro n; rw [ae_iff, smul_apply, smul_eq_mul]; split_ifs with hn
  · simp
  · have hae : ∀ᵐ w ∂gammaMeasure (n : ℝ) b, 0 ≤ w :=
      (TauCeti.Probability.ae_pos_gammaMeasure (n : ℝ) b).mono fun _ hw ↦ hw.le
    rw [ae_iff] at hae; rw [hae, mul_zero]

private lemma lintegral_ofReal_compoundPoisson_gammaMeasure_one (r : ℝ≥0) {b : ℝ} (hb : 0 < b)
    (f : ℝ → ℝ) :
    ∫⁻ w, ENNReal.ofReal (f w) ∂TauCeti.Probability.compoundPoissonMeasure r (gammaMeasure 1 b) =
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) *
        (if n = 0 then ENNReal.ofReal (f 0)
         else ∫⁻ w, ENNReal.ofReal (f w) ∂gammaMeasure (n : ℝ) b) := by
  rw [compoundPoisson_gammaMeasure_one_eq_sum r hb, lintegral_sum_measure]
  refine tsum_congr fun n ↦ ?_; rw [lintegral_smul_measure]; split_ifs <;> simp

/-- Moment-generating function of a general compound Poisson–exponential measure. -/
theorem mgf_id_compoundPoisson_gammaMeasure_one (r : ℝ≥0) {b p : ℝ} (hb : 0 < b) (hp : p < b) :
    mgf id (TauCeti.Probability.compoundPoissonMeasure r (gammaMeasure 1 b)) p =
      Real.exp ((r : ℝ) * p / (b - p)) := by
  have h1p : 0 < 1 - p / b := sub_pos.mpr ((div_lt_one hb).mpr hp)
  have hlint : ∫⁻ w, ENNReal.ofReal (Real.exp (p * w))
        ∂TauCeti.Probability.compoundPoissonMeasure r (gammaMeasure 1 b) =
      ENNReal.ofReal (Real.exp ((r : ℝ) * p / (b - p))) := by
    rw [lintegral_ofReal_compoundPoisson_gammaMeasure_one r hb]
    have hterm (n : ℕ) :
        ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) *
          (if n = 0 then ENNReal.ofReal (Real.exp (p * 0))
           else ∫⁻ w, ENNReal.ofReal (Real.exp (p * w)) ∂gammaMeasure (n : ℝ) b) =
        ENNReal.ofReal (Real.exp (-(r : ℝ)) *
          (((r : ℝ) * (1 - p / b)⁻¹) ^ n / (n.factorial : ℝ))) := by
      split_ifs with hn
      · subst hn; simp
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        rw [← ofReal_integral_eq_lintegral_ofReal
            (TauCeti.Probability.integrable_exp_mul_id_gammaMeasure hn_pos hb hp)
            (Eventually.of_forall fun _ ↦ Real.exp_nonneg _),
          show ∫ x, Real.exp (p * x) ∂gammaMeasure (n : ℝ) b = (1 - p / b) ^ (-(n : ℝ)) by
            simpa [mgf] using TauCeti.Probability.mgf_id_gammaMeasure hn_pos hb hp,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [Real.rpow_neg h1p.le, Real.rpow_natCast, ← inv_pow, mul_pow]; ring
    have hsum := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * (1 - p / b)⁻¹)).mul_left
      (Real.exp (-(r : ℝ)))
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable, hsum.tsum_eq,
      ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    congr 2; field_simp [hb.ne', h1p.ne', (sub_ne_zero.mpr hp.ne')]; ring
  rw [mgf]; simp only [id_eq]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
      (by fun_prop : Measurable fun w ↦ Real.exp (p * w)).aestronglyMeasurable,
    hlint, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

/-- Mean `r / b` of a general compound Poisson–exponential measure. -/
theorem integral_id_compoundPoisson_gammaMeasure_one (r : ℝ≥0) {b : ℝ} (hb : 0 < b) :
    ∫ w, w ∂TauCeti.Probability.compoundPoissonMeasure r (gammaMeasure 1 b) = (r : ℝ) / b := by
  let μ := TauCeti.Probability.compoundPoissonMeasure r (gammaMeasure 1 b)
  have hae : (fun w : ℝ ↦ w) =ᵐ[μ] fun w ↦ max w 0 :=
    (ae_nonneg_compoundPoisson_gammaMeasure_one r hb).mono fun _ hw ↦ (max_eq_left hw).symm
  have hlint : ∫⁻ w, ENNReal.ofReal (max w 0) ∂μ = ENNReal.ofReal ((r : ℝ) / b) := by
    rw [lintegral_ofReal_compoundPoisson_gammaMeasure_one r hb,
      tsum_eq_zero_add' CompleteLattice.summable]
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, max_self,
      ENNReal.ofReal_zero, mul_zero, zero_add]
    have hterm (j : ℕ) :
        ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ)) *
          ∫⁻ w, ENNReal.ofReal (max w 0) ∂gammaMeasure ((j + 1 : ℕ) : ℝ) b =
        ENNReal.ofReal (((r : ℝ) / b) *
          (Real.exp (-(r : ℝ)) * (r : ℝ) ^ j / (j.factorial : ℝ))) := by
      have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hae_g : (fun w : ℝ ↦ max w 0) =ᵐ[gammaMeasure ((j + 1 : ℕ) : ℝ) b] fun w ↦ w :=
        (TauCeti.Probability.ae_pos_gammaMeasure _ _).mono fun _ hw ↦ max_eq_left hw.le
      have hint : Integrable (fun x : ℝ ↦ x) (gammaMeasure ((j + 1 : ℕ) : ℝ) b) := by
        simpa using TauCeti.Probability.integrable_pow_gammaMeasure hj_pos hb 1
      rw [lintegral_congr_ae (hae_g.mono fun _ h ↦ congrArg ENNReal.ofReal h),
        ← ofReal_integral_eq_lintegral_ofReal hint
          (TauCeti.Probability.ae_pos_gammaMeasure _ _ |>.mono fun _ hw ↦ hw.le),
        TauCeti.Probability.integral_id_gammaMeasure hj_pos hb,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [Nat.factorial_succ, pow_succ]; push_cast
      field_simp [hb.ne', hj_pos.ne', (by positivity : (j.factorial : ℝ) ≠ 0)]
    have hsum := (ProbabilityTheory.hasSum_one_poissonMeasure r).mul_left ((r : ℝ) / b)
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable, hsum.tsum_eq,
      mul_one]
  rw [integral_congr_ae hae, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun w : ℝ ↦ le_max_right w 0)
      (by fun_prop : Measurable fun w : ℝ ↦ max w 0).aestronglyMeasurable,
    hlint, ENNReal.toReal_ofReal (by positivity)]

/-! ### Asymptotic Compound Poisson–Exponential Distribution of `W` -/

/-- Asymptotic mean-rescaled population-number law `W = ∑_{i=1}^N Y_i` with `N ~ Poisson(σ⁻²)`
and i.i.d. `Y_i ~ Gamma(1, σ⁻²)`. -/
noncomputable def compoundPoissonExpMeasure (σ : ℝ) : Measure ℝ :=
  TauCeti.Probability.compoundPoissonMeasure ⟨σ⁻¹ ^ 2, sq_nonneg _⟩
    (ProbabilityTheory.gammaMeasure 1 (σ⁻¹ ^ 2))

@[simp]
lemma compoundPoissonExpMeasure_apply (σ : ℝ) :
    compoundPoissonExpMeasure σ =
      TauCeti.Probability.compoundPoissonMeasure ⟨σ⁻¹ ^ 2, sq_nonneg _⟩
        (ProbabilityTheory.gammaMeasure 1 (σ⁻¹ ^ 2)) := by
  unfold compoundPoissonExpMeasure; rfl

/-- Poisson-mixture expansion of `compoundPoissonExpMeasure σ` for `σ ≠ 0`. -/
theorem compoundPoissonExpMeasure_eq_sum {σ : ℝ} (hσ : σ ≠ 0) :
    compoundPoissonExpMeasure σ =
      Measure.sum fun n : ℕ ↦
        ENNReal.ofReal (Real.exp (-σ⁻¹ ^ 2) * (σ⁻¹ ^ 2) ^ n / (n.factorial : ℝ)) •
          (if n = 0 then Measure.dirac 0
           else ProbabilityTheory.gammaMeasure (n : ℝ) (σ⁻¹ ^ 2)) :=
  compoundPoisson_gammaMeasure_one_eq_sum ⟨σ⁻¹ ^ 2, sq_nonneg _⟩
    (sq_pos_of_ne_zero (inv_ne_zero hσ))

/-- `compoundPoissonExpMeasure σ` is a probability measure for every `σ ≠ 0`. -/
theorem isProbabilityMeasure_compoundPoissonExpMeasure {σ : ℝ} (hσ : σ ≠ 0) :
    IsProbabilityMeasure (compoundPoissonExpMeasure σ) :=
  let _ := isProbabilityMeasure_gammaMeasure one_pos (sq_pos_of_ne_zero (inv_ne_zero hσ))
  (compoundPoissonExpMeasure_apply σ).symm ▸
    TauCeti.Probability.isProbabilityMeasure_compoundPoissonMeasure _ _

/-- Point mass `exp (-σ⁻¹ ^ 2)` at `0` corresponding to lineage extinction. -/
theorem compoundPoissonExpMeasure_real_singleton_zero {σ : ℝ} (hσ : σ ≠ 0) :
    (compoundPoissonExpMeasure σ).real {0} = Real.exp (-σ⁻¹ ^ 2) :=
  compoundPoisson_gammaMeasure_one_real_singleton_zero ⟨σ⁻¹ ^ 2, sq_nonneg _⟩
    (sq_pos_of_ne_zero (inv_ne_zero hσ))

/-- Lebesgue density on `(0, ∞)` of `compoundPoissonExpMeasure σ` in terms of `Real.besselI 1`. -/
theorem compoundPoissonExpMeasure_restrict_Ioi {σ : ℝ} (hσ : σ ≠ 0) :
    (compoundPoissonExpMeasure σ).restrict (Set.Ioi 0) =
      (volume.restrict (Set.Ioi 0)).withDensity fun w ↦
        ENNReal.ofReal (Real.exp (-(1 + w) / σ ^ 2) / (σ ^ 2 * √w) *
          Real.besselI 1 (2 * √w / σ ^ 2)) := by
  rw [compoundPoissonExpMeasure_apply, compoundPoisson_gammaMeasure_one_restrict_Ioi
    ⟨σ⁻¹ ^ 2, sq_nonneg _⟩ (sq_pos_of_ne_zero (inv_ne_zero hσ))]
  refine congrArg ((volume.restrict (Set.Ioi 0)).withDensity)
    (funext fun w ↦ congrArg ENNReal.ofReal ?_)
  change Real.exp (-(σ⁻¹ ^ 2 + σ⁻¹ ^ 2 * w)) * √(σ⁻¹ ^ 2 * σ⁻¹ ^ 2) / √w *
      Real.besselI 1 (2 * √(σ⁻¹ ^ 2 * σ⁻¹ ^ 2 * w)) = _
  rw [show -(σ⁻¹ ^ 2 + σ⁻¹ ^ 2 * w) = -(1 + w) / σ ^ 2 by field_simp [hσ],
    show √(σ⁻¹ ^ 2 * σ⁻¹ ^ 2) = 1 / σ ^ 2 by
      rw [← sq, Real.sqrt_sq (by positivity)]; field_simp [hσ],
    show 2 * √(σ⁻¹ ^ 2 * σ⁻¹ ^ 2 * w) = 2 * √w / σ ^ 2 by
      rw [← sq (σ⁻¹ ^ 2), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      field_simp [hσ]]
  ring

/-- Moment-generating function `M_W(p) = exp (p / (1 - σ ^ 2 * p))` for `p < σ⁻¹ ^ 2`. -/
theorem mgf_id_compoundPoissonExpMeasure {σ p : ℝ} (hσ : σ ≠ 0) (hp : p < σ⁻¹ ^ 2) :
    mgf id (compoundPoissonExpMeasure σ) p = Real.exp (p / (1 - σ ^ 2 * p)) := by
  rw [compoundPoissonExpMeasure_apply, mgf_id_compoundPoisson_gammaMeasure_one
    ⟨σ⁻¹ ^ 2, sq_nonneg _⟩ (sq_pos_of_ne_zero (inv_ne_zero hσ)) hp]
  have hden : 1 - σ ^ 2 * p ≠ 0 := by
    have : σ ^ 2 * p < 1 :=
      (mul_lt_mul_of_pos_left hp (sq_pos_of_ne_zero hσ)).trans_eq (by field_simp [hσ])
    linarith
  change Real.exp (σ⁻¹ ^ 2 * p / (σ⁻¹ ^ 2 - p)) = _; congr 1
  field_simp [hσ, hden, (sub_ne_zero.mpr hp.ne')]

/-- Cumulant-generating function `K_W(p) = p / (1 - σ ^ 2 * p)` for `p < σ⁻¹ ^ 2`. -/
theorem cgf_id_compoundPoissonExpMeasure {σ p : ℝ} (hσ : σ ≠ 0) (hp : p < σ⁻¹ ^ 2) :
    cgf id (compoundPoissonExpMeasure σ) p = p / (1 - σ ^ 2 * p) := by
  rw [cgf, mgf_id_compoundPoissonExpMeasure hσ hp, Real.log_exp]

private lemma lintegral_pow_compoundPoissonExpMeasure {σ : ℝ} (hσ : σ ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    ∫⁻ w, ENNReal.ofReal (w ^ m) ∂compoundPoissonExpMeasure σ =
      ENNReal.ofReal (bhMomentClosed σ m) := by
  let r : ℝ≥0 := ⟨σ⁻¹ ^ 2, sq_nonneg _⟩
  have hr : (0 : ℝ) < (r : ℝ) := sq_pos_of_ne_zero (inv_ne_zero hσ)
  let c (k : ℕ) : ℝ := ((m - 1).choose (k - 1) : ℝ) * (m.factorial : ℝ) / (k.factorial : ℝ)
  let wt (n : ℕ) : ℝ := Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)
  change ∫⁻ w, ENNReal.ofReal (w ^ m)
    ∂TauCeti.Probability.compoundPoissonMeasure r (gammaMeasure 1 (r : ℝ)) = _
  rw [lintegral_ofReal_compoundPoisson_gammaMeasure_one r hr]
  have hgamma (n : ℕ) (hn : 1 ≤ n) :
      ∫⁻ w, ENNReal.ofReal (w ^ m) ∂gammaMeasure (n : ℝ) (r : ℝ) =
        ENNReal.ofReal ((∑ k ∈ Finset.Icc 1 m, c k * (n.descFactorial k : ℝ)) / (r : ℝ) ^ m) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← ofReal_integral_eq_lintegral_ofReal
        (TauCeti.Probability.integrable_pow_gammaMeasure hn_pos hr m)
        ((TauCeti.Probability.ae_pos_gammaMeasure (n : ℝ) (r : ℝ)).mono fun _ hw ↦
          pow_nonneg hw.le m),
      TauCeti.Probability.integral_pow_gammaMeasure hn_pos hr m]
    congr 1; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hgam : Real.Gamma (((1 + j : ℕ) : ℝ) + (m : ℝ)) / Real.Gamma ((1 + j : ℕ) : ℝ) =
        (ascPochhammer ℝ m).eval ((1 + j : ℕ) : ℝ) := by
      rw [show ((1 + j : ℕ) : ℝ) + (m : ℝ) = ((j + m : ℕ) : ℝ) + 1 by push_cast; ring,
        show ((1 + j : ℕ) : ℝ) = (j : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial,
        Real.Gamma_nat_eq_factorial, ← factorial_mul_ascPochhammer ℝ j m]
      field_simp [(by positivity : (j.factorial : ℝ) ≠ 0)]
    have hlah : (ascPochhammer ℝ m).eval ((1 + j : ℕ) : ℝ) =
        ∑ k ∈ Finset.Icc 1 m, c k * (((1 + j).descFactorial k : ℕ) : ℝ) := by
      have heval := map_sum (Polynomial.evalRingHom ((1 + j : ℕ) : ℝ))
        (fun k ↦ (Nat.lahNumber m k : ℝ) • descPochhammer ℝ k) (Finset.range (m + 1))
      simp only [Polynomial.coe_evalRingHom] at heval
      have hm0 : Nat.lahNumber m 0 = 0 := by
        rw [show m = (m - 1) + 1 by omega]; exact Nat.lahNumber_succ_zero (m - 1)
      rw [ascPochhammer_eq_sum_lahNumber_descPochhammer ℝ m, heval, Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 1)]
      simp only [Polynomial.eval_smul, hm0, Nat.cast_zero, smul_eq_mul, zero_mul, zero_add,
        show Finset.Ico 1 (m + 1) = Finset.Icc 1 m by
          ext; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hfac : ((k.factorial * Nat.lahNumber m k : ℕ) : ℝ) =
          ((m.factorial * (m - 1).choose (k - 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.factorial_mul_lahNumber hm (Finset.mem_Icc.mp hk).1
      push_cast at hfac; dsimp [c]
      rw [descPochhammer_eval_eq_descFactorial,
        show ((m - 1).choose (k - 1) : ℝ) * (m.factorial : ℝ) / (k.factorial : ℝ) =
          ((m.factorial : ℝ) * ((m - 1).choose (k - 1) : ℝ)) / (k.factorial : ℝ) by ring, ← hfac]
      field_simp [(by positivity : (k.factorial : ℝ) ≠ 0)]
    rw [← div_div, hgam, hlah]
  have hterm (n : ℕ) :
      ENNReal.ofReal (wt n) * (if n = 0 then ENNReal.ofReal ((0 : ℝ) ^ m) else
        ∫⁻ w, ENNReal.ofReal (w ^ m) ∂gammaMeasure (n : ℝ) (r : ℝ)) =
      ENNReal.ofReal (∑ k ∈ Finset.Icc 1 m, c k / (r : ℝ) ^ m *
        (wt n * (n.descFactorial k : ℝ))) := by
    split_ifs with hn
    · subst hn; rw [zero_pow (by omega), ENNReal.ofReal_zero, mul_zero]; symm
      rw [ENNReal.ofReal_eq_zero]; exact le_of_eq (Finset.sum_eq_zero fun k hk ↦ by
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_Icc.mp hk).1]; simp)
    · rw [hgamma n (Nat.pos_of_ne_zero hn), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [Finset.sum_div, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [show ∀ n, ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) =
      ENNReal.ofReal (wt n) from fun _ ↦ rfl, hterm]
  have hk_sum (k : ℕ) : HasSum (fun n : ℕ ↦ wt n * (n.descFactorial k : ℝ)) ((r : ℝ) ^ k) := by
    rw [← hasSum_nat_add_iff' k, Finset.sum_eq_zero (fun i hi ↦ by
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hi), Nat.cast_zero,
          mul_zero]), sub_zero,
      show (fun j : ℕ ↦ wt (j + k) * (((j + k).descFactorial k : ℕ) : ℝ)) =
        fun j : ℕ ↦ (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k) * ((r : ℝ) ^ j / (j.factorial : ℝ)) by
        ext j
        have hch := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ j + k)
        rw [Nat.add_sub_cancel] at hch
        have hdesc : (((j + k).descFactorial k * j.factorial : ℕ) : ℝ) =
            ((j + k).factorial : ℝ) := by
          exact_mod_cast (by rw [Nat.descFactorial_eq_factorial_mul_choose,
            mul_comm k.factorial _, hch] :
            (j + k).descFactorial k * j.factorial = (j + k).factorial)
        have hdesc_ne : (((j + k).descFactorial k : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : k ≤ j + k)).ne'
        push_cast at hdesc; dsimp [wt]; rw [← hdesc, pow_add]
        field_simp [(by positivity : (j.factorial : ℝ) ≠ 0), hdesc_ne]]
    have hid : Real.exp (-(r : ℝ)) * (r : ℝ) ^ k * NormedSpace.exp (r : ℝ) = (r : ℝ) ^ k := by
      rw [← Real.exp_eq_exp_ℝ, mul_assoc, mul_comm ((r : ℝ) ^ k), ← mul_assoc, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, one_mul]
    exact Eq.mp (congrArg (HasSum _) hid)
      ((NormedSpace.expSeries_div_hasSum_exp (r : ℝ)).mul_left
        (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k))
  have hsum : HasSum (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 m, c k / (r : ℝ) ^ m *
      (wt n * (n.descFactorial k : ℝ))) (bhMomentClosed σ m) := by
    refine Eq.mp (congrArg (HasSum _) ?_)
      (hasSum_sum fun k (_ : k ∈ Finset.Icc 1 m) ↦ (hk_sum k).mul_left (c k / (r : ℝ) ^ m))
    rw [bhMomentClosed_apply]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    rw [show c k / (r : ℝ) ^ m * (r : ℝ) ^ k = c k * ((r : ℝ) ^ k / (r : ℝ) ^ m) by ring,
      show (r : ℝ) ^ m = (r : ℝ) ^ k * (r : ℝ) ^ (m - k) by rw [← pow_add]; congr 1; omega,
      div_mul_cancel_left₀ (by positivity : (r : ℝ) ^ k ≠ 0),
      show (r : ℝ) = σ⁻¹ ^ 2 from rfl, ← pow_mul, inv_pow, inv_inv]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (div_nonneg (by dsimp [c]; positivity) (by positivity))
        (by dsimp [wt]; positivity)) hsum.summable, hsum.tsum_eq]

/-- For every `σ ≠ 0` and `m ≥ 1`, the `m`-th moment of `compoundPoissonExpMeasure σ` equals
the closed-form Bellman–Harris Laguerre moment `bhMomentClosed σ m`. -/
theorem integral_pow_compoundPoissonExpMeasure_eq_bhMomentClosed {σ : ℝ} (hσ : σ ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) :
    ∫ w, w ^ m ∂compoundPoissonExpMeasure σ = bhMomentClosed σ m := by
  have hae : ∀ᵐ w ∂compoundPoissonExpMeasure σ, 0 ≤ w ^ m :=
    (ae_nonneg_compoundPoisson_gammaMeasure_one ⟨σ⁻¹ ^ 2, sq_nonneg _⟩
      (by positivity : 0 < σ⁻¹ ^ 2)).mono fun _ hw ↦ pow_nonneg hw m
  rw [integral_eq_lintegral_of_nonneg_ae hae
      (by fun_prop : Measurable fun w : ℝ ↦ w ^ m).aestronglyMeasurable,
    lintegral_pow_compoundPoissonExpMeasure hσ hm,
    ENNReal.toReal_ofReal (bhMomentClosed_nonneg σ m)]

/-- Unit mean `∫ w, w ∂compoundPoissonExpMeasure σ = 1` for `σ ≠ 0`. -/
theorem integral_id_compoundPoissonExpMeasure {σ : ℝ} (hσ : σ ≠ 0) :
    ∫ w, w ∂compoundPoissonExpMeasure σ = 1 := by
  simpa [bhMomentClosed_one] using
    integral_pow_compoundPoissonExpMeasure_eq_bhMomentClosed hσ le_rfl

/-- Normalized asymptotic population-number variance
`Var[id; compoundPoissonExpMeasure σ] = 2 * σ ^ 2`. -/
theorem variance_id_compoundPoissonExpMeasure {σ : ℝ} (hσ : σ ≠ 0) :
    variance id (compoundPoissonExpMeasure σ) = 2 * σ ^ 2 := by
  have _ := isProbabilityMeasure_compoundPoissonExpMeasure hσ
  have hmem : MemLp id 2 (compoundPoissonExpMeasure σ) :=
    (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).mpr
      ⟨(by fun_prop : Measurable fun w : ℝ ↦ w ^ 2).aestronglyMeasurable, by
        simp only [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal (sq_nonneg _),
          lintegral_pow_compoundPoissonExpMeasure hσ (by decide : 1 ≤ 2), ENNReal.ofReal_lt_top]⟩
  have hsq_val : ∫ w, w ^ 2 ∂compoundPoissonExpMeasure σ = 1 + 2 * σ ^ 2 := by
    rw [integral_pow_compoundPoissonExpMeasure_eq_bhMomentClosed hσ (by decide : 1 ≤ 2),
      bhMomentClosed_apply, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    norm_num; ring
  rw [variance_eq_sub hmem]; simp only [Pi.pow_apply, id_eq]
  rw [hsq_val, integral_id_compoundPoissonExpMeasure hσ]; ring

end

end Papers.arxiv_2512_05190
