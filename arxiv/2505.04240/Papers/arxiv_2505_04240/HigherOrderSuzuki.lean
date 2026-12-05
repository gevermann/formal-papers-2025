module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew A Lane, Dan E Browne, "Ordering
   Matters: Structure, Accuracy and Gate Cost in Second-Order Suzuki Product Formulas",
   arXiv:2505.04240, https://arxiv.org/abs/2505.04240. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04240.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs

import Papers.arxiv_2505_04240.ProductFormulas
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# Higher-Order Suzuki Recursion and Even-Order Accuracy

Formalization of the higher-order Suzuki recurrence `eq:suzuki_recursion` and weight formula
`eq:suzuki_weights` from Section 1 (`main.tex:79-97`) of Matthew A Lane and Dan E Browne,
*Ordering Matters: Structure, Accuracy and Gate Cost in Second-Order Suzuki Product Formulas*
(`arXiv:2505.04240`).

## Main results

* `Papers.arxiv_2505_04240.suzukiWeight_pos`, `suzukiWeight_bounds`: positivity and sharp
  bounds `1 / 3 < p_k < 1 / 2` for `k ≥ 2` (`eq:suzuki_weights`).
* `Papers.arxiv_2505_04240.suzukiWeight_odd_power_cancel`: odd-order cancellation identity
  `4 p_k^{2k - 1} + (1 - 4 p_k)^{2k - 1} = 0` (`main.tex:84-89`).
* `Papers.arxiv_2505_04240.suzukiHigherOrder_mem_unitary`, `suzukiHigherOrder_mul_neg`:
  preservation of unitarity and time-reversal symmetry across all orders (`main.tex:42`, `89`).
* `Papers.arxiv_2505_04240.suzukiHigherOrderCopies_eq_pow`: exponential `5^{k - 1}` growth of
  second-order blocks in `S_{2k}` (`main.tex:97`).
* `Papers.arxiv_2505_04240.timeReversal_even_order_cancel` and
  `suzukiHigherOrder_isBigO`: time-reversal symmetry cancels even-order terms (`S_{2k} = S_{2k-1}`)
  and yields `S_{2k}(t) - exp (t G) = O(t^{2k + 1})` for every `k ≥ 1` (`main.tex:89`).
-/

public section

namespace Papers.arxiv_2505_04240

open NormedSpace Filter Asymptotics
open scoped Topology

/-- Positivity of Suzuki weights `p_k > 0` for all `k ≥ 2` (`eq:suzuki_weights`,
`main.tex:84-86`). -/
theorem suzukiWeight_pos {k : ℕ} (hk : 2 ≤ k) : 0 < suzukiWeight k := by
  rw [suzukiWeight_eq, inv_pos, sub_pos]
  have hm : (1 : ℝ) < 2 * (k : ℝ) - 1 := by
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hexp : (1 : ℝ) / (2 * (k : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr hm
  calc
    (4 : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ) - 1)) < (4 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
    _ = 4 := Real.rpow_one 4

/-- Sharp bounds `1 / 3 < p_k < 1 / 2` on Suzuki weights for all `k ≥ 2` (`eq:suzuki_weights`). -/
theorem suzukiWeight_bounds {k : ℕ} (hk : 2 ≤ k) :
    (1 / 3 : ℝ) < suzukiWeight k ∧ suzukiWeight k < (1 / 2 : ℝ) := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm3 : (3 : ℝ) ≤ 2 * (k : ℝ) - 1 := by linarith
  have hden_pos : 0 < 4 - (4 : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ) - 1)) := by
    have hp := suzukiWeight_pos hk
    rw [suzukiWeight_eq, inv_pos] at hp
    exact hp
  have hgt1 : (1 : ℝ) < (4 : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ) - 1)) := by
    have hexp : (0 : ℝ) < 1 / (2 * (k : ℝ) - 1) := div_pos zero_lt_one (by linarith)
    calc
      (1 : ℝ) = (4 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 4).symm
      _ < (4 : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ) - 1)) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
  have hlt2 : (4 : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ) - 1)) < 2 := by
    have hexp : (1 : ℝ) / (2 * (k : ℝ) - 1) < (1 : ℝ) / 2 :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc
      (4 : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ) - 1)) < (4 : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
      _ = 2 := by rw [← Real.sqrt_eq_rpow, hsqrt4]
  rw [suzukiWeight_eq]
  constructor
  · rw [show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num, inv_lt_inv₀ (by norm_num : (0 : ℝ) < 3) hden_pos]
    linarith
  · rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_lt_inv₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
    linarith

/-- Total timestep weight conservation `4 p_k + (1 - 4 p_k) = 1` in `eq:suzuki_recursion`. -/
theorem suzukiWeight_sum_eq_one (k : ℕ) :
    4 * suzukiWeight k + (1 - 4 * suzukiWeight k) = 1 := by
  ring

/-- Odd-order cancellation identity `4 p_k^{2k - 1} + (1 - 4 p_k)^{2k - 1} = 0` for all `k ≥ 2`,
explaining why `eq:suzuki_weights` cancels the `(2k - 1)`-th order Taylor error
(`main.tex:84-89`). -/
theorem suzukiWeight_odd_power_cancel {k : ℕ} (hk : 2 ≤ k) :
    4 * suzukiWeight k ^ (2 * k - 1) + (1 - 4 * suzukiWeight k) ^ (2 * k - 1) = 0 := by
  set m : ℕ := 2 * k - 1 with hm_def
  have hm_cast : (m : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [hm_def, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hm_ne : (m : ℝ) ≠ 0 := by
    have : 3 ≤ m := by omega
    positivity
  set r : ℝ := (4 : ℝ) ^ ((1 : ℝ) / (m : ℝ)) with hr_def
  have hrm : r ^ m = 4 := by
    rw [hr_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
      one_div_mul_cancel hm_ne, Real.rpow_one]
  have hp_pos := suzukiWeight_pos hk
  have hp_eq : suzukiWeight k = (4 - r)⁻¹ := by
    rw [suzukiWeight_eq, hr_def, hm_cast]
  have hden_ne : 4 - r ≠ 0 := by
    intro h0
    rw [hp_eq, h0, inv_zero] at hp_pos
    exact lt_irrefl 0 hp_pos
  have hq : 1 - 4 * suzukiWeight k = -(r * suzukiWeight k) := by
    rw [hp_eq]
    field_simp [hden_ne]
    ring
  have hodd : Odd m := by
    refine ⟨k - 1, ?_⟩
    omega
  rw [hq, hodd.neg_pow, mul_pow, hrm]
  ring

/-- Higher-order Suzuki recursion preserves unitarity whenever the base `S₂` is unitary
(`main.tex:42`, `79-83`). -/
theorem suzukiHigherOrder_mem_unitary {𝔸 : Type*} [Monoid 𝔸] [StarMul 𝔸]
    {S₂ : ℂ → 𝔸} (hS₂ : ∀ t : ℝ, S₂ (-Complex.I * (t : ℂ)) ∈ unitary 𝔸) :
    ∀ (k : ℕ) (t : ℝ), suzukiHigherOrder S₂ k (-Complex.I * (t : ℂ)) ∈ unitary 𝔸 := by
  intro k
  induction k with
  | zero =>
    intro t
    rw [suzukiHigherOrder_zero]
    exact Submonoid.one_mem (unitary 𝔸)
  | succ n ih =>
    cases n with
    | zero =>
      intro t
      rw [Nat.zero_add, suzukiHigherOrder_one]
      exact hS₂ t
    | succ m =>
      intro t
      rw [suzukiHigherOrder_succ_succ]
      have h1 : ((suzukiWeight (m + 2) : ℂ) * (-Complex.I * (t : ℂ))) =
          -Complex.I * ((suzukiWeight (m + 2) * t : ℝ) : ℂ) := by push_cast; ring
      have h2 : ((1 - 4 * (suzukiWeight (m + 2) : ℂ)) * (-Complex.I * (t : ℂ))) =
          -Complex.I * (((1 - 4 * suzukiWeight (m + 2)) * t : ℝ) : ℂ) := by push_cast; ring
      rw [h1, h2]
      exact Submonoid.mul_mem (unitary 𝔸)
        (Submonoid.mul_mem (unitary 𝔸)
          (Submonoid.pow_mem (unitary 𝔸) (ih _) 2) (ih _))
        (Submonoid.pow_mem (unitary 𝔸) (ih _) 2)

/-- Higher-order Suzuki recursion preserves time-reversal symmetry `S_{2k}(λ) * S_{2k}(-λ) = 1`
whenever `S₂(λ) * S₂(-λ) = 1` (`main.tex:89`). -/
theorem suzukiHigherOrder_mul_neg {𝔸 : Type*} [Monoid 𝔸]
    {S₂ : ℂ → 𝔸} (hS₂ : ∀ lam : ℂ, S₂ lam * S₂ (-lam) = 1) :
    ∀ (k : ℕ) (lam : ℂ),
      suzukiHigherOrder S₂ k lam * suzukiHigherOrder S₂ k (-lam) = 1 := by
  intro k
  induction k with
  | zero =>
    intro lam
    simp only [suzukiHigherOrder_zero, mul_one]
  | succ n ih =>
    cases n with
    | zero =>
      intro lam
      rw [Nat.zero_add, suzukiHigherOrder_one, suzukiHigherOrder_one]
      exact hS₂ lam
    | succ m =>
      intro lam
      rw [suzukiHigherOrder_succ_succ, suzukiHigherOrder_succ_succ]
      set p : ℂ := (suzukiWeight (m + 2) : ℂ)
      set prev := suzukiHigherOrder S₂ (m + 1)
      have hA : prev (p * lam) * prev (-(p * lam)) = 1 := ih (p * lam)
      have hB : prev ((1 - 4 * p) * lam) * prev (-((1 - 4 * p) * lam)) = 1 :=
        ih ((1 - 4 * p) * lam)
      have hA2 : prev (p * lam) ^ 2 * prev (-(p * lam)) ^ 2 = 1 := by
        rw [sq, sq, mul_assoc, ← mul_assoc (prev (p * lam)) (prev (-(p * lam))), hA, one_mul, hA]
      have hneg1 : p * (-lam) = -(p * lam) := mul_neg p lam
      have hneg2 : (1 - 4 * p) * (-lam) = -((1 - 4 * p) * lam) := mul_neg (1 - 4 * p) lam
      rw [hneg1, hneg2]
      calc
        prev (p * lam) ^ 2 * prev ((1 - 4 * p) * lam) * prev (p * lam) ^ 2 *
            (prev (-(p * lam)) ^ 2 * prev (-((1 - 4 * p) * lam)) * prev (-(p * lam)) ^ 2)
          = prev (p * lam) ^ 2 * prev ((1 - 4 * p) * lam) *
              (prev (p * lam) ^ 2 * prev (-(p * lam)) ^ 2) *
              (prev (-((1 - 4 * p) * lam)) * prev (-(p * lam)) ^ 2) := by
            simp only [mul_assoc]
        _ = prev (p * lam) ^ 2 * (prev ((1 - 4 * p) * lam) * prev (-((1 - 4 * p) * lam))) *
              prev (-(p * lam)) ^ 2 := by
            rw [hA2, mul_one]
            simp only [mul_assoc]
        _ = prev (p * lam) ^ 2 * prev (-(p * lam)) ^ 2 := by rw [hB, mul_one]
        _ = 1 := hA2

/-- Number of `S₂` evaluations required by `S_{2k}` under `eq:suzuki_recursion` (`main.tex:97`). -/
def suzukiHigherOrderCopies : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => 5 * suzukiHigherOrderCopies (k + 1)

/-- Closed-form exponential growth `5^{k - 1}` of the number of second-order blocks in `S_{2k}`
(`main.tex:97`). -/
theorem suzukiHigherOrderCopies_eq_pow {k : ℕ} (hk : 1 ≤ k) :
    suzukiHigherOrderCopies k = 5 ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      change 5 * suzukiHigherOrderCopies (m + 1) = 5 ^ (m + 1)
      rw [ih (by omega), pow_succ']
      simp only [Nat.add_sub_cancel]

/-- Analyticity of higher-order Suzuki approximants at `0` whenever the base `S₂` is analytic. -/
theorem analyticAt_suzukiHigherOrder {𝔸 : Type*} [CStarAlgebra 𝔸]
    {S₂ : ℂ → 𝔸} (hS₂ : AnalyticAt ℂ S₂ 0) :
    ∀ k : ℕ, AnalyticAt ℂ (suzukiHigherOrder S₂ k) 0 := by
  intro k
  induction k with
  | zero =>
    have heq : suzukiHigherOrder S₂ 0 = fun _ ↦ (1 : 𝔸) := funext fun _ ↦ suzukiHigherOrder_zero _ _
    rw [heq]
    exact analyticAt_const
  | succ n ih =>
    cases n with
    | zero =>
      have heq : suzukiHigherOrder S₂ (0 + 1) = S₂ := funext fun _ ↦ suzukiHigherOrder_one _ _
      rw [heq]
      exact hS₂
    | succ m =>
      have hscale : ∀ c : ℂ,
          AnalyticAt ℂ (fun z : ℂ ↦ suzukiHigherOrder S₂ (m + 1) (c * z)) 0 := by
        intro c
        have hlin : AnalyticAt ℂ (fun z : ℂ ↦ c * z) 0 := analyticAt_const.mul analyticAt_id
        exact ih.comp_of_eq hlin (mul_zero c)
      have hp := (hscale (suzukiWeight (m + 2) : ℂ)).pow 2
      have hq := hscale (1 - 4 * (suzukiWeight (m + 2) : ℂ))
      have hprod : AnalyticAt ℂ
          (fun z : ℂ ↦ suzukiHigherOrder S₂ (m + 1) ((suzukiWeight (m + 2) : ℂ) * z) ^ 2 *
            suzukiHigherOrder S₂ (m + 1) ((1 - 4 * (suzukiWeight (m + 2) : ℂ)) * z) *
            suzukiHigherOrder S₂ (m + 1) ((suzukiWeight (m + 2) : ℂ) * z) ^ 2) 0 :=
        (hp.mul hq).mul hp
      have heq : suzukiHigherOrder S₂ (m + 1 + 1) =
          fun z : ℂ ↦ suzukiHigherOrder S₂ (m + 1) ((suzukiWeight (m + 2) : ℂ) * z) ^ 2 *
            suzukiHigherOrder S₂ (m + 1) ((1 - 4 * (suzukiWeight (m + 2) : ℂ)) * z) *
            suzukiHigherOrder S₂ (m + 1) ((suzukiWeight (m + 2) : ℂ) * z) ^ 2 :=
        funext fun z ↦ suzukiHigherOrder_succ_succ S₂ m z
      rw [heq]
      exact hprod

private lemma real_smul_eq_ofReal_smul' {𝔸 : Type*} [CStarAlgebra 𝔸] (t : ℝ) (X : 𝔸) :
    let _ : NormedAlgebra ℝ 𝔸 := NormedAlgebra.restrictScalars ℝ ℂ 𝔸
    t • X = (t : ℂ) • X := by
  rfl

private lemma eq_zero_of_smul_pow_isBigO_pow_succ {𝔸 : Type*} [CStarAlgebra 𝔸]
    {d : 𝔸} {n : ℕ}
    (h : (fun t : ℝ ↦ ((t ^ n : ℝ) : ℂ) • d) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ (n + 1))) :
    d = 0 := by
  rw [Asymptotics.isBigO_iff] at h
  obtain ⟨C, hC⟩ := h
  rw [Metric.eventually_nhds_iff] at hC
  obtain ⟨ε, hε, hC⟩ := hC
  by_contra hne
  have hpos : 0 < ‖d‖ := norm_pos_iff.mpr hne
  let t : ℝ := min (ε / 2) (‖d‖ / (2 * (|C| + 1)))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_lt : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hle := hC ht_lt
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_of_pos ht_pos] at hle
  have hpow_pos : 0 < t ^ n := pow_pos ht_pos n
  have hdiv : ‖d‖ ≤ C * t := by
    have hmul : t ^ n * ‖d‖ ≤ t ^ n * (C * t) := by
      simpa only [pow_succ, mul_assoc, mul_left_comm] using hle
    exact le_of_mul_le_mul_left hmul hpow_pos
  have hCt : C * t ≤ |C| * t := mul_le_mul_of_nonneg_right (le_abs_self C) ht_pos.le
  have ht_le : t ≤ ‖d‖ / (2 * (|C| + 1)) := min_le_right _ _
  have hlt : |C| * t < ‖d‖ := by
    calc
      |C| * t ≤ |C| * (‖d‖ / (2 * (|C| + 1))) :=
        mul_le_mul_of_nonneg_left ht_le (abs_nonneg C)
      _ < (|C| + 1) * (‖d‖ / (2 * (|C| + 1))) := by
        have hfrac_pos : 0 < ‖d‖ / (2 * (|C| + 1)) := by positivity
        linarith
      _ = ‖d‖ / 2 := by
        have hne' : |C| + 1 ≠ 0 := by positivity
        field_simp [hne']
      _ < ‖d‖ := by linarith
  linarith

private lemma isBigO_pow_of_le {m n : ℕ} (hmn : n ≤ m) :
    (fun t : ℝ ↦ t ^ m) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ n) := by
  have hle := Asymptotics.isBigO_norm_pow_norm_pow_nhds_zero_of_le (E := ℝ) hmn
  rw [Asymptotics.isBigO_iff] at hle ⊢
  obtain ⟨c, hc⟩ := hle
  refine ⟨c, ?_⟩
  filter_upwards [hc] with t ht
  simpa only [Real.norm_eq_abs, abs_pow, abs_abs] using ht

private lemma extract_leading_term {𝔸 : Type*} [CStarAlgebra 𝔸]
    {g : ℝ → 𝔸} (hg : AnalyticAt ℝ g 0) {n : ℕ}
    (hO : g =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ n)) :
    ∃ d : 𝔸, (fun t : ℝ ↦ g t - ((t ^ n : ℝ) : ℂ) • d) =O[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ t ^ (n + 1)) := by
  let _ : NormedAlgebra ℝ 𝔸 := NormedAlgebra.restrictScalars ℝ ℂ 𝔸
  obtain ⟨p, hp⟩ := hg
  have hcoeff_eval : ∀ (i : ℕ) (y : ℝ), p i (fun _ ↦ y) = (y ^ i) • p i (fun _ ↦ 1) := by
    intro i y
    have hscale : (fun _ : Fin i ↦ y) = (fun _ : Fin i ↦ y • (1 : ℝ)) := by ext _; simp
    rw [hscale, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_fin]
  have hrem_clean : ∀ k : ℕ,
      (fun y : ℝ ↦ g y - p.partialSum k y) =O[𝓝 (0 : ℝ)] (fun y : ℝ ↦ y ^ k) := by
    intro k
    have hrem := hp.isBigO_sub_partialSum_pow k
    rw [Asymptotics.isBigO_iff] at hrem ⊢
    obtain ⟨c, hc⟩ := hrem
    refine ⟨c, ?_⟩
    filter_upwards [hc] with y hy
    simpa only [zero_add, Real.norm_eq_abs, abs_pow, abs_abs] using hy
  have hzero_coeff : ∀ j < n, p j (fun _ ↦ 1) = 0 := by
    intro j hj
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have hpart : ∀ y : ℝ, p.partialSum (j + 1) y = ((y ^ j : ℝ) : ℂ) • p j (fun _ ↦ 1) := by
        intro y
        rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ]
        have hlt : ∑ i ∈ Finset.range j, p i (fun _ ↦ y) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hi' : i < j := Finset.mem_range.mp hi
          rw [hcoeff_eval i y, ih i hi' (lt_trans hi' hj), smul_zero]
        rw [hlt, zero_add, hcoeff_eval j y, real_smul_eq_ofReal_smul']
      have hgj : g =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ (j + 1)) :=
        hO.trans (isBigO_pow_of_le (Nat.succ_le_of_lt hj))
      have hterm : (fun y : ℝ ↦ ((y ^ j : ℝ) : ℂ) • p j (fun _ ↦ 1)) =O[𝓝 (0 : ℝ)]
          (fun y : ℝ ↦ y ^ (j + 1)) := by
        have hsub := hrem_clean (j + 1)
        have h1 : (fun y : ℝ ↦ g y - (g y - ((y ^ j : ℝ) : ℂ) • p j (fun _ ↦ 1))) =O[𝓝 (0 : ℝ)]
            (fun y : ℝ ↦ y ^ (j + 1)) :=
          hgj.sub (by simpa only [hpart] using hsub)
        simpa only [sub_sub_cancel] using h1
      exact eq_zero_of_smul_pow_isBigO_pow_succ hterm
  refine ⟨p n (fun _ ↦ 1), ?_⟩
  have hpart_n : ∀ y : ℝ, p.partialSum (n + 1) y = ((y ^ n : ℝ) : ℂ) • p n (fun _ ↦ 1) := by
    intro y
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ]
    have hlt : ∑ i ∈ Finset.range n, p i (fun _ ↦ y) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' : i < n := Finset.mem_range.mp hi
      rw [hcoeff_eval i y, hzero_coeff i hi', smul_zero]
    rw [hlt, zero_add, hcoeff_eval n y, real_smul_eq_ofReal_smul']
  simpa only [hpart_n] using hrem_clean (n + 1)

private lemma isBigO_exp_real_smul_sub_one {𝔸 : Type*} [CStarAlgebra 𝔸] (G : 𝔸) (a : ℝ) :
    (fun t : ℝ ↦ exp (((a * t : ℝ) : ℂ) • G) - 1) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t) := by
  let _ : NormedAlgebra ℝ 𝔸 := NormedAlgebra.restrictScalars ℝ ℂ 𝔸
  have h1 : HasDerivAt (fun t : ℝ ↦ a * t) a 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul a
  have h2 := (hasDerivAt_exp_real_smul G (a * 0)).scomp 0 h1
  have hderiv : HasDerivAt (fun t : ℝ ↦ exp (((a * t : ℝ) : ℂ) • G)) ((a : ℂ) • G) 0 := by
    simpa only [Function.comp_def, mul_zero, Complex.ofReal_zero, zero_smul, exp_zero,
      one_mul, real_smul_eq_ofReal_smul'] using h2
  have hO := hderiv.isBigO_sub
  simpa only [mul_zero, Complex.ofReal_zero, zero_smul, exp_zero, sub_zero] using hO

private lemma isBigO_exp_real_smul_one {𝔸 : Type*} [CStarAlgebra 𝔸] (G : 𝔸) (a : ℝ) :
    (fun t : ℝ ↦ exp (((a * t : ℝ) : ℂ) • G)) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound (Real.exp (|a| * ‖G‖)) ?_
  rw [Metric.eventually_nhds_iff]
  refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at ht
  rw [norm_one, mul_one]
  refine (norm_exp_real_smul_le G (a * t)).trans (Real.exp_le_exp.mpr ?_)
  rw [abs_mul]
  have hle : |a| * |t| ≤ |a| * 1 := mul_le_mul_of_nonneg_left ht.le (abs_nonneg a)
  rw [mul_one] at hle
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg G)

private lemma isBigO_mul_right_of_isBigO {𝔸 : Type*} [CStarAlgebra 𝔸]
    {f : ℝ → 𝔸} {g : ℝ → 𝔸} {u v : ℝ → ℝ}
    (hf : f =O[𝓝 (0 : ℝ)] u) (hg : g =O[𝓝 (0 : ℝ)] v) :
    (fun t : ℝ ↦ f t * g t) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ u t * v t) := by
  rw [Asymptotics.isBigO_iff] at hf hg ⊢
  obtain ⟨Cf, hCf⟩ := hf
  obtain ⟨Cg, hCg⟩ := hg
  refine ⟨max Cf 0 * max Cg 0, ?_⟩
  filter_upwards [hCf, hCg] with t hft hgt
  have h1 : ‖f t‖ ≤ max Cf 0 * ‖u t‖ := hft.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (norm_nonneg _))
  have h2 : ‖g t‖ ≤ max Cg 0 * ‖v t‖ := hgt.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (norm_nonneg _))
  calc
    ‖f t * g t‖ ≤ ‖f t‖ * ‖g t‖ := norm_mul_le _ _
    _ ≤ (max Cf 0 * ‖u t‖) * (max Cg 0 * ‖v t‖) :=
      mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (le_max_right _ _) (norm_nonneg _))
    _ = max Cf 0 * max Cg 0 * ‖u t * v t‖ := by rw [norm_mul]; ring

private lemma mul_order_expansion {𝔸 : Type*} [CStarAlgebra 𝔸]
    {A B : ℝ → 𝔸} {G C : 𝔸} {a b α β : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hA : (fun t : ℝ ↦ A t - exp (((a * t : ℝ) : ℂ) • G) - ((α * t ^ m : ℝ) : ℂ) • C) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ (m + 1)))
    (hB : (fun t : ℝ ↦ B t - exp (((b * t : ℝ) : ℂ) • G) - ((β * t ^ m : ℝ) : ℂ) • C) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ (m + 1))) :
    (fun t : ℝ ↦ A t * B t - exp ((((a + b) * t : ℝ) : ℂ) • G) -
        (((α + β) * t ^ m : ℝ) : ℂ) • C) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ (m + 1)) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  let Ea : ℝ → 𝔸 := fun t ↦ exp (((a * t : ℝ) : ℂ) • G)
  let Eb : ℝ → 𝔸 := fun t ↦ exp (((b * t : ℝ) : ℂ) • G)
  let Ra : ℝ → 𝔸 := fun t ↦ A t - Ea t - ((α * t ^ m : ℝ) : ℂ) • C
  let Rb : ℝ → 𝔸 := fun t ↦ B t - Eb t - ((β * t ^ m : ℝ) : ℂ) • C
  have hEab : ∀ t : ℝ, Ea t * Eb t = exp ((((a + b) * t : ℝ) : ℂ) • G) := by
    intro t
    simp only [Ea, Eb]
    rw [← exp_add_of_commute ((Commute.refl G).smul_left _ |>.smul_right _), ← add_smul]
    congr 2
    push_cast
    ring
  have hdecomp : ∀ t : ℝ,
      A t * B t - exp ((((a + b) * t : ℝ) : ℂ) • G) - (((α + β) * t ^ m : ℝ) : ℂ) • C =
        ((α * t ^ m : ℝ) : ℂ) • (C * (Eb t - 1)) +
        ((β * t ^ m : ℝ) : ℂ) • ((Ea t - 1) * C) +
        Ea t * Rb t + Ra t * Eb t +
        ((α * t ^ m : ℝ) : ℂ) • C * (((β * t ^ m : ℝ) : ℂ) • C) +
        ((α * t ^ m : ℝ) : ℂ) • C * Rb t +
        Ra t * (((β * t ^ m : ℝ) : ℂ) • C) +
        Ra t * Rb t := by
    intro t
    have hAeq : A t = Ea t + ((α * t ^ m : ℝ) : ℂ) • C + Ra t := by simp only [Ra]; abel
    have hBeq : B t = Eb t + ((β * t ^ m : ℝ) : ℂ) • C + Rb t := by simp only [Rb]; abel
    have hadd : (((α + β) * t ^ m : ℝ) : ℂ) • C =
        ((α * t ^ m : ℝ) : ℂ) • C + ((β * t ^ m : ℝ) : ℂ) • C := by
      rw [add_mul, Complex.ofReal_add, add_smul]
    rw [← hEab t, hAeq, hBeq, hadd]
    simp only [add_mul, mul_add, mul_sub, sub_mul, mul_one, one_mul, smul_sub, smul_add,
      smul_mul_assoc, mul_smul_comm]
    abel
  have h1 : (fun t : ℝ ↦ ((α * t ^ m : ℝ) : ℂ) • (C * (Eb t - 1))) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ (m + 1)) := by
    have ht1 : (fun t : ℝ ↦ ((α * t ^ m : ℝ) : ℂ) • C) =O[𝓝 0] (fun t : ℝ ↦ t ^ m) := by
      refine IsBigO.of_bound (|α| * ‖C‖) (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      ring_nf
      exact le_rfl
    have hmul := isBigO_mul_right_of_isBigO ht1 (isBigO_exp_real_smul_sub_one G b)
    simpa only [smul_mul_assoc, ← pow_succ] using hmul
  have h2 : (fun t : ℝ ↦ ((β * t ^ m : ℝ) : ℂ) • ((Ea t - 1) * C)) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ (m + 1)) := by
    have ht1 : (fun t : ℝ ↦ ((β * t ^ m : ℝ) : ℂ) • (Ea t - 1)) =O[𝓝 0]
        (fun t : ℝ ↦ t ^ (m + 1)) := by
      have hsc : (fun t : ℝ ↦ ((β * t ^ m : ℝ) : ℂ) • (1 : 𝔸)) =O[𝓝 0] (fun t : ℝ ↦ t ^ m) := by
        refine IsBigO.of_bound (|β| * ‖(1 : 𝔸)‖) (Filter.Eventually.of_forall fun t ↦ ?_)
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        ring_nf
        exact le_rfl
      have hmul := isBigO_mul_right_of_isBigO hsc (isBigO_exp_real_smul_sub_one G a)
      simpa only [smul_mul_assoc, one_mul, ← pow_succ] using hmul
    have hC : (fun _ : ℝ ↦ C) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
      IsBigO.of_bound ‖C‖ (Filter.Eventually.of_forall fun _ ↦ by simp)
    have hmul := isBigO_mul_right_of_isBigO ht1 hC
    simpa only [smul_mul_assoc, mul_one] using hmul
  have h3 : (fun t : ℝ ↦ Ea t * Rb t) =O[𝓝 0] (fun t : ℝ ↦ t ^ (m + 1)) := by
    simpa only [one_mul] using isBigO_mul_right_of_isBigO (isBigO_exp_real_smul_one G a) hB
  have h4 : (fun t : ℝ ↦ Ra t * Eb t) =O[𝓝 0] (fun t : ℝ ↦ t ^ (m + 1)) := by
    simpa only [mul_one] using isBigO_mul_right_of_isBigO hA (isBigO_exp_real_smul_one G b)
  have h5 : (fun t : ℝ ↦ ((α * t ^ m : ℝ) : ℂ) • C * (((β * t ^ m : ℝ) : ℂ) • C)) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ (m + 1)) := by
    have hpow2m : (fun t : ℝ ↦ t ^ (2 * m)) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ (m + 1)) :=
      isBigO_pow_of_le (by omega)
    have hsc : (fun t : ℝ ↦ ((α * t ^ m : ℝ) : ℂ) • C * (((β * t ^ m : ℝ) : ℂ) • C)) =O[𝓝 0]
        (fun t : ℝ ↦ t ^ (2 * m)) := by
      refine IsBigO.of_bound (|α| * |β| * ‖C * C‖) (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, norm_smul, norm_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_pow, two_mul, pow_add, abs_mul, abs_pow]
      ring_nf
      exact le_rfl
    exact hsc.trans hpow2m
  have h6 : (fun t : ℝ ↦ ((α * t ^ m : ℝ) : ℂ) • C * Rb t) =O[𝓝 0] (fun t : ℝ ↦ t ^ (m + 1)) := by
    have ht1 : (fun t : ℝ ↦ ((α * t ^ m : ℝ) : ℂ) • C) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
      have hpow0 : (fun t : ℝ ↦ t ^ m) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
        simpa only [pow_zero] using isBigO_pow_of_le (Nat.zero_le m)
      have hsc : (fun t : ℝ ↦ ((α * t ^ m : ℝ) : ℂ) • C) =O[𝓝 0] (fun t : ℝ ↦ t ^ m) := by
        refine IsBigO.of_bound (|α| * ‖C‖) (Filter.Eventually.of_forall fun t ↦ ?_)
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        ring_nf
        exact le_rfl
      exact hsc.trans hpow0
    simpa only [one_mul] using isBigO_mul_right_of_isBigO ht1 hB
  have h7 : (fun t : ℝ ↦ Ra t * (((β * t ^ m : ℝ) : ℂ) • C)) =O[𝓝 0] (fun t : ℝ ↦ t ^ (m + 1)) := by
    have ht1 : (fun t : ℝ ↦ ((β * t ^ m : ℝ) : ℂ) • C) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
      have hpow0 : (fun t : ℝ ↦ t ^ m) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
        simpa only [pow_zero] using isBigO_pow_of_le (Nat.zero_le m)
      have hsc : (fun t : ℝ ↦ ((β * t ^ m : ℝ) : ℂ) • C) =O[𝓝 0] (fun t : ℝ ↦ t ^ m) := by
        refine IsBigO.of_bound (|β| * ‖C‖) (Filter.Eventually.of_forall fun t ↦ ?_)
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        ring_nf
        exact le_rfl
      exact hsc.trans hpow0
    simpa only [mul_one] using isBigO_mul_right_of_isBigO hA ht1
  have h8 : (fun t : ℝ ↦ Ra t * Rb t) =O[𝓝 0] (fun t : ℝ ↦ t ^ (m + 1)) := by
    have hRb1 : Rb =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
      hB.trans (by simpa only [pow_zero] using isBigO_pow_of_le (Nat.zero_le (m + 1)))
    simpa only [mul_one] using isBigO_mul_right_of_isBigO hA hRb1
  have hsum := ((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add h8
  exact hsum.congr' (Filter.Eventually.of_forall fun t ↦ (hdecomp t).symm)
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Time-reversal symmetry automatically cancels even-order error terms (`S_{2k} = S_{2k-1}`,
`main.tex:89`): if `F t * F (-t) = 1` and `F t - exp (t G) - t^(2k) D = O(t^(2k+1))` (`k ≥ 1`),
then `D = 0`. -/
theorem timeReversal_even_order_cancel {𝔸 : Type*} [CStarAlgebra 𝔸]
    {F : ℝ → 𝔸} {G D : 𝔸} {k : ℕ} (hk : 1 ≤ k)
    (hrev : ∀ t : ℝ, F t * F (-t) = 1)
    (hF : (fun t : ℝ ↦ F t - exp ((t : ℂ) • G) - ((t ^ (2 * k) : ℝ) : ℂ) • D) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ (2 * k + 1))) :
    D = 0 := by
  have hF_neg : (fun t : ℝ ↦ F (-t) - exp ((((-1) * t : ℝ) : ℂ) • G) -
      (((1 : ℝ) * t ^ (2 * k) : ℝ) : ℂ) • D) =O[𝓝 0] (fun t : ℝ ↦ t ^ (2 * k + 1)) := by
    have hcomp := hF.comp_tendsto (continuous_neg.tendsto (0 : ℝ) |>.trans_eq (by simp))
    have hneg_pow : ∀ t : ℝ, (-t) ^ (2 * k) = t ^ (2 * k) := fun t ↦
      (even_two_mul k).neg_pow t
    have hneg_pow1 : ∀ t : ℝ, ‖(-t) ^ (2 * k + 1)‖ = ‖t ^ (2 * k + 1)‖ := by
      intro t
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, abs_neg]
    have h1 : (fun t : ℝ ↦ F (-t) - exp ((((-1) * t : ℝ) : ℂ) • G) -
        (((1 : ℝ) * t ^ (2 * k) : ℝ) : ℂ) • D) =O[𝓝 0] (fun t : ℝ ↦ (-t) ^ (2 * k + 1)) := by
      refine hcomp.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
        (Filter.Eventually.of_forall fun _ ↦ rfl)
      simp only [Function.comp_def, neg_one_mul, Complex.ofReal_neg, one_mul, hneg_pow]
    exact h1.trans (IsBigO.of_bound 1 (Filter.Eventually.of_forall fun t ↦ by
      rw [one_mul, hneg_pow1]))
  have hF_pos : (fun t : ℝ ↦ F t - exp ((((1 : ℝ) * t : ℝ) : ℂ) • G) -
      (((1 : ℝ) * t ^ (2 * k) : ℝ) : ℂ) • D) =O[𝓝 0] (fun t : ℝ ↦ t ^ (2 * k + 1)) := by
    simpa only [one_mul] using hF
  have hprod := mul_order_expansion (by omega : 1 ≤ 2 * k) hF_pos hF_neg
  have h2D : (fun t : ℝ ↦ ((t ^ (2 * k) : ℝ) : ℂ) • ((2 : ℂ) • D)) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ (2 * k + 1)) := by
    refine hprod.neg_left.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    dsimp only
    rw [hrev t]
    have h0 : ((1 : ℝ) + (-1 : ℝ)) * t = 0 := by ring
    rw [h0, Complex.ofReal_zero, zero_smul, exp_zero, sub_self, zero_sub, neg_neg, smul_smul]
    congr 1
    push_cast
    ring
  have h2D_zero : (2 : ℂ) • D = 0 := eq_zero_of_smul_pow_isBigO_pow_succ h2D
  calc
    D = ((2 : ℂ)⁻¹ * 2) • D := by norm_num
    _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • D) := by rw [smul_smul]
    _ = 0 := by rw [h2D_zero, smul_zero]

/-- Arbitrary even-order accuracy theorem for the Suzuki recursion (`eq:suzuki_recursion`,
`eq:suzuki_weights`, `main.tex:79-91`): for any analytic, time-reversal-symmetric second-order
base formula `S₂` with `S₂(t) - exp (t G) = O(t^3)`, every `k ≥ 1` satisfies
`S_{2k}(t) - exp (t G) = O(t^{2k + 1})` (`S_{2k} = S_{2k - 1}`). -/
theorem suzukiHigherOrder_isBigO {𝔸 : Type*} [CStarAlgebra 𝔸]
    {S₂ : ℂ → 𝔸} {G : 𝔸}
    (hAnal : AnalyticAt ℂ S₂ 0)
    (hrev : ∀ lam : ℂ, S₂ lam * S₂ (-lam) = 1)
    (hbase : (fun t : ℝ ↦ S₂ (t : ℂ) - exp ((t : ℂ) • G)) =O[𝓝 0] (fun t : ℝ ↦ t ^ 3)) :
    ∀ {k : ℕ}, 1 ≤ k →
      (fun t : ℝ ↦ suzukiHigherOrder S₂ k (t : ℂ) - exp ((t : ℂ) • G)) =O[𝓝 0]
        (fun t : ℝ ↦ t ^ (2 * k + 1)) := by
  let _ : NormedAlgebra ℝ 𝔸 := NormedAlgebra.restrictScalars ℝ ℂ 𝔸
  have hAnalReal : ∀ n : ℕ, AnalyticAt ℝ (fun t : ℝ ↦ suzukiHigherOrder S₂ n (t : ℂ) -
      exp ((t : ℂ) • G)) 0 := by
    intro n
    have h1 : AnalyticAt ℝ (fun t : ℝ ↦ suzukiHigherOrder S₂ n (t : ℂ)) 0 := by
      have hc := (analyticAt_suzukiHigherOrder hAnal n).restrictScalars (𝕜 := ℝ)
      have hof : AnalyticAt ℝ (Complex.ofRealCLM : ℝ → ℂ) 0 :=
        ContinuousLinearMap.analyticAt _ 0
      exact hc.comp_of_eq hof Complex.ofReal_zero
    have h2 : AnalyticAt ℝ (fun t : ℝ ↦ exp ((t : ℂ) • G)) 0 := by
      have hexp : AnalyticAt ℝ (exp : 𝔸 → 𝔸) 0 := exp_analytic 0
      have hlin : AnalyticAt ℝ (fun t : ℝ ↦ t • G) 0 :=
        analyticAt_id.smul analyticAt_const
      exact hexp.comp_of_eq hlin (zero_smul ℝ G)
    exact h1.sub h2
  intro k hk
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      refine hbase.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
        (Filter.Eventually.of_forall fun _ ↦ rfl)
      simp only [Nat.zero_add, suzukiHigherOrder_one]
    | succ m =>
      have hprev : (fun t : ℝ ↦ suzukiHigherOrder S₂ (m + 1) (t : ℂ) - exp ((t : ℂ) • G)) =O[𝓝 0]
          (fun t : ℝ ↦ t ^ (2 * (m + 1) + 1)) := ih (by omega)
      set ord : ℕ := 2 * (m + 1) + 1 with hord_def
      have hord_eq : ord = 2 * (m + 2) - 1 := by omega
      obtain ⟨C, hC⟩ := extract_leading_term (hAnalReal (m + 1)) hprev
      set p : ℝ := suzukiWeight (m + 2)
      set q : ℝ := 1 - 4 * p
      have hscale : ∀ c : ℝ,
          (fun t : ℝ ↦ suzukiHigherOrder S₂ (m + 1) (((c * t : ℝ) : ℂ)) -
            exp (((c * t : ℝ) : ℂ) • G) - ((c ^ ord * t ^ ord : ℝ) : ℂ) • C) =O[𝓝 0]
            (fun t : ℝ ↦ t ^ (ord + 1)) := by
        intro c
        have htend : Tendsto (fun t : ℝ ↦ c * t) (𝓝 (0 : ℝ)) (𝓝 0) := by
          have hc : Continuous (fun t : ℝ ↦ c * t) := continuous_const.mul continuous_id
          simpa only [mul_zero] using hc.tendsto 0
        have hcomp := hC.comp_tendsto htend
        have hpow_c : (fun t : ℝ ↦ (c * t) ^ (ord + 1)) =O[𝓝 (0 : ℝ)]
            (fun t : ℝ ↦ t ^ (ord + 1)) := by
          refine IsBigO.of_bound (|c| ^ (ord + 1)) (Filter.Eventually.of_forall fun t ↦ ?_)
          rw [mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow]
        refine (hcomp.trans hpow_c).congr' (Filter.Eventually.of_forall fun t ↦ ?_)
          (Filter.Eventually.of_forall fun _ ↦ rfl)
        simp only [Function.comp_def, mul_pow]
      have hp1 := hscale p
      have hq1 := hscale q
      have hp2 := mul_order_expansion (by omega : 1 ≤ ord) hp1 hp1
      have hp2q := mul_order_expansion (by omega : 1 ≤ ord) hp2 hq1
      have hp4q := mul_order_expansion (by omega : 1 ≤ ord) hp2q hp2
      have hsum_coeff : p + p + q + (p + p) = 1 := by simp only [q]; ring
      have hcancel : p ^ ord + p ^ ord + q ^ ord + (p ^ ord + p ^ ord) = 0 := by
        have hc := suzukiWeight_odd_power_cancel (k := m + 2) (by omega)
        rw [← hord_eq] at hc
        linarith
      have hstep_even :
          (fun t : ℝ ↦ suzukiHigherOrder S₂ (m + 2) (t : ℂ) - exp ((t : ℂ) • G)) =O[𝓝 0]
            (fun t : ℝ ↦ t ^ (2 * (m + 2))) := by
        have hord1 : ord + 1 = 2 * (m + 2) := by omega
        rw [← hord1]
        refine hp4q.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
          (Filter.Eventually.of_forall fun _ ↦ rfl)
        dsimp only
        rw [hsum_coeff, hcancel, one_mul, zero_mul, Complex.ofReal_zero, zero_smul, sub_zero,
          suzukiHigherOrder_succ_succ]
        have hsq : ∀ x : 𝔸, x * x = x ^ 2 := fun x ↦ (sq x).symm
        simp only [p, q, hsq, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_ofNat]
      obtain ⟨D, hD⟩ := extract_leading_term (hAnalReal (m + 2)) hstep_even
      have hrev_next : ∀ t : ℝ,
          suzukiHigherOrder S₂ (m + 2) (t : ℂ) * suzukiHigherOrder S₂ (m + 2) ((-t : ℝ) : ℂ) = 1 :=
        fun t ↦ by
          simpa only [Complex.ofReal_neg] using suzukiHigherOrder_mul_neg hrev (m + 2) (t : ℂ)
      have hD_zero : D = 0 := timeReversal_even_order_cancel (k := m + 2) (by omega) hrev_next hD
      simpa only [hD_zero, smul_zero, sub_zero] using hD

end Papers.arxiv_2505_04240
