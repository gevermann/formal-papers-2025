module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Jonathan Chapman, "Large-order
   perturbation theory of linear eigenvalue problems", arXiv:2509.14763,
   https://arxiv.org/abs/2509.14763. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Factorial, Binomial, Harmonic, and Half-Integer Gamma Bounds

Shared combinatorial and asymptotic bounds used to prove the large-order perturbation recurrence
theorems across Examples 1–4 of `arXiv:2509.14763` (`BlackHoleExample`, `AnharmonicOscillator`,
`RossbyWaves`, and `TwoSingularities`).

## Main declarations

- `natCeilDiv`: ceiling integer division `(a + b - 1) / b` dominating `(a : ℝ) / (b : ℝ)`.
- `harmonicReal`: real harmonic sum `H_n = ∑_{i=1}^n 1 / i`, together with monotonicity of `H_n`,
  antitonicity of `H_n / n`, `H_n ≤ 2 √n`, and `H_n / n → 0` as `n → ∞`.
- `rwRho`: rational half-integer Gamma sequence `ρ_k = 2 Γ(k + 1/2) / √π`, satisfying the
  telescoping step `(2k + 2)(2k + 1) ρ_k = 4(k + 1) ρ_{k+1}` and pure factorial ratio bounds.
- `rwSumA_le`, `rwSumD_le`, `rwSumBH_le`: hockey-stick and reciprocal-binomial majorants for the
  coupled recurrence sums in `RossbyWaves.lean`.
-/

public section

open Filter Finset Set Topology
open scoped Real

namespace Papers.arxiv_2509_14763

/-! ### Ceiling integer division -/

/-- Ceiling integer division `⌈a / b⌉ = (a + b - 1) / b` on `ℕ`. -/
@[expose]
def natCeilDiv (a b : ℕ) : ℕ :=
  (a + b - 1) / b

theorem div_le_natCeilDiv (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (natCeilDiv a b : ℝ) := by
  have hb_real : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hb_real]
  have hnat : a ≤ natCeilDiv a b * b := by
    dsimp [natCeilDiv]
    have hdiv := Nat.div_add_mod (a + b - 1) b
    have hmod : (a + b - 1) % b < b := Nat.mod_lt _ hb
    rw [mul_comm]
    omega
  exact_mod_cast hnat

/-! ### Binomial and hockey-stick helpers -/

/-- For `1 ≤ j ≤ k - 1`, `k ≤ k.choose j`. -/
theorem self_le_choose {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k - 1) :
    k ≤ k.choose j := by
  induction k generalizing j with
  | zero => omega
  | succ m ih =>
    simp only [Nat.add_sub_cancel] at hjk
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · simp
    · rcases eq_or_lt_of_le hjk with rfl | hjm
      · simp
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        rw [Nat.choose_succ_succ]
        change m + 1 ≤ m.choose j' + m.choose (j' + 1)
        rcases eq_or_lt_of_le (show 1 ≤ j' by omega) with rfl | hj'2
        · have h2 : m ≤ m.choose 2 := ih (by omega) (by omega)
          have h1 : m.choose 1 = m := Nat.choose_one_right m
          change m + 1 ≤ m.choose 1 + m.choose 2
          rw [h1]
          omega
        · have hA : m ≤ m.choose j' := ih (by omega) (by omega)
          have hB : m ≤ m.choose (j' + 1) := ih (by omega) (by omega)
          omega

/-- Hockey-stick identity `∑_{u=0}^K (a + u).choose u = (a + K + 1).choose K`. -/
theorem sum_range_add_choose_eq (a K : ℕ) :
    ∑ u ∈ Finset.range (K + 1), (a + u).choose u = (a + K + 1).choose K := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show a + (k + 1) = a + k + 1 by omega]
    exact (Nat.choose_succ_succ (a + k + 1) k).symm

/-- Cast identity `(a + b)! = a! * b! * (a + b).choose a` in `ℝ`. -/
theorem factorial_add_eq_mul_choose (a b : ℕ) :
    (((a + b).factorial : ℕ) : ℝ) =
      (a.factorial : ℝ) * (b.factorial : ℝ) * (((a + b).choose a : ℕ) : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h
  have hcast : (((a + b).choose a * a.factorial * b.factorial : ℕ) : ℝ) =
      (((a + b).factorial : ℕ) : ℝ) := by exact_mod_cast h
  linarith [show (((a + b).choose a * a.factorial * b.factorial : ℕ) : ℝ) =
      (a.factorial : ℝ) * (b.factorial : ℝ) * (((a + b).choose a : ℕ) : ℝ) by push_cast; ring]

/-! ### Real harmonic numbers -/

/-- Real harmonic sum `H_n = ∑_{i=1}^n 1 / i`. -/
noncomputable def harmonicReal (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ)

@[simp]
theorem harmonicReal_zero : harmonicReal 0 = 0 := by
  simp [harmonicReal]

theorem harmonicReal_succ (n : ℕ) :
    harmonicReal (n + 1) = harmonicReal n + 1 / ((n : ℝ) + 1) := by
  unfold harmonicReal
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm]
  push_cast
  rfl

theorem harmonicReal_nonneg (n : ℕ) : 0 ≤ harmonicReal n :=
  Finset.sum_nonneg fun i _ ↦ by positivity

theorem one_le_harmonicReal {n : ℕ} (hn : 1 ≤ n) : 1 ≤ harmonicReal n := by
  induction hn with
  | refl =>
    simp [harmonicReal]
  | @step m _ ih =>
    rw [harmonicReal_succ]
    have hpos : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    linarith

theorem harmonicReal_mono {m n : ℕ} (hmn : m ≤ n) : harmonicReal m ≤ harmonicReal n := by
  unfold harmonicReal
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ ↦ by positivity
  intro x hx
  simp only [Finset.mem_Icc] at hx ⊢
  omega

theorem harmonicReal_div_anti {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    harmonicReal n / (n : ℝ) ≤ harmonicReal m / (m : ℝ) := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih =>
    refine le_trans ?_ ih
    have hk1 : 1 ≤ k := le_trans hm hmk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hH1 : 1 ≤ harmonicReal k := one_le_harmonicReal hk1
    change harmonicReal (k + 1) / (((k + 1 : ℕ) : ℝ)) ≤ harmonicReal k / (k : ℝ)
    rw [harmonicReal_succ, Nat.cast_add, Nat.cast_one, div_le_div_iff₀ hk1_pos hk_pos]
    have hfrac : (k : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hk1_pos]
      linarith
    have hmul : 1 / ((k : ℝ) + 1) * (k : ℝ) = (k : ℝ) / ((k : ℝ) + 1) := one_div_mul_eq_div _ _
    nlinarith

theorem harmonicReal_le_two_sqrt (n : ℕ) :
    harmonicReal n ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [harmonicReal_succ, Nat.cast_add, Nat.cast_one]
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hs_pos : 0 < Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ) := by
      have : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr hk1_pos
      have : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
      linarith
    have hdiff :
        (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) = 1 := by
      have hsq1 : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt hk1_pos.le
      have hsq0 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
      nlinarith
    have hsqrt_le : Real.sqrt ((k : ℝ) + 1) ≤ (k : ℝ) + 1 := by
      rw [Real.sqrt_le_left hk1_pos.le]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hsqrt0_le : Real.sqrt (k : ℝ) ≤ (k : ℝ) + 1 :=
      le_trans (Real.sqrt_le_sqrt (by linarith)) hsqrt_le
    have hstep : 1 / ((k : ℝ) + 1) ≤ 2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := by
      rw [div_le_iff₀ hk1_pos]
      have hsum_le : Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ) ≤ 2 * ((k : ℝ) + 1) := by
        linarith
      nlinarith
    linarith

theorem tendsto_harmonicReal_div_atTop :
    Tendsto (fun n : ℕ ↦ harmonicReal n / (n : ℝ)) atTop (𝓝 0) := by
  have hsqrt_inv : Tendsto (fun n : ℕ ↦ 2 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ 2 / Real.sqrt x) atTop (𝓝 (2 * 0)) :=
      tendsto_const_nhds.mul (Real.tendsto_sqrt_atTop.inv_tendsto_atTop)
    rw [mul_zero] at h1
    exact (h1.comp tendsto_natCast_atTop_atTop).congr fun n ↦ by simp [div_eq_mul_inv]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_inv ?_ ?_
  · filter_upwards with n
    exact div_nonneg (harmonicReal_nonneg n) (Nat.cast_nonneg n)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    calc
      harmonicReal n / (n : ℝ) ≤ (2 * Real.sqrt (n : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right (harmonicReal_le_two_sqrt n) hn_pos.le
      _ = 2 / Real.sqrt (n : ℝ) := by
        rw [div_eq_div_iff hn_pos.ne' hs_pos.ne']
        nlinarith

theorem sum_inv_two_mul_sub_one_le (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (j : ℝ) - 1) ≤ harmonicReal n := by
  unfold harmonicReal
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj.1
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem sum_inv_two_mul_add_one_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ s ∈ Finset.Icc 0 (n - 1), (1 : ℝ) / (2 * (s : ℝ) + 1) ≤ harmonicReal n := by
  have hbij : ∑ s ∈ Finset.Icc 0 (n - 1), (1 : ℝ) / (2 * (s : ℝ) + 1) =
      ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (j : ℝ) - 1) := by
    refine Finset.sum_bij (fun s _ ↦ s + 1) ?_ ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_Icc] at hs ⊢; omega
    · intro s₁ _ s₂ _ h; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro s _; push_cast; ring_nf
  rw [hbij]
  exact sum_inv_two_mul_sub_one_le n

/-! ### Half-integer Gamma sequence `rwRho` -/

/-- Rational half-integer Gamma sequence `ρ_k = 2 Γ(k + 1/2) / √π` (`ρ_0 = 2, ρ_1 = 1`). -/
noncomputable def rwRho : ℕ → ℝ
  | 0 => 2
  | k + 1 => ((k : ℝ) + 1 / 2) * rwRho k

@[simp]
theorem rwRho_zero : rwRho 0 = 2 := by
  rw [rwRho]

@[simp]
theorem rwRho_succ (k : ℕ) : rwRho (k + 1) = ((k : ℝ) + 1 / 2) * rwRho k := by
  rw [rwRho]

theorem rwRho_one : rwRho 1 = 1 := by
  rw [rwRho_succ, rwRho_zero]; norm_num

theorem rwRho_pos (k : ℕ) : 0 < rwRho k := by
  induction k with
  | zero => norm_num
  | succ m ih => rw [rwRho_succ]; positivity

theorem rwRho_step_mul (k : ℕ) :
    (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * rwRho k =
      4 * ((k : ℝ) + 1) * rwRho (k + 1) := by
  rw [rwRho_succ]
  ring

theorem rwRho_eq_gamma (k : ℕ) :
    rwRho k = 2 * Real.Gamma ((k : ℝ) + 1 / 2) / Real.sqrt Real.pi := by
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  induction k with
  | zero =>
    simp only [rwRho_zero, Nat.cast_zero, zero_add]
    rw [Real.Gamma_one_half_eq]
    field_simp [hpi_ne]
  | succ m ih =>
    rw [rwRho_succ, ih, Nat.cast_add, Nat.cast_one]
    have hshift : (m : ℝ) + 1 + 1 / 2 = ((m : ℝ) + 1 / 2) + 1 := by ring
    have hne : (m : ℝ) + 1 / 2 ≠ 0 := by positivity
    rw [hshift, Real.Gamma_add_one hne]
    ring

theorem gamma_sub_half_div_sqrt_pi {n : ℕ} (hn : 1 ≤ n) :
    Real.Gamma ((n : ℝ) - 1 / 2) / Real.sqrt Real.pi = rwRho (n - 1) / 2 := by
  have harg : (n : ℝ) - 1 / 2 = ((n - 1 : ℕ) : ℝ) + 1 / 2 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
    ring
  rw [harg, rwRho_eq_gamma]
  ring

theorem rwRho_le_factorial {k : ℕ} (hk : 1 ≤ k) :
    rwRho k ≤ (k.factorial : ℝ) := by
  induction hk with
  | refl => simp
  | @step m hm1 ih =>
    rw [rwRho_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h1 : (m : ℝ) + 1 / 2 ≤ (m : ℝ) + 1 := by linarith
    exact mul_le_mul h1 ih (rwRho_pos m).le (by positivity)

theorem rwRho_div_le_factorial_div {a b : ℕ} (hab : a ≤ b) :
    rwRho b / rwRho a ≤ (b.factorial : ℝ) / (a.factorial : ℝ) := by
  induction hab with
  | refl =>
    rw [div_self (rwRho_pos a).ne', div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a))]
  | @step m _ ih =>
    rw [rwRho_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      (((m : ℝ) + 1 / 2) * rwRho m) / rwRho a
        = ((m : ℝ) + 1 / 2) * (rwRho m / rwRho a) := mul_div_assoc _ _ _
      _ ≤ ((m : ℝ) + 1) * ((m.factorial : ℝ) / (a.factorial : ℝ)) :=
          mul_le_mul (by linarith) ih (div_nonneg (rwRho_pos m).le (rwRho_pos a).le) (by positivity)
      _ = (((m : ℝ) + 1) * (m.factorial : ℝ)) / (a.factorial : ℝ) := (mul_div_assoc _ _ _).symm

theorem rwRho_div_le_pred_factorial_div {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    rwRho a / rwRho b ≤ ((a - 1).factorial : ℝ) / ((b - 1).factorial : ℝ) := by
  induction hab with
  | refl =>
    rw [div_self (rwRho_pos a).ne',
      div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a - 1)))]
  | @step m ham ih =>
    have hm1 : 1 ≤ m := le_trans ha ham
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hfac : (m + 1 - 1).factorial = m * (m - 1).factorial := by
      have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [hsub, Nat.factorial_succ]
      have hm_eq : (m - 1) + 1 = m := by omega
      rw [hm_eq]
    rw [rwRho_succ, hfac, Nat.cast_mul]
    calc
      rwRho a / (((m : ℝ) + 1 / 2) * rwRho m)
        = (rwRho a / rwRho m) / ((m : ℝ) + 1 / 2) := by rw [div_div, mul_comm]
      _ ≤ (((a - 1).factorial : ℝ) / ((m - 1).factorial : ℝ)) / (m : ℝ) := by
          refine le_trans (div_le_div_of_nonneg_right ih (by positivity)) ?_
          exact div_le_div_of_nonneg_left (by positivity) hm_pos (by linarith)
      _ = ((a - 1).factorial : ℝ) / ((m : ℝ) * ((m - 1).factorial : ℝ)) := by
          rw [div_div, mul_comm]

theorem rwRho_pred_div_rwRho {n : ℕ} (hn : 2 ≤ n) :
    rwRho (n - 2) / rwRho (n - 1) = 2 / (2 * (n : ℝ) - 3) := by
  have hsub : n - 1 = (n - 2) + 1 := by omega
  rw [hsub, rwRho_succ]
  have hr_ne : rwRho (n - 2) ≠ 0 := (rwRho_pos (n - 2)).ne'
  have hden_ne : 2 * (n : ℝ) - 3 ≠ 0 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hcast : ((n - 2 : ℕ) : ℝ) + 1 / 2 = (2 * (n : ℝ) - 3) / 2 := by
    rw [Nat.cast_sub hn]
    norm_num
    ring
  rw [hcast]
  field_simp [hr_ne, hden_ne]

/-! ### Coupled double-sum majorants `rwSumA_le`, `rwSumD_le`, `rwSumBH_le` -/

private theorem factorial_pred_mul {N : ℕ} (hN : 1 ≤ N) :
    (N.factorial : ℝ) = (N : ℝ) * ((N - 1).factorial : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  simp [Nat.factorial_succ]

private theorem sum_s0_factorial_le {N : ℕ} (hN : 2 ≤ N) :
    ∑ m ∈ Finset.Icc 2 N,
      (((m - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) / (2 * (N.factorial : ℝ)) ≤
      1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  have hsplit : Finset.Icc 2 N = insert N (Finset.Icc 2 (N - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega)]
  have htop :
      (((N - 1).factorial : ℝ) * ((N - N).factorial : ℝ)) / (2 * (N.factorial : ℝ)) =
        1 / (2 * (N : ℝ)) := by
    have hfac := factorial_pred_mul (by omega : 1 ≤ N)
    have hf_ne : ((N - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one, hfac]
    field_simp [hf_ne, hN_pos.ne']
  rw [htop]
  have hrest :
      ∑ m ∈ Finset.Icc 2 (N - 1),
        (((m - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) / (2 * (N.factorial : ℝ)) ≤
      1 / (2 * (N : ℝ)) := by
    calc
      ∑ m ∈ Finset.Icc 2 (N - 1),
          (((m - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) / (2 * (N.factorial : ℝ))
        ≤ ∑ _m ∈ Finset.Icc 2 (N - 1), 1 / (2 * (N : ℝ) * ((N : ℝ) - 1)) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm
          have hch : N - 1 ≤ (N - 1).choose (m - 1) :=
            self_le_choose (by omega) (by omega)
          have hch_r : (N : ℝ) - 1 ≤ (((N - 1).choose (m - 1) : ℕ) : ℝ) := by
            have hc : (((N - 1 : ℕ) : ℝ)) ≤ (((N - 1).choose (m - 1) : ℕ) : ℝ) :=
              Nat.cast_le.mpr hch
            rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hc
          have hNfac : (N.factorial : ℝ) =
              (N : ℝ) * (((m - 1).factorial : ℝ) * ((N - m).factorial : ℝ) *
                (((N - 1).choose (m - 1) : ℕ) : ℝ)) := by
            have h1 := factorial_pred_mul (by omega : 1 ≤ N)
            have h2 := factorial_add_eq_mul_choose (m - 1) (N - m)
            rw [show m - 1 + (N - m) = N - 1 by omega] at h2
            rw [h1, h2]
          have hprod_pos : 0 < ((m - 1).factorial : ℝ) * ((N - m).factorial : ℝ) := by positivity
          rw [hNfac]
          have heq :
              (((m - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) /
                (2 * ((N : ℝ) * (((m - 1).factorial : ℝ) * ((N - m).factorial : ℝ) *
                  (((N - 1).choose (m - 1) : ℕ) : ℝ)))) =
              1 / (2 * (N : ℝ) * (((N - 1).choose (m - 1) : ℕ) : ℝ)) := by
            field_simp [hprod_pos.ne', hN_pos.ne']
          rw [heq]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      _ = ((Finset.Icc 2 (N - 1)).card : ℝ) / (2 * (N : ℝ) * ((N : ℝ) - 1)) := by
          simp [div_eq_mul_inv]
      _ ≤ 1 / (2 * (N : ℝ)) := by
          have hcard : ((Finset.Icc 2 (N - 1)).card : ℝ) ≤ (N : ℝ) - 1 := by
            rw [Nat.card_Icc]
            have hle : N - 1 + 1 - 2 ≤ N - 1 := by omega
            have hc : (((N - 1 + 1 - 2 : ℕ) : ℝ)) ≤ (((N - 1 : ℕ) : ℝ)) := Nat.cast_le.mpr hle
            rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hc
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  calc
    1 / (2 * (N : ℝ)) + ∑ m ∈ Finset.Icc 2 (N - 1),
        (((m - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) / (2 * (N.factorial : ℝ))
      ≤ 1 / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) := add_le_add_right hrest _
    _ = 1 / (N : ℝ) := by ring

private theorem sum_partial_fraction_le {N : ℕ} (hN : 2 ≤ N) :
    ∑ m ∈ Finset.Icc 2 (N - 1),
      (1 : ℝ) / (((m : ℝ) - 1) * ((N : ℝ) - (m : ℝ) + 1)) ≤
      2 * harmonicReal N / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hpf : ∀ m ∈ Finset.Icc 2 (N - 1),
      (1 : ℝ) / (((m : ℝ) - 1) * ((N : ℝ) - (m : ℝ) + 1)) =
        (1 / (N : ℝ)) * (1 / ((m : ℝ) - 1) + 1 / ((N : ℝ) - (m : ℝ) + 1)) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm1 : (m : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm.1
      linarith
    have hNm : (N : ℝ) - (m : ℝ) + 1 ≠ 0 := by
      have : (m : ℝ) ≤ (N : ℝ) - 1 := by
        have hc := Nat.cast_le (α := ℝ).mpr hm.2
        rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hc
      linarith
    field_simp [hm1, hNm, hN_pos.ne']
    ring
  rw [Finset.sum_congr rfl hpf, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hs1 : ∑ m ∈ Finset.Icc 2 (N - 1), (1 : ℝ) / ((m : ℝ) - 1) ≤ harmonicReal N := by
    have hinj : ∑ m ∈ Finset.Icc 2 (N - 1), (1 : ℝ) / ((m : ℝ) - 1) =
        ∑ i ∈ Finset.Icc 1 (N - 2), (1 : ℝ) / (i : ℝ) := by
      refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro i hi; rw [Finset.mem_Icc] at hi
        exact ⟨i + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro m hm; rw [Finset.mem_Icc] at hm
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [hinj]
    exact harmonicReal_mono (by omega)
  have hs2 : ∑ m ∈ Finset.Icc 2 (N - 1), (1 : ℝ) / ((N : ℝ) - (m : ℝ) + 1) ≤ harmonicReal N := by
    have hinj : ∑ m ∈ Finset.Icc 2 (N - 1), (1 : ℝ) / ((N : ℝ) - (m : ℝ) + 1) =
        ∑ i ∈ Finset.Icc 2 (N - 1), (1 : ℝ) / (i : ℝ) := by
      refine Finset.sum_bij (fun m _ ↦ N + 1 - m) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro i hi; rw [Finset.mem_Icc] at hi
        exact ⟨N + 1 - i, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro m hm; rw [Finset.mem_Icc] at hm
        have hcast : ((N + 1 - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) + 1 := by
          rw [Nat.cast_sub (by omega : m ≤ N + 1), Nat.cast_add, Nat.cast_one]
          ring
        rw [hcast]
    rw [hinj]
    unfold harmonicReal
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ ↦ by positivity
    intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
  calc
    (1 / (N : ℝ)) * (∑ x ∈ Finset.Icc 2 (N - 1), 1 / ((x : ℝ) - 1) +
        ∑ x ∈ Finset.Icc 2 (N - 1), 1 / ((N : ℝ) - (x : ℝ) + 1))
      ≤ (1 / (N : ℝ)) * (harmonicReal N + harmonicReal N) :=
        mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) (by positivity)
    _ = 2 * harmonicReal N / (N : ℝ) := by ring

private theorem sum_hockey_tail_le {N m : ℕ} (hm2 : 2 ≤ m) (hmN : m ≤ N - 1) :
    ∑ u ∈ Finset.Icc 2 (N - m + 1),
      (((m + u - 2).factorial : ℝ) * ((N - m).factorial : ℝ)) /
        ((u.factorial : ℝ) * (N.factorial : ℝ)) ≤
      1 / (((m : ℝ) - 1) * ((N : ℝ) - (m : ℝ) + 1)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := by omega
    positivity
  have hterm : ∀ u ∈ Finset.Icc 2 (N - m + 1),
      (((m + u - 2).factorial : ℝ) * ((N - m).factorial : ℝ)) /
          ((u.factorial : ℝ) * (N.factorial : ℝ)) =
        (((m - 2).factorial : ℝ) * ((N - m).factorial : ℝ) / (N.factorial : ℝ)) *
          (((m - 2 + u).choose u : ℕ) : ℝ) := by
    intro u _
    have hidx : m + u - 2 = m - 2 + u := by omega
    have hch := factorial_add_eq_mul_choose (m - 2) u
    have hch' : (((m - 2 + u).factorial : ℕ) : ℝ) =
        ((m - 2).factorial : ℝ) * (u.factorial : ℝ) * (((m - 2 + u).choose u : ℕ) : ℝ) := by
      have := factorial_add_eq_mul_choose u (m - 2)
      rw [add_comm u (m - 2)] at this
      linarith [this]
    have hu_ne : (u.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
    have hNf_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    rw [hidx, hch']
    field_simp [hu_ne, hNf_ne]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsub :
      ∑ u ∈ Finset.Icc 2 (N - m + 1), (((m - 2 + u).choose u : ℕ) : ℝ) ≤
        ∑ u ∈ Finset.range (N - m + 2), (((m - 2 + u).choose u : ℕ) : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ ↦ Nat.cast_nonneg _
    intro u hu; rw [Finset.mem_Icc] at hu; rw [Finset.mem_range]; omega
  have hhockey :
      ∑ u ∈ Finset.range (N - m + 2), (((m - 2 + u).choose u : ℕ) : ℝ) =
        ((N.choose (N - m + 1) : ℕ) : ℝ) := by
    have hnat := sum_range_add_choose_eq (m - 2) (N - m + 1)
    rw [show m - 2 + (N - m + 1) + 1 = N by omega] at hnat
    exact_mod_cast hnat
  calc
    (((m - 2).factorial : ℝ) * ((N - m).factorial : ℝ) / (N.factorial : ℝ)) *
        ∑ u ∈ Finset.Icc 2 (N - m + 1), (((m - 2 + u).choose u : ℕ) : ℝ)
      ≤ (((m - 2).factorial : ℝ) * ((N - m).factorial : ℝ) / (N.factorial : ℝ)) *
          ((N.choose (N - m + 1) : ℕ) : ℝ) := by
        rw [← hhockey]
        exact mul_le_mul_of_nonneg_left hsub (by positivity)
    _ = 1 / (((m : ℝ) - 1) * ((N : ℝ) - (m : ℝ) + 1)) := by
        have hNfac := factorial_add_eq_mul_choose (N - m + 1) (m - 1)
        rw [show N - m + 1 + (m - 1) = N by omega] at hNfac
        have hf1 : ((m - 1).factorial : ℝ) = ((m : ℝ) - 1) * ((m - 2).factorial : ℝ) := by
          conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, Nat.factorial_succ]
          push_cast
          have : ((m - 2 : ℕ) : ℝ) + 1 = (m : ℝ) - 1 := by
            rw [Nat.cast_sub hm2]; norm_num; ring
          rw [this]
        have hf2 : ((N - m + 1).factorial : ℝ) =
            ((N : ℝ) - (m : ℝ) + 1) * ((N - m).factorial : ℝ) := by
          conv_lhs => rw [Nat.factorial_succ]
          push_cast
          have : ((N - m : ℕ) : ℝ) + 1 = (N : ℝ) - (m : ℝ) + 1 := by
            rw [Nat.cast_sub (by omega : m ≤ N)]
          rw [this]
        have hch_pos : (0 : ℝ) < ((N.choose (N - m + 1) : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hm2_ne : ((m - 2).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hNm_ne : ((N - m).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm2; linarith
        have hNm1_ne : (N : ℝ) - (m : ℝ) + 1 ≠ 0 := by
          have hc := Nat.cast_le (α := ℝ).mpr hmN
          rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hc; linarith
        rw [hNfac, hf1, hf2]
        field_simp [hch_pos.ne', hm2_ne, hNm_ne, hm1_ne, hNm1_ne]

/-- Majorant `(7 H_N / 6 + 1) / N` for the hockey-stick double sum `A(N)` (`N ≥ 2`). -/
theorem rwSumA_le {N : ℕ} (hN : 2 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, ∑ s ∈ Finset.Icc 0 (N - m),
      (((m + s - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) /
        (2 * (2 * (s : ℝ) + 1) * (s.factorial : ℝ) * (N.factorial : ℝ)) ≤
      (7 / 6 * harmonicReal N + 1) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsplit_m : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit_m, Finset.sum_insert (by simp)]
  -- m = 1 term
  have hm1 :
      ∑ s ∈ Finset.Icc 0 (N - 1),
        (((1 + s - 1).factorial : ℝ) * ((N - 1).factorial : ℝ)) /
          (2 * (2 * (s : ℝ) + 1) * (s.factorial : ℝ) * (N.factorial : ℝ)) ≤
        harmonicReal N / (2 * (N : ℝ)) := by
    have hfac := factorial_pred_mul (by omega : 1 ≤ N)
    have heq : ∀ s ∈ Finset.Icc 0 (N - 1),
        (((1 + s - 1).factorial : ℝ) * ((N - 1).factorial : ℝ)) /
            (2 * (2 * (s : ℝ) + 1) * (s.factorial : ℝ) * (N.factorial : ℝ)) =
          (1 / (2 * (N : ℝ))) * ((1 : ℝ) / (2 * (s : ℝ) + 1)) := by
      intro s _
      have hs_eq : 1 + s - 1 = s := by omega
      have hsf_ne : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
      have hNf_ne : ((N - 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2s_ne : 2 * (s : ℝ) + 1 ≠ 0 := by positivity
      rw [hs_eq, hfac]
      field_simp [hsf_ne, hNf_ne, h2s_ne, hN_pos.ne']
    rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
    calc
      (1 / (2 * (N : ℝ))) * ∑ s ∈ Finset.Icc 0 (N - 1), 1 / (2 * (s : ℝ) + 1)
        ≤ (1 / (2 * (N : ℝ))) * harmonicReal N :=
          mul_le_mul_of_nonneg_left (sum_inv_two_mul_add_one_le (by omega)) (by positivity)
      _ = harmonicReal N / (2 * (N : ℝ)) := by ring
  -- m ≥ 2 split into s = 0 and s ≥ 1
  have hm2 :
      ∑ m ∈ Finset.Icc 2 N, ∑ s ∈ Finset.Icc 0 (N - m),
        (((m + s - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) /
          (2 * (2 * (s : ℝ) + 1) * (s.factorial : ℝ) * (N.factorial : ℝ)) =
      (∑ m ∈ Finset.Icc 2 N,
        (((m - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) / (2 * (N.factorial : ℝ))) +
      ∑ m ∈ Finset.Icc 2 (N - 1), ∑ s ∈ Finset.Icc 1 (N - m),
        (((m + s - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) /
          (2 * (2 * (s : ℝ) + 1) * (s.factorial : ℝ) * (N.factorial : ℝ)) := by
    have hsplit_s : ∀ m ∈ Finset.Icc 2 N,
        ∑ s ∈ Finset.Icc 0 (N - m),
          (((m + s - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) /
            (2 * (2 * (s : ℝ) + 1) * (s.factorial : ℝ) * (N.factorial : ℝ)) =
        (((m - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) / (2 * (N.factorial : ℝ)) +
        ∑ s ∈ Finset.Icc 1 (N - m),
          (((m + s - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) /
            (2 * (2 * (s : ℝ) + 1) * (s.factorial : ℝ) * (N.factorial : ℝ)) := by
      intro m _
      have hIcc : Finset.Icc 0 (N - m) = insert 0 (Finset.Icc 1 (N - m)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      simp only [add_zero, Nat.cast_zero, mul_zero, zero_add, mul_one, Nat.factorial_zero,
        Nat.cast_one]
    rw [Finset.sum_congr rfl hsplit_s, Finset.sum_add_distrib]
    congr 1
    have hsplit_N : Finset.Icc 2 N = insert N (Finset.Icc 2 (N - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit_N, Finset.sum_insert (by simp; omega)]
    simp
  rw [hm2]
  have hs0 := sum_s0_factorial_le hN
  have hs1 :
      ∑ m ∈ Finset.Icc 2 (N - 1), ∑ s ∈ Finset.Icc 1 (N - m),
        (((m + s - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) /
          (2 * (2 * (s : ℝ) + 1) * (s.factorial : ℝ) * (N.factorial : ℝ)) ≤
        2 * harmonicReal N / (3 * (N : ℝ)) := by
    calc
      ∑ m ∈ Finset.Icc 2 (N - 1), ∑ s ∈ Finset.Icc 1 (N - m),
          (((m + s - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) /
            (2 * (2 * (s : ℝ) + 1) * (s.factorial : ℝ) * (N.factorial : ℝ))
        ≤ ∑ m ∈ Finset.Icc 2 (N - 1),
            (1 / 3 : ℝ) * (1 / (((m : ℝ) - 1) * ((N : ℝ) - (m : ℝ) + 1))) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm
          have hle_u :
              ∑ s ∈ Finset.Icc 1 (N - m),
                (((m + s - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) /
                  (2 * (2 * (s : ℝ) + 1) * (s.factorial : ℝ) * (N.factorial : ℝ)) ≤
              (1 / 3 : ℝ) * ∑ u ∈ Finset.Icc 2 (N - m + 1),
                (((m + u - 2).factorial : ℝ) * ((N - m).factorial : ℝ)) /
                  ((u.factorial : ℝ) * (N.factorial : ℝ)) := by
            have hbij :
                ∑ u ∈ Finset.Icc 2 (N - m + 1),
                  (((m + u - 2).factorial : ℝ) * ((N - m).factorial : ℝ)) /
                    ((u.factorial : ℝ) * (N.factorial : ℝ)) =
                ∑ s ∈ Finset.Icc 1 (N - m),
                  (((m + s - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) /
                    (((s + 1).factorial : ℝ) * (N.factorial : ℝ)) := by
              refine Finset.sum_bij (fun u _ ↦ u - 1) ?_ ?_ ?_ ?_
              · intro u hu; rw [Finset.mem_Icc] at hu ⊢; omega
              · intro u₁ hu₁ u₂ hu₂ h; rw [Finset.mem_Icc] at hu₁ hu₂; omega
              · intro s hs; rw [Finset.mem_Icc] at hs
                exact ⟨s + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
              · intro u hu; rw [Finset.mem_Icc] at hu
                rw [show m + (u - 1) - 1 = m + u - 2 by omega,
                  show u - 1 + 1 = u by omega]
            rw [hbij, Finset.mul_sum]
            refine Finset.sum_le_sum fun s hs ↦ ?_
            rw [Finset.mem_Icc] at hs
            have hs1_cast : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs.1
            have hden :
                3 * (((s + 1).factorial : ℝ) * (N.factorial : ℝ)) ≤
                  2 * (2 * (s : ℝ) + 1) * (s.factorial : ℝ) * (N.factorial : ℝ) := by
              rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
              have h4s : 3 * ((s : ℝ) + 1) ≤ 2 * (2 * (s : ℝ) + 1) := by linarith
              have hpos : 0 ≤ (s.factorial : ℝ) * (N.factorial : ℝ) := by positivity
              calc
                3 * (((s : ℝ) + 1) * (s.factorial : ℝ) * (N.factorial : ℝ))
                  = (3 * ((s : ℝ) + 1)) * ((s.factorial : ℝ) * (N.factorial : ℝ)) := by ring
                _ ≤ (2 * (2 * (s : ℝ) + 1)) * ((s.factorial : ℝ) * (N.factorial : ℝ)) :=
                    mul_le_mul_of_nonneg_right h4s hpos
                _ = 2 * (2 * (s : ℝ) + 1) * (s.factorial : ℝ) * (N.factorial : ℝ) := by ring
            have hnum_nonneg : 0 ≤ ((m + s - 1).factorial : ℝ) * ((N - m).factorial : ℝ) := by
              positivity
            have hpos_lhs : 0 < 3 * (((s + 1).factorial : ℝ) * (N.factorial : ℝ)) := by positivity
            calc
              (((m + s - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) /
                  (2 * (2 * (s : ℝ) + 1) * (s.factorial : ℝ) * (N.factorial : ℝ))
                ≤ (((m + s - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) /
                    (3 * (((s + 1).factorial : ℝ) * (N.factorial : ℝ))) :=
                  div_le_div_of_nonneg_left hnum_nonneg hpos_lhs hden
              _ = (1 / 3 : ℝ) * ((((m + s - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) /
                    (((s + 1).factorial : ℝ) * (N.factorial : ℝ))) := by ring
          exact le_trans hle_u
            (mul_le_mul_of_nonneg_left (sum_hockey_tail_le hm.1 hm.2) (by positivity))
      _ = (1 / 3 : ℝ) * ∑ m ∈ Finset.Icc 2 (N - 1),
            1 / (((m : ℝ) - 1) * ((N : ℝ) - (m : ℝ) + 1)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / 3 : ℝ) * (2 * harmonicReal N / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_partial_fraction_le hN) (by positivity)
      _ = 2 * harmonicReal N / (3 * (N : ℝ)) := by ring
  calc
    (∑ s ∈ Finset.Icc 0 (N - 1),
        (((1 + s - 1).factorial : ℝ) * ((N - 1).factorial : ℝ)) /
          (2 * (2 * (s : ℝ) + 1) * (s.factorial : ℝ) * (N.factorial : ℝ))) +
      ((∑ m ∈ Finset.Icc 2 N,
          (((m - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) / (2 * (N.factorial : ℝ))) +
        ∑ m ∈ Finset.Icc 2 (N - 1), ∑ s ∈ Finset.Icc 1 (N - m),
          (((m + s - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) /
            (2 * (2 * (s : ℝ) + 1) * (s.factorial : ℝ) * (N.factorial : ℝ)))
      ≤ harmonicReal N / (2 * (N : ℝ)) + (1 / (N : ℝ) + 2 * harmonicReal N / (3 * (N : ℝ))) :=
        add_le_add hm1 (add_le_add hs0 hs1)
    _ = (7 / 6 * harmonicReal N + 1) / (N : ℝ) := by
        field_simp [hN_pos.ne']
        ring

/-- Majorant `(5 / 4) * H_N / N` for the second hockey-stick double sum `D(N)` (`N ≥ 2`). -/
theorem rwSumD_le {N : ℕ} (hN : 2 ≤ N) :
    ∑ m ∈ Finset.Icc 1 (N - 1), ∑ idx ∈ Finset.Icc 1 (N - m),
      (((m + idx - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) /
        (4 * (idx : ℝ) * (idx.factorial : ℝ) * (N.factorial : ℝ)) ≤
      (5 / 4 * harmonicReal N) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsplit_m : Finset.Icc 1 (N - 1) = insert 1 (Finset.Icc 2 (N - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit_m, Finset.sum_insert (by simp)]
  have hm1 :
      ∑ idx ∈ Finset.Icc 1 (N - 1),
        (((1 + idx - 1).factorial : ℝ) * ((N - 1).factorial : ℝ)) /
          (4 * (idx : ℝ) * (idx.factorial : ℝ) * (N.factorial : ℝ)) ≤
        harmonicReal N / (4 * (N : ℝ)) := by
    have hfac := factorial_pred_mul (by omega : 1 ≤ N)
    have heq : ∀ idx ∈ Finset.Icc 1 (N - 1),
        (((1 + idx - 1).factorial : ℝ) * ((N - 1).factorial : ℝ)) /
            (4 * (idx : ℝ) * (idx.factorial : ℝ) * (N.factorial : ℝ)) =
          (1 / (4 * (N : ℝ))) * ((1 : ℝ) / (idx : ℝ)) := by
      intro idx hidx
      rw [Finset.mem_Icc] at hidx
      have hidx_pos : (idx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hf_ne : (idx.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hNf_ne : ((N - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [show 1 + idx - 1 = idx by omega, hfac]
      field_simp [hidx_pos, hf_ne, hNf_ne, hN_pos.ne']
    rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
    calc
      (1 / (4 * (N : ℝ))) * ∑ idx ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / (idx : ℝ)
        ≤ (1 / (4 * (N : ℝ))) * harmonicReal N :=
          mul_le_mul_of_nonneg_left (harmonicReal_mono (by omega)) (by positivity)
      _ = harmonicReal N / (4 * (N : ℝ)) := by ring
  have hm2 :
      ∑ m ∈ Finset.Icc 2 (N - 1), ∑ idx ∈ Finset.Icc 1 (N - m),
        (((m + idx - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) /
          (4 * (idx : ℝ) * (idx.factorial : ℝ) * (N.factorial : ℝ)) ≤
        harmonicReal N / (N : ℝ) := by
    calc
      ∑ m ∈ Finset.Icc 2 (N - 1), ∑ idx ∈ Finset.Icc 1 (N - m),
          (((m + idx - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) /
            (4 * (idx : ℝ) * (idx.factorial : ℝ) * (N.factorial : ℝ))
        ≤ ∑ m ∈ Finset.Icc 2 (N - 1),
            (1 / 2 : ℝ) * (1 / (((m : ℝ) - 1) * ((N : ℝ) - (m : ℝ) + 1))) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm
          have hle_u :
              ∑ idx ∈ Finset.Icc 1 (N - m),
                (((m + idx - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) /
                  (4 * (idx : ℝ) * (idx.factorial : ℝ) * (N.factorial : ℝ)) ≤
              (1 / 2 : ℝ) * ∑ u ∈ Finset.Icc 2 (N - m + 1),
                (((m + u - 2).factorial : ℝ) * ((N - m).factorial : ℝ)) /
                  ((u.factorial : ℝ) * (N.factorial : ℝ)) := by
            have hbij :
                ∑ u ∈ Finset.Icc 2 (N - m + 1),
                  (((m + u - 2).factorial : ℝ) * ((N - m).factorial : ℝ)) /
                    ((u.factorial : ℝ) * (N.factorial : ℝ)) =
                ∑ idx ∈ Finset.Icc 1 (N - m),
                  (((m + idx - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) /
                    (((idx + 1).factorial : ℝ) * (N.factorial : ℝ)) := by
              refine Finset.sum_bij (fun u _ ↦ u - 1) ?_ ?_ ?_ ?_
              · intro u hu; rw [Finset.mem_Icc] at hu ⊢; omega
              · intro u₁ hu₁ u₂ hu₂ h; rw [Finset.mem_Icc] at hu₁ hu₂; omega
              · intro idx hidx; rw [Finset.mem_Icc] at hidx
                exact ⟨idx + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
              · intro u hu; rw [Finset.mem_Icc] at hu
                rw [show m + (u - 1) - 1 = m + u - 2 by omega, show u - 1 + 1 = u by omega]
            rw [hbij, Finset.mul_sum]
            refine Finset.sum_le_sum fun idx hidx ↦ ?_
            rw [Finset.mem_Icc] at hidx
            have hidx1 : (1 : ℝ) ≤ (idx : ℝ) := Nat.one_le_cast.mpr hidx.1
            have hden :
                2 * (((idx + 1).factorial : ℝ) * (N.factorial : ℝ)) ≤
                  4 * (idx : ℝ) * (idx.factorial : ℝ) * (N.factorial : ℝ) := by
              rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
              have h4 : 2 * ((idx : ℝ) + 1) ≤ 4 * (idx : ℝ) := by linarith
              have hpos : 0 ≤ (idx.factorial : ℝ) * (N.factorial : ℝ) := by positivity
              calc
                2 * (((idx : ℝ) + 1) * (idx.factorial : ℝ) * (N.factorial : ℝ))
                  = (2 * ((idx : ℝ) + 1)) * ((idx.factorial : ℝ) * (N.factorial : ℝ)) := by ring
                _ ≤ (4 * (idx : ℝ)) * ((idx.factorial : ℝ) * (N.factorial : ℝ)) :=
                    mul_le_mul_of_nonneg_right h4 hpos
                _ = 4 * (idx : ℝ) * (idx.factorial : ℝ) * (N.factorial : ℝ) := by ring
            calc
              (((m + idx - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) /
                  (4 * (idx : ℝ) * (idx.factorial : ℝ) * (N.factorial : ℝ))
                ≤ (((m + idx - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) /
                    (2 * (((idx + 1).factorial : ℝ) * (N.factorial : ℝ))) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hden
              _ = (1 / 2 : ℝ) * ((((m + idx - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) /
                    (((idx + 1).factorial : ℝ) * (N.factorial : ℝ))) := by ring
          exact le_trans hle_u
            (mul_le_mul_of_nonneg_left (sum_hockey_tail_le hm.1 hm.2) (by positivity))
      _ = (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 2 (N - 1),
            1 / (((m : ℝ) - 1) * ((N : ℝ) - (m : ℝ) + 1)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / 2 : ℝ) * (2 * harmonicReal N / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_partial_fraction_le hN) (by positivity)
      _ = harmonicReal N / (N : ℝ) := by ring
  calc
    (∑ idx ∈ Finset.Icc 1 (N - 1),
        (((1 + idx - 1).factorial : ℝ) * ((N - 1).factorial : ℝ)) /
          (4 * (idx : ℝ) * (idx.factorial : ℝ) * (N.factorial : ℝ))) +
      ∑ m ∈ Finset.Icc 2 (N - 1), ∑ idx ∈ Finset.Icc 1 (N - m),
        (((m + idx - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) /
          (4 * (idx : ℝ) * (idx.factorial : ℝ) * (N.factorial : ℝ))
      ≤ harmonicReal N / (4 * (N : ℝ)) + harmonicReal N / (N : ℝ) := add_le_add hm1 hm2
    _ = (5 / 4 * harmonicReal N) / (N : ℝ) := by
        field_simp [hN_pos.ne']
        ring

/-- Majorant `(H_N + 1) / N` for the reciprocal-binomial convolution `BH(N)` (`N ≥ 2`). -/
theorem rwSumBH_le {N : ℕ} (hN : 2 ≤ N) :
    ∑ a ∈ Finset.Icc 1 (N - 1),
      (((a.factorial : ℝ) * ((N - 1 - a).factorial : ℝ)) / (N.factorial : ℝ)) *
        harmonicReal (N - a) ≤
      (harmonicReal N + 1) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  have hsplit : Finset.Icc 1 (N - 1) = insert (N - 1) (Finset.Icc 1 (N - 2)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega)]
  have htop :
      ((((N - 1).factorial : ℝ) * ((N - 1 - (N - 1)).factorial : ℝ)) / (N.factorial : ℝ)) *
          harmonicReal (N - (N - 1)) =
        1 / (N : ℝ) := by
    have hfac := factorial_pred_mul (by omega : 1 ≤ N)
    have hf_ne : ((N - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h1 : N - (N - 1) = 1 := by omega
    have hH1 : harmonicReal 1 = 1 := by simp [harmonicReal]
    rw [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one, h1, hH1, mul_one, hfac]
    field_simp [hf_ne, hN_pos.ne']
  rw [htop]
  have hrest :
      ∑ a ∈ Finset.Icc 1 (N - 2),
        (((a.factorial : ℝ) * ((N - 1 - a).factorial : ℝ)) / (N.factorial : ℝ)) *
          harmonicReal (N - a) ≤
        harmonicReal N / (N : ℝ) := by
    calc
      ∑ a ∈ Finset.Icc 1 (N - 2),
          (((a.factorial : ℝ) * ((N - 1 - a).factorial : ℝ)) / (N.factorial : ℝ)) *
            harmonicReal (N - a)
        ≤ ∑ _a ∈ Finset.Icc 1 (N - 2), harmonicReal N / ((N : ℝ) * ((N : ℝ) - 1)) := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          rw [Finset.mem_Icc] at ha
          have hch : N - 1 ≤ (N - 1).choose a := self_le_choose ha.1 (by omega)
          have hch_r : (N : ℝ) - 1 ≤ (((N - 1).choose a : ℕ) : ℝ) := by
            have hc := Nat.cast_le (α := ℝ).mpr hch
            rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hc
          have hNfac : (N.factorial : ℝ) =
              (N : ℝ) * ((a.factorial : ℝ) * ((N - 1 - a).factorial : ℝ) *
                (((N - 1).choose a : ℕ) : ℝ)) := by
            have h1 := factorial_pred_mul (by omega : 1 ≤ N)
            have h2 := factorial_add_eq_mul_choose a (N - 1 - a)
            rw [show a + (N - 1 - a) = N - 1 by omega] at h2
            rw [h1, h2]
          have hprod_pos : 0 < (a.factorial : ℝ) * ((N - 1 - a).factorial : ℝ) := by positivity
          have heq :
              ((a.factorial : ℝ) * ((N - 1 - a).factorial : ℝ)) / (N.factorial : ℝ) =
                1 / ((N : ℝ) * (((N - 1).choose a : ℕ) : ℝ)) := by
            rw [hNfac]
            field_simp [hprod_pos.ne', hN_pos.ne']
          rw [heq]
          calc
            (1 / ((N : ℝ) * (((N - 1).choose a : ℕ) : ℝ))) * harmonicReal (N - a)
              ≤ (1 / ((N : ℝ) * ((N : ℝ) - 1))) * harmonicReal N := by
                refine mul_le_mul ?_ (harmonicReal_mono (by omega))
                  (harmonicReal_nonneg _) (by positivity)
                exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
            _ = harmonicReal N / ((N : ℝ) * ((N : ℝ) - 1)) := by ring
      _ = ((Finset.Icc 1 (N - 2)).card : ℝ) * (harmonicReal N / ((N : ℝ) * ((N : ℝ) - 1))) := by
          simp
      _ ≤ harmonicReal N / (N : ℝ) := by
          have hcard : ((Finset.Icc 1 (N - 2)).card : ℝ) ≤ (N : ℝ) - 1 := by
            rw [Nat.card_Icc]
            have hle : N - 2 + 1 - 1 ≤ N - 1 := by omega
            have hc := Nat.cast_le (α := ℝ).mpr hle
            rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hc
          calc
            ((Finset.Icc 1 (N - 2)).card : ℝ) * (harmonicReal N / ((N : ℝ) * ((N : ℝ) - 1)))
              ≤ ((N : ℝ) - 1) * (harmonicReal N / ((N : ℝ) * ((N : ℝ) - 1))) :=
                mul_le_mul_of_nonneg_right hcard
                  (div_nonneg (harmonicReal_nonneg N) (by positivity))
            _ = harmonicReal N / (N : ℝ) := by
                field_simp [hN_pos.ne', hN1_pos.ne']
  calc
    1 / (N : ℝ) + ∑ a ∈ Finset.Icc 1 (N - 2),
        (((a.factorial : ℝ) * ((N - 1 - a).factorial : ℝ)) / (N.factorial : ℝ)) *
          harmonicReal (N - a)
      ≤ 1 / (N : ℝ) + harmonicReal N / (N : ℝ) := add_le_add_right hrest _
    _ = (harmonicReal N + 1) / (N : ℝ) := by ring

/-! ### Rossby-wave coupled barrier caps and majorants -/

/-- Step majorant for `G(n, k) / (n - 1)!` in terms of prior odd/even barrier sequences
`co, ce : ℕ → ℝ`. -/
@[expose] noncomputable def rwOddMajorant (co ce : ℕ → ℝ) (n : ℕ) : ℝ :=
  1 +
    (∑ m ∈ Finset.Icc 1 (n - 1), ∑ s ∈ Finset.Icc 0 (n - 1 - m),
      co (n - m) * (((m + s - 1).factorial : ℝ) * ((n - m - 1).factorial : ℝ)) /
        (2 * (2 * (s : ℝ) + 1) * (s.factorial : ℝ) * ((n - 1).factorial : ℝ))) +
    (∑ m ∈ Finset.Icc 1 (n - 2), ∑ idx ∈ Finset.Icc 1 (n - 1 - m),
      ce (n - m) * (((m + idx - 1).factorial : ℝ) * ((n - m - 1).factorial : ℝ)) /
        (4 * (idx : ℝ) * (idx.factorial : ℝ) * ((n - 1).factorial : ℝ))) +
    (∑ j ∈ Finset.Icc 1 (n - 1),
      co (n - 1) / (2 * (2 * (j : ℝ) - 1) * ((n : ℝ) - 1))) +
    ∑ m ∈ Finset.Icc 2 (n - 1), ∑ j ∈ Finset.Icc 1 (n - m),
      (ce m * co (n - m) * (((m - 1).factorial : ℝ) * ((n - m - 1).factorial : ℝ))) /
        (4 * (2 * (j : ℝ) - 1) * ((n - 1).factorial : ℝ))

/-- Step majorant for the subleading remainder `|2 λ_n - ρ_{n-1}| / ρ_{n-1}` (and for
`F(n, k) / ρ_{n-1} - 1`) in terms of prior odd/even barrier sequences `co, ce : ℕ → ℝ`. -/
@[expose] noncomputable def rwEvenRemMajorant (co ce : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ idx ∈ Finset.Icc 1 (n - 2),
    (ce (n - 1) * 2) / (4 * (idx : ℝ) * (2 * (n : ℝ) - 3))) +
  (∑ m ∈ Finset.Icc 2 (n - 2), ∑ idx ∈ Finset.Icc 1 (n - 1 - m),
    ce (n - m) * (((m + idx - 2).factorial : ℝ) * ((n - m - 1).factorial : ℝ)) /
      (4 * (idx : ℝ) * (idx.factorial : ℝ) * ((n - 2).factorial : ℝ))) +
  (∑ m ∈ Finset.Icc 1 (n - 2), ∑ idx ∈ Finset.Icc 1 (n - 1 - m),
    co (n - m - 1) * (((m + idx - 2).factorial : ℝ) * ((n - m - 2).factorial : ℝ)) /
      (2 * (2 * (idx : ℝ) - 1) * ((idx - 1).factorial : ℝ) * ((n - 2).factorial : ℝ))) +
  (∑ j ∈ Finset.Icc 1 (n - 2),
    (ce (n - 1) * 2) / (4 * (j : ℝ) * (2 * (n : ℝ) - 3))) +
  ∑ m ∈ Finset.Icc 2 (n - 2), ∑ j ∈ Finset.Icc 1 (n - 1 - m),
    (ce m * ce (n - m) * (((m - 1).factorial : ℝ) * ((n - m - 2).factorial : ℝ))) /
      (8 * (j : ℝ) * ((n - 2).factorial : ℝ))

private def rwCoNat : ℕ → ℕ
  | 0 => 0 | 1 => 1024 | 2 => 1024 | 3 => 2220 | 4 => 3011 | 5 => 3467
  | 6 => 3680 | 7 => 3712 | 8 => 3618 | 9 => 3452 | 10 => 3250 | 11 => 3065
  | 12 => 2888 | 13 => 2752 | 14 => 2634 | 15 => 2550 | 16 => 2475 | 17 => 2428
  | 18 => 2395 | 19 => 2390 | 20 => 2369 | 21 => 2380 | 22 => 2402 | _ => 4096

private def rwCeNat : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 1024 | 3 => 1878 | 4 => 2378 | 5 => 2991
  | 6 => 3432 | 7 => 3658 | 8 => 3711 | 9 => 3634 | 10 => 3480 | 11 => 3301
  | 12 => 3121 | 13 => 2945 | 14 => 2808 | 15 => 2694 | 16 => 2611 | 17 => 2544
  | 18 => 2490 | 19 => 2456 | 20 => 2452 | 21 => 2431 | 22 => 2436 | _ => 4096

/-- Scaled odd-order barrier cap `co(n) ≤ 4`. -/
noncomputable def rwCoCap (n : ℕ) : ℝ :=
  (rwCoNat n : ℝ) / 1024

/-- Scaled even-order barrier cap `ce(n) ≤ 4`. -/
noncomputable def rwCeCap (n : ℕ) : ℝ :=
  (rwCeNat n : ℝ) / 1024

@[simp] theorem rwCoCap_one : rwCoCap 1 = 1 := by norm_num [rwCoCap, rwCoNat]
@[simp] theorem rwCoCap_two : rwCoCap 2 = 1 := by norm_num [rwCoCap, rwCoNat]
@[simp] theorem rwCeCap_one : rwCeCap 1 = 0 := by norm_num [rwCeCap, rwCeNat]
@[simp] theorem rwCeCap_two : rwCeCap 2 = 1 := by norm_num [rwCeCap, rwCeNat]

theorem rwCoCap_nonneg (n : ℕ) : 0 ≤ rwCoCap n := by
  unfold rwCoCap; positivity

theorem rwCeCap_nonneg (n : ℕ) : 0 ≤ rwCeCap n := by
  unfold rwCeCap; positivity

theorem rwCoCap_le_four (n : ℕ) : rwCoCap n ≤ 4 := by
  unfold rwCoCap
  have hle : rwCoNat n ≤ 4096 := by
    by_cases h : n ≤ 22
    · interval_cases n <;> decide
    · have hge : 23 ≤ n := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [add_comm]
      rfl
  have hc : (rwCoNat n : ℝ) ≤ 4096 := Nat.cast_le.mpr hle
  linarith

theorem rwCeCap_le_four (n : ℕ) : rwCeCap n ≤ 4 := by
  unfold rwCeCap
  have hle : rwCeNat n ≤ 4096 := by
    by_cases h : n ≤ 22
    · interval_cases n <;> decide
    · have hge : 23 ≤ n := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [add_comm]
      rfl
  have hc : (rwCeNat n : ℝ) ≤ 4096 := Nat.cast_le.mpr hle
  linarith

private def rwOddStepNat (n : ℕ) : ℕ :=
  1024 +
    (∑ m ∈ Finset.Icc 1 (n - 1), ∑ s ∈ Finset.Icc 0 (n - 1 - m),
      natCeilDiv (rwCoNat (n - m) * (m + s - 1).factorial * (n - m - 1).factorial)
        (2 * (2 * s + 1) * s.factorial * (n - 1).factorial)) +
    (∑ m ∈ Finset.Icc 1 (n - 2), ∑ idx ∈ Finset.Icc 1 (n - 1 - m),
      natCeilDiv (rwCeNat (n - m) * (m + idx - 1).factorial * (n - m - 1).factorial)
        (4 * idx * idx.factorial * (n - 1).factorial)) +
    (∑ j ∈ Finset.Icc 1 (n - 1),
      natCeilDiv (rwCoNat (n - 1)) (2 * (2 * j - 1) * (n - 1))) +
    ∑ m ∈ Finset.Icc 2 (n - 1), ∑ j ∈ Finset.Icc 1 (n - m),
      natCeilDiv (rwCeNat m * rwCoNat (n - m) * (m - 1).factorial * (n - m - 1).factorial)
        (1024 * 4 * (2 * j - 1) * (n - 1).factorial)

private def rwEvenStepNat (n : ℕ) : ℕ :=
  1024 +
    (∑ idx ∈ Finset.Icc 1 (n - 2),
      natCeilDiv (rwCeNat (n - 1) * 2) (4 * idx * (2 * n - 3))) +
    (∑ m ∈ Finset.Icc 2 (n - 2), ∑ idx ∈ Finset.Icc 1 (n - 1 - m),
      natCeilDiv (rwCeNat (n - m) * (m + idx - 2).factorial * (n - m - 1).factorial)
        (4 * idx * idx.factorial * (n - 2).factorial)) +
    (∑ m ∈ Finset.Icc 1 (n - 2), ∑ idx ∈ Finset.Icc 1 (n - 1 - m),
      natCeilDiv (rwCoNat (n - m - 1) * (m + idx - 2).factorial * (n - m - 2).factorial)
        (2 * (2 * idx - 1) * (idx - 1).factorial * (n - 2).factorial)) +
    (∑ j ∈ Finset.Icc 1 (n - 2),
      natCeilDiv (rwCeNat (n - 1) * 2) (4 * j * (2 * n - 3))) +
    ∑ m ∈ Finset.Icc 2 (n - 2), ∑ j ∈ Finset.Icc 1 (n - 1 - m),
      natCeilDiv (rwCeNat m * rwCeNat (n - m) * (m - 1).factorial * (n - m - 2).factorial)
        (1024 * 8 * j * (n - 2).factorial)

private theorem rwStepNat_le :
    ∀ n ∈ Finset.Icc 3 22, rwOddStepNat n ≤ rwCoNat n ∧ rwEvenStepNat n ≤ rwCeNat n := by
  decide

private theorem harmonicReal_22_le : harmonicReal 22 ≤ 37 / 10 := by
  have hsplit : ∀ k, harmonicReal (k + 1) = harmonicReal k + 1 / ((k : ℝ) + 1) := harmonicReal_succ
  norm_num [hsplit, harmonicReal_zero]

private theorem rwOddMajorant_four_le {n : ℕ} (hn : 3 ≤ n) :
    rwOddMajorant (fun _ ↦ 4) (fun _ ↦ 4) n ≤
      1 + 4 * ((7 / 6 * harmonicReal (n - 1) + 1) / ((n - 1 : ℕ) : ℝ)) +
        4 * ((5 / 4 * harmonicReal (n - 1)) / ((n - 1 : ℕ) : ℝ)) +
        2 * (harmonicReal (n - 1) / ((n - 1 : ℕ) : ℝ)) +
        4 * ((harmonicReal (n - 1) + 1) / ((n - 1 : ℕ) : ℝ)) := by
  set N := n - 1
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  unfold rwOddMajorant
  have hs1 :
      ∑ m ∈ Finset.Icc 1 N, ∑ s ∈ Finset.Icc 0 (N - m),
        (4 : ℝ) * (((m + s - 1).factorial : ℝ) * ((n - m - 1).factorial : ℝ)) /
          (2 * (2 * (s : ℝ) + 1) * (s.factorial : ℝ) * (N.factorial : ℝ)) ≤
      4 * ((7 / 6 * harmonicReal N + 1) / (N : ℝ)) := by
    have heq : ∀ m ∈ Finset.Icc 1 N,
        ∑ s ∈ Finset.Icc 0 (N - m),
          (4 : ℝ) * (((m + s - 1).factorial : ℝ) * ((n - m - 1).factorial : ℝ)) /
            (2 * (2 * (s : ℝ) + 1) * (s.factorial : ℝ) * (N.factorial : ℝ)) =
        4 * ∑ s ∈ Finset.Icc 0 (N - m),
          (((m + s - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) /
            (2 * (2 * (s : ℝ) + 1) * (s.factorial : ℝ) * (N.factorial : ℝ)) := by
      intro m _; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [show n - m - 1 = N - m by omega]; ring
    rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (rwSumA_le hN2) (by positivity)
  have hs2 :
      ∑ m ∈ Finset.Icc 1 (n - 2), ∑ idx ∈ Finset.Icc 1 (N - m),
        (4 : ℝ) * (((m + idx - 1).factorial : ℝ) * ((n - m - 1).factorial : ℝ)) /
          (4 * (idx : ℝ) * (idx.factorial : ℝ) * (N.factorial : ℝ)) ≤
      4 * ((5 / 4 * harmonicReal N) / (N : ℝ)) := by
    rw [show n - 2 = N - 1 by omega]
    have heq : ∀ m ∈ Finset.Icc 1 (N - 1),
        ∑ idx ∈ Finset.Icc 1 (N - m),
          (4 : ℝ) * (((m + idx - 1).factorial : ℝ) * ((n - m - 1).factorial : ℝ)) /
            (4 * (idx : ℝ) * (idx.factorial : ℝ) * (N.factorial : ℝ)) =
        4 * ∑ idx ∈ Finset.Icc 1 (N - m),
          (((m + idx - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) /
            (4 * (idx : ℝ) * (idx.factorial : ℝ) * (N.factorial : ℝ)) := by
      intro m _; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [show n - m - 1 = N - m by omega]; ring
    rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (rwSumD_le hN2) (by positivity)
  have hs3 :
      ∑ j ∈ Finset.Icc 1 N, (4 : ℝ) / (2 * (2 * (j : ℝ) - 1) * ((n : ℝ) - 1)) ≤
        2 * (harmonicReal N / (N : ℝ)) := by
    have hcast : (n : ℝ) - 1 = (N : ℝ) := by
      dsimp [N]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have heq : ∀ j ∈ Finset.Icc 1 N,
        (4 : ℝ) / (2 * (2 * (j : ℝ) - 1) * ((n : ℝ) - 1)) =
          (2 / (N : ℝ)) * (1 / (2 * (j : ℝ) - 1)) := by
      intro j hj; rw [Finset.mem_Icc] at hj
      have hj_ne : 2 * (j : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj.1; linarith
      rw [hcast]; field_simp [hN_pos.ne', hj_ne]; ring
    rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
    calc
      (2 / (N : ℝ)) * ∑ j ∈ Finset.Icc 1 N, 1 / (2 * (j : ℝ) - 1)
        ≤ (2 / (N : ℝ)) * harmonicReal N :=
          mul_le_mul_of_nonneg_left (sum_inv_two_mul_sub_one_le N) (by positivity)
      _ = 2 * (harmonicReal N / (N : ℝ)) := by ring
  have hs4 :
      ∑ m ∈ Finset.Icc 2 N, ∑ j ∈ Finset.Icc 1 (n - m),
        ((4 : ℝ) * 4 * (((m - 1).factorial : ℝ) * ((n - m - 1).factorial : ℝ))) /
          (4 * (2 * (j : ℝ) - 1) * (N.factorial : ℝ)) ≤
        4 * ((harmonicReal N + 1) / (N : ℝ)) := by
    have hbij :
        ∑ m ∈ Finset.Icc 2 N, ∑ j ∈ Finset.Icc 1 (n - m),
          ((4 : ℝ) * 4 * (((m - 1).factorial : ℝ) * ((n - m - 1).factorial : ℝ))) /
            (4 * (2 * (j : ℝ) - 1) * (N.factorial : ℝ)) =
        4 * ∑ a ∈ Finset.Icc 1 (N - 1),
          (((a.factorial : ℝ) * ((N - 1 - a).factorial : ℝ)) / (N.factorial : ℝ)) *
            ∑ j ∈ Finset.Icc 1 (N - a), (1 : ℝ) / (2 * (j : ℝ) - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro a ha; rw [Finset.mem_Icc] at ha
        exact ⟨a + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro m hm; rw [Finset.mem_Icc] at hm
        rw [show n - m = N - (m - 1) by omega,
          show N - (m - 1) - 1 = N - 1 - (m - 1) by omega,
          Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hj_ne : 2 * (j : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj.1; linarith
        have hNf_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hj_ne, hNf_ne]
    rw [hbij]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (Finset.sum_le_sum fun a _ ↦ ?_) (rwSumBH_le hN2)
    exact mul_le_mul_of_nonneg_left (sum_inv_two_mul_sub_one_le _) (by positivity)
  linarith

private theorem rwEvenRemMajorant_four_le {n : ℕ} (hn : 4 ≤ n) :
    rwEvenRemMajorant (fun _ ↦ 4) (fun _ ↦ 4) n ≤
      4 * (harmonicReal (n - 2) / (2 * (n : ℝ) - 3)) +
        4 * ((5 / 4 * harmonicReal (n - 2)) / ((n - 2 : ℕ) : ℝ)) +
        4 * ((7 / 6 * harmonicReal (n - 2) + 1) / ((n - 2 : ℕ) : ℝ)) +
        2 * ((harmonicReal (n - 2) + 1) / ((n - 2 : ℕ) : ℝ)) := by
  set N := n - 2
  have hN2 : 2 ≤ N := by omega
  have h2n3_pos : (0 : ℝ) < 2 * (n : ℝ) - 3 := by
    have : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  unfold rwEvenRemMajorant
  have he1 :
      ∑ idx ∈ Finset.Icc 1 N, ((4 : ℝ) * 2) / (4 * (idx : ℝ) * (2 * (n : ℝ) - 3)) =
        2 * (harmonicReal N / (2 * (n : ℝ) - 3)) := by
    have heq : ∀ idx ∈ Finset.Icc 1 N,
        ((4 : ℝ) * 2) / (4 * (idx : ℝ) * (2 * (n : ℝ) - 3)) =
          (2 / (2 * (n : ℝ) - 3)) * (1 / (idx : ℝ)) := by
      intro idx hidx; rw [Finset.mem_Icc] at hidx
      have hidx_ne : (idx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hidx_ne, h2n3_pos.ne']
    rw [Finset.sum_congr rfl heq, ← Finset.mul_sum, harmonicReal]
    ring
  have he2 :
      ∑ m ∈ Finset.Icc 2 N, ∑ idx ∈ Finset.Icc 1 (n - 1 - m),
        (4 : ℝ) * (((m + idx - 2).factorial : ℝ) * ((n - m - 1).factorial : ℝ)) /
          (4 * (idx : ℝ) * (idx.factorial : ℝ) * (N.factorial : ℝ)) ≤
        4 * ((5 / 4 * harmonicReal N) / (N : ℝ)) := by
    have hbij :
        ∑ m ∈ Finset.Icc 2 N, ∑ idx ∈ Finset.Icc 1 (n - 1 - m),
          (4 : ℝ) * (((m + idx - 2).factorial : ℝ) * ((n - m - 1).factorial : ℝ)) /
            (4 * (idx : ℝ) * (idx.factorial : ℝ) * (N.factorial : ℝ)) =
        4 * ∑ a ∈ Finset.Icc 1 (N - 1), ∑ idx ∈ Finset.Icc 1 (N - a),
          (((a + idx - 1).factorial : ℝ) * ((N - a).factorial : ℝ)) /
            (4 * (idx : ℝ) * (idx.factorial : ℝ) * (N.factorial : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro a ha; rw [Finset.mem_Icc] at ha
        exact ⟨a + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro m hm; rw [Finset.mem_Icc] at hm
        rw [show n - 1 - m = N - (m - 1) by omega, Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [show m + idx - 2 = m - 1 + idx - 1 by omega, show n - m - 1 = N - (m - 1) by omega]
        ring
    rw [hbij]
    exact mul_le_mul_of_nonneg_left (rwSumD_le hN2) (by positivity)
  have he3 :
      ∑ m ∈ Finset.Icc 1 N, ∑ idx ∈ Finset.Icc 1 (n - 1 - m),
        (4 : ℝ) * (((m + idx - 2).factorial : ℝ) * ((n - m - 2).factorial : ℝ)) /
          (2 * (2 * (idx : ℝ) - 1) * ((idx - 1).factorial : ℝ) * (N.factorial : ℝ)) ≤
        4 * ((7 / 6 * harmonicReal N + 1) / (N : ℝ)) := by
    have heq : ∀ m ∈ Finset.Icc 1 N,
        ∑ idx ∈ Finset.Icc 1 (n - 1 - m),
          (4 : ℝ) * (((m + idx - 2).factorial : ℝ) * ((n - m - 2).factorial : ℝ)) /
            (2 * (2 * (idx : ℝ) - 1) * ((idx - 1).factorial : ℝ) * (N.factorial : ℝ)) =
        4 * ∑ s ∈ Finset.Icc 0 (N - m),
          (((m + s - 1).factorial : ℝ) * ((N - m).factorial : ℝ)) /
            (2 * (2 * (s : ℝ) + 1) * (s.factorial : ℝ) * (N.factorial : ℝ)) := by
      intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mul_sum]
      refine Finset.sum_bij (fun idx _ ↦ idx - 1) ?_ ?_ ?_ ?_
      · intro idx hidx; rw [Finset.mem_Icc] at hidx ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Icc] at hi₁ hi₂; omega
      · intro s hs; rw [Finset.mem_Icc] at hs
        exact ⟨s + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro idx hidx; rw [Finset.mem_Icc] at hidx
        have hcast : 2 * (idx : ℝ) - 1 = 2 * ((idx - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub hidx.1, Nat.cast_one]; ring
        rw [show m + idx - 2 = m + (idx - 1) - 1 by omega, show n - m - 2 = N - m by omega, hcast]
        ring
    rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (rwSumA_le hN2) (by positivity)
  have he5 :
      ∑ m ∈ Finset.Icc 2 N, ∑ j ∈ Finset.Icc 1 (n - 1 - m),
        ((4 : ℝ) * 4 * (((m - 1).factorial : ℝ) * ((n - m - 2).factorial : ℝ))) /
          (8 * (j : ℝ) * (N.factorial : ℝ)) ≤
        2 * ((harmonicReal N + 1) / (N : ℝ)) := by
    have hbij :
        ∑ m ∈ Finset.Icc 2 N, ∑ j ∈ Finset.Icc 1 (n - 1 - m),
          ((4 : ℝ) * 4 * (((m - 1).factorial : ℝ) * ((n - m - 2).factorial : ℝ))) /
            (8 * (j : ℝ) * (N.factorial : ℝ)) =
        2 * ∑ a ∈ Finset.Icc 1 (N - 1),
          (((a.factorial : ℝ) * ((N - 1 - a).factorial : ℝ)) / (N.factorial : ℝ)) *
            harmonicReal (N - a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro a ha; rw [Finset.mem_Icc] at ha
        exact ⟨a + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro m hm; rw [Finset.mem_Icc] at hm
        rw [show n - 1 - m = N - (m - 1) by omega, show n - m - 2 = N - 1 - (m - 1) by omega,
          harmonicReal, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [hbij]
    exact mul_le_mul_of_nonneg_left (rwSumBH_le hN2) (by positivity)
  linarith

private theorem rwEvenRemMajorant_mono {co₁ co₂ ce₁ ce₂ : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (_hco0 : ∀ r, 0 ≤ co₁ r) (hce0 : ∀ r, 0 ≤ ce₁ r)
    (hco : ∀ r, co₁ r ≤ co₂ r) (hce : ∀ r, ce₁ r ≤ ce₂ r) :
    rwEvenRemMajorant co₁ ce₁ n ≤ rwEvenRemMajorant co₂ ce₂ n := by
  have h2n3 : (0 : ℝ) ≤ 2 * (n : ℝ) - 3 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  unfold rwEvenRemMajorant
  refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_
  · refine Finset.sum_le_sum fun idx hidx ↦ ?_
    rw [Finset.mem_Icc] at hidx
    have : (0 : ℝ) < (idx : ℝ) := Nat.cast_pos.mpr hidx.1
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hce _) (by positivity))
      (by positivity)
  · refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun idx hidx ↦ ?_
    rw [Finset.mem_Icc] at hidx
    have : (0 : ℝ) < (idx : ℝ) := Nat.cast_pos.mpr hidx.1
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hce _) (by positivity)) (by positivity)
  · refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun idx hidx ↦ ?_
    rw [Finset.mem_Icc] at hidx
    have h1 : (1 : ℝ) ≤ (idx : ℝ) := Nat.one_le_cast.mpr hidx.1
    have hden : 0 ≤ 2 * (2 * (idx : ℝ) - 1) * ((idx - 1).factorial : ℝ) *
        ((n - 2).factorial : ℝ) :=
      mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hco _) (by positivity)) hden
  · refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj.1
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hce _) (by positivity))
      (by positivity)
  · refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj.1
    have hmul : ce₁ m * ce₁ (n - m) ≤ ce₂ m * ce₂ (n - m) :=
      mul_le_mul (hce m) (hce (n - m)) (hce0 _) (le_trans (hce0 m) (hce m))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmul (by positivity))
      (by positivity)

/-- Step barrier closure: for every `n ≥ 3`, `rwOddMajorant rwCoCap rwCeCap n ≤ rwCoCap n` and
`1 + rwEvenRemMajorant rwCoCap rwCeCap n ≤ rwCeCap n`. -/
theorem rwMajorants_le_cap {n : ℕ} (hn : 3 ≤ n) :
    rwOddMajorant rwCoCap rwCeCap n ≤ rwCoCap n ∧
      1 + rwEvenRemMajorant rwCoCap rwCeCap n ≤ rwCeCap n := by
  by_cases h22 : n ≤ 22
  · have hmem : n ∈ Finset.Icc 3 22 := Finset.mem_Icc.mpr ⟨hn, h22⟩
    have hstep := rwStepNat_le n hmem
    refine ⟨?_, ?_⟩
    · unfold rwOddMajorant rwCoCap rwCeCap
      suffices h1024 :
          1024 * rwOddMajorant (fun r ↦ (rwCoNat r : ℝ) / 1024)
            (fun r ↦ (rwCeNat r : ℝ) / 1024) n ≤ (rwOddStepNat n : ℝ) by
        unfold rwOddMajorant at h1024
        have hstep_r : (rwOddStepNat n : ℝ) ≤ (rwCoNat n : ℝ) := Nat.cast_le.mpr hstep.1
        linarith
      unfold rwOddMajorant rwOddStepNat
      push_cast
      rw [mul_add, mul_add, mul_add, mul_add, mul_one]
      refine add_le_add (add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_) ?_
      · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
        have hden : 0 < 2 * (2 * s + 1) * s.factorial * (n - 1).factorial :=
          Nat.mul_pos (Nat.mul_pos (by omega) (Nat.factorial_pos _)) (Nat.factorial_pos _)
        refine le_trans (le_of_eq ?_) (div_le_natCeilDiv _ hden)
        push_cast; ring
      · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun idx hidx ↦ ?_
        rw [Finset.mem_Icc] at hidx
        have hden : 0 < 4 * idx * idx.factorial * (n - 1).factorial :=
          Nat.mul_pos (Nat.mul_pos (by omega) (Nat.factorial_pos _)) (Nat.factorial_pos _)
        refine le_trans (le_of_eq ?_) (div_le_natCeilDiv _ hden)
        push_cast; ring
      · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hden : 0 < 2 * (2 * j - 1) * (n - 1) := Nat.mul_pos (by omega) (by omega)
        refine le_trans (le_of_eq ?_) (div_le_natCeilDiv _ hden)
        push_cast
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ 2 * j)]
        push_cast; ring
      · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hden : 0 < 1024 * 4 * (2 * j - 1) * (n - 1).factorial :=
          Nat.mul_pos (by omega) (Nat.factorial_pos _)
        refine le_trans (le_of_eq ?_) (div_le_natCeilDiv _ hden)
        push_cast
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * j)]
        have hj_ne : 2 * (j : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj.1; linarith
        have hf_ne : ((n - 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        push_cast; field_simp [hj_ne, hf_ne]; ring
    · change 1 + rwEvenRemMajorant rwCoCap rwCeCap n ≤ (rwCeNat n : ℝ) / 1024
      suffices h1024 :
          1024 * (1 + rwEvenRemMajorant rwCoCap rwCeCap n) ≤ (rwEvenStepNat n : ℝ) by
        have hstep_r : (rwEvenStepNat n : ℝ) ≤ (rwCeNat n : ℝ) := Nat.cast_le.mpr hstep.2
        linarith
      unfold rwEvenRemMajorant rwEvenStepNat rwCoCap rwCeCap
      push_cast
      simp only [mul_add, mul_one, ← add_assoc]
      refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_) ?_) ?_
      · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun idx hidx ↦ ?_
        rw [Finset.mem_Icc] at hidx
        have hden : 0 < 4 * idx * (2 * n - 3) := Nat.mul_pos (by omega) (by omega)
        refine le_trans (le_of_eq ?_) (div_le_natCeilDiv _ hden)
        push_cast
        rw [Nat.cast_sub (by omega : 3 ≤ 2 * n)]
        push_cast; ring
      · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun idx hidx ↦ ?_
        rw [Finset.mem_Icc] at hidx
        have hden : 0 < 4 * idx * idx.factorial * (n - 2).factorial :=
          Nat.mul_pos (Nat.mul_pos (by omega) (Nat.factorial_pos _)) (Nat.factorial_pos _)
        refine le_trans (le_of_eq ?_) (div_le_natCeilDiv _ hden)
        push_cast; ring
      · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun idx hidx ↦ ?_
        rw [Finset.mem_Icc] at hidx
        have hden : 0 < 2 * (2 * idx - 1) * (idx - 1).factorial * (n - 2).factorial :=
          Nat.mul_pos (Nat.mul_pos (by omega) (Nat.factorial_pos _)) (Nat.factorial_pos _)
        refine le_trans (le_of_eq ?_) (div_le_natCeilDiv _ hden)
        push_cast
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * idx)]
        push_cast; ring
      · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hden : 0 < 4 * j * (2 * n - 3) := Nat.mul_pos (by omega) (by omega)
        refine le_trans (le_of_eq ?_) (div_le_natCeilDiv _ hden)
        push_cast
        rw [Nat.cast_sub (by omega : 3 ≤ 2 * n)]
        push_cast; ring
      · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hden : 0 < 1024 * 8 * j * (n - 2).factorial :=
          Nat.mul_pos (by omega) (Nat.factorial_pos _)
        refine le_trans (le_of_eq ?_) (div_le_natCeilDiv _ hden)
        push_cast; ring
  · have hn23 : 23 ≤ n := by omega
    have hco_eq : rwCoCap n = 4 := by
      unfold rwCoCap; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn23
      rw [add_comm]
      change (4096 : ℝ) / 1024 = 4; norm_num
    have hce_eq : rwCeCap n = 4 := by
      unfold rwCeCap; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn23
      rw [add_comm]
      change (4096 : ℝ) / 1024 = 4; norm_num
    rw [hco_eq, hce_eq]
    have hodd_m : rwOddMajorant rwCoCap rwCeCap n ≤ rwOddMajorant (fun _ ↦ 4) (fun _ ↦ 4) n := by
      unfold rwOddMajorant
      refine add_le_add (add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_) ?_
      · refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (rwCoCap_le_four _) (by positivity)) (by positivity)
      · refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun idx _ ↦ ?_
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (rwCeCap_le_four _) (by positivity)) (by positivity)
      · refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj.1
        have : (23 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn23
        exact div_le_div_of_nonneg_right (rwCoCap_le_four _) (by nlinarith)
      · refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj.1
        have hmul : rwCeCap m * rwCoCap (n - m) ≤ 4 * 4 :=
          mul_le_mul (rwCeCap_le_four _) (rwCoCap_le_four _) (rwCoCap_nonneg _) (by positivity)
        have hden_pos : 0 ≤ 4 * (2 * (j : ℝ) - 1) * (((n - 1).factorial : ℕ) : ℝ) := by
          have : 0 < ((n - 1).factorial : ℝ) := by positivity
          nlinarith
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hmul (by positivity)) hden_pos
    have heven_m := rwEvenRemMajorant_mono (by omega : 2 ≤ n) rwCoCap_nonneg rwCeCap_nonneg
      rwCoCap_le_four rwCeCap_le_four
    refine ⟨le_trans hodd_m ?_, ?_⟩
    · refine le_trans (rwOddMajorant_four_le (by omega)) ?_
      have hH : harmonicReal (n - 1) / ((n - 1 : ℕ) : ℝ) ≤ (37 / 10) / 22 :=
        le_trans (harmonicReal_div_anti (by omega : 1 ≤ 22) (by omega : 22 ≤ n - 1))
          (div_le_div_of_nonneg_right harmonicReal_22_le (by positivity))
      have hinv : 1 / ((n - 1 : ℕ) : ℝ) ≤ 1 / 22 :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show 22 ≤ n - 1 by omega))
      have hrew :
          1 + 4 * ((7 / 6 * harmonicReal (n - 1) + 1) / ((n - 1 : ℕ) : ℝ)) +
            4 * ((5 / 4 * harmonicReal (n - 1)) / ((n - 1 : ℕ) : ℝ)) +
            2 * (harmonicReal (n - 1) / ((n - 1 : ℕ) : ℝ)) +
            4 * ((harmonicReal (n - 1) + 1) / ((n - 1 : ℕ) : ℝ)) =
          1 + (47 / 3) * (harmonicReal (n - 1) / ((n - 1 : ℕ) : ℝ)) +
            8 * (1 / ((n - 1 : ℕ) : ℝ)) := by ring
      rw [hrew]; linarith
    · have he4 := rwEvenRemMajorant_four_le (by omega : 4 ≤ n)
      have hH21 : harmonicReal 21 ≤ 37 / 10 :=
        le_trans (harmonicReal_mono (by omega)) harmonicReal_22_le
      have hH : harmonicReal (n - 2) / ((n - 2 : ℕ) : ℝ) ≤ (37 / 10) / 21 :=
        le_trans (harmonicReal_div_anti (by omega : 1 ≤ 21) (by omega : 21 ≤ n - 2))
          (div_le_div_of_nonneg_right hH21 (by positivity))
      have hH_2n3 : harmonicReal (n - 2) / (2 * (n : ℝ) - 3) ≤ (37 / 10) / 42 := by
        have hle_den : 2 * ((n - 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) - 3 := by
          rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; linarith
        calc
          harmonicReal (n - 2) / (2 * (n : ℝ) - 3)
            ≤ harmonicReal (n - 2) / (2 * ((n - 2 : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_left (harmonicReal_nonneg _)
                (mul_pos zero_lt_two (Nat.cast_pos.mpr (by omega : 0 < n - 2))) hle_den
          _ = (1 / 2) * (harmonicReal (n - 2) / ((n - 2 : ℕ) : ℝ)) := by ring
          _ ≤ (37 / 10) / 42 := by linarith
      have hinv : 1 / ((n - 2 : ℕ) : ℝ) ≤ 1 / 21 :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show 21 ≤ n - 2 by omega))
      have hrew :
          4 * (harmonicReal (n - 2) / (2 * (n : ℝ) - 3)) +
            4 * ((5 / 4 * harmonicReal (n - 2)) / ((n - 2 : ℕ) : ℝ)) +
            4 * ((7 / 6 * harmonicReal (n - 2) + 1) / ((n - 2 : ℕ) : ℝ)) +
            2 * ((harmonicReal (n - 2) + 1) / ((n - 2 : ℕ) : ℝ)) =
          4 * (harmonicReal (n - 2) / (2 * (n : ℝ) - 3)) +
            (35 / 3) * (harmonicReal (n - 2) / ((n - 2 : ℕ) : ℝ)) +
            6 * (1 / ((n - 2 : ℕ) : ℝ)) := by ring
      linarith

/-- Decay `rwEvenRemMajorant (fun _ ↦ 4) (fun _ ↦ 4) n → 0` as `n → ∞`. -/
theorem tendsto_rwEvenRemMajorant_four_zero :
    Tendsto (fun n : ℕ ↦ rwEvenRemMajorant (fun _ ↦ 4) (fun _ ↦ 4) n) atTop (𝓝 0) := by
  have hH_shift : Tendsto (fun n : ℕ ↦ harmonicReal n / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_harmonicReal_div_atTop
  have hinv_shift : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun n ↦ by simp [one_div]
  have hub_shift :
      Tendsto (fun m : ℕ ↦ (47 / 3 : ℝ) * (harmonicReal m / (m : ℝ)) + 6 * (1 / (m : ℝ)))
        atTop (𝓝 0) := by
    simpa using (hH_shift.const_mul (47 / 3 : ℝ)).add (hinv_shift.const_mul 6)
  rw [← tendsto_add_atTop_iff_nat 2]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_shift ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with m hm
    exact (rwEvenRemMajorant_mono (by omega : 2 ≤ m + 2) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)).trans' (by simp [rwEvenRemMajorant])
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have he4 := rwEvenRemMajorant_four_le (by omega : 4 ≤ m + 2)
    simp only [Nat.add_sub_cancel] at he4
    have hden : (m : ℝ) ≤ 2 * ((m + 2 : ℕ) : ℝ) - 3 := by push_cast; linarith
    have hH_le : harmonicReal m / (2 * ((m + 2 : ℕ) : ℝ) - 3) ≤ harmonicReal m / (m : ℝ) :=
      div_le_div_of_nonneg_left (harmonicReal_nonneg m) (by positivity) hden
    have hrew :
        4 * (harmonicReal m / (m : ℝ)) +
          4 * ((5 / 4 * harmonicReal m) / (m : ℝ)) +
          4 * ((7 / 6 * harmonicReal m + 1) / (m : ℝ)) +
          2 * ((harmonicReal m + 1) / (m : ℝ)) =
        (47 / 3 : ℝ) * (harmonicReal m / (m : ℝ)) + 6 * (1 / (m : ℝ)) := by ring
    linarith

theorem tendsto_rwEvenRemMajorant_cap_zero :
    Tendsto (fun n : ℕ ↦ rwEvenRemMajorant rwCoCap rwCeCap n) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_rwEvenRemMajorant_four_zero ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact rwEvenRemMajorant_mono hn (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      rwCoCap_nonneg rwCeCap_nonneg |>.trans' (by simp [rwEvenRemMajorant])
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact rwEvenRemMajorant_mono hn rwCoCap_nonneg rwCeCap_nonneg rwCoCap_le_four rwCeCap_le_four

end Papers.arxiv_2509_14763
