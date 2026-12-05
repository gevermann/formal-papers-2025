module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Gehnen, Kübra Güven, Moritz
   Stocker, "Stealing From the Dragon's Hoard: Online Unbounded Knapsack With Removal",
   arXiv:2509.19914, https://arxiv.org/abs/2509.19914, DOI:
   https://doi.org/10.4230/LIPICS.STACS.2026.43. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Sylvester's Sequence and the Harmonic Series Constant `S_∞`

Formalization of Sylvester's sequence `a_n`, partial sums `S_N`, approximations `T_N`, infinite
series `S_∞`, and Lemmas 5 and 6 from Gehnen, Güven, and Stocker (`arXiv:2509.19914`, `main.tex`
Section 3, lines 431–491 and 510).

## Main definitions

* `Papers.arxiv_2509_19914.sylvester`: Sylvester's sequence `a_1 = 2`,
  `a_n = 1 + ∏_{i=1}^{n-1} a_i` (`eq:defsylvester`, `main.tex:432-434`).
* `Papers.arxiv_2509_19914.sylvesterPartialSum`: partial sums `S_N = ∑_{n=1}^N (a_n - 1)⁻¹`.
* `Papers.arxiv_2509_19914.sylvesterApprox`: approximations `T_N = a_N / (a_N - 1)² + S_{N-1}`.
* `Papers.arxiv_2509_19914.sylvesterSeries`: the infinite constant `S_∞ = ∑_{n=1}^∞ (a_n - 1)⁻¹`.

## Main results

* `Papers.arxiv_2509_19914.sylvester_succ` and `inv_sylvester_sub_one_eq`: Lemma 5
  (`lemma:sylvester`, `main.tex:437-445`).
* `Papers.arxiv_2509_19914.sylvesterApprox_prop_one` and `sylvesterApprox_prop_two`: Lemma 6
  (`lemma:properties`, `main.tex:456-491`).
* `Papers.arxiv_2509_19914.tendsto_sylvesterPartialSum`, `tendsto_sylvesterApprox`:
  convergence `S_N → S_∞` and `T_N → S_∞`.
* `Papers.arxiv_2509_19914.sylvesterSeries_lt`: the numerical upper bound `S_∞ < 1.69104`.
-/

public section

namespace Papers.arxiv_2509_19914

open Filter Topology

/-! ### Sylvester's sequence (`eq:defsylvester`, `lemma:sylvester`) -/

/-- Sylvester's sequence (1-indexed, OEIS A000058): `a_1 = 2` and `a_n = 1 + ∏_{i=1}^{n-1} a_i`
for `n ≥ 2` (`eq:defsylvester`, `main.tex:432-434`). Returns `0` at index `0`. -/
def sylvester (n : ℕ) : ℕ :=
  if n = 0 then 0
  else 1 + ∏ i ∈ (Finset.Ico 1 n).attach, sylvester i.1
termination_by n
decreasing_by
  exact (Finset.mem_Ico.mp i.2).2

@[simp]
theorem sylvester_zero : sylvester 0 = 0 := by
  rw [sylvester]
  simp

/-- Defining product recurrence `a_n = 1 + ∏_{i=1}^{n-1} a_i` for `n ≥ 1`. -/
theorem sylvester_eq_one_add_prod {n : ℕ} (hn : 1 ≤ n) :
    sylvester n = 1 + ∏ i ∈ Finset.Ico 1 n, sylvester i := by
  conv_lhs => rw [sylvester]
  have hn0 : n ≠ 0 := by omega
  simp only [hn0, ↓reduceIte]
  rw [Finset.prod_attach (Finset.Ico 1 n) sylvester]

@[simp]
theorem sylvester_one : sylvester 1 = 2 := by
  rw [sylvester_eq_one_add_prod le_rfl]
  simp

/-- **Lemma 5(i)** (`lemmitem:sylvproduct`, `main.tex:441`): for any `n ≥ 1`,
`a_{n+1} = a_n · (a_n - 1) + 1`. -/
theorem sylvester_succ {n : ℕ} (hn : 1 ≤ n) :
    sylvester (n + 1) = sylvester n * (sylvester n - 1) + 1 := by
  have h1 := sylvester_eq_one_add_prod hn
  have h2 := sylvester_eq_one_add_prod (show 1 ≤ n + 1 by omega)
  rw [Finset.prod_Ico_succ_top hn] at h2
  have hsub : sylvester n - 1 = ∏ i ∈ Finset.Ico 1 n, sylvester i := by omega
  rw [h2, ← hsub, mul_comm, add_comm]

theorem sylvester_two : sylvester 2 = 3 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, sylvester_succ le_rfl, sylvester_one]

theorem sylvester_three : sylvester 3 = 7 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, sylvester_succ (by omega), sylvester_two]

theorem sylvester_four : sylvester 4 = 43 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, sylvester_succ (by omega), sylvester_three]

theorem sylvester_five : sylvester 5 = 1807 := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, sylvester_succ (by omega), sylvester_four]

theorem sylvester_six : sylvester 6 = 3263443 := by
  rw [show (6 : ℕ) = 5 + 1 from rfl, sylvester_succ (by omega), sylvester_five]

theorem sylvester_ge_two {n : ℕ} (hn : 1 ≤ n) : 2 ≤ sylvester n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hk : 2 ≤ sylvester (k + 1) := ih (by omega)
      have hsub : 1 ≤ sylvester (k + 1) - 1 := by omega
      rw [sylvester_succ (by omega)]
      nlinarith

theorem sylvester_pos {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < sylvester n := by
  have h : (2 : ℝ) ≤ sylvester n := by exact_mod_cast sylvester_ge_two hn
  linarith

theorem sylvester_sub_one_pos {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < (sylvester n : ℝ) - 1 := by
  have h : (2 : ℝ) ≤ sylvester n := by exact_mod_cast sylvester_ge_two hn
  linarith

theorem sylvester_succ_sub_one_cast {n : ℕ} (hn : 1 ≤ n) :
    (sylvester (n + 1) : ℝ) - 1 = (sylvester n : ℝ) * ((sylvester n : ℝ) - 1) := by
  have hge := sylvester_ge_two hn
  have hsucc := sylvester_succ hn
  have hcast : (sylvester (n + 1) : ℝ) =
      (sylvester n : ℝ) * ((sylvester n - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast hsucc
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hcast
  linarith

/-- **Lemma 5(ii)** (`lemmitem:sylvremainder`, `main.tex:442`): for any `n ≥ 1`,
`1 / (a_n - 1) = 1 - ∑_{j=1}^{n-1} 1 / a_j`. -/
theorem inv_sylvester_sub_one_eq {n : ℕ} (hn : 1 ≤ n) :
    ((sylvester n : ℝ) - 1)⁻¹ = 1 - ∑ j ∈ Finset.Ico 1 n, (sylvester j : ℝ)⁻¹ := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp
      norm_num
    | succ k =>
      have hk : 1 ≤ k + 1 := by omega
      rw [Finset.sum_Ico_succ_top hk, ← sub_sub, ← ih hk, sylvester_succ_sub_one_cast hk]
      have hpos := sylvester_pos hk
      have hsub := sylvester_sub_one_pos hk
      field_simp [hpos.ne', hsub.ne']
      ring

theorem mul_two_pow_le_sylvester_sub_one {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (sylvester m - 1) * 2 ^ k ≤ sylvester (m + k) - 1 := by
  induction k with
  | zero => simp
  | succ j ih =>
    have hmj : 1 ≤ m + j := by omega
    have hge : 2 ≤ sylvester (m + j) := sylvester_ge_two hmj
    have hsucc : sylvester (m + (j + 1)) - 1 = sylvester (m + j) * (sylvester (m + j) - 1) := by
      rw [← Nat.add_assoc, sylvester_succ hmj]
      omega
    rw [hsucc, pow_succ, ← mul_assoc]
    calc (sylvester m - 1) * 2 ^ j * 2
        ≤ (sylvester (m + j) - 1) * 2 := Nat.mul_le_mul_right 2 ih
      _ = 2 * (sylvester (m + j) - 1) := mul_comm _ _
      _ ≤ sylvester (m + j) * (sylvester (m + j) - 1) := Nat.mul_le_mul_right _ hge

theorem two_pow_le_sylvester_sub_one (n : ℕ) : 2 ^ n ≤ sylvester (n + 1) - 1 := by
  have h := mul_two_pow_le_sylvester_sub_one (m := 1) le_rfl n
  simpa [Nat.add_comm] using h

/-! ### Partial sums `S_N`, approximations `T_N`, and infinite constant `S_∞` -/

/-- Partial sum `S_N = ∑_{n=1}^N (a_n - 1)⁻¹`, with `S_0 = 0` (`main.tex:449`). -/
noncomputable def sylvesterPartialSum (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ((sylvester n : ℝ) - 1)⁻¹

/-- Approximation `T_N = a_N / (a_N - 1)² + S_{N-1}` for `N ≥ 1` (`main.tex:450`). -/
noncomputable def sylvesterApprox (N : ℕ) : ℝ :=
  (sylvester N : ℝ) / ((sylvester N : ℝ) - 1) ^ 2 + sylvesterPartialSum (N - 1)

/-- The infinite Sylvester reciprocal constant `S_∞ = ∑_{n=1}^∞ (a_n - 1)⁻¹` (`main.tex:454`). -/
noncomputable def sylvesterSeries : ℝ :=
  ∑' n : ℕ, ((sylvester (n + 1) : ℝ) - 1)⁻¹

@[simp]
theorem sylvesterPartialSum_zero : sylvesterPartialSum 0 = 0 := by
  simp [sylvesterPartialSum]

theorem sylvesterPartialSum_succ (N : ℕ) :
    sylvesterPartialSum (N + 1) =
      sylvesterPartialSum N + ((sylvester (N + 1) : ℝ) - 1)⁻¹ := by
  unfold sylvesterPartialSum
  have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm]

theorem sylvesterPartialSum_eq_sum_range (N : ℕ) :
    sylvesterPartialSum N = ∑ k ∈ Finset.range N, ((sylvester (k + 1) : ℝ) - 1)⁻¹ := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sylvesterPartialSum_succ, ih, Finset.sum_range_succ]

theorem sylvesterPartialSum_nonneg (N : ℕ) : 0 ≤ sylvesterPartialSum N := by
  rw [sylvesterPartialSum_eq_sum_range]
  exact Finset.sum_nonneg fun k _ => inv_nonneg.mpr (sylvester_sub_one_pos (by omega)).le

theorem sylvesterPartialSum_one : sylvesterPartialSum 1 = 1 := by
  rw [sylvesterPartialSum_succ, sylvesterPartialSum_zero]
  norm_num

theorem sylvesterPartialSum_mono {m n : ℕ} (h : m ≤ n) :
    sylvesterPartialSum m ≤ sylvesterPartialSum n := by
  rw [sylvesterPartialSum_eq_sum_range, sylvesterPartialSum_eq_sum_range]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    fun k _ _ => inv_nonneg.mpr (sylvester_sub_one_pos (by omega)).le

theorem one_le_sylvesterPartialSum {N : ℕ} (hN : 1 ≤ N) : 1 ≤ sylvesterPartialSum N := by
  rw [← sylvesterPartialSum_one]
  exact sylvesterPartialSum_mono hN

theorem sylvesterApprox_pos {N : ℕ} (hN : 1 ≤ N) : 0 < sylvesterApprox N := by
  unfold sylvesterApprox
  have hpos := sylvester_pos hN
  have hsub := sylvester_sub_one_pos hN
  have hS := sylvesterPartialSum_nonneg (N - 1)
  have hfrac : 0 < (sylvester N : ℝ) / ((sylvester N : ℝ) - 1) ^ 2 := by positivity
  linarith

theorem summable_inv_sylvester_sub_one :
    Summable (fun n : ℕ => ((sylvester (n + 1) : ℝ) - 1)⁻¹) := by
  refine Summable.of_nonneg_of_le
    (fun n => inv_nonneg.mpr (sylvester_sub_one_pos (by omega)).le)
    (fun n => ?_)
    summable_geometric_two
  have hge : (2 : ℝ) ^ n ≤ (sylvester (n + 1) : ℝ) - 1 := by
    have hnat := two_pow_le_sylvester_sub_one n
    have h1 : 1 ≤ sylvester (n + 1) := le_trans (by omega) (sylvester_ge_two (by omega))
    have hcast : ((2 ^ n : ℕ) : ℝ) ≤ ((sylvester (n + 1) - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    rwa [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub h1, Nat.cast_one] at hcast
  rw [one_div, inv_pow]
  exact inv_anti₀ (by positivity) hge

/-- `S_N → S_∞` as `N → ∞` (`main.tex:454`). -/
theorem tendsto_sylvesterPartialSum :
    Tendsto sylvesterPartialSum atTop (𝓝 sylvesterSeries) := by
  have hhas : HasSum (fun n : ℕ => ((sylvester (n + 1) : ℝ) - 1)⁻¹) sylvesterSeries :=
    summable_inv_sylvester_sub_one.hasSum
  have heq : sylvesterPartialSum =
      fun n => ∑ k ∈ Finset.range n, ((sylvester (k + 1) : ℝ) - 1)⁻¹ :=
    funext sylvesterPartialSum_eq_sum_range
  rw [heq]
  exact hhas.tendsto_sum_nat

theorem tendsto_sylvester_tail_term :
    Tendsto (fun N : ℕ => (sylvester N : ℝ) / ((sylvester N : ℝ) - 1) ^ 2) atTop (𝓝 0) := by
  have hgeo : Tendsto (fun N : ℕ => 4 * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeo ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hpos := sylvester_pos hN
    have hsub := sylvester_sub_one_pos hN
    positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hpos := sylvester_pos hN
    have hsub := sylvester_sub_one_pos hN
    have hge2 : (2 : ℝ) ≤ sylvester N := by exact_mod_cast sylvester_ge_two hN
    have hnum : (sylvester N : ℝ) ≤ 2 * ((sylvester N : ℝ) - 1) := by linarith
    have hstep1 : (sylvester N : ℝ) / ((sylvester N : ℝ) - 1) ^ 2 ≤
        2 / ((sylvester N : ℝ) - 1) := by
      rw [div_le_div_iff₀ (by positivity) hsub]
      nlinarith
    have hpow : (2 : ℝ) ^ (N - 1) ≤ (sylvester N : ℝ) - 1 := by
      have hnat := two_pow_le_sylvester_sub_one (N - 1)
      have hN1 : N - 1 + 1 = N := by omega
      rw [hN1] at hnat
      have h1 : 1 ≤ sylvester N := le_trans (by omega) (sylvester_ge_two hN)
      have hcast : ((2 ^ (N - 1) : ℕ) : ℝ) ≤ ((sylvester N - 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      rwa [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub h1, Nat.cast_one] at hcast
    have hstep2 : 2 / ((sylvester N : ℝ) - 1) ≤ 2 / (2 : ℝ) ^ (N - 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
    have hstep3 : 2 / (2 : ℝ) ^ (N - 1) = 4 * (1 / 2 : ℝ) ^ N := by
      have hN1 : N = (N - 1) + 1 := by omega
      conv_rhs => rw [hN1, pow_succ]
      rw [one_div, inv_pow]
      ring
    exact hstep1.trans (hstep2.trans hstep3.le)

/-- `T_N → S_∞` as `N → ∞` (`main.tex:454`). -/
theorem tendsto_sylvesterApprox :
    Tendsto sylvesterApprox atTop (𝓝 sylvesterSeries) := by
  have hS : Tendsto (fun N : ℕ => sylvesterPartialSum (N - 1)) atTop (𝓝 sylvesterSeries) :=
    tendsto_sylvesterPartialSum.comp (tendsto_sub_atTop_nat 1)
  have heq : sylvesterApprox =
      fun N => (sylvester N : ℝ) / ((sylvester N : ℝ) - 1) ^ 2 + sylvesterPartialSum (N - 1) :=
    rfl
  rw [heq]
  simpa only [zero_add] using tendsto_sylvester_tail_term.add hS

theorem sylvesterPartialSum_le_sylvesterSeries (N : ℕ) :
    sylvesterPartialSum N ≤ sylvesterSeries := by
  rw [sylvesterPartialSum_eq_sum_range, sylvesterSeries]
  exact summable_inv_sylvester_sub_one.sum_le_tsum (Finset.range N)
    fun n _ => inv_nonneg.mpr (sylvester_sub_one_pos (by omega)).le

theorem one_le_sylvesterSeries : 1 ≤ sylvesterSeries := by
  rw [← sylvesterPartialSum_one]
  exact sylvesterPartialSum_le_sylvesterSeries 1

theorem sylvesterSeries_pos : 0 < sylvesterSeries :=
  lt_of_lt_of_le zero_lt_one one_le_sylvesterSeries

/-! ### Lemma 6 (`lemma:properties`, `main.tex:456-491`) -/

/-- **Lemma 6(i)** (`lemma:TNone`, `main.tex:460`): for any `N ≥ 1`,
`((a_N - 1)² / a_N) · (1 - S_{N-1} / T_N) = T_N⁻¹`. -/
theorem sylvesterApprox_prop_one {N : ℕ} (hN : 1 ≤ N) :
    ((sylvester N : ℝ) - 1) ^ 2 / (sylvester N : ℝ) *
      (1 - sylvesterPartialSum (N - 1) / sylvesterApprox N) = (sylvesterApprox N)⁻¹ := by
  have hT : sylvesterApprox N ≠ 0 := (sylvesterApprox_pos hN).ne'
  have ha : (sylvester N : ℝ) ≠ 0 := (sylvester_pos hN).ne'
  have hsub : (sylvester N : ℝ) - 1 ≠ 0 := (sylvester_sub_one_pos hN).ne'
  have hdiff : sylvesterApprox N - sylvesterPartialSum (N - 1) =
      (sylvester N : ℝ) / ((sylvester N : ℝ) - 1) ^ 2 := by
    unfold sylvesterApprox
    ring
  have h1 : 1 - sylvesterPartialSum (N - 1) / sylvesterApprox N =
      (sylvester N : ℝ) / ((sylvester N : ℝ) - 1) ^ 2 * (sylvesterApprox N)⁻¹ := by
    field_simp [hT, hsub]
    have hmul : sylvesterApprox N - sylvesterPartialSum (N - 1) =
        (sylvester N : ℝ) / ((sylvester N : ℝ) - 1) ^ 2 := hdiff
    have := congrArg (· * ((sylvester N : ℝ) - 1) ^ 2) hmul
    field_simp [hsub] at this
    linarith
  rw [h1]
  field_simp [hT, ha, hsub]

/-- **Lemma 6(ii)** (`lemma:TNtwo`, `main.tex:461`): for any `N ≥ 1` and `1 ≤ k ≤ N`,
`(a_k · (a_k - 1) / (a_k + 1)) · (1 - S_{k-1} / T_N) > T_N⁻¹`. -/
theorem sylvesterApprox_prop_two {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    (sylvesterApprox N)⁻¹ <
      (sylvester k : ℝ) * ((sylvester k : ℝ) - 1) / ((sylvester k : ℝ) + 1) *
        (1 - sylvesterPartialSum (k - 1) / sylvesterApprox N) := by
  have hN : 1 ≤ N := le_trans hk hkN
  have hTpos : 0 < sylvesterApprox N := sylvesterApprox_pos hN
  -- Downward induction on `d = N - k`.
  obtain ⟨d, hd⟩ : ∃ d : ℕ, k + d = N := ⟨N - k, by omega⟩
  induction d generalizing k with
  | zero =>
    have hk_eq : k = N := by omega
    rw [hk_eq]
    have ha := sylvester_pos hN
    have hsub := sylvester_sub_one_pos hN
    have hfactor : 0 < 1 - sylvesterPartialSum (N - 1) / sylvesterApprox N := by
      have hdiff : sylvesterApprox N - sylvesterPartialSum (N - 1) =
          (sylvester N : ℝ) / ((sylvester N : ℝ) - 1) ^ 2 := by
        unfold sylvesterApprox
        ring
      have hpos_diff : 0 < sylvesterApprox N - sylvesterPartialSum (N - 1) := by
        rw [hdiff]; positivity
      rw [sub_pos, div_lt_one hTpos]
      linarith
    have hcoeff : ((sylvester N : ℝ) - 1) ^ 2 / (sylvester N : ℝ) <
        (sylvester N : ℝ) * ((sylvester N : ℝ) - 1) / ((sylvester N : ℝ) + 1) := by
      rw [div_lt_div_iff₀ ha (by positivity)]
      nlinarith
    calc (sylvesterApprox N)⁻¹
        = ((sylvester N : ℝ) - 1) ^ 2 / (sylvester N : ℝ) *
            (1 - sylvesterPartialSum (N - 1) / sylvesterApprox N) :=
          (sylvesterApprox_prop_one hN).symm
      _ < (sylvester N : ℝ) * ((sylvester N : ℝ) - 1) / ((sylvester N : ℝ) + 1) *
            (1 - sylvesterPartialSum (N - 1) / sylvesterApprox N) :=
          mul_lt_mul_of_pos_right hcoeff hfactor
  | succ m ih =>
    have ih' := ih (k := k + 1) (by omega) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at ih'
    have hak_pos : (0 : ℝ) < sylvester k := sylvester_pos hk
    have hak_sub : (0 : ℝ) < (sylvester k : ℝ) - 1 := sylvester_sub_one_pos hk
    have hak_add : (0 : ℝ) < (sylvester k : ℝ) + 1 := by positivity
    have hak1_pos : (0 : ℝ) < sylvester (k + 1) := sylvester_pos (by omega)
    have hak1_sub : (0 : ℝ) < (sylvester (k + 1) : ℝ) - 1 := sylvester_sub_one_pos (by omega)
    have hak1_add : (0 : ℝ) < (sylvester (k + 1) : ℝ) + 1 := by positivity
    have hS : sylvesterPartialSum k =
        sylvesterPartialSum (k - 1) + ((sylvester k : ℝ) - 1)⁻¹ := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, sylvesterPartialSum_succ]
      rw [← hk1]
    have hih_rearr : ((sylvester (k + 1) : ℝ) + 1) /
        ((sylvester (k + 1) : ℝ) * ((sylvester (k + 1) : ℝ) - 1)) * (sylvesterApprox N)⁻¹ <
        1 - sylvesterPartialSum k / sylvesterApprox N := by
      have hc : 0 < (sylvester (k + 1) : ℝ) * ((sylvester (k + 1) : ℝ) - 1) /
          ((sylvester (k + 1) : ℝ) + 1) := by positivity
      have hmul := mul_lt_mul_of_pos_left ih'
        (show 0 < ((sylvester (k + 1) : ℝ) + 1) /
          ((sylvester (k + 1) : ℝ) * ((sylvester (k + 1) : ℝ) - 1)) by positivity)
      have hcancel : ((sylvester (k + 1) : ℝ) + 1) /
          ((sylvester (k + 1) : ℝ) * ((sylvester (k + 1) : ℝ) - 1)) *
          ((sylvester (k + 1) : ℝ) * ((sylvester (k + 1) : ℝ) - 1) /
            ((sylvester (k + 1) : ℝ) + 1)) = 1 := by
        field_simp [hak1_pos.ne', hak1_sub.ne', hak1_add.ne']
      rw [← mul_assoc, hcancel, one_mul] at hmul
      exact hmul
    have hrewrite : (sylvester k : ℝ) * ((sylvester k : ℝ) - 1) / ((sylvester k : ℝ) + 1) *
          (1 - sylvesterPartialSum (k - 1) / sylvesterApprox N) - (sylvesterApprox N)⁻¹ =
        (sylvester k : ℝ) * ((sylvester k : ℝ) - 1) / ((sylvester k : ℝ) + 1) *
          (1 - sylvesterPartialSum k / sylvesterApprox N) -
          1 / ((sylvester k : ℝ) + 1) * (sylvesterApprox N)⁻¹ := by
      rw [hS]
      field_simp [hTpos.ne', hak_pos.ne', hak_sub.ne', hak_add.ne']
      ring
    have hstep : (sylvester k : ℝ) * ((sylvester k : ℝ) - 1) / ((sylvester k : ℝ) + 1) *
          (((sylvester (k + 1) : ℝ) + 1) /
            ((sylvester (k + 1) : ℝ) * ((sylvester (k + 1) : ℝ) - 1)) * (sylvesterApprox N)⁻¹) -
          1 / ((sylvester k : ℝ) + 1) * (sylvesterApprox N)⁻¹ =
        (sylvesterApprox N)⁻¹ / (((sylvester k : ℝ) + 1) * (sylvester (k + 1) : ℝ)) := by
      rw [sylvester_succ_sub_one_cast hk]
      field_simp [hTpos.ne', hak_pos.ne', hak_sub.ne', hak_add.ne', hak1_pos.ne']
      ring
    have hstrict : (sylvesterApprox N)⁻¹ /
          (((sylvester k : ℝ) + 1) * (sylvester (k + 1) : ℝ)) <
        (sylvester k : ℝ) * ((sylvester k : ℝ) - 1) / ((sylvester k : ℝ) + 1) *
          (1 - sylvesterPartialSum (k - 1) / sylvesterApprox N) - (sylvesterApprox N)⁻¹ := by
      rw [hrewrite, ← hstep]
      have hc : 0 < (sylvester k : ℝ) * ((sylvester k : ℝ) - 1) / ((sylvester k : ℝ) + 1) := by
        positivity
      linarith [mul_lt_mul_of_pos_left hih_rearr hc]
    have hpos_rhs : 0 < (sylvesterApprox N)⁻¹ /
        (((sylvester k : ℝ) + 1) * (sylvester (k + 1) : ℝ)) := by
      positivity
    linarith

/-! ### Numerical bounds on `S_∞` (`main.tex:510`) -/

/-- Exact rational value of the 5th partial sum `S_5 = 509 / 301`. -/
theorem sylvesterPartialSum_five : sylvesterPartialSum 5 = 509 / 301 := by
  rw [sylvesterPartialSum_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [Nat.reduceAdd, zero_add, sylvester_one, sylvester_two, sylvester_three,
    sylvester_four, sylvester_five]
  norm_num

/-- Tail bound `S_∞ ≤ S_5 + 2 / (a_6 - 1)`. -/
theorem sylvesterSeries_le_five_add_tail :
    sylvesterSeries ≤ sylvesterPartialSum 5 + 2 / ((sylvester 6 : ℝ) - 1) := by
  have hsplit := summable_inv_sylvester_sub_one.sum_add_tsum_nat_add 5
  rw [← sylvesterPartialSum_eq_sum_range 5, ← sylvesterSeries] at hsplit
  have htail_sum : Summable (fun k : ℕ => ((sylvester (k + 5 + 1) : ℝ) - 1)⁻¹) :=
    (summable_nat_add_iff 5).mpr summable_inv_sylvester_sub_one
  have hgeo : Summable (fun k : ℕ => ((sylvester 6 : ℝ) - 1)⁻¹ * (1 / 2 : ℝ) ^ k) :=
    summable_geometric_two.mul_left _
  have htail_le : (∑' k : ℕ, ((sylvester (k + 5 + 1) : ℝ) - 1)⁻¹) ≤
      ∑' k : ℕ, ((sylvester 6 : ℝ) - 1)⁻¹ * (1 / 2 : ℝ) ^ k := by
    refine htail_sum.tsum_le_tsum (fun k => ?_) hgeo
    have hnat := mul_two_pow_le_sylvester_sub_one (m := 6) (by omega) k
    have hidx : 6 + k = k + 5 + 1 := by omega
    rw [hidx] at hnat
    have h1 : 1 ≤ sylvester 6 := le_trans (by omega) (sylvester_ge_two (by omega))
    have h2 : 1 ≤ sylvester (k + 5 + 1) := le_trans (by omega) (sylvester_ge_two (by omega))
    have hcast : (((sylvester 6 - 1) * 2 ^ k : ℕ) : ℝ) ≤
        ((sylvester (k + 5 + 1) - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub h1, Nat.cast_sub h2,
      Nat.cast_one] at hcast
    have hpos6 : (0 : ℝ) < (sylvester 6 : ℝ) - 1 := sylvester_sub_one_pos (by omega)
    have hinv := inv_anti₀ (by positivity) hcast
    rw [mul_inv] at hinv
    rw [one_div, inv_pow]
    exact hinv
  have hgeo_val : (∑' k : ℕ, ((sylvester 6 : ℝ) - 1)⁻¹ * (1 / 2 : ℝ) ^ k) =
      2 / ((sylvester 6 : ℝ) - 1) := by
    rw [tsum_mul_left, tsum_geometric_two]
    ring
  linarith

/-- Numerical upper bound `S_∞ < 1.69104` from Theorem 2 (`thm:genupper`, `main.tex:510`). -/
theorem sylvesterSeries_lt : sylvesterSeries < 1.69104 := by
  have h := sylvesterSeries_le_five_add_tail
  rw [sylvesterPartialSum_five, sylvester_six] at h
  norm_num at h ⊢
  linarith

/-- Complementary numerical lower bound `1.69102 < S_∞`. -/
theorem sylvesterSeries_gt : (1.69102 : ℝ) < sylvesterSeries := by
  have h := sylvesterPartialSum_le_sylvesterSeries 5
  rw [sylvesterPartialSum_five] at h
  norm_num at h ⊢
  linarith

end Papers.arxiv_2509_19914
