module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Xin Lyu, Weiqiang
   Yuan, "Cell-Probe Lower Bounds via Semi-Random CSP Refutation: Simplified and the
   Odd-Locality Case", arXiv:2507.22265, https://arxiv.org/abs/2507.22265. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22265.Defs
public import Papers.arxiv_2507_22265.KikuchiEven
public import Papers.arxiv_2507_22265.KikuchiOdd
public import Papers.arxiv_2507_22265.SuperVarRefute
public import Papers.arxiv_2507_22265.XORReduction

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Certification Theorem and Cell-Probe Data Structure Lower Bounds

Formalizes:
- **Theorem 1 (`thm: main odd arity`, `main.tex:94-104`)** and sharp boundary counterexamples
  showing `2 ≤ t` and an upper bound on `k` (or `max 1 (n log n / k)`) are necessary.
- **Theorem 2 (`thm: data structure lb`, `main.tex:149-154`)**: static adaptive cell-probe space
  lower bound `S ≥ m ^ (2 / t) * k ^ (1 - 2 / t) / (2 ^ (O(w)) * log m)` for all `t ≥ 2`.
- **Limited-independence data structure lower bound (`main.tex:655`)** via Theorem 8.
-/

public section

namespace Papers.arxiv_2507_22265

open Finset Cslib Cslib.BitString Cslib.Probability.PMF
open scoped BigOperators

/-! ### Theorem 1 (`thm: main odd arity`, `main.tex:94-104`) and Sharp Boundary Counterexamples -/

/-- Universal constant `c_remote = 2 ^ 400` in Theorem 1 (`main.tex:94-98`). -/
noncomputable def cRemote : ℝ := (2 : ℝ) ^ (400 : ℕ)

/-- Explicit value of `cRemote`. -/
theorem cRemote_eq : cRemote = (2 : ℝ) ^ (400 : ℕ) := by rfl

/-- Universal bias constant `c_main_bias = exp (-2010)` in Theorems 1 and 2 (`main.tex:95`). -/
noncomputable def cMainBias : ℝ := Real.exp (-2010)

/-- Explicit value of `cMainBias`. -/
theorem cMainBias_eq : cMainBias = Real.exp (-2010) := by rfl

/-- **Theorem 1 (`thm: main odd arity`, `main.tex:94-104`)** under `k`-wise `η`-bias:
for any `t ≥ 2`, `w ≥ 1`, `n ≥ 2`, `m ≥ 1`, alphabet `Σ` of size `2 ^ w`, `0 < ε ≤ 1`,
`k ≥ 4 * t * log (8 * n * 2 ^ w)`, `0 ≤ η ≤ (cMainBias * 2 ^ (-2 * t * w) * ε) ^ k`,
any `k`-wise `η`-biased distribution `D`, and any `t`-query adaptive decision-tree circuit
`C : Σ^n → {0,1}^m` with
`m ≥ cRemote ^ (t * w) * n * log n * (max 1 (n * log n / k)) ^ (t / 2 - 1) / ε ^ 4`,
there is a deterministic Kikuchi trace-power certificate certifying
`∀ x, 1 / 2 - ε ≤ relHammingDist (C.eval x) b` with probability at least `1 - 1 / n ^ 50`. -/
theorem thm_main_odd_arity {k t w n m : ℕ} {α : Type*} [Fintype α]
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hw : 1 ≤ w) (hm : 0 < m) (hα : Fintype.card α = 2 ^ w)
    (hk_lo : 4 * (t : ℝ) * Real.log (8 * (n : ℝ) * (2 : ℝ) ^ w) ≤ k)
    {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 ≤ η)
    (hη_le : η ≤ (cMainBias * (2 : ℝ) ^ (-(2 * ((t * w : ℕ) : ℤ))) * ε) ^ k)
    {D : PMF (Fin m → Bool)} (hD : IsKWiseSmallBias k η D)
    (C : AdaptiveDTCircuit t n m α)
    (hm_ge : cRemote ^ (t * w) * (n : ℝ) * Real.log n *
      (max 1 ((n : ℝ) * Real.log n / k)) ^ ((t : ℝ) / 2 - 1) / ε ^ 4 ≤ m) :
    ∃ cert : (Fin m → Bool) → Prop,
      (∀ b, cert b → ∀ x : Fin n → α, 1 / 2 - ε ≤ relHammingDist (C.eval x) b) ∧
      1 - 1 / (n : ℝ) ^ 50 ≤ (D.toOuterMeasure {b | cert b}).toReal := by
  classical
  let t' := min t n
  let N := 8 * n * 2 ^ w
  have ht'2 : 2 ≤ t' := le_min ht hn
  have ht'_le_t : t' ≤ t := min_le_left t n
  have ht'_le_n : t' ≤ n := min_le_right t n
  have h2w_ge2 : 2 ≤ 2 ^ w := le_self_pow₀ (by norm_num) (by omega)
  have hN_ge32 : 32 ≤ N := by dsimp only [N]; nlinarith
  have hN_cast : (N : ℝ) = 8 * (n : ℝ) * (2 : ℝ) ^ w := by dsimp only [N]; push_cast; ring
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log n :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hlogN_ge2 : (2 : ℝ) ≤ Real.log N := by
    have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 16 ≤ N by omega)
    have h4 : (2 : ℝ) ≤ Real.log 16 := by
      have h16eq : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [h16eq, Real.log_pow]
      push_cast
      linarith only [hlog2]
    exact h4.trans (Real.log_le_log (by norm_num) h16)
  have hlogN_pos : 0 < Real.log N := by linarith only [hlogN_ge2]
  have hk_ge16 : (16 : ℝ) ≤ (k : ℝ) := by
    rw [← hN_cast] at hk_lo
    have ht2R : (2 : ℝ) ≤ t := by exact_mod_cast ht
    nlinarith only [hk_lo, ht2R, hlogN_ge2]
  -- Choose Kikuchi level `r = min ⌊k / (4 * log N)⌋₊ (N / 8)`
  let r := min ⌊(k : ℝ) / (4 * Real.log N)⌋₊ (N / 8)
  have h8rN : 8 * r ≤ N := by
    have h1 : r ≤ N / 8 := min_le_right _ _
    omega
  have ht'_le_r : t' ≤ r := by
    refine le_min ?_ ?_
    · rw [Nat.le_floor_iff (by positivity)]
      rw [le_div_iff₀ (by positivity)]
      rw [← hN_cast] at hk_lo
      have h1 : (t' : ℝ) ≤ t := by exact_mod_cast ht'_le_t
      nlinarith only [hk_lo, h1, hlogN_pos]
    · have : 8 * t' ≤ N := by dsimp only [N]; nlinarith
      omega
  have hr2 : 2 ≤ r := ht'2.trans ht'_le_r
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hrlog_le_k4 : (r : ℝ) * Real.log N ≤ (k : ℝ) / 4 := by
    have hr_fl : (r : ℝ) ≤ (k : ℝ) / (4 * Real.log N) :=
      (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by positivity))
    have h1 := mul_le_mul_of_nonneg_right hr_fl hlogN_pos.le
    calc (r : ℝ) * Real.log N ≤ (k : ℝ) / (4 * Real.log N) * Real.log N := h1
      _ = (k : ℝ) / 4 := by field_simp
  have h2ceil_le_k : 2 * ⌈(r : ℝ) * Real.log N⌉₊ ≤ k := by
    have hceil_lt : (⌈(r : ℝ) * Real.log N⌉₊ : ℝ) < (r : ℝ) * Real.log N + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hR : ((2 * ⌈(r : ℝ) * Real.log N⌉₊ : ℕ) : ℝ) < (k : ℝ) := by
      push_cast; linarith only [hceil_lt, hrlog_le_k4, hk_ge16]
    exact le_of_lt (by exact_mod_cast hR)
  have hD_r : IsKWiseSmallBias (2 * ⌈(r : ℝ) * Real.log N⌉₊) η D :=
    fun S hS hSc ↦ hD S hS (hSc.trans h2ceil_le_k)
  -- Super-variable reduction
  obtain ⟨schemes, havoid1, hred⟩ := exists_superVar_schemes_padded hn ht hw hm hα C
  let ε' : ℝ := 2 * ε / (((t' + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (t' * w))
  have hε'_pos : 0 < ε' := by dsimp only [ε']; positivity
  have hε'_le_ε : ε' ≤ ε := by
    dsimp only [ε']
    rw [div_le_iff₀ (by positivity)]
    have h1 : (2 : ℝ) ≤ ((t' + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (t' * w) := by
      have ht1 : (3 : ℝ) ≤ ((t' + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ t' + 1 by omega)
      have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (t' * w) := one_le_pow₀ (by norm_num)
      nlinarith only [ht1, h2p]
    nlinarith only [h1, hε]
  have hε'_le1 : ε' ≤ 1 := hε'_le_ε.trans hε1
  have hinv_ε' : 1 / ε' ≤ (2 : ℝ) ^ (2 * (t' * w)) / ε := by
    have ht1_le : ((t' + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (t' * w) := by
      have h1 : t' + 1 ≤ 2 ^ t' := by
        have hlt := Nat.lt_two_pow_self (n := t')
        omega
      have h2 : 2 ^ t' ≤ 2 ^ (t' * w) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      exact_mod_cast h1.trans h2
    dsimp only [ε']
    rw [one_div_div, div_le_div_iff₀ (by positivity) hε]
    have h2sq : (2 : ℝ) ^ (2 * (t' * w)) = (2 : ℝ) ^ (t' * w) * (2 : ℝ) ^ (t' * w) := by
      rw [two_mul, pow_add]
    rw [h2sq]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (t' * w) := by positivity
    have hmul : ((t' + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (t' * w) ≤
        (2 : ℝ) ^ (t' * w) * (2 : ℝ) ^ (t' * w) := mul_le_mul_of_nonneg_right ht1_le h2pos.le
    nlinarith only [hmul, hε, h2pos]
  -- Verify `η` hypothesis for `refute_any_arity_r_decay`
  have hη_r : η ≤ (N : ℝ) ^ (-(r : ℤ)) * (cAlmost * ε') ^ (2 * ⌈(r : ℝ) * Real.log N⌉₊) := by
    have htw_le : t' * w ≤ t * w := Nat.mul_le_mul_right w ht'_le_t
    have h2_le : (2 : ℝ) ^ (-(2 * ((t * w : ℕ) : ℤ))) * ε ≤ ε' := by
      have hpow_le : (2 : ℝ) ^ (2 * (t' * w)) ≤ (2 : ℝ) ^ (2 * (t * w)) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [show (-(2 * ((t * w : ℕ) : ℤ))) = -((2 * (t * w) : ℕ) : ℤ) by push_cast; ring,
        _root_.zpow_neg, zpow_natCast, inv_mul_eq_div]
      calc ε / (2 : ℝ) ^ (2 * (t * w))
          ≤ ε / (2 : ℝ) ^ (2 * (t' * w)) :=
            div_le_div_of_nonneg_left hε.le (by positivity) hpow_le
        _ ≤ ε' := by
            have h1 : (1 / ε') * ε ≤ (2 : ℝ) ^ (2 * (t' * w)) := (le_div_iff₀ hε).mp hinv_ε'
            rw [one_div, inv_mul_eq_div, div_le_iff₀ hε'_pos] at h1
            exact (div_le_iff₀ (by positivity)).mpr (by linarith only [h1])
    have hbase_le : cAlmost * ((2 : ℝ) ^ (-(2 * ((t * w : ℕ) : ℤ))) * ε) ≤ cAlmost * ε' :=
      mul_le_mul_of_nonneg_left h2_le (by rw [cAlmost_eq]; positivity)
    have hbase_le1 : cAlmost * ε' ≤ 1 := by
      rw [cAlmost_eq]
      have h1 : Real.exp (-2000) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      nlinarith only [h1, hε'_pos, hε'_le1, Real.exp_pos (-2000)]
    have hsplit_bias : cMainBias = Real.exp (-10) * cAlmost := by
      rw [cAlmost_eq]; unfold cMainBias; rw [← Real.exp_add]; norm_num
    have hexp_N : Real.exp (-10) ^ k ≤ (N : ℝ) ^ (-(r : ℤ)) := by
      rw [← Real.exp_nat_mul, _root_.zpow_neg, zpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_neg (by positivity), Real.rpow_def_of_pos (by positivity)]
      apply Real.exp_le_exp.mpr
      nlinarith only [hrlog_le_k4]
    calc η ≤ (cMainBias * (2 : ℝ) ^ (-(2 * ((t * w : ℕ) : ℤ))) * ε) ^ k := hη_le
      _ = (Real.exp (-10) * (cAlmost * ((2 : ℝ) ^ (-(2 * ((t * w : ℕ) : ℤ))) * ε))) ^ k := by
          rw [hsplit_bias]; ring_nf
      _ = Real.exp (-10) ^ k * (cAlmost * ((2 : ℝ) ^ (-(2 * ((t * w : ℕ) : ℤ))) * ε)) ^ k :=
          mul_pow _ _ _
      _ ≤ (N : ℝ) ^ (-(r : ℤ)) * (cAlmost * ε') ^ k :=
          mul_le_mul hexp_N (pow_le_pow_left₀ (by rw [cAlmost_eq]; positivity) hbase_le k)
            (by rw [cAlmost_eq]; positivity) (by positivity)
      _ ≤ (N : ℝ) ^ (-(r : ℤ)) * (cAlmost * ε') ^ (2 * ⌈(r : ℝ) * Real.log N⌉₊) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by rw [cAlmost_eq]; positivity) hbase_le1 h2ceil_le_k)
            (by positivity)
  -- Verify `N * log N` and `N / r` upper bounds
  have hNlogN : (N : ℝ) * Real.log N ≤ 64 * (4 : ℝ) ^ w * (n : ℝ) * Real.log n := by
    have hlogN_le : Real.log N ≤ 8 * (2 : ℝ) ^ w * Real.log n := by
      rw [hN_cast, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have hlog8 : Real.log 8 ≤ 3 := by
        have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
        rw [h8, Real.log_pow]
        have hln2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
        push_cast; linarith only [hln2]
      have hw_le : (w : ℝ) * Real.log 2 ≤ (2 : ℝ) ^ w * Real.log n := by
        have hw2 : (w : ℝ) ≤ (2 : ℝ) ^ w := by exact_mod_cast Nat.lt_two_pow_self.le
        have hln : Real.log 2 ≤ Real.log n :=
          Real.log_le_log (by norm_num) (by exact_mod_cast hn)
        exact mul_le_mul hw2 hln (by positivity) (by positivity)
      have h2w1 : (1 : ℝ) ≤ (2 : ℝ) ^ w := one_le_pow₀ (by norm_num)
      nlinarith only [hlog8, hw_le, hlogn_ge, h2w1]
    calc (N : ℝ) * Real.log N
        = (8 * (n : ℝ) * (2 : ℝ) ^ w) * Real.log N := by rw [hN_cast]
      _ ≤ (8 * (n : ℝ) * (2 : ℝ) ^ w) * (8 * (2 : ℝ) ^ w * Real.log n) := by gcongr
      _ = 64 * ((2 : ℝ) ^ w * (2 : ℝ) ^ w) * (n : ℝ) * Real.log n := by ring
      _ = 64 * (4 : ℝ) ^ w * (n : ℝ) * Real.log n := by rw [← mul_pow]; norm_num
  have hNr_le : (N : ℝ) / r ≤ 512 * (4 : ℝ) ^ w * max 1 ((n : ℝ) * Real.log n / k) := by
    by_cases hcap : ⌊(k : ℝ) / (4 * Real.log N)⌋₊ ≤ N / 8
    · have hr_eq : r = ⌊(k : ℝ) / (4 * Real.log N)⌋₊ := min_eq_left hcap
      have hr_ge : (k : ℝ) / (8 * Real.log N) ≤ (r : ℝ) := by
        have hge2 : (2 : ℝ) ≤ (k : ℝ) / (4 * Real.log N) := by
          have ht2R : (2 : ℝ) ≤ t := by exact_mod_cast ht
          rw [le_div_iff₀ (by positivity)]
          rw [← hN_cast] at hk_lo
          nlinarith only [hk_lo, ht2R, hlogN_pos]
        have hfl := Nat.sub_one_lt_floor ((k : ℝ) / (4 * Real.log N))
        rw [hr_eq]
        have hhalf : (k : ℝ) / (8 * Real.log N) = ((k : ℝ) / (4 * Real.log N)) / 2 := by ring
        linarith only [hfl, hge2, hhalf]
      have hdiv1 : (N : ℝ) / r ≤ 8 * ((N : ℝ) * Real.log N) / k := by
        rw [div_le_div_iff₀ hr_pos (by linarith only [hk_ge16])]
        have h1 := mul_le_mul_of_nonneg_left hr_ge (show 0 ≤ 8 * Real.log N by positivity)
        have h2 : (k : ℝ) ≤ 8 * Real.log N * (r : ℝ) := by
          calc (k : ℝ) = 8 * Real.log N * ((k : ℝ) / (8 * Real.log N)) := by field_simp
            _ ≤ 8 * Real.log N * (r : ℝ) := h1
        have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
        nlinarith only [h2, hN_nn]
      calc (N : ℝ) / r ≤ 8 * ((N : ℝ) * Real.log N) / k := hdiv1
        _ ≤ 8 * (64 * (4 : ℝ) ^ w * (n : ℝ) * Real.log n) / k := by gcongr
        _ = 512 * (4 : ℝ) ^ w * ((n : ℝ) * Real.log n / k) := by ring
        _ ≤ 512 * (4 : ℝ) ^ w * max 1 ((n : ℝ) * Real.log n / k) := by
            gcongr; exact le_max_right _ _
    · have hr_eq : r = N / 8 := min_eq_right (le_of_not_ge hcap)
      have hNdiv : 8 * (N / 8) = N := by
        dsimp only [N]
        rw [mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
      have hNr8 : (N : ℝ) / r = 8 := by
        rw [hr_eq, div_eq_iff (by exact_mod_cast (show N / 8 ≠ 0 by omega))]
        exact_mod_cast hNdiv.symm
      rw [hNr8]
      have h4w : (1 : ℝ) ≤ (4 : ℝ) ^ w := one_le_pow₀ (by norm_num)
      have hmax1 : (1 : ℝ) ≤ max 1 ((n : ℝ) * Real.log n / k) := le_max_left _ _
      nlinarith only [h4w, hmax1]
  -- Verify `hm_s` for every `s : Fin (t' + 1)`
  have hm_s : ∀ s : Fin (t' + 1),
      cRefute ^ (max 3 s.val) * (N : ℝ) * Real.log N *
        ((N : ℝ) / r) ^ (max (0 : ℝ) ((s.val : ℝ) / 2 - 1)) / ε' ^ 4 ≤ m := by
    intro s
    have hs_le_t : s.val ≤ t := (Nat.lt_succ_iff.mp s.isLt).trans ht'_le_t
    have ht2R : (2 : ℝ) ≤ t := by exact_mod_cast ht
    have ht_exp_nn : (0 : ℝ) ≤ (t : ℝ) / 2 - 1 := by linarith only [ht2R]
    have hexp_le : max (0 : ℝ) ((s.val : ℝ) / 2 - 1) ≤ (t : ℝ) / 2 - 1 := by
      refine max_le ht_exp_nn ?_
      have hsR : (s.val : ℝ) ≤ t := by exact_mod_cast hs_le_t
      linarith only [hsR]
    have hNr_ge1 : (1 : ℝ) ≤ (N : ℝ) / r :=
      (one_le_div hr_pos).mpr (by exact_mod_cast (show r ≤ N by omega))
    have hpow_Nr : ((N : ℝ) / r) ^ (max (0 : ℝ) ((s.val : ℝ) / 2 - 1)) ≤
        (512 * (4 : ℝ) ^ w) ^ ((t : ℝ) / 2 - 1) *
          (max 1 ((n : ℝ) * Real.log n / k)) ^ ((t : ℝ) / 2 - 1) := by
      calc ((N : ℝ) / r) ^ (max (0 : ℝ) ((s.val : ℝ) / 2 - 1))
          ≤ ((N : ℝ) / r) ^ ((t : ℝ) / 2 - 1) :=
            Real.rpow_le_rpow_of_exponent_le hNr_ge1 hexp_le
        _ ≤ (512 * (4 : ℝ) ^ w * max 1 ((n : ℝ) * Real.log n / k)) ^ ((t : ℝ) / 2 - 1) :=
            Real.rpow_le_rpow (by positivity) hNr_le ht_exp_nn
        _ = (512 * (4 : ℝ) ^ w) ^ ((t : ℝ) / 2 - 1) *
              (max 1 ((n : ℝ) * Real.log n / k)) ^ ((t : ℝ) / 2 - 1) :=
            Real.mul_rpow (by positivity) (by positivity)
    have hconst_le : cRefute ^ (max 3 s.val) * (64 * (4 : ℝ) ^ w) *
        (512 * (4 : ℝ) ^ w) ^ ((t : ℝ) / 2 - 1) * ((2 : ℝ) ^ (2 * (t' * w))) ^ 4 ≤
        cRemote ^ (t * w) := by
      have h1 : cRefute ^ (max 3 s.val) ≤ (2 : ℝ) ^ (300 * (t * w)) := by
        rw [cRefute_eq, ← pow_mul]
        refine pow_le_pow_right₀ (by norm_num) ?_
        have hmax : max 3 s.val ≤ t + 1 := by omega
        have h200 : 200 * (t + 1) ≤ 300 * t := by omega
        have h300 : 300 * t ≤ 300 * (t * w) := by
          have : t ≤ t * w := Nat.le_mul_of_pos_right t (by omega)
          omega
        omega
      have h2 : 64 * (4 : ℝ) ^ w ≤ (2 : ℝ) ^ (8 * (t * w)) := by
        rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num,
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, ← pow_add]
        refine pow_le_pow_right₀ (by norm_num) ?_
        have h2w : 2 * w ≤ t * w := Nat.mul_le_mul_right w ht
        omega
      have h3 : (512 * (4 : ℝ) ^ w) ^ ((t : ℝ) / 2 - 1) ≤ (2 : ℝ) ^ (12 * (t * w)) := by
        have hb : 512 * (4 : ℝ) ^ w ≤ (2 : ℝ) ^ (11 * w) := by
          rw [show (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) by norm_num,
            show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, ← pow_add]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        calc (512 * (4 : ℝ) ^ w) ^ ((t : ℝ) / 2 - 1)
            ≤ ((2 : ℝ) ^ (11 * w)) ^ ((t : ℝ) / 2 - 1) :=
              Real.rpow_le_rpow (by positivity) hb ht_exp_nn
          _ ≤ ((2 : ℝ) ^ (11 * w)) ^ (t : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
                (by linarith only [ht2R])
          _ = ((2 : ℝ) ^ (11 * w)) ^ t := Real.rpow_natCast _ t
          _ = (2 : ℝ) ^ (11 * w * t) := (pow_mul 2 (11 * w) t).symm
          _ ≤ (2 : ℝ) ^ (12 * (t * w)) := pow_le_pow_right₀ (by norm_num) (by
                rw [show 11 * w * t = 11 * (t * w) by ring]; omega)
      have h4 : ((2 : ℝ) ^ (2 * (t' * w))) ^ 4 ≤ (2 : ℝ) ^ (8 * (t * w)) := by
        rw [← pow_mul]
        refine pow_le_pow_right₀ (by norm_num) ?_
        have htw : t' * w ≤ t * w := Nat.mul_le_mul_right w ht'_le_t
        omega
      calc _ ≤ (2 : ℝ) ^ (300 * (t * w)) * (2 : ℝ) ^ (8 * (t * w)) *
              (2 : ℝ) ^ (12 * (t * w)) * (2 : ℝ) ^ (8 * (t * w)) := by gcongr
        _ = (2 : ℝ) ^ (328 * (t * w)) := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (400 * (t * w)) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = cRemote ^ (t * w) := by unfold cRemote; rw [← pow_mul]
    have hinv4 : (1 / ε') ^ 4 ≤ ((2 : ℝ) ^ (2 * (t' * w))) ^ 4 / ε ^ 4 := by
      calc (1 / ε') ^ 4 ≤ ((2 : ℝ) ^ (2 * (t' * w)) / ε) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hinv_ε' 4
        _ = ((2 : ℝ) ^ (2 * (t' * w))) ^ 4 / ε ^ 4 := div_pow _ _ 4
    have hdiv_eq : cRefute ^ (max 3 s.val) * (N : ℝ) * Real.log N *
          ((N : ℝ) / r) ^ (max (0 : ℝ) ((s.val : ℝ) / 2 - 1)) / ε' ^ 4 =
        cRefute ^ (max 3 s.val) * ((N : ℝ) * Real.log N) *
          ((N : ℝ) / r) ^ (max (0 : ℝ) ((s.val : ℝ) / 2 - 1)) * (1 / ε') ^ 4 := by
      rw [div_pow (1 : ℝ) ε' 4, one_pow, mul_one_div]; ring
    have hcR_nn : (0 : ℝ) ≤ cRefute ^ (max 3 s.val) := by rw [cRefute_eq]; positivity
    rw [hdiv_eq]
    calc cRefute ^ (max 3 s.val) * ((N : ℝ) * Real.log N) *
            ((N : ℝ) / r) ^ (max (0 : ℝ) ((s.val : ℝ) / 2 - 1)) * (1 / ε') ^ 4
        ≤ cRefute ^ (max 3 s.val) * (64 * (4 : ℝ) ^ w * (n : ℝ) * Real.log n) *
            ((512 * (4 : ℝ) ^ w) ^ ((t : ℝ) / 2 - 1) *
              (max 1 ((n : ℝ) * Real.log n / k)) ^ ((t : ℝ) / 2 - 1)) *
            (((2 : ℝ) ^ (2 * (t' * w))) ^ 4 / ε ^ 4) := by gcongr
      _ = (cRefute ^ (max 3 s.val) * (64 * (4 : ℝ) ^ w) *
            (512 * (4 : ℝ) ^ w) ^ ((t : ℝ) / 2 - 1) * ((2 : ℝ) ^ (2 * (t' * w))) ^ 4) *
            (n : ℝ) * Real.log n *
            (max 1 ((n : ℝ) * Real.log n / k)) ^ ((t : ℝ) / 2 - 1) / ε ^ 4 := by ring
      _ ≤ cRemote ^ (t * w) * (n : ℝ) * Real.log n *
            (max 1 ((n : ℝ) * Real.log n / k)) ^ ((t : ℝ) / 2 - 1) / ε ^ 4 := by gcongr
      _ ≤ m := hm_ge
  -- Obtain a certificate for each `(s, ℓ)` and take their conjunction
  have hcert_each : ∀ p : Fin (t' + 1) × Fin (4 ^ (t' * w)),
      ∃ cert_p : (Fin m → Bool) → Prop,
        (∀ b, cert_p b → (schemes p.1 p.2).val b ≤ ε') ∧
        (D.toOuterMeasure {b | ¬cert_p b}).toReal ≤ 2 / (N : ℝ) ^ (98 * r) := by
    intro ⟨s, ℓ⟩
    refine refute_any_arity_r_decay (by omega) hr2 ((Nat.lt_succ_iff.mp s.isLt).trans ht'_le_r)
      h8rN hm hε'_pos hε'_le1 hη (hm_s s) hη_r hD_r (schemes s ℓ) (fun hs1 c ↦ ?_)
    have hsEq : s = ⟨1, by omega⟩ := Fin.ext hs1
    rw [hsEq]
    exact havoid1 ℓ c
  choose cert_each hsound_each hfail_each using hcert_each
  let cert : (Fin m → Bool) → Prop := fun b ↦ ∀ p, cert_each p b
  refine ⟨cert, fun b hb ↦ hred b ε hε.le (fun s ℓ ↦ hsound_each (s, ℓ) b (hb (s, ℓ))), ?_⟩
  have hcomp : (D.toOuterMeasure {b | cert b}).toReal +
      (D.toOuterMeasure {b | ¬cert b}).toReal = 1 := by
    simpa [Set.compl_def] using toOuterMeasure_toReal_add_compl D {b | cert b}
  have hsub : {b | ¬cert b} ⊆
      ⋃ p ∈ (univ : Finset (Fin (t' + 1) × Fin (4 ^ (t' * w)))), {b | ¬cert_each p b} := by
    intro b hb
    simp only [Set.mem_ofPred_eq, cert, not_forall] at hb
    obtain ⟨p, hp⟩ := hb
    exact Set.mem_biUnion (mem_univ p) hp
  have hunion := pmf_prob_biUnion_le D (univ : Finset (Fin (t' + 1) × Fin (4 ^ (t' * w))))
    (fun p ↦ {b | ¬cert_each p b})
  have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top D _) (D.toOuterMeasure.mono hsub)
  have hfail_tot : (D.toOuterMeasure {b | ¬cert b}).toReal ≤ 1 / (n : ℝ) ^ 50 := by
    have hK_le : ((t' + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (t' * w) * 2 ≤ ((2 : ℝ) ^ w) ^ (98 * r) := by
      have ht1 : (t' + 1 : ℕ) ≤ 2 ^ (t' * w) := by
        have h1 : t' + 1 ≤ 2 ^ t' := by have := Nat.lt_two_pow_self (n := t'); omega
        exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
      have hnat : (t' + 1) * 4 ^ (t' * w) * 2 ≤ (2 ^ w) ^ (98 * r) := by
        calc (t' + 1) * 4 ^ (t' * w) * 2
            = (t' + 1) * (2 ^ 2) ^ (t' * w) * 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (t' * w) * (2 ^ 2) ^ (t' * w) * 2 ^ 1 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht1)
          _ = 2 ^ (3 * (t' * w) + 1) := by
              rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
          _ ≤ 2 ^ (w * (98 * r)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
          _ = (2 ^ w) ^ (98 * r) := by rw [pow_mul]
      exact_mod_cast hnat
    have hN_split : (N : ℝ) ^ (98 * r) = (8 * (n : ℝ)) ^ (98 * r) * ((2 : ℝ) ^ w) ^ (98 * r) := by
      rw [hN_cast, mul_pow]
    have h8n : (n : ℝ) ^ 50 ≤ (8 * (n : ℝ)) ^ (98 * r) := by
      calc (n : ℝ) ^ 50 ≤ (n : ℝ) ^ (98 * r) :=
            pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega)) (by omega)
        _ ≤ (8 * (n : ℝ)) ^ (98 * r) :=
            pow_le_pow_left₀ (by positivity) (by linarith only [show (0 : ℝ) ≤ n by positivity]) _
    calc (D.toOuterMeasure {b | ¬cert b}).toReal
        ≤ ∑ p : Fin (t' + 1) × Fin (4 ^ (t' * w)), (D.toOuterMeasure {b | ¬cert_each p b}).toReal :=
          hmono.trans hunion
      _ ≤ ∑ _p : Fin (t' + 1) × Fin (4 ^ (t' * w)), (2 / (N : ℝ) ^ (98 * r)) :=
          sum_le_sum fun p _ ↦ hfail_each p
      _ = (((t' + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (t' * w) * 2) / (N : ℝ) ^ (98 * r) := by
          simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          ring
      _ ≤ ((2 : ℝ) ^ w) ^ (98 * r) / ((8 * (n : ℝ)) ^ (98 * r) * ((2 : ℝ) ^ w) ^ (98 * r)) := by
          rw [← hN_split]; gcongr
      _ = 1 / (8 * (n : ℝ)) ^ (98 * r) := by field_simp
      _ ≤ 1 / (n : ℝ) ^ 50 := div_le_div_of_nonneg_left zero_le_one (by positivity) h8n
  linarith only [hcomp, hfail_tot]

/-- **Theorem 1 (`thm: main odd arity`, `main.tex:94-104`)** directly stated for `η`-almost `k`-wise
independent distributions `IsAlmostKWiseIndep k η D`. -/
theorem thm_main_odd_arity_of_almost_indep {k t w n m : ℕ} {α : Type*} [Fintype α]
    (hn : 2 ≤ n) (ht : 2 ≤ t) (hw : 1 ≤ w) (hm : 0 < m) (hα : Fintype.card α = 2 ^ w)
    (hk_lo : 4 * (t : ℝ) * Real.log (8 * (n : ℝ) * (2 : ℝ) ^ w) ≤ k)
    {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 ≤ η)
    (hη_le : η ≤ (cMainBias * (2 : ℝ) ^ (-(2 * ((t * w : ℕ) : ℤ))) * ε) ^ k)
    {D : PMF (Fin m → Bool)} (hD : IsAlmostKWiseIndep k η D)
    (C : AdaptiveDTCircuit t n m α)
    (hm_ge : cRemote ^ (t * w) * (n : ℝ) * Real.log n *
      (max 1 ((n : ℝ) * Real.log n / k)) ^ ((t : ℝ) / 2 - 1) / ε ^ 4 ≤ m) :
    ∃ cert : (Fin m → Bool) → Prop,
      (∀ b, cert b → ∀ x : Fin n → α, 1 / 2 - ε ≤ relHammingDist (C.eval x) b) ∧
      1 - 1 / (n : ℝ) ^ 50 ≤ (D.toOuterMeasure {b | cert b}).toReal :=
  thm_main_odd_arity hn ht hw hm hα hk_lo hε hε1 hη hη_le hD.isKWiseSmallBias C hm_ge

/-- Identity `t`-query circuit `C(x) = x` on Boolean inputs of length `n` (requires `1 ≤ t`). -/
private def idDTCircuit {t n : ℕ} (ht : 1 ≤ t) : AdaptiveDTCircuit t n n Bool where
  tree := fun i ↦ .node i (fun b ↦ .leaf b)
  depth_le := fun i ↦ by
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    exact (WordDecisionTree.hasDepthLe_node_succ t' i _).mpr
      (fun b ↦ WordDecisionTree.hasDepthLe_leaf t' b)

private theorem eval_idDTCircuit {t n : ℕ} (ht : 1 ≤ t) (b : Fin n → Bool) :
    (idDTCircuit ht).eval b = b := by
  funext i
  rw [AdaptiveDTCircuit.eval_apply]
  dsimp only [idDTCircuit]
  rw [WordDecisionTree.eval_node, WordDecisionTree.eval_leaf]

/-- **Sharp Boundary Counterexample for Theorem 1 at `t = 1`**:
for EVERY positive constant `c > 0`, there exist `n ≥ 2`, `m = n`, `k = ⌈log n⌉₊ ≥ 1 * log n`,
`ε = 1/4`, and a `1`-query circuit `C : Bool^n → Bool^n` satisfying the literal `m`-inequality
`m ≥ c * n * (n * log n / k) ^ (1 / 2 - 1) * log n * ε ^ (-4) * 2` of `main.tex:98`, yet
`∀ b, ∃ x, relHammingDist (C.eval x) b = 0`. Thus `2 ≤ t` is mathematically necessary. -/
theorem thm_main_odd_arity_counterexample_t_eq_one {c : ℝ} (hc : 0 < c) :
    ∃ (n k : ℕ) (C : AdaptiveDTCircuit 1 n n Bool),
      2 ≤ n ∧ (1 : ℝ) * Real.log n ≤ k ∧
      c * (n : ℝ) * (((n : ℝ) * Real.log n / k) ^ ((1 : ℝ) / 2 - 1)) *
        Real.log n * (1 / 4 : ℝ) ^ (-4 : ℤ) * 2 ≤ n ∧
      ∀ b : Fin n → Bool, ∃ x : Fin n → Bool, relHammingDist (C.eval x) b = 0 := by
  let A : ℝ := c * 512 + 4
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  -- Choose `n` large enough that `A * (log n)^2 ≤ √n`, e.g. `n = (⌈A⌉₊ + 100) ^ 8`
  let B : ℕ := ⌈A⌉₊ + 100
  let n : ℕ := B ^ 8
  have hB_ge : 100 ≤ B := by dsimp only [B]; omega
  have hB_R : A ≤ (B : ℝ) := by
    have := Nat.le_ceil A
    dsimp only [B]; push_cast; linarith only [this]
  have hn2 : 2 ≤ n := by
    dsimp only [n]
    calc 2 ≤ B := by omega
      _ = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
  let k : ℕ := ⌈Real.log n⌉₊
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hk_ge : (1 : ℝ) * Real.log n ≤ k := by simpa using Nat.le_ceil (Real.log n)
  have hk_le : (k : ℝ) ≤ 2 * Real.log n := by
    have hlt := Nat.ceil_lt_add_one hlogn_pos.le
    have hlog1 : (1 : ℝ) ≤ Real.log n := by
      have h4 : (4 : ℝ) ≤ n := by
        dsimp only [n]
        have : 100 ≤ B ^ 8 := le_trans hB_ge (le_self_pow₀ (by omega) (by omega))
        exact_mod_cast (show 4 ≤ B ^ 8 by omega)
      have h2 : (1 : ℝ) ≤ Real.log 4 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        push_cast; linarith only [Real.log_two_gt_d9]
      exact h2.trans (Real.log_le_log (by norm_num) h4)
    linarith only [hlt, hlog1]
  refine ⟨n, k, idDTCircuit le_rfl, hn2, hk_ge, ?_, fun b ↦ ⟨b, by
    rw [eval_idDTCircuit, relHammingDist_self]⟩⟩
  -- `n * log n / k ≥ n / 2`, so `(n * log n / k)^(-1/2) ≤ √(2 / n) ≤ 2 / √n`, while `log n ≤ 8 * B`
  have hratio_ge : (n : ℝ) / 2 ≤ (n : ℝ) * Real.log n / k := by
    have hk_pos : (0 : ℝ) < k := lt_of_lt_of_le (by linarith only [hlogn_pos]) hk_ge
    rw [div_le_div_iff₀ (by norm_num) hk_pos]
    nlinarith only [hk_le, show (0 : ℝ) < (n : ℝ) by positivity]
  have hrpow_le :
      ((n : ℝ) * Real.log n / k) ^ ((1 : ℝ) / 2 - 1) ≤ ((n : ℝ) / 2) ^ (-(1 / 2 : ℝ)) := by
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) hratio_ge (by norm_num))
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hlogB : Real.log (B : ℝ) ≤ (B : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hB_pos
    linarith only [h1]
  have hlogn_le : Real.log n ≤ 8 * (B : ℝ) := by
    have hn_eq : (n : ℝ) = (B : ℝ) ^ (8 : ℕ) := by dsimp only [n]; push_cast; rfl
    rw [hn_eq, Real.log_pow]
    push_cast
    linarith only [hlogB]
  have hsqrt_n : ((n : ℝ) / 2) ^ (-(1 / 2 : ℝ)) ≤ 2 / (B : ℝ) ^ 4 := by
    have hB4 : (B : ℝ) ^ 4 / 2 ≤ ((n : ℝ) / 2) ^ (1 / 2 : ℝ) := by
      have hsq : ((B : ℝ) ^ 4 / 2) ^ 2 ≤ (n : ℝ) / 2 := by
        have hn_eq : (n : ℝ) = (B : ℝ) ^ 8 := by dsimp only [n]; push_cast; rfl
        rw [hn_eq, div_pow, ← pow_mul]
        have hpos : (0 : ℝ) < (B : ℝ) ^ 8 := by positivity
        linarith only [hpos]
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le hsq
    rw [Real.rpow_neg (by positivity)]
    calc (((n : ℝ) / 2) ^ (1 / 2 : ℝ))⁻¹
        ≤ ((B : ℝ) ^ 4 / 2)⁻¹ := inv_anti₀ (by positivity) hB4
      _ = 2 / (B : ℝ) ^ 4 := by field_simp
  have h4inv : (1 / 4 : ℝ) ^ (-4 : ℤ) = 256 := by norm_num
  rw [h4inv]
  have hprod_le : c * 256 * 2 * (2 / (B : ℝ) ^ 4) * (8 * (B : ℝ)) ≤ 1 := by
    have h1 : c * 512 ≤ (B : ℝ) := by dsimp only [A] at hB_R; linarith only [hB_R]
    have h16 : (16 : ℝ) ≤ (B : ℝ) ^ 2 := by
      have h100 : (100 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_ge
      nlinarith only [h100]
    have hnum : c * 512 * 16 * (B : ℝ) ≤ (B : ℝ) ^ 4 := by
      have hB2_nn : (0 : ℝ) ≤ (B : ℝ) ^ 2 := sq_nonneg _
      have hB_nn : (0 : ℝ) ≤ (B : ℝ) := hB_pos.le
      calc c * 512 * 16 * (B : ℝ) ≤ (B : ℝ) * (B : ℝ) ^ 2 * (B : ℝ) := by gcongr
        _ = (B : ℝ) ^ 4 := by ring
    calc c * 256 * 2 * (2 / (B : ℝ) ^ 4) * (8 * (B : ℝ))
        = (c * 512 * 16 * (B : ℝ)) / (B : ℝ) ^ 4 := by ring
      _ ≤ (B : ℝ) ^ 4 / (B : ℝ) ^ 4 := by gcongr
      _ = 1 := div_self (by positivity)
  calc c * (n : ℝ) * (((n : ℝ) * Real.log n / k) ^ ((1 : ℝ) / 2 - 1)) *
        Real.log n * 256 * 2
      ≤ c * (n : ℝ) * (2 / (B : ℝ) ^ 4) * (8 * (B : ℝ)) * 256 * 2 := by
        gcongr
        exact hrpow_le.trans hsqrt_n
    _ = (c * 256 * 2 * (2 / (B : ℝ) ^ 4) * (8 * (B : ℝ))) * (n : ℝ) := by ring
    _ ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hprod_le (Nat.cast_nonneg _)
    _ = n := one_mul _

/-- **Sharp Boundary Counterexample for Theorem 1 at unbounded `k ≫ n log n`**:
for EVERY `t ≥ 3`, EVERY positive constant `c > 0`, and EVERY `n ≥ 2`, there exists
`k ≥ ⌈t * log n⌉₊` such that the identity `t`-query circuit `C : Bool^n → Bool^n` satisfies the
literal `m`-inequality `m ≥ c * n * (n * log n / k) ^ (t / 2 - 1) * log n * ε ^ (-4) * 2 ^ t` of
`main.tex:98` with `m = n` and `ε = 1/4`, yet `∀ b, ∃ x, relHammingDist (C.eval x) b = 0`.
Thus Theorem 1 genuinely requires either an upper bound on `k` (such as `k ≤ n log n`) or
`max 1 (n log n / k)`. -/
theorem thm_main_odd_arity_counterexample_large_k {t n : ℕ} {c : ℝ}
    (ht : 3 ≤ t) (hn : 2 ≤ n) :
    ∃ (k : ℕ) (C : AdaptiveDTCircuit t n n Bool),
      (t : ℝ) * Real.log n ≤ k ∧
      c * (n : ℝ) * (((n : ℝ) * Real.log n / k) ^ ((t : ℝ) / 2 - 1)) *
        Real.log n * (1 / 4 : ℝ) ^ (-4 : ℤ) * (2 : ℝ) ^ t ≤ n ∧
      ∀ b : Fin n → Bool, ∃ x : Fin n → Bool, relHammingDist (C.eval x) b = 0 := by
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let M : ℝ := max 1 (c * Real.log n * 256 * (2 : ℝ) ^ t)
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  let k : ℕ := max ⌈(t : ℝ) * Real.log n⌉₊ ⌈(n : ℝ) * Real.log n * M ^ 2⌉₊
  have hk_ge_tlog : (t : ℝ) * Real.log n ≤ k :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))
  have hk_ge_M : (n : ℝ) * Real.log n * M ^ 2 ≤ k :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hk_pos : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk_ge_M
  refine ⟨k, idDTCircuit (by omega), hk_ge_tlog, ?_, fun b ↦ ⟨b, by
    rw [eval_idDTCircuit, relHammingDist_self]⟩⟩
  have hratio_le : (n : ℝ) * Real.log n / k ≤ (M ^ 2)⁻¹ := by
    rw [div_le_iff₀ hk_pos]
    have h1 := mul_le_mul_of_nonneg_left hk_ge_M (show 0 ≤ (M ^ 2)⁻¹ by positivity)
    calc (n : ℝ) * Real.log n = (M ^ 2)⁻¹ * ((n : ℝ) * Real.log n * M ^ 2) := by field_simp
      _ ≤ (M ^ 2)⁻¹ * (k : ℝ) := h1
  have hexp_ge : (1 / 2 : ℝ) ≤ (t : ℝ) / 2 - 1 := by
    have ht3R : (3 : ℝ) ≤ t := by exact_mod_cast ht
    linarith only [ht3R]
  have hrpow_le : ((n : ℝ) * Real.log n / k) ^ ((t : ℝ) / 2 - 1) ≤ M⁻¹ := by
    have hinv_le1 : (M ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith only [hM_ge1])
    calc ((n : ℝ) * Real.log n / k) ^ ((t : ℝ) / 2 - 1)
        ≤ ((M ^ 2)⁻¹) ^ ((t : ℝ) / 2 - 1) :=
          Real.rpow_le_rpow (by positivity) hratio_le (by linarith only [hexp_ge])
      _ ≤ ((M ^ 2)⁻¹) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity) hinv_le1 hexp_ge
      _ = M⁻¹ := by
          rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast M 2,
            ← Real.rpow_mul (by positivity)]
          norm_num
  have h4inv : (1 / 4 : ℝ) ^ (-4 : ℤ) = 256 := by norm_num
  rw [h4inv]
  have hcM : c * Real.log n * 256 * (2 : ℝ) ^ t ≤ M := le_max_right _ _
  calc c * (n : ℝ) * (((n : ℝ) * Real.log n / k) ^ ((t : ℝ) / 2 - 1)) *
        Real.log n * 256 * (2 : ℝ) ^ t
      = (c * Real.log n * 256 * (2 : ℝ) ^ t) * (((n : ℝ) * Real.log n / k) ^ ((t : ℝ) / 2 - 1)) *
          (n : ℝ) := by ring
    _ ≤ M * M⁻¹ * (n : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hcM hrpow_le (by positivity) (by linarith only [hM_ge1])) hn_pos.le
    _ = n := by rw [mul_inv_cancel₀ (by positivity), one_mul]

/-! ### Theorem 2 (`thm: data structure lb`, `main.tex:149-154`) -/

/-- Universal space-lower-bound base constant `c_DS = 2 ^ 900` in Theorem 2 (`main.tex:152`). -/
noncomputable def cDS : ℝ := (2 : ℝ) ^ (900 : ℕ)

/-- **Theorem 2 (`thm: data structure lb`, `main.tex:149-154`)**:
For any static data structure problem `f : Fin N → Fin m → Bool` whose rows cover the support of
an `η`-almost `k`-wise independent distribution `D` with `2 ≤ t`, `1 ≤ w`, `3 ≤ m`, `k ≤ m`,
`20 * t * log m ≤ k`, and `0 ≤ η ≤ (cMainBias * 2 ^ (-2 * t * w) / 4) ^ k`, ANY space-`S`,
time-`t`, word-length-`w` adaptive static cell-probe data structure solving `f` must satisfy
`S ≥ m ^ (2 / t) * k ^ (1 - 2 / t) / (cDS ^ w * log m)` (with zero extra `t` loss). -/
theorem thm_data_structure_lb {N m S t w k : ℕ} {η : ℝ} {f : Fin N → Fin m → Bool}
    {D : PMF (Fin m → Bool)} (ht : 2 ≤ t) (hw : 1 ≤ w) (hm : 3 ≤ m)
    (hkm : k ≤ m) (hk_lo : 20 * (t : ℝ) * Real.log m ≤ k)
    (hη : 0 ≤ η)
    (hη_le : η ≤ (cMainBias * (2 : ℝ) ^ (-(2 * ((t * w : ℕ) : ℤ))) * (1 / 4 : ℝ)) ^ k)
    (hD : IsAlmostKWiseIndep k η D)
    (hsupp : ∀ b ∈ D.support, ∃ i : Fin N, f i = b)
    (ds : StaticCellProbeDS f S t w) :
    (m : ℝ) ^ (2 / (t : ℝ)) * (k : ℝ) ^ (1 - 2 / (t : ℝ)) / (cDS ^ w * Real.log m) ≤ S := by
  classical
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have ht2R : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hlogm_ge1 : (1 : ℝ) ≤ Real.log m := by
    have he : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log m := Real.log_le_log (Real.exp_pos 1) (he.trans h3)
  have hk_ge40 : (40 : ℝ) ≤ k := by nlinarith only [hk_lo, ht2R, hlogm_ge1]
  have hk_pos : 0 < k := by
    have : (0 : ℝ) < k := by linarith only [hk_ge40]
    exact_mod_cast this
  have hη_lt1 : η < 1 := by
    have hbase_lt : cMainBias * (2 : ℝ) ^ (-(2 * ((t * w : ℕ) : ℤ))) * (1 / 4 : ℝ) < 1 := by
      unfold cMainBias
      have he : Real.exp (-2010) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have h2 : (2 : ℝ) ^ (-(2 * ((t * w : ℕ) : ℤ))) ≤ 1 := by
        rw [show -(2 * ((t * w : ℕ) : ℤ)) = -((2 * (t * w) : ℕ) : ℤ) by push_cast; ring,
          _root_.zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      nlinarith only [he, h2, Real.exp_pos (-2010)]
    have hbase_nn : 0 ≤ cMainBias * (2 : ℝ) ^ (-(2 * ((t * w : ℕ) : ℤ))) * (1 / 4 : ℝ) := by
      unfold cMainBias; positivity
    exact hη_le.trans_lt (pow_lt_one₀ hbase_nn hbase_lt (by omega))
  have hcov : ∀ b ∈ D.support, ∃ x : Fin S → Fin (2 ^ w), ds.query.eval x = b := by
    intro b hb
    obtain ⟨i, rfl⟩ := hsupp b hb
    exact ⟨ds.init i, funext fun j ↦ ds.correct i j⟩
  have hk_le_Sw : k ≤ S * w := le_space_mul_wordlen_of_isAlmostKWiseIndep hD hη_lt1 hkm hcov
  -- Shortcut A: `m ≤ S`
  by_cases hmS : m ≤ S
  · have h2t_le1 : 2 / (t : ℝ) ≤ 1 := (div_le_one ht_pos).mpr ht2R
    have hmk : (m : ℝ) ^ (2 / (t : ℝ)) * (k : ℝ) ^ (1 - 2 / (t : ℝ)) ≤ m := by
      have hkpow : (k : ℝ) ^ (1 - 2 / (t : ℝ)) ≤ (m : ℝ) ^ (1 - 2 / (t : ℝ)) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hkm) (by linarith only [h2t_le1])
      calc (m : ℝ) ^ (2 / (t : ℝ)) * (k : ℝ) ^ (1 - 2 / (t : ℝ))
          ≤ (m : ℝ) ^ (2 / (t : ℝ)) * (m : ℝ) ^ (1 - 2 / (t : ℝ)) :=
            mul_le_mul_of_nonneg_left hkpow (by positivity)
        _ = (m : ℝ) ^ (2 / (t : ℝ) + (1 - 2 / (t : ℝ))) := (Real.rpow_add hm_pos _ _).symm
        _ = m := by ring_nf; exact Real.rpow_one _
    have hden_ge1 : (1 : ℝ) ≤ cDS ^ w * Real.log m := by
      have hc1 : (1 : ℝ) ≤ cDS ^ w := by
        unfold cDS; exact one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      nlinarith only [hc1, hlogm_ge1]
    calc (m : ℝ) ^ (2 / (t : ℝ)) * (k : ℝ) ^ (1 - 2 / (t : ℝ)) / (cDS ^ w * Real.log m)
        ≤ (m : ℝ) / 1 := div_le_div₀ (by positivity) hmk zero_lt_one hden_ge1
      _ = m := div_one _
      _ ≤ S := by exact_mod_cast hmS
  -- Shortcut B: `m ^ (2 / t) ≤ (cDS / 2) ^ w`
  · have hSm : S < m := Nat.lt_of_not_ge hmS
    by_cases hsmall : (m : ℝ) ^ (2 / (t : ℝ)) ≤ (cDS / 2) ^ w
    · have hk1 : (k : ℝ) ^ (1 - 2 / (t : ℝ)) ≤ k := by
        have h2t_pos : (0 : ℝ) < 2 / (t : ℝ) := by positivity
        calc (k : ℝ) ^ (1 - 2 / (t : ℝ)) ≤ (k : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ k by omega))
                (by linarith only [h2t_pos])
          _ = k := Real.rpow_one _
      have hw_le : (w : ℝ) ≤ (2 : ℝ) ^ w := by exact_mod_cast Nat.lt_two_pow_self.le
      have hkS : (k : ℝ) / (2 : ℝ) ^ w ≤ S := by
        rw [div_le_iff₀ (by positivity)]
        have hk_SwR : (k : ℝ) ≤ (S : ℝ) * w := by exact_mod_cast hk_le_Sw
        calc (k : ℝ) ≤ (S : ℝ) * w := hk_SwR
          _ ≤ (S : ℝ) * (2 : ℝ) ^ w := by gcongr
      calc (m : ℝ) ^ (2 / (t : ℝ)) * (k : ℝ) ^ (1 - 2 / (t : ℝ)) / (cDS ^ w * Real.log m)
          ≤ ((cDS / 2) ^ w * (k : ℝ)) / (cDS ^ w * 1) := by
            exact div_le_div₀ (by unfold cDS; positivity)
              (mul_le_mul hsmall hk1 (by positivity) (by unfold cDS; positivity))
              (by unfold cDS; positivity)
              (mul_le_mul_of_nonneg_left hlogm_ge1 (by unfold cDS; positivity))
        _ = (k : ℝ) / (2 : ℝ) ^ w := by
            rw [div_pow, mul_one]
            have hcpos : cDS ^ w ≠ 0 := by unfold cDS; positivity
            field_simp
        _ ≤ S := hkS
    -- Main Case: `S < m` and `(cDS / 2) ^ w < m ^ (2 / t)`
    · push Not at hsmall
      have hm_large : (cDS / 2) ^ ((t : ℝ) * w / 2) < (m : ℝ) := by
        have h1 := Real.rpow_lt_rpow (by unfold cDS; positivity) hsmall
          (show (0 : ℝ) < (t : ℝ) / 2 by positivity)
        rw [← Real.rpow_mul hm_pos.le, show 2 / (t : ℝ) * ((t : ℝ) / 2) = 1 by field_simp,
          Real.rpow_one, ← Real.rpow_natCast (cDS / 2) w,
          ← Real.rpow_mul (by unfold cDS; positivity)] at h1
        simpa [show (w : ℝ) * ((t : ℝ) / 2) = (t : ℝ) * w / 2 by ring] using h1
      have hlogm_gt_w : (100 : ℝ) * w < Real.log m := by
        have h2_899 : (2 : ℝ) ^ (899 : ℕ) = cDS / 2 := by
          unfold cDS
          conv_rhs =>
            rw [show (900 : ℕ) = 899 + 1 by rfl, pow_succ, mul_div_cancel_right₀ _ (by norm_num)]
        have hgt : Real.exp (100 * (w : ℝ)) < (m : ℝ) := by
          have h1 : Real.exp 100 < (2 : ℝ) ^ (899 : ℕ) := by
            have he : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
            have h35 : (3 : ℝ) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (8 : ℕ) := by norm_num
            calc Real.exp 100 = Real.exp ((100 : ℕ) * (1 : ℝ)) := by norm_num
              _ = (Real.exp 1) ^ (100 : ℕ) := Real.exp_nat_mul 1 100
              _ < (3 : ℝ) ^ (100 : ℕ) := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by omega)
              _ = ((3 : ℝ) ^ (5 : ℕ)) ^ (20 : ℕ) := by rw [← pow_mul]
              _ ≤ ((2 : ℝ) ^ (8 : ℕ)) ^ (20 : ℕ) := pow_le_pow_left₀ (by norm_num) h35 20
              _ = (2 : ℝ) ^ (160 : ℕ) := by rw [← pow_mul]
              _ ≤ (2 : ℝ) ^ (899 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
          have hcDS2_ge1 : (1 : ℝ) ≤ cDS / 2 := by
            rw [← h2_899]; exact one_le_pow₀ (by norm_num)
          calc Real.exp (100 * (w : ℝ))
              = (Real.exp 100) ^ (w : ℝ) := by
                rw [Real.rpow_def_of_pos (Real.exp_pos 100), Real.log_exp]
            _ ≤ ((2 : ℝ) ^ (899 : ℕ)) ^ (w : ℝ) :=
                Real.rpow_le_rpow (Real.exp_pos _).le h1.le (Nat.cast_nonneg w)
            _ = (cDS / 2) ^ (w : ℝ) := by rw [h2_899]
            _ ≤ (cDS / 2) ^ ((t : ℝ) * w / 2) :=
                Real.rpow_le_rpow_of_exponent_le hcDS2_ge1 (by
                  have hw_nn : (0 : ℝ) ≤ w := Nat.cast_nonneg w
                  nlinarith only [ht2R, hw_nn])
            _ < (m : ℝ) := hm_large
        calc (100 : ℝ) * w = Real.log (Real.exp (100 * (w : ℝ))) := (Real.log_exp _).symm
          _ < Real.log m := Real.log_lt_log (Real.exp_pos _) hgt
      have hS2 : 2 ≤ S := by
        by_contra hSlt
        have hS1 : S ≤ 1 := by omega
        have hk_le_w : (k : ℝ) ≤ w := by
          have : k ≤ 1 * w := hk_le_Sw.trans (Nat.mul_le_mul_right w hS1)
          simpa using (Nat.cast_le (α := ℝ)).mpr this
        nlinarith only [hk_lo, hk_le_w, hlogm_gt_w, ht2R, hlogm_ge1]
      have h2w_lt_m : (2 : ℝ) ^ w < m := by
        have h2_le_e : (2 : ℝ) ^ w ≤ Real.exp (w : ℝ) := by
          calc (2 : ℝ) ^ w ≤ (Real.exp 1) ^ w :=
                pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp (1 : ℝ)]) w
            _ = Real.exp ((w : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 w).symm
            _ = Real.exp (w : ℝ) := by simp
        have he_lt : Real.exp (w : ℝ) < m := by
          rw [← Real.exp_log hm_pos]
          apply Real.exp_lt_exp.mpr
          have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
          linarith only [hlogm_gt_w, hw1]
        exact h2_le_e.trans_lt he_lt
      have hlog8Sw : Real.log (8 * (S : ℝ) * (2 : ℝ) ^ w) ≤ 5 * Real.log m := by
        have hle : 8 * (S : ℝ) * (2 : ℝ) ^ w ≤ (m : ℝ) ^ (5 : ℕ) := by
          have h8m : (8 : ℝ) ≤ (m : ℝ) ^ (3 : ℕ) := by
            have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
            calc (8 : ℝ) ≤ (3 : ℝ) ^ (3 : ℕ) := by norm_num
              _ ≤ (m : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) h3 3
          have hSmR : (S : ℝ) ≤ m := by exact_mod_cast hSm.le
          calc 8 * (S : ℝ) * (2 : ℝ) ^ w ≤ (m : ℝ) ^ (3 : ℕ) * (m : ℝ) * (m : ℝ) := by gcongr
            _ = (m : ℝ) ^ (5 : ℕ) := by ring
        calc Real.log (8 * (S : ℝ) * (2 : ℝ) ^ w)
            ≤ Real.log ((m : ℝ) ^ (5 : ℕ)) := Real.log_le_log (by positivity) hle
          _ = 5 * Real.log m := by rw [Real.log_pow]; push_cast; rfl
      have hk_lo_S : 4 * (t : ℝ) * Real.log (8 * (S : ℝ) * (2 : ℝ) ^ w) ≤ k := by
        nlinarith only [hk_lo, hlog8Sw, ht_pos]
      -- Assume for contradiction that `S` violates the lower bound
      by_contra hlt
      push Not at hlt
      have hS_pos : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
      -- Raise `S < m ^ (2/t) * k ^ (1 - 2/t) / (cDS^w * log m)` to the `(t / 2)`-th power
      have hpow_lt := Real.rpow_lt_rpow hS_pos.le hlt (show (0 : ℝ) < (t : ℝ) / 2 by positivity)
      have hrhs_pow :
          ((m : ℝ) ^ (2 / (t : ℝ)) * (k : ℝ) ^ (1 - 2 / (t : ℝ)) /
              (cDS ^ w * Real.log m)) ^ ((t : ℝ) / 2) =
          (m : ℝ) * (k : ℝ) ^ ((t : ℝ) / 2 - 1) /
            ((cDS ^ w) ^ ((t : ℝ) / 2) * (Real.log m) ^ ((t : ℝ) / 2)) := by
        rw [Real.div_rpow (by positivity) (by unfold cDS; positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by unfold cDS; positivity) (by positivity),
          ← Real.rpow_mul hm_pos.le, ← Real.rpow_mul (by positivity)]
        have he1 : 2 / (t : ℝ) * ((t : ℝ) / 2) = 1 := by field_simp
        have he2 : (1 - 2 / (t : ℝ)) * ((t : ℝ) / 2) = (t : ℝ) / 2 - 1 := by field_simp
        rw [he1, he2, Real.rpow_one]
      rw [hrhs_pow] at hpow_lt
      have hm_gt : (cDS ^ w) ^ ((t : ℝ) / 2) * (S : ℝ) * Real.log m *
          ((S : ℝ) * Real.log m / k) ^ ((t : ℝ) / 2 - 1) < m := by
        have hden_pos : 0 < (cDS ^ w) ^ ((t : ℝ) / 2) * (Real.log m) ^ ((t : ℝ) / 2) := by
          unfold cDS; positivity
        have hmul := (lt_div_iff₀ hden_pos).mp hpow_lt
        have hkpow_pos : 0 < (k : ℝ) ^ ((t : ℝ) / 2 - 1) := by positivity
        have h1 : (S : ℝ) ^ ((t : ℝ) / 2) * ((cDS ^ w) ^ ((t : ℝ) / 2) *
              (Real.log m) ^ ((t : ℝ) / 2)) / (k : ℝ) ^ ((t : ℝ) / 2 - 1) < m := by
          rw [div_lt_iff₀ hkpow_pos]; exact hmul
        refine lt_of_eq_of_lt ?_ h1
        have hSsplit : (S : ℝ) ^ ((t : ℝ) / 2) = (S : ℝ) * (S : ℝ) ^ ((t : ℝ) / 2 - 1) := by
          calc (S : ℝ) ^ ((t : ℝ) / 2) = (S : ℝ) ^ (1 + ((t : ℝ) / 2 - 1)) := by congr 1; ring
            _ = (S : ℝ) ^ (1 : ℝ) * (S : ℝ) ^ ((t : ℝ) / 2 - 1) := Real.rpow_add hS_pos _ _
            _ = (S : ℝ) * (S : ℝ) ^ ((t : ℝ) / 2 - 1) := by rw [Real.rpow_one]
        have hLsplit : (Real.log m) ^ ((t : ℝ) / 2) =
            Real.log m * (Real.log m) ^ ((t : ℝ) / 2 - 1) := by
          calc (Real.log m) ^ ((t : ℝ) / 2)
              = (Real.log m) ^ (1 + ((t : ℝ) / 2 - 1)) := by congr 1; ring
            _ = (Real.log m) ^ (1 : ℝ) * (Real.log m) ^ ((t : ℝ) / 2 - 1) :=
                Real.rpow_add (by linarith only [hlogm_ge1]) _ _
            _ = Real.log m * (Real.log m) ^ ((t : ℝ) / 2 - 1) := by rw [Real.rpow_one]
        rw [hSsplit, hLsplit, Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow hS_pos.le (by linarith only [hlogm_ge1])]
        ring
      -- Show `max 1 (S * log S / k) ≤ S * log m / k` and `cRemote^(t*w) * 256 ≤ (cDS^w)^(t/2)`
      have hmax_le : max 1 ((S : ℝ) * Real.log S / k) ≤ (S : ℝ) * Real.log m / k := by
        refine max_le ?_ ?_
        · rw [le_div_iff₀ (by positivity), one_mul]
          have hk_SwR : (k : ℝ) ≤ (S : ℝ) * w := by exact_mod_cast hk_le_Sw
          have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
          nlinarith only [hk_SwR, hlogm_gt_w, hS_pos, hw1]
        · have hlog : Real.log S ≤ Real.log m :=
            Real.log_le_log hS_pos (by exact_mod_cast hSm.le)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hS_pos.le)
            (by positivity)
      have hcRemote_le : cRemote ^ (t * w) / (1 / 4 : ℝ) ^ 4 ≤ (cDS ^ w) ^ ((t : ℝ) / 2) := by
        have h4 : (1 / 4 : ℝ) ^ 4 = ((2 : ℝ) ^ (8 : ℕ))⁻¹ := by norm_num
        rw [h4, div_inv_eq_mul]
        have hcDS_eq : (cDS ^ w) ^ ((t : ℝ) / 2) = (2 : ℝ) ^ (450 * (t * w)) := by
          unfold cDS
          rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          have heq : ((900 * w : ℕ) : ℝ) * ((t : ℝ) / 2) = ((450 * (t * w) : ℕ) : ℝ) := by
            push_cast; ring
          rw [heq, Real.rpow_natCast]
        rw [hcDS_eq]
        unfold cRemote
        rw [← pow_mul, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
      have hm_ge_thm1 : cRemote ^ (t * w) * (S : ℝ) * Real.log S *
          (max 1 ((S : ℝ) * Real.log S / k)) ^ ((t : ℝ) / 2 - 1) / (1 / 4 : ℝ) ^ 4 ≤ m := by
        have hlogS_le : Real.log S ≤ Real.log m :=
          Real.log_le_log hS_pos (by exact_mod_cast hSm.le)
        have hlogS_nn : 0 ≤ Real.log S := Real.log_nonneg (by exact_mod_cast (show 1 ≤ S by omega))
        calc cRemote ^ (t * w) * (S : ℝ) * Real.log S *
              (max 1 ((S : ℝ) * Real.log S / k)) ^ ((t : ℝ) / 2 - 1) / (1 / 4 : ℝ) ^ 4
            = (cRemote ^ (t * w) / (1 / 4 : ℝ) ^ 4) * (S : ℝ) * Real.log S *
                (max 1 ((S : ℝ) * Real.log S / k)) ^ ((t : ℝ) / 2 - 1) := by ring
          _ ≤ (cDS ^ w) ^ ((t : ℝ) / 2) * (S : ℝ) * Real.log m *
                ((S : ℝ) * Real.log m / k) ^ ((t : ℝ) / 2 - 1) := by
              have h1 := Real.rpow_le_rpow (by positivity) hmax_le
                (show (0 : ℝ) ≤ (t : ℝ) / 2 - 1 by linarith only [ht2R])
              have h2 : (0 : ℝ) ≤ (cDS ^ w) ^ ((t : ℝ) / 2) := by unfold cDS; positivity
              gcongr
          _ ≤ m := hm_gt.le
      -- Apply Theorem 1 at `ε = 1 / 4` to obtain a string `b ∈ D.support` outside `range ds.query`
      obtain ⟨cert, hsound, hprob⟩ := thm_main_odd_arity_of_almost_indep hS2 ht hw (by omega)
        (by simp) hk_lo_S (ε := 1 / 4) (by norm_num) (by norm_num) hη hη_le hD ds.query hm_ge_thm1
      have hprob_pos : 0 < (D.toOuterMeasure {b | cert b}).toReal := by
        have hS50 : (2 : ℝ) ≤ (S : ℝ) ^ 50 := by
          calc (2 : ℝ) ≤ S := by exact_mod_cast hS2
            _ = (S : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (S : ℝ) ^ 50 := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ S by omega))
                (by omega)
        have hinv : 1 / (S : ℝ) ^ 50 ≤ 1 / 2 :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) hS50
        linarith only [hprob, hinv]
      have hex_b : ∃ b ∈ D.support, cert b := by
        by_contra hnone
        push Not at hnone
        have hzero : (D.toOuterMeasure {b | cert b}).toReal = 0 := by
          rw [toOuterMeasure_toReal_eq_sum_ite]
          refine sum_eq_zero fun b _ ↦ ?_
          by_cases hcb : cert b
          · have hnot : b ∉ D.support := fun hs ↦ hnone b hs hcb
            rw [PMF.mem_support_iff, not_not] at hnot
            simp [hnot]
          · simp [hcb]
        linarith only [hprob_pos, hzero]
      obtain ⟨b, hb_supp, hcb⟩ := hex_b
      obtain ⟨x, hx⟩ := hcov b hb_supp
      have hdist := hsound b hcb x
      rw [hx, relHammingDist_self] at hdist
      linarith only [hdist]

/-! ### Limited-Independence Data Structure Lower Bound (`main.tex:655`) -/

/-- **Limited-Independence Static Data Structure Lower Bound (`main.tex:655`, matching
[KPI25, Theorem 1, Item 2])**:
For even query time `t = 2 * q ≥ 2`, word length `w ≥ 1`, and an exact `(2 * p)`-wise independent
distribution `D` (`p ≥ 1`) supported on rows of `f : Fin N → Fin m → Bool`, ANY space-`S`,
time-`2 * q`, word-length-`w` static cell-probe data structure solving `f` satisfies
the limited-independence stretch bound matching `main.tex:655`
(equivalently, `S ≥ Ω_{q, w, p}(m ^ (1 / (t * (1 / 2 + 2 / ℓ))))` with `ℓ = 2 * p`). -/
theorem thm_data_structure_lb_smaller_independence {N m S q w p : ℕ}
    {f : Fin N → Fin m → Bool} {D : PMF (Fin m → Bool)}
    (hq : 1 ≤ q) (hw : 1 ≤ w) (hm : 0 < m) (hp : 1 ≤ p)
    (hD : IsKWiseIndependent (2 * p) D)
    (hsupp : ∀ b ∈ D.support, ∃ i : Fin N, f i = b)
    (ds : StaticCellProbeDS f S (2 * q) w)
    (hS : 1 ≤ S)
    (h8 : 16 * q ≤ 2 * q * S * w) :
    (m : ℝ) <
      32 * ((2 * q * S * w : ℕ) : ℝ) ^ q * (p : ℝ) *
        (1 / (4 : ℝ) ^ (2 * q * w + 1)) ^ (-2 : ℤ) *
        (1 / (2 * (4 : ℝ) ^ (2 * q * w))) ^ (-(1 / (p : ℝ))) *
        ((2 * q * S * w : ℕ) : ℝ) ^ ((2 * (q : ℝ)) / (p : ℝ)) := by
  classical
  by_contra hge
  push Not at hge
  let M := 2 * q * S * w
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  obtain ⟨Ctilde, schemes, _, hrange, hred⟩ :=
    lemma_xor_reduction_of_hamming hw hS hm (by simp) ds.query
  let ε' : ℝ := 1 / (4 : ℝ) ^ (2 * q * w + 1)
  let δ : ℝ := 1 / (2 * (4 : ℝ) ^ (2 * q * w))
  have hε'_pos : 0 < ε' := by dsimp only [ε']; positivity
  have hε'_le1 : ε' ≤ 1 := by
    dsimp only [ε']
    exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le1 : δ ≤ 1 := by
    dsimp only [δ]
    have h1 : (1 : ℝ) ≤ 2 * (4 : ℝ) ^ (2 * q * w) := by
      have : (1 : ℝ) ≤ (4 : ℝ) ^ (2 * q * w) := one_le_pow₀ (by norm_num)
      linarith only [this]
    exact div_le_one_of_le₀ h1 (by positivity)
  have hm_each : 32 * ((M : ℝ) / (2 * (q : ℝ))) ^ q * (p : ℝ) * ε' ^ (-2 : ℤ) *
      δ ^ (-(1 / (p : ℝ))) * (M : ℝ) ^ ((2 * (q : ℝ)) / (p : ℝ)) ≤ m := by
    have hdiv_le : ((M : ℝ) / (2 * (q : ℝ))) ^ q ≤ (M : ℝ) ^ q := by
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (show 1 ≤ 2 * q by omega))
    have hstep : 32 * ((M : ℝ) / (2 * (q : ℝ))) ^ q * (p : ℝ) * ε' ^ (-2 : ℤ) *
        δ ^ (-(1 / (p : ℝ))) * (M : ℝ) ^ ((2 * (q : ℝ)) / (p : ℝ)) ≤
        32 * (M : ℝ) ^ q * (p : ℝ) * ε' ^ (-2 : ℤ) *
        δ ^ (-(1 / (p : ℝ))) * (M : ℝ) ^ ((2 * (q : ℝ)) / (p : ℝ)) := by
      have h1 : 0 ≤ ε' ^ (-2 : ℤ) := by rw [_root_.zpow_neg, zpow_two]; positivity
      gcongr
    exact hstep.trans hge
  have hcert_each : ∀ ℓ : Fin (4 ^ (2 * q * w)),
      ∃ cert_ℓ : (Fin m → Bool) → Prop,
        (∀ b, cert_ℓ b → (schemes ℓ).val b ≤ ε') ∧
        (D.toOuterMeasure {b | ¬cert_ℓ b}).toReal ≤ δ := by
    intro ℓ
    obtain ⟨hsound, hprob⟩ := thm_refute_even_smaller_independence hq h8 hm hp hε'_pos hε'_le1
      hδ_pos hδ_le1 hD (schemes ℓ) hm_each
    let Cℓ : (Fin m → Bool) → Prop := fun b ↦
      ((evenKikuchiReweighted (schemes ℓ) (2 * q) b) ^ (2 * p)).trace < (ε' / 2) ^ (2 * p)
    refine ⟨Cℓ, hsound, ?_⟩
    have hcomp : (D.toOuterMeasure {b | Cℓ b}).toReal +
        (D.toOuterMeasure {b | ¬Cℓ b}).toReal = 1 := by
      simpa [Set.compl_def] using toOuterMeasure_toReal_add_compl D {b | Cℓ b}
    linarith only [hcomp, hprob]
  choose cert_each hsound_each hfail_each using hcert_each
  let cert : (Fin m → Bool) → Prop := fun b ↦ ∀ ℓ, cert_each ℓ b
  have hsub : {b | ¬cert b} ⊆
      ⋃ ℓ ∈ (univ : Finset (Fin (4 ^ (2 * q * w)))), {b | ¬cert_each ℓ b} := by
    intro b hb
    simp only [Set.mem_ofPred_eq, cert, not_forall] at hb
    obtain ⟨ℓ, hℓ⟩ := hb
    exact Set.mem_biUnion (mem_univ ℓ) hℓ
  have hfail_tot : (D.toOuterMeasure {b | ¬cert b}).toReal ≤ 1 / 2 := by
    have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top D _) (D.toOuterMeasure.mono hsub)
    have hunion := pmf_prob_biUnion_le D (univ : Finset (Fin (4 ^ (2 * q * w))))
      (fun ℓ ↦ {b | ¬cert_each ℓ b})
    calc (D.toOuterMeasure {b | ¬cert b}).toReal
        ≤ ∑ ℓ : Fin (4 ^ (2 * q * w)), (D.toOuterMeasure {b | ¬cert_each ℓ b}).toReal :=
          hmono.trans hunion
      _ ≤ ∑ _ℓ : Fin (4 ^ (2 * q * w)), δ := sum_le_sum fun ℓ _ ↦ hfail_each ℓ
      _ = (4 : ℝ) ^ (2 * q * w) * (1 / (2 * (4 : ℝ) ^ (2 * q * w))) := by
          simp [sum_const, δ]
      _ = 1 / 2 := by field_simp
  have hcomp : (D.toOuterMeasure {b | cert b}).toReal +
      (D.toOuterMeasure {b | ¬cert b}).toReal = 1 := by
    simpa [Set.compl_def] using toOuterMeasure_toReal_add_compl D {b | cert b}
  have hpos : 0 < (D.toOuterMeasure {b | cert b}).toReal := by linarith only [hcomp, hfail_tot]
  have hex_b : ∃ b ∈ D.support, cert b := by
    by_contra hnone
    push Not at hnone
    have hzero : (D.toOuterMeasure {b | cert b}).toReal = 0 := by
      rw [toOuterMeasure_toReal_eq_sum_ite]
      refine sum_eq_zero fun b _ ↦ ?_
      by_cases hcb : cert b
      · have hnot : b ∉ D.support := fun hs ↦ hnone b hs hcb
        rw [PMF.mem_support_iff, not_not] at hnot
        simp [hnot]
      · simp [hcb]
    linarith only [hpos, hzero]
  obtain ⟨b, hb_supp, hcb⟩ := hex_b
  obtain ⟨i, rfl⟩ := hsupp b hb_supp
  have hmem_range : f i ∈ Set.range Ctilde :=
    hrange ⟨ds.init i, funext fun j ↦ ds.correct i j⟩
  obtain ⟨y, hy⟩ := hmem_range
  have hdist : relHammingDist (Ctilde y) (f i) ≤ 1 / 2 - 1 / 3 := by
    rw [hy, relHammingDist_self]; norm_num
  obtain ⟨ℓ, hval_ge⟩ := hred (f i) y (1 / 3) (by norm_num) hdist
  have hval_le := hsound_each ℓ (f i) (hcb ℓ)
  have hlt_ε' : ε' < (1 / 3 : ℝ) / (4 : ℝ) ^ (2 * q * w) := by
    dsimp only [ε']
    rw [pow_succ, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hpos4 : (0 : ℝ) < (4 : ℝ) ^ (2 * q * w) := by positivity
    linarith only [hpos4]
  linarith only [hval_ge, hval_le, hlt_ε']

end Papers.arxiv_2507_22265
