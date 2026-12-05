module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khaled Jawhar, Evangelos Kranakis, "Linear
   Search for Capturing an Oblivious Mobile Target in the Sender/Receiver Model",
   arXiv:2508.04870, https://arxiv.org/abs/2508.04870. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2508_04870.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ZigZag Till Meeting Algorithm (Section 2.1.2, Algorithm 2 & Theorem 2)

Formalization of Algorithm 2 (`ZigZagTillMeeting`, `main.tex:268-319`) and Theorem 2
(`\label{thm:ZigZagTillMeetingAlgorithm}`, `main.tex:320-370`) from Khaled Jawhar and
Evangelos Kranakis, *Linear Search for Capturing an Oblivious Mobile Target in the
Sender/Receiver Model* (`arXiv:2508.04870`).

## Main definitions

- `zigZagPoly`, `zigZagDenom`, `zigZagBound`: optimizer quintic Equation `(5)` and claimed
  bound Equation `(4)`.
- `zigZagMeetPos`, `zigZagMeetTime`: meeting points `y_m` (`main.tex:318`) and meeting times
  `T_m` for the turnpoint sequence `x_k = a^k` (`main.tex:346-350`).
- `zigZagPreS`, `zigZagPreR`: genuine `1`-Lipschitz pre-detection trajectories of Algorithm 2.

## Main results

- `hasDerivAt_zigZagBound`, `zigZagPoly_exists_unique_pos_root`, `zigZagPoly_root_gt_one_iff`:
  existence, uniqueness, derivative characterization, and `a > 1 ↔ v < 1/3` equivalence for
  Equation `(5)`.
- `zigZagTillMeeting_right_upper_bound`: sound positive theorem proving that for `0 ≤ v < 1/3`,
  optimal `a > 1`, and right-side targets with `d ≥ 1`, Algorithm 2 achieves competitive ratio
  at most `zigZagBound v a`.
- `zigZagTillMeeting_theorem_refuted`, `zigZagTillMeeting_theorem_refuted_large_dist`:
  **Case-2 formal refutations** of Theorem 2,
  showing that at `v = 0` (satisfying `0 ≤ v < 1/3`) and left-side targets (both concrete
  `d = 101 / 100` and arbitrarily large `d ≥ D`), every causal `1`-Lipschitz execution of
  Algorithm 2 exceeds `zigZagBound 0 a` (approaching `≈ 8.6155 > 7.1266`).
-/

namespace Papers.arxiv_2508_04870

public section

/-- Optimizer quintic polynomial `(1 + v) a⁵ + 8 v a² + (11 v - 5) a + 4(v - 1)` from
Equation `(5)` of Theorem 2 (`main.tex:330`). -/
@[expose] def zigZagPoly (v a : ℝ) : ℝ :=
  (1 + v) * a ^ 5 + 8 * v * a ^ 2 + (11 * v - 5) * a + 4 * (v - 1)

/-- Denominator `a⁴ + v a⁴ + 2 a v + v - 1` of the ZigZag bound (`main.tex:325`). -/
@[expose] def zigZagDenom (v a : ℝ) : ℝ :=
  a ^ 4 + v * a ^ 4 + 2 * a * v + v - 1

/-- Claimed upper bound `1 + 2 (a⁵ + a⁴) / (a⁴ + v a⁴ + 2 a v + v - 1)` from Equation `(4)`
of Theorem 2 (`main.tex:325`). -/
@[expose] noncomputable def zigZagBound (v a : ℝ) : ℝ :=
  1 + 2 * (a ^ 5 + a ^ 4) / zigZagDenom v a

theorem zigZagDenom_pos {v a : ℝ} (hv : 0 ≤ v) (ha : 1 < a) : 0 < zigZagDenom v a := by
  unfold zigZagDenom
  have ha4 : 1 < a ^ 4 := one_lt_pow₀ ha (by norm_num)
  nlinarith

/-- Exact derivative of `zigZagBound v` (`main.tex:364-368`):
`f'(a) = 2 a³ * zigZagPoly v a / (zigZagDenom v a)²`. -/
theorem hasDerivAt_zigZagBound (v a : ℝ) (hden : zigZagDenom v a ≠ 0) :
    HasDerivAt (zigZagBound v)
      (2 * a ^ 3 * zigZagPoly v a / zigZagDenom v a ^ 2) a := by
  have hnum : HasDerivAt (fun x ↦ 2 * (x ^ 5 + x ^ 4))
      (2 * (5 * a ^ 4 + 4 * a ^ 3)) a := by
    have h5 : HasDerivAt (fun x : ℝ ↦ x ^ 5) (5 * a ^ 4) a := by
      simpa using hasDerivAt_pow 5 a
    have h4 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * a ^ 3) a := by
      simpa using hasDerivAt_pow 4 a
    exact (h5.add h4).const_mul 2
  have hden' : HasDerivAt (zigZagDenom v) (4 * (1 + v) * a ^ 3 + 2 * v) a := by
    have h4 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * a ^ 3) a := by
      simpa using hasDerivAt_pow 4 a
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 4 + v * x ^ 4) (4 * a ^ 3 + v * (4 * a ^ 3)) a :=
      h4.add (h4.const_mul v)
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x * v) (2 * 1 * v) a :=
      ((hasDerivAt_id a).const_mul 2).mul_const v
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 4 + v * x ^ 4 + 2 * x * v + v - 1)
        (4 * a ^ 3 + v * (4 * a ^ 3) + 2 * 1 * v + 0 - 0) a :=
      (((h1.add h2).add (hasDerivAt_const a v)).sub (hasDerivAt_const a 1))
    have hEq : (4 * a ^ 3 + v * (4 * a ^ 3) + 2 * 1 * v + 0 - 0 : ℝ) =
        4 * (1 + v) * a ^ 3 + 2 * v := by ring
    rwa [hEq] at h3
  have hq : HasDerivAt (zigZagBound v)
      (((2 * (5 * a ^ 4 + 4 * a ^ 3)) * zigZagDenom v a -
        2 * (a ^ 5 + a ^ 4) * (4 * (1 + v) * a ^ 3 + 2 * v)) / zigZagDenom v a ^ 2) a := by
    have hfn : zigZagBound v = fun x ↦ 1 + 2 * (x ^ 5 + x ^ 4) / zigZagDenom v x := rfl
    rw [hfn]
    exact (hasDerivAt_const_add_iff (1 : ℝ)).mpr (hnum.div hden' hden)
  have hEq :
      ((2 * (5 * a ^ 4 + 4 * a ^ 3)) * zigZagDenom v a -
        2 * (a ^ 5 + a ^ 4) * (4 * (1 + v) * a ^ 3 + 2 * v)) / zigZagDenom v a ^ 2 =
      2 * a ^ 3 * zigZagPoly v a / zigZagDenom v a ^ 2 := by
    simp only [zigZagPoly, zigZagDenom]
    ring
  rwa [hEq] at hq

/-- For `0 ≤ v < 1`, the quintic `zigZagPoly v` has a unique positive real root. -/
theorem zigZagPoly_exists_unique_pos_root {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    ∃! a : ℝ, 0 < a ∧ zigZagPoly v a = 0 := by
  have hcont : ContinuousOn (zigZagPoly v) (Set.Icc 0 2) := by
    unfold zigZagPoly
    fun_prop
  have h0 : zigZagPoly v 0 < 0 := by unfold zigZagPoly; linarith
  have h2 : 0 < zigZagPoly v 2 := by unfold zigZagPoly; linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (zigZagPoly v 0) (zigZagPoly v 2) := ⟨h0.le, h2.le⟩
  obtain ⟨a, ha_mem, ha_root⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2) hcont hmem
  have ha_pos : 0 < a := by
    rcases eq_or_lt_of_le ha_mem.1 with hzero | hpos
    · rw [← hzero] at ha_root; linarith
    · exact hpos
  refine ⟨a, ⟨ha_pos, ha_root⟩, ?_⟩
  intro b ⟨hb_pos, hb_root⟩
  by_contra hne
  have hkey : ∀ x y : ℝ, 0 < x → x < y → zigZagPoly v x = 0 → zigZagPoly v y = 0 → False := by
    intro x y hx hxy hpx hpy
    have hy : 0 < y := lt_trans hx hxy
    have hx4 : x ^ 4 < y ^ 4 := by gcongr
    have hL : (1 + v) * x ^ 4 + 8 * v * x + (11 * v - 5) <
        (1 + v) * y ^ 4 + 8 * v * y + (11 * v - 5) := by nlinarith
    have hEx : (1 + v) * x ^ 4 + 8 * v * x + (11 * v - 5) = 4 * (1 - v) / x := by
      rw [eq_div_iff hx.ne']
      unfold zigZagPoly at hpx
      linarith
    have hEy : (1 + v) * y ^ 4 + 8 * v * y + (11 * v - 5) = 4 * (1 - v) / y := by
      rw [eq_div_iff hy.ne']
      unfold zigZagPoly at hpy
      linarith
    rw [hEx, hEy] at hL
    have hR : 4 * (1 - v) / y < 4 * (1 - v) / x :=
      div_lt_div_of_pos_left (by linarith) hx hxy
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hkey b a hb_pos hlt hb_root ha_root
  · exact hkey a b ha_pos hgt ha_root hb_root

/-- For `0 ≤ v < 1` and the unique positive root `a` of `zigZagPoly v`, we have `a > 1`
if and only if `v < 1 / 3` (`main.tex:369`). -/
theorem zigZagPoly_root_gt_one_iff {v a : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1)
    (ha0 : 0 < a) (hroot : zigZagPoly v a = 0) :
    1 < a ↔ v < 1 / 3 := by
  have hEq : (1 + v) * a ^ 4 + 8 * v * a + (11 * v - 5) = 4 * (1 - v) / a := by
    rw [eq_div_iff ha0.ne']
    unfold zigZagPoly at hroot
    linarith
  constructor
  · intro ha1
    have ha4 : (1 : ℝ) < a ^ 4 := one_lt_pow₀ ha1 (by norm_num)
    have hL : (1 + v) * 1 ^ 4 + 8 * v * 1 + (11 * v - 5) <
        (1 + v) * a ^ 4 + 8 * v * a + (11 * v - 5) := by nlinarith
    have hR : 4 * (1 - v) / a < 4 * (1 - v) / 1 :=
      div_lt_div_of_pos_left (by linarith) zero_lt_one ha1
    rw [hEq] at hL
    linarith
  · intro hv3
    by_contra hle
    push Not at hle
    have ha4 : a ^ 4 ≤ 1 := pow_le_one₀ ha0.le hle
    have hL : (1 + v) * a ^ 4 + 8 * v * a + (11 * v - 5) ≤
        (1 + v) * 1 ^ 4 + 8 * v * 1 + (11 * v - 5) := by nlinarith
    have hR : 4 * (1 - v) / 1 ≤ 4 * (1 - v) / a :=
      div_le_div_of_nonneg_left (by linarith) ha0 hle
    rw [hEq] at hL
    linarith

/-- Key algebraic dominance: for `0 ≤ v < 1/3` and `a > 1` with `zigZagPoly v a = 0`,
`2 v (a⁵ + a⁴) < zigZagDenom v a` (so `zigZagBound v a < 1 + 1/v` for `v > 0`). -/
theorem zigZagBound_mul_speed_le {v a : ℝ} (hv0 : 0 ≤ v) (hv3 : v < 1 / 3) (ha1 : 1 < a)
    (hroot : zigZagPoly v a = 0) :
    2 * v * (a ^ 5 + a ^ 4) < zigZagDenom v a := by
  have ht : 0 < a - 1 := sub_pos.mpr ha1
  have hid :
      2 * (zigZagDenom v a - 2 * v * (a ^ 5 + a ^ 4)) + (a - 1) * zigZagPoly v a =
        (12 - 20 * v) * (a - 1) ^ 2 + (18 - 30 * v) * (a - 1) ^ 3 +
        12 * (1 - v) * (a - 1) ^ 4 + (5 + v) * (a - 1) ^ 5 +
        (1 + v) * (a - 1) ^ 6 := by
    unfold zigZagDenom zigZagPoly
    ring
  rw [hroot, mul_zero, add_zero] at hid
  have hc2 : 0 < 12 - 20 * v := by linarith
  have hc3 : 0 < 18 - 30 * v := by linarith
  have hc4 : 0 < 1 - v := by linarith
  have hpos : 0 < (12 - 20 * v) * (a - 1) ^ 2 + (18 - 30 * v) * (a - 1) ^ 3 +
      12 * (1 - v) * (a - 1) ^ 4 + (5 + v) * (a - 1) ^ 5 + (1 + v) * (a - 1) ^ 6 := by
    positivity
  linarith

/-- Meeting point `y_m` after `m` iterations of Algorithm 2 (`main.tex:318`), using the
turnpoint sequence `x_k = a^k` from the proof (`main.tex:346-350`):
`y_0 = 0`, `y_{m+1} = a^(2m+1) - a^(2m) - y_m`. -/
@[expose] def zigZagMeetPos (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => a ^ (2 * m + 1) - a ^ (2 * m) - zigZagMeetPos a m

/-- Elapsed time `T_m` at the `m`-th meeting point `y_m` of Algorithm 2:
`T_0 = 0`, `T_{m+1} = T_m + a^(2m) + a^(2m+1)`. -/
@[expose] def zigZagMeetTime (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => zigZagMeetTime a m + a ^ (2 * m) + a ^ (2 * m + 1)

/-- Closed form `y_m = (a - 1) (a^(2m) - (-1)^m) / (a² + 1)`. -/
theorem zigZagMeetPos_closed (a : ℝ) (m : ℕ) :
    zigZagMeetPos a m = (a - 1) * (a ^ (2 * m) - (-1 : ℝ) ^ m) / (a ^ 2 + 1) := by
  have hden : a ^ 2 + 1 ≠ 0 := by positivity
  induction m with
  | zero => simp [zigZagMeetPos]
  | succ m ih =>
    simp only [zigZagMeetPos, ih]
    field_simp [hden]
    ring

/-- Closed form `T_m = (a^(2m) - 1) / (a - 1)` for `a ≠ 1`. -/
theorem zigZagMeetTime_closed {a : ℝ} (ha : a ≠ 1) (m : ℕ) :
    zigZagMeetTime a m = (a ^ (2 * m) - 1) / (a - 1) := by
  have hden : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  induction m with
  | zero => simp [zigZagMeetTime]
  | succ m ih =>
    simp only [zigZagMeetTime, ih]
    field_simp [hden]
    ring

theorem zigZagMeetPos_nonneg {a : ℝ} (ha : 1 < a) (m : ℕ) : 0 ≤ zigZagMeetPos a m := by
  rw [zigZagMeetPos_closed]
  have hden : 0 < a ^ 2 + 1 := by positivity
  have hpow : (1 : ℝ) ≤ a ^ (2 * m) := one_le_pow₀ ha.le
  have hsign : (-1 : ℝ) ^ m ≤ 1 := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, pow_mul]; norm_num
    · rw [pow_succ, pow_mul]; norm_num
  exact div_nonneg (mul_nonneg (sub_pos.mpr ha).le (by linarith)) hden.le

theorem zigZagMeetPos_lt_turnR {a : ℝ} (ha : 1 < a) (m : ℕ) :
    zigZagMeetPos a m < a ^ (2 * m + 1) := by
  rw [zigZagMeetPos_closed]
  have hden : 0 < a ^ 2 + 1 := by positivity
  rw [div_lt_iff₀ hden]
  have hpow : (1 : ℝ) ≤ a ^ (2 * m) := one_le_pow₀ ha.le
  have hsign : (-1 : ℝ) ≤ (-1 : ℝ) ^ m := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, pow_mul]; norm_num
    · rw [pow_succ, pow_mul]; norm_num
  have hstep : (a - 1) * (a ^ (2 * m) - (-1 : ℝ) ^ m) ≤ (a - 1) * (a ^ (2 * m) + 1) := by
    nlinarith
  have hstep2 : (a - 1) * (a ^ (2 * m) + 1) < a ^ (2 * m + 1) * (a ^ 2 + 1) := by
    have hpow' : a ^ (2 * m + 1) = a ^ (2 * m) * a := pow_succ a (2 * m)
    rw [hpow']
    have hdiff : a ^ (2 * m) * a * (a ^ 2 + 1) - (a - 1) * (a ^ (2 * m) + 1) =
        a ^ (2 * m) * (a ^ 3 + 1) - (a - 1) := by ring
    have ha3 : a - 1 < a ^ 3 + 1 := by nlinarith [sq_nonneg (a - 1)]
    have hmul : (a ^ 3 + 1) ≤ a ^ (2 * m) * (a ^ 3 + 1) := by
      have : (0 : ℝ) < a ^ 3 + 1 := by positivity
      nlinarith
    linarith
  linarith

private theorem zigZagMeetTime_sub_pos_mul {a : ℝ} (ha : 1 < a) (m : ℕ) :
    (a ^ 4 - 1) * (zigZagMeetTime a m - zigZagMeetPos a m) =
      2 * (a ^ 2 + a) * a ^ (2 * m) -
        ((a ^ 3 + a ^ 2 + a + 1) - (-1 : ℝ) ^ m * (a ^ 3 - a ^ 2 - a + 1)) := by
  rw [zigZagMeetTime_closed ha.ne', zigZagMeetPos_closed]
  have h1 : a - 1 ≠ 0 := (sub_pos.mpr ha).ne'
  have h2 : a ^ 2 + 1 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

private theorem zigZagMeetTime_add_pos_mul {a : ℝ} (ha : 1 < a) (m : ℕ) :
    (a ^ 4 - 1) * (zigZagMeetTime a m + zigZagMeetPos a m) =
      2 * (a ^ 3 + 1) * a ^ (2 * m) -
        ((a ^ 3 + a ^ 2 + a + 1) + (-1 : ℝ) ^ m * (a ^ 3 - a ^ 2 - a + 1)) := by
  rw [zigZagMeetTime_closed ha.ne', zigZagMeetPos_closed]
  have h1 : a - 1 ≠ 0 := (sub_pos.mpr ha).ne'
  have h2 : a ^ 2 + 1 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

/-- Pre-detection breakpoint times for `S` in Algorithm 2:
`τS (2 m) = T_m`, `τS (2 m + 1) = T_m + y_m + a^(2 m)`. -/
@[expose] def zigZagTimeS (a : ℝ) (k : ℕ) : ℝ :=
  if k % 2 = 0 then zigZagMeetTime a (k / 2)
  else zigZagMeetTime a (k / 2) + zigZagMeetPos a (k / 2) + a ^ (2 * (k / 2))

/-- Pre-detection breakpoint times for `R` in Algorithm 2:
`τR (2 m) = T_m`, `τR (2 m + 1) = T_m + a^(2 m + 1) - y_m`. -/
@[expose] def zigZagTimeR (a : ℝ) (k : ℕ) : ℝ :=
  if k % 2 = 0 then zigZagMeetTime a (k / 2)
  else zigZagMeetTime a (k / 2) + a ^ (2 * (k / 2) + 1) - zigZagMeetPos a (k / 2)

private theorem zigZagTimeS_even (a : ℝ) (m : ℕ) :
    zigZagTimeS a (2 * m) = zigZagMeetTime a m := by
  simp [zigZagTimeS]

private theorem zigZagTimeS_odd (a : ℝ) (m : ℕ) :
    zigZagTimeS a (2 * m + 1) = zigZagMeetTime a m + zigZagMeetPos a m + a ^ (2 * m) := by
  simp [zigZagTimeS, Nat.mul_add_div (by norm_num : 0 < 2)]

private theorem zigZagTimeR_even (a : ℝ) (m : ℕ) :
    zigZagTimeR a (2 * m) = zigZagMeetTime a m := by
  simp [zigZagTimeR]

private theorem zigZagTimeR_odd (a : ℝ) (m : ℕ) :
    zigZagTimeR a (2 * m + 1) = zigZagMeetTime a m + a ^ (2 * m + 1) - zigZagMeetPos a m := by
  simp [zigZagTimeR, Nat.mul_add_div (by norm_num : 0 < 2)]

private theorem zigZagMeetTime_unbounded {a : ℝ} (ha : 1 < a) :
    ∀ t : ℝ, ∃ m : ℕ, t ≤ zigZagMeetTime a m := by
  intro t
  have hstep : ∀ m : ℕ, (2 * m : ℝ) ≤ zigZagMeetTime a m := by
    intro m
    induction m with
    | zero => simp [zigZagMeetTime]
    | succ m ih =>
      simp only [zigZagMeetTime]
      have h1 : (1 : ℝ) ≤ a ^ (2 * m) := one_le_pow₀ ha.le
      have h2 : (1 : ℝ) ≤ a ^ (2 * m + 1) := one_le_pow₀ ha.le
      push_cast
      linarith
  obtain ⟨m, hm⟩ := exists_nat_gt t
  exact ⟨m, le_trans (by linarith) (hstep m)⟩

private theorem zigZagTimeS_strictMono {a : ℝ} (ha : 1 < a) : StrictMono (zigZagTimeS a) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, zigZagTimeS_even, zigZagTimeS_odd]
    have hy := zigZagMeetPos_nonneg ha m
    have hp : (0 : ℝ) < a ^ (2 * m) := pow_pos (by linarith) _
    linarith
  · rw [zigZagTimeS_odd, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, zigZagTimeS_even,
      zigZagMeetTime]
    have hlt := zigZagMeetPos_lt_turnR ha m
    linarith

private theorem zigZagTimeR_strictMono {a : ℝ} (ha : 1 < a) : StrictMono (zigZagTimeR a) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, zigZagTimeR_even, zigZagTimeR_odd]
    have hlt := zigZagMeetPos_lt_turnR ha m
    linarith
  · rw [zigZagTimeR_odd, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, zigZagTimeR_even,
      zigZagMeetTime]
    have hy := zigZagMeetPos_nonneg ha m
    have hp : (0 : ℝ) < a ^ (2 * m) := pow_pos (by linarith) _
    linarith

private theorem zigZagMeetTime_nonneg {a : ℝ} (ha : 1 < a) (m : ℕ) :
    0 ≤ zigZagMeetTime a m := by
  have h := (zigZagTimeS_strictMono ha).monotone (Nat.zero_le (2 * m))
  rw [zigZagTimeS_even] at h
  have h0 : zigZagTimeS a 0 = 0 := by simp [zigZagTimeS, zigZagMeetTime]
  rwa [h0] at h

private theorem nat_find_eq_of_strictMono {τ : ℕ → ℝ} {t : ℝ} (hsm : StrictMono τ)
    (hunb : ∃ k, t ≤ τ k) {n : ℕ} (hlo : τ n < t) (hhi : t ≤ τ (n + 1)) :
    Nat.find hunb = n + 1 := by
  apply le_antisymm
  · exact Nat.find_min' hunb hhi
  · by_contra hlt
    push Not at hlt
    have hle : Nat.find hunb ≤ n := Nat.lt_succ_iff.mp hlt
    have hspec := Nat.find_spec hunb
    have hmon := hsm.monotone hle
    linarith

private theorem zigZagTimeS_unb {a : ℝ} (ha : 1 < a) (t : ℝ) : ∃ k, t ≤ zigZagTimeS a k := by
  obtain ⟨m, hm⟩ := zigZagMeetTime_unbounded ha t
  exact ⟨2 * m, by rwa [zigZagTimeS_even]⟩

private theorem zigZagTimeR_unb {a : ℝ} (ha : 1 < a) (t : ℝ) : ∃ k, t ≤ zigZagTimeR a k := by
  obtain ⟨m, hm⟩ := zigZagMeetTime_unbounded ha t
  exact ⟨2 * m, by rwa [zigZagTimeR_even]⟩

/-- Raw pre-detection position function of `S` in Algorithm 2. -/
noncomputable def zigZagPreSPos (a : ℝ) (ha : 1 < a) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else
    let k := Nat.find (zigZagTimeS_unb ha t)
    let n := k - 1
    if n % 2 = 0 then
      zigZagMeetPos a (n / 2) - (t - zigZagMeetTime a (n / 2))
    else
      -a ^ (2 * (n / 2)) +
        (t - (zigZagMeetTime a (n / 2) + zigZagMeetPos a (n / 2) + a ^ (2 * (n / 2))))

/-- Raw pre-detection position function of `R` in Algorithm 2. -/
noncomputable def zigZagPreRPos (a : ℝ) (ha : 1 < a) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else
    let k := Nat.find (zigZagTimeR_unb ha t)
    let n := k - 1
    if n % 2 = 0 then
      zigZagMeetPos a (n / 2) + (t - zigZagMeetTime a (n / 2))
    else
      a ^ (2 * (n / 2) + 1) -
        (t - (zigZagMeetTime a (n / 2) + a ^ (2 * (n / 2) + 1) - zigZagMeetPos a (n / 2)))

/-- Explicit formula for `zigZagPreSPos` on each outward leg `[T_m, τS(2m+1)]`. -/
theorem zigZagPreSPos_on_leftLeg {a : ℝ} (ha : 1 < a) (m : ℕ) {t : ℝ}
    (hlo : zigZagMeetTime a m ≤ t)
    (hhi : t ≤ zigZagMeetTime a m + zigZagMeetPos a m + a ^ (2 * m)) :
    zigZagPreSPos a ha t = zigZagMeetPos a m - (t - zigZagMeetTime a m) := by
  rcases eq_or_lt_of_le hlo with rfl | hlt
  · cases m with
    | zero =>
      simp [zigZagPreSPos, zigZagMeetTime, zigZagMeetPos]
    | succ m =>
      have hpos : 0 < zigZagMeetTime a (m + 1) := by
        have h0 : zigZagTimeS a 0 < zigZagTimeS a (2 * (m + 1)) :=
          zigZagTimeS_strictMono ha (by omega)
        rw [zigZagTimeS_even] at h0
        have hz : zigZagTimeS a 0 = 0 := by simp [zigZagTimeS, zigZagMeetTime]
        rwa [hz] at h0
      unfold zigZagPreSPos
      simp only [not_le.mpr hpos, ↓reduceIte]
      have hfind : Nat.find (zigZagTimeS_unb ha (zigZagMeetTime a (m + 1))) = 2 * m + 1 + 1 := by
        apply nat_find_eq_of_strictMono (zigZagTimeS_strictMono ha)
        · have := zigZagTimeS_strictMono ha (show 2 * m + 1 < 2 * (m + 1) by omega)
          rwa [zigZagTimeS_even] at this
        · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, zigZagTimeS_even]
      rw [hfind]
      simp only [add_tsub_cancel_right, show (2 * m + 1) % 2 ≠ 0 by omega, ↓reduceIte,
        show (2 * m + 1) / 2 = m by omega, zigZagMeetTime, zigZagMeetPos]
      ring
  · have hpos : 0 < t := lt_of_le_of_lt (zigZagMeetTime_nonneg ha m) hlt
    unfold zigZagPreSPos
    simp only [not_le.mpr hpos, ↓reduceIte]
    have hfind : Nat.find (zigZagTimeS_unb ha t) = 2 * m + 1 := by
      apply nat_find_eq_of_strictMono (zigZagTimeS_strictMono ha)
      · rwa [zigZagTimeS_even]
      · rwa [zigZagTimeS_odd]
    rw [hfind]
    simp only [add_tsub_cancel_right, show (2 * m) % 2 = 0 by omega, ↓reduceIte,
      show (2 * m) / 2 = m by omega]

/-- Explicit formula for `zigZagPreSPos` on each return leg `[τS(2m+1), T_{m+1}]`. -/
theorem zigZagPreSPos_on_returnLeg {a : ℝ} (ha : 1 < a) (m : ℕ) {t : ℝ}
    (hlo : zigZagMeetTime a m + zigZagMeetPos a m + a ^ (2 * m) ≤ t)
    (hhi : t ≤ zigZagMeetTime a (m + 1)) :
    zigZagPreSPos a ha t =
      -a ^ (2 * m) + (t - (zigZagMeetTime a m + zigZagMeetPos a m + a ^ (2 * m))) := by
  rcases eq_or_lt_of_le hlo with rfl | hlt
  · rw [zigZagPreSPos_on_leftLeg ha m (by
      have := zigZagMeetPos_nonneg ha m
      have : (0 : ℝ) < a ^ (2 * m) := pow_pos (by linarith) _
      linarith) le_rfl]
    ring
  · have hpos : 0 < t := by
      have hp : (0 : ℝ) < a ^ (2 * m) := pow_pos (by linarith) _
      linarith [zigZagMeetTime_nonneg ha m, zigZagMeetPos_nonneg ha m]
    unfold zigZagPreSPos
    simp only [not_le.mpr hpos, ↓reduceIte]
    have hfind : Nat.find (zigZagTimeS_unb ha t) = 2 * m + 1 + 1 := by
      apply nat_find_eq_of_strictMono (zigZagTimeS_strictMono ha)
      · rwa [zigZagTimeS_odd]
      · rwa [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, zigZagTimeS_even]
    rw [hfind]
    simp only [add_tsub_cancel_right, show (2 * m + 1) % 2 ≠ 0 by omega, ↓reduceIte,
      show (2 * m + 1) / 2 = m by omega]

/-- Explicit formula for `zigZagPreRPos` on each outward leg `[T_m, τR(2m+1)]`. -/
theorem zigZagPreRPos_on_rightLeg {a : ℝ} (ha : 1 < a) (m : ℕ) {t : ℝ}
    (hlo : zigZagMeetTime a m ≤ t)
    (hhi : t ≤ zigZagMeetTime a m + a ^ (2 * m + 1) - zigZagMeetPos a m) :
    zigZagPreRPos a ha t = zigZagMeetPos a m + (t - zigZagMeetTime a m) := by
  rcases eq_or_lt_of_le hlo with rfl | hlt
  · cases m with
    | zero =>
      simp [zigZagPreRPos, zigZagMeetTime, zigZagMeetPos]
    | succ m =>
      have hpos : 0 < zigZagMeetTime a (m + 1) := by
        have h0 : zigZagTimeR a 0 < zigZagTimeR a (2 * (m + 1)) :=
          zigZagTimeR_strictMono ha (by omega)
        rw [zigZagTimeR_even] at h0
        have hz : zigZagTimeR a 0 = 0 := by simp [zigZagTimeR, zigZagMeetTime]
        rwa [hz] at h0
      unfold zigZagPreRPos
      simp only [not_le.mpr hpos, ↓reduceIte]
      have hfind : Nat.find (zigZagTimeR_unb ha (zigZagMeetTime a (m + 1))) = 2 * m + 1 + 1 := by
        apply nat_find_eq_of_strictMono (zigZagTimeR_strictMono ha)
        · have := zigZagTimeR_strictMono ha (show 2 * m + 1 < 2 * (m + 1) by omega)
          rwa [zigZagTimeR_even] at this
        · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, zigZagTimeR_even]
      rw [hfind]
      simp only [add_tsub_cancel_right, show (2 * m + 1) % 2 ≠ 0 by omega, ↓reduceIte,
        show (2 * m + 1) / 2 = m by omega, zigZagMeetTime, zigZagMeetPos]
      ring
  · have hpos : 0 < t := lt_of_le_of_lt (zigZagMeetTime_nonneg ha m) hlt
    unfold zigZagPreRPos
    simp only [not_le.mpr hpos, ↓reduceIte]
    have hfind : Nat.find (zigZagTimeR_unb ha t) = 2 * m + 1 := by
      apply nat_find_eq_of_strictMono (zigZagTimeR_strictMono ha)
      · rwa [zigZagTimeR_even]
      · rwa [zigZagTimeR_odd]
    rw [hfind]
    simp only [add_tsub_cancel_right, show (2 * m) % 2 = 0 by omega, ↓reduceIte,
      show (2 * m) / 2 = m by omega]

/-- Explicit formula for `zigZagPreRPos` on each return leg `[τR(2m+1), T_{m+1}]`. -/
theorem zigZagPreRPos_on_returnLeg {a : ℝ} (ha : 1 < a) (m : ℕ) {t : ℝ}
    (hlo : zigZagMeetTime a m + a ^ (2 * m + 1) - zigZagMeetPos a m ≤ t)
    (hhi : t ≤ zigZagMeetTime a (m + 1)) :
    zigZagPreRPos a ha t =
      a ^ (2 * m + 1) - (t - (zigZagMeetTime a m + a ^ (2 * m + 1) - zigZagMeetPos a m)) := by
  rcases eq_or_lt_of_le hlo with rfl | hlt
  · rw [zigZagPreRPos_on_rightLeg ha m (by linarith [zigZagMeetPos_lt_turnR ha m]) le_rfl]
    ring
  · have hpos : 0 < t := by
      linarith [zigZagMeetTime_nonneg ha m, zigZagMeetPos_lt_turnR ha m]
    unfold zigZagPreRPos
    simp only [not_le.mpr hpos, ↓reduceIte]
    have hfind : Nat.find (zigZagTimeR_unb ha t) = 2 * m + 1 + 1 := by
      apply nat_find_eq_of_strictMono (zigZagTimeR_strictMono ha)
      · rwa [zigZagTimeR_odd]
      · rwa [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, zigZagTimeR_even]
    rw [hfind]
    simp only [add_tsub_cancel_right, show (2 * m + 1) % 2 ≠ 0 by omega, ↓reduceIte,
      show (2 * m + 1) / 2 = m by omega]

/-- Genuine `1`-Lipschitz pre-detection trajectory of sender `S` in Algorithm 2. -/
noncomputable def zigZagPreS (a : ℝ) (ha : 1 < a) : RobotTrajectory where
  pos := zigZagPreSPos a ha
  lip := lipschitzWith_one_of_partition (τ := zigZagTimeS a)
    (by simp [zigZagTimeS, zigZagMeetTime])
    (zigZagTimeS_strictMono ha).monotone
    (zigZagTimeS_unb ha)
    (fun t ht ↦ by simp [zigZagPreSPos, ht])
    (fun k t₁ t₂ h1a h1b h2a h2b ↦ by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [← two_mul, zigZagTimeS_even] at h1a h2a
        rw [← two_mul, zigZagTimeS_odd] at h1b h2b
        rw [zigZagPreSPos_on_leftLeg ha m h1a h1b, zigZagPreSPos_on_leftLeg ha m h2a h2b]
        have hsub : zigZagMeetPos a m - (t₁ - zigZagMeetTime a m) -
            (zigZagMeetPos a m - (t₂ - zigZagMeetTime a m)) = -(t₁ - t₂) := by ring
        rw [hsub, abs_neg]
      · rw [zigZagTimeS_odd] at h1a h2a
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, zigZagTimeS_even] at h1b h2b
        rw [zigZagPreSPos_on_returnLeg ha m h1a h1b, zigZagPreSPos_on_returnLeg ha m h2a h2b]
        have hsub :
            -a ^ (2 * m) + (t₁ - (zigZagMeetTime a m + zigZagMeetPos a m + a ^ (2 * m))) -
            (-a ^ (2 * m) + (t₂ - (zigZagMeetTime a m + zigZagMeetPos a m + a ^ (2 * m)))) =
            t₁ - t₂ := by ring
        rw [hsub])
  start_zero := by simp [zigZagPreSPos]

/-- Genuine `1`-Lipschitz pre-detection trajectory of receiver `R` in Algorithm 2. -/
noncomputable def zigZagPreR (a : ℝ) (ha : 1 < a) : RobotTrajectory where
  pos := zigZagPreRPos a ha
  lip := lipschitzWith_one_of_partition (τ := zigZagTimeR a)
    (by simp [zigZagTimeR, zigZagMeetTime])
    (zigZagTimeR_strictMono ha).monotone
    (zigZagTimeR_unb ha)
    (fun t ht ↦ by simp [zigZagPreRPos, ht])
    (fun k t₁ t₂ h1a h1b h2a h2b ↦ by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [← two_mul, zigZagTimeR_even] at h1a h2a
        rw [← two_mul, zigZagTimeR_odd] at h1b h2b
        rw [zigZagPreRPos_on_rightLeg ha m h1a h1b, zigZagPreRPos_on_rightLeg ha m h2a h2b]
        have hsub : zigZagMeetPos a m + (t₁ - zigZagMeetTime a m) -
            (zigZagMeetPos a m + (t₂ - zigZagMeetTime a m)) = t₁ - t₂ := by ring
        rw [hsub]
      · rw [zigZagTimeR_odd] at h1a h2a
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, zigZagTimeR_even] at h1b h2b
        rw [zigZagPreRPos_on_returnLeg ha m h1a h1b, zigZagPreRPos_on_returnLeg ha m h2a h2b]
        have hsub :
            a ^ (2 * m + 1) -
              (t₁ - (zigZagMeetTime a m + a ^ (2 * m + 1) - zigZagMeetPos a m)) -
            (a ^ (2 * m + 1) -
              (t₂ - (zigZagMeetTime a m + a ^ (2 * m + 1) - zigZagMeetPos a m))) =
            -(t₁ - t₂) := by ring
        rw [hsub, abs_neg])
  start_zero := by simp [zigZagPreRPos]

private theorem exists_pow_gt_real {a : ℝ} (ha : 1 < a) (M : ℝ) : ∃ m : ℕ, M < a ^ (2 * m + 1) := by
  have hber : ∀ n : ℕ, 1 + (n : ℝ) * (a - 1) ≤ a ^ n := fun n ↦ by
    have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ a - 1) n
    simpa only [add_sub_cancel] using h
  obtain ⟨m, hm⟩ := exists_nat_gt ((M - 1) / (a - 1))
  refine ⟨m, ?_⟩
  have h1 := hber (2 * m + 1)
  have h2 : (m : ℝ) < (2 * m + 1 : ℕ) := by push_cast; linarith
  have h3 : M - 1 < (m : ℝ) * (a - 1) := (div_lt_iff₀ (sub_pos.mpr ha)).mp hm
  nlinarith

/-- Sound positive half of Theorem 2 (`main.tex:334-369`): for `0 ≤ v < 1/3`, optimal root
`a > 1` of `zigZagPoly v a = 0`, and any right-side target with `1 ≤ d`, Algorithm 2 captures
the target (with valid `1`-Lipschitz S/R trajectories agreeing with `zigZagPreS` and
`zigZagPreR` up to `R`'s detection and `S`'s turnpoint) with competitive ratio at most
`zigZagBound v a`. -/
theorem zigZagTillMeeting_right_upper_bound {v a : ℝ} (hv0 : 0 ≤ v) (hv3 : v < 1 / 3)
    (ha1 : 1 < a) (hroot : zigZagPoly v a = 0)
    (I : TargetInstance) (hdir : I.dir = .right) (hv : I.speed = v) (hd1 : 1 ≤ I.dist) :
    ∃ (pS pR : RobotTrajectory) (T : ℝ),
      CapturesAt pS pR (targetPosToward I) T ∧
      competitiveRatio T (tOptToward I) ≤ zigZagBound v a := by
  classical
  let hit : ℕ → Prop := fun m ↦
    I.dist - v * (zigZagMeetTime a m + a ^ (2 * m + 1) - zigZagMeetPos a m) ≤ a ^ (2 * m + 1)
  have hex : ∃ m, hit m := by
    obtain ⟨m, hm⟩ := exists_pow_gt_real ha1 I.dist
    refine ⟨m, ?_⟩
    have htr : 0 ≤ zigZagMeetTime a m + a ^ (2 * m + 1) - zigZagMeetPos a m := by
      linarith [zigZagMeetTime_nonneg ha1 m, zigZagMeetPos_lt_turnR ha1 m]
    nlinarith
  let m := Nat.find hex
  have hm_hit : hit m := Nat.find_spec hex
  have h1v : 0 < 1 + v := by linarith
  let tR : ℝ := (I.dist + zigZagMeetTime a m - zigZagMeetPos a m) / (1 + v)
  let tS : ℝ := zigZagMeetTime a m + zigZagMeetPos a m + a ^ (2 * m)
  let T : ℝ := (I.dist + zigZagMeetTime a m + zigZagMeetPos a m + 2 * a ^ (2 * m)) / (1 + v)
  have htR_le_turn : tR ≤ zigZagMeetTime a m + a ^ (2 * m + 1) - zigZagMeetPos a m := by
    simp only [tR]
    rw [div_le_iff₀ h1v]
    simp only [hit] at hm_hit
    linarith
  have htR_ge_Tm : zigZagMeetTime a m ≤ tR := by
    simp only [tR]
    rw [le_div_iff₀ h1v]
    cases hmEq : Nat.find hex with
    | zero =>
      have hm0 : m = 0 := hmEq
      rw [hm0]
      simp only [zigZagMeetTime, zigZagMeetPos]
      linarith [I.dist_pos]
    | succ k =>
      have hmk : m = k + 1 := hmEq
      have hmiss : ¬ hit k := Nat.find_min hex (by rw [hmEq]; exact Nat.lt_succ_self k)
      simp only [hit, not_le] at hmiss
      rw [hmk]
      have hstep : zigZagMeetTime a (k + 1) -
          (zigZagMeetTime a k + a ^ (2 * k + 1) - zigZagMeetPos a k) =
          a ^ (2 * k + 1) - zigZagMeetPos a (k + 1) := by
        simp only [zigZagMeetTime, zigZagMeetPos]
        ring
      have hnonneg_diff : 0 ≤ a ^ (2 * k + 1) - zigZagMeetPos a (k + 1) := by
        have hpos := zigZagMeetPos_nonneg ha1 k
        have hpow : 0 < a ^ (2 * k) := pow_pos (by linarith) _
        simp only [zigZagMeetPos]
        linarith
      nlinarith
  have hTm_nonneg : 0 ≤ zigZagMeetTime a m := zigZagMeetTime_nonneg ha1 m
  have htR_nonneg : 0 ≤ tR := le_trans hTm_nonneg htR_ge_Tm
  have htS_nonneg : 0 ≤ tS := by
    have hp : 0 < a ^ (2 * m) := pow_pos (by linarith) _
    linarith [zigZagMeetPos_nonneg ha1 m]
  have htS_le_T : tS ≤ T := by
    simp only [T]
    rw [le_div_iff₀ h1v]
    have hbase : zigZagMeetPos a m ≤ I.dist - v * zigZagMeetTime a m := by
      have := (le_div_iff₀ h1v).mp htR_ge_Tm
      linarith
    have hy := zigZagMeetPos_nonneg ha1 m
    have hp : 0 < a ^ (2 * m) := pow_pos (by linarith) _
    simp only [tS]
    nlinarith
  have htR_le_T : tR ≤ T := by
    simp only [tR, T]
    rw [div_le_div_iff_of_pos_right h1v]
    have hp : 0 < a ^ (2 * m) := pow_pos (by linarith) _
    linarith [zigZagMeetPos_nonneg ha1 m]
  let pS_fn : ℝ → ℝ := fun t ↦
    if t ≤ tS then (zigZagPreS a ha1).pos t else 1 * t + (-a ^ (2 * m) - tS)
  have hpS_match : (zigZagPreS a ha1).pos tS = 1 * tS + (-a ^ (2 * m) - tS) := by
    simp only [zigZagPreS]
    rw [zigZagPreSPos_on_leftLeg ha1 m (by
      have hp : 0 < a ^ (2 * m) := pow_pos (by linarith) _
      linarith [zigZagMeetPos_nonneg ha1 m]) le_rfl]
    simp only [tS]
    ring
  let pS : RobotTrajectory :=
    { pos := pS_fn
      lip := lipschitzWith_one_ite_le _ _ tS (zigZagPreS a ha1).lip
        (lipschitzWith_one_affine 1 (-a ^ (2 * m) - tS) (by norm_num)) hpS_match
      start_zero := by simp [pS_fn, htS_nonneg, (zigZagPreS a ha1).start_zero] }
  let pR_fn : ℝ → ℝ := fun t ↦
    if t ≤ tR then (zigZagPreR a ha1).pos t else (-v) * t + I.dist
  have hpR_match : (zigZagPreR a ha1).pos tR = (-v) * tR + I.dist := by
    simp only [zigZagPreR]
    rw [zigZagPreRPos_on_rightLeg ha1 m htR_ge_Tm htR_le_turn]
    simp only [tR]
    field_simp [h1v.ne']
    ring
  have hv_abs : |(-v)| ≤ 1 := by rw [abs_neg, abs_of_nonneg hv0]; linarith
  let pR : RobotTrajectory :=
    { pos := pR_fn
      lip := lipschitzWith_one_ite_le _ _ tR (zigZagPreR a ha1).lip
        (lipschitzWith_one_affine (-v) I.dist hv_abs) hpR_match
      start_zero := by simp [pR_fn, htR_nonneg, (zigZagPreR a ha1).start_zero] }
  refine ⟨pS, pR, T, ?_, ?_⟩
  · refine ⟨le_trans htS_nonneg htS_le_T, ?_, ?_⟩
    · simp only [pS, pS_fn, targetPosToward_right I hdir, hv]
      split_ifs with hle
      · have hEq : T = tS := le_antisymm hle htS_le_T
        rw [hEq, hpS_match]
        have hEq' : 1 * tS + (-a ^ (2 * m) - tS) = -a ^ (2 * m) := by ring
        rw [hEq']
        have hT_id : (1 + v) * T = I.dist + tS + a ^ (2 * m) := by
          simp only [T, tS]; field_simp [h1v.ne']; ring
        rw [hEq] at hT_id
        linarith
      · simp only [T, tS]
        field_simp [h1v.ne']
        ring
    · simp only [pR, pR_fn, targetPosToward_right I hdir, hv]
      split_ifs with hle
      · have hEq : T = tR := le_antisymm hle htR_le_T
        rw [hEq, hpR_match]
        ring
      · ring
  · have hCR_eq : competitiveRatio T (tOptToward I) =
        1 + (zigZagMeetTime a m + zigZagMeetPos a m + 2 * a ^ (2 * m)) / I.dist := by
      rw [competitiveRatio_toward_eq, hv]
      simp only [T]
      field_simp [h1v.ne', I.dist_pos.ne']
      ring
    rw [hCR_eq, zigZagBound, add_le_add_iff_left]
    cases hmEq : Nat.find hex with
    | zero =>
      have hm0 : m = 0 := hmEq
      rw [hm0]
      simp only [zigZagMeetTime, zigZagMeetPos, mul_zero, pow_zero, zero_add]
      have hden : 0 < zigZagDenom v a := zigZagDenom_pos hv0 ha1
      have h2d : 2 * (1 : ℝ) / I.dist ≤ 2 := by
        rw [div_le_iff₀ I.dist_pos]; linarith
      have h3 : 2 ≤ 2 * (a ^ 5 + a ^ 4) / zigZagDenom v a := by
        rw [le_div_iff₀ hden]
        unfold zigZagDenom
        have ha4 : 1 < a ^ 4 := one_lt_pow₀ ha1 (by norm_num)
        have ha5 : a ^ 4 < a ^ 5 := by
          have : a ^ 4 * 1 < a ^ 4 * a := mul_lt_mul_of_pos_left ha1 (by positivity)
          simpa [pow_succ] using this
        nlinarith
      linarith
    | succ k =>
      have hmk : m = k + 1 := hmEq
      rw [hmk]
      have hmiss : ¬ hit k := Nat.find_min hex (by rw [hmEq]; exact Nat.lt_succ_self k)
      simp only [hit, not_le] at hmiss
      have ha4_pos : 0 < a ^ 4 - 1 := sub_pos.mpr (one_lt_pow₀ ha1 (by norm_num))
      have hden : 0 < zigZagDenom v a := zigZagDenom_pos hv0 ha1
      let c : ℝ := (a ^ 3 + a ^ 2 + a + 1) - (-1 : ℝ) ^ k * (a ^ 3 - a ^ 2 - a + 1)
      have hc_nonneg : 0 ≤ c := by
        simp only [c]
        rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · have h1 : (-1 : ℝ) ^ (j + j) = 1 := by
            rw [← two_mul, pow_mul]; norm_num
          rw [h1]
          have : (0 : ℝ) < a := by linarith
          nlinarith [sq_nonneg a]
        · have h1 : (-1 : ℝ) ^ (2 * j + 1) = -1 := by
            rw [pow_succ, pow_mul]; norm_num
          rw [h1]
          have : (0 : ℝ) < a := by linarith
          nlinarith [pow_pos this 3]
      have hnum_id :
          (a ^ 4 - 1) *
            (zigZagMeetTime a (k + 1) + zigZagMeetPos a (k + 1) + 2 * a ^ (2 * (k + 1))) =
            2 * (a ^ 5 + a ^ 4) * a ^ (2 * k + 1) - c := by
        have hadd := zigZagMeetTime_add_pos_mul ha1 (k + 1)
        have hsign : (-1 : ℝ) ^ (k + 1) = -(-1 : ℝ) ^ k := by rw [pow_succ]; ring
        have hpow1 : a ^ (2 * (k + 1)) = a ^ (2 * k + 1) * a := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
        simp only [c]
        rw [hsign] at hadd
        calc (a ^ 4 - 1) *
              (zigZagMeetTime a (k + 1) + zigZagMeetPos a (k + 1) + 2 * a ^ (2 * (k + 1)))
            = (a ^ 4 - 1) * (zigZagMeetTime a (k + 1) + zigZagMeetPos a (k + 1)) +
              (a ^ 4 - 1) * (2 * a ^ (2 * (k + 1))) := by ring
          _ = 2 * (a ^ 3 + 1) * a ^ (2 * (k + 1)) -
              ((a ^ 3 + a ^ 2 + a + 1) + -(-1 : ℝ) ^ k * (a ^ 3 - a ^ 2 - a + 1)) +
              (a ^ 4 - 1) * (2 * a ^ (2 * (k + 1))) := by rw [hadd]
          _ = 2 * (a ^ 5 + a ^ 4) * a ^ (2 * k + 1) -
              ((a ^ 3 + a ^ 2 + a + 1) - (-1 : ℝ) ^ k * (a ^ 3 - a ^ 2 - a + 1)) := by
              rw [hpow1]; ring
      have hd_bound : a ^ (2 * k + 1) * zigZagDenom v a ≤ (a ^ 4 - 1) * I.dist + v * c := by
        have hsub := zigZagMeetTime_sub_pos_mul ha1 k
        have hmul : (a ^ 4 - 1) * a ^ (2 * k + 1) ≤
            (a ^ 4 - 1) * I.dist -
              v * ((a ^ 4 - 1) * (zigZagMeetTime a k - zigZagMeetPos a k) +
                (a ^ 4 - 1) * a ^ (2 * k + 1)) := by
          have := mul_le_mul_of_nonneg_left hmiss.le ha4_pos.le
          linarith
        have hpow_k : a ^ (2 * k + 1) = a ^ (2 * k) * a := pow_succ a (2 * k)
        have hEq_lhs : (a ^ 4 - 1) * a ^ (2 * k + 1) +
            v * (2 * (a ^ 2 + a) * a ^ (2 * k) + (a ^ 4 - 1) * a ^ (2 * k + 1)) =
            a ^ (2 * k + 1) * zigZagDenom v a := by
          rw [hpow_k]; unfold zigZagDenom; ring
        rw [hsub] at hmul
        simp only [c]
        linarith
      have hdom := (zigZagBound_mul_speed_le hv0 hv3 ha1 hroot).le
      have hpos_num : 0 ≤ 2 * (a ^ 5 + a ^ 4) := by positivity
      have hstep1 : 2 * (a ^ 5 + a ^ 4) * a ^ (2 * k + 1) * zigZagDenom v a ≤
          2 * (a ^ 5 + a ^ 4) * (a ^ 4 - 1) * I.dist + 2 * v * (a ^ 5 + a ^ 4) * c := by
        have := mul_le_mul_of_nonneg_left hd_bound hpos_num
        linarith
      have hstep2 : 2 * v * (a ^ 5 + a ^ 4) * c ≤ zigZagDenom v a * c :=
        mul_le_mul_of_nonneg_right hdom hc_nonneg
      have hstep3 :
          ((a ^ 4 - 1) *
            (zigZagMeetTime a (k + 1) + zigZagMeetPos a (k + 1) + 2 * a ^ (2 * (k + 1)))) *
              zigZagDenom v a ≤
          2 * (a ^ 5 + a ^ 4) * (a ^ 4 - 1) * I.dist := by
        rw [hnum_id]
        linarith
      rw [div_le_div_iff₀ I.dist_pos hden]
      have hcancel :
          (a ^ 4 - 1) *
            ((zigZagMeetTime a (k + 1) + zigZagMeetPos a (k + 1) + 2 * a ^ (2 * (k + 1))) *
              zigZagDenom v a) ≤
          (a ^ 4 - 1) * (2 * (a ^ 5 + a ^ 4) * I.dist) := by linarith
      exact le_of_mul_le_mul_left hcancel ha4_pos

/-- Exact lower bound on `zigZagPreR` on `[0, ∞)`: `R` never enters `(-∞, 0)`. -/
theorem zigZagPreR_nonneg {a : ℝ} (ha : 1 < a) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (zigZagPreR a ha).pos t := by
  classical
  have hunb := zigZagTimeR_unb ha t
  have hfind : ∃ k, zigZagTimeR a k ≤ t ∧ t ≤ zigZagTimeR a (k + 1) := by
    have hm := Nat.find_spec hunb
    cases hEq : Nat.find hunb with
    | zero =>
      rw [hEq, show zigZagTimeR a 0 = 0 by simp [zigZagTimeR, zigZagMeetTime]] at hm
      have ht0 : t = 0 := le_antisymm hm ht
      have h1 : zigZagTimeR a 0 ≤ zigZagTimeR a 1 :=
        (zigZagTimeR_strictMono ha).monotone (Nat.zero_le 1)
      rw [show zigZagTimeR a 0 = 0 by simp [zigZagTimeR, zigZagMeetTime]] at h1
      exact ⟨0, by simp [ht0, zigZagTimeR, zigZagMeetTime], by rwa [ht0]⟩
    | succ k =>
      rw [hEq] at hm
      have hk := Nat.find_min hunb (by rw [hEq]; exact Nat.lt_succ_self k)
      exact ⟨k, le_of_not_ge hk, hm⟩
  obtain ⟨k, hlo, hhi⟩ := hfind
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, zigZagTimeR_even] at hlo
    rw [← two_mul, zigZagTimeR_odd] at hhi
    simp only [zigZagPreR]
    rw [zigZagPreRPos_on_rightLeg ha m hlo hhi]
    linarith [zigZagMeetPos_nonneg ha m]
  · rw [zigZagTimeR_odd] at hlo
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, zigZagTimeR_even] at hhi
    simp only [zigZagPreR]
    rw [zigZagPreRPos_on_returnLeg ha m hlo hhi]
    have hmeet : a ^ (2 * m + 1) - (zigZagMeetTime a (m + 1) -
        (zigZagMeetTime a m + a ^ (2 * m + 1) - zigZagMeetPos a m)) =
        zigZagMeetPos a (m + 1) := by
      simp only [zigZagMeetTime, zigZagMeetPos]
      ring
    linarith [zigZagMeetPos_nonneg ha (m + 1)]

/-- Lower bound on `zigZagPreS` up to iteration `m`: for all `t ∈ [0, T_{m+1}]`,
`(zigZagPreS a ha).pos t ≥ -a^(2m)`. -/
theorem zigZagPreS_ge_neg_pow {a : ℝ} (ha : 1 < a) (m : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ zigZagMeetTime a (m + 1)) :
    -(a ^ (2 * m)) ≤ (zigZagPreS a ha).pos t := by
  classical
  have hunb : ∃ k, t ≤ zigZagTimeS a k := ⟨2 * (m + 1), by rwa [zigZagTimeS_even]⟩
  have hfind : ∃ k, k < 2 * (m + 1) ∧ zigZagTimeS a k ≤ t ∧ t ≤ zigZagTimeS a (k + 1) := by
    have hm := Nat.find_spec hunb
    have hle : Nat.find hunb ≤ 2 * (m + 1) := Nat.find_min' hunb (by rwa [zigZagTimeS_even])
    cases hEq : Nat.find hunb with
    | zero =>
      rw [hEq, show zigZagTimeS a 0 = 0 by simp [zigZagTimeS, zigZagMeetTime]] at hm
      have ht0' : t = 0 := le_antisymm hm ht0
      have h1 : zigZagTimeS a 0 ≤ zigZagTimeS a 1 :=
        (zigZagTimeS_strictMono ha).monotone (Nat.zero_le 1)
      rw [show zigZagTimeS a 0 = 0 by simp [zigZagTimeS, zigZagMeetTime]] at h1
      exact ⟨0, by omega, by simp [ht0', zigZagTimeS, zigZagMeetTime], by rwa [ht0']⟩
    | succ k =>
      rw [hEq] at hm hle
      have hk := Nat.find_min hunb (by rw [hEq]; exact Nat.lt_succ_self k)
      exact ⟨k, by omega, le_of_not_ge hk, hm⟩
  obtain ⟨k, hk_lt, hlo, hhi⟩ := hfind
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hjm : j ≤ m := by omega
    rw [← two_mul, zigZagTimeS_even] at hlo
    rw [← two_mul, zigZagTimeS_odd] at hhi
    simp only [zigZagPreS]
    rw [zigZagPreSPos_on_leftLeg ha j hlo hhi]
    have hpow : a ^ (2 * j) ≤ a ^ (2 * m) := pow_le_pow_right₀ ha.le (by omega)
    linarith
  · have hjm : j ≤ m := by omega
    rw [zigZagTimeS_odd] at hlo
    rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, zigZagTimeS_even] at hhi
    simp only [zigZagPreS]
    rw [zigZagPreSPos_on_returnLeg ha j hlo hhi]
    have hpow : a ^ (2 * j) ≤ a ^ (2 * m) := pow_le_pow_right₀ ha.le (by omega)
    linarith

private theorem zigZag_root_zero_bounds {a : ℝ} (ha0 : 0 < a) (hroot : zigZagPoly 0 a = 0) :
    (33 / 20 : ℝ) < a ∧ a < 83 / 50 := by
  have hEq : a ^ 5 - 5 * a - 4 = 0 := by
    unfold zigZagPoly at hroot
    linarith
  have hdiv : a ^ 4 - 5 = 4 / a := by
    rw [eq_div_iff ha0.ne']
    linarith
  constructor
  · by_contra hle
    push Not at hle
    have ha4 : a ^ 4 ≤ (33 / 20 : ℝ) ^ 4 := pow_le_pow_left₀ ha0.le hle 4
    have hinv : 4 / (33 / 20 : ℝ) ≤ 4 / a :=
      div_le_div_of_nonneg_left (by norm_num) ha0 hle
    norm_num at ha4 hinv
    linarith
  · by_contra hge
    push Not at hge
    have ha4 : (83 / 50 : ℝ) ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
    have hinv : 4 / a ≤ 4 / (83 / 50 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hge
    norm_num at ha4 hinv
    linarith

private theorem zigZagBound_zero_lt {a : ℝ} (ha0 : 0 < a) (hroot : zigZagPoly 0 a = 0) :
    zigZagBound 0 a < 721 / 100 := by
  have ⟨halo, hahi⟩ := zigZag_root_zero_bounds ha0 hroot
  have h5 : a ^ 5 = 5 * a + 4 := by unfold zigZagPoly at hroot; linarith
  have ha4_lo : (33 / 20 : ℝ) ^ 4 < a ^ 4 := by gcongr
  have ha4_hi : a ^ 4 < (83 / 50 : ℝ) ^ 4 := by gcongr
  have hden : 0 < zigZagDenom 0 a := zigZagDenom_pos le_rfl (by linarith)
  simp only [zigZagBound, zigZagDenom]
  rw [h5]
  have hden_lo : (33 / 20 : ℝ) ^ 4 - 1 < a ^ 4 + 0 * a ^ 4 + 2 * a * 0 + 0 - 1 := by linarith
  have hnum_hi : 2 * (5 * a + 4 + a ^ 4) < 2 * (5 * (83 / 50 : ℝ) + 4 + (83 / 50 : ℝ) ^ 4) := by
    linarith
  have hfrac : 2 * (5 * a + 4 + a ^ 4) / (a ^ 4 + 0 * a ^ 4 + 2 * a * 0 + 0 - 1) < 621 / 100 := by
    rw [div_lt_iff₀ (by simpa [zigZagDenom] using hden)]
    norm_num at hden_lo hnum_hi
    linarith
  linarith

/-- **Case-2 Refutation of Theorem 2 (`\label{thm:ZigZagTillMeetingAlgorithm}`,
`main.tex:320-332`)** (arbitrarily large distance `d ≥ D`):
At `v = 0` (satisfying all standing hypotheses, including `0 ≤ v < 1/3`), with the unique
positive root `a > 1` of `zigZagPoly 0 a = 0`, for EVERY distance threshold `D : ℝ` there is a
left-side target `I` with `I.dist ≥ max D 1` and `I.speed = 0` such that:
1. Neither `zigZagPreS a` nor `zigZagPreR a` detects `I` before `S`'s detection time
   `tFind = T_{m+1} + y_{m+1} + d` in iteration `m + 1`;
2. Even with instantaneous wireless notification from `S` to `R` at `tFind`, EVERY
   `1`-Lipschitz post-detection trajectory `pR` agreeing with `zigZagPreR a` on `[0, tFind]`
   requires capture time `T` whose competitive ratio strictly exceeds `zigZagBound 0 a`. -/
theorem zigZagTillMeeting_theorem_refuted_large_dist {a : ℝ} (ha0 : 0 < a)
    (hroot : zigZagPoly 0 a = 0) (D : ℝ) :
    ∃ (ha1 : 1 < a) (I : TargetInstance) (tFind : ℝ),
      I.dir = .left ∧ I.speed = 0 ∧ 1 ≤ I.dist ∧ D ≤ I.dist ∧ 0 < tFind ∧
      (∀ s, 0 ≤ s → s < tFind →
        (zigZagPreS a ha1).pos s ≠ targetPosToward I s ∧
        (zigZagPreR a ha1).pos s ≠ targetPosToward I s) ∧
      (∀ (pS pR : RobotTrajectory) (T : ℝ),
        (∀ s, 0 ≤ s → s ≤ tFind → pR.pos s = (zigZagPreR a ha1).pos s) →
        CapturesAt pS pR (targetPosToward I) T →
        zigZagBound 0 a < competitiveRatio T (tOptToward I)) := by
  have ⟨halo, hahi⟩ := zigZag_root_zero_bounds ha0 hroot
  have ha1 : 1 < a := by linarith
  obtain ⟨j, hj⟩ := exists_pow_gt_real ha1 (max D 2)
  let m := 2 * (j + 1)
  have hpow_ge : max D 2 ≤ a ^ (2 * m) := by
    have h1 : a ^ (2 * j + 1) ≤ a ^ (2 * m) := pow_le_pow_right₀ ha1.le (by omega)
    linarith
  have hpow_ge2 : (2 : ℝ) ≤ a ^ (2 * m) := le_trans (le_max_right D 2) hpow_ge
  let d : ℝ := a ^ (2 * m) + 1 / 100
  have hd_pos : 0 < d := by simp only [d]; linarith
  let I : TargetInstance := ⟨.left, d, 0, hd_pos, le_rfl⟩
  let tFind : ℝ := zigZagMeetTime a (m + 1) + zigZagMeetPos a (m + 1) + d
  have hTm1_nonneg : 0 ≤ zigZagMeetTime a (m + 1) := zigZagMeetTime_nonneg ha1 (m + 1)
  have hym1_nonneg : 0 ≤ zigZagMeetPos a (m + 1) := zigZagMeetPos_nonneg ha1 (m + 1)
  have htFind_pos : 0 < tFind := by simp only [tFind]; linarith
  have hpow2 : a ^ (2 * (m + 1)) = a ^ 2 * a ^ (2 * m) := by
    rw [mul_comm, ← pow_add]; congr 1; omega
  have hpow3 : a ^ (2 * (m + 1) + 1) = a ^ 3 * a ^ (2 * m) := by
    rw [mul_comm, ← pow_add]; congr 1; omega
  have ha2_lo : (33 / 20 : ℝ) ^ 2 < a ^ 2 := by gcongr
  have ha2_hi : a ^ 2 < (83 / 50 : ℝ) ^ 2 := by gcongr
  have ha3_lo : (33 / 20 : ℝ) ^ 3 < a ^ 3 := by gcongr
  have hd_lt_next : d < a ^ (2 * (m + 1)) := by
    rw [hpow2]; simp only [d]; norm_num at ha2_lo; nlinarith
  have hym1_closed : zigZagMeetPos a (m + 1) = (a - 1) * (a ^ (2 * (m + 1)) + 1) / (a ^ 2 + 1) := by
    rw [zigZagMeetPos_closed]
    have hsign : (-1 : ℝ) ^ (m + 1) = -1 := by
      simp only [m, pow_succ, pow_mul]; norm_num
    rw [hsign]
    ring
  have hdt_le_Rleg :
      zigZagMeetPos a (m + 1) + d ≤ a ^ (2 * (m + 1) + 1) - zigZagMeetPos a (m + 1) := by
    have hden_pos : 0 < a ^ 2 + 1 := by positivity
    rw [hym1_closed, hpow3, hpow2]
    have hgoal : 2 * ((a - 1) * (a ^ 2 * a ^ (2 * m) + 1)) ≤
        (a ^ 3 * a ^ (2 * m) - d) * (a ^ 2 + 1) := by
      have ha_prod_hi : (a - 1) * a ^ 2 < (66 / 100 : ℝ) * (83 / 50 : ℝ) ^ 2 := by
        have h1 : a - 1 < 66 / 100 := by linarith
        nlinarith
      have hterm1 : 2 * ((a - 1) * (a ^ 2 * a ^ (2 * m) + 1)) ≤
          2 * ((66 / 100 : ℝ) * (83 / 50 : ℝ) ^ 2 * a ^ (2 * m) + 66 / 100) := by
        nlinarith
      have hterm2 : ((33 / 20 : ℝ) ^ 3 - 101 / 100) * ((33 / 20 : ℝ) ^ 2 + 1) * a ^ (2 * m) ≤
          (a ^ 3 * a ^ (2 * m) - d) * (a ^ 2 + 1) := by
        have hda : d ≤ (101 / 100 : ℝ) * a ^ (2 * m) := by simp only [d]; linarith
        have hdiff_lo : ((33 / 20 : ℝ) ^ 3 - 101 / 100) * a ^ (2 * m) ≤
            a ^ 3 * a ^ (2 * m) - d := by nlinarith
        have hdiff_pos : 0 < ((33 / 20 : ℝ) ^ 3 - 101 / 100) * a ^ (2 * m) := by
          norm_num; linarith
        nlinarith
      norm_num at hterm1 hterm2
      linarith
    have hdiv := (div_le_iff₀ hden_pos).mpr hgoal
    rw [mul_div_assoc] at hdiv
    linarith
  refine ⟨ha1, I, tFind, rfl, rfl, by simp only [I, d]; linarith,
    by simp only [I, d]; linarith [le_max_left D 2], htFind_pos, ?_, ?_⟩
  · intro s hs hlt
    have hTval : targetPosToward I s = -d := by
      rw [targetPosToward_left I rfl]; simp [I]
    refine ⟨?_, ?_⟩
    · by_cases hs1 : s ≤ zigZagMeetTime a (m + 1)
      · have hSge := zigZagPreS_ge_neg_pow ha1 m hs hs1
        rw [hTval]
        simp only [d]
        linarith
      · push Not at hs1
        have hlo : zigZagMeetTime a (m + 1) ≤ s := hs1.le
        have hhi : s ≤ zigZagMeetTime a (m + 1) + zigZagMeetPos a (m + 1) + a ^ (2 * (m + 1)) := by
          simp only [tFind] at hlt; linarith
        simp only [zigZagPreS]
        rw [zigZagPreSPos_on_leftLeg ha1 (m + 1) hlo hhi, hTval]
        simp only [tFind] at hlt
        linarith
    · have hRge := zigZagPreR_nonneg ha1 hs
      rw [hTval]
      linarith
  · intro pS pR T hR_pre hcap
    have hT_ge : tFind ≤ T := by
      by_contra hlt
      push Not at hlt
      have hpos := hR_pre T hcap.1 hlt.le
      have hRge := zigZagPreR_nonneg ha1 hcap.1
      have hmeet : pR.pos T = -d := by
        have h := hcap.2.2; rw [targetPosToward_left I rfl] at h; simpa [I] using h
      linarith
    have hR_tFind : pR.pos tFind = zigZagMeetPos a (m + 1) + (zigZagMeetPos a (m + 1) + d) := by
      rw [hR_pre tFind htFind_pos.le le_rfl]
      simp only [zigZagPreR]
      rw [zigZagPreRPos_on_rightLeg ha1 (m + 1) (by simp only [tFind]; linarith)
        (by simp only [tFind]; linarith)]
      simp only [tFind]
      ring
    have hmeet : pR.pos T = -d := by
      have h := hcap.2.2; rw [targetPosToward_left I rfl] at h; simpa [I] using h
    have hlip := pR.neg_sub_le_sub hT_ge
    rw [hR_tFind, hmeet] at hlip
    have hT_low : zigZagMeetTime a (m + 1) + 3 * zigZagMeetPos a (m + 1) + 3 * d ≤ T := by
      simp only [tFind] at hlip; linarith
    have hTm1_lo : (412 / 100 : ℝ) * a ^ (2 * m) - 2 ≤ zigZagMeetTime a (m + 1) := by
      rw [zigZagMeetTime_closed ha1.ne', hpow2, le_div_iff₀ (sub_pos.mpr ha1)]
      norm_num at ha2_lo
      nlinarith
    have hym1_lo : (47 / 100 : ℝ) * a ^ (2 * m) ≤ zigZagMeetPos a (m + 1) := by
      rw [hym1_closed, hpow2, le_div_iff₀ (by positivity)]
      have hnum_lo : (65 / 100 : ℝ) * ((33 / 20 : ℝ) ^ 2 * a ^ (2 * m)) ≤
          (a - 1) * (a ^ 2 * a ^ (2 * m) + 1) := by
        have h1 : (65 / 100 : ℝ) < a - 1 := by linarith
        have h2 : (33 / 20 : ℝ) ^ 2 * a ^ (2 * m) ≤ a ^ 2 * a ^ (2 * m) + 1 := by nlinarith
        nlinarith
      have hrhs_hi : (47 / 100 : ℝ) * a ^ (2 * m) * (a ^ 2 + 1) ≤
          (47 / 100 : ℝ) * ((83 / 50 : ℝ) ^ 2 + 1) * a ^ (2 * m) := by nlinarith
      norm_num at hnum_lo hrhs_hi
      linarith
    have hratio_gt : (721 / 100 : ℝ) < competitiveRatio T (tOptToward I) := by
      rw [lt_competitiveRatio_toward_iff]
      simp only [I, add_zero, mul_one, d] at *
      linarith
    exact lt_trans (zigZagBound_zero_lt ha0 hroot) hratio_gt

/-- Concrete `m = 0` Case-2 Refutation of Theorem 2 (`main.tex:320-332`) at `v = 0` and
`d = 101 / 100 ≥ 1` on the left half-line. -/
theorem zigZagTillMeeting_theorem_refuted {a : ℝ} (ha0 : 0 < a) (hroot : zigZagPoly 0 a = 0) :
    ∃ (ha1 : 1 < a) (I : TargetInstance) (tFind : ℝ),
      I.dir = .left ∧ I.speed = 0 ∧ I.dist = 101 / 100 ∧ 0 < tFind ∧
      (∀ s, 0 ≤ s → s < tFind →
        (zigZagPreS a ha1).pos s ≠ targetPosToward I s ∧
        (zigZagPreR a ha1).pos s ≠ targetPosToward I s) ∧
      (∀ (pS pR : RobotTrajectory) (T : ℝ),
        (∀ s, 0 ≤ s → s ≤ tFind → pR.pos s = (zigZagPreR a ha1).pos s) →
        CapturesAt pS pR (targetPosToward I) T →
        zigZagBound 0 a < competitiveRatio T (tOptToward I)) := by
  have ⟨halo, hahi⟩ := zigZag_root_zero_bounds ha0 hroot
  have ha1 : 1 < a := by linarith
  let I : TargetInstance := ⟨.left, 101 / 100, 0, by norm_num, le_rfl⟩
  let tFind : ℝ := 1 + 2 * a + 1 / 100
  have htFind_pos : 0 < tFind := by simp only [tFind]; linarith
  refine ⟨ha1, I, tFind, rfl, rfl, rfl, htFind_pos, ?_, ?_⟩
  · intro s hs hlt
    have hTval : targetPosToward I s = -(101 / 100 : ℝ) := by
      rw [targetPosToward_left I rfl]; simp [I]
    refine ⟨?_, ?_⟩
    · by_cases hs1 : s ≤ zigZagMeetTime a 1
      · have hSge := zigZagPreS_ge_neg_pow ha1 0 hs hs1
        simp only [mul_zero, pow_zero] at hSge
        rw [hTval]
        linarith
      · push Not at hs1
        have hlo : zigZagMeetTime a 1 ≤ s := hs1.le
        have hhi : s ≤ zigZagMeetTime a 1 + zigZagMeetPos a 1 + a ^ (2 * 1) := by
          simp only [zigZagMeetTime, zigZagMeetPos]
          simp only [tFind] at hlt
          norm_num
          nlinarith
        simp only [zigZagPreS]
        rw [zigZagPreSPos_on_leftLeg ha1 1 hlo hhi, hTval]
        simp only [zigZagMeetTime, zigZagMeetPos]
        simp only [tFind] at hlt
        norm_num
        linarith
    · have hRge := zigZagPreR_nonneg ha1 hs
      rw [hTval]
      linarith
  · intro pS pR T hR_pre hcap
    have hT_ge : tFind ≤ T := by
      by_contra hlt
      push Not at hlt
      have hpos := hR_pre T hcap.1 hlt.le
      have hRge := zigZagPreR_nonneg ha1 hcap.1
      have hmeet : pR.pos T = -(101 / 100 : ℝ) := by
        have h := hcap.2.2; rw [targetPosToward_left I rfl] at h; simpa [I] using h
      linarith
    have hR_pos : (zigZagPreR a ha1).pos tFind = 2 * a - 99 / 100 := by
      have hlo : zigZagMeetTime a 1 ≤ tFind := by
        simp only [zigZagMeetTime, tFind]; norm_num; linarith
      have hhi : tFind ≤ zigZagMeetTime a 1 + a ^ (2 * 1 + 1) - zigZagMeetPos a 1 := by
        simp only [zigZagMeetTime, zigZagMeetPos, tFind]
        norm_num
        have ha3 : (33 / 20 : ℝ) ^ 3 < a ^ 3 := by gcongr
        norm_num at ha3
        linarith
      simp only [zigZagPreR]
      rw [zigZagPreRPos_on_rightLeg ha1 1 hlo hhi]
      simp only [zigZagMeetTime, zigZagMeetPos, tFind]
      norm_num
      ring
    have hmeetR : pR.pos T = -(101 / 100 : ℝ) := by
      have h := hcap.2.2; rw [targetPosToward_left I rfl] at h; simpa [I] using h
    have hlip := pR.neg_sub_le_sub hT_ge
    rw [hR_pre tFind htFind_pos.le le_rfl, hR_pos, hmeetR] at hlip
    have hT_low : 1 + 4 * a + 3 / 100 ≤ T := by simp only [tFind] at hlip; linarith
    have hratio_gt : (721 / 100 : ℝ) < competitiveRatio T (tOptToward I) := by
      rw [lt_competitiveRatio_toward_iff]
      simp only [I, add_zero, mul_one]
      linarith
    exact lt_trans (zigZagBound_zero_lt ha0 hroot) hratio_gt

/-- Exact value `zigZagPoly (1 / 3) 1 = 0` at the triple-agreement point `v = 1 / 3`. -/
theorem zigZagPoly_one_third_one : zigZagPoly (1 / 3) 1 = 0 := by
  unfold zigZagPoly; norm_num

/-- Exact value `zigZagBound (1 / 3) 1 = 4` at the triple-agreement point `v = 1 / 3`. -/
theorem zigZagBound_one_third_one : zigZagBound (1 / 3) 1 = 4 := by
  unfold zigZagBound zigZagDenom; norm_num

/-- Standing-hypothesis non-vacuity witness for the Theorem 2 refutation:
`zigZagPoly 0` admits a unique positive root `a > 1`. -/
theorem zigZagTillMeeting_refutation_nonvacuous :
    ∃ a : ℝ, 0 < a ∧ zigZagPoly 0 a = 0 := by
  obtain ⟨a, ha, _⟩ := zigZagPoly_exists_unique_pos_root le_rfl zero_lt_one
  exact ⟨a, ha⟩

end

end Papers.arxiv_2508_04870
