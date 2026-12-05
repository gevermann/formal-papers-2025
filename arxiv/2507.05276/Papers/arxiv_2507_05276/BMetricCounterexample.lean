module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Khandani, "A Study of Kirk's
   Asymptotic Contractions via Leader Contractions", arXiv:2507.05276,
   https://arxiv.org/abs/2507.05276. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.BMetricSpace.Basic
public import PaperLib.Topology.BMetricSpace.InducedTopology
public import Mathlib.Data.Int.Log
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# Complete $b$-Metric Counterexample for Leader and Asymptotic Kirk Contractions

This module constructs under standard Lean axioms an explicit complete Bakhtin–Czerwik
$b$-metric space $(\mathbb{N}, \Delta)$ with relaxed triangle constant $s = 8/3 > 1$, equipped
with the successor shift $T(n) = n + 1$ and an explicit right-continuous control function
$\phi : \mathbb{R} \to \mathbb{R}$, showing that fixed-point and Picard-orbit convergence results
for Leader contractions and asymptotic Kirk contractions fail on general $b$-metric spaces when
$s > 1$:

1. **Harmonic base metric**: partial harmonic sums `harmonicSum`, the ordinary metric
   `harmonicDist`, strict shift decay, $O(1/j)$ tail decay under simultaneous shifts, divergence
   of `harmonicSum`, and uniform positive separation from any fixed point.
2. **Dyadic exit-time $b$-metric (`harmonicBMetric`)**: using `Int.clog 2` and the least shift
   time `harmonicExitTime` needed to drop a dyadic scale, `harmonicBMetric` satisfies the global
   comparison $\frac{3}{4} d_H \le \Delta \le 2 d_H$, hence is a complete $b$-metric on
   $\mathbb{N}$ with $s = 8/3$ (failing $s = 1$) whose ball-generated topology
   `BMetric.inducedTopology harmonicBMetric` is discrete.
3. **Shift dynamics and right-continuous control (`shiftNat`, `harmonicControlPhi`)**: `shiftNat`
   is continuous for `inducedTopology harmonicBMetric`, has a sequentially closed graph, and
   satisfies $\Delta(T^k m, T^k n) \le \phi(\Delta(m, n))$ for all $k \ge 1$ and all $m, n \in
   \mathbb{N}$, where $\phi(0) = 0$, $0 < \phi(t) < t$ for all $t > 0$, and $\phi$ is
   right-continuous (hence right-upper semicontinuous) on all of $\mathbb{R}$. Consequently
   `shiftNat` satisfies both the Meir–Keeler ($r = 1$) and Leader contraction conditions, yet
   every Picard orbit is unbounded, non-Cauchy, and divergent, and `shiftNat` has no fixed point.

## Main declarations

- `Papers.arxiv_2507_05276.harmonicSum`, `Papers.arxiv_2507_05276.harmonicDist`.
- `Papers.arxiv_2507_05276.harmonicExitTime`, `Papers.arxiv_2507_05276.harmonicBMetric`,
  `Papers.arxiv_2507_05276.isBMetric_harmonicBMetric`,
  `Papers.arxiv_2507_05276.not_isBMetric_one_harmonicBMetric`,
  `Papers.arxiv_2507_05276.isComplete_harmonicBMetric`,
  `Papers.arxiv_2507_05276.inducedTopology_harmonicBMetric_eq_bot`.
- `Papers.arxiv_2507_05276.shiftNat`, `Papers.arxiv_2507_05276.continuous_shiftNat`,
  `Papers.arxiv_2507_05276.shiftNat_complete_graph`,
  `Papers.arxiv_2507_05276.not_isFixedPt_shiftNat`.
- `Papers.arxiv_2507_05276.harmonicControlPhi`,
  `Papers.arxiv_2507_05276.harmonicControlPhi_zero`,
  `Papers.arxiv_2507_05276.mapsTo_harmonicControlPhi_Ici`,
  `Papers.arxiv_2507_05276.harmonicControlPhi_pos_and_lt`,
  `Papers.arxiv_2507_05276.continuousWithinAt_harmonicControlPhi_Ici`,
  `Papers.arxiv_2507_05276.upperSemicontinuousWithinAt_harmonicControlPhi_Ici`,
  `Papers.arxiv_2507_05276.harmonicBMetric_iterate_shiftNat_le_controlPhi`,
  `Papers.arxiv_2507_05276.shiftNat_meirKeeler_contraction`,
  `Papers.arxiv_2507_05276.shiftNat_leader_contraction`.
- `Papers.arxiv_2507_05276.not_isBoundedSet_orbit_shiftNat`,
  `Papers.arxiv_2507_05276.not_isCauchySeq_orbit_shiftNat`,
  `Papers.arxiv_2507_05276.not_exists_convergesTo_orbit_shiftNat`,
  `Papers.arxiv_2507_05276.exists_complete_bMetric_counterexample`.

## Source correspondence

- `manuscript.tex`:
  - Section 2 (`\label{leader_fixed}`, lines 208–210), Section 3 (`\label{kirk_leader}`, lines
    247–261; `\label{sub_converge}`, lines 299–301; unnumbered extension theorem, lines 488–504):
    counterexample on a complete $b$-metric space with $s = 8/3 > 1$ showing that $s = 1$ (an
    ordinary metric space) is required for Picard orbit convergence and fixed-point existence.

## Formalization Notes

- In `arXiv:2507.05276`, Leader's fixed-point theorem (`\label{leader_fixed}`, lines 208–210),
  the orbit-convergence claim of `\label{kirk_leader}` (line 260) and `\label{sub_converge}`
  (lines 299–301), and the unnumbered main theorem (lines 488–504) are stated for arbitrary
  $b$-metric spaces $(X, \Delta)$ without restricting the triangle constant to $s = 1$. On the
  complete $b$-metric space $(\mathbb{N}, \mathrm{harmonicBMetric})$ ($s = 8/3$) constructed here,
  `shiftNat` is continuous, has a sequentially closed graph, and satisfies both the Leader
  contraction condition and the constant-sequence asymptotic contraction inequality with the
  right-continuous control function `harmonicControlPhi`, yet every Picard orbit is unbounded and
  fails to converge, and `shiftNat` admits no fixed point.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2507_05276

/-! ### Base Harmonic Metric on `ℕ` -/

/-- The $n$-th partial harmonic sum $H_n = \sum_{i=0}^{n-1} \frac{1}{i + 1}$. -/
noncomputable def harmonicSum (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1)

/-- Definitional unfolding of `harmonicSum`. -/
lemma harmonicSum_def (n : ℕ) :
    harmonicSum n = ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) := rfl

/-- `harmonicSum` at `0` vanishes. -/
@[simp, grind =]
lemma harmonicSum_zero : harmonicSum 0 = 0 := by
  simp [harmonicSum]

/-- One-step recurrence $H_{n+1} = H_n + \frac{1}{n + 1}$. -/
@[simp, grind =]
lemma harmonicSum_succ (n : ℕ) :
    harmonicSum (n + 1) = harmonicSum n + 1 / ((n : ℝ) + 1) := by
  simp [harmonicSum, Finset.sum_range_succ]

/-- Every partial harmonic sum is nonnegative. -/
lemma harmonicSum_nonneg (n : ℕ) : 0 ≤ harmonicSum n :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- `harmonicSum` is strictly increasing on `ℕ`. -/
theorem strictMono_harmonicSum : StrictMono harmonicSum :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [harmonicSum_succ]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- Partial harmonic sums tend to $+\infty$ as $n \to \infty$. -/
theorem tendsto_harmonicSum_atTop : Tendsto harmonicSum atTop atTop :=
  Real.tendsto_sum_range_one_div_nat_succ_atTop

/-- Partial harmonic sums are unbounded above. -/
theorem exists_gt_harmonicSum (M : ℝ) : ∃ n : ℕ, M < harmonicSum n := by
  rcases eventually_atTop.mp (tendsto_atTop.mp tendsto_harmonicSum_atTop (M + 1)) with ⟨n, hn⟩
  have hle : M + 1 ≤ harmonicSum n := hn n le_rfl
  exact ⟨n, by linarith⟩

private lemma harmonicSum_add_sub (m k : ℕ) :
    harmonicSum (m + k) - harmonicSum m =
      ∑ j ∈ Finset.range k, (1 : ℝ) / (((m + j : ℕ) : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, harmonicSum_succ, Finset.sum_range_succ]
    linarith

private lemma harmonicSum_sub_le_div (m k : ℕ) :
    harmonicSum (m + k) - harmonicSum m ≤ (k : ℝ) / ((m : ℝ) + 1) := by
  rw [harmonicSum_add_sub]
  have hle :
      ∑ j ∈ Finset.range k, (1 : ℝ) / (((m + j : ℕ) : ℝ) + 1) ≤
        ∑ _j ∈ Finset.range k, (1 : ℝ) / ((m : ℝ) + 1) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast (by omega : m + 1 ≤ m + j + 1)
  simpa [Finset.sum_const, div_eq_mul_inv] using hle

/-- The base harmonic distance $d_H(m, n) = |H_m - H_n|$ on `ℕ`. -/
noncomputable def harmonicDist (m n : ℕ) : ℝ :=
  |harmonicSum m - harmonicSum n|

/-- Definitional unfolding of `harmonicDist`. -/
lemma harmonicDist_def (m n : ℕ) :
    harmonicDist m n = |harmonicSum m - harmonicSum n| := rfl

/-- Pointwise formula for `harmonicDist`. -/
@[grind =]
lemma harmonicDist_apply (m n : ℕ) :
    harmonicDist m n = |harmonicSum m - harmonicSum n| := rfl

/-- Self-distance vanishes for `harmonicDist`. -/
@[simp, grind =]
lemma harmonicDist_self (n : ℕ) : harmonicDist n n = 0 := by
  simp [harmonicDist]

/-- Symmetry of `harmonicDist`. -/
lemma harmonicDist_comm (m n : ℕ) : harmonicDist m n = harmonicDist n m :=
  abs_sub_comm _ _

/-- Nonnegativity of `harmonicDist`. -/
lemma harmonicDist_nonneg (m n : ℕ) : 0 ≤ harmonicDist m n :=
  abs_nonneg _

/-- `harmonicDist m n = 0` if and only if `m = n`. -/
@[simp, grind =]
lemma harmonicDist_eq_zero_iff {m n : ℕ} : harmonicDist m n = 0 ↔ m = n := by
  rw [harmonicDist_apply, abs_eq_zero, sub_eq_zero]
  exact strictMono_harmonicSum.injective.eq_iff

/-- `harmonicDist m n` is strictly positive whenever `m ≠ n`. -/
lemma harmonicDist_pos_of_ne {m n : ℕ} (hmn : m ≠ n) : 0 < harmonicDist m n :=
  lt_of_le_of_ne (harmonicDist_nonneg m n) (Ne.symm (mt harmonicDist_eq_zero_iff.mp hmn))

/-- Ordinary triangle inequality for `harmonicDist`. -/
lemma harmonicDist_triangle (a b c : ℕ) :
    harmonicDist a c ≤ harmonicDist a b + harmonicDist b c :=
  abs_sub_le (harmonicSum a) (harmonicSum b) (harmonicSum c)

private lemma harmonicDist_of_le {m n : ℕ} (hmn : m ≤ n) :
    harmonicDist m n = harmonicSum n - harmonicSum m := by
  rw [harmonicDist_comm, harmonicDist_apply,
    abs_of_nonneg (sub_nonneg.mpr (strictMono_harmonicSum.monotone hmn))]

/-- Uniform separation from a fixed point $m$: for all $n \ne m$,
$d_H(m, n) \ge \frac{1}{m + 1}$. -/
lemma one_div_succ_le_harmonicDist {m n : ℕ} (hmn : m ≠ n) :
    1 / ((m : ℝ) + 1) ≤ harmonicDist m n := by
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hle : m + 1 ≤ n := hlt
    have hm1 : harmonicSum (m + 1) ≤ harmonicSum n := strictMono_harmonicSum.monotone hle
    rw [harmonicDist_of_le hlt.le]
    have hsucc := harmonicSum_succ m
    linarith
  · have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hprev : harmonicSum (m - 1 + 1) = harmonicSum (m - 1) + 1 / (((m - 1 : ℕ) : ℝ) + 1) :=
      harmonicSum_succ (m - 1)
    have hm_eq : m - 1 + 1 = m := by omega
    have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm_eq
    rw [hm_eq, hcast] at hprev
    have hn_le : harmonicSum n ≤ harmonicSum (m - 1) :=
      strictMono_harmonicSum.monotone (by omega : n ≤ m - 1)
    have hdiv : 1 / ((m : ℝ) + 1) ≤ 1 / (m : ℝ) :=
      one_div_le_one_div_of_le hm_pos (by linarith)
    rw [harmonicDist_comm, harmonicDist_of_le hgt.le]
    linarith

/-- Simultaneous successor shift strictly decreases `harmonicDist` on distinct points. -/
lemma harmonicDist_succ_lt {m n : ℕ} (hmn : m ≠ n) :
    harmonicDist (m + 1) (n + 1) < harmonicDist m n := by
  wlog hlt : m < n generalizing m n
  · rw [harmonicDist_comm (m + 1), harmonicDist_comm m]
    exact this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)
  rw [harmonicDist_of_le (Nat.add_le_add_right hlt.le 1), harmonicDist_of_le hlt.le,
    harmonicSum_succ, harmonicSum_succ]
  have hdiv : 1 / ((n : ℝ) + 1) < 1 / ((m : ℝ) + 1) :=
    one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hlt 1)
  linarith

/-- Quantitative decay of `harmonicDist` under simultaneous shift by $j$ steps. -/
lemma harmonicDist_add_le (m n j : ℕ) :
    harmonicDist (m + j) (n + j) ≤ ((max m n - min m n : ℕ) : ℝ) / ((j : ℝ) + 1) := by
  wlog hle : m ≤ n generalizing m n
  · rw [harmonicDist_comm, max_comm, min_comm]
    exact this n m (le_of_not_ge hle)
  have hdiff : m + j + (n - m) = n + j := by omega
  rw [max_eq_right hle, min_eq_left hle, harmonicDist_of_le (Nat.add_le_add_right hle j), ← hdiff]
  calc
    harmonicSum (m + j + (n - m)) - harmonicSum (m + j)
      ≤ ((n - m : ℕ) : ℝ) / (((m + j : ℕ) : ℝ) + 1) := harmonicSum_sub_le_div (m + j) (n - m)
    _ ≤ ((n - m : ℕ) : ℝ) / ((j : ℝ) + 1) := by
      refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_
      exact_mod_cast (by omega : j + 1 ≤ m + j + 1)

/-- For every $\varepsilon > 0$ and $m, n \in \mathbb{N}$, a sufficiently large simultaneous shift
$j \ge 1$ makes $d_H(m + j, n + j) \le \varepsilon$. -/
lemma exists_shift_harmonicDist_le (m n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j : ℕ, 1 ≤ j ∧ harmonicDist (m + j) (n + j) ≤ ε := by
  let D : ℝ := ((max m n - min m n : ℕ) : ℝ)
  rcases exists_nat_gt (D / ε) with ⟨j, hj⟩
  refine ⟨j + 1, by omega, ?_⟩
  have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) + 1 := by positivity
  calc
    harmonicDist (m + (j + 1)) (n + (j + 1))
      ≤ D / (((j + 1 : ℕ) : ℝ) + 1) := harmonicDist_add_le m n (j + 1)
    _ ≤ ε := by
      rw [div_le_iff₀ hj_pos]
      have hgt : D / ε < ((j + 1 : ℕ) : ℝ) + 1 := by
        have hcast : (j : ℝ) < ((j + 1 : ℕ) : ℝ) + 1 := by
          push_cast
          linarith
        exact hj.trans hcast
      have hmul := (div_lt_iff₀ hε).mp hgt
      linarith

/-! ### Dyadic Exit Time and the Complete $b$-Metric `harmonicBMetric` -/

/-- For distinct $m, n \in \mathbb{N}$ (and `0` when $m = n$), the least positive shift $j \ge 1$
at which $d_H(m + j, n + j)$ drops into the next lower dyadic band $\le 2^{k - 1}$, where
$k = \mathrm{Int.clog}\ 2\ (d_H(m, n))$. -/
noncomputable def harmonicExitTime (m n : ℕ) : ℕ := by
  classical
  exact if m = n then 0
    else Nat.find (exists_shift_harmonicDist_le m n
      (zpow_pos (by norm_num : (0 : ℝ) < 2) (Int.clog 2 (harmonicDist m n) - 1)))

/-- Definitional unfolding of `harmonicExitTime` on equal inputs. -/
@[simp, grind =]
lemma harmonicExitTime_self (n : ℕ) : harmonicExitTime n n = 0 := by
  simp [harmonicExitTime]

/-- Symmetry of `harmonicExitTime`. -/
lemma harmonicExitTime_comm (m n : ℕ) : harmonicExitTime m n = harmonicExitTime n m := by
  by_cases hmn : m = n
  · subst hmn
    rfl
  · have hnm : n ≠ m := Ne.symm hmn
    unfold harmonicExitTime
    simp only [hmn, hnm, ↓reduceIte, harmonicDist_comm m n]
    refine Nat.find_congr' ?_
    intro j
    rw [harmonicDist_comm (m + j) (n + j)]

private lemma harmonicExitTime_spec {m n : ℕ} (hmn : m ≠ n) :
    1 ≤ harmonicExitTime m n ∧
      harmonicDist (m + harmonicExitTime m n) (n + harmonicExitTime m n) ≤
        (2 : ℝ) ^ (Int.clog 2 (harmonicDist m n) - 1) := by
  unfold harmonicExitTime
  simp only [hmn, ↓reduceIte]
  exact Nat.find_spec (exists_shift_harmonicDist_le m n
    (zpow_pos (by norm_num : (0 : ℝ) < 2) (Int.clog 2 (harmonicDist m n) - 1)))

private lemma harmonicExitTime_min {m n j : ℕ} (hmn : m ≠ n) (hj1 : 1 ≤ j)
    (hjlt : j < harmonicExitTime m n) :
    (2 : ℝ) ^ (Int.clog 2 (harmonicDist m n) - 1) < harmonicDist (m + j) (n + j) := by
  have hlt :
      j < Nat.find (exists_shift_harmonicDist_le m n
        (zpow_pos (by norm_num : (0 : ℝ) < 2) (Int.clog 2 (harmonicDist m n) - 1))) := by
    unfold harmonicExitTime at hjlt
    simpa [hmn] using hjlt
  have hnot := Nat.find_min _ hlt
  push Not at hnot
  exact hnot hj1

/-- For $m \ne n$, `harmonicExitTime m n ≥ 1`. -/
lemma one_le_harmonicExitTime {m n : ℕ} (hmn : m ≠ n) : 1 ≤ harmonicExitTime m n :=
  (harmonicExitTime_spec hmn).1

/-- Dyadic grid point $v_{k, \ell} = 2^k \left(1 - \frac{1}{2(\ell + 1)}\right)$ inside the
half-open dyadic interval $[2^{k - 1}, 2^k)$. -/
noncomputable def dyadicGridVal (k : ℤ) (ℓ : ℕ) : ℝ :=
  (2 : ℝ) ^ k * (1 - 1 / (2 * ((ℓ : ℝ) + 1)))

private lemma dyadicGridVal_zero (k : ℤ) : dyadicGridVal k 0 = (2 : ℝ) ^ (k - 1) := by
  rw [dyadicGridVal, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  norm_num
  ring

private lemma dyadicGridVal_one (k : ℤ) : dyadicGridVal k 1 = (3 / 4 : ℝ) * (2 : ℝ) ^ k := by
  rw [dyadicGridVal]
  norm_num
  ring

private lemma dyadicGridVal_strictMono (k : ℤ) : StrictMono (dyadicGridVal k) := by
  intro a b hab
  unfold dyadicGridVal
  refine mul_lt_mul_of_pos_left ?_ (zpow_pos (by norm_num) k)
  have hdiv : 1 / (2 * ((b : ℝ) + 1)) < 1 / (2 * ((a : ℝ) + 1)) := by
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    linarith
  linarith

private lemma dyadicGridVal_lt_zpow (k : ℤ) (ℓ : ℕ) : dyadicGridVal k ℓ < (2 : ℝ) ^ k := by
  unfold dyadicGridVal
  have hpos : (0 : ℝ) < 1 / (2 * ((ℓ : ℝ) + 1)) := by positivity
  have hlt : 1 - 1 / (2 * ((ℓ : ℝ) + 1)) < 1 := by linarith
  simpa using mul_lt_mul_of_pos_left hlt (zpow_pos (by norm_num : (0 : ℝ) < 2) k)

private lemma three_quarters_mul_le_dyadicGridVal (k : ℤ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (3 / 4 : ℝ) * (2 : ℝ) ^ k ≤ dyadicGridVal k ℓ := by
  rw [← dyadicGridVal_one]
  exact (dyadicGridVal_strictMono k).monotone hℓ

/-- The explicit complete $b$-metric $\Delta$ on `ℕ` with triangle constant $s = 8/3$, defined by
$\Delta(m, m) = 0$ and $\Delta(m, n) = 2^k \left(1 - \frac{1}{2(L + 1)}\right)$ for $m \ne n$,
where $k = \mathrm{Int.clog}\ 2\ (d_H(m, n))$ and $L = \mathrm{harmonicExitTime}(m, n) \ge 1$. -/
noncomputable def harmonicBMetric (m n : ℕ) : ℝ :=
  if m = n then 0
  else dyadicGridVal (Int.clog 2 (harmonicDist m n)) (harmonicExitTime m n)

/-- Definitional unfolding of `harmonicBMetric`. -/
lemma harmonicBMetric_def (m n : ℕ) :
    harmonicBMetric m n =
      if m = n then 0
      else (2 : ℝ) ^ Int.clog 2 (harmonicDist m n) *
        (1 - 1 / (2 * ((harmonicExitTime m n : ℝ) + 1))) := rfl

/-- Self-distance vanishes for `harmonicBMetric`. -/
@[simp, grind =]
lemma harmonicBMetric_self (n : ℕ) : harmonicBMetric n n = 0 := by
  simp [harmonicBMetric]

/-- Formula for `harmonicBMetric m n` when `m ≠ n`. -/
lemma harmonicBMetric_of_ne {m n : ℕ} (hmn : m ≠ n) :
    harmonicBMetric m n =
      (2 : ℝ) ^ Int.clog 2 (harmonicDist m n) *
        (1 - 1 / (2 * ((harmonicExitTime m n : ℝ) + 1))) :=
  ite_eq_right hmn

/-- Symmetry of `harmonicBMetric`. -/
lemma harmonicBMetric_comm (m n : ℕ) : harmonicBMetric m n = harmonicBMetric n m := by
  by_cases hmn : m = n
  · subst hmn
    rfl
  · unfold harmonicBMetric
    rw [ite_eq_right hmn, ite_eq_right (Ne.symm hmn), harmonicDist_comm m n,
      harmonicExitTime_comm m n]

/-- Lower comparison bound: $\frac{3}{4} d_H(m, n) \le \Delta(m, n)$ for all $m, n \in
\mathbb{N}$. -/
theorem three_quarters_harmonicDist_le_harmonicBMetric (m n : ℕ) :
    (3 / 4 : ℝ) * harmonicDist m n ≤ harmonicBMetric m n := by
  by_cases hmn : m = n
  · subst hmn
    simp
  · unfold harmonicBMetric
    rw [ite_eq_right hmn]
    have hd_le : harmonicDist m n ≤ (2 : ℝ) ^ Int.clog 2 (harmonicDist m n) := by
      simpa using Int.self_le_zpow_clog (R := ℝ) (by decide : 1 < 2) (harmonicDist m n)
    have hgrid := three_quarters_mul_le_dyadicGridVal
      (Int.clog 2 (harmonicDist m n)) (one_le_harmonicExitTime hmn)
    linarith

/-- Upper comparison bound: $\Delta(m, n) \le 2 d_H(m, n)$ for all $m, n \in \mathbb{N}$. -/
theorem harmonicBMetric_le_two_harmonicDist (m n : ℕ) :
    harmonicBMetric m n ≤ 2 * harmonicDist m n := by
  by_cases hmn : m = n
  · subst hmn
    simp
  · unfold harmonicBMetric
    rw [ite_eq_right hmn]
    have hpos := harmonicDist_pos_of_ne hmn
    have hpred : (2 : ℝ) ^ (Int.clog 2 (harmonicDist m n) - 1) < harmonicDist m n := by
      simpa using Int.zpow_pred_clog_lt_self (R := ℝ) (by decide : 1 < 2) hpos
    have hzpow : (2 : ℝ) ^ Int.clog 2 (harmonicDist m n) =
        2 * (2 : ℝ) ^ (Int.clog 2 (harmonicDist m n) - 1) := by
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      ring
    have hlt := dyadicGridVal_lt_zpow (Int.clog 2 (harmonicDist m n)) (harmonicExitTime m n)
    linarith

/-- Nonnegativity of `harmonicBMetric`. -/
lemma harmonicBMetric_nonneg (m n : ℕ) : 0 ≤ harmonicBMetric m n := by
  linarith [harmonicDist_nonneg m n, three_quarters_harmonicDist_le_harmonicBMetric m n]

/-- `harmonicBMetric` vanishes if and only if its arguments are equal. -/
@[simp, grind =]
lemma harmonicBMetric_eq_zero_iff {m n : ℕ} : harmonicBMetric m n = 0 ↔ m = n := by
  constructor
  · intro h0
    have hle := three_quarters_harmonicDist_le_harmonicBMetric m n
    have hd0 : harmonicDist m n = 0 :=
      le_antisymm (by linarith) (harmonicDist_nonneg m n)
    exact harmonicDist_eq_zero_iff.mp hd0
  · rintro rfl
    exact harmonicBMetric_self m

/-- `harmonicBMetric` is a $b$-metric on `ℕ` with relaxed triangle constant $s = 8/3$. -/
theorem isBMetric_harmonicBMetric : BMetric.IsBMetric (8 / 3) harmonicBMetric := by
  refine ⟨by norm_num, harmonicBMetric_nonneg, fun _ _ ↦ harmonicBMetric_eq_zero_iff,
    harmonicBMetric_comm, fun a c b ↦ ?_⟩
  have h1 := harmonicBMetric_le_two_harmonicDist a c
  have h2 := harmonicDist_triangle a b c
  have h3 := three_quarters_harmonicDist_le_harmonicBMetric a b
  have h4 := three_quarters_harmonicDist_le_harmonicBMetric b c
  linarith

/-- `harmonicBMetric` fails the ordinary metric triangle inequality ($s = 1$), confirming that
$(\mathbb{N}, \Delta)$ is a genuine non-metric $b$-metric space. -/
theorem not_isBMetric_one_harmonicBMetric : ¬ BMetric.IsBMetric 1 harmonicBMetric := by
  intro hd
  have h01_dist : harmonicDist 0 1 = 1 := by
    norm_num [harmonicDist, harmonicSum]
  have h01_clog : Int.clog 2 (harmonicDist 0 1) = 0 := by
    rw [h01_dist]
    exact Int.clog_one_right 2
  have h01 : harmonicBMetric 0 1 ≤ 1 := by
    have hlt := dyadicGridVal_lt_zpow (Int.clog 2 (harmonicDist 0 1)) (harmonicExitTime 0 1)
    rw [h01_clog, zpow_zero] at hlt
    unfold harmonicBMetric
    rw [ite_eq_right (by decide : 0 ≠ 1), h01_clog]
    exact hlt.le
  have h14_dist : harmonicDist 1 4 = 13 / 12 := by
    norm_num [harmonicDist, harmonicSum, Finset.sum_range_succ]
  have h14_clog : Int.clog 2 (harmonicDist 1 4) = 1 := by
    apply le_antisymm
    · rw [← Int.le_zpow_iff_clog_le (by decide : 1 < 2) (by positivity)]
      norm_num [h14_dist]
    · have hlt : ((2 : ℕ) : ℝ) ^ (0 : ℤ) < harmonicDist 1 4 := by norm_num [h14_dist]
      have h0lt := (Int.zpow_lt_iff_lt_clog (by decide : 1 < 2) (by positivity)).mp hlt
      omega
  have h14 : harmonicBMetric 1 4 ≤ 2 := by
    have hlt := dyadicGridVal_lt_zpow (Int.clog 2 (harmonicDist 1 4)) (harmonicExitTime 1 4)
    rw [h14_clog] at hlt
    have hz : (2 : ℝ) ^ (1 : ℤ) = 2 := by norm_num
    rw [hz] at hlt
    unfold harmonicBMetric
    rw [ite_eq_right (by decide : 1 ≠ 4), h14_clog]
    exact hlt.le
  have h04_dist : harmonicDist 0 4 = 25 / 12 := by
    norm_num [harmonicDist, harmonicSum, Finset.sum_range_succ]
  have h04_clog : Int.clog 2 (harmonicDist 0 4) = 2 := by
    apply le_antisymm
    · rw [← Int.le_zpow_iff_clog_le (by decide : 1 < 2) (by positivity)]
      norm_num [h04_dist]
    · have hlt : ((2 : ℕ) : ℝ) ^ (1 : ℤ) < harmonicDist 0 4 := by norm_num [h04_dist]
      have h1lt := (Int.zpow_lt_iff_lt_clog (by decide : 1 < 2) (by positivity)).mp hlt
      omega
  have h04 : (3 : ℝ) ≤ harmonicBMetric 0 4 := by
    have h1le := one_le_harmonicExitTime (by decide : 0 ≠ 4)
    have hmono := (dyadicGridVal_strictMono 2).monotone h1le
    have hv1 : dyadicGridVal 2 1 = 3 := by norm_num [dyadicGridVal]
    unfold harmonicBMetric
    rw [ite_eq_right (by decide : 0 ≠ 4), h04_clog]
    linarith
  have h01_strict : harmonicBMetric 0 1 < 1 := by
    have hlt := dyadicGridVal_lt_zpow (Int.clog 2 (harmonicDist 0 1)) (harmonicExitTime 0 1)
    rw [h01_clog, zpow_zero] at hlt
    unfold harmonicBMetric
    rw [ite_eq_right (by decide : 0 ≠ 1), h01_clog]
    exact hlt
  have htri := hd.triangle 0 4 1
  linarith

/-- Uniform isolation of every point $m \in \mathbb{N}$ in `harmonicBMetric`: for every $n \ne m$,
$\Delta(m, n) \ge \frac{3}{4(m + 1)}$. -/
lemma isolation_le_harmonicBMetric {m n : ℕ} (hmn : m ≠ n) :
    3 / (4 * ((m : ℝ) + 1)) ≤ harmonicBMetric m n := by
  have h1 := one_div_succ_le_harmonicDist hmn
  have h2 := three_quarters_harmonicDist_le_harmonicBMetric m n
  have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hrew : (3 / 4 : ℝ) * (1 / ((m : ℝ) + 1)) = 3 / (4 * ((m : ℝ) + 1)) := by
    field_simp [hm_ne]
  linarith

/-- Small open $b$-balls around any $m \in \mathbb{N}$ isolate the singleton `{m}`. -/
lemma bBall_harmonicBMetric_eq_singleton (m : ℕ) :
    BMetric.bBall harmonicBMetric m (3 / (4 * ((m : ℝ) + 1))) = {m} := by
  ext n
  rw [BMetric.mem_bBall_iff, Set.mem_singleton_iff]
  constructor
  · intro hlt
    by_contra hne
    linarith [isolation_le_harmonicBMetric (Ne.symm hne)]
  · rintro rfl
    rw [harmonicBMetric_self]
    positivity

/-- Every Cauchy sequence in $(\mathbb{N}, \mathrm{harmonicBMetric})$ is eventually constant. -/
theorem eventually_const_of_isCauchySeq_harmonicBMetric {x : ℕ → ℕ}
    (hx : BMetric.IsCauchySeq harmonicBMetric x) :
    ∃ z N : ℕ, ∀ k ≥ N, x k = z := by
  rcases hx 1 zero_lt_one with ⟨N₀, hN₀⟩
  let M : ℝ := harmonicSum (x N₀) + 4 / 3
  rcases exists_gt_harmonicSum M with ⟨B, hB⟩
  have hx_le : ∀ k ≥ N₀, x k ≤ B := by
    intro k hk
    have hlt1 : harmonicBMetric (x N₀) (x k) < 1 := hN₀ N₀ le_rfl k hk
    have hd_le := three_quarters_harmonicDist_le_harmonicBMetric (x N₀) (x k)
    have habs : |harmonicSum (x N₀) - harmonicSum (x k)| < 4 / 3 := by
      simpa [harmonicDist] using (by linarith : harmonicDist (x N₀) (x k) < 4 / 3)
    have hsum_lt : harmonicSum (x k) < harmonicSum B := by
      have hlower := (abs_lt.mp habs).1
      change harmonicSum (x N₀) + 4 / 3 < harmonicSum B at hB
      linarith
    by_contra hnotle
    exact (not_lt_of_ge (strictMono_harmonicSum.monotone (le_of_not_ge hnotle))) hsum_lt
  have hε : (0 : ℝ) < 3 / (4 * ((B : ℝ) + 1)) := by positivity
  rcases hx _ hε with ⟨N₁, hN₁⟩
  let N := max N₀ N₁
  refine ⟨x N, N, fun k hk ↦ ?_⟩
  by_contra hne
  have hxN_le : x N ≤ B := hx_le N (le_max_left _ _)
  have hdiv : 3 / (4 * ((B : ℝ) + 1)) ≤ 3 / (4 * (((x N : ℕ) : ℝ) + 1)) := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    have hcast : ((x N : ℕ) : ℝ) ≤ B := by exact_mod_cast hxN_le
    linarith
  have hiso := isolation_le_harmonicBMetric (Ne.symm hne)
  have hlt := hN₁ N (le_max_right _ _) k ((le_max_right _ _).trans hk)
  linarith

/-- The $b$-metric space $(\mathbb{N}, \mathrm{harmonicBMetric})$ is complete. -/
theorem isComplete_harmonicBMetric : BMetric.IsComplete harmonicBMetric := by
  intro x hx
  rcases eventually_const_of_isCauchySeq_harmonicBMetric hx with ⟨z, N, hN⟩
  refine ⟨z, isBMetric_harmonicBMetric.convergesTo_iff_eps.mpr fun ε hε ↦ ⟨N, fun k hk ↦ ?_⟩⟩
  simpa [hN k hk] using hε

/-- A sequence converges to $z$ in $(\mathbb{N}, \mathrm{harmonicBMetric})$ if and only if it is
eventually equal to $z$. -/
theorem convergesTo_harmonicBMetric_iff_eventually_eq {x : ℕ → ℕ} {z : ℕ} :
    BMetric.ConvergesTo harmonicBMetric x z ↔ ∃ N : ℕ, ∀ k ≥ N, x k = z := by
  rw [isBMetric_harmonicBMetric.convergesTo_iff_eps]
  constructor
  · intro h
    have hε : (0 : ℝ) < 3 / (4 * ((z : ℝ) + 1)) := by positivity
    rcases h _ hε with ⟨N, hN⟩
    refine ⟨N, fun k hk ↦ ?_⟩
    by_contra hne
    have hlt := hN k hk
    rw [harmonicBMetric_comm] at hlt
    linarith [isolation_le_harmonicBMetric (Ne.symm hne)]
  · rintro ⟨N, hN⟩ ε hε
    exact ⟨N, fun k hk ↦ by simpa [hN k hk] using hε⟩

/-- The ball-generated topology `BMetric.inducedTopology harmonicBMetric` on `ℕ` is the discrete
topology (`⊥`), since every point is isolated by a $b$-ball of positive radius. -/
theorem inducedTopology_harmonicBMetric_eq_bot :
    BMetric.inducedTopology harmonicBMetric = ⊥ := by
  have hdisc : @DiscreteTopology ℕ (BMetric.inducedTopology harmonicBMetric) := by
    refine (@discreteTopology_iff_forall_isOpen ℕ
      (BMetric.inducedTopology harmonicBMetric)).mpr fun U ↦ ?_
    rw [BMetric.isOpen_inducedTopology_iff]
    intro m hm
    refine ⟨3 / (4 * ((m : ℝ) + 1)), by positivity, ?_⟩
    rw [bBall_harmonicBMetric_eq_singleton]
    exact Set.singleton_subset_iff.mpr hm
  exact @DiscreteTopology.eq_bot ℕ (BMetric.inducedTopology harmonicBMetric) hdisc

/-! ### Shift Map Dynamics and Right-Continuous Control Function -/

/-- The successor shift $T(n) = n + 1$ on `ℕ`. -/
def shiftNat (n : ℕ) : ℕ := n + 1

/-- Definitional unfolding of `shiftNat`. -/
lemma shiftNat_def (n : ℕ) : shiftNat n = n + 1 := rfl

/-- Pointwise formula for `shiftNat`. -/
@[simp, grind =]
lemma shiftNat_apply (n : ℕ) : shiftNat n = n + 1 := rfl

/-- Closed-form formula for the $k$-th iterate of `shiftNat`. -/
@[simp, grind =]
lemma iterate_shiftNat_apply (k n : ℕ) : shiftNat^[k] n = n + k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, shiftNat_apply, ih]
    omega

/-- `shiftNat` is continuous with respect to `BMetric.inducedTopology harmonicBMetric`. -/
theorem continuous_shiftNat :
    @Continuous ℕ ℕ (BMetric.inducedTopology harmonicBMetric)
      (BMetric.inducedTopology harmonicBMetric) shiftNat := by
  rw [inducedTopology_harmonicBMetric_eq_bot]
  exact continuous_bot

/-- `shiftNat` has a sequentially closed graph with respect to `harmonicBMetric`: if $x_k \to z$ and
$T(x_k) \to w$ in $(\mathbb{N}, \Delta)$, then $w = T(z)$. -/
theorem shiftNat_complete_graph (x : ℕ → ℕ) (z w : ℕ)
    (hx : BMetric.ConvergesTo harmonicBMetric x z)
    (hTx : BMetric.ConvergesTo harmonicBMetric (fun k ↦ shiftNat (x k)) w) :
    w = shiftNat z := by
  rcases convergesTo_harmonicBMetric_iff_eventually_eq.mp hx with ⟨N₁, hN₁⟩
  rcases convergesTo_harmonicBMetric_iff_eventually_eq.mp hTx with ⟨N₂, hN₂⟩
  let N := max N₁ N₂
  have h1 := hN₁ N (le_max_left _ _)
  have h2 := hN₂ N (le_max_right _ _)
  rw [← h2, h1]

/-- `shiftNat` admits no fixed point in `ℕ`. -/
theorem not_isFixedPt_shiftNat (z : ℕ) : ¬ Function.IsFixedPt shiftNat z := by
  simp [Function.IsFixedPt]

/-- Every $t \in [\frac{3}{4} \cdot 2^k, 2^k)$ lies in a unique half-open dyadic grid step
$[v_{k, \ell}, v_{k, \ell + 1})$ with $\ell \ge 1$. -/
lemma exists_dyadicGrid_step {k : ℤ} {t : ℝ}
    (ht_low : (3 / 4 : ℝ) * (2 : ℝ) ^ k ≤ t) (ht_high : t < (2 : ℝ) ^ k) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ dyadicGridVal k ℓ ≤ t ∧ t < dyadicGridVal k (ℓ + 1) := by
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have hgap_pos : 0 < 1 - t / (2 : ℝ) ^ k := by
    have hdiv : t / (2 : ℝ) ^ k < 1 := (div_lt_one hk_pos).mpr ht_high
    linarith
  have hex : ∃ n : ℕ, 1 ≤ n ∧ t < dyadicGridVal k (n + 1) := by
    rcases exists_nat_gt (1 / (2 * (1 - t / (2 : ℝ) ^ k))) with ⟨n, hn⟩
    refine ⟨n + 1, by omega, ?_⟩
    have hn_pos : (0 : ℝ) < 2 * ((((n + 1 + 1 : ℕ) : ℝ) + 1)) := by positivity
    have hsmall : 1 / (2 * ((((n + 1 + 1 : ℕ) : ℝ) + 1))) < 1 - t / (2 : ℝ) ^ k := by
      rw [div_lt_iff₀ hn_pos]
      have hgt : 1 / (2 * (1 - t / (2 : ℝ) ^ k)) < (((n + 1 + 1 : ℕ) : ℝ) + 1) := by
        have hcast : (n : ℝ) < (((n + 1 + 1 : ℕ) : ℝ) + 1) := by
          push_cast
          linarith
        exact hn.trans hcast
      have hmul := (div_lt_iff₀ (mul_pos (by norm_num) hgap_pos)).mp hgt
      linarith
    have hlt_div : t / (2 : ℝ) ^ k < 1 - 1 / (2 * ((((n + 1 + 1 : ℕ) : ℝ) + 1))) := by linarith
    unfold dyadicGridVal
    simpa [mul_comm] using (div_lt_iff₀ hk_pos).mp hlt_div
  classical
  let m := Nat.find hex
  have hm_spec := Nat.find_spec hex
  refine ⟨m, hm_spec.1, ?_, hm_spec.2⟩
  rcases eq_or_lt_of_le hm_spec.1 with hm1 | hgt1
  · change 1 = m at hm1
    rw [← hm1, dyadicGridVal_one]
    exact ht_low
  · have hprev_lt : m - 1 < m := by omega
    have hnot := Nat.find_min hex hprev_lt
    push Not at hnot
    have hle := hnot (by omega : 1 ≤ m - 1)
    have hsub : m - 1 + 1 = m := by omega
    rwa [hsub] at hle

/-- Explicit right-continuous control function $\phi : \mathbb{R} \to \mathbb{R}$ governing the
successor shift on $(\mathbb{N}, \mathrm{harmonicBMetric})$: $\phi(t) = 0$ for $t \le 0$, while
on each half-open dyadic interval $[2^{k - 1}, 2^k)$ ($k = \mathrm{Int.log}\ 2\ t + 1$),
$\phi(t) = \frac{2}{3} t$ for $t < \frac{3}{4} \cdot 2^k$ and $\phi(t)$ steps through
$2^{k - 1}, v_{k, 1}, v_{k, 2}, \dots$ on $[v_{k, \ell}, v_{k, \ell + 1})$. -/
noncomputable def harmonicControlPhi (t : ℝ) : ℝ := by
  classical
  exact if t ≤ 0 then 0
    else if hsub : t < (3 / 4 : ℝ) * (2 : ℝ) ^ (Int.log 2 t + 1) then (2 / 3 : ℝ) * t
    else
      let ℓ := Nat.find (exists_dyadicGrid_step (not_lt.mp hsub)
        (by simpa using Int.lt_zpow_succ_log_self (R := ℝ) (by decide : 1 < 2) t))
      if ℓ = 1 then (2 : ℝ) ^ Int.log 2 t else dyadicGridVal (Int.log 2 t + 1) (ℓ - 1)

/-- `harmonicControlPhi` vanishes on `(-∞, 0]`. -/
lemma harmonicControlPhi_of_nonpos {t : ℝ} (ht : t ≤ 0) : harmonicControlPhi t = 0 := by
  unfold harmonicControlPhi
  exact ite_eq_left ht

/-- `harmonicControlPhi 0 = 0`. -/
@[simp, grind =]
lemma harmonicControlPhi_zero : harmonicControlPhi 0 = 0 :=
  harmonicControlPhi_of_nonpos le_rfl

private lemma harmonicControlPhi_linear_region {k : ℤ} {t : ℝ}
    (ht_pos : 0 < t) (hk_low : (2 : ℝ) ^ (k - 1) ≤ t) (hk_sub : t < (3 / 4 : ℝ) * (2 : ℝ) ^ k) :
    harmonicControlPhi t = (2 / 3 : ℝ) * t := by
  have hk_high : t < (2 : ℝ) ^ k := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
    linarith
  have hlog : Int.log 2 t = k - 1 := by
    apply le_antisymm
    · have hlt := (Int.lt_zpow_iff_log_lt (by decide : 1 < 2) ht_pos).mp hk_high
      omega
    · exact (Int.zpow_le_iff_le_log (by decide : 1 < 2) ht_pos).mp hk_low
  have hk_eq : Int.log 2 t + 1 = k := by omega
  have hsub' : t < (3 / 4 : ℝ) * (2 : ℝ) ^ (Int.log 2 t + 1) := by rwa [hk_eq]
  unfold harmonicControlPhi
  rw [ite_eq_right (not_le.mpr ht_pos), dite_eq_left hsub']

private lemma harmonicControlPhi_step_region {k : ℤ} {ℓ : ℕ} {t : ℝ}
    (hℓ1 : 1 ≤ ℓ) (ht_low : dyadicGridVal k ℓ ≤ t) (ht_high : t < dyadicGridVal k (ℓ + 1)) :
    harmonicControlPhi t = if ℓ = 1 then (2 : ℝ) ^ (k - 1) else dyadicGridVal k (ℓ - 1) := by
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have hsub_ge : (3 / 4 : ℝ) * (2 : ℝ) ^ k ≤ t :=
    (three_quarters_mul_le_dyadicGridVal k hℓ1).trans ht_low
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) hsub_ge
  have hk_low : (2 : ℝ) ^ (k - 1) ≤ t := by
    have hpred : (2 : ℝ) ^ (k - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ k := by
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      ring
    linarith
  have hk_high : t < (2 : ℝ) ^ k := ht_high.trans (dyadicGridVal_lt_zpow k (ℓ + 1))
  have hlog : Int.log 2 t = k - 1 := by
    apply le_antisymm
    · have hlt := (Int.lt_zpow_iff_log_lt (by decide : 1 < 2) ht_pos).mp hk_high
      omega
    · exact (Int.zpow_le_iff_le_log (by decide : 1 < 2) ht_pos).mp hk_low
  have hk_eq : Int.log 2 t + 1 = k := by omega
  have hnot_sub : ¬ t < (3 / 4 : ℝ) * (2 : ℝ) ^ (Int.log 2 t + 1) := by
    rw [hk_eq]
    exact not_lt.mpr hsub_ge
  unfold harmonicControlPhi
  rw [ite_eq_right (not_le.mpr ht_pos), dite_eq_right hnot_sub]
  let hex := exists_dyadicGrid_step (not_lt.mp hnot_sub)
    (by simpa using Int.lt_zpow_succ_log_self (R := ℝ) (by decide : 1 < 2) t)
  have hm_spec := Nat.find_spec hex
  have hm_eq : Nat.find hex = ℓ := by
    have hm_low : dyadicGridVal k (Nat.find hex) ≤ t := by simpa [hk_eq] using hm_spec.2.1
    have hm_high : t < dyadicGridVal k (Nat.find hex + 1) := by simpa [hk_eq] using hm_spec.2.2
    rcases lt_trichotomy (Nat.find hex) ℓ with hlt | heq | hgt
    · have hle : dyadicGridVal k (Nat.find hex + 1) ≤ dyadicGridVal k ℓ :=
        (dyadicGridVal_strictMono k).monotone (by omega)
      linarith
    · exact heq
    · have hle : dyadicGridVal k (ℓ + 1) ≤ dyadicGridVal k (Nat.find hex) :=
        (dyadicGridVal_strictMono k).monotone (by omega)
      linarith
  change (if Nat.find hex = 1 then (2 : ℝ) ^ Int.log 2 t
    else dyadicGridVal (Int.log 2 t + 1) (Nat.find hex - 1)) = _
  rw [hm_eq, hk_eq, hlog]

/-- For every $t > 0$, $0 < \phi(t) < t$. -/
theorem harmonicControlPhi_pos_and_lt {t : ℝ} (ht : 0 < t) :
    0 < harmonicControlPhi t ∧ harmonicControlPhi t < t := by
  let k : ℤ := Int.log 2 t + 1
  have hk_low : (2 : ℝ) ^ (k - 1) ≤ t := by
    simpa [k] using Int.zpow_log_le_self (R := ℝ) (by decide : 1 < 2) ht
  have hk_high : t < (2 : ℝ) ^ k := by
    simpa [k] using Int.lt_zpow_succ_log_self (R := ℝ) (by decide : 1 < 2) t
  by_cases hsub : t < (3 / 4 : ℝ) * (2 : ℝ) ^ k
  · rw [harmonicControlPhi_linear_region ht hk_low hsub]
    exact ⟨by positivity, by linarith⟩
  · rcases exists_dyadicGrid_step (not_lt.mp hsub) hk_high with ⟨ℓ, hℓ1, hlow, hhigh⟩
    rw [harmonicControlPhi_step_region hℓ1 hlow hhigh]
    split_ifs with h1
    · subst h1
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := zpow_pos (by norm_num) (k - 1)
      have hv01 : (2 : ℝ) ^ (k - 1) < dyadicGridVal k 1 := by
        rw [← dyadicGridVal_zero]
        exact dyadicGridVal_strictMono k zero_lt_one
      exact ⟨hpos, lt_of_lt_of_le hv01 hlow⟩
    · have hpos_k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
      have hℓ2 : 1 ≤ ℓ - 1 := by omega
      have hpos : 0 < dyadicGridVal k (ℓ - 1) :=
        lt_of_lt_of_le (by positivity) (three_quarters_mul_le_dyadicGridVal k hℓ2)
      have hlt : dyadicGridVal k (ℓ - 1) < dyadicGridVal k ℓ :=
        dyadicGridVal_strictMono k (by omega)
      exact ⟨hpos, lt_of_lt_of_le hlt hlow⟩

/-- `harmonicControlPhi` maps `[0, ∞)` into `[0, ∞)`. -/
theorem mapsTo_harmonicControlPhi_Ici :
    MapsTo harmonicControlPhi (Ici 0) (Ici 0) := by
  intro t ht
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hpos
  · simp
  · exact (harmonicControlPhi_pos_and_lt hpos).1.le

/-- For every $t \ge 0$, `harmonicControlPhi t ≤ t`. -/
lemma harmonicControlPhi_le_self {t : ℝ} (ht : 0 ≤ t) : harmonicControlPhi t ≤ t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · exact (harmonicControlPhi_pos_and_lt hpos).2.le

/-- `harmonicControlPhi` is right-continuous (`ContinuousWithinAt _ (Ici t) t`) at every real
point $t \in \mathbb{R}$. -/
theorem continuousWithinAt_harmonicControlPhi_Ici (t : ℝ) :
    ContinuousWithinAt harmonicControlPhi (Ici t) t := by
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hev : harmonicControlPhi =ᶠ[𝓝[Ici t] t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht_neg)] with s hs
      exact harmonicControlPhi_of_nonpos (mem_Iio.mp hs).le
    exact continuousWithinAt_const.congr_of_eventuallyEq hev
      (harmonicControlPhi_of_nonpos ht_neg.le)
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun s hs_mem hs_dist ↦ ?_⟩
    have hs_nonneg : 0 ≤ s := mem_Ici.mp hs_mem
    have hs_lt : s < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs_nonneg] at hs_dist
      exact hs_dist
    have hphi_nonneg : 0 ≤ harmonicControlPhi s := mapsTo_harmonicControlPhi_Ici hs_mem
    have hphi_le : harmonicControlPhi s ≤ s := harmonicControlPhi_le_self hs_nonneg
    rw [harmonicControlPhi_zero, Real.dist_eq, sub_zero, abs_of_nonneg hphi_nonneg]
    exact lt_of_le_of_lt hphi_le hs_lt
  · let k : ℤ := Int.log 2 t + 1
    have hk_low : (2 : ℝ) ^ (k - 1) ≤ t := by
      simpa [k] using Int.zpow_log_le_self (R := ℝ) (by decide : 1 < 2) ht_pos
    have hk_high : t < (2 : ℝ) ^ k := by
      simpa [k] using Int.lt_zpow_succ_log_self (R := ℝ) (by decide : 1 < 2) t
    by_cases hsub : t < (3 / 4 : ℝ) * (2 : ℝ) ^ k
    · have hev : harmonicControlPhi =ᶠ[𝓝[Ici t] t] fun s ↦ (2 / 3 : ℝ) * s := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds hsub)] with s hs_ge hs_lt
        have hs_pos : 0 < s := lt_of_lt_of_le ht_pos (mem_Ici.mp hs_ge)
        exact harmonicControlPhi_linear_region hs_pos (hk_low.trans (mem_Ici.mp hs_ge))
          (mem_Iio.mp hs_lt)
      exact ((continuous_const.mul continuous_id).continuousWithinAt).congr_of_eventuallyEq hev
        (harmonicControlPhi_linear_region ht_pos hk_low hsub)
    · rcases exists_dyadicGrid_step (not_lt.mp hsub) hk_high with ⟨ℓ, hℓ1, hlow, hhigh⟩
      let val : ℝ := if ℓ = 1 then (2 : ℝ) ^ (k - 1) else dyadicGridVal k (ℓ - 1)
      have hev : harmonicControlPhi =ᶠ[𝓝[Ici t] t] fun _ ↦ val := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds hhigh)] with s hs_ge hs_lt
        exact harmonicControlPhi_step_region hℓ1 (hlow.trans (mem_Ici.mp hs_ge))
          (mem_Iio.mp hs_lt)
      exact continuousWithinAt_const.congr_of_eventuallyEq hev
        (harmonicControlPhi_step_region hℓ1 hlow hhigh)

/-- `harmonicControlPhi` is upper semicontinuous from the right at every $t \in \mathbb{R}$. -/
theorem upperSemicontinuousWithinAt_harmonicControlPhi_Ici (t : ℝ) :
    UpperSemicontinuousWithinAt harmonicControlPhi (Ici t) t := by
  rw [upperSemicontinuousWithinAt_iff]
  intro y hy
  exact (continuousWithinAt_harmonicControlPhi_Ici t).tendsto (Iio_mem_nhds hy)

/-- One-step contraction inequality: for all $m, n \in \mathbb{N}$,
$\Delta(m + 1, n + 1) \le \phi(\Delta(m, n))$. -/
theorem harmonicBMetric_shiftNat_le_controlPhi (m n : ℕ) :
    harmonicBMetric (shiftNat m) (shiftNat n) ≤ harmonicControlPhi (harmonicBMetric m n) := by
  by_cases hmn : m = n
  · subst hmn
    simp
  · have hsucc_ne : m + 1 ≠ n + 1 := by omega
    let k : ℤ := Int.clog 2 (harmonicDist m n)
    let L : ℕ := harmonicExitTime m n
    have hL1 : 1 ≤ L := one_le_harmonicExitTime hmn
    have hd_mn : harmonicBMetric m n = dyadicGridVal k L := by
      unfold harmonicBMetric
      exact ite_eq_right hmn
    have hphi_eq : harmonicControlPhi (harmonicBMetric m n) =
        if L = 1 then (2 : ℝ) ^ (k - 1) else dyadicGridVal k (L - 1) := by
      rw [hd_mn]
      exact harmonicControlPhi_step_region hL1 le_rfl (dyadicGridVal_strictMono k (lt_add_one L))
    rw [shiftNat_apply, shiftNat_apply, hphi_eq]
    have hsucc_pos : 0 < harmonicDist (m + 1) (n + 1) := harmonicDist_pos_of_ne hsucc_ne
    have hsucc_lt : harmonicDist (m + 1) (n + 1) < harmonicDist m n := harmonicDist_succ_lt hmn
    have hd_succ : harmonicBMetric (m + 1) (n + 1) =
        dyadicGridVal (Int.clog 2 (harmonicDist (m + 1) (n + 1)))
          (harmonicExitTime (m + 1) (n + 1)) := by
      unfold harmonicBMetric
      exact ite_eq_right hsucc_ne
    rcases eq_or_lt_of_le hL1 with hL_eq1 | hL_gt1
    · rw [ite_eq_left hL_eq1.symm]
      have hspec := (harmonicExitTime_spec hmn).2
      change harmonicDist (m + L) (n + L) ≤ (2 : ℝ) ^ (k - 1) at hspec
      rw [← hL_eq1] at hspec
      have hclog_le : Int.clog 2 (harmonicDist (m + 1) (n + 1)) ≤ k - 1 :=
        (Int.le_zpow_iff_clog_le (by decide : 1 < 2) hsucc_pos).mp hspec
      have hlt_pow := dyadicGridVal_lt_zpow
        (Int.clog 2 (harmonicDist (m + 1) (n + 1))) (harmonicExitTime (m + 1) (n + 1))
      have hzpow_le :
          (2 : ℝ) ^ Int.clog 2 (harmonicDist (m + 1) (n + 1)) ≤ (2 : ℝ) ^ (k - 1) :=
        zpow_le_zpow_right₀ (by norm_num) hclog_le
      linarith
    · rw [ite_eq_right (ne_of_gt hL_gt1)]
      have hgt_pred : (2 : ℝ) ^ (k - 1) < harmonicDist (m + 1) (n + 1) :=
        harmonicExitTime_min hmn le_rfl hL_gt1
      have hclog_le : Int.clog 2 (harmonicDist (m + 1) (n + 1)) ≤ k :=
        Int.clog_mono_right hsucc_pos hsucc_lt.le
      have hclog_gt : k - 1 < Int.clog 2 (harmonicDist (m + 1) (n + 1)) :=
        (Int.zpow_lt_iff_lt_clog (by decide : 1 < 2) hsucc_pos).mp hgt_pred
      have hclog_eq : Int.clog 2 (harmonicDist (m + 1) (n + 1)) = k := by omega
      have hexit_eq : harmonicExitTime (m + 1) (n + 1) = L - 1 := by
        apply le_antisymm
        · by_contra hgt
          push Not at hgt
          have hmin := harmonicExitTime_min hsucc_ne (by omega : 1 ≤ L - 1) hgt
          rw [hclog_eq] at hmin
          have hadd : m + 1 + (L - 1) = m + L := by omega
          have hadd' : n + 1 + (L - 1) = n + L := by omega
          rw [hadd, hadd'] at hmin
          have hspec := (harmonicExitTime_spec hmn).2
          change harmonicDist (m + L) (n + L) ≤ (2 : ℝ) ^ (k - 1) at hspec
          linarith
        · by_contra hlt
          push Not at hlt
          let j := harmonicExitTime (m + 1) (n + 1)
          have hj_spec := harmonicExitTime_spec hsucc_ne
          change 1 ≤ j ∧ harmonicDist (m + 1 + j) (n + 1 + j) ≤
            (2 : ℝ) ^ (Int.clog 2 (harmonicDist (m + 1) (n + 1)) - 1) at hj_spec
          rw [hclog_eq] at hj_spec
          have hmin := harmonicExitTime_min hmn (by omega : 1 ≤ j + 1) (by omega : j + 1 < L)
          have hadd : m + (j + 1) = m + 1 + j := by omega
          have hadd' : n + (j + 1) = n + 1 + j := by omega
          rw [hadd, hadd'] at hmin
          linarith [hj_spec.2]
      rw [hd_succ, hclog_eq, hexit_eq]

/-- `shiftNat` is non-expansive on $(\mathbb{N}, \mathrm{harmonicBMetric})$. -/
lemma harmonicBMetric_shiftNat_le (m n : ℕ) :
    harmonicBMetric (shiftNat m) (shiftNat n) ≤ harmonicBMetric m n :=
  (harmonicBMetric_shiftNat_le_controlPhi m n).trans
    (harmonicControlPhi_le_self (harmonicBMetric_nonneg m n))

/-- Asymptotic Kirk contraction inequality with constant sequence $\phi_k = \phi$: for all $k \ge 1$
and all $m, n \in \mathbb{N}$, $\Delta(T^k m, T^k n) \le \phi(\Delta(m, n))$. -/
theorem harmonicBMetric_iterate_shiftNat_le_controlPhi {k : ℕ} (hk : 1 ≤ k) (m n : ℕ) :
    harmonicBMetric (shiftNat^[k] m) (shiftNat^[k] n) ≤
      harmonicControlPhi (harmonicBMetric m n) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction j with
  | zero =>
    simpa using harmonicBMetric_shiftNat_le_controlPhi m n
  | succ j ih =>
    have hstep : shiftNat^[j + 1 + 1] m = shiftNat (shiftNat^[j + 1] m) :=
      Function.iterate_succ_apply' shiftNat (j + 1) m
    have hstep' : shiftNat^[j + 1 + 1] n = shiftNat (shiftNat^[j + 1] n) :=
      Function.iterate_succ_apply' shiftNat (j + 1) n
    rw [hstep, hstep']
    exact (harmonicBMetric_shiftNat_le _ _).trans ih

/-- `shiftNat` satisfies the Meir–Keeler contraction condition on
$(\mathbb{N}, \mathrm{harmonicBMetric})$. -/
theorem shiftNat_meirKeeler_contraction :
    ∀ ε > 0, ∃ δ > 0, ∀ m n : ℕ,
      ε ≤ harmonicBMetric m n → harmonicBMetric m n < ε + δ →
        harmonicBMetric (shiftNat m) (shiftNat n) < ε := by
  intro ε hε
  have hphi_lt : harmonicControlPhi ε < ε := (harmonicControlPhi_pos_and_lt hε).2
  have hmem : harmonicControlPhi ⁻¹' Iio ε ∈ 𝓝[Ici ε] ε :=
    (continuousWithinAt_harmonicControlPhi_Ici ε).tendsto (Iio_mem_nhds hphi_lt)
  rcases Metric.mem_nhdsWithin_iff.mp hmem with ⟨δ, hδ, hsub⟩
  refine ⟨δ, hδ, fun m n hge hlt ↦ ?_⟩
  have hin : harmonicBMetric m n ∈ Metric.ball ε δ ∩ Ici ε := by
    refine ⟨?_, mem_Ici.mpr hge⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
    linarith
  have hphi_d : harmonicControlPhi (harmonicBMetric m n) < ε := mem_Iio.mp (hsub hin)
  exact lt_of_le_of_lt (harmonicBMetric_shiftNat_le_controlPhi m n) hphi_d

/-- `shiftNat` satisfies the Leader contraction condition on
$(\mathbb{N}, \mathrm{harmonicBMetric})$ (with exponent $r = 1$). -/
theorem shiftNat_leader_contraction :
    ∀ ε > 0, ∃ δ > 0, ∃ r : ℕ, 1 ≤ r ∧ ∀ m n : ℕ,
      harmonicBMetric m n < ε + δ → harmonicBMetric (shiftNat^[r] m) (shiftNat^[r] n) < ε := by
  intro ε hε
  rcases shiftNat_meirKeeler_contraction ε hε with ⟨δ, hδ, hmk⟩
  refine ⟨δ, hδ, 1, le_rfl, fun m n hlt ↦ ?_⟩
  simp only [Function.iterate_one]
  by_cases hge : ε ≤ harmonicBMetric m n
  · exact hmk m n hge hlt
  · exact lt_of_le_of_lt (harmonicBMetric_shiftNat_le m n) (not_le.mp hge)

/-! ### Unbounded, Non-Cauchy, Divergent Picard Orbits -/

/-- Every Picard orbit $\{T^k x \mid k \in \mathbb{N}\}$ of `shiftNat` is unbounded in
$(\mathbb{N}, \mathrm{harmonicBMetric})$. -/
theorem not_isBoundedSet_orbit_shiftNat (x : ℕ) :
    ¬ BMetric.IsBoundedSet harmonicBMetric (Set.range fun k ↦ shiftNat^[k] x) := by
  rintro ⟨M, _, hM⟩
  rcases exists_gt_harmonicSum (harmonicSum x + (4 / 3 : ℝ) * M) with ⟨n, hn⟩
  have hxn : x ≤ n := by
    by_contra hlt
    have hle := strictMono_harmonicSum.monotone (le_of_not_ge hlt)
    have hM_nn : 0 ≤ M := by
      simpa using hM x ⟨0, by simp⟩ x ⟨0, by simp⟩
    linarith
  have hmem0 : x ∈ Set.range (fun k ↦ shiftNat^[k] x) := ⟨0, by simp⟩
  have hmemk : n ∈ Set.range (fun k ↦ shiftNat^[k] x) := ⟨n - x, by simp; omega⟩
  have hbound := hM x hmem0 n hmemk
  have hd_le := three_quarters_harmonicDist_le_harmonicBMetric x n
  rw [harmonicDist_of_le hxn] at hd_le
  linarith

/-- Every Picard orbit $(T^k x)_{k \in \mathbb{N}}$ of `shiftNat` fails to be Cauchy in
$(\mathbb{N}, \mathrm{harmonicBMetric})$. -/
theorem not_isCauchySeq_orbit_shiftNat (x : ℕ) :
    ¬ BMetric.IsCauchySeq harmonicBMetric (fun k ↦ shiftNat^[k] x) := by
  intro hcauchy
  rcases eventually_const_of_isCauchySeq_harmonicBMetric hcauchy with ⟨z, N, hN⟩
  have h1 := hN N le_rfl
  have h2 := hN (N + 1) (Nat.le_succ N)
  simp only [iterate_shiftNat_apply] at h1 h2
  omega

/-- For every starting point $x \in \mathbb{N}$, the Picard orbit $(T^k x)_{k \in \mathbb{N}}$ of
`shiftNat` fails to converge in $(\mathbb{N}, \mathrm{harmonicBMetric})$. -/
theorem not_exists_convergesTo_orbit_shiftNat (x : ℕ) :
    ¬ ∃ z : ℕ, BMetric.ConvergesTo harmonicBMetric (fun k ↦ shiftNat^[k] x) z := by
  rintro ⟨z, hz⟩
  exact not_isCauchySeq_orbit_shiftNat x
    (isBMetric_harmonicBMetric.isCauchySeq_of_convergesTo hz)

/-- Summary counterexample theorem: there exist a complete $b$-metric space $(X, \Delta)$ with
constant $s = 8/3 > 1$, a continuous self-map $T : X \to X$ with a sequentially closed graph, and
a right-continuous control function $\phi : \mathbb{R} \to \mathbb{R}$ with $\phi(0) = 0$ and
$0 < \phi(t) < t$ for all $t > 0$ such that $T$ satisfies both the Leader contraction condition
and the uniform asymptotic contraction inequality $\Delta(T^k x, T^k y) \le \phi(\Delta(x, y))$
for all $k \ge 1$, yet every Picard orbit is unbounded, non-Cauchy, and divergent, and $T$ has no
fixed point. -/
theorem exists_complete_bMetric_counterexample :
    BMetric.IsBMetric (8 / 3) harmonicBMetric ∧
      ¬ BMetric.IsBMetric 1 harmonicBMetric ∧
      BMetric.IsComplete harmonicBMetric ∧
      @Continuous ℕ ℕ (BMetric.inducedTopology harmonicBMetric)
        (BMetric.inducedTopology harmonicBMetric) shiftNat ∧
      (∀ (x : ℕ → ℕ) (z w : ℕ),
        BMetric.ConvergesTo harmonicBMetric x z →
        BMetric.ConvergesTo harmonicBMetric (fun k ↦ shiftNat (x k)) w → w = shiftNat z) ∧
      harmonicControlPhi 0 = 0 ∧
      MapsTo harmonicControlPhi (Ici 0) (Ici 0) ∧
      (∀ t > 0, 0 < harmonicControlPhi t ∧ harmonicControlPhi t < t) ∧
      (∀ t : ℝ, ContinuousWithinAt harmonicControlPhi (Ici t) t) ∧
      (∀ t : ℝ, UpperSemicontinuousWithinAt harmonicControlPhi (Ici t) t) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ m n : ℕ,
        harmonicBMetric (shiftNat^[k] m) (shiftNat^[k] n) ≤
          harmonicControlPhi (harmonicBMetric m n)) ∧
      (∀ ε > 0, ∃ δ > 0, ∃ r : ℕ, 1 ≤ r ∧ ∀ m n : ℕ,
        harmonicBMetric m n < ε + δ → harmonicBMetric (shiftNat^[r] m) (shiftNat^[r] n) < ε) ∧
      (∀ x : ℕ, ¬ BMetric.IsBoundedSet harmonicBMetric (Set.range fun k ↦ shiftNat^[k] x)) ∧
      (∀ x : ℕ, ¬ BMetric.IsCauchySeq harmonicBMetric (fun k ↦ shiftNat^[k] x)) ∧
      (∀ x : ℕ, ¬ ∃ z : ℕ, BMetric.ConvergesTo harmonicBMetric (fun k ↦ shiftNat^[k] x) z) ∧
      (∀ z : ℕ, ¬ Function.IsFixedPt shiftNat z) :=
  ⟨isBMetric_harmonicBMetric,
   not_isBMetric_one_harmonicBMetric,
   isComplete_harmonicBMetric,
   continuous_shiftNat,
   shiftNat_complete_graph,
   harmonicControlPhi_zero,
   mapsTo_harmonicControlPhi_Ici,
   fun _ ht ↦ harmonicControlPhi_pos_and_lt ht,
   continuousWithinAt_harmonicControlPhi_Ici,
   upperSemicontinuousWithinAt_harmonicControlPhi_Ici,
   fun _ hk m n ↦ harmonicBMetric_iterate_shiftNat_le_controlPhi hk m n,
   shiftNat_leader_contraction,
   not_isBoundedSet_orbit_shiftNat,
   not_isCauchySeq_orbit_shiftNat,
   not_exists_convergesTo_orbit_shiftNat,
   not_isFixedPt_shiftNat⟩

end Papers.arxiv_2507_05276
