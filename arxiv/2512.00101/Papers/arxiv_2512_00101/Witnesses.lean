module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chijul B. Tripathy, "The Bottleneck Birthday
   Problem", arXiv:2512.00101 (v2), https://arxiv.org/abs/2512.00101. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00101.Recurrences

/-!
# Executable DP Equivalence, Numerical Table 1–2 Results, and Joint Witnesses

This module formalizes Section 4 (and the concrete Section 1 thresholds) of Chijul B. Tripathy,
*The Bottleneck Birthday Problem* (`arXiv:2512.00101` v2), together with unconditional joint
non-vacuity witnesses across all definitions and theorems:

- **Equivalence of All Four Section 3 Recurrence Algorithms (`Section 4`, line 367)**:
  Executable rational dynamic-programming / structural evaluators `odtProbExec` (Section 3.1),
  `countingProbExec` (Section 3.2), `stirlingProbExec` (Section 3.4), and `directProbExec`
  (Section 3.5), with proof `all_four_recurrence_algorithms_agree` that all four evaluate
  identically to `bbpProb m n r`, plus Table 2 benchmark alignment at `(m, n, r) = (365, 1384, 10)`
  (`\label{tab:all_approaches}`, `table2_case_four_algorithms_agree`).
- **Verified Row-DP Evaluator `dpConfigCount`**: Linear-step dynamic-programming evaluator
  proved equal to `configCount m n r` (`dpConfigCount_eq_configCount`), enabling fast pure-kernel
  verification of `nMax` thresholds (`0` `native_decide`).
- **Classic Birthday Problem (`Section 1`, lines 145–146)**: Exact proof that 23 people yield
  collision probability $> 1 / 2$ in a 365-day year while 22 people yield $< 1 / 2$, and 366
  people yield collision probability `1`.
- **Table 1 (`Section 4`)**: Kernel-verified exact values of
  `nMax m r (1 / 2)` across the full row $r = 1$ ($m \in \{10, 25, 50, 100, 200, 365, 500, 1000\}$),
  full column $m = 10$ ($r \in \{1, \dots, 10\}$), and multi-collision cells $(m, r) \in
  \{(25, 2), (50, 2), (25, 3)\}$.
- **Unconditional Joint Non-Vacuity & Probabilistic Witnesses**: Concrete interior witness
  `(m = 10, n = 9, r = 2, γ = 1 / 2)` (`bottleneck_birthday_joint_witness`), explicit
  `Finpartition` restricted-partition membership (`fiberPartition_concreteSurjectiveConfig_mem`),
  and Section 2 probabilistic measure / mutual independence / binomial occupancy witness
  (`birthdayMeasure_joint_witness`).
-/

public section

namespace Papers.arxiv_2512_00101

open scoped BigOperators

/-! ### Executable Evaluators for All Four Section 3 Algorithms -/

/-- Executable Section 3.1 one-day-at-a-time count evaluator. -/
@[expose] def odtCountExec : ℕ → ℕ → ℕ → ℕ
  | 0, 0, _ => 1
  | 0, _ + 1, _ => 0
  | m + 1, n, r =>
      ∑ k ∈ Finset.range (min n r + 1), n.choose k * odtCountExec m (n - k) r

theorem odtCountExec_eq_configCount (m n r : ℕ) :
    odtCountExec m n r = configCount m n r := by
  induction m generalizing n with
  | zero =>
    rcases n with _ | n'
    · exact (configCount_zero_people 0 r).symm
    · exact (configCount_zero_days_of_pos (Nat.succ_pos n') r).symm
  | succ m ih =>
    simp only [odtCountExec]
    rw [configCount_succ_days m n r]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [ih (n - k)]

/-- Executable Section 3.1 one-day-at-a-time rational probability evaluator. -/
@[expose] def odtProbExec (m n r : ℕ) : ℚ :=
  (odtCountExec m n r : ℚ) / (m : ℚ) ^ n

theorem odtProbExec_coe_eq_bbpProb (m n r : ℕ) :
    (odtProbExec m n r : ℝ) = bbpProb m n r := by
  unfold odtProbExec
  rw [odtCountExec_eq_configCount, bbpProb_eq_div]
  push_cast
  rfl

/-- Fuel-driven executable Section 3.2 counting recurrence for $T(m, n, k, r)$. -/
@[expose] def countingWaysFuel : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | _ + 1, _, 0, 0, _ => 1
  | _ + 1, _, 0, _ + 1, _ => 0
  | _ + 1, _, _ + 1, 0, _ => 0
  | fuel + 1, m, n + 1, k + 1, r =>
      if m < k + 1 then 0
      else
        (m - k) * countingWaysFuel fuel m n k r +
          (k + 1) * countingWaysFuel fuel m n (k + 1) r -
          m * n.choose r * countingWaysFuel fuel (m - 1) (n - r) k r

/-- Executable Section 3.2 evaluator for $T(m, n, k, r)$. -/
@[expose] def countingWaysExec (m n k r : ℕ) : ℕ :=
  countingWaysFuel (n + 1) m n k r

theorem countingWaysFuel_eq (fuel m n k : ℕ) {r : ℕ} (hr : 1 ≤ r) (hfn : n < fuel) :
    countingWaysFuel fuel m n k r = countingWays m n k r := by
  induction fuel generalizing m n k with
  | zero => omega
  | succ fuel ih =>
    rcases n with _ | n'
    · rcases k with _ | k'
      · exact (countingWays_zero_zero m r).symm
      · exact (countingWays_zero_people_of_pos m (Nat.succ_pos k') r).symm
    · rcases k with _ | k'
      · exact (countingWays_zero_days_used_of_pos m (Nat.succ_pos n') r).symm
      · simp only [countingWaysFuel]
        split_ifs with hmk
        · exact (countingWays_eq_zero_of_lt_days hmk).symm
        · have hn'_lt : n' < fuel := by omega
          have hsub_lt : n' - r < fuel := Nat.lt_of_le_of_lt (Nat.sub_le n' r) hn'_lt
          rw [ih m n' k' hn'_lt, ih m n' (k' + 1) hn'_lt, ih (m - 1) (n' - r) k' hsub_lt]
          have hadd := countingWays_succ_people_add m n' k' r hr
          omega

theorem countingWaysExec_eq_countingWays (m n k : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    countingWaysExec m n k r = countingWays m n k r :=
  countingWaysFuel_eq (n + 1) m n k hr (Nat.lt_succ_self n)

/-- Executable Section 3.2 rational probability evaluator summing $T(m, n, k, r) / m^n$. -/
@[expose] def countingProbExec (m n r : ℕ) : ℚ :=
  (∑ k ∈ Finset.Icc ((n + r - 1) / r) (min m n), (countingWaysExec m n k r : ℚ)) / (m : ℚ) ^ n

private theorem ceil_div_eq_nat_div (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ⌈(n : ℝ) / (r : ℝ)⌉₊ = (n + r - 1) / r := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    rw [div_le_iff₀ hr_pos]
    have hmul : n ≤ ((n + r - 1) / r) * r := by
      have hdiv := Nat.div_add_mod (n + r - 1) r
      have hmod : (n + r - 1) % r < r := Nat.mod_lt _ (by omega)
      have hcomm : r * ((n + r - 1) / r) = ((n + r - 1) / r) * r := mul_comm _ _
      omega
    exact_mod_cast hmul
  · by_cases hn0 : n = 0
    · subst hn0
      have hlt : 0 + r - 1 < r := by omega
      rw [Nat.div_eq_of_lt hlt]
      exact Nat.zero_le _
    · have hceil_le : (n : ℝ) ≤ (⌈(n : ℝ) / (r : ℝ)⌉₊ : ℝ) * (r : ℝ) := by
        have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
        exact (div_le_iff₀ hr_pos).mp (Nat.le_ceil ((n : ℝ) / (r : ℝ)))
      have hnat_le : n ≤ ⌈(n : ℝ) / (r : ℝ)⌉₊ * r := by exact_mod_cast hceil_le
      have hcomm : ⌈(n : ℝ) / (r : ℝ)⌉₊ * r = r * ⌈(n : ℝ) / (r : ℝ)⌉₊ := mul_comm _ _
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      omega

theorem countingProbExec_coe_eq_bbpProb (m n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (countingProbExec m n r : ℝ) = bbpProb m n r := by
  unfold countingProbExec
  rw [bbpProb_eq_sum_countingWays m n r hr, ceil_div_eq_nat_div n hr]
  push_cast
  have hsum :
      (∑ k ∈ Finset.Icc ((n + r - 1) / r) (min m n), (countingWaysExec m n k r : ℝ)) =
        ∑ k ∈ Finset.Icc ((n + r - 1) / r) (min m n), (countingWays m n k r : ℝ) := by
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [countingWaysExec_eq_countingWays m n k hr]
  rw [hsum]
  ring

/-- Executable Section 3.4 restricted-Stirling rational probability evaluator. -/
@[expose] def stirlingProbExec (m n r : ℕ) : ℚ :=
  (∑ k ∈ Finset.Icc ((n + r - 1) / r) (min m n),
    (m.choose k * k.factorial * restrictedStirling2Exec n k r : ℚ)) / (m : ℚ) ^ n

theorem stirlingProbExec_coe_eq_bbpProb (m n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (stirlingProbExec m n r : ℝ) = bbpProb m n r := by
  unfold stirlingProbExec
  rw [bbpProb_eq_sum_restrictedStirling2 m n r hr, ceil_div_eq_nat_div n hr]
  push_cast
  have hsum :
      (∑ k ∈ Finset.Icc ((n + r - 1) / r) (min m n),
        (m.choose k : ℝ) * (k.factorial : ℝ) * (restrictedStirling2Exec n k r : ℝ)) =
        ∑ k ∈ Finset.Icc ((n + r - 1) / r) (min m n),
          (m.choose k : ℝ) * (k.factorial : ℝ) * (restrictedStirling2 n k r : ℝ) := by
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [restrictedStirling2_eq_exec n k hr]
  rw [hsum]
  ring

/-- Fuel-driven executable Section 3.5 direct rational probability evaluator. -/
@[expose] def directProbFuel : ℕ → ℕ → ℕ → ℕ → ℚ
  | 0, _, _, _ => 0
  | _ + 1, _, 0, _ => 1
  | _ + 1, 0, _ + 1, _ => 0
  | fuel + 1, m + 1, n + 1, r =>
      directProbFuel fuel (m + 1) n r -
        (n.choose r : ℚ) * ((m : ℚ) ^ (n - r) / ((m + 1 : ℕ) : ℚ) ^ n) *
          directProbFuel fuel m (n - r) r

/-- Executable Section 3.5 direct probability evaluator. -/
@[expose] def directProbExec (m n r : ℕ) : ℚ :=
  directProbFuel (n + 1) m n r

theorem directProbFuel_coe_eq (fuel m n r : ℕ) (hfn : n < fuel) :
    (directProbFuel fuel m n r : ℝ) = bbpProb m n r := by
  induction fuel generalizing m n with
  | zero => omega
  | succ fuel ih =>
    rcases n with _ | n'
    · rcases m with _ | m'
      · simp [directProbFuel]
      · simp [directProbFuel]
    · rcases m with _ | m'
      · simp [directProbFuel, bbpProb_zero_days_of_pos (Nat.succ_pos n') r]
      · simp only [directProbFuel]
        have hn'_lt : n' < fuel := by omega
        have hsub_lt : n' - r < fuel := Nat.lt_of_le_of_lt (Nat.sub_le n' r) hn'_lt
        push_cast
        rw [ih (m' + 1) n' hn'_lt, ih m' (n' - r) hsub_lt]
        have hrec := bbpProb_direct_recurrence (m := m' + 1) (n := n' + 1) (by omega) (by omega) r
        change bbpProb (m' + 1) (n' + 1) r =
          bbpProb (m' + 1) n' r -
            (n'.choose r : ℝ) * (((m' : ℕ) : ℝ) ^ (n' - r) / ((m' + 1 : ℕ) : ℝ) ^ n') *
              bbpProb m' (n' - r) r at hrec
        rw [hrec]
        push_cast
        ring

theorem directProbExec_coe_eq_bbpProb (m n r : ℕ) :
    (directProbExec m n r : ℝ) = bbpProb m n r :=
  directProbFuel_coe_eq (n + 1) m n r (Nat.lt_succ_self n)

/-- **Equivalence of All Four Section 3 Recurrence Implementations** (`Section 4`, line 367):
All four exact algorithms (one-day-at-a-time, counting $T(m, n, k, r)$, restricted Stirling
numbers, and direct probability recurrence) produce identical values equal to `bbpProb m n r`. -/
theorem all_four_recurrence_algorithms_agree (m n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (odtProbExec m n r : ℝ) = bbpProb m n r ∧
      (countingProbExec m n r : ℝ) = bbpProb m n r ∧
      (stirlingProbExec m n r : ℝ) = bbpProb m n r ∧
      (directProbExec m n r : ℝ) = bbpProb m n r ∧
      odtProbExec m n r = countingProbExec m n r ∧
      countingProbExec m n r = stirlingProbExec m n r ∧
      stirlingProbExec m n r = directProbExec m n r := by
  have h1 := odtProbExec_coe_eq_bbpProb m n r
  have h2 := countingProbExec_coe_eq_bbpProb m n hr
  have h3 := stirlingProbExec_coe_eq_bbpProb m n hr
  have h4 := directProbExec_coe_eq_bbpProb m n r
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_⟩
  · exact_mod_cast h1.trans h2.symm
  · exact_mod_cast h2.trans h3.symm
  · exact_mod_cast h3.trans h4.symm

/-! ### Verified Linear-Step Row DP Evaluator for Table 1 Thresholds -/

/-- Safe indexing into a list of naturals, defaulting to `0` out of bounds. -/
@[expose] def listGetZero : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => listGetZero xs i

/-- Build row `m1` (`0..n+rem`) from row `m1 - 1` using `configCount_succ_people_add`. -/
@[expose] def buildConfigNextRow (m1 r : ℕ) (prev : List ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, acc => [acc]
  | rem + 1, n, acc =>
      let sub := if n < r then 0 else m1 * n.choose r * listGetZero prev (n - r)
      let nxt := m1 * acc - sub
      acc :: buildConfigNextRow m1 r prev rem (n + 1) nxt

/-- Dynamic-programming table row `[T(m, 0, r), T(m, 1, r), ..., T(m, N, r)]`. -/
@[expose] def dpConfigRow : ℕ → ℕ → ℕ → List ℕ
  | 0, N, _ => 1 :: List.replicate N 0
  | m + 1, N, r => buildConfigNextRow (m + 1) r (dpConfigRow m N r) N 0 1

/-- Linear-step dynamic-programming evaluator for `configCount m N r`. -/
@[expose] def dpConfigCount (m N r : ℕ) : ℕ :=
  listGetZero (dpConfigRow m N r) N

private theorem listGetZero_replicate_zero (N j : ℕ) :
    listGetZero (List.replicate N 0) j = 0 := by
  induction N generalizing j with
  | zero => simp [listGetZero]
  | succ N ih =>
    rcases j with _ | j'
    · simp [List.replicate_succ, listGetZero]
    · simp [List.replicate_succ, listGetZero, ih j']

private theorem buildConfigNextRow_get (m r : ℕ) (prev : List ℕ) (rem n acc i : ℕ)
    (hprev : ∀ j ≤ n + rem, listGetZero prev j = configCount m j r)
    (hacc : acc = configCount (m + 1) n r) (hi : i ≤ rem) :
    listGetZero (buildConfigNextRow (m + 1) r prev rem n acc) i =
      configCount (m + 1) (n + i) r := by
  induction rem generalizing n acc i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp [buildConfigNextRow, listGetZero, hacc]
  | succ rem ih =>
    rcases i with _ | i'
    · simp [buildConfigNextRow, listGetZero, hacc]
    · simp only [buildConfigNextRow, listGetZero]
      have hstep := configCount_succ_people_add (m := m + 1) (by omega) n r
      change configCount (m + 1) (n + 1) r + (m + 1) * n.choose r * configCount m (n - r) r =
        (m + 1) * configCount (m + 1) n r at hstep
      have hnxt :
          (m + 1) * acc -
              (if n < r then 0 else (m + 1) * n.choose r * listGetZero prev (n - r)) =
            configCount (m + 1) (n + 1) r := by
        split_ifs with hlt
        · rw [Nat.choose_eq_zero_of_lt hlt, mul_zero, zero_mul, add_zero] at hstep
          rw [hacc, Nat.sub_zero, hstep.symm]
        · have hsub_le : n - r ≤ n + (rem + 1) := by omega
          rw [hprev (n - r) hsub_le, hacc]
          omega
      have hprev' : ∀ j ≤ (n + 1) + rem, listGetZero prev j = configCount m j r := by
        intro j hj
        exact hprev j (by omega)
      have hi' : i' ≤ rem := by omega
      have hres := ih (n + 1) _ i' hprev' hnxt hi'
      have hadd_eq : n + 1 + i' = n + (i' + 1) := by omega
      rwa [hadd_eq] at hres

theorem dpConfigRow_get (m N r j : ℕ) (hj : j ≤ N) :
    listGetZero (dpConfigRow m N r) j = configCount m j r := by
  induction m generalizing j with
  | zero =>
    rcases j with _ | j'
    · simp [dpConfigRow, listGetZero]
    · simp [dpConfigRow, listGetZero, listGetZero_replicate_zero,
        configCount_zero_days_of_pos (Nat.succ_pos j')]
  | succ m ih =>
    simp only [dpConfigRow]
    have hprev : ∀ u ≤ 0 + N, listGetZero (dpConfigRow m N r) u = configCount m u r := by
      intro u hu
      exact ih u (by omega)
    have hacc : 1 = configCount (m + 1) 0 r := (configCount_zero_people (m + 1) r).symm
    have hres := buildConfigNextRow_get m r (dpConfigRow m N r) N 0 1 j hprev hacc hj
    simpa using hres

/-- Exact agreement between `dpConfigCount` and `configCount`. -/
theorem dpConfigCount_eq_configCount (m N r : ℕ) :
    dpConfigCount m N r = configCount m N r :=
  dpConfigRow_get m N r N le_rfl

/-- Bridge certifying `nMax m r (1 / 2) = n₀` from exact integer inequalities on `dpConfigCount`. -/
theorem nMax_half_eq_of_dp {m r n₀ : ℕ} (hm : 1 ≤ m)
    (hge : m ^ n₀ ≤ 2 * dpConfigCount m n₀ r)
    (hlt : 2 * dpConfigCount m (n₀ + 1) r < m ^ (n₀ + 1)) :
    nMax m r (1 / 2) = n₀ := by
  rw [dpConfigCount_eq_configCount] at hge hlt
  refine (nMax_eq_iff m r (by norm_num) (by norm_num) n₀).mpr ⟨?_, ?_⟩
  · rw [bbpProb_eq_div]
    have hpow_pos : (0 : ℝ) < (m : ℝ) ^ n₀ := by positivity
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hpow_pos]
    have hreal : ((m : ℝ) ^ n₀) ≤ 2 * (configCount m n₀ r : ℝ) := by exact_mod_cast hge
    linarith
  · rw [bbpProb_eq_div]
    have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (n₀ + 1) := by positivity
    rw [div_lt_div_iff₀ hpow_pos (by norm_num : (0 : ℝ) < 2)]
    have hreal : 2 * (configCount m (n₀ + 1) r : ℝ) < (m : ℝ) ^ (n₀ + 1) := by exact_mod_cast hlt
    linarith

/-- Bridge certifying `nMax m 1 (1 / 2) = n₀` from descending factorials. -/
theorem nMax_half_cap_one_eq_of_descFactorial {m n₀ : ℕ} (hm : 1 ≤ m)
    (hge : m ^ n₀ ≤ 2 * m.descFactorial n₀)
    (hlt : 2 * m.descFactorial (n₀ + 1) < m ^ (n₀ + 1)) :
    nMax m 1 (1 / 2) = n₀ := by
  rw [← configCount_cap_one, ← dpConfigCount_eq_configCount] at hge hlt
  exact nMax_half_eq_of_dp hm hge hlt

/-! ### Section 1 Classic Birthday Problem & Section 4 Table 1 Exact Thresholds -/

/-- Classic birthday problem (`Section 1`, line 145): for `m = 365`, 22 people have collision
probability `< 1 / 2`. -/
theorem classicBirthdayCollisionProb_365_22_lt_half :
    classicBirthdayCollisionProb 365 22 < 1 / 2 := by
  rw [classicBirthdayCollisionProb_eq_one_sub (by decide), bbpProb_eq_div, configCount_cap_one]
  have hgt : (365 : ℕ) ^ 22 < 2 * Nat.descFactorial 365 22 := by decide
  have hreal : ((365 : ℝ) ^ 22) < 2 * (Nat.descFactorial 365 22 : ℝ) := by exact_mod_cast hgt
  have hpow : (0 : ℝ) < (365 : ℝ) ^ 22 := by positivity
  have hdiv : (1 : ℝ) / 2 < (Nat.descFactorial 365 22 : ℝ) / (365 : ℝ) ^ 22 := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hpow]
    linarith
  linarith

/-- Classic birthday problem (`Section 1`, line 145): 23 people achieve collision probability
strictly greater than `1 / 2` in a 365-day year. -/
theorem classicBirthdayCollisionProb_365_23_gt_half :
    1 / 2 < classicBirthdayCollisionProb 365 23 := by
  rw [classicBirthdayCollisionProb_eq_one_sub (by decide), bbpProb_eq_div, configCount_cap_one]
  have hlt : 2 * Nat.descFactorial 365 23 < (365 : ℕ) ^ 23 := by decide
  have hreal : 2 * (Nat.descFactorial 365 23 : ℝ) < (365 : ℝ) ^ 23 := by exact_mod_cast hlt
  have hpow : (0 : ℝ) < (365 : ℝ) ^ 23 := by positivity
  have hdiv : (Nat.descFactorial 365 23 : ℝ) / (365 : ℝ) ^ 23 < (1 : ℝ) / 2 := by
    rw [div_lt_div_iff₀ hpow (by norm_num : (0 : ℝ) < 2)]
    linarith
  linarith

/-- Pigeonhole principle for the classic birthday problem (`Section 1`, line 146): 366 people
guarantee a shared birthday in a 365-day year. -/
theorem classicBirthdayCollisionProb_365_366_eq_one :
    classicBirthdayCollisionProb 365 366 = 1 := by
  rw [classicBirthdayCollisionProb_eq_one_sub (by decide),
    bbpProb_eq_zero_of_gt_mul (by decide : 365 * 1 < 366), sub_zero]

/-- **Table 1, Full Row $r = 1$** (`m = 10, 25, 50, 100, 200, 365, 500, 1000`). -/
theorem table1_row_r1 :
    nMax 10 1 (1 / 2) = 4 ∧
      nMax 25 1 (1 / 2) = 6 ∧
      nMax 50 1 (1 / 2) = 8 ∧
      nMax 100 1 (1 / 2) = 12 ∧
      nMax 200 1 (1 / 2) = 16 ∧
      nMax 365 1 (1 / 2) = 22 ∧
      nMax 500 1 (1 / 2) = 26 ∧
      nMax 1000 1 (1 / 2) = 37 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact nMax_half_cap_one_eq_of_descFactorial (by decide) (by decide) (by decide)
  · exact nMax_half_cap_one_eq_of_descFactorial (by decide) (by decide) (by decide)
  · exact nMax_half_cap_one_eq_of_descFactorial (by decide) (by decide) (by decide)
  · exact nMax_half_cap_one_eq_of_descFactorial (by decide) (by decide) (by decide)
  · exact nMax_half_cap_one_eq_of_descFactorial (by decide) (by decide) (by decide)
  · exact nMax_half_cap_one_eq_of_descFactorial (by decide) (by decide) (by decide)
  · exact nMax_half_cap_one_eq_of_descFactorial (by decide) (by decide) (by decide)
  · exact nMax_half_cap_one_eq_of_descFactorial (by decide) (by decide) (by decide)

/-- **Table 1, Full Column $m = 10$** (`r = 1, 2, ..., 10`). -/
theorem table1_col_m10 :
    nMax 10 1 (1 / 2) = 4 ∧
      nMax 10 2 (1 / 2) = 9 ∧
      nMax 10 3 (1 / 2) = 15 ∧
      nMax 10 4 (1 / 2) = 21 ∧
      nMax 10 5 (1 / 2) = 28 ∧
      nMax 10 6 (1 / 2) = 35 ∧
      nMax 10 7 (1 / 2) = 42 ∧
      nMax 10 8 (1 / 2) = 49 ∧
      nMax 10 9 (1 / 2) = 57 ∧
      nMax 10 10 (1 / 2) = 65 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact nMax_half_eq_of_dp (by decide) (by decide) (by decide)
  · exact nMax_half_eq_of_dp (by decide) (by decide) (by decide)
  · exact nMax_half_eq_of_dp (by decide) (by decide) (by decide)
  · exact nMax_half_eq_of_dp (by decide) (by decide) (by decide)
  · exact nMax_half_eq_of_dp (by decide) (by decide) (by decide)
  · exact nMax_half_eq_of_dp (by decide) (by decide) (by decide)
  · exact nMax_half_eq_of_dp (by decide) (by decide) (by decide)
  · exact nMax_half_eq_of_dp (by decide) (by decide) (by decide)
  · exact nMax_half_eq_of_dp (by decide) (by decide) (by decide)
  · exact nMax_half_eq_of_dp (by decide) (by decide) (by decide)

/-- **Table 1, Additional Multi-Collision Thresholds** (`(m, r) = (25, 2), (50, 2), (25, 3)`). -/
theorem table1_higher_caps :
    nMax 25 2 (1 / 2) = 15 ∧
      nMax 50 2 (1 / 2) = 24 ∧
      nMax 25 3 (1 / 2) = 27 := by
  refine ⟨?_, ?_, ?_⟩
  · exact nMax_half_eq_of_dp (by decide) (by decide) (by decide)
  · exact nMax_half_eq_of_dp (by decide) (by decide) (by decide)
  · exact nMax_half_eq_of_dp (by decide) (by decide) (by decide)

/-- **Table 2 Benchmark Agreement** (`Section 4`):
all four Section 3 exact recurrence evaluators agree with `bbpProb 365 1384 10` at the
benchmark parameters `(m, n, r) = (365, 1384, 10)`. -/
theorem table2_case_four_algorithms_agree :
    (odtProbExec 365 1384 10 : ℝ) = bbpProb 365 1384 10 ∧
      (countingProbExec 365 1384 10 : ℝ) = bbpProb 365 1384 10 ∧
      (stirlingProbExec 365 1384 10 : ℝ) = bbpProb 365 1384 10 ∧
      (directProbExec 365 1384 10 : ℝ) = bbpProb 365 1384 10 ∧
      odtProbExec 365 1384 10 = countingProbExec 365 1384 10 ∧
      countingProbExec 365 1384 10 = stirlingProbExec 365 1384 10 ∧
      stirlingProbExec 365 1384 10 = directProbExec 365 1384 10 :=
  all_four_recurrence_algorithms_agree 365 1384 (by decide : 1 ≤ 10)

/-! ### Unconditional Concrete Joint Witnesses -/

/-- Explicit nontrivial configuration of 9 people across 5 days with cap `r = 2` that is both
surjective and bottleneck-valid (`dayOccupancy` = `(2, 2, 2, 2, 1)`). -/
def concreteSurjectiveConfig : BirthdayConfig 5 9 :=
  fun i => ⟨i.1 / 2, by omega⟩

@[simp]
theorem concreteSurjectiveConfig_apply (i : Fin 9) :
    concreteSurjectiveConfig i = ⟨i.1 / 2, by omega⟩ := by
  rfl

theorem concreteSurjectiveConfig_mem :
    concreteSurjectiveConfig ∈ surjectiveBoundedConfigs 5 9 2 := by
  rw [mem_surjectiveBoundedConfigs, respectsBottleneck_iff, surjective_iff_one_le_dayOccupancy]
  constructor
  · intro j
    rw [dayOccupancy_eq_card_filter]
    revert j
    decide
  · intro j
    rw [dayOccupancy_eq_card_filter]
    revert j
    decide

theorem fiberPartition_concreteSurjectiveConfig_mem :
    fiberPartition concreteSurjectiveConfig ∈ restrictedSetPartitions 9 5 2 :=
  @fiberPartition_mem_restrictedSetPartitions 5 9 2
    concreteSurjectiveConfig concreteSurjectiveConfig_mem

/-- **Unconditional Joint Non-Vacuity Witness** simultaneously instantiating an interior
nontrivial regime `(m = 10, n = 9, r = 2, γ = 1 / 2)` where:
- `2 ≤ m`, `2 ≤ r`, `r + 2 ≤ n`, `0 < γ`, `γ ≤ 1`;
- `0 < bbpProb m n r` and `bbpProb m n r < 1` (strictly nontrivial probability);
- `0 < bbpProb m (n - 1) r` and `0 < configCount m (n - 1) r` (non-degenerate conditional step);
- `nMax m r γ = n` (`IsGreatest {k | γ ≤ bbpProb m k r} n`);
- All Section 2–3 recurrences and memoization identities apply simultaneously at `(m, n, r)`. -/
theorem bottleneck_birthday_joint_witness :
    ∃ (m n r : ℕ) (γ : ℝ),
      2 ≤ m ∧
        2 ≤ r ∧
        r + 2 ≤ n ∧
        0 < γ ∧
        γ ≤ 1 ∧
        0 < bbpProb m n r ∧
        bbpProb m n r < 1 ∧
        0 < bbpProb m (n - 1) r ∧
        0 < configCount m (n - 1) r ∧
        IsGreatest {k : ℕ | γ ≤ bbpProb m k r} (nMax m r γ) ∧
        nMax m r γ = n ∧
        bbpProb m n r = bbpProb m (n - 1) r * stepSurvivalProb m n r ∧
        correctionCoeff m n r =
          (((n - 1 : ℕ) : ℝ) / ((n - 1 - r : ℕ) : ℝ)) * (((m - 1 : ℕ) : ℝ) / (m : ℝ)) *
            correctionCoeff m (n - 1) r := by
  refine ⟨10, 9, 2, 1 / 2, by decide, by decide, by decide, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hnmax : nMax 10 2 (1 / 2) = 9 := table1_col_m10.2.1
    have hge := ((nMax_eq_iff 10 2 (by norm_num) (by norm_num) 9).mp hnmax).1
    linarith
  · rw [bbpProb_eq_div]
    have hlt_nat : dpConfigCount 10 9 2 < 10 ^ 9 := by decide
    rw [dpConfigCount_eq_configCount] at hlt_nat
    have hpow_pos : (0 : ℝ) < ((10 : ℕ) : ℝ) ^ 9 := by positivity
    rw [div_lt_one hpow_pos]
    exact_mod_cast hlt_nat
  · have hnmax : nMax 10 2 (1 / 2) = 9 := table1_col_m10.2.1
    have hge9 := ((nMax_eq_iff 10 2 (by norm_num) (by norm_num) 9).mp hnmax).1
    have hge8 : bbpProb 10 9 2 ≤ bbpProb 10 8 2 := bbpProb_antitone_people 10 2 (by decide)
    linarith
  · have hpos_dp : 0 < dpConfigCount 10 8 2 := by decide
    rwa [dpConfigCount_eq_configCount] at hpos_dp
  · exact isGreatest_nMax 10 2 (by norm_num) (by norm_num)
  · exact table1_col_m10.2.1
  · have hnmax : nMax 10 2 (1 / 2) = 9 := table1_col_m10.2.1
    have hge9 := ((nMax_eq_iff 10 2 (by norm_num) (by norm_num) 9).mp hnmax).1
    have hge8 : bbpProb 10 9 2 ≤ bbpProb 10 8 2 := bbpProb_antitone_people 10 2 (by decide)
    have hpos8 : 0 < bbpProb 10 8 2 := by linarith
    exact bbpProb_eq_mul_stepSurvivalProb (by decide) (by decide) 2 hpos8
  · exact correctionCoeff_recurrence (by decide) (by decide)

/-- **Section 2 Probabilistic Model Joint Witness** simultaneously instantiating the uniform
probability measure, mutual coordinate independence, single-person marginals, bottleneck event
probability, binomial single-day occupancy law, and `nMax` boundary behavior at the interior
nontrivial witness `(m = 10, n = 9, r = 2, γ = 1 / 2)`. -/
theorem birthdayMeasure_joint_witness :
    ∃ (m n r : ℕ) (γ : ℝ),
      2 ≤ m ∧
        2 ≤ r ∧
        r + 2 ≤ n ∧
        0 < γ ∧
        γ ≤ 1 ∧
        MeasureTheory.IsProbabilityMeasure (birthdayMeasure m n) ∧
        ProbabilityTheory.iIndepFun (fun (i : Fin n) (ω : BirthdayConfig m n) => ω i)
          (birthdayMeasure m n) ∧
        (∀ (i : Fin n) (j : Fin m),
          birthdayMeasure m n {ω : BirthdayConfig m n | ω i = j} =
            ENNReal.ofReal (1 / (m : ℝ))) ∧
        birthdayMeasure m n {ω : BirthdayConfig m n | RespectsBottleneck r ω} =
          ENNReal.ofReal (bbpProb m n r) ∧
        (∀ (j : Fin m) (k : ℕ), k ≤ n →
          birthdayMeasure m n {ω : BirthdayConfig m n | dayOccupancy ω j = k} =
            ENNReal.ofReal
              ((n.choose k : ℝ) * (1 / (m : ℝ)) ^ k * (1 - 1 / (m : ℝ)) ^ (n - k))) ∧
        0 < bbpProb m n r ∧
        bbpProb m n r < 1 ∧
        r ≤ nMax m r γ ∧
        nMax m r 1 = r ∧
        ¬ BddAbove {k : ℕ | (0 : ℝ) ≤ bbpProb m k r} := by
  refine ⟨10, 9, 2, 1 / 2, by decide, by decide, by decide, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isProbabilityMeasure_birthdayMeasure (by decide) 9
  · exact iIndepFun_eval_birthdayMeasure (by decide)
  · intro i j
    exact birthdayMeasure_personDay (by decide) i j
  · exact birthdayMeasure_respectsBottleneck (by decide)
  · intro j k hk
    exact birthdayMeasure_dayOccupancy_eq_binomial (by decide) j hk
  · have hnmax : nMax 10 2 (1 / 2) = 9 := table1_col_m10.2.1
    have hge := ((nMax_eq_iff 10 2 (by norm_num) (by norm_num) 9).mp hnmax).1
    linarith
  · rw [bbpProb_eq_div]
    have hlt_nat : dpConfigCount 10 9 2 < 10 ^ 9 := by decide
    rw [dpConfigCount_eq_configCount] at hlt_nat
    have hpow_pos : (0 : ℝ) < ((10 : ℕ) : ℝ) ^ 9 := by positivity
    rw [div_lt_one hpow_pos]
    exact_mod_cast hlt_nat
  · exact r_le_nMax (by decide) (by norm_num) (by norm_num)
  · exact nMax_one_eq (by decide)
  · exact not_bddAbove_feasiblePeople_zero 10 2

end Papers.arxiv_2512_00101

end
