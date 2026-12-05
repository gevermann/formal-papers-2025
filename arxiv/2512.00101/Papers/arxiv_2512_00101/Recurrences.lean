module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chijul B. Tripathy, "The Bottleneck Birthday
   Problem", arXiv:2512.00101 (v2), https://arxiv.org/abs/2512.00101. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00101.StirlingRestricted

/-!
# Recurrences for the Bottleneck Birthday Problem

This module formalizes Section 3.1, Section 3.2, and Section 3.5 of Chijul B. Tripathy,
*The Bottleneck Birthday Problem* (`arXiv:2512.00101` v2):

- **Section 3.1 (One Day at a Time)**: Combinatorial recurrence `configCount_succ_days` and
  probability recurrence `bbpProb_one_day_recurrence` together with
  base cases `bbpProb_one_day`, `bbpProb_zero_people`, and `bbpProb_zero_days_of_pos`
  ($P(0, n, r) = 0$ for $n \ge 1$, line 186 of v2 TeX).
- **Section 3.2 (Counting Recurrence)**: Additive and piecewise recurrences for $T(m, n, k, r)$
  (`countingWays_succ_people_add`, `countingWays_recurrence_int`, and `ℤ`-domain `countingWaysInt`
  matching `\label{eqn:countingrecurrence}` verbatim), plus probability expansion
  `bbpProb_eq_sum_countingWays`.
- **Section 3.5 (Direct Probability Computation)**: Exact-$r$ single-day valid count
  `card_bottleneckConfigs_dayOccupancy_eq_cap`, conditional full-day probability `condProbDayFull`,
  conditional expectation `expectedFullDaysGivenValid`, step survival probability
  `stepSurvivalProb` ($Q(m, n, r)$) with `\label{eqn:PQrelation}` and `\label{eqn:Qformula}`,
  direct recurrence `bbpProb_direct_recurrence`, and memoization
  coefficient recurrence `correctionCoeff_recurrence`.
-/

public section

namespace Papers.arxiv_2512_00101

open scoped BigOperators

/-- Universal identity $m^n P(m, n, r) = T(m, n, r)$ holding for all `m n r : ℕ` (including
`m = 0`). -/
theorem pow_mul_bbpProb (m n r : ℕ) :
    (m : ℝ) ^ n * bbpProb m n r = (configCount m n r : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp [zero_pow hn.ne', bbpProb_zero_days_of_pos hn, configCount_zero_days_of_pos hn]
  · rw [bbpProb_eq_div]
    have hpow : (m : ℝ) ^ n ≠ 0 := by positivity
    exact mul_div_cancel₀ _ hpow

/-! ### Section 3.1: Recurrence Considering One Day at a Time -/

/-- Combinatorial one-day-at-a-time recurrence for `configCount`. -/
theorem configCount_succ_days (m n r : ℕ) :
    configCount (m + 1) n r =
      ∑ k ∈ Finset.range (min n r + 1), n.choose k * configCount m (n - k) r := by
  rw [configCount_eq_card]
  have hmaps :
      ∀ ω ∈ bottleneckConfigs (m + 1) n r,
        dayOccupancy ω (Fin.last m) ∈ Finset.range (min n r + 1) := by
    intro ω hω
    rw [Finset.mem_range, Nat.lt_succ_iff, le_min_iff]
    exact ⟨dayOccupancy_le_people ω (Fin.last m),
      respectsBottleneck_iff.mp (mem_bottleneckConfigs.mp hω) (Fin.last m)⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [Finset.mem_range, Nat.lt_succ_iff, le_min_iff] at hk
  rcases hk with ⟨hkn, hkr⟩
  rw [configCount_eq_card]
  have hbij :
      ((bottleneckConfigs (m + 1) n r).filter
        (fun ω => dayOccupancy ω (Fin.last m) = k)).card =
        (Finset.powersetCard k (Finset.univ : Finset (Fin n)) ×ˢ
          bottleneckConfigs m (n - k) r).card := by
    refine Finset.card_bij
      (fun ω hω =>
        let S := Finset.univ.filter (fun i : Fin n => ω i = Fin.last m)
        let hS : S.card = k :=
          (dayOccupancy_eq_card_filter ω (Fin.last m)).symm.trans (Finset.mem_filter.mp hω).2
        (S, restrictFromCompl S hS ω
          (fun i hi => fun heq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))))
      ?_ ?_ ?_
    · intro ω hω
      rcases Finset.mem_filter.mp hω with ⟨hω_bott, hlast⟩
      let S := Finset.univ.filter (fun i : Fin n => ω i = Fin.last m)
      have hS : S.card = k := (dayOccupancy_eq_card_filter ω (Fin.last m)).symm.trans hlast
      have hmerge := mergeLastDay_restrictFromCompl ω hlast
      refine Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩,
          mem_bottleneckConfigs.mpr ?_⟩
      rw [respectsBottleneck_iff]
      intro j₀
      rw [← dayOccupancy_mergeLastDay_castSucc S hS _ j₀]
      dsimp only
      have hcongr :
          restrictFromCompl S hS ω
            (fun i hi => fun heq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)) =
            restrictFromCompl S (dayOccupancy_eq_card_filter ω (Fin.last m) ▸ hlast) ω
              (fun i hi => by simpa [S] using hi) := rfl
      rw [hcongr, hmerge]
      exact respectsBottleneck_iff.mp (mem_bottleneckConfigs.mp hω_bott) j₀.castSucc
    · intro ω₁ hω₁ ω₂ hω₂ heq
      have hlast₁ : dayOccupancy ω₁ (Fin.last m) = k := (Finset.mem_filter.mp hω₁).2
      have hlast₂ : dayOccupancy ω₂ (Fin.last m) = k := (Finset.mem_filter.mp hω₂).2
      have hfst :
          Finset.univ.filter (fun i : Fin n => ω₁ i = Fin.last m) =
            Finset.univ.filter (fun i : Fin n => ω₂ i = Fin.last m) :=
        congr_arg (@Prod.fst (Finset (Fin n)) (BirthdayConfig m (n - k))) heq
      have hsnd :=
        congr_arg (@Prod.snd (Finset (Fin n)) (BirthdayConfig m (n - k))) heq
      have hpair :
          splitLastDayEquiv m n k ⟨ω₁, hlast₁⟩ = splitLastDayEquiv m n k ⟨ω₂, hlast₂⟩ := by
        rw [splitLastDayEquiv_apply, splitLastDayEquiv_apply]
        exact Prod.ext (Subtype.ext hfst) hsnd
      exact congr_arg Subtype.val ((splitLastDayEquiv m n k).injective hpair)
    · intro p hp
      rcases p with ⟨S, ω'⟩
      rcases Finset.mem_product.mp hp with ⟨hS_mem, hω'_mem⟩
      have hS : S.card = k := (Finset.mem_powersetCard.mp hS_mem).2
      have hω'_bott := respectsBottleneck_iff.mp (mem_bottleneckConfigs.mp hω'_mem)
      refine ⟨mergeLastDay S hS ω', ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨mem_bottleneckConfigs.mpr ?_,
          dayOccupancy_mergeLastDay_last S hS ω'⟩
        rw [respectsBottleneck_iff]
        intro j
        refine Fin.lastCases ?_ ?_ j
        · rw [dayOccupancy_mergeLastDay_last]
          exact hkr
        · intro j₀
          rw [dayOccupancy_mergeLastDay_castSucc]
          exact hω'_bott j₀
      · dsimp only
        let S' := Finset.univ.filter (fun i : Fin n => mergeLastDay S hS ω' i = Fin.last m)
        have hfilter : S' = S := filter_mergeLastDay_eq_last S hS ω'
        refine Prod.ext hfilter ?_
        have hS' : S'.card = k :=
          (dayOccupancy_eq_card_filter (mergeLastDay S hS ω') (Fin.last m)).symm.trans
            (dayOccupancy_mergeLastDay_last S hS ω')
        have hcongr :
            restrictFromCompl S' hS' (mergeLastDay S hS ω')
              (fun i hi => fun heq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)) =
              restrictFromCompl S hS (mergeLastDay S hS ω')
                (fun _ hi => mergeLastDay_ne_last_of_notMem S hS ω' hi) :=
          restrictFromCompl_congr hfilter hS' hS (mergeLastDay S hS ω') _ _
        exact hcongr.trans (restrictFromCompl_mergeLastDay S hS ω')
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **One-Day-at-a-Time Recurrence for BBP** (`Section 3.1`):
$$P(m, n, r) = \sum_{k = 0}^{\min(n, r)} \binom{n}{k} \left(\frac{1}{m}\right)^k
\left(1 - \frac{1}{m}\right)^{n - k} P(m - 1, n - k, r).$$ -/
theorem bbpProb_one_day_recurrence {m : ℕ} (hm : 1 ≤ m) (n r : ℕ) :
    bbpProb m n r =
      ∑ k ∈ Finset.range (min n r + 1),
        (n.choose k : ℝ) * (1 / (m : ℝ)) ^ k * (1 - 1 / (m : ℝ)) ^ (n - k) *
          bbpProb (m - 1) (n - k) r := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : m ≠ 0)
  simp only [Nat.add_sub_cancel]
  rw [bbpProb_eq_div, configCount_succ_days m' n r]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [Finset.mem_range, Nat.lt_succ_iff, le_min_iff] at hk
  rcases hk with ⟨hkn, _⟩
  set M : ℝ := (m' : ℝ) + 1
  have hm_pos : 0 < M := by positivity
  have hm_ne : M ≠ 0 := hm_pos.ne'
  have hone_sub : 1 - 1 / M = (m' : ℝ) / M := by
    have hM : M - 1 = (m' : ℝ) := by simp [M]
    field_simp
    linarith
  have hpow_split : M ^ n = M ^ k * M ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [hone_sub, div_pow, div_pow, one_pow, hpow_split]
  have hterm :
      (n.choose k : ℝ) * (1 / M ^ k) * ((m' : ℝ) ^ (n - k) / M ^ (n - k)) *
          bbpProb m' (n - k) r =
        (n.choose k : ℝ) * ((m' : ℝ) ^ (n - k) * bbpProb m' (n - k) r) /
          (M ^ k * M ^ (n - k)) := by
    field_simp
  rw [hterm, pow_mul_bbpProb]

/-! ### Section 3.2: Recurrence Based on Counting $T(m, n, k, r)$ -/

private theorem choose_mul_factorial_succ_succ (m k : ℕ) :
    (m + 1).choose (k + 1) * (k + 1).factorial = (m + 1) * (m.choose k * k.factorial) := by
  by_cases hkm : k ≤ m
  · refine Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (m - k)) ?_
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hkm)
    rw [Nat.succ_sub_succ_eq_sub] at h1
    have h2 := Nat.choose_mul_factorial_mul_factorial hkm
    calc
      (m + 1).choose (k + 1) * (k + 1).factorial * (m - k).factorial =
          (m + 1).factorial := h1
      _ = (m + 1) * m.factorial := Nat.factorial_succ m
      _ = (m + 1) * (m.choose k * k.factorial * (m - k).factorial) := by rw [← h2]
      _ = (m + 1) * (m.choose k * k.factorial) * (m - k).factorial := by ring
  · have hlt : m < k := by omega
    rw [Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ hlt), Nat.choose_eq_zero_of_lt hlt]
    simp

private theorem choose_mul_factorial_succ_right (m k : ℕ) :
    m.choose (k + 1) * (k + 1).factorial = (m - k) * (m.choose k * k.factorial) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rcases k with _ | k'
    · simp [Nat.factorial_one]
    · rw [choose_mul_factorial_succ_succ m (k' + 1), ih k',
        choose_mul_factorial_succ_succ m k', Nat.succ_sub_succ_eq_sub]
      ring

@[simp]
theorem countingWays_zero_zero (m r : ℕ) : countingWays m 0 0 r = 1 := by
  rw [countingWays_eq_choose_mul_factorial_mul_restrictedStirling2]
  simp

@[simp]
theorem countingWays_zero_people_of_pos (m : ℕ) {k : ℕ} (hk : 0 < k) (r : ℕ) :
    countingWays m 0 k r = 0 := by
  rw [countingWays_eq_choose_mul_factorial_mul_restrictedStirling2,
    restrictedStirling2_zero_left hk, mul_zero]

@[simp]
theorem countingWays_zero_days_used_of_pos (m : ℕ) {n : ℕ} (hn : 0 < n) (r : ℕ) :
    countingWays m n 0 r = 0 := by
  rw [countingWays_eq_choose_mul_factorial_mul_restrictedStirling2,
    restrictedStirling2_zero_right hn, mul_zero]

theorem countingWays_eq_zero_of_lt_days {m n k r : ℕ} (h : m < k) :
    countingWays m n k r = 0 := by
  rw [countingWays_eq_choose_mul_factorial_mul_restrictedStirling2,
    Nat.choose_eq_zero_of_lt h, zero_mul, zero_mul]

theorem countingWays_eq_zero_of_people_lt_days {m n k r : ℕ} (h : n < k) :
    countingWays m n k r = 0 := by
  rw [countingWays_eq_choose_mul_factorial_mul_restrictedStirling2,
    restrictedStirling2_eq_zero_of_lt h, mul_zero]

theorem countingWays_eq_zero_of_gt_mul {m n k r : ℕ} (h : k * r < n) :
    countingWays m n k r = 0 := by
  rw [countingWays_eq_choose_mul_factorial_mul_restrictedStirling2,
    restrictedStirling2_eq_zero_of_gt_mul h, mul_zero]

/-- Additive counting recurrence for $T(m, n, k, r)$ (`Section 3.2`, Equation 4):
$$T(m, n + 1, k + 1, r) + m \binom{n}{r} T(m - 1, n - r, k, r)
  = (m - k) T(m, n, k, r) + (k + 1) T(m, n, k + 1, r).$$ -/
theorem countingWays_succ_people_add (m n k r : ℕ) (hr : 1 ≤ r) :
    countingWays m (n + 1) (k + 1) r + m * n.choose r * countingWays (m - 1) (n - r) k r =
      (m - k) * countingWays m n k r + (k + 1) * countingWays m n (k + 1) r := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [countingWays_eq_zero_of_lt_days (Nat.succ_pos k)]
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm.ne'
    simp only [Nat.add_sub_cancel]
    have hrec := restrictedStirling2_succ_succ_add n k r hr
    have hmul :=
      congr_arg (fun x => (m' + 1).choose (k + 1) * (k + 1).factorial * x) hrec
    simp only [mul_add] at hmul
    have hterm1 :
        (m' + 1).choose (k + 1) * (k + 1).factorial * restrictedStirling2 (n + 1) (k + 1) r =
          countingWays (m' + 1) (n + 1) (k + 1) r :=
      (countingWays_eq_choose_mul_factorial_mul_restrictedStirling2 (m' + 1) (n + 1) (k + 1) r).symm
    have hterm2 :
        (m' + 1).choose (k + 1) * (k + 1).factorial *
            (n.choose r * restrictedStirling2 (n - r) k r) =
          (m' + 1) * n.choose r * countingWays m' (n - r) k r := by
      rw [choose_mul_factorial_succ_succ m' k,
        countingWays_eq_choose_mul_factorial_mul_restrictedStirling2]
      ring
    have hterm3 :
        (m' + 1).choose (k + 1) * (k + 1).factorial * restrictedStirling2 n k r =
          (m' + 1 - k) * countingWays (m' + 1) n k r := by
      rw [choose_mul_factorial_succ_right (m' + 1) k,
        countingWays_eq_choose_mul_factorial_mul_restrictedStirling2]
      ring
    have hterm4 :
        (m' + 1).choose (k + 1) * (k + 1).factorial *
            ((k + 1) * restrictedStirling2 n (k + 1) r) =
          (k + 1) * countingWays (m' + 1) n (k + 1) r := by
      rw [countingWays_eq_choose_mul_factorial_mul_restrictedStirling2]
      ring
    rw [hterm1, hterm2, hterm3, hterm4] at hmul
    exact hmul

/-- Piecewise counting recurrence on `ℕ` valued in `ℤ` (`Section 3.2`). -/
theorem countingWays_recurrence_int (m n k r : ℕ) (hr : 1 ≤ r) :
    (countingWays m n k r : ℤ) =
      if (n = 0 ∧ 0 < k) ∨ (0 < n ∧ k = 0) ∨ (n < k) ∨ (k * r < n) ∨ (m < k) then 0
      else if n = 0 ∧ k = 0 then 1
      else
        ((m - k + 1 : ℕ) : ℤ) * (countingWays m (n - 1) (k - 1) r : ℤ) +
          (k : ℤ) * (countingWays m (n - 1) k r : ℤ) -
          (m : ℤ) * ((n - 1).choose r : ℤ) *
            (countingWays (m - 1) (n - 1 - r) (k - 1) r : ℤ) := by
  split_ifs with hzero horig
  · rcases hzero with ⟨rfl, hk⟩ | ⟨hn, rfl⟩ | hnk | hkr | hmk
    · simp [countingWays_zero_people_of_pos m hk r]
    · simp [countingWays_zero_days_used_of_pos m hn r]
    · simp [countingWays_eq_zero_of_people_lt_days hnk]
    · simp [countingWays_eq_zero_of_gt_mul hkr]
    · simp [countingWays_eq_zero_of_lt_days hmk]
  · rcases horig with ⟨rfl, rfl⟩
    simp
  · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
    have hkm : k' + 1 ≤ m := by omega
    have hsub_eq : m - (k' + 1) + 1 = m - k' := by omega
    simp only [Nat.add_sub_cancel, hsub_eq]
    have hadd := countingWays_succ_people_add m n' k' r hr
    have hint :
        (countingWays m (n' + 1) (k' + 1) r : ℤ) +
          (m : ℤ) * (n'.choose r : ℤ) * (countingWays (m - 1) (n' - r) k' r : ℤ) =
          ((m - k' : ℕ) : ℤ) * (countingWays m n' k' r : ℤ) +
            ((k' + 1 : ℕ) : ℤ) * (countingWays m n' (k' + 1) r : ℤ) := by
      exact_mod_cast hadd
    push_cast at hint ⊢
    linarith

/-- Integer-domain extension $T_{\mathbb{Z}}(m, n, k, r)$ of `countingWays` (`0` for negative
arguments per `Section 3.2`, line 207). -/
def countingWaysInt (m n k : ℤ) (r : ℕ) : ℤ :=
  if m < 0 ∨ n < 0 ∨ k < 0 then 0
  else (countingWays m.natAbs n.natAbs k.natAbs r : ℤ)

theorem countingWaysInt_def (m n k : ℤ) (r : ℕ) :
    countingWaysInt m n k r =
      if m < 0 ∨ n < 0 ∨ k < 0 then 0
      else (countingWays m.natAbs n.natAbs k.natAbs r : ℤ) := by
  rfl

private theorem countingWaysInt_natCast (a b c r : ℕ) :
    countingWaysInt (a : ℤ) (b : ℤ) (c : ℤ) r = (countingWays a b c r : ℤ) := by
  unfold countingWaysInt
  split_ifs with hneg
  · rcases hneg with h | h | h
    · omega
    · omega
    · omega
  · simp

/-- **Full Piecewise Counting Recurrence on `ℤ`** (`Section 3.2`,
`\label{eqn:countingrecurrence}` verbatim):
$$T(m, n, k, r) = \begin{cases}
  0, & \text{if } (n \le 0 \land k > 0) \lor (n > 0 \land k \le 0) \lor (n < k)
        \lor (n > kr) \lor (m - k + 1 \le 0); \\
  1, & \text{if } n = 0 \land k = 0; \\
  (m - k + 1) T(m, n - 1, k - 1, r) + k T(m, n - 1, k, r)
    - m \binom{n - 1}{r} T(m - 1, n - 1 - r, k - 1, r), & \text{otherwise.}
\end{cases}$$ -/
theorem countingWaysInt_recurrence {m n k : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hk : 0 ≤ k)
    {r : ℕ} (hr : 1 ≤ r) :
    countingWaysInt m n k r =
      if (n ≤ 0 ∧ k > 0) ∨ (n > 0 ∧ k ≤ 0) ∨ (n < k) ∨ (n > k * (r : ℤ)) ∨
          (m - k + 1 ≤ 0) then 0
      else if n = 0 ∧ k = 0 then 1
      else
        (m - k + 1) * countingWaysInt m (n - 1) (k - 1) r +
          k * countingWaysInt m (n - 1) k r -
          m * ((n - 1).natAbs.choose r : ℤ) *
            countingWaysInt (m - 1) (n - 1 - (r : ℤ)) (k - 1) r := by
  obtain ⟨mN, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  obtain ⟨nN, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  obtain ⟨kN, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  have hbase : countingWaysInt (mN : ℤ) (nN : ℤ) (kN : ℤ) r = (countingWays mN nN kN r : ℤ) := by
    simp [countingWaysInt]
  rw [hbase]
  split_ifs with hzero horig
  · rcases hzero with ⟨hn0, hk0⟩ | ⟨hn0, hk0⟩ | hnk | hkr | hmk
    · have hn_eq : nN = 0 := by omega
      have hk_pos : 0 < kN := by omega
      subst hn_eq
      simp [countingWays_zero_people_of_pos mN hk_pos r]
    · have hn_pos : 0 < nN := by omega
      have hk_eq : kN = 0 := by omega
      subst hk_eq
      simp [countingWays_zero_days_used_of_pos mN hn_pos r]
    · have hlt : nN < kN := by omega
      simp [countingWays_eq_zero_of_people_lt_days hlt]
    · have hgt : kN * r < nN := by exact_mod_cast hkr
      simp [countingWays_eq_zero_of_gt_mul hgt]
    · have hlt : mN < kN := by omega
      simp [countingWays_eq_zero_of_lt_days hlt]
  · have hn_eq : nN = 0 := by omega
    have hk_eq : kN = 0 := by omega
    subst hn_eq
    subst hk_eq
    simp
  · have hn_pos : 1 ≤ nN := by omega
    have hk_pos : 1 ≤ kN := by omega
    have hkm : kN ≤ mN := by omega
    have hm_pos : 1 ≤ mN := le_trans hk_pos hkm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : mN ≠ 0)
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : nN ≠ 0)
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : kN ≠ 0)
    have h1 :
        countingWaysInt ((m' + 1 : ℕ) : ℤ) (((n' + 1 : ℕ) : ℤ) - 1) (((k' + 1 : ℕ) : ℤ) - 1) r =
          (countingWays (m' + 1) n' k' r : ℤ) := by
      have hn_s : ((n' + 1 : ℕ) : ℤ) - 1 = (n' : ℤ) := by omega
      have hk_s : ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) := by omega
      rw [hn_s, hk_s, countingWaysInt_natCast]
    have h2 :
        countingWaysInt ((m' + 1 : ℕ) : ℤ) (((n' + 1 : ℕ) : ℤ) - 1) ((k' + 1 : ℕ) : ℤ) r =
          (countingWays (m' + 1) n' (k' + 1) r : ℤ) := by
      have hn_s : ((n' + 1 : ℕ) : ℤ) - 1 = (n' : ℤ) := by omega
      rw [hn_s, countingWaysInt_natCast]
    have hn_abs : (((n' + 1 : ℕ) : ℤ) - 1).natAbs = n' := by omega
    have h3 :
        (n'.choose r : ℤ) *
            countingWaysInt (((m' + 1 : ℕ) : ℤ) - 1) (((n' + 1 : ℕ) : ℤ) - 1 - (r : ℤ))
              (((k' + 1 : ℕ) : ℤ) - 1) r =
          (n'.choose r : ℤ) * (countingWays m' (n' - r) k' r : ℤ) := by
      by_cases hnr : r ≤ n'
      · have hm_s : ((m' + 1 : ℕ) : ℤ) - 1 = (m' : ℤ) := by omega
        have hk_s : ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) := by omega
        have hnr_s : ((n' + 1 : ℕ) : ℤ) - 1 - (r : ℤ) = ((n' - r : ℕ) : ℤ) := by omega
        rw [hm_s, hk_s, hnr_s, countingWaysInt_natCast]
      · have hlt : n' < r := by omega
        simp [Nat.choose_eq_zero_of_lt hlt]
    rw [h1, h2, hn_abs, mul_assoc (((m' + 1 : ℕ) : ℤ)), h3, ← mul_assoc]
    have hadd := countingWays_succ_people_add (m' + 1) n' k' r hr
    simp only [Nat.add_sub_cancel] at hadd
    have hint :
        (countingWays (m' + 1) (n' + 1) (k' + 1) r : ℤ) +
          ((m' + 1 : ℕ) : ℤ) * (n'.choose r : ℤ) * (countingWays m' (n' - r) k' r : ℤ) =
          ((m' + 1 - k' : ℕ) : ℤ) * (countingWays (m' + 1) n' k' r : ℤ) +
            ((k' + 1 : ℕ) : ℤ) * (countingWays (m' + 1) n' (k' + 1) r : ℤ) := by
      exact_mod_cast hadd
    have hmk_cast :
        ((m' + 1 : ℕ) : ℤ) - ((k' + 1 : ℕ) : ℤ) + 1 = ((m' + 1 - k' : ℕ) : ℤ) := by
      omega
    rw [hmk_cast]
    linarith

/-- Probability expansion across $T(m, n, k, r)$ (`Section 3.2`, Equation 7):
$$P(m, n, r) = \frac{1}{m^n} \sum_{k = \lceil n / r \rceil}^{\min(m, n)} T(m, n, k, r).$$ -/
theorem bbpProb_eq_sum_countingWays (m n r : ℕ) (hr : 1 ≤ r) :
    bbpProb m n r =
      (1 / (m : ℝ) ^ n) *
        ∑ k ∈ Finset.Icc ⌈(n : ℝ) / (r : ℝ)⌉₊ (min m n), (countingWays m n k r : ℝ) := by
  rw [bbpProb_eq_div, configCount_eq_sum_countingWays m n r hr]
  push_cast
  ring

/-! ### Section 3.5: Direct Probability Computation Recurrence -/

private theorem card_bottleneckConfigs_last_eq_cap (m' n r : ℕ) :
    ((bottleneckConfigs (m' + 1) n r).filter
      (fun u => dayOccupancy u (Fin.last m') = r)).card =
      n.choose r * configCount m' (n - r) r := by
  by_cases hnr : r ≤ n
  · rw [configCount_eq_card]
    have hbij :
        ((bottleneckConfigs (m' + 1) n r).filter
          (fun u => dayOccupancy u (Fin.last m') = r)).card =
          (Finset.powersetCard r (Finset.univ : Finset (Fin n)) ×ˢ
            bottleneckConfigs m' (n - r) r).card := by
      refine Finset.card_bij
        (fun u hu =>
          let S := Finset.univ.filter (fun i : Fin n => u i = Fin.last m')
          let hS : S.card = r :=
            (dayOccupancy_eq_card_filter u (Fin.last m')).symm.trans (Finset.mem_filter.mp hu).2
          (S, restrictFromCompl S hS u
            (fun i hi => fun heq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))))
        ?_ ?_ ?_
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hu_bott, hlast⟩
        let S := Finset.univ.filter (fun i : Fin n => u i = Fin.last m')
        have hS : S.card = r := (dayOccupancy_eq_card_filter u (Fin.last m')).symm.trans hlast
        have hmerge := mergeLastDay_restrictFromCompl u hlast
        refine Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩,
            mem_bottleneckConfigs.mpr ?_⟩
        rw [respectsBottleneck_iff]
        intro j₀
        rw [← dayOccupancy_mergeLastDay_castSucc S hS _ j₀]
        dsimp only
        have hcongr :
            restrictFromCompl S hS u
              (fun i hi => fun heq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)) =
              restrictFromCompl S (dayOccupancy_eq_card_filter u (Fin.last m') ▸ hlast) u
                (fun i hi => by simpa [S] using hi) := rfl
        rw [hcongr, hmerge]
        exact respectsBottleneck_iff.mp (mem_bottleneckConfigs.mp hu_bott) j₀.castSucc
      · intro u₁ hu₁ u₂ hu₂ heq
        have hlast₁ : dayOccupancy u₁ (Fin.last m') = r := (Finset.mem_filter.mp hu₁).2
        have hlast₂ : dayOccupancy u₂ (Fin.last m') = r := (Finset.mem_filter.mp hu₂).2
        have hfst :
            Finset.univ.filter (fun i : Fin n => u₁ i = Fin.last m') =
              Finset.univ.filter (fun i : Fin n => u₂ i = Fin.last m') :=
          congr_arg (@Prod.fst (Finset (Fin n)) (BirthdayConfig m' (n - r))) heq
        have hsnd :=
          congr_arg (@Prod.snd (Finset (Fin n)) (BirthdayConfig m' (n - r))) heq
        have hpair :
            splitLastDayEquiv m' n r ⟨u₁, hlast₁⟩ = splitLastDayEquiv m' n r ⟨u₂, hlast₂⟩ := by
          rw [splitLastDayEquiv_apply, splitLastDayEquiv_apply]
          exact Prod.ext (Subtype.ext hfst) hsnd
        exact congr_arg Subtype.val ((splitLastDayEquiv m' n r).injective hpair)
      · intro p hp
        rcases p with ⟨S, ω'⟩
        rcases Finset.mem_product.mp hp with ⟨hS_mem, hω'_mem⟩
        have hS : S.card = r := (Finset.mem_powersetCard.mp hS_mem).2
        have hω'_bott := respectsBottleneck_iff.mp (mem_bottleneckConfigs.mp hω'_mem)
        refine ⟨mergeLastDay S hS ω', ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨mem_bottleneckConfigs.mpr ?_,
            dayOccupancy_mergeLastDay_last S hS ω'⟩
          rw [respectsBottleneck_iff]
          intro j
          refine Fin.lastCases ?_ ?_ j
          · rw [dayOccupancy_mergeLastDay_last]
          · intro j₀
            rw [dayOccupancy_mergeLastDay_castSucc]
            exact hω'_bott j₀
        · dsimp only
          let S' := Finset.univ.filter (fun i : Fin n => mergeLastDay S hS ω' i = Fin.last m')
          have hfilter : S' = S := filter_mergeLastDay_eq_last S hS ω'
          refine Prod.ext hfilter ?_
          have hS' : S'.card = r :=
            (dayOccupancy_eq_card_filter (mergeLastDay S hS ω') (Fin.last m')).symm.trans
              (dayOccupancy_mergeLastDay_last S hS ω')
          have hcongr :
              restrictFromCompl S' hS' (mergeLastDay S hS ω')
                (fun i hi => fun heq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)) =
                restrictFromCompl S hS (mergeLastDay S hS ω')
                  (fun _ hi => mergeLastDay_ne_last_of_notMem S hS ω' hi) :=
            restrictFromCompl_congr hfilter hS' hS (mergeLastDay S hS ω') _ _
          exact hcongr.trans (restrictFromCompl_mergeLastDay S hS ω')
    rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · have hlt : n < r := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, zero_mul]
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
    intro u hu
    have hlast := (Finset.mem_filter.mp hu).2
    have hle := dayOccupancy_le_people u (Fin.last m')
    omega

/-- Number of valid configurations of `n` people over `m ≥ 1` days in which day `i` has **exactly
`r` birthdays** equals $\binom{n}{r} T(m - 1, n - r, r)$ (`Section 3.5`, line 315). -/
theorem card_bottleneckConfigs_dayOccupancy_eq_cap {m : ℕ} (hm : 1 ≤ m) (n r : ℕ) (i : Fin m) :
    ((bottleneckConfigs m n r).filter (fun u => dayOccupancy u i = r)).card =
      n.choose r * configCount (m - 1) (n - r) r := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : m ≠ 0)
  simp only [Nat.add_sub_cancel]
  rw [← card_bottleneckConfigs_last_eq_cap m' n r]
  let σ : Fin (m' + 1) ≃ Fin (m' + 1) := Equiv.swap i (Fin.last m')
  refine Finset.card_bij (fun u _ => σ ∘ u) ?_ ?_ ?_
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_bott, hu_cap⟩
    refine Finset.mem_filter.mpr ⟨mem_bottleneckConfigs.mpr ?_, ?_⟩
    · exact (respectsBottleneck_postcomp_equiv σ).mpr (mem_bottleneckConfigs.mp hu_bott)
    · have hpost := dayOccupancy_postcomp_equiv σ u i
      simpa [σ] using hpost.trans hu_cap
  · intro u₁ _ u₂ _ heq
    funext x
    exact σ.injective (congr_fun heq x)
  · intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hv_bott, hv_cap⟩
    refine ⟨σ.symm ∘ v, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨mem_bottleneckConfigs.mpr ?_, ?_⟩
      · exact (respectsBottleneck_postcomp_equiv σ.symm).mpr (mem_bottleneckConfigs.mp hv_bott)
      · have hpost := dayOccupancy_postcomp_equiv σ.symm v (Fin.last m')
        simpa [σ] using hpost.trans hv_cap
    · funext x
      simp

/-- Conditional probability that day `i` has `r` birthdays given a valid `(n - 1)`-person
configuration (`Section 3.5`, line 317). -/
noncomputable def condProbDayFull (m n r : ℕ) (i : Fin m) : ℝ :=
  (((bottleneckConfigs m (n - 1) r).filter (fun u => dayOccupancy u i = r)).card : ℝ) /
    (configCount m (n - 1) r : ℝ)

theorem condProbDayFull_def (m n r : ℕ) (i : Fin m) :
    condProbDayFull m n r i =
      (((bottleneckConfigs m (n - 1) r).filter (fun u => dayOccupancy u i = r)).card : ℝ) /
        (configCount m (n - 1) r : ℝ) := by
  rfl

theorem condProbDayFull_eq {m : ℕ} (hm : 1 ≤ m) (n r : ℕ) (i : Fin m) :
    condProbDayFull m n r i =
      ((n - 1).choose r : ℝ) * (configCount (m - 1) (n - 1 - r) r : ℝ) /
        (configCount m (n - 1) r : ℝ) := by
  rw [condProbDayFull, card_bottleneckConfigs_dayOccupancy_eq_cap hm (n - 1) r i]
  push_cast
  ring

/-- Conditional expected number of days with exactly `r` birthdays given a valid `(n - 1)`-person
configuration (`Section 3.5`, line 323). -/
noncomputable def expectedFullDaysGivenValid (m n r : ℕ) : ℝ :=
  (1 / (configCount m (n - 1) r : ℝ)) *
    ∑ ω ∈ bottleneckConfigs m (n - 1) r,
      ((Finset.univ.filter (fun i : Fin m => dayOccupancy ω i = r)).card : ℝ)

theorem expectedFullDaysGivenValid_def (m n r : ℕ) :
    expectedFullDaysGivenValid m n r =
      (1 / (configCount m (n - 1) r : ℝ)) *
        ∑ ω ∈ bottleneckConfigs m (n - 1) r,
          ((Finset.univ.filter (fun i : Fin m => dayOccupancy ω i = r)).card : ℝ) := by
  rfl

theorem expectedFullDaysGivenValid_eq {m : ℕ} (hm : 1 ≤ m) (n r : ℕ) :
    expectedFullDaysGivenValid m n r =
      (m : ℝ) *
        (((n - 1).choose r : ℝ) * (configCount (m - 1) (n - 1 - r) r : ℝ) /
          (configCount m (n - 1) r : ℝ)) := by
  rw [expectedFullDaysGivenValid]
  have hsum_nat :
      ∑ ω ∈ bottleneckConfigs m (n - 1) r,
        (Finset.univ.filter (fun i : Fin m => dayOccupancy ω i = r)).card =
        m * (n - 1).choose r * configCount (m - 1) (n - 1 - r) r := by
    have hswap :
        ∑ ω ∈ bottleneckConfigs m (n - 1) r,
          (Finset.univ.filter (fun i : Fin m => dayOccupancy ω i = r)).card =
          ∑ i ∈ (Finset.univ : Finset (Fin m)),
            ((bottleneckConfigs m (n - 1) r).filter (fun ω => dayOccupancy ω i = r)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hconst :
        ∀ i ∈ (Finset.univ : Finset (Fin m)),
          ((bottleneckConfigs m (n - 1) r).filter (fun ω => dayOccupancy ω i = r)).card =
            (n - 1).choose r * configCount (m - 1) (n - 1 - r) r :=
      fun i _ => card_bottleneckConfigs_dayOccupancy_eq_cap hm (n - 1) r i
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← mul_assoc]
  have hsum_real :
      ∑ ω ∈ bottleneckConfigs m (n - 1) r,
        ((Finset.univ.filter (fun i : Fin m => dayOccupancy ω i = r)).card : ℝ) =
        (m : ℝ) * ((n - 1).choose r : ℝ) * (configCount (m - 1) (n - 1 - r) r : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hsum_nat
  rw [hsum_real]
  ring

/-- Exact step recurrence on valid configuration counts $T(m, n + 1, r)$ (`Section 3.5`):
$$T(m, n + 1, r) + m \binom{n}{r} T(m - 1, n - r, r) = m \, T(m, n, r).$$ -/
theorem configCount_succ_people_add {m : ℕ} (hm : 1 ≤ m) (n r : ℕ) :
    configCount m (n + 1) r + m * n.choose r * configCount (m - 1) (n - r) r =
      m * configCount m n r := by
  let P_all := bottleneckConfigs m n r ×ˢ (Finset.univ : Finset (Fin m))
  let P_lt := P_all.filter (fun p => dayOccupancy p.1 p.2 ≠ r)
  let P_eq := P_all.filter (fun p => dayOccupancy p.1 p.2 = r)
  have hsplit : P_lt.card + P_eq.card = P_all.card := by
    have hdisj : Disjoint P_lt P_eq := by
      rw [Finset.disjoint_left]
      intro p h₁ h₂
      exact (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
    have hunion : P_lt ∪ P_eq = P_all := by
      ext p
      simp only [P_lt, P_eq, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hPall : P_all.card = m * configCount m n r := by
    rw [configCount_eq_card]
    simp [P_all, Finset.card_product, mul_comm]
  have hPlt : configCount m (n + 1) r = P_lt.card := by
    rw [configCount_eq_card]
    refine Finset.card_bij
      (fun ω _ => (fun i : Fin n => ω i.castSucc, ω (Fin.last n))) ?_ ?_ ?_
    · intro ω hω
      have hbott := respectsBottleneck_iff.mp (mem_bottleneckConfigs.mp hω)
      have hsnoc := snoc_init_last ω
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨mem_bottleneckConfigs.mpr ?_, Finset.mem_univ _⟩, ?_⟩
      · rw [respectsBottleneck_iff]
        intro j
        dsimp only
        have hj := hbott j
        rw [← hsnoc, dayOccupancy_snoc] at hj
        omega
      · dsimp only
        let dLast := ω (Fin.last n)
        have hj := hbott dLast
        conv at hj =>
          arg 1
          rw [← hsnoc]
        rw [dayOccupancy_snoc] at hj
        have hite : (if ω (Fin.last n) = dLast then 1 else 0) = 1 := by simp [dLast]
        rw [hite] at hj
        dsimp only [dLast] at hj
        omega
    · intro ω₁ _ ω₂ _ heq
      have hfst : (fun i : Fin n => ω₁ i.castSucc) = (fun i : Fin n => ω₂ i.castSucc) :=
        congr_arg Prod.fst heq
      have hsnd : ω₁ (Fin.last n) = ω₂ (Fin.last n) :=
        congr_arg Prod.snd heq
      rw [← snoc_init_last ω₁, ← snoc_init_last ω₂, hfst, hsnd]
    · intro p hp
      rcases p with ⟨u, d⟩
      rcases Finset.mem_filter.mp hp with ⟨hp_all, hner⟩
      have hu_bott := respectsBottleneck_iff.mp (mem_bottleneckConfigs.mp
        (Finset.mem_product.mp hp_all).1)
      dsimp only at hner
      have hdu_le : dayOccupancy u d ≤ r := hu_bott d
      have hdu_lt : dayOccupancy u d + 1 ≤ r := by omega
      have hinit : (fun i : Fin n => Fin.snoc (α := fun _ => Fin m) u d i.castSucc) = u := by
        funext i
        exact Fin.snoc_castSucc (α := fun _ => Fin m) d u i
      refine ⟨Fin.snoc (α := fun _ => Fin m) u d, ?_, ?_⟩
      · refine mem_bottleneckConfigs.mpr (respectsBottleneck_iff.mpr ?_)
        intro j
        rw [dayOccupancy_snoc]
        rcases eq_or_ne d j with rfl | hdj
        · simp only [↓reduceIte]
          exact hdu_lt
        · simp only [hdj, ↓reduceIte, add_zero]
          exact hu_bott j
      · exact Prod.ext hinit (Fin.snoc_last (α := fun _ => Fin m) d u)
  have hPeq : P_eq.card = m * n.choose r * configCount (m - 1) (n - r) r := by
    have hmaps : ∀ p ∈ P_eq, p.2 ∈ (Finset.univ : Finset (Fin m)) :=
      fun _ _ => Finset.mem_univ _
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib_cap :
        ∀ d ∈ (Finset.univ : Finset (Fin m)),
          (P_eq.filter (fun p => p.2 = d)).card =
            n.choose r * configCount (m - 1) (n - r) r := by
      intro d _
      rw [← card_bottleneckConfigs_dayOccupancy_eq_cap hm n r d]
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_eq, rfl⟩
        rcases Finset.mem_filter.mp hp_eq with ⟨hp_all, hcap⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp_all).1, hcap⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have hd₁ := (Finset.mem_filter.mp hp₁).2
        have hd₂ := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext heq (hd₁.trans hd₂.symm)
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hu_bott, hu_cap⟩
        refine ⟨(u, d), ?_, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu_bott, Finset.mem_univ d⟩, hu_cap⟩,
            rfl⟩
    rw [Finset.sum_congr rfl hfib_cap, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_assoc]
  rw [hPlt, ← hPeq, hsplit, hPall]

/-- Conditional probability $Q(m, n, r)$ that adding the `n`-th person's birthday preserves
validity, conditioned on the first `n - 1` birthdays being valid (`Section 3.5`, line 310). -/
noncomputable def stepSurvivalProb (m n r : ℕ) : ℝ :=
  (configCount m n r : ℝ) / ((m : ℝ) * (configCount m (n - 1) r : ℝ))

theorem stepSurvivalProb_def (m n r : ℕ) :
    stepSurvivalProb m n r =
      (configCount m n r : ℝ) / ((m : ℝ) * (configCount m (n - 1) r : ℝ)) := by
  rfl

/-- **Conditional Probability Factorization** (`Section 3.5`):
$$P(m, n, r) = P(m, n - 1, r) \cdot Q(m, n, r).$$ -/
theorem bbpProb_eq_mul_stepSurvivalProb {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (r : ℕ)
    (hpos : 0 < bbpProb m (n - 1) r) :
    bbpProb m n r = bbpProb m (n - 1) r * stepSurvivalProb m n r := by
  have hc_pos : (0 : ℝ) < (configCount m (n - 1) r : ℝ) := by
    rw [bbpProb_eq_div] at hpos
    have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (n - 1) := by positivity
    exact (div_pos_iff_of_pos_right hpow_pos).mp hpos
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hc_ne : (configCount m (n - 1) r : ℝ) ≠ 0 := hc_pos.ne'
  rw [bbpProb_eq_div, bbpProb_eq_div, stepSurvivalProb]
  have hpow : (m : ℝ) ^ n = (m : ℝ) ^ (n - 1) * (m : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    rw [pow_succ]
  rw [hpow]
  field_simp

/-- Counting formula for $Q(m, n, r)$ (`Section 3.5`, line 332):
$$Q(m, n, r) = 1 - \frac{\binom{n - 1}{r} T(m - 1, n - 1 - r, r)}{T(m, n - 1, r)}.$$ -/
theorem stepSurvivalProb_eq_one_sub_count {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (r : ℕ)
    (hpos : 0 < configCount m (n - 1) r) :
    stepSurvivalProb m n r =
      1 - ((n - 1).choose r : ℝ) * (configCount (m - 1) (n - 1 - r) r : ℝ) /
        (configCount m (n - 1) r : ℝ) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.add_sub_cancel] at hpos ⊢
  have hadd := configCount_succ_people_add hm n' r
  have hreal :
      (configCount m (n' + 1) r : ℝ) +
        (m : ℝ) * (n'.choose r : ℝ) * (configCount (m - 1) (n' - r) r : ℝ) =
        (m : ℝ) * (configCount m n' r : ℝ) := by
    exact_mod_cast hadd
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hc_ne : (configCount m n' r : ℝ) ≠ 0 := by positivity
  rw [stepSurvivalProb]
  simp only [Nat.add_sub_cancel]
  have hsub_eq :
      (configCount m (n' + 1) r : ℝ) =
        (m : ℝ) * (configCount m n' r : ℝ) -
          (m : ℝ) * (n'.choose r : ℝ) * (configCount (m - 1) (n' - r) r : ℝ) := by
    linarith
  rw [hsub_eq]
  field_simp

/-- Relation between $Q(m, n, r)$ and expected full days (`Section 3.5`, lines 328–332). -/
theorem stepSurvivalProb_eq_one_sub_expectedFullDays {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (r : ℕ)
    (hpos : 0 < configCount m (n - 1) r) :
    stepSurvivalProb m n r = 1 - expectedFullDaysGivenValid m n r / (m : ℝ) := by
  rw [stepSurvivalProb_eq_one_sub_count hm hn r hpos, expectedFullDaysGivenValid_eq hm n r]
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hm_ne]

/-- **Probability Formula for $Q(m, n, r)$** (`Section 3.5`):
$$Q(m, n, r) = 1 - \frac{\binom{n - 1}{r} (m - 1)^{n - 1 - r} P(m - 1, n - 1 - r, r)}{
  m^{n - 1} P(m, n - 1, r)}.$$ -/
theorem stepSurvivalProb_eq_one_sub_prob {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (r : ℕ)
    (hpos : 0 < bbpProb m (n - 1) r) :
    stepSurvivalProb m n r =
      1 - ((n - 1).choose r : ℝ) * (((m - 1 : ℕ) : ℝ) ^ (n - 1 - r) *
        bbpProb (m - 1) (n - 1 - r) r) /
          ((m : ℝ) ^ (n - 1) * bbpProb m (n - 1) r) := by
  have hc_pos : 0 < configCount m (n - 1) r := by
    by_contra hle
    have h0 : configCount m (n - 1) r = 0 := by omega
    rw [bbpProb_eq_div, h0, Nat.cast_zero, zero_div] at hpos
    linarith
  rw [stepSurvivalProb_eq_one_sub_count hm hn r hc_pos, pow_mul_bbpProb, pow_mul_bbpProb]

/-- **Direct Probability Recurrence for BBP** (`Section 3.5`):
$$P(m, n, r) = P(m, n - 1, r) - \binom{n - 1}{r} \frac{(m - 1)^{n - 1 - r}}{m^{n - 1}}
  P(m - 1, n - 1 - r, r).$$ -/
theorem bbpProb_direct_recurrence {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (r : ℕ) :
    bbpProb m n r =
      bbpProb m (n - 1) r -
        ((n - 1).choose r : ℝ) * (((m - 1 : ℕ) : ℝ) ^ (n - 1 - r) / (m : ℝ) ^ (n - 1)) *
          bbpProb (m - 1) (n - 1 - r) r := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.add_sub_cancel]
  have hadd := configCount_succ_people_add hm n' r
  have hreal :
      (configCount m (n' + 1) r : ℝ) =
        (m : ℝ) * (configCount m n' r : ℝ) -
          (m : ℝ) * (n'.choose r : ℝ) * (configCount (m - 1) (n' - r) r : ℝ) := by
    have hcast :
        (configCount m (n' + 1) r : ℝ) +
          (m : ℝ) * (n'.choose r : ℝ) * (configCount (m - 1) (n' - r) r : ℝ) =
          (m : ℝ) * (configCount m n' r : ℝ) := by
      exact_mod_cast hadd
    linarith
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hpow_ne : (m : ℝ) ^ n' ≠ 0 := by positivity
  have hterm :
      (n'.choose r : ℝ) * (((m - 1 : ℕ) : ℝ) ^ (n' - r) / (m : ℝ) ^ n') *
          bbpProb (m - 1) (n' - r) r =
        (n'.choose r : ℝ) * (((m - 1 : ℕ) : ℝ) ^ (n' - r) * bbpProb (m - 1) (n' - r) r) /
          (m : ℝ) ^ n' := by
    ring
  rw [hterm, pow_mul_bbpProb, bbpProb_eq_div, bbpProb_eq_div, hreal, pow_succ]
  field_simp

/-- Precomputation / memoization coefficient $\binom{n - 1}{r} (m - 1)^{n - 1 - r} / m^{n - 1}$
in `Section 3.5`. -/
noncomputable def correctionCoeff (m n r : ℕ) : ℝ :=
  ((n - 1).choose r : ℝ) * (((m - 1 : ℕ) : ℝ) ^ (n - 1 - r) / (m : ℝ) ^ (n - 1))

theorem correctionCoeff_def (m n r : ℕ) :
    correctionCoeff m n r =
      ((n - 1).choose r : ℝ) * (((m - 1 : ℕ) : ℝ) ^ (n - 1 - r) / (m : ℝ) ^ (n - 1)) := by
  rfl

private theorem choose_succ_mul_sub (k r : ℕ) (hkr : r ≤ k) :
    (k + 1 - r) * (k + 1).choose r = (k + 1) * k.choose r := by
  have hsub : k + 1 - r = (k - r) + 1 := Nat.succ_sub hkr
  have hpos : 0 < r.factorial * (k - r).factorial :=
    Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (k - r))
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_succ_of_le hkr)
  have h2 := Nat.choose_mul_factorial_mul_factorial hkr
  calc
    (k + 1 - r) * (k + 1).choose r * (r.factorial * (k - r).factorial) =
        (k + 1).choose r * r.factorial * ((k - r + 1) * (k - r).factorial) := by
      rw [hsub]
      ring
    _ = (k + 1).choose r * r.factorial * (k + 1 - r).factorial := by
      rw [← hsub, hsub, Nat.factorial_succ]
    _ = (k + 1).factorial := h1
    _ = (k + 1) * k.factorial := Nat.factorial_succ k
    _ = (k + 1) * (k.choose r * r.factorial * (k - r).factorial) := by rw [← h2]
    _ = (k + 1) * k.choose r * (r.factorial * (k - r).factorial) := by ring

/-- **Memoization Recurrence for the Correction Coefficient** (`Section 3.5`):
$$\binom{n - 1}{r} \frac{(m - 1)^{n - 1 - r}}{m^{n - 1}} =
  \frac{n - 1}{n - 1 - r} \cdot \frac{m - 1}{m} \cdot
  \left[\binom{n - 2}{r} \frac{(m - 1)^{n - 2 - r}}{m^{n - 2}}\right].$$ -/
theorem correctionCoeff_recurrence {m n r : ℕ} (hm : 1 ≤ m) (hn : r + 2 ≤ n) :
    correctionCoeff m n r =
      (((n - 1 : ℕ) : ℝ) / ((n - 1 - r : ℕ) : ℝ)) * (((m - 1 : ℕ) : ℝ) / (m : ℝ)) *
        correctionCoeff m (n - 1) r := by
  set k := n - 2
  have hk_eq1 : n - 1 = k + 1 := by omega
  have hkr : r ≤ k := by omega
  have hsub_succ : k + 1 - r = (k - r) + 1 := Nat.succ_sub hkr
  rw [correctionCoeff, correctionCoeff, hk_eq1, Nat.add_sub_cancel]
  have habs :
      (((k + 1 - r : ℕ) : ℝ)) * ((k + 1).choose r : ℝ) =
        ((k + 1 : ℕ) : ℝ) * (k.choose r : ℝ) := by
    exact_mod_cast choose_succ_mul_sub k r hkr
  have hdenom_pos : (0 : ℝ) < ((k + 1 - r : ℕ) : ℝ) := by
    rw [hsub_succ]
    positivity
  have hdenom_ne : ((k + 1 - r : ℕ) : ℝ) ≠ 0 := hdenom_pos.ne'
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hchoose_div :
      ((k + 1).choose r : ℝ) =
        (((k + 1 : ℕ) : ℝ) / ((k + 1 - r : ℕ) : ℝ)) * (k.choose r : ℝ) := by
    rw [div_mul_eq_mul_div, eq_div_iff hdenom_ne, mul_comm]
    exact habs
  rw [hchoose_div, hsub_succ, pow_succ ((m - 1 : ℕ) : ℝ), pow_succ (m : ℝ)]
  field_simp

end Papers.arxiv_2512_00101

end
