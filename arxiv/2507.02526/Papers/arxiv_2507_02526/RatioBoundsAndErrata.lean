module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "New
   orientable sequences", arXiv:2507.02526, https://arxiv.org/abs/2507.02526, DOI:
   https://doi.org/10.1007/s00236-026-00528-z. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02526.OptimalityAndTables
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 7 Period-Ratio Lower Bounds and Discrepancy Witnesses

Period-ratio lower bounds of Section 7 relative to the maximum orientable sequence period and to
Theorem 2.22 (`osPeriodBound`), together with compiling counterexamples for statement and tabular
discrepancies in the compiled manuscript (`arXiv:2507.02526v1`, Chris J. Mitchell and Peter R.
Wild, *New orientable sequences*, Lean with standard axioms):

1. **Strict upper bounds on orientable sequence periods**:
   `two_mul_period_lt_pow` (`2 * m < k ^ n` for any `IsOrientableSequence k n m S`) and
   `two_mul_osPeriodBound_lt_pow` (`2 * osPeriodBound k n < k ^ n`).
2. **Fiber upper bounds on `pseudoweightCount`**:
   `pseudoweightCount_le_pow_of_odd` ($r_{k, n, s} \le k^{n - 1}$ for odd $k$) and
   `pseudoweightCount_le_two_mul_pow` ($r_{k, n, s} \le 2 k^{n - 1}$ for general $k \ge 2$).
3. **Section 7 ratio bounds (`(k - 1)/k` odd, `(k - 2)/k` even)**:
   `diffRange_period_ratio_gt_of_isOrientableSequence`, `diffRange_period_ratio_gt_osPeriodBound`,
   `pseudoweight_period_ratio_gt_of_isOrientableSequence`, and
   `pseudoweight_period_ratio_gt_osPeriodBound`.
4. **Discrepancy verification witnesses**:
   `not_isOrientableSequence_example514_five_three` (Example 5.14) and
   `not_exists_isOrientableSequence_three_five_999` (Table 6, row $n = 5$, column $k = 3$).

## Main declarations

- `two_mul_period_lt_pow`, `two_mul_osPeriodBound_lt_pow`
- `pseudoweightCount_le_pow_of_odd`, `pseudoweightCount_le_two_mul_pow`
- `diffRange_period_ratio_gt_of_isOrientableSequence`, `diffRange_period_ratio_gt_osPeriodBound`,
  `pseudoweight_period_ratio_gt_of_isOrientableSequence`,
  `pseudoweight_period_ratio_gt_osPeriodBound`
- `not_isOrientableSequence_example514_five_three`,
  `not_exists_isOrientableSequence_three_five_999`

## Source correspondence

Formalizes Section 7 (`section:conclusions`, lines 1543–1556), together with compiling discrepancy
witnesses for Section 5.4 Example 5.14 (line 1414) and Table 6 (line 1472), of
`arXiv:2507.02526` (`Orientable_tuple_construction_250703_w_bbl.tex`,
`arXiv:2507.02526v1`).

## Formalization notes

See `Papers/arxiv_2507_02526/README.md` (`## Formalization Notes`) for Example 5.14
(`line 1414`) and Table 6 (`line 1472`).
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2507_02526

/-! ### 1. Strict Subexponential Period Bounds and `pseudoweightCount` Fiber Bounds -/

section PeriodAndCountBounds

/-- Every `k`-ary orientable sequence of order `n` has doubled period strictly less than `k ^ n`. -/
theorem two_mul_period_lt_pow {k n m : ℕ} {S : ℤ → ZMod k} (hS : IsOrientableSequence k n m S) :
    2 * m < k ^ n := by
  have : NeZero k := hS.isWindowSequence.neZero_k
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have h1 : 1 ≤ k ^ n := Nat.one_le_pow n k hk_pos
  have h2 : 1 ≤ k ^ ((n + 1) / 2) := Nat.one_le_pow ((n + 1) / 2) k hk_pos
  have hbal := two_mul_add_card_excludedEdges hS
  omega

/-- For all `2 ≤ k` and `2 ≤ n`, the orientable period upper bound satisfies
`2 * osPeriodBound k n < k ^ n`. -/
theorem two_mul_osPeriodBound_lt_pow {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    2 * osPeriodBound k n < k ^ n := by
  rw [two_mul_osPeriodBound hk hn]
  zify
  rw [intCast_osPeriodBoundNum hk hn]
  have hk2 : (4 : ℤ) ≤ (k : ℤ) ^ 2 := by nlinarith
  split_ifs with h2 hok2 h3 hok3 h4 hok4 hon hokn hoke
  · subst h2; nlinarith
  · subst h2; nlinarith
  · subst h3; nlinarith
  · subst h3; nlinarith
  · subst h4; nlinarith
  · subst h4; nlinarith
  · have hn5 : 5 ≤ n := by omega
    have hpow2 : (k : ℤ) ^ 2 ≤ (k : ℤ) ^ ((n - 1) / 2) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ (n - 1) / 2)
    have hpow3 : (k : ℤ) ^ 3 ≤ (k : ℤ) ^ ((n + 1) / 2) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ (n + 1) / 2)
    nlinarith
  · have hn5 : 5 ≤ n := by omega
    have hpow3 : (k : ℤ) ^ 3 ≤ (k : ℤ) ^ ((n + 1) / 2) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ (n + 1) / 2)
    nlinarith
  · have hn5 : 5 ≤ n := by omega
    obtain ⟨r, rfl⟩ := Nat.not_odd_iff_even.mp hon
    have hr3 : 3 ≤ (r + r) / 2 := by omega
    have hpow3 : (k : ℤ) ^ 3 ≤ (k : ℤ) ^ ((r + r) / 2) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) hr3
    nlinarith
  · have hn5 : 5 ≤ n := by omega
    obtain ⟨r, rfl⟩ := Nat.not_odd_iff_even.mp hon
    have hr3 : 3 ≤ (r + r) / 2 := by omega
    have hpow3 : (k : ℤ) ^ 3 ≤ (k : ℤ) ^ ((r + r) / 2) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) hr3
    nlinarith

private lemma pseudoweightCount_le_mul_pow_of_fiber {k n B : ℕ} [NeZero k] (hn : 1 ≤ n)
    (hB : ∀ t : ℚ, #{x : ZMod k | symbolPseudoweight k x = t} ≤ B) (s : ℚ) :
    pseudoweightCount k n s ≤ B * k ^ (n - 1) := by
  classical
  rw [pseudoweightCount_eq_card_filter]
  let F := univ.filter fun u : Fin n → ZMod k ↦ pseudoweight k u = s
  have hfib := Finset.card_eq_sum_card_fiberwise (f := wordPrefix (α := ZMod k) (n := n))
    (s := F) (t := (univ : Finset (Fin (n - 1) → ZMod k))) fun _ _ ↦ mem_univ _
  rw [hfib]
  calc ∑ v : Fin (n - 1) → ZMod k, #{u ∈ F | wordPrefix u = v}
      ≤ ∑ _ : Fin (n - 1) → ZMod k, B := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have hinj : #{u ∈ F | wordPrefix u = v} ≤
            #{x : ZMod k | symbolPseudoweight k x = s - pseudoweight k v} := by
          refine Finset.card_le_card_of_injOn (fun u ↦ u ⟨n - 1, by omega⟩)
            (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_)
          · simp only [Finset.mem_coe, F, mem_filter, mem_univ, true_and] at hu ⊢
            have hsnoc := snocWord_wordPrefix_last hn u
            rw [hu.2] at hsnoc
            have hpw := congrArg (pseudoweight k) hsnoc
            rw [pseudoweight_snocWord hn] at hpw
            linarith [hu.1]
          · simp only [Finset.mem_coe, F, mem_filter, mem_univ, true_and] at hu₁ hu₂
            have h1 := snocWord_wordPrefix_last hn u₁
            have h2 := snocWord_wordPrefix_last hn u₂
            rw [hu₁.2] at h1
            rw [hu₂.2] at h2
            dsimp only at heq
            rw [← h1, ← h2, heq]
        exact hinj.trans (hB (s - pseudoweight k v))
    _ = B * k ^ (n - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
          smul_eq_mul, mul_comm]

/-- For `2 ≤ k`, `1 ≤ n`, and odd `k`, `pseudoweightCount k n s ≤ k ^ (n - 1)` for every `s`. -/
theorem pseudoweightCount_le_pow_of_odd {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (hok : Odd k)
    (s : ℚ) :
    pseudoweightCount k n s ≤ k ^ (n - 1) := by
  have : NeZero k := ⟨by omega⟩
  have h1 := pseudoweightCount_le_mul_pow_of_fiber (k := k) (B := 1) hn (fun t ↦ by
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [mem_filter, mem_univ, true_and] at hx hy
    exact symbolPseudoweight_injective_of_odd hk hok (hx.trans hy.symm)) s
  simpa using h1

/-- For `2 ≤ k` and `1 ≤ n`, `pseudoweightCount k n s ≤ 2 * k ^ (n - 1)` for every `s`. -/
theorem pseudoweightCount_le_two_mul_pow {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (s : ℚ) :
    pseudoweightCount k n s ≤ 2 * k ^ (n - 1) := by
  have : NeZero k := ⟨by omega⟩
  refine pseudoweightCount_le_mul_pow_of_fiber (k := k) (B := 2) hn (fun t ↦ ?_) s
  classical
  let A := univ.filter fun x : ZMod k ↦ symbolPseudoweight k x = t
  change #A ≤ 2
  have hne0 : #(A.erase 0) ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [A, mem_erase, mem_filter, mem_univ, true_and] at hx hy
    have hxy : (x.val : ℚ) = (y.val : ℚ) := by
      rw [← symbolPseudoweight_of_ne_zero hx.1, ← symbolPseudoweight_of_ne_zero hy.1, hx.2, hy.2]
    exact ZMod.val_injective k (by exact_mod_cast hxy)
  by_cases h0 : (0 : ZMod k) ∈ A
  · have hadd := Finset.card_erase_add_one h0
    omega
  · rw [Finset.erase_eq_of_notMem h0] at hne0
    omega

end PeriodAndCountBounds

/-! ### 2. Section 7 Period-Ratio Lower Bounds -/

section RatioBounds

private lemma diffRange_period_ratio_gt_aux {k n m' c : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n)
    (hc : c < k) (hhalf : 2 * ((k - 1) / 2) = k - c) (hm' : 2 * m' < k ^ n) :
    ((k : ℚ) - c) / k * m' < (k ^ (n - 1) * ((k - 1) / 2) : ℕ) := by
  have hpow_lt : (2 : ℚ) * m' < (k : ℚ) ^ n := by exact_mod_cast hm'
  have hk_pos : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk_ne : (k : ℚ) ≠ 0 := hk_pos.ne'
  have hpow_split : (k : ℚ) ^ (n - 1) * (k : ℚ) = (k : ℚ) ^ n := by
    have : n - 1 + 1 = n := by omega
    conv_rhs => rw [← this, pow_succ]
  have hnat : 2 * (k ^ (n - 1) * ((k - 1) / 2)) = k ^ (n - 1) * (k - c) := by
    calc 2 * (k ^ (n - 1) * ((k - 1) / 2))
        = k ^ (n - 1) * (2 * ((k - 1) / 2)) := by ring
      _ = k ^ (n - 1) * (k - c) := by rw [hhalf]
  have hck : c ≤ k := hc.le
  have hq : (2 : ℚ) * (k ^ (n - 1) * ((k - 1) / 2) : ℕ) = (k : ℚ) ^ (n - 1) * ((k : ℚ) - c) := by
    have hcast : ((2 * (k ^ (n - 1) * ((k - 1) / 2)) : ℕ) : ℚ) =
        ((k ^ (n - 1) * (k - c) : ℕ) : ℚ) := by exact_mod_cast hnat
    push_cast [hck] at hcast ⊢
    exact hcast
  have h2m : (2 : ℚ) * (k ^ (n - 1) * ((k - 1) / 2) : ℕ) =
      ((k : ℚ) - c) / k * (k : ℚ) ^ n := by
    rw [hq, ← hpow_split]
    calc (k : ℚ) ^ (n - 1) * ((k : ℚ) - c)
        = ((k : ℚ) - c) * (k : ℚ) ^ (n - 1) * ((k : ℚ) / k) := by
          rw [div_self hk_ne, mul_one, mul_comm]
      _ = ((k : ℚ) - c) / k * ((k : ℚ) ^ (n - 1) * k) := by ring
  have hcoeff : 0 < ((k : ℚ) - c) / k := by
    have hcq : (c : ℚ) < k := by exact_mod_cast hc
    exact div_pos (by linarith) hk_pos
  nlinarith

private lemma diffRange_period_ratio_gt_of_two_mul_lt {k n m' : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n)
    (hm' : 2 * m' < k ^ n) :
    let m : ℕ := k ^ (n - 1) * ((k - 1) / 2)
    (Odd k → ((k : ℚ) - 1) / k * m' < m) ∧
      (Even k → ((k : ℚ) - 2) / k * m' < m) := by
  refine ⟨fun hok ↦ ?_, fun hek ↦ ?_⟩
  · have hhalf : 2 * ((k - 1) / 2) = k - 1 := by obtain ⟨q, rfl⟩ := hok; omega
    simpa using diffRange_period_ratio_gt_aux hk hn (by omega : 1 < k) hhalf hm'
  · have hhalf : 2 * ((k - 1) / 2) = k - 2 := by obtain ⟨q, rfl⟩ := hek; omega
    simpa using diffRange_period_ratio_gt_aux hk hn (by omega : 2 < k) hhalf hm'

/-- Period-ratio lower bound for the endpoint-difference construction (`diffRangeSubgraph`,
`oddDiffSubgraph`, `windowSumDiffSubgraph`): for `3 ≤ k` and `2 ≤ n`, the constructed period
`m = k ^ (n - 1) * ((k - 1) / 2)` strictly exceeds `(k - 1) / k` (odd `k`) or `(k - 2) / k`
(even `k`) times the period `m'` of any `IsOrientableSequence k n m' S'`. -/
theorem diffRange_period_ratio_gt_of_isOrientableSequence {k n m' : ℕ} {S' : ℤ → ZMod k}
    (hk : 3 ≤ k) (hn : 2 ≤ n) (hS' : IsOrientableSequence k n m' S') :
    let m : ℕ := k ^ (n - 1) * ((k - 1) / 2)
    (Odd k → ((k : ℚ) - 1) / k * m' < m) ∧
      (Even k → ((k : ℚ) - 2) / k * m' < m) :=
  diffRange_period_ratio_gt_of_two_mul_lt hk hn (two_mul_period_lt_pow hS')

/-- Period-ratio lower bound against `osPeriodBound k n` for the endpoint-difference
construction (`3 ≤ k`, `2 ≤ n`). -/
theorem diffRange_period_ratio_gt_osPeriodBound {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) :
    let m : ℕ := k ^ (n - 1) * ((k - 1) / 2)
    (Odd k → ((k : ℚ) - 1) / k * osPeriodBound k n < m) ∧
      (Even k → ((k : ℚ) - 2) / k * osPeriodBound k n < m) :=
  diffRange_period_ratio_gt_of_two_mul_lt hk hn (two_mul_osPeriodBound_lt_pow (by omega) hn)

private lemma pseudoweight_period_ratio_gt_of_two_mul_lt {k n m' : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n)
    (hm' : 2 * m' < k ^ (n + 1)) :
    let m : ℕ := k * ((k ^ n - pseudoweightCount k n ((n : ℚ) * k / 2)) / 2)
    (Odd k → ((k : ℚ) - 1) / k * m' < m) ∧
      (Even k → ((k : ℚ) - 2) / k * m' < m) := by
  have : NeZero k := ⟨by omega⟩
  have hpow_lt : (2 : ℚ) * m' < (k : ℚ) ^ (n + 1) := by exact_mod_cast hm'
  have hk_pos : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk_ne : (k : ℚ) ≠ 0 := hk_pos.ne'
  let r := pseudoweightCount k n ((n : ℚ) * k / 2)
  have harc := two_mul_arcCount_pseudoweightSubgraph (by omega : 2 ≤ k) hn
  have hsub : 2 * ((k ^ n - r) / 2) = k ^ n - r := by
    change 2 * (pseudoweightSubgraph k n).arcCount + r = k ^ n at harc
    omega
  have hnat : 2 * (k * ((k ^ n - r) / 2)) + k * r = k ^ (n + 1) := by
    calc 2 * (k * ((k ^ n - r) / 2)) + k * r
        = k * (2 * ((k ^ n - r) / 2)) + k * r := by ring
      _ = k * (k ^ n - r) + k * r := by rw [hsub]
      _ = k * (k ^ n - r + r) := by ring
      _ = k * k ^ n := by
        rw [Nat.sub_add_cancel (by
          change 2 * (pseudoweightSubgraph k n).arcCount + r = k ^ n at harc; omega)]
      _ = k ^ (n + 1) := by rw [pow_succ']
  have h2m_rat : (2 : ℚ) * (k * ((k ^ n - r) / 2) : ℕ) = (k : ℚ) ^ (n + 1) - k * r := by
    have hq' : ((2 * (k * ((k ^ n - r) / 2)) + k * r : ℕ) : ℚ) = ((k ^ (n + 1) : ℕ) : ℚ) := by
      rw [hnat]
    push_cast at hq' ⊢
    linarith
  have hpow_split : (k : ℚ) * (k : ℚ) ^ (n - 1) = (k : ℚ) ^ n := by
    have : n - 1 + 1 = n := by omega
    conv_rhs => rw [← this, pow_succ']
  have hpow_succ : (k : ℚ) ^ (n + 1) = (k : ℚ) * (k : ℚ) ^ n := pow_succ' _ _
  have hratio : ∀ c : ℚ, c < k → (k : ℚ) * r ≤ c * (k : ℚ) ^ n →
      ((k : ℚ) - c) / k * m' < (k * ((k ^ n - r) / 2) : ℕ) := by
    intro c hc_lt hkr_rat
    have hge : ((k : ℚ) - c) / k * (k : ℚ) ^ (n + 1) ≤ (2 : ℚ) * (k * ((k ^ n - r) / 2) : ℕ) := by
      rw [h2m_rat, hpow_succ]
      have hsimp : ((k : ℚ) - c) / k * ((k : ℚ) * (k : ℚ) ^ n) =
          (k : ℚ) * (k : ℚ) ^ n - c * (k : ℚ) ^ n := by
        calc ((k : ℚ) - c) / k * ((k : ℚ) * (k : ℚ) ^ n)
            = ((k : ℚ) - c) * (k : ℚ) ^ n * ((k : ℚ) / k) := by ring
          _ = (k : ℚ) * (k : ℚ) ^ n - c * (k : ℚ) ^ n := by rw [div_self hk_ne]; ring
      linarith
    have hcoeff : 0 < ((k : ℚ) - c) / k := div_pos (by linarith) hk_pos
    nlinarith
  refine ⟨fun hok ↦ hratio 1 (by exact_mod_cast (by omega : 1 < k)) ?_,
      fun hek ↦ hratio 2 (by exact_mod_cast (by omega : 2 < k)) ?_⟩
  · have hr_le : (r : ℚ) ≤ (k : ℚ) ^ (n - 1) := by
      exact_mod_cast pseudoweightCount_le_pow_of_odd (by omega) (by omega) hok _
    nlinarith
  · have hr_le : (r : ℚ) ≤ 2 * (k : ℚ) ^ (n - 1) := by
      exact_mod_cast pseudoweightCount_le_two_mul_pow (by omega) (by omega) _
    nlinarith

/-- Period-ratio lower bound for the Lempel-pseudoweight construction: for `3 ≤ k` and `2 ≤ n`,
the constructed order-`(n + 1)` period `m = k * ((k ^ n - r_{k, n, nk/2}) / 2)` strictly exceeds
`(k - 1) / k` (odd `k`) or `(k - 2) / k` (even `k`) times the period `m'` of any
`IsOrientableSequence k (n + 1) m' S'`. -/
theorem pseudoweight_period_ratio_gt_of_isOrientableSequence {k n m' : ℕ} {S' : ℤ → ZMod k}
    (hk : 3 ≤ k) (hn : 2 ≤ n) (hS' : IsOrientableSequence k (n + 1) m' S') :
    let m : ℕ := k * ((k ^ n - pseudoweightCount k n ((n : ℚ) * k / 2)) / 2)
    (Odd k → ((k : ℚ) - 1) / k * m' < m) ∧
      (Even k → ((k : ℚ) - 2) / k * m' < m) :=
  pseudoweight_period_ratio_gt_of_two_mul_lt hk hn (two_mul_period_lt_pow hS')

/-- Period-ratio lower bound against `osPeriodBound k (n + 1)` for the Lempel-pseudoweight
construction (`3 ≤ k`, `2 ≤ n`). -/
theorem pseudoweight_period_ratio_gt_osPeriodBound {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) :
    let m : ℕ := k * ((k ^ n - pseudoweightCount k n ((n : ℚ) * k / 2)) / 2)
    (Odd k → ((k : ℚ) - 1) / k * osPeriodBound k (n + 1) < m) ∧
      (Even k → ((k : ℚ) - 2) / k * osPeriodBound k (n + 1) < m) :=
  pseudoweight_period_ratio_gt_of_two_mul_lt hk hn
    (two_mul_osPeriodBound_lt_pow (by omega) (by omega))

end RatioBounds

/-! ### 3. Compiling Discrepancy Verification Witnesses -/

section ErrataWitnesses

/-- The period-`30` sequence of `example514Period` (embedded into `ZMod 5`) is not an `OS_5(3)`
because its order-`3` window `[0, 1, 2]` repeats at indices `0` and `3`, whereas `example514Seq` is
a genuine `OS_3(4)` (`isOrientableSequence_example514Seq`). -/
theorem not_isOrientableSequence_example514_five_three :
    ¬ IsOrientableSequence 5 3 30
      (fun i ↦ ((example514Period.getD (i % 30).natAbs 0).val : ZMod 5)) := by
  intro hS
  have h03 : seqWindow 3 (fun i ↦ ((example514Period.getD (i % 30).natAbs 0).val : ZMod 5)) 0 =
      seqWindow 3 (fun i ↦ ((example514Period.getD (i % 30).natAbs 0).val : ZMod 5)) 3 := by
    ext j; fin_cases j <;> decide
  have hmod := hS.isWindowSequence.modEq_of_seqWindow_eq h03
  revert hmod
  decide

/-- For `k = 3` and `n = 5`, `osPeriodBound 3 5 = 99` (`≠ 999`), and no `3`-ary orientable
sequence of order `5` and period `999` exists. -/
theorem not_exists_isOrientableSequence_three_five_999 :
    osPeriodBound 3 5 = 99 ∧ osPeriodBound 3 5 ≠ 999 ∧
      ¬ ∃ S : ℤ → ZMod 3, IsOrientableSequence 3 5 999 S := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨S, hS⟩
  have hle := hS.period_le_osPeriodBound
  have h99 : osPeriodBound 3 5 = 99 := by decide
  omega

end ErrataWitnesses

end Papers.arxiv_2507_02526
