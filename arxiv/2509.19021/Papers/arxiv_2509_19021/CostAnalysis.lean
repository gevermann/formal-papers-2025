module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atharv Pandey, Lakshmanan Kuppusamy,
   "Optimization of Base-n Radix Sort for Skewed Datasets", arXiv:2509.19021v1,
   https://arxiv.org/abs/2509.19021v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2509_19021.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2509_19021.Complexity
import Papers.arxiv_2509_19021.Correctness

/-!
# Operational Cost Model, Break-Even Threshold, and Performance Prediction

Formalizes Section 5 (*Analysis of the Optimization*, `main.tex:564-627`) and Section 6.1
(*Theoretical Analysis and Performance Prediction*, `main.tex:824-850`) of Pandey and Kuppusamy
(`arXiv:2509.19021v1`), and connects the simplified Section 5 cost model directly to the exact
element-pass count of the executable `slprSortTimeM` implementation:

- `stage1Cost`, `stage2Cost`, `stage3Cost`, `slprModelCost`, `bnrsModelCost`: the three-stage
  operational cost model (`main.tex:576-611`).
- `slprModelCost_eq`: algebraic simplification `T_SLPR = 2n + 2(R - 2)(1 - p)n`
  (`main.tex:604-610`).
- `slprModelCost_lt_bnrsModelCost_iff`: break-even theorem `T_SLPR < T_BNRS ↔ p > 1/2` for `n > 0`
  and `R > 2` (`main.tex:612-622`).
- `slprSortTimeM_time_eq`: exact closed-form operational pass count of Algorithm 1 (`SLPR-Sort`),
  `(slprSortTimeM key xs).time = 2 * n + 2 * ∑ j ∈ Finset.range (R - 2), activeCount key n (j+1) xs`
  for `n ≥ 2` and `R ≥ 2`.
- `slprSortTimeM_time_le_model`, `slprSortTimeM_time_lt_bnrsTimeM_of_skew`, and
  `slprSortTimeM_time_lt_model_of_cascade`: proves that `slprModelCost` is a sound upper bound on
  Algorithm 1's actual pass count, that `p > 1/2` guarantees strictly fewer passes than BNRS, and
  that further partitioning in rounds `3 .. R - 1` yields strictly better cost than the conservative
  model (Section 5.2, `main.tex:624-627`).
- Non-degenerate joint witnesses on skewed, cascading, and non-skewed inputs (including the paper's
  Section 4.1 and Appendix inputs).
- Section 6.1 theoretical prediction at `n = 10^6`, `k = 9 * 10^18`, `R = 4`, `p = 0.99`
  (`main.tex:827-850`).
-/

public section

namespace Papers.arxiv_2509_19021

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM

section CostModel

/-- Stage 1 operational cost (Round 1 full sort, `main.tex:576-580`). -/
@[expose] def stage1Cost (n : ℝ) : ℝ :=
  n

/-- Stage 2 operational cost (Rounds `2` to `R - 1`: Round 2 partition + sort, plus `R - 3`
conservative iterations of partition + sort on `(1 - p) n` active elements, `main.tex:582-594`). -/
@[expose] def stage2Cost (n R p : ℝ) : ℝ :=
  (n + (1 - p) * n) + (R - 3) * (2 * (1 - p) * n)

/-- Stage 3 operational cost (Round `R` final sort on `(1 - p) n` active elements,
`main.tex:595-599`). -/
@[expose] def stage3Cost (n p : ℝ) : ℝ :=
  (1 - p) * n

/-- Total conservative SLPR operational cost `T_SLPR` (`main.tex:602-606`). -/
@[expose] def slprModelCost (n R p : ℝ) : ℝ :=
  stage1Cost n + stage2Cost n R p + stage3Cost n p

/-- Baseline BNRS operational cost `T_BNRS = R · n` (`main.tex:611`). -/
@[expose] def bnrsModelCost (n R : ℝ) : ℝ :=
  R * n

/-- Exact algebraic simplification of the three-stage SLPR cost model (`main.tex:604-610`):
`T_SLPR = 2n + 2(R - 2)(1 - p)n`. -/
theorem slprModelCost_eq (n R p : ℝ) :
    slprModelCost n R p = 2 * n + 2 * (R - 2) * (1 - p) * n := by
  simp only [slprModelCost, stage1Cost, stage2Cost, stage3Cost]
  ring

/-- Section 5 Break-Even Theorem (`main.tex:612-622`): for `n > 0` and `R > 2`, SLPR has strictly
lower modeled operational cost than BNRS if and only if `p > 1 / 2`. -/
theorem slprModelCost_lt_bnrsModelCost_iff {n R p : ℝ} (hn : 0 < n) (hR : 2 < R) :
    slprModelCost n R p < bnrsModelCost n R ↔ (1 : ℝ) / 2 < p := by
  rw [slprModelCost_eq, bnrsModelCost]
  have hdiff :
      R * n - (2 * n + 2 * (R - 2) * (1 - p) * n) = (R - 2) * n * (2 * p - 1) := by
    ring
  have hpos : 0 < (R - 2) * n := mul_pos (by linarith) hn
  constructor
  · intro hlt
    have hmul : 0 < (R - 2) * n * (2 * p - 1) := by linarith
    have h2p : 0 < 2 * p - 1 := pos_of_mul_pos_right hmul hpos.le
    linarith
  · intro hp
    have hmul : 0 < (R - 2) * n * (2 * p - 1) := mul_pos hpos (by linarith)
    linarith

/-- Non-strict break-even characterization: for `n > 0` and `R > 2`,
`T_SLPR ≤ T_BNRS ↔ 1 / 2 ≤ p`. -/
theorem slprModelCost_le_bnrsModelCost_iff {n R p : ℝ} (hn : 0 < n) (hR : 2 < R) :
    slprModelCost n R p ≤ bnrsModelCost n R ↔ (1 : ℝ) / 2 ≤ p := by
  rw [slprModelCost_eq, bnrsModelCost]
  have hdiff :
      R * n - (2 * n + 2 * (R - 2) * (1 - p) * n) = (R - 2) * n * (2 * p - 1) := by
    ring
  have hpos : 0 < (R - 2) * n := mul_pos (by linarith) hn
  constructor
  · intro hle
    have hmul : 0 ≤ (R - 2) * n * (2 * p - 1) := by linarith
    have h2p : 0 ≤ 2 * p - 1 := nonneg_of_mul_nonneg_right hmul hpos
    linarith
  · intro hp
    have hmul : 0 ≤ (R - 2) * n * (2 * p - 1) := mul_nonneg hpos.le (by linarith)
    linarith

/-- Exact break-even equality: for `n > 0` and `R > 2`, `T_SLPR = T_BNRS ↔ p = 1 / 2`. -/
theorem slprModelCost_eq_bnrsModelCost_iff {n R p : ℝ} (hn : 0 < n) (hR : 2 < R) :
    slprModelCost n R p = bnrsModelCost n R ↔ p = (1 : ℝ) / 2 := by
  rw [slprModelCost_eq, bnrsModelCost]
  have hdiff :
      R * n - (2 * n + 2 * (R - 2) * (1 - p) * n) = (R - 2) * n * (2 * p - 1) := by
    ring
  have hne : (R - 2) * n ≠ 0 := (mul_pos (by linarith) hn).ne'
  constructor
  · intro heq
    have hmul : (R - 2) * n * (2 * p - 1) = 0 := by linarith
    have h2p : 2 * p - 1 = 0 := (mul_eq_zero.mp hmul).resolve_left hne
    linarith
  · intro hp
    have hmul : (R - 2) * n * (2 * p - 1) = 0 := by rw [hp]; ring
    linarith

/-- Boundary case `R = 2`: both SLPR and BNRS incur cost `2n` regardless of `p`. -/
theorem slprModelCost_eq_bnrsModelCost_of_two_rounds (n p : ℝ) :
    slprModelCost n 2 p = bnrsModelCost n 2 := by
  rw [slprModelCost_eq, bnrsModelCost]
  ring

end CostModel

section ExactAlgorithmicCost

variable {α : Type*}

/-- Proportion `p` of elements partitioned into the sorted region during Round 2
(`key a < xs.length`, Section 5, `main.tex:574`). -/
noncomputable def partitionedFraction (key : α → ℕ) (xs : List α) : ℝ :=
  (smallCount key xs : ℝ) / (xs.length : ℝ)

/-- Expressing the Round-2 active count `(1 - p) · n` in terms of `activeCount`. -/
theorem one_sub_partitionedFraction_mul_length (key : α → ℕ) {xs : List α} (hlen : 0 < xs.length) :
    (1 - partitionedFraction key xs) * (xs.length : ℝ) =
      (activeCount key xs.length 1 xs : ℝ) := by
  have hne : (xs.length : ℝ) ≠ 0 := by exact_mod_cast (by omega : xs.length ≠ 0)
  have hsum : (smallCount key xs : ℝ) + (activeCount key xs.length 1 xs : ℝ) = (xs.length : ℝ) := by
    exact_mod_cast smallCount_add_activeCount_one key xs
  rw [partitionedFraction]
  field_simp [hne]
  linarith

private theorem filter_active_length_of_perm (key : α → ℕ) (base s : ℕ) {xs ys : List α}
    (hperm : xs.Perm ys) :
    (xs.filter (fun a => decide (base ^ s ≤ key a))).length =
      (ys.filter (fun a => decide (base ^ s ≤ key a))).length :=
  (hperm.filter _).length_eq

private theorem slprLoop_time_add_active_length (key : α → ℕ) {base : ℕ} (hbase : 1 ≤ base)
    (orig : List α) :
    ∀ (count r : ℕ) (_hr : 2 ≤ r) (sorted active : List α),
      (∀ s, r - 1 ≤ s →
        (active.filter (fun a => decide (base ^ s ≤ key a))).length =
          activeCount key base s orig) →
      (slprLoop key base r count sorted active).time +
          ⟪slprLoop key base r count sorted active⟫.2.length =
        active.length +
          2 * ∑ j ∈ Finset.range count, activeCount key base (r - 1 + j) orig := by
  intro count
  induction count with
  | zero =>
    intro r _ sorted active _
    simp
  | succ count ih =>
    intro r hr sorted active hact
    set div := base ^ (r - 1)
    have hbase_pos : 0 < base := by omega
    have hdiv_pos : 0 < div := Nat.pow_pos hbase_pos
    set p : α → Bool := fun a => decide (key a / div = 0)
    set newlySorted := active.filter p
    set stillActive := active.filter (fun a => !p a)
    set sortedActive := countingSortByDigit key div base stillActive
    set sorted' := sorted ++ newlySorted
    have hnotp : (fun a => !p a) = (fun a => decide (base ^ (r - 1) ≤ key a)) := by
      funext a
      simp only [p, div]
      by_cases h : base ^ (r - 1) ≤ key a
      · have hne : key a / base ^ (r - 1) ≠ 0 := by
          intro hz
          have hlt := (Nat.div_eq_zero_iff_lt hdiv_pos).mp hz
          omega
        simp [h, hne]
      · have hlt : key a < base ^ (r - 1) := by omega
        have hz : key a / base ^ (r - 1) = 0 := (Nat.div_eq_zero_iff_lt hdiv_pos).mpr hlt
        simp [h, hz]
    have hstill_len : stillActive.length = activeCount key base (r - 1) orig := by
      simpa [stillActive, hnotp] using hact (r - 1) le_rfl
    have hperm_sact : sortedActive.Perm stillActive :=
      countingSortByDigit_perm key div hbase_pos stillActive
    have hsact_len : sortedActive.length = activeCount key base (r - 1) orig :=
      hperm_sact.length_eq.trans hstill_len
    have hpart_eq : active.partition p = (newlySorted, stillActive) := by
      simp [Function.comp_def, newlySorted, stillActive]
    have hstep_time :
        (slprLoop key base r (count + 1) sorted active).time =
          active.length + stillActive.length +
            (if sortedActive.isEmpty = true then pure (sorted', [])
             else slprLoop key base (r + 1) count sorted' sortedActive).time := by
      simp only [slprLoop_succ, time_bind, time_stablePartitionTimeM, ret_stablePartitionTimeM,
        time_countingSortByDigitTimeM, ret_countingSortByDigitTimeM, hpart_eq, sorted',
        sortedActive, newlySorted, stillActive, p, div]
      rw [Nat.add_assoc]
      rfl
    have hstep_ret :
        ⟪slprLoop key base r (count + 1) sorted active⟫ =
          (if sortedActive.isEmpty = true then pure (sorted', [])
           else slprLoop key base (r + 1) count sorted' sortedActive).ret := by
      simp only [slprLoop_succ, ret_bind, ret_stablePartitionTimeM, ret_countingSortByDigitTimeM,
        hpart_eq, sorted', sortedActive, newlySorted, stillActive, p, div]
      rfl
    have hsum_split :
        ∑ j ∈ Finset.range (count + 1), activeCount key base (r - 1 + j) orig =
          activeCount key base (r - 1) orig +
            ∑ j ∈ Finset.range count, activeCount key base (r + j) orig := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hidx : ∀ j, r - 1 + (j + 1) = r + j := fun j => by omega
      simp only [hidx]
      omega
    rw [hstep_time, hstep_ret]
    by_cases hempty : sortedActive.isEmpty = true
    · simp only [hempty, ite_true, time_pure, ret_pure, List.length_nil]
      have hsa_nil : sortedActive = [] := List.isEmpty_iff.mp hempty
      have ha0 : activeCount key base (r - 1) orig = 0 := by
        simpa [hsa_nil] using hsact_len.symm
      have hzero_all :
          ∀ j ∈ Finset.range (count + 1), activeCount key base (r - 1 + j) orig = 0 := by
        intro j _
        have hle := activeCount_antitone key hbase orig (Nat.le_add_right (r - 1) j)
        omega
      have hsum0 : ∑ j ∈ Finset.range (count + 1), activeCount key base (r - 1 + j) orig = 0 :=
        Finset.sum_eq_zero hzero_all
      rw [hstill_len, ha0, hsum0]
      omega
    · simp only [hempty, Bool.false_eq_true, ite_false]
      have hact' : ∀ s, r + 1 - 1 ≤ s →
          (sortedActive.filter (fun a => decide (base ^ s ≤ key a))).length =
            activeCount key base s orig := by
        intro s hs
        rw [filter_active_length_of_perm key base s hperm_sact]
        have hpow : base ^ (r - 1) ≤ base ^ s := Nat.pow_le_pow_right hbase (by omega)
        have hfilt :
            stillActive.filter (fun a => decide (base ^ s ≤ key a)) =
              active.filter (fun a => decide (base ^ s ≤ key a)) := by
          simp only [stillActive, hnotp, List.filter_filter]
          refine List.filter_congr fun a _ => ?_
          by_cases hs_a : base ^ s ≤ key a
          · have hr_a : base ^ (r - 1) ≤ key a := hpow.trans hs_a
            simp [hs_a, hr_a]
          · simp [hs_a]
        rw [hfilt]
        exact hact s (by omega)
      have hih := ih (r + 1) (by omega) sorted' sortedActive hact'
      have hsub : r + 1 - 1 = r := by omega
      simp only [hsub] at hih
      rw [hsum_split]
      omega

/-- Exact element-pass cost of Algorithm 1 (`SLPR-Sort`) for every input with `n ≥ 2` and `R ≥ 2`:
`T_SLPR_actual = 2n + 2 ∑_{j=1}^{R-2} a_j`, where `a_j = |{x ∈ xs | n^j ≤ key x}|` is the active
region size after Round `j + 1`. -/
theorem slprSortTimeM_time_eq (key : α → ℕ) {xs : List α}
    (hlen : 2 ≤ xs.length) (hR : 2 ≤ numRounds xs.length (listMax key xs)) :
    (slprSortTimeM key xs).time =
      2 * xs.length +
        2 * ∑ j ∈ Finset.range (numRounds xs.length (listMax key xs) - 2),
          activeCount key xs.length (j + 1) xs := by
  set n := xs.length
  set R := numRounds n (listMax key xs)
  set s1 := countingSortByDigit key 1 n xs
  have hn_pos : 0 < n := by omega
  have hs1_perm : s1.Perm xs := countingSortByDigit_perm key 1 hn_pos xs
  have hs1_len : s1.length = n := hs1_perm.length_eq
  have hact0 : ∀ s, 2 - 1 ≤ s →
      (s1.filter (fun a => decide (n ^ s ≤ key a))).length = activeCount key n s xs := by
    intro s _
    exact filter_active_length_of_perm key n s hs1_perm
  have hloop := slprLoop_time_add_active_length key (by omega : 1 ≤ n) xs (R - 2) 2 le_rfl [] s1
    hact0
  set loopRes := slprLoop key n 2 (R - 2) [] s1
  have htime_eq :
      (slprSortTimeM key xs).time =
        n + loopRes.time +
          (if loopRes.ret.2.isEmpty = true then pure loopRes.ret.1
           else do
             let finalActive ← countingSortByDigitTimeM key (n ^ (R - 1)) n loopRes.ret.2
             pure (loopRes.ret.1 ++ finalActive)).time := by
    simp only [slprSortTimeM_of_two_le_rounds key hlen hR, time_bind,
      time_countingSortByDigitTimeM, ret_countingSortByDigitTimeM, n, R, s1, loopRes]
    omega
  have hstage3 :
      (if loopRes.ret.2.isEmpty = true then pure loopRes.ret.1
       else do
         let finalActive ← countingSortByDigitTimeM key (n ^ (R - 1)) n loopRes.ret.2
         pure (loopRes.ret.1 ++ finalActive)).time =
      loopRes.ret.2.length := by
    by_cases he : loopRes.ret.2.isEmpty = true
    · simp only [he, ite_true, time_pure]
      have hnil : loopRes.ret.2 = [] := List.isEmpty_iff.mp he
      simp [hnil]
    · simp only [he, Bool.false_eq_true, ite_false, time_bind, time_countingSortByDigitTimeM,
        time_pure, add_zero]
  have hsum_idx :
      (∑ j ∈ Finset.range (R - 2), activeCount key n (2 - 1 + j) xs) =
        ∑ j ∈ Finset.range (R - 2), activeCount key n (j + 1) xs := by
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    omega
  rw [htime_eq, hstage3]
  rw [hsum_idx, hs1_len] at hloop
  omega

/-- Soundness of the Section 5 conservative cost model (`main.tex:584, 624-627`): for any input with
`n ≥ 2` and `R ≥ 2`, the actual element-pass count of Algorithm 1 (`SLPR-Sort`) is bounded above by
`slprModelCost n R p` where `p = partitionedFraction key xs`. -/
theorem slprSortTimeM_time_le_model (key : α → ℕ) {xs : List α}
    (hlen : 2 ≤ xs.length) (hR : 2 ≤ numRounds xs.length (listMax key xs)) :
    ((slprSortTimeM key xs).time : ℝ) ≤
      slprModelCost xs.length (numRounds xs.length (listMax key xs))
        (partitionedFraction key xs) := by
  set n := xs.length
  set R := numRounds n (listMax key xs)
  have hsum_le :
      (∑ j ∈ Finset.range (R - 2), activeCount key n (j + 1) xs) ≤
        (R - 2) * activeCount key n 1 xs := by
    calc ∑ j ∈ Finset.range (R - 2), activeCount key n (j + 1) xs
        ≤ ∑ _j ∈ Finset.range (R - 2), activeCount key n 1 xs :=
          Finset.sum_le_sum fun j _ =>
            activeCount_antitone key (by omega : 1 ≤ n) xs (by omega : 1 ≤ j + 1)
      _ = (R - 2) * activeCount key n 1 xs := by simp
  have hnat_le :
      (slprSortTimeM key xs).time ≤ 2 * n + 2 * ((R - 2) * activeCount key n 1 xs) := by
    have heq := slprSortTimeM_time_eq key hlen hR
    dsimp only [n, R] at hsum_le ⊢
    omega
  have hreal_le :
      ((slprSortTimeM key xs).time : ℝ) ≤
        2 * (n : ℝ) + 2 * ((R - 2 : ℕ) : ℝ) * (activeCount key n 1 xs : ℝ) := by
    have hcast :
        ((2 * n + 2 * ((R - 2) * activeCount key n 1 xs) : ℕ) : ℝ) =
          2 * (n : ℝ) + 2 * ((R - 2 : ℕ) : ℝ) * (activeCount key n 1 xs : ℝ) := by
      push_cast
      ring
    exact (Nat.cast_le.mpr hnat_le).trans_eq hcast
  have hR_sub : ((R - 2 : ℕ) : ℝ) = (R : ℝ) - 2 := by
    rw [Nat.cast_sub hR]
    norm_num
  rw [slprModelCost_eq, mul_assoc (2 * ((R : ℝ) - 2)),
    one_sub_partitionedFraction_mul_length key (by omega : 0 < xs.length), ← hR_sub]
  simpa [n, R, mul_assoc] using hreal_le

/-- End-to-end algorithmic break-even theorem (Section 5, `main.tex:612-627`): whenever `n ≥ 2`,
`R ≥ 3`, and strictly more than half of the elements are partitioned out in Round 2
(`p > 1 / 2`), Algorithm 1 (`SLPR-Sort`) performs strictly fewer element passes than BNRS. -/
theorem slprSortTimeM_time_lt_bnrsTimeM_of_skew (key : α → ℕ) {xs : List α}
    (hlen : 2 ≤ xs.length) (hR : 3 ≤ numRounds xs.length (listMax key xs))
    (hskew : (1 : ℝ) / 2 < partitionedFraction key xs) :
    (slprSortTimeM key xs).time < (bnrsTimeM key xs).time := by
  have hle := slprSortTimeM_time_le_model key hlen (by omega)
  have hn_pos : (0 : ℝ) < (xs.length : ℝ) := by exact_mod_cast (by omega : 0 < xs.length)
  have hR_gt : (2 : ℝ) < (numRounds xs.length (listMax key xs) : ℝ) := by
    exact_mod_cast (by omega : 2 < numRounds xs.length (listMax key xs))
  have hlt_model :
      slprModelCost xs.length (numRounds xs.length (listMax key xs)) (partitionedFraction key xs) <
        bnrsModelCost xs.length (numRounds xs.length (listMax key xs)) :=
    (slprModelCost_lt_bnrsModelCost_iff hn_pos hR_gt).mpr hskew
  have hbnrs_cast :
      bnrsModelCost xs.length (numRounds xs.length (listMax key xs)) =
        ((bnrsTimeM key xs).time : ℝ) := by
    rw [bnrsModelCost, bnrsTimeM_time_eq key hlen, Nat.cast_mul]
  have hreal_lt : ((slprSortTimeM key xs).time : ℝ) < ((bnrsTimeM key xs).time : ℝ) :=
    hle.trans_lt (hbnrs_cast ▸ hlt_model)
  exact_mod_cast hreal_lt

/-- Cascading-shrinkage advantage (Section 5.2, `main.tex:626`): whenever `R ≥ 4` and at least one
additional element is partitioned out in Rounds `3 .. R - 1`
(`activeCount key n (R - 2) xs < activeCount key n 1 xs`), Algorithm 1's actual pass count is
strictly smaller than the conservative Section 5 upper bound `slprModelCost`. -/
theorem slprSortTimeM_time_lt_model_of_cascade (key : α → ℕ) {xs : List α}
    (hlen : 2 ≤ xs.length) (hR : 4 ≤ numRounds xs.length (listMax key xs))
    (hcascade :
      activeCount key xs.length (numRounds xs.length (listMax key xs) - 2) xs <
        activeCount key xs.length 1 xs) :
    ((slprSortTimeM key xs).time : ℝ) <
      slprModelCost xs.length (numRounds xs.length (listMax key xs))
        (partitionedFraction key xs) := by
  set n := xs.length
  set R := numRounds n (listMax key xs)
  have hmem : R - 3 ∈ Finset.range (R - 2) := Finset.mem_range.mpr (by omega)
  have hstrict_at : activeCount key n ((R - 3) + 1) xs < activeCount key n 1 xs := by
    have hsub : (R - 3) + 1 = R - 2 := by omega
    rwa [hsub]
  have hsum_lt :
      (∑ j ∈ Finset.range (R - 2), activeCount key n (j + 1) xs) <
        (R - 2) * activeCount key n 1 xs := by
    have hlt := Finset.sum_lt_sum
      (f := fun j => activeCount key n (j + 1) xs)
      (g := fun _ => activeCount key n 1 xs)
      (fun j _ => activeCount_antitone key (by omega : 1 ≤ n) xs (by omega : 1 ≤ j + 1))
      ⟨R - 3, hmem, hstrict_at⟩
    simpa using hlt
  have hnat_lt :
      (slprSortTimeM key xs).time < 2 * n + 2 * ((R - 2) * activeCount key n 1 xs) := by
    have hR2 : 2 ≤ numRounds xs.length (listMax key xs) := le_trans (by decide) hR
    have heq := slprSortTimeM_time_eq key hlen hR2
    dsimp only [n, R] at hsum_lt ⊢
    omega
  have hreal_lt :
      ((slprSortTimeM key xs).time : ℝ) <
        2 * (n : ℝ) + 2 * ((R - 2 : ℕ) : ℝ) * (activeCount key n 1 xs : ℝ) := by
    have hcast :
        ((2 * n + 2 * ((R - 2) * activeCount key n 1 xs) : ℕ) : ℝ) =
          2 * (n : ℝ) + 2 * ((R - 2 : ℕ) : ℝ) * (activeCount key n 1 xs : ℝ) := by
      push_cast
      ring
    exact (Nat.cast_lt.mpr hnat_lt).trans_eq hcast
  have hR_sub : ((R - 2 : ℕ) : ℝ) = (R : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ R)]
    norm_num
  rw [slprModelCost_eq, mul_assoc (2 * ((R : ℝ) - 2)),
    one_sub_partitionedFraction_mul_length key (by omega : 0 < xs.length), ← hR_sub]
  simpa [n, R, mul_assoc] using hreal_lt

/-- Non-degenerate joint witness for `slprSortTimeM_time_lt_bnrsTimeM_of_skew` and
`slprSortTimeM_time_lt_model_of_cascade`: on the skewed cascading input `[1, 2, 3, 10, 620]`
(`n = 5`, `R = 4`, `p = 3/5 > 1/2`), SLPR uses `16` passes versus `18` modeled passes and `20`
BNRS passes, while the paper's Section 4.1 input `[4, 1, 620, 124, 3]` uses `18 < 20` passes and
the Appendix non-skewed input `[24, 125, 620, 124, 5]` (`p = 0`) uses `26 > 20` passes
(`main.tex:494`). -/
theorem skewed_and_nonskewed_cost_witnesses :
    (slprSortTimeM id [1, 2, 3, 10, 620]).time = 16 ∧
      (bnrsTimeM id [1, 2, 3, 10, 620]).time = 20 ∧
      (slprSortTimeM id [4, 1, 620, 124, 3]).time = 18 ∧
      (bnrsTimeM id [4, 1, 620, 124, 3]).time = 20 ∧
      (slprSortTimeM id [24, 125, 620, 124, 5]).time = 26 ∧
      (bnrsTimeM id [24, 125, 620, 124, 5]).time = 20 := by
  decide

end ExactAlgorithmicCost

section TheoreticalPrediction

/-- Section 6.1 round-count calculation (`main.tex:829-833`): for `n = 10^6`, the round count
`R = ⌊log_n k⌋ + 1` equals `4` for `k = 10^18`, `k = 9 * 10^18`, and `k = 2^63 - 1`. -/
theorem prediction_numRounds_eq_four :
    numRounds (10 ^ 6) (10 ^ 18) = 4 ∧
      numRounds (10 ^ 6) (9 * 10 ^ 18) = 4 ∧
      numRounds (10 ^ 6) (2 ^ 63 - 1) = 4 :=
  ⟨numRounds_eq_of_pow_le_of_lt_pow (r := 3) (by norm_num) (by norm_num) (by norm_num),
    numRounds_eq_of_pow_le_of_lt_pow (r := 3) (by norm_num) (by norm_num) (by norm_num),
    numRounds_eq_of_pow_le_of_lt_pow (r := 3) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Section 6.1 BNRS and SLPR operational cost predictions (`main.tex:840-849`): at `n = 10^6`,
`R = 4`, and `p = 0.99`, `T_BNRS = 4,000,000` and `T_SLPR = 2,040,000` (Stage 1 = `1,000,000`,
Stage 2 = `1,010,000 + 20,000 = 1,030,000`, Stage 3 = `10,000`). -/
theorem prediction_bnrs_and_slpr_costs :
    bnrsModelCost (10 ^ 6) 4 = 4000000 ∧
      stage1Cost (10 ^ 6) = 1000000 ∧
      stage2Cost (10 ^ 6) 4 (99 / 100) = 1030000 ∧
      stage3Cost (10 ^ 6) (99 / 100) = 10000 ∧
      slprModelCost (10 ^ 6) 4 (99 / 100) = 2040000 := by
  simp only [bnrsModelCost, slprModelCost, stage1Cost, stage2Cost, stage3Cost]
  norm_num

/-- Section 6.1 comparison-sort lower-bound estimate (`main.tex:835-838`):
`19,930,000 < 10^6 · log₂(10^6) < 19,933,000`. -/
theorem prediction_comparison_cost_bounds :
    (19930000 : ℝ) < (10 ^ 6 : ℝ) * Real.logb 2 (10 ^ 6) ∧
      (10 ^ 6 : ℝ) * Real.logb 2 (10 ^ 6) < (19933000 : ℝ) := by
  have h12 : (1 : ℝ) < 2 := by norm_num
  have hlog10_lo : (289 / 87 : ℝ) < Real.logb 2 10 := by
    have hpow : (2 : ℝ) * ((2 : ℝ) ^ 144) ^ 2 < (10 : ℝ) ^ 87 := by norm_num
    have hlt : Real.logb 2 ((2 : ℝ) * ((2 : ℝ) ^ 144) ^ 2) < Real.logb 2 ((10 : ℝ) ^ 87) :=
      Real.logb_lt_logb h12 (by positivity) hpow
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_pow, Real.logb_self_eq_one h12] at hlt
    norm_num at hlt
    linarith
  have hlog10_hi : Real.logb 2 10 < (196 / 59 : ℝ) := by
    have hpow : (10 : ℝ) ^ 59 < (2 : ℝ) ^ 196 := by norm_num
    have hlt : Real.logb 2 ((10 : ℝ) ^ 59) < Real.logb 2 ((2 : ℝ) ^ 196) :=
      Real.logb_lt_logb h12 (by positivity) hpow
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one h12] at hlt
    norm_num at hlt
    linarith
  have hlog6 : Real.logb 2 ((10 : ℝ) ^ 6) = 6 * Real.logb 2 10 := by
    rw [Real.logb_pow]
    norm_num
  rw [hlog6]
  constructor <;> linarith

/-- Section 6.1 speedup ratio verification (`main.tex:850`): at `n = 10^6`, `R = 4`, `p = 0.99`,
SLPR achieves an exact `100 / 51` (`> 1.96×`) reduction over BNRS, BNRS achieves `> 4.98×` over
`n log₂ n`, and SLPR achieves `> 9.76×` over `n log₂ n`. -/
theorem prediction_speedup_ratios :
    bnrsModelCost (10 ^ 6) 4 / slprModelCost (10 ^ 6) 4 (99 / 100) = 100 / 51 ∧
      (4.98 : ℝ) < ((10 ^ 6 : ℝ) * Real.logb 2 (10 ^ 6)) / bnrsModelCost (10 ^ 6) 4 ∧
      (9.76 : ℝ) < ((10 ^ 6 : ℝ) * Real.logb 2 (10 ^ 6)) / slprModelCost (10 ^ 6) 4 (99 / 100) := by
  obtain ⟨hbnrs, _, _, _, hslpr⟩ := prediction_bnrs_and_slpr_costs
  obtain ⟨hcomp_lo, _⟩ := prediction_comparison_cost_bounds
  refine ⟨?_, ?_, ?_⟩
  · rw [hbnrs, hslpr]
    norm_num
  · rw [hbnrs, lt_div_iff₀ (by norm_num)]
    exact (by norm_num : (4.98 : ℝ) * 4000000 < 19930000).trans hcomp_lo
  · rw [hslpr, lt_div_iff₀ (by norm_num)]
    exact (by norm_num : (9.76 : ℝ) * 2040000 < 19930000).trans hcomp_lo

end TheoreticalPrediction

end Papers.arxiv_2509_19021
