module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lennart Binkowski, Marvin Schwiering,
   "Quantum Fisher-Yates shuffle: Unifying methods for generating uniform superpositions of
   permutations", arXiv:2504.17965, https://arxiv.org/abs/2504.17965. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17965.ResourceCounts
public import Papers.arxiv_2504_17965.OneHotEntangling
public import Papers.arxiv_2504_17965.OneHotDisentangling
public import Papers.arxiv_2504_17965.Entangling
public import Papers.arxiv_2504_17965.Disentangling
public import Papers.arxiv_2504_17965.StatePrep
public import Papers.arxiv_2504_17965.OneHotPrep
public import Papers.arxiv_2504_17965.Registers
public import Papers.arxiv_2504_17965.Schedule
public import Papers.arxiv_2504_17965.Binary
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Resource Scaling (Tables I & II) and Non-Vacuity Witnesses

This module formalizes Section 4.5 (`main.tex:627-701`) of Binkowski and Schwiering
(`arXiv:2504.17965`), establishing:
- The factorial upper bound `∑_{i=1}^{n-1} |i|_bin ≤ n + log₂(n!)` (`main.tex:634-636`) and
  matching `Θ(n log n)` upper and lower bounds for `entanglingAncillaQubits` and `qubitCountATilde`
  (`main.tex:638` footnote).
- `hammingWeight_isBigO_log` (`main.tex:648`) and `borrowedMcxGateCost_isBigO` (`main.tex:647`).
- **All 12 entries of Table I** (`main.tex:658-667`): qubit count, gate count, and cycle count
  `Asymptotics.IsBigO` scaling for `A`, `Ã`, `B`, `B̃`, `C`, and `U_i` under any cost profile
  satisfying `HasLinearMcxCost gc` (witnessed by `borrowedGateCosts`).
- **All 12 entries of Table II** (`main.tex:674-683`): qubit count, gate count, and cycle count
  `Asymptotics.IsBigO` scaling for `A_oh`, `Ã_oh`, `B_oh`, `B̃_oh`, `C_oh`, and `V_i`.
- Concrete non-degenerate joint-hypothesis non-vacuity witnesses (`n = 3`, `m = 2`) exercising
  Theorem 2, Corollaries 3–6, the one-hot algorithms, `HasLinearMcxCost`, and
  `borrowedAncilla_available`.

## Main definitions

- `HasLinearMcxCost`: linear `C^k X` cost predicate `∃ K, ∀ k ≥ 1, gc.mcx k ≤ K * k`.

## Main results

- `entanglingAncillaQubits_le_factorial_bound`, `entanglingAncillaQubits_isBigO`,
  `entanglingAncillaQubits_lower_isBigO`.
- `table1_*` (all 12 entries of Table I, qubit + gate + cycle counts).
- `table2_*` (all 12 entries of Table II, qubit + gate + cycle counts).
- `nonvacuity_quantumFisherYates_witness`.
-/

open Asymptotics Filter Cslib.Quantum

namespace Papers.arxiv_2504_17965

public section

/-! ### Elementary logarithmic bounds (`1/2 ≤ log 2 ≤ 1`) -/

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1 / 2 : ℝ) by norm_num)
  rw [one_div, Real.log_inv] at h
  linarith

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

private theorem nat_log_two_le_logb (i : ℕ) (hi : 1 ≤ i) :
    (Nat.log 2 i : ℝ) ≤ Real.logb 2 (i : ℝ) := by
  have hpow : (2 : ℝ) ^ Nat.log 2 i ≤ (i : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : i ≠ 0)
  have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hle

private theorem logb_le_numBits (i : ℕ) (hi : 1 ≤ i) :
    Real.logb 2 (i : ℝ) ≤ (numBits i : ℝ) := by
  have hlt : (i : ℝ) < (2 : ℝ) ^ numBits i := by exact_mod_cast lt_two_pow_numBits i
  have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hlt.le
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hle

private theorem numBits_le_logb_add_one {i : ℕ} (hi : 1 ≤ i) :
    (numBits i : ℝ) ≤ Real.logb 2 (i : ℝ) + 1 := by
  rw [numBits_eq_log_two_add_one hi, Nat.cast_add, Nat.cast_one]
  linarith [nat_log_two_le_logb i hi]

private theorem logb_two_le_two_mul_log {x : ℝ} (hx : 1 ≤ x) :
    Real.logb 2 x ≤ 2 * Real.log x := by
  rw [Real.logb, div_le_iff₀ (by linarith [half_le_log_two])]
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  nlinarith [half_le_log_two]

private theorem log_le_logb_two {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ Real.logb 2 x := by
  rw [Real.logb, le_div_iff₀ (by linarith [half_le_log_two])]
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  nlinarith [log_two_le_one]

private theorem one_le_two_mul_log {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) h2
  linarith [half_le_log_two]

private theorem clog_two_le_four_mul_log {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ 4 * Real.log (n : ℝ) := by
  have hcl : Nat.clog 2 n ≤ Nat.log 2 n + 1 := by
    rw [← numBits_pred_eq_clog (by omega), numBits_eq_log_two_add_one (by omega)]
    exact Nat.add_le_add_right (Nat.log_mono_right (Nat.sub_le n 1)) 1
  have h1 : (Nat.clog 2 n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hcl
  have h2 : (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) :=
    le_trans (nat_log_two_le_logb n (by omega))
      (logb_two_le_two_mul_log (by exact_mod_cast (by omega : 1 ≤ n)))
  linarith [one_le_two_mul_log hn]

private theorem numBits_le_four_mul_log {n : ℕ} (hn : 2 ≤ n) :
    (numBits n : ℝ) ≤ 4 * Real.log (n : ℝ) := by
  have h1 := numBits_le_logb_add_one (by omega : 1 ≤ n)
  have h2 := logb_two_le_two_mul_log (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n))
  linarith [one_le_two_mul_log hn]

private theorem numBits_le_four_mul_log_of_lt {i n : ℕ} (hn : 2 ≤ n) (hin : i < n) :
    (numBits i : ℝ) ≤ 4 * Real.log (n : ℝ) := by
  have hle : numBits i ≤ Nat.clog 2 n := numBits_le_clog hin
  exact le_trans (by exact_mod_cast hle) (clog_two_le_four_mul_log hn)

private theorem clog_two_le_self (n : ℕ) : Nat.clog 2 n ≤ n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    exact Nat.lt_two_pow_self.le

private theorem sum_Ico_id_le_sq (n : ℕ) :
    ∑ i ∈ Finset.Ico 1 n, i ≤ n * n := by
  calc ∑ i ∈ Finset.Ico 1 n, i
    _ ≤ ∑ _i ∈ Finset.Ico 1 n, n := Finset.sum_le_sum fun i hi ↦ le_of_lt (Finset.mem_Ico.mp hi).2
    _ = (Finset.Ico 1 n).card * n := by simp
    _ ≤ n * n := Nat.mul_le_mul_right n (by simp [Nat.card_Ico])

private theorem sum_Ico_card_le (n : ℕ) :
    (Finset.Ico 1 n).card ≤ n := by
  simp [Nat.card_Ico]

/-! ### Factorial Bound and `Θ(n log n)` Ancilla Scaling (`main.tex:633-641`) -/

/-- **Factorial ancilla bound (`main.tex:634-636`)**:
`∑_{i=1}^{n-1} |i|_bin ≤ n + log₂(n!)` for all `n ≥ 1`. -/
theorem entanglingAncillaQubits_le_factorial_bound {n : ℕ} (hn : 1 ≤ n) :
    (entanglingAncillaQubits n : ℝ) ≤ (n : ℝ) + Real.logb 2 (n.factorial : ℝ) := by
  rw [entanglingAncillaQubits_eq, Nat.cast_sum]
  have h1 : ∑ i ∈ Finset.Ico 1 n, (numBits i : ℝ) ≤
      ∑ i ∈ Finset.Ico 1 n, (Real.logb 2 (i : ℝ) + 1) :=
    Finset.sum_le_sum fun i hi ↦ numBits_le_logb_add_one (Finset.mem_Ico.mp hi).1
  have hprod : ∀ k : ℕ, 1 ≤ k →
      ∑ i ∈ Finset.Ico 1 k, Real.logb 2 (i : ℝ) = Real.logb 2 ((k - 1).factorial : ℝ) := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ r =>
        rw [Finset.sum_Ico_succ_top (by omega), ih (by omega)]
        have hsub1 : r + 1 - 1 = r := by omega
        have hsub2 : r + 1 + 1 - 1 = r + 1 := by omega
        rw [hsub1, hsub2, Nat.factorial_succ, Nat.cast_mul,
          Real.logb_mul (by positivity) (by positivity), add_comm]
  have hfac_le : Real.logb 2 ((n - 1).factorial : ℝ) ≤ Real.logb 2 (n.factorial : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
      (by exact_mod_cast Nat.factorial_le (Nat.sub_le n 1))
  have hsum_one : ∑ _i ∈ Finset.Ico 1 n, (1 : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    simp [Nat.card_Ico]
  have hn1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  calc ∑ i ∈ Finset.Ico 1 n, (numBits i : ℝ)
    _ ≤ ∑ i ∈ Finset.Ico 1 n, (Real.logb 2 (i : ℝ) + 1) := h1
    _ = ∑ i ∈ Finset.Ico 1 n, Real.logb 2 (i : ℝ) + ∑ _i ∈ Finset.Ico 1 n, (1 : ℝ) :=
        Finset.sum_add_distrib
    _ = Real.logb 2 ((n - 1).factorial : ℝ) + ((n - 1 : ℕ) : ℝ) := by rw [hprod n hn, hsum_one]
    _ ≤ Real.logb 2 (n.factorial : ℝ) + (n : ℝ) := by linarith
    _ = (n : ℝ) + Real.logb 2 (n.factorial : ℝ) := add_comm _ _

/-- Upper bound `entanglingAncillaQubits n ≤ 4 * n * log n` for `n ≥ 2`. -/
private theorem entanglingAncillaQubits_le_four_n_log {n : ℕ} (hn : 2 ≤ n) :
    (entanglingAncillaQubits n : ℝ) ≤ 4 * (n : ℝ) * Real.log (n : ℝ) := by
  rw [entanglingAncillaQubits_eq, Nat.cast_sum]
  calc ∑ i ∈ Finset.Ico 1 n, (numBits i : ℝ)
    _ ≤ ∑ _i ∈ Finset.Ico 1 n, (4 * Real.log (n : ℝ)) :=
        Finset.sum_le_sum fun i hi ↦ numBits_le_four_mul_log_of_lt hn (Finset.mem_Ico.mp hi).2
    _ = ((Finset.Ico 1 n).card : ℝ) * (4 * Real.log (n : ℝ)) := by simp
    _ ≤ (n : ℝ) * (4 * Real.log (n : ℝ)) := by
        have hcard : ((Finset.Ico 1 n).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast sum_Ico_card_le n
        have hlog : 0 ≤ 4 * Real.log (n : ℝ) := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n))
          linarith
        exact mul_le_mul_of_nonneg_right hcard hlog
    _ = 4 * (n : ℝ) * Real.log (n : ℝ) := by ring

/-- `entanglingAncillaQubits n ∈ O(n log n)` (`main.tex:634-636`). -/
theorem entanglingAncillaQubits_isBigO :
    (fun n : ℕ ↦ (entanglingAncillaQubits n : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ) := by
  rw [isBigO_iff]
  refine ⟨4, eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hlog : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog)]
  linarith [entanglingAncillaQubits_le_four_n_log hn]

/-- Lower bound `n * log n ∈ O(entanglingAncillaQubits n)`, establishing `Θ(n log n)` scaling
(`main.tex:638` footnote). -/
theorem entanglingAncillaQubits_lower_isBigO :
    (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) =O[atTop]
      fun n : ℕ ↦ (entanglingAncillaQubits n : ℝ) := by
  rw [isBigO_iff]
  refine ⟨4, eventually_atTop.mpr ⟨6, fun n hn ↦ ?_⟩⟩
  have hlog_pos : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog_pos),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hsub : Finset.Ico (n / 2) n ⊆ Finset.Ico 1 n := by
    intro i hi
    simp only [Finset.mem_Ico] at hi ⊢
    omega
  have hcard_ge : (n : ℝ) / 2 ≤ ((Finset.Ico (n / 2) n).card : ℝ) := by
    have hnat : n ≤ 2 * (Finset.Ico (n / 2) n).card := by
      simp only [Nat.card_Ico]; omega
    have hreal : (n : ℝ) ≤ 2 * ((Finset.Ico (n / 2) n).card : ℝ) := by exact_mod_cast hnat
    linarith
  have hlog_half : Real.log (n : ℝ) / 2 ≤ Real.log ((n / 2 : ℕ) : ℝ) := by
    have hsq : (n : ℝ) ≤ ((n / 2 : ℕ) : ℝ) ^ 2 := by
      have hnat : n ≤ (n / 2) * (n / 2) := by
        have h3 : 3 ≤ n / 2 := by omega
        have hmul : 3 * (n / 2) ≤ (n / 2) * (n / 2) := Nat.mul_le_mul_right _ h3
        omega
      have hreal : (n : ℝ) ≤ ((n / 2 : ℕ) : ℝ) * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      nlinarith
    have hlog_sq := Real.log_le_log (by positivity) hsq
    rw [Real.log_pow] at hlog_sq
    linarith
  have hsum_lb : ((Finset.Ico (n / 2) n).card : ℝ) * (Real.log (n : ℝ) / 2) ≤
      (entanglingAncillaQubits n : ℝ) := by
    rw [entanglingAncillaQubits_eq, Nat.cast_sum]
    calc ((Finset.Ico (n / 2) n).card : ℝ) * (Real.log (n : ℝ) / 2)
      _ = ∑ _i ∈ Finset.Ico (n / 2) n, (Real.log (n : ℝ) / 2) := by simp
      _ ≤ ∑ i ∈ Finset.Ico (n / 2) n, (numBits i : ℝ) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_ge : n / 2 ≤ i := (Finset.mem_Ico.mp hi).1
          have hi_pos : 1 ≤ i := by omega
          calc Real.log (n : ℝ) / 2
            _ ≤ Real.log ((n / 2 : ℕ) : ℝ) := hlog_half
            _ ≤ Real.log (i : ℝ) :=
                Real.log_le_log (by exact_mod_cast (by omega : 0 < n / 2)) (by exact_mod_cast hi_ge)
            _ ≤ Real.logb 2 (i : ℝ) := log_le_logb_two (by exact_mod_cast hi_pos)
            _ ≤ (numBits i : ℝ) := logb_le_numBits i hi_pos
      _ ≤ ∑ i ∈ Finset.Ico 1 n, (numBits i : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
  have hprod_lb : (n : ℝ) / 2 * (Real.log (n : ℝ) / 2) ≤
      ((Finset.Ico (n / 2) n).card : ℝ) * (Real.log (n : ℝ) / 2) :=
    mul_le_mul_of_nonneg_right hcard_ge (by linarith)
  linarith

/-! ### Elementary Scaling Claims (`main.tex:647-648`) -/

/-- `Δ(i) ∈ O(log i)` (`main.tex:648`). -/
theorem hammingWeight_isBigO_log :
    (fun i : ℕ ↦ (hammingWeight i : ℝ)) =O[atTop] fun i : ℕ ↦ Real.log (i : ℝ) := by
  rw [isBigO_iff]
  refine ⟨4, eventually_atTop.mpr ⟨2, fun i hi ↦ ?_⟩⟩
  have hlog : 0 ≤ Real.log (i : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ i))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog]
  exact le_trans (by exact_mod_cast hammingWeight_le_numBits i) (numBits_le_four_mul_log hi)

/-- `G(C^k X) ∈ O(k)` under the borrowed-ancilla decomposition (`main.tex:647`). -/
theorem borrowedMcxGateCost_isBigO (gc : GateCosts) :
    (fun k : ℕ ↦ (borrowedMcxGateCost gc k : ℝ)) =O[atTop] fun k : ℕ ↦ (k : ℝ) := by
  rw [isBigO_iff]
  refine ⟨((4 * toffoliGateCost gc + gc.cx : ℕ) : ℝ), eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast borrowedMcxGateCost_le_linear gc hk

/-- Linear `C^k X` cost predicate `∃ K, ∀ k ≥ 1, gc.mcx k ≤ K * k` (`main.tex:647`), satisfied by
`borrowedGateCosts base` for any elementary gate-cost profile `base`. -/
def HasLinearMcxCost (gc : GateCosts) : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, 1 ≤ k → gc.mcx k ≤ K * k

/-- `borrowedGateCosts base` satisfies `HasLinearMcxCost` for every `base : GateCosts`. -/
theorem hasLinearMcxCost_borrowedGateCosts (base : GateCosts) :
    HasLinearMcxCost (borrowedGateCosts base) :=
  ⟨4 * toffoliGateCost base + base.cx, fun k hk ↦ by
    rw [borrowedGateCosts_mcx]
    exact borrowedMcxGateCost_le_linear base hk⟩

/-! ### Cycle-Count ≤ Gate-Count Helpers for All Algorithms -/

private theorem sup_Ico_le_sum {n : ℕ} (f g : ℕ → ℕ) (hfg : ∀ i, f i ≤ g i) :
    (Finset.Ico 1 n).sup f ≤ ∑ i ∈ Finset.Ico 1 n, g i := by
  refine Finset.sup_le fun i hi ↦ ?_
  exact le_trans (hfg i) (Finset.single_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _) hi)

private theorem init_cycle_le_gate (n : ℕ) (gc : GateCosts) :
    (if 2 ≤ n then gc.x else 0) ≤ ∑ i ∈ Finset.Ico 1 n, hammingWeight i * gc.x := by
  by_cases hn : 2 ≤ n
  · rw [ite_eq_left hn]
    have h1 : 1 ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨le_rfl, hn⟩
    have hw1 : 1 ≤ hammingWeight 1 := hammingWeight_pos le_rfl
    calc gc.x = 1 * gc.x := (one_mul _).symm
      _ ≤ hammingWeight 1 * gc.x := Nat.mul_le_mul_right _ hw1
      _ ≤ ∑ i ∈ Finset.Ico 1 n, hammingWeight i * gc.x :=
          Finset.single_le_sum (f := fun i ↦ hammingWeight i * gc.x) (fun _ _ ↦ Nat.zero_le _) h1
  · rw [ite_eq_right hn]; exact Nat.zero_le _

private theorem disentanglingShuffle_cycleCount_le_gateCount (m n : ℕ) (gc : GateCosts) :
    (disentanglingShuffleSchedule m n).cycleCount gc ≤
      (disentanglingShuffleSchedule m n).gateCount gc := by
  rw [disentanglingShuffle_cycleCount, disentanglingShuffle_gateCount]
  have h1 := init_cycle_le_gate n gc
  have h2 : ∑ i ∈ Finset.Ico 1 n,
        ((shuklaVedulaSchedule i).cycleCount gc +
          i * (permWidth n + m) * (2 * gc.cx + gc.mcx (numBits i + 1)) +
          ∑ j ∈ Finset.Icc 1 i, hammingWeight j * gc.mcx (numBits i)) ≤
      ∑ i ∈ Finset.Ico 1 n,
        ((shuklaVedulaSchedule i).gateCount gc +
          i * (permWidth n + m) * (2 * gc.cx + gc.mcx (numBits i + 1)) +
          ∑ j ∈ Finset.Icc 1 i, hammingWeight j * gc.mcx (numBits i)) :=
    Finset.sum_le_sum fun i _ ↦ by
      have := shuklaVedula_cycleCount_le_gateCount gc i
      omega
  have hsplit : ∑ i ∈ Finset.Ico 1 n,
        (hammingWeight i * gc.x + (shuklaVedulaSchedule i).gateCount gc +
          i * (permWidth n + m) * (2 * gc.cx + gc.mcx (numBits i + 1)) +
          ∑ j ∈ Finset.Icc 1 i, hammingWeight j * gc.mcx (numBits i)) =
      (∑ i ∈ Finset.Ico 1 n, hammingWeight i * gc.x) +
      ∑ i ∈ Finset.Ico 1 n,
        ((shuklaVedulaSchedule i).gateCount gc +
          i * (permWidth n + m) * (2 * gc.cx + gc.mcx (numBits i + 1)) +
          ∑ j ∈ Finset.Icc 1 i, hammingWeight j * gc.mcx (numBits i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsplit]
  exact Nat.add_le_add h1 h2

private theorem entanglingShuffle_cycleCount_le_gateCount (m n : ℕ) (gc : GateCosts) :
    (entanglingShuffleSchedule m n).cycleCount gc ≤
      (entanglingShuffleSchedule m n).gateCount gc := by
  rw [entanglingShuffle_cycleCount, entanglingShuffle_gateCount]
  have h1 := init_cycle_le_gate n gc
  have h2 := sup_Ico_le_sum (n := n) (fun i ↦ (shuklaVedulaSchedule i).cycleCount gc)
    (fun i ↦ (shuklaVedulaSchedule i).gateCount gc) (shuklaVedula_cycleCount_le_gateCount gc)
  have hsplit : ∑ i ∈ Finset.Ico 1 n,
        (hammingWeight i * gc.x + (shuklaVedulaSchedule i).gateCount gc +
          i * (permWidth n + m) * (2 * gc.cx + gc.mcx (numBits i + 1))) =
      (∑ i ∈ Finset.Ico 1 n, hammingWeight i * gc.x) +
      (∑ i ∈ Finset.Ico 1 n, (shuklaVedulaSchedule i).gateCount gc) +
      ∑ i ∈ Finset.Ico 1 n, i * (permWidth n + m) * (2 * gc.cx + gc.mcx (numBits i + 1)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [hsplit]
  omega

private theorem entanglingLightShuffle_cycleCount_le_gateCount (m n : ℕ) (gc : GateCosts) :
    (entanglingLightShuffleSchedule m n).cycleCount gc ≤
      (entanglingLightShuffleSchedule m n).gateCount gc := by
  rw [entanglingLightShuffle_cycleCount, entanglingLightShuffle_gateCount]
  have h2 := sup_Ico_le_sum (n := n) (fun i ↦ (shuklaVedulaSchedule i).cycleCount gc)
    (fun i ↦ (shuklaVedulaSchedule i).gateCount gc) (shuklaVedula_cycleCount_le_gateCount gc)
  rw [Finset.sum_add_distrib]
  omega

private theorem oneHotDisentanglingShuffle_cycleCount_le_gateCount (m n : ℕ) (gc : GateCosts) :
    (oneHotDisentanglingShuffleSchedule m n).cycleCount gc ≤
      (oneHotDisentanglingShuffleSchedule m n).gateCount gc := by
  rw [oneHotDisentanglingShuffle_cycleCount, oneHotDisentanglingShuffle_gateCount]
  have h1 := init_cycle_le_gate n gc
  have h2 : ∑ i ∈ Finset.Ico 1 n,
        ((oneHotPrepSchedule i).cycleCount gc +
          i * (permWidth n + m) * (2 * gc.cx + gc.mcx 2) + i * gc.mcx (numBits i)) ≤
      ∑ i ∈ Finset.Ico 1 n,
        ((oneHotPrepSchedule i).gateCount gc +
          i * (permWidth n + m) * (2 * gc.cx + gc.mcx 2) + i * gc.mcx (numBits i)) :=
    Finset.sum_le_sum fun i hi ↦ by
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      rw [oneHotPrep_cycleCount gc hi1, oneHotPrep_gateCount gc hi1]
  have hsplit : ∑ i ∈ Finset.Ico 1 n,
        (hammingWeight i * gc.x + (oneHotPrepSchedule i).gateCount gc +
          i * (permWidth n + m) * (2 * gc.cx + gc.mcx 2) + i * gc.mcx (numBits i)) =
      (∑ i ∈ Finset.Ico 1 n, hammingWeight i * gc.x) +
      ∑ i ∈ Finset.Ico 1 n,
        ((oneHotPrepSchedule i).gateCount gc +
          i * (permWidth n + m) * (2 * gc.cx + gc.mcx 2) + i * gc.mcx (numBits i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsplit]
  exact Nat.add_le_add h1 h2

private theorem oneHotEntanglingShuffle_cycleCount_le_gateCount (m n : ℕ) (gc : GateCosts) :
    (oneHotEntanglingShuffleSchedule m n).cycleCount gc ≤
      (oneHotEntanglingShuffleSchedule m n).gateCount gc := by
  rw [oneHotEntanglingShuffle_cycleCount, oneHotEntanglingShuffle_gateCount]
  have h1 := init_cycle_le_gate n gc
  have h2 : (Finset.Ico 1 n).sup (fun i ↦ (oneHotPrepSchedule i).cycleCount gc) ≤
      ∑ i ∈ Finset.Ico 1 n, (oneHotPrepSchedule i).gateCount gc := by
    refine Finset.sup_le fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    rw [oneHotPrep_cycleCount gc hi1, ← oneHotPrep_gateCount gc hi1]
    exact Finset.single_le_sum (f := fun j ↦ (oneHotPrepSchedule j).gateCount gc)
      (fun _ _ ↦ Nat.zero_le _) hi
  have hsplit : ∑ i ∈ Finset.Ico 1 n,
        (hammingWeight i * gc.x + (oneHotPrepSchedule i).gateCount gc +
          i * (permWidth n + m) * (2 * gc.cx + gc.mcx 2)) =
      (∑ i ∈ Finset.Ico 1 n, hammingWeight i * gc.x) +
      (∑ i ∈ Finset.Ico 1 n, (oneHotPrepSchedule i).gateCount gc) +
      ∑ i ∈ Finset.Ico 1 n, i * (permWidth n + m) * (2 * gc.cx + gc.mcx 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [hsplit]
  omega

private theorem oneHotEntanglingLightShuffle_cycleCount_le_gateCount (m n : ℕ) (gc : GateCosts) :
    (oneHotEntanglingLightShuffleSchedule m n).cycleCount gc ≤
      (oneHotEntanglingLightShuffleSchedule m n).gateCount gc := by
  rw [oneHotEntanglingLightShuffle_cycleCount, oneHotEntanglingLightShuffle_gateCount]
  have h2 : (Finset.Ico 1 n).sup (fun i ↦ (oneHotPrepSchedule i).cycleCount gc) ≤
      ∑ i ∈ Finset.Ico 1 n, (oneHotPrepSchedule i).gateCount gc := by
    refine Finset.sup_le fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    rw [oneHotPrep_cycleCount gc hi1, ← oneHotPrep_gateCount gc hi1]
    exact Finset.single_le_sum (f := fun j ↦ (oneHotPrepSchedule j).gateCount gc)
      (fun _ _ ↦ Nat.zero_le _) hi
  rw [Finset.sum_add_distrib]
  omega

private theorem isBigO_of_le_nat {α : Type*} {l : Filter α} {f g : α → ℕ} {h : α → ℝ}
    (hle : ∀ x, f x ≤ g x) (hg : (fun x ↦ (g x : ℝ)) =O[l] h) :
    (fun x ↦ (f x : ℝ)) =O[l] h := by
  refine IsBigO.trans ?_ hg
  rw [isBigO_iff]
  refine ⟨1, Eventually.of_forall fun x ↦ ?_⟩
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hle x

/-! ### Table I: Asymptotic Resource Scaling of Binary Algorithms (`main.tex:658-667`) -/

/-- **Table I (`A`, qubits)**: `Q(A) ∈ O(n log n)`. -/
theorem table1_A_qubitCount_isBigO :
    (fun n : ℕ ↦ (qubitCountA n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ) := by
  rw [isBigO_iff]
  refine ⟨8, eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog),
    eq7_disentanglingStatePrep_qubitCount, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hcl := clog_two_le_four_mul_log hn
  have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  nlinarith

/-- **Table I (`Ã`, qubits)**: `Q(Ã) ∈ O(n log n)`. -/
theorem table1_ATilde_qubitCount_isBigO :
    (fun n : ℕ ↦ (qubitCountATilde n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ) := by
  rw [isBigO_iff]
  refine ⟨8, eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog)]
  rw [qubitCountATilde_eq, permWidth_eq]
  simp only [Nat.cast_add, Nat.cast_mul]
  have hcl := clog_two_le_four_mul_log hn
  have hanc := entanglingAncillaQubits_le_four_n_log hn
  nlinarith

/-- **Table I (`Ã`, qubits lower bound, `main.tex:638` footnote)**: `n log n ∈ O(Q(Ã))`, so
`Q(Ã) ∈ Θ(n log n)`. -/
theorem table1_ATilde_qubitCount_lower_isBigO :
    (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) =O[atTop] fun n : ℕ ↦ (qubitCountATilde n : ℝ) := by
  refine entanglingAncillaQubits_lower_isBigO.trans ?_
  rw [isBigO_iff]
  refine ⟨1, Eventually.of_forall fun n ↦ ?_⟩
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Nat.le_add_left (entanglingAncillaQubits n) (n * permWidth n)

/-- **Table I (`B`, qubits)**: `Q(B) ∈ O((m + log n) n)`. -/
theorem table1_B_qubitCount_isBigO :
    (fun p : ℕ × ℕ ↦ (qubitCountB p.1 p.2 : ℝ)) =O[atTop]
      fun p : ℕ × ℕ ↦ ((p.1 : ℝ) + Real.log (p.2 : ℝ)) * (p.2 : ℝ) := by
  rw [isBigO_iff]
  refine ⟨8, eventually_atTop.mpr ⟨(0, 2), fun p hp ↦ ?_⟩⟩
  have hn : 2 ≤ p.2 := hp.2
  have hlog : 0 ≤ Real.log (p.2 : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p.2))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) hlog) (Nat.cast_nonneg _)),
    (eq9_disentanglingShuffle_qubitCount p.1 p.2).2]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  have hcl := clog_two_le_four_mul_log hn
  have hn1 : (p.2 : ℝ) + 1 ≤ 2 * (p.2 : ℝ) := by
    have : (2 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hn
    linarith
  nlinarith

/-- **Table I (`B̃`, qubits)**: `Q(B̃) ∈ O((m + log n) n)`. -/
theorem table1_BTilde_qubitCount_isBigO :
    (fun p : ℕ × ℕ ↦ (qubitCountBTilde p.1 p.2 : ℝ)) =O[atTop]
      fun p : ℕ × ℕ ↦ ((p.1 : ℝ) + Real.log (p.2 : ℝ)) * (p.2 : ℝ) := by
  rw [isBigO_iff]
  refine ⟨8, eventually_atTop.mpr ⟨(0, 2), fun p hp ↦ ?_⟩⟩
  have hn : 2 ≤ p.2 := hp.2
  have hlog : 0 ≤ Real.log (p.2 : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p.2))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) hlog) (Nat.cast_nonneg _))]
  rw [qubitCountBTilde_eq, qubitCountATilde_eq, permWidth_eq]
  simp only [Nat.cast_add, Nat.cast_mul]
  have hcl := clog_two_le_four_mul_log hn
  have hanc := entanglingAncillaQubits_le_four_n_log hn
  nlinarith

/-- **Table I (`C`, qubits)**: `Q(C) ∈ O((m + log n) n)`. -/
theorem table1_C_qubitCount_isBigO :
    (fun p : ℕ × ℕ ↦ (qubitCountC p.1 p.2 : ℝ)) =O[atTop]
      fun p : ℕ × ℕ ↦ ((p.1 : ℝ) + Real.log (p.2 : ℝ)) * (p.2 : ℝ) := by
  refine isBigO_of_le_nat (fun p ↦ ?_) table1_BTilde_qubitCount_isBigO
  rw [qubitCountC_eq, qubitCountBTilde_eq, qubitCountATilde_eq]
  omega

/-- **Table I (`U_i`, qubits)**: `Q(U_i) = |i|_bin ∈ O(log i)`. -/
theorem table1_U_qubitCount_isBigO :
    (fun i : ℕ ↦ (numBits i : ℝ)) =O[atTop] fun i : ℕ ↦ Real.log (i : ℝ) := by
  rw [isBigO_iff]
  refine ⟨4, eventually_atTop.mpr ⟨2, fun i hi ↦ ?_⟩⟩
  have hlog : 0 ≤ Real.log (i : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ i))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog]
  exact numBits_le_four_mul_log hi

/-- **Table I (`U_i`, gates)**: `G(U_i) ∈ O(log i)`. -/
theorem table1_U_gateCount_isBigO (gc : GateCosts) :
    (fun i : ℕ ↦ ((shuklaVedulaSchedule i).gateCount gc : ℝ)) =O[atTop]
      fun i : ℕ ↦ Real.log (i : ℝ) := by
  rw [isBigO_iff]
  refine ⟨4 * ((gc.h + gc.ry + gc.cry + gc.ch : ℕ) : ℝ),
    eventually_atTop.mpr ⟨2, fun i hi ↦ ?_⟩⟩
  have hlog : 0 ≤ Real.log (i : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ i))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog]
  have h1 : ((shuklaVedulaSchedule i).gateCount gc : ℝ) ≤
      (numBits i : ℝ) * ((gc.h + gc.ry + gc.cry + gc.ch : ℕ) : ℝ) := by
    exact_mod_cast shuklaVedula_gateCount_le gc (by omega)
  have h2 := numBits_le_four_mul_log hi
  nlinarith

/-- **Table I (`U_i`, cycles)**: `C(U_i) ∈ O(log i)`. -/
theorem table1_U_cycleCount_isBigO (gc : GateCosts) :
    (fun i : ℕ ↦ ((shuklaVedulaSchedule i).cycleCount gc : ℝ)) =O[atTop]
      fun i : ℕ ↦ Real.log (i : ℝ) :=
  isBigO_of_le_nat (shuklaVedula_cycleCount_le_gateCount gc) (table1_U_gateCount_isBigO gc)

/-- Master pointwise upper bound for `G(B)` under `HasLinearMcxCost gc`. -/
private theorem disentanglingShuffle_gateCount_le_poly {m n K : ℕ} (hn : 2 ≤ n) (gc : GateCosts)
    (hK : ∀ k, 1 ≤ k → gc.mcx k ≤ K * k) :
    let C := gc.x + (gc.h + gc.ry + gc.cry + gc.ch) + (2 * gc.cx + 2 * K) + K
    ((disentanglingShuffleSchedule m n).gateCount gc : ℝ) ≤
      16 * (C : ℝ) * ((m : ℝ) + Real.log (n : ℝ)) * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
  intro C
  rw [disentanglingShuffle_gateCount]
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by linarith [one_le_two_mul_log hn]
  have hclog_le : (permWidth n : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    rw [permWidth_eq]; exact clog_two_le_four_mul_log hn
  have hterm : ∀ i ∈ Finset.Ico 1 n,
      ((hammingWeight i * gc.x + (shuklaVedulaSchedule i).gateCount gc +
        i * (permWidth n + m) * (2 * gc.cx + gc.mcx (numBits i + 1)) +
        ∑ j ∈ Finset.Icc 1 i, hammingWeight j * gc.mcx (numBits i) : ℕ) : ℝ) ≤
      16 * (C : ℝ) * ((m : ℝ) + Real.log (n : ℝ)) * (n : ℝ) * Real.log (n : ℝ) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hin : i < n := (Finset.mem_Ico.mp hi).2
    have hnb_pos : 1 ≤ numBits i := by rw [numBits_eq_log_two_add_one hi1]; omega
    have hnb_le : numBits i ≤ permWidth n := numBits_le_permWidth hin
    have hnb_real : (numBits i : ℝ) ≤ 4 * Real.log (n : ℝ) := numBits_le_four_mul_log_of_lt hn hin
    have hi_real : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hin
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hm1 : gc.mcx (numBits i + 1) ≤ 2 * K * numBits i := by
      calc gc.mcx (numBits i + 1)
        _ ≤ K * (numBits i + 1) := hK _ (by omega)
        _ ≤ K * (2 * numBits i) := Nat.mul_le_mul_left K (by omega)
        _ = 2 * K * numBits i := by ring
    have hm0 : gc.mcx (numBits i) ≤ K * numBits i := hK _ hnb_pos
    have hpart1 : hammingWeight i * gc.x ≤ numBits i * gc.x :=
      Nat.mul_le_mul_right _ (hammingWeight_le_numBits i)
    have hpart2 := shuklaVedula_gateCount_le gc hi1
    have hpart3 : i * (permWidth n + m) * (2 * gc.cx + gc.mcx (numBits i + 1)) ≤
        i * (permWidth n + m) * ((2 * gc.cx + 2 * K) * numBits i) := by
      refine Nat.mul_le_mul_left _ ?_
      have : 2 * gc.cx ≤ 2 * gc.cx * numBits i := Nat.le_mul_of_pos_right _ hnb_pos
      calc 2 * gc.cx + gc.mcx (numBits i + 1)
        _ ≤ 2 * gc.cx * numBits i + 2 * K * numBits i := Nat.add_le_add this hm1
        _ = (2 * gc.cx + 2 * K) * numBits i := by ring
    have hpart4 : ∑ j ∈ Finset.Icc 1 i, hammingWeight j * gc.mcx (numBits i) ≤
        i * (numBits i * (K * numBits i)) := by
      calc ∑ j ∈ Finset.Icc 1 i, hammingWeight j * gc.mcx (numBits i)
        _ ≤ ∑ _j ∈ Finset.Icc 1 i, (numBits i * (K * numBits i)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hji : j ≤ i := (Finset.mem_Icc.mp hj).2
            exact Nat.mul_le_mul (le_trans (hammingWeight_le_numBits j) (numBits_mono hji)) hm0
        _ = (Finset.Icc 1 i).card * (numBits i * (K * numBits i)) := by simp
        _ = i * (numBits i * (K * numBits i)) := by simp [Nat.card_Icc]
    have hnat_sum :
        hammingWeight i * gc.x + (shuklaVedulaSchedule i).gateCount gc +
          i * (permWidth n + m) * (2 * gc.cx + gc.mcx (numBits i + 1)) +
          ∑ j ∈ Finset.Icc 1 i, hammingWeight j * gc.mcx (numBits i) ≤
        numBits i * gc.x + numBits i * (gc.h + gc.ry + gc.cry + gc.ch) +
          i * (permWidth n + m) * ((2 * gc.cx + 2 * K) * numBits i) +
          i * (numBits i * (K * numBits i)) := by
      omega
    have hreal_sum :
        ((hammingWeight i * gc.x + (shuklaVedulaSchedule i).gateCount gc +
          i * (permWidth n + m) * (2 * gc.cx + gc.mcx (numBits i + 1)) +
          ∑ j ∈ Finset.Icc 1 i, hammingWeight j * gc.mcx (numBits i) : ℕ) : ℝ) ≤
        (numBits i : ℝ) * (gc.x : ℝ) + (numBits i : ℝ) * ((gc.h + gc.ry + gc.cry + gc.ch : ℕ) : ℝ) +
          (i : ℝ) * ((permWidth n : ℝ) + (m : ℝ)) *
            (((2 * gc.cx + 2 * K : ℕ) : ℝ) * (numBits i : ℝ)) +
          (i : ℝ) * ((numBits i : ℝ) * ((K : ℝ) * (numBits i : ℝ))) := by
      exact_mod_cast hnat_sum
    have hpw_m : (permWidth n : ℝ) + (m : ℝ) ≤ 4 * ((m : ℝ) + Real.log (n : ℝ)) := by linarith
    have hmn : (1 : ℝ) ≤ ((m : ℝ) + Real.log (n : ℝ)) * (n : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hnb_prod :
        (numBits i : ℝ) ≤ 16 * ((m : ℝ) + Real.log (n : ℝ)) * (n : ℝ) * Real.log (n : ℝ) := by
      have h1 : 4 * Real.log (n : ℝ) ≤
          16 * (((m : ℝ) + Real.log (n : ℝ)) * (n : ℝ)) * Real.log (n : ℝ) := by
        nlinarith
      linarith
    have hterm1 : (numBits i : ℝ) * (gc.x : ℝ) ≤
        16 * (gc.x : ℝ) * ((m : ℝ) + Real.log (n : ℝ)) * (n : ℝ) * Real.log (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hnb_prod (Nat.cast_nonneg (α := ℝ) gc.x)
      linarith
    have hterm2 : (numBits i : ℝ) * ((gc.h + gc.ry + gc.cry + gc.ch : ℕ) : ℝ) ≤
        16 * ((gc.h + gc.ry + gc.cry + gc.ch : ℕ) : ℝ) *
          ((m : ℝ) + Real.log (n : ℝ)) * (n : ℝ) * Real.log (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hnb_prod
        (Nat.cast_nonneg (α := ℝ) (gc.h + gc.ry + gc.cry + gc.ch))
      linarith
    have hterm3 : (i : ℝ) * ((permWidth n : ℝ) + (m : ℝ)) *
          (((2 * gc.cx + 2 * K : ℕ) : ℝ) * (numBits i : ℝ)) ≤
        16 * ((2 * gc.cx + 2 * K : ℕ) : ℝ) *
          ((m : ℝ) + Real.log (n : ℝ)) * (n : ℝ) * Real.log (n : ℝ) := by
      have ha : (i : ℝ) * ((permWidth n : ℝ) + (m : ℝ)) ≤
          (n : ℝ) * (4 * ((m : ℝ) + Real.log (n : ℝ))) :=
        mul_le_mul hi_real hpw_m (by positivity) (by positivity)
      have hb : ((2 * gc.cx + 2 * K : ℕ) : ℝ) * (numBits i : ℝ) ≤
          ((2 * gc.cx + 2 * K : ℕ) : ℝ) * (4 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hnb_real (by positivity)
      have hc := mul_le_mul ha hb (by positivity) (by positivity)
      linarith
    have hterm4 : (i : ℝ) * ((numBits i : ℝ) * ((K : ℝ) * (numBits i : ℝ))) ≤
        16 * (K : ℝ) * ((m : ℝ) + Real.log (n : ℝ)) * (n : ℝ) * Real.log (n : ℝ) := by
      have ha : (numBits i : ℝ) * (numBits i : ℝ) ≤
          (4 * Real.log (n : ℝ)) * (4 * Real.log (n : ℝ)) :=
        mul_le_mul hnb_real hnb_real (by positivity) (by positivity)
      have hb : (i : ℝ) * (numBits i : ℝ) * (numBits i : ℝ) ≤
          (n : ℝ) * ((4 * Real.log (n : ℝ)) * (4 * Real.log (n : ℝ))) := by
        calc (i : ℝ) * (numBits i : ℝ) * (numBits i : ℝ)
          _ = (i : ℝ) * ((numBits i : ℝ) * (numBits i : ℝ)) := by ring
          _ ≤ (n : ℝ) * ((4 * Real.log (n : ℝ)) * (4 * Real.log (n : ℝ))) :=
              mul_le_mul hi_real ha (by positivity) (by positivity)
      have hc : (K : ℝ) * ((i : ℝ) * (numBits i : ℝ) * (numBits i : ℝ)) ≤
          (K : ℝ) * ((n : ℝ) * ((4 * Real.log (n : ℝ)) * (4 * Real.log (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      have hm_nn : 0 ≤ 16 * (K : ℝ) * (m : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
        have : 0 ≤ Real.log (n : ℝ) := by linarith
        positivity
      linarith
    have hC : (C : ℝ) = (gc.x : ℝ) + ((gc.h + gc.ry + gc.cry + gc.ch : ℕ) : ℝ) +
        ((2 * gc.cx + 2 * K : ℕ) : ℝ) + (K : ℝ) := by
      simp only [C]; push_cast; ring
    rw [hC]
    linarith
  rw [Nat.cast_sum]
  calc ∑ i ∈ Finset.Ico 1 n,
        ((hammingWeight i * gc.x + (shuklaVedulaSchedule i).gateCount gc +
          i * (permWidth n + m) * (2 * gc.cx + gc.mcx (numBits i + 1)) +
          ∑ j ∈ Finset.Icc 1 i, hammingWeight j * gc.mcx (numBits i) : ℕ) : ℝ)
    _ ≤ ∑ _i ∈ Finset.Ico 1 n,
        (16 * (C : ℝ) * ((m : ℝ) + Real.log (n : ℝ)) * (n : ℝ) * Real.log (n : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Ico 1 n).card : ℝ) *
        (16 * (C : ℝ) * ((m : ℝ) + Real.log (n : ℝ)) * (n : ℝ) * Real.log (n : ℝ)) := by simp
    _ ≤ (n : ℝ) *
        (16 * (C : ℝ) * ((m : ℝ) + Real.log (n : ℝ)) * (n : ℝ) * Real.log (n : ℝ)) := by
        refine mul_le_mul_of_nonneg_right (by exact_mod_cast sum_Ico_card_le n) ?_
        have h1 : 0 ≤ Real.log (n : ℝ) := by linarith
        positivity
    _ = 16 * (C : ℝ) * ((m : ℝ) + Real.log (n : ℝ)) * ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by ring

/-- **Table I (`B`, gates)**: `G(B) ∈ O((m + log n) n² log n)`. -/
theorem table1_B_gateCount_isBigO (gc : GateCosts) (hlin : HasLinearMcxCost gc) :
    (fun p : ℕ × ℕ ↦ ((disentanglingShuffleSchedule p.1 p.2).gateCount gc : ℝ)) =O[atTop]
      fun p : ℕ × ℕ ↦ ((p.1 : ℝ) + Real.log (p.2 : ℝ)) * ((p.2 : ℝ) ^ 2) * Real.log (p.2 : ℝ) := by
  obtain ⟨K, hK⟩ := hlin
  let C := gc.x + (gc.h + gc.ry + gc.cry + gc.ch) + (2 * gc.cx + 2 * K) + K
  rw [isBigO_iff]
  refine ⟨16 * (C : ℝ), eventually_atTop.mpr ⟨(0, 2), fun p hp ↦ ?_⟩⟩
  have hn : 2 ≤ p.2 := hp.2
  have hlog : 0 ≤ Real.log (p.2 : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p.2))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have h := disentanglingShuffle_gateCount_le_poly (m := p.1) (n := p.2) hn gc hK
  linarith

/-- **Table I (`B`, cycles)**: `C(B) ∈ O((m + log n) n² log n)`. -/
theorem table1_B_cycleCount_isBigO (gc : GateCosts) (hlin : HasLinearMcxCost gc) :
    (fun p : ℕ × ℕ ↦ ((disentanglingShuffleSchedule p.1 p.2).cycleCount gc : ℝ)) =O[atTop]
      fun p : ℕ × ℕ ↦ ((p.1 : ℝ) + Real.log (p.2 : ℝ)) * ((p.2 : ℝ) ^ 2) * Real.log (p.2 : ℝ) :=
  isBigO_of_le_nat (fun p ↦ disentanglingShuffle_cycleCount_le_gateCount p.1 p.2 gc)
    (table1_B_gateCount_isBigO gc hlin)

/-- **Table I (`A`, gates)**: `G(A) ∈ O(n² (log n)²)`. -/
theorem table1_A_gateCount_isBigO (gc : GateCosts) (hlin : HasLinearMcxCost gc) :
    (fun n : ℕ ↦ ((disentanglingStatePrepSchedule n).gateCount gc : ℝ)) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2) * (Real.log (n : ℝ)) ^ 2 := by
  obtain ⟨K, hK⟩ := hlin
  let C := gc.x + (gc.h + gc.ry + gc.cry + gc.ch) + (2 * gc.cx + 2 * K) + K
  rw [isBigO_iff]
  refine ⟨16 * (C : ℝ), eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hA : (disentanglingStatePrepSchedule n).gateCount gc =
      (disentanglingShuffleSchedule 0 n).gateCount gc := by
    rw [disentanglingStatePrep_gateCount, disentanglingShuffle_gateCount]; simp
  rw [hA]
  have h := disentanglingShuffle_gateCount_le_poly (m := 0) (n := n) hn gc hK
  simp only [Nat.cast_zero, zero_add] at h
  linarith

/-- **Table I (`A`, cycles)**: `C(A) ∈ O(n² (log n)²)`. -/
theorem table1_A_cycleCount_isBigO (gc : GateCosts) (hlin : HasLinearMcxCost gc) :
    (fun n : ℕ ↦ ((disentanglingStatePrepSchedule n).cycleCount gc : ℝ)) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2) * (Real.log (n : ℝ)) ^ 2 :=
  isBigO_of_le_nat (fun n ↦ by
    have hA : (disentanglingStatePrepSchedule n).cycleCount gc =
        (disentanglingShuffleSchedule 0 n).cycleCount gc := by
      rw [disentanglingStatePrep_cycleCount, disentanglingShuffle_cycleCount]; simp
    have hAg : (disentanglingStatePrepSchedule n).gateCount gc =
        (disentanglingShuffleSchedule 0 n).gateCount gc := by
      rw [disentanglingStatePrep_gateCount, disentanglingShuffle_gateCount]; simp
    rw [hA, hAg]
    exact disentanglingShuffle_cycleCount_le_gateCount 0 n gc)
    (table1_A_gateCount_isBigO gc hlin)

private theorem entanglingShuffle_gateCount_le_disent (m n : ℕ) (gc : GateCosts) :
    (entanglingShuffleSchedule m n).gateCount gc ≤
      (disentanglingShuffleSchedule m n).gateCount gc := by
  rw [entanglingShuffle_gateCount, disentanglingShuffle_gateCount]
  exact Finset.sum_le_sum fun _ _ ↦ Nat.le_add_right _ _

/-- **Table I (`B̃`, gates)**: `G(B̃) ∈ O((m + log n) n² log n)`. -/
theorem table1_BTilde_gateCount_isBigO (gc : GateCosts) (hlin : HasLinearMcxCost gc) :
    (fun p : ℕ × ℕ ↦ ((entanglingShuffleSchedule p.1 p.2).gateCount gc : ℝ)) =O[atTop]
      fun p : ℕ × ℕ ↦ ((p.1 : ℝ) + Real.log (p.2 : ℝ)) * ((p.2 : ℝ) ^ 2) * Real.log (p.2 : ℝ) :=
  isBigO_of_le_nat (fun p ↦ entanglingShuffle_gateCount_le_disent p.1 p.2 gc)
    (table1_B_gateCount_isBigO gc hlin)

/-- **Table I (`B̃`, cycles)**: `C(B̃) ∈ O((m + log n) n² log n)`. -/
theorem table1_BTilde_cycleCount_isBigO (gc : GateCosts) (hlin : HasLinearMcxCost gc) :
    (fun p : ℕ × ℕ ↦ ((entanglingShuffleSchedule p.1 p.2).cycleCount gc : ℝ)) =O[atTop]
      fun p : ℕ × ℕ ↦ ((p.1 : ℝ) + Real.log (p.2 : ℝ)) * ((p.2 : ℝ) ^ 2) * Real.log (p.2 : ℝ) :=
  isBigO_of_le_nat (fun p ↦ entanglingShuffle_cycleCount_le_gateCount p.1 p.2 gc)
    (table1_BTilde_gateCount_isBigO gc hlin)

/-- **Table I (`Ã`, gates)**: `G(Ã) ∈ O(n² (log n)²)`. -/
theorem table1_ATilde_gateCount_isBigO (gc : GateCosts) (hlin : HasLinearMcxCost gc) :
    (fun n : ℕ ↦ ((entanglingStatePrepSchedule n).gateCount gc : ℝ)) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2) * (Real.log (n : ℝ)) ^ 2 :=
  isBigO_of_le_nat (fun n ↦ by
    rw [entanglingStatePrep_gateCount, disentanglingStatePrep_gateCount]
    exact Finset.sum_le_sum fun _ _ ↦ Nat.le_add_right _ _)
    (table1_A_gateCount_isBigO gc hlin)

/-- **Table I (`Ã`, cycles)**: `C(Ã) ∈ O(n² (log n)²)`. -/
theorem table1_ATilde_cycleCount_isBigO (gc : GateCosts) (hlin : HasLinearMcxCost gc) :
    (fun n : ℕ ↦ ((entanglingStatePrepSchedule n).cycleCount gc : ℝ)) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2) * (Real.log (n : ℝ)) ^ 2 :=
  isBigO_of_le_nat (fun n ↦ by
    have hA : (entanglingStatePrepSchedule n).cycleCount gc =
        (entanglingShuffleSchedule 0 n).cycleCount gc := by
      rw [entanglingStatePrep_cycleCount, entanglingShuffle_cycleCount]; simp
    have hAg : (entanglingStatePrepSchedule n).gateCount gc =
        (entanglingShuffleSchedule 0 n).gateCount gc := by
      rw [entanglingStatePrep_gateCount, entanglingShuffle_gateCount]; simp
    rw [hA, hAg]
    exact entanglingShuffle_cycleCount_le_gateCount 0 n gc)
    (table1_ATilde_gateCount_isBigO gc hlin)

/-- **Table I (`C`, gates)**: `G(C) ∈ O(m n² log n)`. -/
theorem table1_C_gateCount_isBigO (gc : GateCosts) (hlin : HasLinearMcxCost gc) :
    (fun p : ℕ × ℕ ↦ ((entanglingLightShuffleSchedule p.1 p.2).gateCount gc : ℝ)) =O[atTop]
      fun p : ℕ × ℕ ↦ (p.1 : ℝ) * ((p.2 : ℝ) ^ 2) * Real.log (p.2 : ℝ) := by
  obtain ⟨K, hK⟩ := hlin
  let C := (gc.h + gc.ry + gc.cry + gc.ch) + (2 * gc.cx + 2 * K)
  rw [isBigO_iff]
  refine ⟨4 * (C : ℝ), eventually_atTop.mpr ⟨(1, 2), fun p hp ↦ ?_⟩⟩
  have hm : 1 ≤ p.1 := hp.1
  have hn : 2 ≤ p.2 := hp.2
  have hlog : 0 ≤ Real.log (p.2 : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p.2))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity),
    entanglingLightShuffle_gateCount, Nat.cast_sum]
  have hterm : ∀ i ∈ Finset.Ico 1 p.2,
      (((shuklaVedulaSchedule i).gateCount gc +
        i * p.1 * (2 * gc.cx + gc.mcx (numBits i + 1)) : ℕ) : ℝ) ≤
      4 * (C : ℝ) * (p.1 : ℝ) * (p.2 : ℝ) * Real.log (p.2 : ℝ) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hin : i < p.2 := (Finset.mem_Ico.mp hi).2
    have hnb_pos : 1 ≤ numBits i := by rw [numBits_eq_log_two_add_one hi1]; omega
    have hnb_real : (numBits i : ℝ) ≤ 4 * Real.log (p.2 : ℝ) := numBits_le_four_mul_log_of_lt hn hin
    have hpart1 := shuklaVedula_gateCount_le gc hi1
    have hm1 : gc.mcx (numBits i + 1) ≤ 2 * K * numBits i := by
      calc gc.mcx (numBits i + 1)
        _ ≤ K * (numBits i + 1) := hK _ (by omega)
        _ ≤ K * (2 * numBits i) := Nat.mul_le_mul_left K (by omega)
        _ = 2 * K * numBits i := by ring
    have hpart2 : i * p.1 * (2 * gc.cx + gc.mcx (numBits i + 1)) ≤
        p.2 * p.1 * ((2 * gc.cx + 2 * K) * numBits i) := by
      refine Nat.mul_le_mul (Nat.mul_le_mul_right _ (le_of_lt hin)) ?_
      have : 2 * gc.cx ≤ 2 * gc.cx * numBits i := Nat.le_mul_of_pos_right _ hnb_pos
      calc 2 * gc.cx + gc.mcx (numBits i + 1)
        _ ≤ 2 * gc.cx * numBits i + 2 * K * numBits i := Nat.add_le_add this hm1
        _ = (2 * gc.cx + 2 * K) * numBits i := by ring
    have hpart1' : (shuklaVedulaSchedule i).gateCount gc ≤
        p.2 * p.1 * ((gc.h + gc.ry + gc.cry + gc.ch) * numBits i) := by
      calc (shuklaVedulaSchedule i).gateCount gc
        _ ≤ numBits i * (gc.h + gc.ry + gc.cry + gc.ch) := hpart1
        _ = 1 * ((gc.h + gc.ry + gc.cry + gc.ch) * numBits i) := by ring
        _ ≤ (p.2 * p.1) * ((gc.h + gc.ry + gc.cry + gc.ch) * numBits i) :=
            Nat.mul_le_mul_right _ (Nat.mul_pos (by omega) (by omega))
    have hnat : (shuklaVedulaSchedule i).gateCount gc +
        i * p.1 * (2 * gc.cx + gc.mcx (numBits i + 1)) ≤ p.2 * p.1 * (C * numBits i) := by
      calc (shuklaVedulaSchedule i).gateCount gc + i * p.1 * (2 * gc.cx + gc.mcx (numBits i + 1))
        _ ≤ p.2 * p.1 * ((gc.h + gc.ry + gc.cry + gc.ch) * numBits i) +
            p.2 * p.1 * ((2 * gc.cx + 2 * K) * numBits i) := Nat.add_le_add hpart1' hpart2
        _ = p.2 * p.1 * (C * numBits i) := by simp only [C]; ring
    have hreal : (((shuklaVedulaSchedule i).gateCount gc +
        i * p.1 * (2 * gc.cx + gc.mcx (numBits i + 1)) : ℕ) : ℝ) ≤
        (p.2 : ℝ) * (p.1 : ℝ) * ((C : ℝ) * (numBits i : ℝ)) := by exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_left hnb_real
      (show 0 ≤ (p.2 : ℝ) * (p.1 : ℝ) * (C : ℝ) by positivity)
    linarith
  calc ∑ i ∈ Finset.Ico 1 p.2,
        (((shuklaVedulaSchedule i).gateCount gc +
          i * p.1 * (2 * gc.cx + gc.mcx (numBits i + 1)) : ℕ) : ℝ)
    _ ≤ ∑ _i ∈ Finset.Ico 1 p.2, (4 * (C : ℝ) * (p.1 : ℝ) * (p.2 : ℝ) * Real.log (p.2 : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Ico 1 p.2).card : ℝ) *
        (4 * (C : ℝ) * (p.1 : ℝ) * (p.2 : ℝ) * Real.log (p.2 : ℝ)) := by simp
    _ ≤ (p.2 : ℝ) * (4 * (C : ℝ) * (p.1 : ℝ) * (p.2 : ℝ) * Real.log (p.2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast sum_Ico_card_le p.2) (by positivity)
    _ = 4 * (C : ℝ) * ((p.1 : ℝ) * ((p.2 : ℝ) ^ 2) * Real.log (p.2 : ℝ)) := by ring

/-- **Table I (`C`, cycles)**: `C(C) ∈ O(m n² log n)`. -/
theorem table1_C_cycleCount_isBigO (gc : GateCosts) (hlin : HasLinearMcxCost gc) :
    (fun p : ℕ × ℕ ↦ ((entanglingLightShuffleSchedule p.1 p.2).cycleCount gc : ℝ)) =O[atTop]
      fun p : ℕ × ℕ ↦ (p.1 : ℝ) * ((p.2 : ℝ) ^ 2) * Real.log (p.2 : ℝ) :=
  isBigO_of_le_nat (fun p ↦ entanglingLightShuffle_cycleCount_le_gateCount p.1 p.2 gc)
    (table1_C_gateCount_isBigO gc hlin)

/-! ### Table II: Asymptotic Resource Scaling of One-Hot Algorithms (`main.tex:674-683`) -/

/-- **Table II (`A_oh`, qubits)**: `Q(A_oh) ∈ O(n log n)`. -/
theorem table2_AOH_qubitCount_isBigO :
    (fun n : ℕ ↦ (qubitCountAOH n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ) := by
  rw [isBigO_iff]
  refine ⟨6, eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog)]
  rw [qubitCountAOH_eq, permWidth_eq]
  simp only [Nat.cast_add, Nat.cast_mul]
  have hcl := clog_two_le_four_mul_log hn
  have h1 := one_le_two_mul_log hn
  have hn1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  nlinarith

/-- **Table II (`Ã_oh`, qubits)**: `Q(Ã_oh) ∈ O(n²)`. -/
theorem table2_ATildeOH_qubitCount_isBigO :
    (fun n : ℕ ↦ (qubitCountATildeOH n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 := by
  rw [isBigO_iff]
  refine ⟨2, eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hcl : Nat.clog 2 n ≤ n := clog_two_le_self n
  have hnat : qubitCountATildeOH n ≤ 2 * (n * n) := by
    rw [qubitCountATildeOH_eq, permWidth_eq, oneHotAncillaQubits_eq]
    have h1 : n * Nat.clog 2 n ≤ n * n := Nat.mul_le_mul_left n hcl
    have h2 : n * (n - 1) / 2 ≤ n * n :=
      le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    omega
  have hreal : (qubitCountATildeOH n : ℝ) ≤ 2 * ((n : ℝ) * (n : ℝ)) := by exact_mod_cast hnat
  linarith

/-- **Table II (`B_oh`, qubits)**: `Q(B_oh) ∈ O((m + log n) n)`. -/
theorem table2_BOH_qubitCount_isBigO :
    (fun p : ℕ × ℕ ↦ (qubitCountBOH p.1 p.2 : ℝ)) =O[atTop]
      fun p : ℕ × ℕ ↦ ((p.1 : ℝ) + Real.log (p.2 : ℝ)) * (p.2 : ℝ) := by
  rw [isBigO_iff]
  refine ⟨6, eventually_atTop.mpr ⟨(0, 2), fun p hp ↦ ?_⟩⟩
  have hn : 2 ≤ p.2 := hp.2
  have hlog : 0 ≤ Real.log (p.2 : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p.2))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) hlog) (Nat.cast_nonneg _))]
  rw [qubitCountBOH_eq, qubitCountAOH_eq, permWidth_eq]
  simp only [Nat.cast_add, Nat.cast_mul]
  have hcl := clog_two_le_four_mul_log hn
  have h1 := one_le_two_mul_log hn
  have hn1 : ((p.2 - 1 : ℕ) : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast Nat.sub_le p.2 1
  nlinarith

/-- **Table II (`B̃_oh`, qubits)**: `Q(B̃_oh) ∈ O((m + n) n)`. -/
theorem table2_BTildeOH_qubitCount_isBigO :
    (fun p : ℕ × ℕ ↦ (qubitCountBTildeOH p.1 p.2 : ℝ)) =O[atTop]
      fun p : ℕ × ℕ ↦ ((p.1 : ℝ) + (p.2 : ℝ)) * (p.2 : ℝ) := by
  rw [isBigO_iff]
  refine ⟨2, Eventually.of_forall fun p ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hcl : Nat.clog 2 p.2 ≤ p.2 := clog_two_le_self p.2
  have hnat : qubitCountBTildeOH p.1 p.2 ≤ 2 * ((p.1 + p.2) * p.2) := by
    rw [qubitCountBTildeOH_eq, qubitCountATildeOH_eq, permWidth_eq, oneHotAncillaQubits_eq]
    have h1 : p.2 * Nat.clog 2 p.2 ≤ p.2 * p.2 := Nat.mul_le_mul_left p.2 hcl
    have h2 : p.2 * (p.2 - 1) / 2 ≤ p.2 * p.2 :=
      le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left p.2 (Nat.sub_le p.2 1))
    have h3 : 2 * ((p.1 + p.2) * p.2) = 2 * (p.2 * p.1) + 2 * (p.2 * p.2) := by ring
    omega
  exact_mod_cast hnat

/-- **Table II (`C_oh`, qubits)**: `Q(C_oh) ∈ O((m + n) n)`. -/
theorem table2_COH_qubitCount_isBigO :
    (fun p : ℕ × ℕ ↦ (qubitCountCOH p.1 p.2 : ℝ)) =O[atTop]
      fun p : ℕ × ℕ ↦ ((p.1 : ℝ) + (p.2 : ℝ)) * (p.2 : ℝ) := by
  refine isBigO_of_le_nat (fun p ↦ ?_) table2_BTildeOH_qubitCount_isBigO
  rw [qubitCountCOH_eq, qubitCountBTildeOH_eq, qubitCountATildeOH_eq]
  omega

/-- **Table II (`V_i`, qubits)**: `Q(V_i) = i ∈ O(i)`. -/
theorem table2_V_qubitCount_isBigO :
    (fun i : ℕ ↦ (i : ℝ)) =O[atTop] fun i : ℕ ↦ (i : ℝ) :=
  isBigO_refl _ _

/-- **Table II (`V_i`, gates)**: `G(V_i) ∈ O(i)`. -/
theorem table2_V_gateCount_isBigO (gc : GateCosts) :
    (fun i : ℕ ↦ ((oneHotPrepSchedule i).gateCount gc : ℝ)) =O[atTop] fun i : ℕ ↦ (i : ℝ) := by
  rw [isBigO_iff]
  refine ⟨((gc.ry + gc.cry + gc.cx : ℕ) : ℝ), eventually_atTop.mpr ⟨1, fun i hi ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hnat : (oneHotPrepSchedule i).gateCount gc ≤ (gc.ry + gc.cry + gc.cx) * i := by
    rw [oneHotPrep_gateCount gc hi]
    have h1 : gc.ry ≤ gc.ry * i := Nat.le_mul_of_pos_right _ hi
    have h2 : (i - 1) * gc.cry ≤ gc.cry * i := by
      calc (i - 1) * gc.cry ≤ i * gc.cry := Nat.mul_le_mul_right _ (Nat.sub_le i 1)
        _ = gc.cry * i := mul_comm _ _
    have h3 : (i - 1) * gc.cx ≤ gc.cx * i := by
      calc (i - 1) * gc.cx ≤ i * gc.cx := Nat.mul_le_mul_right _ (Nat.sub_le i 1)
        _ = gc.cx * i := mul_comm _ _
    have hdist : (gc.ry + gc.cry + gc.cx) * i = gc.ry * i + gc.cry * i + gc.cx * i := by ring
    omega
  exact_mod_cast hnat

/-- **Table II (`V_i`, cycles)**: `C(V_i) ∈ O(i)`. -/
theorem table2_V_cycleCount_isBigO (gc : GateCosts) :
    (fun i : ℕ ↦ ((oneHotPrepSchedule i).cycleCount gc : ℝ)) =O[atTop] fun i : ℕ ↦ (i : ℝ) := by
  refine IsBigO.trans ?_ (table2_V_gateCount_isBigO gc)
  rw [isBigO_iff]
  refine ⟨1, eventually_atTop.mpr ⟨1, fun i hi ↦ ?_⟩⟩
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
    oneHotPrep_cycleCount gc hi, oneHotPrep_gateCount gc hi]

private theorem oneHotDisentanglingShuffle_gateCount_le_poly {m n K : ℕ} (hn : 2 ≤ n)
    (gc : GateCosts) (hK : ∀ k, 1 ≤ k → gc.mcx k ≤ K * k) :
    let C := gc.x + (gc.ry + gc.cry + gc.cx) + (2 * gc.cx + gc.mcx 2) + K
    ((oneHotDisentanglingShuffleSchedule m n).gateCount gc : ℝ) ≤
      4 * (C : ℝ) * ((m : ℝ) + Real.log (n : ℝ)) * ((n : ℝ) ^ 2) := by
  intro C
  rw [oneHotDisentanglingShuffle_gateCount, Nat.cast_sum]
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by linarith [one_le_two_mul_log hn]
  have hclog_le : (permWidth n : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    rw [permWidth_eq]; exact clog_two_le_four_mul_log hn
  have hterm : ∀ i ∈ Finset.Ico 1 n,
      ((hammingWeight i * gc.x + (oneHotPrepSchedule i).gateCount gc +
        i * (permWidth n + m) * (2 * gc.cx + gc.mcx 2) + i * gc.mcx (numBits i) : ℕ) : ℝ) ≤
      4 * (C : ℝ) * ((m : ℝ) + Real.log (n : ℝ)) * (n : ℝ) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hin : i < n := (Finset.mem_Ico.mp hi).2
    have hnb_pos : 1 ≤ numBits i := by rw [numBits_eq_log_two_add_one hi1]; omega
    have hnb_real : (numBits i : ℝ) ≤ 4 * Real.log (n : ℝ) := numBits_le_four_mul_log_of_lt hn hin
    have hi_real : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hin
    have hV : (oneHotPrepSchedule i).gateCount gc ≤ i * (gc.ry + gc.cry + gc.cx) := by
      rw [oneHotPrep_gateCount gc hi1]
      have h1 : gc.ry ≤ i * gc.ry := Nat.le_mul_of_pos_left _ hi1
      have h2 : (i - 1) * gc.cry ≤ i * gc.cry := Nat.mul_le_mul_right _ (Nat.sub_le i 1)
      have h3 : (i - 1) * gc.cx ≤ i * gc.cx := Nat.mul_le_mul_right _ (Nat.sub_le i 1)
      have hdist : i * (gc.ry + gc.cry + gc.cx) = i * gc.ry + i * gc.cry + i * gc.cx := by ring
      omega
    have h1 : hammingWeight i * gc.x ≤ numBits i * gc.x :=
      Nat.mul_le_mul_right _ (hammingWeight_le_numBits i)
    have h4 : i * gc.mcx (numBits i) ≤ i * (K * numBits i) := Nat.mul_le_mul_left i (hK _ hnb_pos)
    have hnat : hammingWeight i * gc.x + (oneHotPrepSchedule i).gateCount gc +
        i * (permWidth n + m) * (2 * gc.cx + gc.mcx 2) + i * gc.mcx (numBits i) ≤
        numBits i * gc.x + i * (gc.ry + gc.cry + gc.cx) +
        i * (permWidth n + m) * (2 * gc.cx + gc.mcx 2) + i * (K * numBits i) := by omega
    have hreal : ((hammingWeight i * gc.x + (oneHotPrepSchedule i).gateCount gc +
        i * (permWidth n + m) * (2 * gc.cx + gc.mcx 2) + i * gc.mcx (numBits i) : ℕ) : ℝ) ≤
        (numBits i : ℝ) * (gc.x : ℝ) + (i : ℝ) * ((gc.ry + gc.cry + gc.cx : ℕ) : ℝ) +
        (i : ℝ) * ((permWidth n : ℝ) + (m : ℝ)) * ((2 * gc.cx + gc.mcx 2 : ℕ) : ℝ) +
        (i : ℝ) * ((K : ℝ) * (numBits i : ℝ)) := by exact_mod_cast hnat
    have hpw_m : (permWidth n : ℝ) + (m : ℝ) ≤ 4 * ((m : ℝ) + Real.log (n : ℝ)) := by linarith
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnb_mn : (numBits i : ℝ) ≤ 4 * ((m : ℝ) + Real.log (n : ℝ)) * (n : ℝ) := by
      have : 4 * Real.log (n : ℝ) ≤ 4 * ((m : ℝ) + Real.log (n : ℝ)) * (n : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      linarith
    have hi_mn : (i : ℝ) ≤ 4 * ((m : ℝ) + Real.log (n : ℝ)) * (n : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have ht1 : (numBits i : ℝ) * (gc.x : ℝ) ≤
        4 * (gc.x : ℝ) * ((m : ℝ) + Real.log (n : ℝ)) * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hnb_mn (Nat.cast_nonneg (α := ℝ) gc.x)
      linarith
    have ht2 : (i : ℝ) * ((gc.ry + gc.cry + gc.cx : ℕ) : ℝ) ≤
        4 * ((gc.ry + gc.cry + gc.cx : ℕ) : ℝ) * ((m : ℝ) + Real.log (n : ℝ)) * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hi_mn
        (Nat.cast_nonneg (α := ℝ) (gc.ry + gc.cry + gc.cx))
      linarith
    have ht3 : (i : ℝ) * ((permWidth n : ℝ) + (m : ℝ)) * ((2 * gc.cx + gc.mcx 2 : ℕ) : ℝ) ≤
        4 * ((2 * gc.cx + gc.mcx 2 : ℕ) : ℝ) * ((m : ℝ) + Real.log (n : ℝ)) * (n : ℝ) := by
      have ha : (i : ℝ) * ((permWidth n : ℝ) + (m : ℝ)) ≤
          (n : ℝ) * (4 * ((m : ℝ) + Real.log (n : ℝ))) :=
        mul_le_mul hi_real hpw_m (by positivity) (by positivity)
      have hb := mul_le_mul_of_nonneg_right ha
        (show 0 ≤ ((2 * gc.cx + gc.mcx 2 : ℕ) : ℝ) by positivity)
      linarith
    have ht4 : (i : ℝ) * ((K : ℝ) * (numBits i : ℝ)) ≤
        4 * (K : ℝ) * ((m : ℝ) + Real.log (n : ℝ)) * (n : ℝ) := by
      have ha : (i : ℝ) * (numBits i : ℝ) ≤ (n : ℝ) * (4 * Real.log (n : ℝ)) :=
        mul_le_mul hi_real hnb_real (by positivity) (by positivity)
      have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ (K : ℝ) by positivity)
      have hm_nn : 0 ≤ 4 * (K : ℝ) * (m : ℝ) * (n : ℝ) := by positivity
      linarith
    have hC : (C : ℝ) = (gc.x : ℝ) + ((gc.ry + gc.cry + gc.cx : ℕ) : ℝ) +
        ((2 * gc.cx + gc.mcx 2 : ℕ) : ℝ) + (K : ℝ) := by
      simp only [C]; push_cast; ring
    rw [hC]
    linarith
  calc ∑ i ∈ Finset.Ico 1 n,
        ((hammingWeight i * gc.x + (oneHotPrepSchedule i).gateCount gc +
          i * (permWidth n + m) * (2 * gc.cx + gc.mcx 2) + i * gc.mcx (numBits i) : ℕ) : ℝ)
    _ ≤ ∑ _i ∈ Finset.Ico 1 n, (4 * (C : ℝ) * ((m : ℝ) + Real.log (n : ℝ)) * (n : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Ico 1 n).card : ℝ) *
          (4 * (C : ℝ) * ((m : ℝ) + Real.log (n : ℝ)) * (n : ℝ)) := by simp
    _ ≤ (n : ℝ) * (4 * (C : ℝ) * ((m : ℝ) + Real.log (n : ℝ)) * (n : ℝ)) := by
        refine mul_le_mul_of_nonneg_right (by exact_mod_cast sum_Ico_card_le n) ?_
        have : 0 ≤ Real.log (n : ℝ) := by linarith
        positivity
    _ = 4 * (C : ℝ) * ((m : ℝ) + Real.log (n : ℝ)) * ((n : ℝ) ^ 2) := by ring

/-- **Table II (`B_oh`, gates)**: `G(B_oh) ∈ O((m + log n) n²)`. -/
theorem table2_BOH_gateCount_isBigO (gc : GateCosts) (hlin : HasLinearMcxCost gc) :
    (fun p : ℕ × ℕ ↦ ((oneHotDisentanglingShuffleSchedule p.1 p.2).gateCount gc : ℝ)) =O[atTop]
      fun p : ℕ × ℕ ↦ ((p.1 : ℝ) + Real.log (p.2 : ℝ)) * ((p.2 : ℝ) ^ 2) := by
  obtain ⟨K, hK⟩ := hlin
  let C := gc.x + (gc.ry + gc.cry + gc.cx) + (2 * gc.cx + gc.mcx 2) + K
  rw [isBigO_iff]
  refine ⟨4 * (C : ℝ), eventually_atTop.mpr ⟨(0, 2), fun p hp ↦ ?_⟩⟩
  have hn : 2 ≤ p.2 := hp.2
  have hlog : 0 ≤ Real.log (p.2 : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p.2))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have h := oneHotDisentanglingShuffle_gateCount_le_poly (m := p.1) (n := p.2) hn gc hK
  linarith

/-- **Table II (`B_oh`, cycles)**: `C(B_oh) ∈ O((m + log n) n²)`. -/
theorem table2_BOH_cycleCount_isBigO (gc : GateCosts) (hlin : HasLinearMcxCost gc) :
    (fun p : ℕ × ℕ ↦ ((oneHotDisentanglingShuffleSchedule p.1 p.2).cycleCount gc : ℝ)) =O[atTop]
      fun p : ℕ × ℕ ↦ ((p.1 : ℝ) + Real.log (p.2 : ℝ)) * ((p.2 : ℝ) ^ 2) :=
  isBigO_of_le_nat (fun p ↦ oneHotDisentanglingShuffle_cycleCount_le_gateCount p.1 p.2 gc)
    (table2_BOH_gateCount_isBigO gc hlin)

/-- **Table II (`A_oh`, gates)**: `G(A_oh) ∈ O(n² log n)`. -/
theorem table2_AOH_gateCount_isBigO (gc : GateCosts) (hlin : HasLinearMcxCost gc) :
    (fun n : ℕ ↦ ((oneHotDisentanglingStatePrepSchedule n).gateCount gc : ℝ)) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2) * Real.log (n : ℝ) := by
  obtain ⟨K, hK⟩ := hlin
  let C := gc.x + (gc.ry + gc.cry + gc.cx) + (2 * gc.cx + gc.mcx 2) + K
  rw [isBigO_iff]
  refine ⟨4 * (C : ℝ), eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hA : (oneHotDisentanglingStatePrepSchedule n).gateCount gc =
      (oneHotDisentanglingShuffleSchedule 0 n).gateCount gc := by
    rw [oneHotDisentanglingStatePrep_gateCount, oneHotDisentanglingShuffle_gateCount]; simp
  rw [hA]
  have h := oneHotDisentanglingShuffle_gateCount_le_poly (m := 0) (n := n) hn gc hK
  simp only [Nat.cast_zero, zero_add] at h
  linarith

/-- **Table II (`A_oh`, cycles)**: `C(A_oh) ∈ O(n² log n)`. -/
theorem table2_AOH_cycleCount_isBigO (gc : GateCosts) (hlin : HasLinearMcxCost gc) :
    (fun n : ℕ ↦ ((oneHotDisentanglingStatePrepSchedule n).cycleCount gc : ℝ)) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2) * Real.log (n : ℝ) :=
  isBigO_of_le_nat (fun n ↦ by
    have hA : (oneHotDisentanglingStatePrepSchedule n).cycleCount gc =
        (oneHotDisentanglingShuffleSchedule 0 n).cycleCount gc := by
      rw [oneHotDisentanglingStatePrep_cycleCount, oneHotDisentanglingShuffle_cycleCount]; simp
    have hAg : (oneHotDisentanglingStatePrepSchedule n).gateCount gc =
        (oneHotDisentanglingShuffleSchedule 0 n).gateCount gc := by
      rw [oneHotDisentanglingStatePrep_gateCount, oneHotDisentanglingShuffle_gateCount]; simp
    rw [hA, hAg]
    exact oneHotDisentanglingShuffle_cycleCount_le_gateCount 0 n gc)
    (table2_AOH_gateCount_isBigO gc hlin)

private theorem oneHotEntanglingShuffle_gateCount_le_disent (m n : ℕ) (gc : GateCosts) :
    (oneHotEntanglingShuffleSchedule m n).gateCount gc ≤
      (oneHotDisentanglingShuffleSchedule m n).gateCount gc := by
  rw [oneHotEntanglingShuffle_gateCount, oneHotDisentanglingShuffle_gateCount]
  exact Finset.sum_le_sum fun _ _ ↦ Nat.le_add_right _ _

/-- **Table II (`B̃_oh`, gates)**: `G(B̃_oh) ∈ O((m + log n) n²)`. -/
theorem table2_BTildeOH_gateCount_isBigO (gc : GateCosts) (hlin : HasLinearMcxCost gc) :
    (fun p : ℕ × ℕ ↦ ((oneHotEntanglingShuffleSchedule p.1 p.2).gateCount gc : ℝ)) =O[atTop]
      fun p : ℕ × ℕ ↦ ((p.1 : ℝ) + Real.log (p.2 : ℝ)) * ((p.2 : ℝ) ^ 2) :=
  isBigO_of_le_nat (fun p ↦ oneHotEntanglingShuffle_gateCount_le_disent p.1 p.2 gc)
    (table2_BOH_gateCount_isBigO gc hlin)

/-- **Table II (`B̃_oh`, cycles)**: `C(B̃_oh) ∈ O((m + log n) n²)`. -/
theorem table2_BTildeOH_cycleCount_isBigO (gc : GateCosts) (hlin : HasLinearMcxCost gc) :
    (fun p : ℕ × ℕ ↦ ((oneHotEntanglingShuffleSchedule p.1 p.2).cycleCount gc : ℝ)) =O[atTop]
      fun p : ℕ × ℕ ↦ ((p.1 : ℝ) + Real.log (p.2 : ℝ)) * ((p.2 : ℝ) ^ 2) :=
  isBigO_of_le_nat (fun p ↦ oneHotEntanglingShuffle_cycleCount_le_gateCount p.1 p.2 gc)
    (table2_BTildeOH_gateCount_isBigO gc hlin)

/-- **Table II (`Ã_oh`, gates)**: `G(Ã_oh) ∈ O(n² log n)`. -/
theorem table2_ATildeOH_gateCount_isBigO (gc : GateCosts) (hlin : HasLinearMcxCost gc) :
    (fun n : ℕ ↦ ((oneHotEntanglingStatePrepSchedule n).gateCount gc : ℝ)) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2) * Real.log (n : ℝ) :=
  isBigO_of_le_nat (fun n ↦ by
    rw [oneHotEntanglingStatePrep_gateCount, oneHotDisentanglingStatePrep_gateCount]
    exact Finset.sum_le_sum fun _ _ ↦ Nat.le_add_right _ _)
    (table2_AOH_gateCount_isBigO gc hlin)

/-- **Table II (`Ã_oh`, cycles)**: `C(Ã_oh) ∈ O(n² log n)`. -/
theorem table2_ATildeOH_cycleCount_isBigO (gc : GateCosts) (hlin : HasLinearMcxCost gc) :
    (fun n : ℕ ↦ ((oneHotEntanglingStatePrepSchedule n).cycleCount gc : ℝ)) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2) * Real.log (n : ℝ) :=
  isBigO_of_le_nat (fun n ↦ by
    have hA : (oneHotEntanglingStatePrepSchedule n).cycleCount gc =
        (oneHotEntanglingShuffleSchedule 0 n).cycleCount gc := by
      rw [oneHotEntanglingStatePrep_cycleCount, oneHotEntanglingShuffle_cycleCount]; simp
    have hAg : (oneHotEntanglingStatePrepSchedule n).gateCount gc =
        (oneHotEntanglingShuffleSchedule 0 n).gateCount gc := by
      rw [oneHotEntanglingStatePrep_gateCount, oneHotEntanglingShuffle_gateCount]; simp
    rw [hA, hAg]
    exact oneHotEntanglingShuffle_cycleCount_le_gateCount 0 n gc)
    (table2_ATildeOH_gateCount_isBigO gc hlin)

/-- **Table II (`C_oh`, gates)**: `G(C_oh) ∈ O(m n²)` (holds for any `gc : GateCosts`, since all
controlled swaps use only Toffoli `C²X`). -/
theorem table2_COH_gateCount_isBigO (gc : GateCosts) :
    (fun p : ℕ × ℕ ↦ ((oneHotEntanglingLightShuffleSchedule p.1 p.2).gateCount gc : ℝ)) =O[atTop]
      fun p : ℕ × ℕ ↦ (p.1 : ℝ) * ((p.2 : ℝ) ^ 2) := by
  let C := (gc.ry + gc.cry + gc.cx) + (2 * gc.cx + gc.mcx 2)
  rw [isBigO_iff]
  refine ⟨(C : ℝ), eventually_atTop.mpr ⟨(1, 1), fun p hp ↦ ?_⟩⟩
  have hm : 1 ≤ p.1 := hp.1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hnat : (oneHotEntanglingLightShuffleSchedule p.1 p.2).gateCount gc ≤
      C * (p.1 * (p.2 * p.2)) := by
    rw [oneHotEntanglingLightShuffle_gateCount]
    calc ∑ i ∈ Finset.Ico 1 p.2,
          ((oneHotPrepSchedule i).gateCount gc + i * p.1 * (2 * gc.cx + gc.mcx 2))
      _ ≤ ∑ i ∈ Finset.Ico 1 p.2, (i * p.1 * C) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
          have hV : (oneHotPrepSchedule i).gateCount gc ≤ i * (gc.ry + gc.cry + gc.cx) := by
            rw [oneHotPrep_gateCount gc hi1]
            have h1 : gc.ry ≤ i * gc.ry := Nat.le_mul_of_pos_left _ hi1
            have h2 : (i - 1) * gc.cry ≤ i * gc.cry := Nat.mul_le_mul_right _ (Nat.sub_le i 1)
            have h3 : (i - 1) * gc.cx ≤ i * gc.cx := Nat.mul_le_mul_right _ (Nat.sub_le i 1)
            have hdist :
                i * (gc.ry + gc.cry + gc.cx) = i * gc.ry + i * gc.cry + i * gc.cx := by ring
            omega
          have hVm : i * (gc.ry + gc.cry + gc.cx) ≤ i * p.1 * (gc.ry + gc.cry + gc.cx) :=
            Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hm)
          have hdist : i * p.1 * C = i * p.1 * (gc.ry + gc.cry + gc.cx) +
              i * p.1 * (2 * gc.cx + gc.mcx 2) := by simp only [C]; ring
          omega
      _ = (∑ i ∈ Finset.Ico 1 p.2, i) * (p.1 * C) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ ≤ (p.2 * p.2) * (p.1 * C) := Nat.mul_le_mul_right _ (sum_Ico_id_le_sq p.2)
      _ = C * (p.1 * (p.2 * p.2)) := by ring
  have hreal : ((oneHotEntanglingLightShuffleSchedule p.1 p.2).gateCount gc : ℝ) ≤
      (C : ℝ) * ((p.1 : ℝ) * ((p.2 : ℝ) * (p.2 : ℝ))) := by exact_mod_cast hnat
  linarith

/-- **Table II (`C_oh`, cycles)**: `C(C_oh) ∈ O(m n²)`. -/
theorem table2_COH_cycleCount_isBigO (gc : GateCosts) :
    (fun p : ℕ × ℕ ↦ ((oneHotEntanglingLightShuffleSchedule p.1 p.2).cycleCount gc : ℝ)) =O[atTop]
      fun p : ℕ × ℕ ↦ (p.1 : ℝ) * ((p.2 : ℝ) ^ 2) :=
  isBigO_of_le_nat (fun p ↦ oneHotEntanglingLightShuffle_cycleCount_le_gateCount p.1 p.2 gc)
    (table2_COH_gateCount_isBigO gc)

/-! ### Non-Degenerate Joint-Hypothesis Non-Vacuity Witness (`n = 3, m = 2`) -/

/-- Non-trivial unit-norm 2-qubit product data state on `n = 3` subregisters:
`ψ 0 = |00⟩`, `ψ 1 = (|01⟩ + |10⟩) / √2` (entangled Bell state), `ψ 2 = |11⟩`. -/
noncomputable def witnessDataState : Fin 3 → Qubits 2
  | ⟨0, _⟩ => ket (fun _ ↦ false)
  | ⟨1, _⟩ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      (ket (fun r : Fin 2 ↦ decide (r.val = 1)) + ket (fun r : Fin 2 ↦ decide (r.val = 0)))
  | ⟨2, _⟩ => ket (fun _ ↦ true)

/-- **Joint non-vacuity witness**: On non-trivial intended-domain parameters `n = 3`, `m = 2`,
the concrete product state `witnessDataState` (with distinct subregister states including a Bell
superposition), and the physically grounded borrowed-ancilla cost model
`gc := borrowedGateCosts unitGateCosts`, all hypotheses of Theorem 2, Corollaries 3–6, the five
one-hot variants, borrowed-ancilla availability, and linear `C^k X` scaling hold simultaneously. -/
theorem nonvacuity_quantumFisherYates_witness :
    let gc := borrowedGateCosts unitGateCosts
    (1 ≤ (3 : ℕ)) ∧ (3 ≤ (3 : ℕ)) ∧ (HasLinearMcxCost gc) ∧
    (witnessDataState 0 ≠ witnessDataState 1) ∧
    (witnessDataState 1 ≠ witnessDataState 2) ∧
    (disentanglingShuffleSchedule 2 3).IsValid ∧
    (entanglingShuffleSchedule 2 3).IsValid ∧
    (entanglingLightShuffleSchedule 2 3).IsValid ∧
    (oneHotDisentanglingShuffleSchedule 2 3).IsValid ∧
    (oneHotEntanglingShuffleSchedule 2 3).IsValid ∧
    (oneHotEntanglingLightShuffleSchedule 2 3).IsValid ∧
    Orthonormal ℂ (entanglingAncillaKet 3) ∧
    Orthonormal ℂ (oneHotEntanglingAncillaKet 3) ∧
    (disentanglingShuffleSchedule 2 3).toCircuit.eval
        (tensorQubits (tensorQubits (ket (fun _ ↦ false)) (ket (fun _ ↦ false)))
          (prodBlocksState witnessDataState)) =
      (((Real.sqrt ((3 : ℕ).factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin 3),
          tensorQubits (tensorQubits (permKet 3 σ) (ket (fun _ ↦ false)))
            (prodBlocksState (fun k ↦ witnessDataState (σ⁻¹ k))) ∧
    (entanglingShuffleSchedule 2 3).toCircuit.eval
        (tensorQubits (tensorQubits (ket (fun _ ↦ false)) (ket (fun _ ↦ false)))
          (prodBlocksState witnessDataState)) =
      (((Real.sqrt ((3 : ℕ).factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin 3),
          tensorQubits (tensorQubits (permKet 3 σ) (entanglingAncillaKet 3 σ))
            (prodBlocksState (fun k ↦ witnessDataState (σ⁻¹ k))) ∧
    (entanglingLightShuffleSchedule 2 3).toCircuit.eval
        (tensorQubits (ket (fun _ ↦ false)) (prodBlocksState witnessDataState)) =
      (((Real.sqrt ((3 : ℕ).factorial : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ σ : Equiv.Perm (Fin 3),
          tensorQubits (entanglingAncillaKet 3 σ)
            (prodBlocksState (fun k ↦ witnessDataState (σ⁻¹ k))) := by
  intro gc
  have hne01 : witnessDataState 0 ≠ witnessDataState 1 := by
    intro h
    have h0 := congrArg (fun v : Qubits 2 ↦ v.ofLp (fun _ ↦ false)) h
    have hne1 : (fun _ : Fin 2 ↦ false) ≠ (fun r : Fin 2 ↦ decide (r.val = 1)) := fun hf ↦ by
      have := congrFun hf ⟨1, by omega⟩
      simp at this
    have hne2 : (fun _ : Fin 2 ↦ false) ≠ (fun r : Fin 2 ↦ decide (r = 0)) := fun hf ↦ by
      have := congrFun hf ⟨0, by omega⟩
      simp at this
    simp [witnessDataState, ket, hne1, hne2] at h0
  have hne12 : witnessDataState 1 ≠ witnessDataState 2 := by
    intro h
    have h0 := congrArg (fun v : Qubits 2 ↦ v.ofLp (fun _ ↦ true)) h
    have hne1 : (fun _ : Fin 2 ↦ true) ≠ (fun r : Fin 2 ↦ decide (r.val = 1)) := fun hf ↦ by
      have := congrFun hf ⟨0, by omega⟩
      simp at this
    have hne2 : (fun _ : Fin 2 ↦ true) ≠ (fun r : Fin 2 ↦ decide (r = 0)) := fun hf ↦ by
      have := congrFun hf ⟨1, by omega⟩
      simp at this
    simp [witnessDataState, ket, hne1, hne2] at h0
  exact ⟨by decide, by decide, hasLinearMcxCost_borrowedGateCosts unitGateCosts,
    hne01, hne12,
    disentanglingShuffleSchedule_isValid 2 3,
    entanglingShuffleSchedule_isValid 2 3,
    entanglingLightShuffleSchedule_isValid 2 3,
    oneHotDisentanglingShuffleSchedule_isValid 2 3,
    oneHotEntanglingShuffleSchedule_isValid 2 3,
    oneHotEntanglingLightShuffleSchedule_isValid 2 3,
    orthonormal_entanglingAncillaKet 3,
    orthonormal_oneHotEntanglingAncillaKet 3,
    theorem_disentanglingShuffle_correct (by decide) witnessDataState,
    corollary_entanglingShuffle_correct (by decide) witnessDataState,
    corollary_entanglingLightShuffle_correct (by decide) witnessDataState⟩

end

end Papers.arxiv_2504_17965
