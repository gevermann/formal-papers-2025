module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lily Erickson, "Mage: Cracking Elliptic
   Curve Cryptography with Cross-Axis Transformers", arXiv:2512.12483,
   https://arxiv.org/abs/2512.12483. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2512_12483.BirthdayAndMultiTarget
public import Papers.arxiv_2512_12483.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring

/-!
# Cycle Complexity Scaling and Practical Breakpoint Analysis (`arXiv:2512.12483`)

Formalizes the quantitative tables and scaling calculations in Sections 4, 5, and 6 (Tables 2–4,
6, and 7) of Lily Erickson,
*Mage: Cracking Elliptic Curve Cryptography with Cross-Axis Transformers* (`arXiv:2512.12483`),
including verified cycle summaries, Cross-Axis Attention savings (`cat_attention_savings_bounds`),
and standard-Lean-axioms refutations and sharp repaired bounds for the numerical discrepancies in
Tables 4, 6, 7, and Section 6 (`table4_nist_cycles_discrepancy`, `table4_keyspace_discrepancy`,
`single_target_half_cycles_refutes_100`, `multi_target_half_cycles_refutes_100`,
`table7_population_product_refutation`, `table7_quintillion_prob_refutation`,
`section6_sextillion_prob_refutation`, and `section6_trillion_storage_exact`).
-/

public section

namespace Papers.arxiv_2512_12483

/-! ### Section 4 & 5.1: Tables 2–3 and Cross-Axis Attention Savings (`main.tex:248-294`, `382`) -/

/-- Table 2 (`main.tex:263-265`): exact bounds confirming `multCyclesPerKeypair ≈ 4.04 * 10^6`,
`sqrCyclesPerKeypair ≈ 7.05 * 10^5`, and `totalKeygenCycles ≈ 4.75 * 10^6`. -/
theorem table2_cycle_bounds :
    (404 / 100 : ℝ) * (10 : ℝ) ^ 6 < (multCyclesPerKeypair : ℝ) ∧
      (multCyclesPerKeypair : ℝ) < (405 / 100 : ℝ) * (10 : ℝ) ^ 6 ∧
      (705 / 100 : ℝ) * (10 : ℝ) ^ 5 < (sqrCyclesPerKeypair : ℝ) ∧
      (sqrCyclesPerKeypair : ℝ) < (706 / 100 : ℝ) * (10 : ℝ) ^ 5 ∧
      (474 / 100 : ℝ) * (10 : ℝ) ^ 6 < (totalKeygenCycles : ℝ) ∧
      (totalKeygenCycles : ℝ) < (475 / 100 : ℝ) * (10 : ℝ) ^ 6 := by
  rw [multCyclesPerKeypair_eq, sqrCyclesPerKeypair_eq, totalKeygenCycles_eq]
  norm_num

/-- Table 3 (`main.tex:285-291`): exact bounds confirming `bf16MemMultiplier ≈ 0.27` and
`catCyclesPerKeypair ≈ 6.84 * 10^9`, alongside exact `llamaCyclesPerKeypair = 4.15625 * 10^24`. -/
theorem table3_cycle_bounds :
    (27 / 100 : ℝ) < bf16MemMultiplier ∧ bf16MemMultiplier < (28 / 100 : ℝ) ∧
      (683 / 100 : ℝ) * (10 : ℝ) ^ 9 < catCyclesPerKeypair ∧
      catCyclesPerKeypair < (684 / 100 : ℝ) * (10 : ℝ) ^ 9 ∧
      llamaCyclesPerKeypair = (415625 / 100000 : ℝ) * (10 : ℝ) ^ 24 := by
  rw [bf16MemMultiplier_eq, catCyclesPerKeypair_eq, llamaCyclesPerKeypair_eq]
  norm_num

/-- Section 5.1 (`main.tex:382`): Cross-Axis Attention relative FLOP reduction
`1 - 24.85 / 37.23` lies strictly between `33.25%` and `33.26%`. -/
theorem cat_attention_savings_bounds :
    (3325 / 10000 : ℝ) < 1 - (2485 / 3723 : ℝ) ∧ 1 - (2485 / 3723 : ℝ) < (3326 / 10000 : ℝ) := by
  norm_num

/-! ### Section 5: Table 4 Exact Bounds and Discrepancies (`main.tex:307-325`) -/

private lemma two_pow_128_tight_bounds :
    (3402823 / 1000000 : ℝ) * (10 : ℝ) ^ 38 < (2 : ℝ) ^ 128 ∧
      (2 : ℝ) ^ 128 < (3402824 / 1000000 : ℝ) * (10 : ℝ) ^ 38 := by
  constructor <;> norm_num

private lemma secp256r1Keyspace_cast_eq_sq :
    (secp256r1Keyspace : ℝ) = ((2 : ℝ) ^ 128) ^ 2 := by
  have h : secp256r1Keyspace = (2 ^ 128) ^ 2 := by
    rw [secp256r1Keyspace_eq_two_pow, ← pow_mul]
  exact_mod_cast h

private lemma nistResistanceCycles_cast_eq :
    (nistResistanceCycles : ℝ) = (2 : ℝ) ^ 128 * 1169 := by
  exact_mod_cast nistResistanceCycles_eq

private lemma secp256r1Keyspace_tight_bounds :
    (115792 / 100000 : ℝ) * (10 : ℝ) ^ 77 < (secp256r1Keyspace : ℝ) ∧
      (secp256r1Keyspace : ℝ) < (115793 / 100000 : ℝ) * (10 : ℝ) ^ 77 := by
  obtain ⟨hlo, hhi⟩ := two_pow_128_tight_bounds
  rw [secp256r1Keyspace_cast_eq_sq]
  constructor
  · have hsq : ((3402823 / 1000000 : ℝ) * (10 : ℝ) ^ 38) ^ 2 < ((2 : ℝ) ^ 128) ^ 2 := by
      nlinarith
    have hnum :
        (115792 / 100000 : ℝ) * (10 : ℝ) ^ 77 <
          ((3402823 / 1000000 : ℝ) * (10 : ℝ) ^ 38) ^ 2 := by
      norm_num
    linarith
  · have hsq : ((2 : ℝ) ^ 128) ^ 2 < ((3402824 / 1000000 : ℝ) * (10 : ℝ) ^ 38) ^ 2 := by
      nlinarith
    have hnum :
        ((3402824 / 1000000 : ℝ) * (10 : ℝ) ^ 38) ^ 2 <
          (115793 / 100000 : ℝ) * (10 : ℝ) ^ 77 := by
      norm_num
    linarith

/-- Table 4 (`main.tex:316`): NIST 128-bit resistance `2 ^ 128` lies between `3.40 * 10 ^ 38`
and `3.41 * 10 ^ 38`. -/
theorem nistSecurityOps_bounds :
    (340 / 100 : ℝ) * (10 : ℝ) ^ 38 < (nistSecurityOps : ℝ) ∧
      (nistSecurityOps : ℝ) < (341 / 100 : ℝ) * (10 : ℝ) ^ 38 := by
  rw [nistSecurityOps_eq]
  push_cast
  obtain ⟨hlo, hhi⟩ := two_pow_128_tight_bounds
  constructor <;> linarith

/-- Table 4 (`main.tex:317`, `main.tex:374`): `nistResistanceCycles = 2 ^ 128 * 1169` lies between
`3.97 * 10 ^ 41` and `3.98 * 10 ^ 41`, refuting the printed product `3.4 * 10 ^ 41`. -/
theorem table4_nist_cycles_discrepancy :
    (397 / 100 : ℝ) * (10 : ℝ) ^ 41 < (nistResistanceCycles : ℝ) ∧
      (nistResistanceCycles : ℝ) < (398 / 100 : ℝ) * (10 : ℝ) ^ 41 ∧
      (34 / 10 : ℝ) * (10 : ℝ) ^ 41 < (nistResistanceCycles : ℝ) := by
  rw [nistResistanceCycles_eq]
  push_cast
  obtain ⟨hlo, hhi⟩ := two_pow_128_tight_bounds
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Table 4 (`main.tex:319`): `secp256r1Keyspace = 256 ^ 32` lies between `1.157 * 10 ^ 77` and
`1.158 * 10 ^ 77`, refuting the printed figure `1.57 * 10 ^ 77`. -/
theorem table4_keyspace_discrepancy :
    (1157 / 1000 : ℝ) * (10 : ℝ) ^ 77 < (secp256r1Keyspace : ℝ) ∧
      (secp256r1Keyspace : ℝ) < (1158 / 1000 : ℝ) * (10 : ℝ) ^ 77 ∧
      (secp256r1Keyspace : ℝ) < (157 / 100 : ℝ) * (10 : ℝ) ^ 77 := by
  obtain ⟨hlo, hhi⟩ := secp256r1Keyspace_tight_bounds
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Table 4 (`main.tex:320-322`): corrected full-keyspace CPU cycle bounds using exact `256 ^ 32`
and Table 2–3 per-keypair costs:
- keypair generation: `(5.49, 5.50) * 10 ^ 83` (printed `7.46 * 10 ^ 83`),
- CAT memorization: `(7.91, 7.92) * 10 ^ 86` (printed `1.07 * 10 ^ 87`),
- LLaMA-3 405B memorization: `(4.81, 4.82) * 10 ^ 101` (printed `6.53 * 10 ^ 101`). -/
theorem table4_full_keyspace_cycles_bounds :
    ((549 / 100 : ℝ) * (10 : ℝ) ^ 83 < (secp256r1Keyspace : ℝ) * (totalKeygenCycles : ℝ) ∧
        (secp256r1Keyspace : ℝ) * (totalKeygenCycles : ℝ) < (550 / 100 : ℝ) * (10 : ℝ) ^ 83) ∧
      ((791 / 100 : ℝ) * (10 : ℝ) ^ 86 < (secp256r1Keyspace : ℝ) * catCyclesPerKeypair ∧
        (secp256r1Keyspace : ℝ) * catCyclesPerKeypair < (792 / 100 : ℝ) * (10 : ℝ) ^ 86) ∧
      ((481 / 100 : ℝ) * (10 : ℝ) ^ 101 < (secp256r1Keyspace : ℝ) * llamaCyclesPerKeypair ∧
        (secp256r1Keyspace : ℝ) * llamaCyclesPerKeypair < (482 / 100 : ℝ) * (10 : ℝ) ^ 101) := by
  obtain ⟨hlo, hhi⟩ := secp256r1Keyspace_tight_bounds
  rw [totalKeygenCycles_eq, catCyclesPerKeypair_eq, llamaCyclesPerKeypair_eq]
  push_cast
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-! ### Table 6 & Section 6 (`main.tex:363-380`, `402`): Square-Root-of-Cycles Discrepancy -/

/-- Dimensional scaling identity explaining the Table 6 (`main.tex:376-377`) discrepancy:
for any keyspace size `a > 0` and per-keypair cycle cost `c > 1`, taking `√(a * c)` underestimates
the cost `√a * c` of memorizing `√a` keys by an exact factor of `√c`. -/
theorem sqrt_total_cycles_lt_sqrt_keys_mul_cycles {a c : ℝ} (ha : 0 < a) (hc : 1 < c) :
    Real.sqrt (a * c) = Real.sqrt a * c / Real.sqrt c ∧
      Real.sqrt (a * c) < Real.sqrt a * c := by
  have hc0 : 0 < c := lt_trans zero_lt_one hc
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  have hsc_gt1 : 1 < Real.sqrt c := by
    rw [Real.lt_sqrt zero_le_one]
    linarith
  have hsa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hEq : Real.sqrt (a * c) = Real.sqrt a * c / Real.sqrt c := by
    rw [Real.sqrt_mul ha.le, eq_div_iff (ne_of_gt hsc_pos)]
    calc
      Real.sqrt a * Real.sqrt c * Real.sqrt c = Real.sqrt a * (Real.sqrt c * Real.sqrt c) := by
        ring
      _ = Real.sqrt a * c := by rw [Real.mul_self_sqrt hc0.le]
  refine ⟨hEq, ?_⟩
  rw [Real.sqrt_mul ha.le]
  have hlt : Real.sqrt c < c := by
    nlinarith [Real.mul_self_sqrt hc0.le]
  exact mul_lt_mul_of_pos_left hlt hsa_pos

/-- Refutation of Section 6 (`main.tex:402`) under single-target `50%` compromise: memorizing
enough `secp256r1` keys to achieve `m / secp256r1Keyspace ≥ 1 / 2` requires strictly more than
`10 ^ 44` times `nistResistanceCycles` (not `100` times). -/
theorem single_target_half_cycles_refutes_100 {m : ℝ}
    (hhalf : (1 / 2 : ℝ) ≤ m / (secp256r1Keyspace : ℝ)) :
    (10 : ℝ) ^ 44 * (nistResistanceCycles : ℝ) < m * catCyclesPerKeypair ∧
      100 * (nistResistanceCycles : ℝ) < m * catCyclesPerKeypair := by
  have ha_pos : (0 : ℝ) < (secp256r1Keyspace : ℝ) := by
    exact_mod_cast secp256r1Keyspace_pos
  have hm_ge : (secp256r1Keyspace : ℝ) / 2 ≤ m := by
    have hmul := mul_le_mul_of_nonneg_right hhalf ha_pos.le
    rw [div_mul_cancel₀ _ (ne_of_gt ha_pos)] at hmul
    linarith
  obtain ⟨hu_lo, _⟩ := two_pow_128_tight_bounds
  have hu_pos : (0 : ℝ) < (2 : ℝ) ^ 128 := by positivity
  rw [catCyclesPerKeypair_eq, nistResistanceCycles_cast_eq]
  have h1 : (10 : ℝ) ^ 44 * ((2 : ℝ) ^ 128 * 1169) < (secp256r1Keyspace : ℝ) / 2 * 6835937500 := by
    rw [secp256r1Keyspace_cast_eq_sq, sq]
    have hcoeff : (10 : ℝ) ^ 44 * 1169 < (2 : ℝ) ^ 128 / 2 * 6835937500 := by linarith
    have hmul := mul_lt_mul_of_pos_left hcoeff hu_pos
    linarith
  have h2 : (secp256r1Keyspace : ℝ) / 2 * 6835937500 ≤ m * 6835937500 := by linarith
  have hmain : (10 : ℝ) ^ 44 * ((2 : ℝ) ^ 128 * 1169) < m * 6835937500 := lt_of_lt_of_le h1 h2
  refine ⟨hmain, ?_⟩
  have h100 : (100 : ℝ) * ((2 : ℝ) ^ 128 * 1169) < (10 : ℝ) ^ 44 * ((2 : ℝ) ^ 128 * 1169) := by
    nlinarith
  linarith

/-- Refutation of Section 6 (`main.tex:402`) even under a balanced multi-target birthday attack
(`m = n` memorized keys and targets achieving `multiTargetSolveProb ≥ 1 / 2`): the CAT
memorization work still strictly exceeds `4 * 10 ^ 6` times `nistResistanceCycles` (not `100`
times). -/
theorem multi_target_half_cycles_refutes_100 {m : ℕ} (hm_le : m ≤ secp256r1Keyspace)
    (hhalf : (1 / 2 : ℝ) ≤ multiTargetSolveProb (secp256r1Keyspace : ℝ) (m : ℝ) m) :
    (4 : ℝ) * (10 : ℝ) ^ 6 * (nistResistanceCycles : ℝ) < (m : ℝ) * catCyclesPerKeypair ∧
      100 * (nistResistanceCycles : ℝ) < (m : ℝ) * catCyclesPerKeypair := by
  have ha_pos : (0 : ℝ) < (secp256r1Keyspace : ℝ) := by
    exact_mod_cast secp256r1Keyspace_pos
  have hma : (m : ℝ) ≤ (secp256r1Keyspace : ℝ) := by exact_mod_cast hm_le
  have hprod : (secp256r1Keyspace : ℝ) / 2 ≤ (m : ℝ) * (m : ℝ) :=
    multiTarget_half_product_lower_bound ha_pos hma hhalf
  rw [catCyclesPerKeypair_eq, nistResistanceCycles_cast_eq]
  have hsq_pos : (0 : ℝ) < ((2 : ℝ) ^ 128) ^ 2 := by positivity
  have hsq_lt :
      ((4 : ℝ) * (10 : ℝ) ^ 6 * ((2 : ℝ) ^ 128 * 1169)) ^ 2 < ((m : ℝ) * 6835937500) ^ 2 := by
    have hcoeff : ((4 : ℝ) * (10 : ℝ) ^ 6 * 1169) ^ 2 < (6835937500 : ℝ) ^ 2 / 2 := by norm_num
    have h1 :
        ((4 : ℝ) * (10 : ℝ) ^ 6 * ((2 : ℝ) ^ 128 * 1169)) ^ 2 =
          ((2 : ℝ) ^ 128) ^ 2 * ((4 : ℝ) * (10 : ℝ) ^ 6 * 1169) ^ 2 := by
      ring
    have h2 :
        ((2 : ℝ) ^ 128) ^ 2 * ((6835937500 : ℝ) ^ 2 / 2) ≤ ((m : ℝ) * 6835937500) ^ 2 := by
      rw [← secp256r1Keyspace_cast_eq_sq]
      nlinarith
    have hmul := mul_lt_mul_of_pos_left hcoeff hsq_pos
    linarith
  have hmain : (4 : ℝ) * (10 : ℝ) ^ 6 * ((2 : ℝ) ^ 128 * 1169) < (m : ℝ) * 6835937500 := by
    nlinarith
  refine ⟨hmain, ?_⟩
  have h100 :
      (100 : ℝ) * ((2 : ℝ) ^ 128 * 1169) <
        (4 : ℝ) * (10 : ℝ) ^ 6 * ((2 : ℝ) ^ 128 * 1169) := by
    have : (0 : ℝ) < (2 : ℝ) ^ 128 * 1169 := by positivity
    linarith
  linarith

/-- Non-degenerate interior joint-hypothesis witness for `multi_target_half_cycles_refutes_100`:
`m = nistSecurityOps = 2 ^ 128` satisfies `0 < m < secp256r1Keyspace` and
`1 / 2 ≤ multiTargetSolveProb secp256r1Keyspace m m` (via `1 - e ^ (-1) > 1 / 2`). -/
theorem multi_target_half_cycles_witness :
    0 < nistSecurityOps ∧ nistSecurityOps < secp256r1Keyspace ∧
      (1 / 2 : ℝ) ≤ multiTargetSolveProb (secp256r1Keyspace : ℝ)
        (nistSecurityOps : ℝ) nistSecurityOps := by
  have hpos : 0 < nistSecurityOps := by
    rw [nistSecurityOps_eq]
    positivity
  have hlt : nistSecurityOps < secp256r1Keyspace := by
    rw [nistSecurityOps_eq, secp256r1Keyspace_eq_two_pow]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  have ha_pos : (0 : ℝ) < (secp256r1Keyspace : ℝ) := by
    exact_mod_cast secp256r1Keyspace_pos
  have hma : (nistSecurityOps : ℝ) ≤ (secp256r1Keyspace : ℝ) := by
    exact_mod_cast hlt.le
  have hexp := one_sub_exp_le_multiTargetSolveProb ha_pos hma nistSecurityOps
  have hprod_eq :
      (nistSecurityOps : ℝ) * ((nistSecurityOps : ℝ) / (secp256r1Keyspace : ℝ)) = 1 := by
    have hops : (nistSecurityOps : ℝ) = (2 : ℝ) ^ 128 := by
      exact_mod_cast nistSecurityOps_eq
    rw [secp256r1Keyspace_cast_eq_sq, hops]
    have hu_ne : (2 : ℝ) ^ 128 ≠ 0 := by positivity
    field_simp [hu_ne]
  rw [hprod_eq] at hexp
  exact ⟨hpos, hlt, by linarith [Real.exp_neg_one_lt_half]⟩

/-! ### Section 6 & Table 7 (`main.tex:404`, `414-433`): Practical Breakpoint Refutations -/

/-- Table 7 (`main.tex:423`): exact integer product `table7YearlyAuthPop = 200,000 * 365 * 500 =
3.65 * 10 ^ 10`, refuting the printed equality `200,000 * 365 * 500 = 7.3 * 10 ^ 7` (which equals
`200,000 * 365`, omitting the factor of `500`). -/
theorem table7_population_product_refutation :
    table7YearlyAuthPop = 36500000000 ∧
      200000 * 365 = 73000000 ∧
      table7YearlyAuthPop ≠ 73000000 := by
  rw [table7YearlyAuthPop_eq]
  decide

/-- Table 7 (`main.tex:424-426`): with `a = secp256r1Keyspace` and `m = 10 ^ 18` memorized keys,
the multi-target solve probability `multiTargetSolveProb a m n` is strictly below `10 ^ (-51)` at
Table 7's printed population `n = 7.3 * 10 ^ 7` and strictly below `10 ^ (-48)` even at the
corrected product `n = 3.65 * 10 ^ 10` — refuting the claimed `0.00024%` (`2.4 * 10 ^ (-6)`). -/
theorem table7_quintillion_prob_refutation :
    multiTargetSolveProb (secp256r1Keyspace : ℝ) ((10 : ℝ) ^ 18) 73000000 <
        (1 / (10 : ℝ) ^ 51) ∧
      multiTargetSolveProb (secp256r1Keyspace : ℝ) ((10 : ℝ) ^ 18) 36500000000 <
        (1 / (10 : ℝ) ^ 48) ∧
      multiTargetSolveProb (secp256r1Keyspace : ℝ) ((10 : ℝ) ^ 18) 36500000000 <
        (24 / (10 : ℝ) ^ 7) := by
  obtain ⟨hlo, _⟩ := secp256r1Keyspace_tight_bounds
  have ha_pos : (0 : ℝ) < (secp256r1Keyspace : ℝ) := by
    exact_mod_cast secp256r1Keyspace_pos
  have hma : (10 : ℝ) ^ 18 ≤ (secp256r1Keyspace : ℝ) := by linarith
  have hub1 := multiTargetSolveProb_le_union_bound ha_pos hma 73000000
  have hub2 := multiTargetSolveProb_le_union_bound ha_pos hma 36500000000
  have hb1 : ((73000000 : ℕ) : ℝ) * ((10 : ℝ) ^ 18 / (secp256r1Keyspace : ℝ)) <
      1 / (10 : ℝ) ^ 51 := by
    rw [mul_div_assoc', div_lt_div_iff₀ ha_pos (by positivity)]
    push_cast
    linarith
  have hb2 : ((36500000000 : ℕ) : ℝ) * ((10 : ℝ) ^ 18 / (secp256r1Keyspace : ℝ)) <
      1 / (10 : ℝ) ^ 48 := by
    rw [mul_div_assoc', div_lt_div_iff₀ ha_pos (by positivity)]
    push_cast
    linarith
  have h1 := lt_of_le_of_lt hub1 hb1
  have h2 := lt_of_le_of_lt hub2 hb2
  have hgap : (1 / (10 : ℝ) ^ 48) < (24 / (10 : ℝ) ^ 7) := by norm_num
  exact ⟨h1, h2, lt_trans h2 hgap⟩

/-- Section 6 (`main.tex:433`): with `a = secp256r1Keyspace` and `m = 10 ^ 21` memorized keys,
the multi-target solve probability is strictly below `10 ^ (-48)` at `n = 7.3 * 10 ^ 7` and
strictly below `10 ^ (-45)` at `n = 3.65 * 10 ^ 10` — refuting the claimed `0.14%`
(`1.4 * 10 ^ (-3)`). -/
theorem section6_sextillion_prob_refutation :
    multiTargetSolveProb (secp256r1Keyspace : ℝ) ((10 : ℝ) ^ 21) 73000000 <
        (1 / (10 : ℝ) ^ 48) ∧
      multiTargetSolveProb (secp256r1Keyspace : ℝ) ((10 : ℝ) ^ 21) 36500000000 <
        (1 / (10 : ℝ) ^ 45) ∧
      multiTargetSolveProb (secp256r1Keyspace : ℝ) ((10 : ℝ) ^ 21) 36500000000 <
        (14 / (10 : ℝ) ^ 4) := by
  obtain ⟨hlo, _⟩ := secp256r1Keyspace_tight_bounds
  have ha_pos : (0 : ℝ) < (secp256r1Keyspace : ℝ) := by
    exact_mod_cast secp256r1Keyspace_pos
  have hma : (10 : ℝ) ^ 21 ≤ (secp256r1Keyspace : ℝ) := by linarith
  have hub1 := multiTargetSolveProb_le_union_bound ha_pos hma 73000000
  have hub2 := multiTargetSolveProb_le_union_bound ha_pos hma 36500000000
  have hb1 : ((73000000 : ℕ) : ℝ) * ((10 : ℝ) ^ 21 / (secp256r1Keyspace : ℝ)) <
      1 / (10 : ℝ) ^ 48 := by
    rw [mul_div_assoc', div_lt_div_iff₀ ha_pos (by positivity)]
    push_cast
    linarith
  have hb2 : ((36500000000 : ℕ) : ℝ) * ((10 : ℝ) ^ 21 / (secp256r1Keyspace : ℝ)) <
      1 / (10 : ℝ) ^ 45 := by
    rw [mul_div_assoc', div_lt_div_iff₀ ha_pos (by positivity)]
    push_cast
    linarith
  have h1 := lt_of_le_of_lt hub1 hb1
  have h2 := lt_of_le_of_lt hub2 hb2
  have hgap : (1 / (10 : ℝ) ^ 45) < (14 / (10 : ℝ) ^ 4) := by norm_num
  exact ⟨h1, h2, lt_trans h2 hgap⟩

/-- Section 6 (`main.tex:404`): storing `10 ^ 12` compressed `(33 + 32)`-byte keypairs requires
exactly `65` terabytes (`compressedTrillionBytes = 65 * 10 ^ 12` bytes, or
`compressedTrillionBits = 5.2 * 10 ^ 14` bits), rather than `2.89 ^ 14` bits or
"just under 300 terabytes". -/
theorem section6_trillion_storage_exact :
    compressedTrillionBytes = 65 * 10 ^ 12 ∧
      compressedTrillionBits = 52 * 10 ^ 13 := by
  exact ⟨compressedTrillionBytes_eq, compressedTrillionBits_eq⟩

end Papers.arxiv_2512_12483
