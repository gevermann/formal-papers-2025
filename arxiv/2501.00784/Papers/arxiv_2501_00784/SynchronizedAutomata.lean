module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Cloitre's Self-Generating
   Sequence", arXiv:2501.00784v1, https://arxiv.org/abs/2501.00784v1. Original paper copyright (c)
   2025 Jeffrey Shallit, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00784.KernelAutomata
public import Papers.arxiv_2501_00784.CloitreDensity

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Synchronized DFAs, Sequence Closures, and `ep1`–`ep6` Erratum

This module formalizes the four explicit minimal `2`-synchronized DFAs, the remaining
automaticity/synchronization closures, the Walnut step-verification rules for `gSeq`, and the
Section 4 `ep1`–`ep6` verification-criterion erratum from Sections 4–6 of Jeffrey Shallit,
*Cloitre's Self-Generating Sequence* (`arXiv:2501.00784v1`), under standard Lean axioms:

1. **Minimal `2`-synchronized DFAs (`dfaEP`, `dfaE`, `dfaG`, `dfaW`)**:
   explicit `20`-, `31`-, `17`-, and `19`-state synchronized `DFA`s over `Fin 2 × Fin 2` (complete
   with dead states `11`, `6`, `12`, and `15`, isomorphic up to state renumbering to the dead-state-
   omitted diagrams in Figures 4, 7, and 6) recognizing the binary graphs of `ePrime`, `eSeq`,
   `gSeq`, and `wSeq`, with all-word acceptance specifications (`dfaEP_spec`, `dfaE_spec`,
   `dfaG_spec`, `dfaW_spec`) and `Computability.IsSynchronizedSeq 2` certificates.
2. **Remaining automaticity and synchronization closures**:
   `2`-synchronization of `sPrime` and `sSeq` (`isSynchronizedSeq_sPrime`,
   `isSynchronizedSeq_sSeq`), and `2`-automaticity and `2`-synchronization of `rSeq` and
   `sigmaSeq` (`isAutomatic_rSeq`, `isSynchronizedSeq_rSeq`, `isAutomatic_sigmaSeq`,
   `isSynchronizedSeq_sigmaSeq`).
3. **Section 5 Walnut verification identities (`cloitre.tex`, lines 552–564)**:
   the step characterization `gSeq_eq_pred_iff_bSeq_eq_two` (plus automaton form
   `dfaG_step_eq_pred_iff_autB_eq_two`) and accepted-word inequality `dfaG_accepts_bounds`.
4. **Section 4 `ep1`–`ep6` verification-criterion erratum (`ShallitEPChecks`, `epCounterexample`,
   `RepairedEPChecks`)**:
   proves that the strict inequality `t < y` in `ep5` leaves `e'_4 = 5` unchecked (satisfied by
   `epCounterexample` with `epCounterexample 4 = 6 ≠ ePrime 4`), and that replacing `t < y` with
   `t ≤ y` (`RepairedEPChecks`) uniquely characterizes `ePrime`.

## Main declarations

- `Papers.arxiv_2501_00784.dfaEP`, `dfaEP_def`, `dfaEP_spec`, `isSynchronizedSeq_ePrime`.
- `Papers.arxiv_2501_00784.dfaE`, `dfaE_def`, `dfaE_spec`, `isSynchronizedSeq_eSeq`.
- `Papers.arxiv_2501_00784.dfaG`, `dfaG_def`, `dfaG_spec`, `isSynchronizedSeq_gSeq`,
  `gSeq_eq_pred_iff_bSeq_eq_two`, `dfaG_step_eq_pred_iff_autB_eq_two`, `dfaG_accepts_bounds`.
- `Papers.arxiv_2501_00784.dfaW`, `dfaW_def`, `dfaW_spec`, `isSynchronizedSeq_wSeq`.
- `Papers.arxiv_2501_00784.isSynchronizedSeq_sPrime`, `isSynchronizedSeq_sSeq`,
  `isAutomatic_rSeq`, `isSynchronizedSeq_rSeq`, `isAutomatic_sigmaSeq`,
  `isSynchronizedSeq_sigmaSeq`.
- `Papers.arxiv_2501_00784.ShallitEPChecks`, `shallitEPChecks_def`, `epCounterexample`,
  `epCounterexample_def`, `epCounterexample_zero`, `shallitEPChecks_epCounterexample`,
  `epCounterexample_four_ne`, `RepairedEPChecks`, `repairedEPChecks_def`,
  `repairedEPChecks_ePrime`, `eq_ePrime_of_repairedEPChecks`.

## Source correspondence

- Section 4 (`cloitre.tex`, lines 381–444, Figure 4): `dfaEP`, `isSynchronizedSeq_ePrime`,
  `isSynchronizedSeq_sPrime`, and the `ep1`–`ep6` erratum (`ShallitEPChecks`, `RepairedEPChecks`).
- Section 4 (`cloitre.tex`, lines 466–518, Figure 7): `dfaE`, `isSynchronizedSeq_eSeq`,
  `isSynchronizedSeq_sSeq`, `isAutomatic_rSeq`, `isSynchronizedSeq_rSeq`, `isAutomatic_sigmaSeq`,
  `isSynchronizedSeq_sigmaSeq`.
- Section 5 (`cloitre.tex`, lines 540–565, Figure 6): `dfaG`, `isSynchronizedSeq_gSeq`,
  `gSeq_eq_pred_iff_bSeq_eq_two`, `dfaG_step_eq_pred_iff_autB_eq_two`, `dfaG_accepts_bounds`.
- Section 6 (`cloitre.tex`, lines 567–590): `dfaW`, `isSynchronizedSeq_wSeq`.

## Formalization Notes

- **Section 4 (`ep1`–`ep6` verification criterion for `e'_n`, `cloitre.tex`, lines 403–427)**:
  In `ep5`, `t >= x + 2 & t < y` uses strict inequality `t < y` instead of `t <= y`, placing no
  constraint on `d'_y` when `y = x + 2`. Thus `epCounterexample` (`e'_n` for `n ≤ 3`, `e'_{n+1}`
  for `n ≥ 4`, skipping `e'_4 = 5`) satisfies `ep1`–`ep6` while differing from `e'_4`. Replacing
  `t < y` by `t ≤ y` (`RepairedEPChecks`) uniquely characterizes `e'_n`.
-/

public section

namespace Papers.arxiv_2501_00784

/-! ### 1. Minimal `20`-State Synchronized DFA `dfaEP` for `ePrime` (Figure 4) -/

private def ePrimeQLinear : QLinearSeq 12 where
  baseVals s := idx 0 [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 14] s.1
  rules s := idx { A := 0, B := 0, C := 0, D := 0 } [
    { A := 16, B := -1, C := 0, D := 1 }, { A := 16, B := 0, C := 0, D := 1 },
    { A := 16, B := 2, C := 0, D := 0 }, { A := 16, B := 4, C := 0, D := 0 },
    { A := 16, B := 5, C := 0, D := 0 }, { A := 16, B := 6, C := 0, D := 0 },
    { A := 16, B := 7, C := 1, D := 0 }, { A := 16, B := 8, C := 1, D := 0 },
    { A := 16, B := 10, C := 0, D := 0 }, { A := 16, B := 11, C := 0, D := 0 },
    { A := 16, B := 12, C := 0, D := 0 }, { A := 16, B := 14, C := 0, D := 0 }] s.1

private lemma ePrime_eq_qlinear (n : ℕ) : (ePrime n : ℤ) = ePrimeQLinear.eval n := by
  refine qlinear12_of_mod3 ePrime ePrimeQLinear _ ePrime_zero table1_values.2.2.2.2.1 rfl
    4 4 (-1) 4 5 (-1) 4 6 0 (by decide) (by decide) (by decide)
    (fun k ↦ by have := epsSeq_le_one k; rw [ePrime_three_mul_add_three]; omega)
    (fun k ↦ by have := epsSeq_le_one k; rw [ePrime_three_mul_add_four]; omega)
    (fun k ↦ by rw [show 3 * k + 5 = 3 * (k + 1) + 2 by ring, ePrime_three_mul_add_two]
                push_cast; ring)
    (by decide) (by decide) n

/-- Minimal `20`-state synchronized `DFA` over `Fin 2 × Fin 2` (complete with dead state `11`)
recognizing the base-`2` graph of `ePrime`. -/
def dfaEP : DFA (Fin 2 × Fin 2) (Fin 20) where
  step s d :=
    let q := idx (0, 0, 0, 0) [(1,2,3,4), (5,6,7,8), (9,10,11,12), (13,9,14,15), (5,6,16,11),
      (5,11,16,11), (9,11,15,11), (15,9,11,15), (8,11,17,11), (11,6,11,8),
      (11,10,11,12), (11,11,11,11), (11,11,11,8), (13,11,18,11), (11,8,19,17),
      (11,9,11,15), (15,11,11,11), (15,11,19,11), (11,11,19,11), (11,8,11,17)] s.1
    match d.1.1, d.2.1 with
    | 0, 0 => q.1 | 0, _ => q.2.1 | _, 0 => q.2.2.1 | _, _ => q.2.2.2
  start := 0
  accept := {s | s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5 ∨ s = 8}

/-- Definitional unfolding of `dfaEP`. -/
theorem dfaEP_def :
    dfaEP =
      { step := fun s d ↦
          let q := [(1,2,3,4), (5,6,7,8), (9,10,11,12), (13,9,14,15), (5,6,16,11),
            (5,11,16,11), (9,11,15,11), (15,9,11,15), (8,11,17,11), (11,6,11,8),
            (11,10,11,12), (11,11,11,11), (11,11,11,8), (13,11,18,11), (11,8,19,17),
            (11,9,11,15), (15,11,11,11), (15,11,19,11), (11,11,19,11),
            (11,8,11,17)].getD s.1 (0, 0, 0, 0)
          match d.1.1, d.2.1 with
          | 0, 0 => q.1 | 0, _ => q.2.1 | _, 0 => q.2.2.1 | _, _ => q.2.2.2
        start := 0
        accept := {s | s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5 ∨ s = 8} } := by
  simp only [dfaEP, idx_eq_getD]
  rfl

private def dfaEPL : List ℕ := [0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3]
private def dfaEPVX : List ℕ := [0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 1, 3, 3, 3, 6, 5, 7]
private def dfaEPVY : List ℕ := [0, 0, 1, 0, 1, 0, 2, 0, 2, 1, 3, 1, 3, 0, 0, 2, 1, 2, 0, 0]

private theorem dfaEP_dfaOk :
    dfaOk (K := 3) dfaEP (fun s ↦ s != 11) (fun s ↦ idx 0 dfaEPL s.1)
      (fun s ↦ idx 0 dfaEPVX s.1) (fun s ↦ idx 0 dfaEPVY s.1) ePrimeQLinear = true := by
  decide

/-- All-word synchronized acceptance specification for `dfaEP`. -/
theorem dfaEP_spec :
    ∀ w : List (Fin 2 × Fin 2),
      w ∈ dfaEP.accepts ↔
        Nat.ofDigits 2 (w.map fun p ↦ (p.2 : ℕ)) =
          ePrime (Nat.ofDigits 2 (w.map fun p ↦ (p.1 : ℕ))) := by
  refine dfa_spec_of_ok (K := 3) dfaEP (fun s ↦ s != 11) (fun s ↦ idx 0 dfaEPL s.1)
    (fun s ↦ idx 0 dfaEPVX s.1) (fun s ↦ idx 0 dfaEPVY s.1)
    ePrimeQLinear ePrime ePrime_eq_qlinear rfl rfl rfl rfl (fun s ↦ ?_) dfaEP_dfaOk
  fin_cases s <;> simp only [dfaEP, Set.mem_ofPred_eq] <;> decide

/-- The run-endpoint sequence `ePrime` of `dPrime` is `2`-synchronized. -/
theorem isSynchronizedSeq_ePrime : Computability.IsSynchronizedSeq 2 ePrime :=
  Computability.IsSynchronizedSeq.of_all_words (by decide) dfaEP dfaEP_spec

/-! ### 2. Minimal `31`-State Synchronized DFA `dfaE` for `eSeq` (Figure 7) -/

private def eSeqQLinear : QLinearSeq 12 where
  baseVals s := idx 0 [0, 2, 3, 7, 8, 10, 11, 13, 15, 17, 18, 22] s.1
  rules s := idx { A := 0, B := 0, C := 0, D := 0 } [
    { A := 24, B := -1, C := 0, D := 1 }, { A := 24, B := 1, C := 0, D := 1 },
    { A := 24, B := 3, C := 0, D := 0 }, { A := 24, B := 7, C := 0, D := 0 },
    { A := 24, B := 8, C := 0, D := 0 }, { A := 24, B := 10, C := 0, D := 0 },
    { A := 24, B := 11, C := 1, D := 0 }, { A := 24, B := 13, C := 1, D := 0 },
    { A := 24, B := 15, C := 0, D := 0 }, { A := 24, B := 17, C := 0, D := 0 },
    { A := 24, B := 18, C := 0, D := 0 }, { A := 24, B := 22, C := 0, D := 0 }] s.1

private lemma eSeq_eq_qlinear (n : ℕ) : (eSeq n : ℤ) = eSeqQLinear.eval n := by
  refine eq_qlinear_of_mod eSeq eSeqQLinear
    (hbase_of_table1 eSeq eSeqQLinear _ eSeq_zero table1_values.2.2.2.2.2.2.2.1 rfl (by decide))
    (fun q ⟨r, hr⟩ hq1 ↦ ?_) n
  have hmod : q % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt q (by decide))
  interval_cases r <;> simp only [QLinear.eval_def, eSeqQLinear, idx_cons_zero, idx_cons_succ]
  · obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    rw [show 12 * (k + 1) + 0 = 6 * (2 * k + 1) + 6 by ring, eSeq_six_mul_add_six,
      show 2 * (2 * k + 1) + 1 = 4 * k + 3 by ring, epsSeq_four_mul_add_three]
    have hqle : regQ (k + 1) ≤ 1 := Nat.le_of_lt_succ (regQ_lt_two _); omega
  · obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    rw [show 12 * (k + 1) + 1 = 6 * (2 * k + 1) + 7 by ring, eSeq_six_mul_add_seven,
      show 2 * (2 * k + 1) + 1 = 4 * k + 3 by ring, epsSeq_four_mul_add_three]
    have hqle : regQ (k + 1) ≤ 1 := Nat.le_of_lt_succ (regQ_lt_two _); omega
  · obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    rw [show 12 * (k + 1) + 2 = 6 * (2 * k + 1) + 8 by ring, eSeq_six_mul_add_eight]
    push_cast; ring
  · rw [show 12 * q + 3 = 6 * (2 * q) + 3 by ring, eSeq_six_mul_add_three,
      show 2 * (2 * q) = 4 * q by ring, epsSeq_four_mul]; push_cast; ring
  · rw [show 12 * q + 4 = 6 * (2 * q) + 4 by ring, eSeq_six_mul_add_four,
      show 2 * (2 * q) = 4 * q by ring, epsSeq_four_mul]; push_cast; ring
  · rw [show 12 * q + 5 = 6 * (2 * q) + 5 by ring, eSeq_six_mul_add_five]; push_cast; ring
  · rw [show 12 * q + 6 = 6 * (2 * q) + 6 by ring, eSeq_six_mul_add_six,
      show 2 * (2 * q) + 1 = 4 * q + 1 by ring, epsSeq_four_mul_add_one]; omega
  · rw [show 12 * q + 7 = 6 * (2 * q) + 7 by ring, eSeq_six_mul_add_seven,
      show 2 * (2 * q) + 1 = 4 * q + 1 by ring, epsSeq_four_mul_add_one]; omega
  · rw [show 12 * q + 8 = 6 * (2 * q) + 8 by ring, eSeq_six_mul_add_eight]; push_cast; ring
  · rw [show 12 * q + 9 = 6 * (2 * q + 1) + 3 by ring, eSeq_six_mul_add_three,
      show 2 * (2 * q + 1) = 4 * q + 2 by ring, epsSeq_four_mul_add_two]; push_cast; ring
  · rw [show 12 * q + 10 = 6 * (2 * q + 1) + 4 by ring, eSeq_six_mul_add_four,
      show 2 * (2 * q + 1) = 4 * q + 2 by ring, epsSeq_four_mul_add_two]; push_cast; ring
  · rw [show 12 * q + 11 = 6 * (2 * q + 1) + 5 by ring, eSeq_six_mul_add_five]; push_cast; ring

/-- Minimal `31`-state synchronized `DFA` over `Fin 2 × Fin 2` (complete with dead state `6`)
recognizing the base-`2` graph of `eSeq`. -/
def dfaE : DFA (Fin 2 × Fin 2) (Fin 31) where
  step s d :=
    let q := idx (0, 0, 0, 0) [(1,2,3,4), (5,6,7,8), (6,9,6,10), (6,5,6,11), (12,6,13,14),
      (15,6,16,6), (6,6,6,6), (6,8,6,6), (17,6,18,6), (6,2,6,19), (20,6,21,6), (6,22,6,18),
      (23,6,24,6), (6,6,6,14), (6,20,6,25), (5,6,11,6), (6,26,6,25), (8,6,14,6), (6,17,6,18),
      (17,6,27,6), (20,6,25,6), (6,26,6,21), (22,6,27,6), (12,6,28,6), (6,17,6,27),
      (6,8,6,14), (29,6,30,6), (6,29,6,30), (6,20,6,21), (26,6,21,6), (6,22,6,27)] s.1
    match d.1.1, d.2.1 with
    | 0, 0 => q.1 | 0, _ => q.2.1 | _, 0 => q.2.2.1 | _, _ => q.2.2.2
  start := 0
  accept := {s | s = 0 ∨ s = 1 ∨ s = 5 ∨ s = 10 ∨ s = 15 ∨ s = 20 ∨ s = 26 ∨ s = 29}

/-- Definitional unfolding of `dfaE`. -/
theorem dfaE_def :
    dfaE =
      { step := fun s d ↦
          let q := [(1,2,3,4), (5,6,7,8), (6,9,6,10), (6,5,6,11), (12,6,13,14), (15,6,16,6),
            (6,6,6,6), (6,8,6,6), (17,6,18,6), (6,2,6,19), (20,6,21,6), (6,22,6,18),
            (23,6,24,6), (6,6,6,14), (6,20,6,25), (5,6,11,6), (6,26,6,25), (8,6,14,6),
            (6,17,6,18), (17,6,27,6), (20,6,25,6), (6,26,6,21), (22,6,27,6), (12,6,28,6),
            (6,17,6,27), (6,8,6,14), (29,6,30,6), (6,29,6,30), (6,20,6,21), (26,6,21,6),
            (6,22,6,27)].getD s.1 (0, 0, 0, 0)
          match d.1.1, d.2.1 with
          | 0, 0 => q.1 | 0, _ => q.2.1 | _, 0 => q.2.2.1 | _, _ => q.2.2.2
        start := 0
        accept := {s | s = 0 ∨ s = 1 ∨ s = 5 ∨ s = 10 ∨ s = 15 ∨ s = 20 ∨ s = 26 ∨ s = 29} } := by
  simp only [dfaE, idx_eq_getD]
  rfl

private def dfaEL : List ℕ :=
  [0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5]
private def dfaEVX : List ℕ :=
  [0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 2, 3, 1, 3, 3, 0, 4, 2, 6, 4, 2, 6, 3, 1, 5, 7, 4, 12, 9, 4, 20]
private def dfaEVY : List ℕ :=
  [0, 0, 1, 0, 1, 0, 2, 0, 2, 3, 3, 2, 1, 1, 3, 0, 0, 2, 2, 7, 3, 3, 6, 1, 1, 7, 8, 7, 1, 8, 8]

private theorem dfaE_dfaOk :
    dfaOk (K := 3) dfaE (fun s ↦ s != 6) (fun s ↦ idx 0 dfaEL s.1)
      (fun s ↦ idx 0 dfaEVX s.1) (fun s ↦ idx 0 dfaEVY s.1) eSeqQLinear = true := by
  decide

/-- All-word synchronized acceptance specification for `dfaE`. -/
theorem dfaE_spec :
    ∀ w : List (Fin 2 × Fin 2),
      w ∈ dfaE.accepts ↔
        Nat.ofDigits 2 (w.map fun p ↦ (p.2 : ℕ)) =
          eSeq (Nat.ofDigits 2 (w.map fun p ↦ (p.1 : ℕ))) := by
  refine dfa_spec_of_ok (K := 3) dfaE (fun s ↦ s != 6) (fun s ↦ idx 0 dfaEL s.1)
    (fun s ↦ idx 0 dfaEVX s.1) (fun s ↦ idx 0 dfaEVY s.1)
    eSeqQLinear eSeq eSeq_eq_qlinear rfl rfl rfl rfl (fun s ↦ ?_) dfaE_dfaOk
  fin_cases s <;> simp only [dfaE, Set.mem_ofPred_eq] <;> decide

/-- The run-endpoint sequence `eSeq` of `bSeq` is `2`-synchronized. -/
theorem isSynchronizedSeq_eSeq : Computability.IsSynchronizedSeq 2 eSeq :=
  Computability.IsSynchronizedSeq.of_all_words (by decide) dfaE dfaE_spec

/-! ### 3. Minimal `17`-State Synchronized DFA `dfaG` for `gSeq` (Figure 6) -/

private def gSeqQLinear : QLinearSeq 12 where
  baseVals s := idx 0 [0, 1, 2, 2, 3, 4, 5, 6, 6, 7, 8, 8] s.1
  rules s := idx { A := 0, B := 0, C := 0, D := 0 } [
    { A := 8, B := 1, C := 0, D := -1 }, { A := 8, B := 2, C := 0, D := -1 },
    { A := 8, B := 2, C := 0, D := 0 }, { A := 8, B := 2, C := 0, D := 0 },
    { A := 8, B := 3, C := 0, D := 0 }, { A := 8, B := 4, C := 0, D := 0 },
    { A := 8, B := 5, C := -1, D := 0 }, { A := 8, B := 6, C := -1, D := 0 },
    { A := 8, B := 6, C := 0, D := 0 }, { A := 8, B := 7, C := 0, D := 0 },
    { A := 8, B := 8, C := 0, D := 0 }, { A := 8, B := 8, C := 0, D := 0 }] s.1

private lemma gSeq_eq_qlinear (n : ℕ) : (gSeq n : ℤ) = gSeqQLinear.eval n := by
  refine qlinear12_of_mod3 gSeq gSeqQLinear _ gSeq_zero
    table1_values.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    2 2 1 2 3 1 2 4 0 (by decide) (by decide) (by decide)
    (fun k ↦ by rw [gSeq_three_mul_add_three]; push_cast; ring)
    (fun k ↦ by rw [gSeq_three_mul_add_four]; push_cast; ring)
    (fun k ↦ by rw [show 3 * k + 5 = 3 * (k + 1) + 2 by ring, gSeq_three_mul_add_two]
                push_cast; ring)
    (by decide) (by decide) n

/-- Minimal `17`-state synchronized `DFA` over `Fin 2 × Fin 2` (complete with dead state `12`)
recognizing the base-`2` graph of `gSeq`. -/
def dfaG : DFA (Fin 2 × Fin 2) (Fin 17) where
  step s d :=
    let q := idx (0, 0, 0, 0) [(1,2,3,4), (5,6,7,8), (9,10,11,12), (13,9,14,15), (5,6,16,12),
      (5,12,16,12), (12,10,12,6), (13,6,14,12), (8,12,13,12), (9,12,11,12), (6,12,8,12),
      (12,12,12,8), (12,12,12,12), (12,6,12,8), (13,12,14,12), (8,12,13,8), (12,6,12,12)] s.1
    match d.1.1, d.2.1 with
    | 0, 0 => q.1 | 0, _ => q.2.1 | _, 0 => q.2.2.1 | _, _ => q.2.2.2
  start := 0
  accept := {s | s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5 ∨ s = 8 ∨ s = 15}

/-- Definitional unfolding of `dfaG`. -/
theorem dfaG_def :
    dfaG =
      { step := fun s d ↦
          let q := [(1,2,3,4), (5,6,7,8), (9,10,11,12), (13,9,14,15), (5,6,16,12),
            (5,12,16,12), (12,10,12,6), (13,6,14,12), (8,12,13,12), (9,12,11,12),
            (6,12,8,12), (12,12,12,8), (12,12,12,12), (12,6,12,8), (13,12,14,12),
            (8,12,13,8), (12,6,12,12)].getD s.1 (0, 0, 0, 0)
          match d.1.1, d.2.1 with
          | 0, 0 => q.1 | 0, _ => q.2.1 | _, 0 => q.2.2.1 | _, _ => q.2.2.2
        start := 0
        accept := {s | s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5 ∨ s = 8 ∨ s = 15} } := by
  simp only [dfaG, idx_eq_getD]
  rfl

private def dfaGL : List ℕ := [0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
private def dfaGVX : List ℕ := [0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 1, 3, 3, 3]
private def dfaGVY : List ℕ := [0, 0, 1, 0, 1, 0, 2, 0, 2, 1, 3, 1, 3, 0, 0, 2, 1]

private theorem dfaG_dfaOk :
    dfaOk (K := 3) dfaG (fun s ↦ s != 12) (fun s ↦ idx 0 dfaGL s.1)
      (fun s ↦ idx 0 dfaGVX s.1) (fun s ↦ idx 0 dfaGVY s.1) gSeqQLinear = true := by
  decide

/-- All-word synchronized acceptance specification for `dfaG`. -/
theorem dfaG_spec :
    ∀ w : List (Fin 2 × Fin 2),
      w ∈ dfaG.accepts ↔
        Nat.ofDigits 2 (w.map fun p ↦ (p.2 : ℕ)) =
          gSeq (Nat.ofDigits 2 (w.map fun p ↦ (p.1 : ℕ))) := by
  refine dfa_spec_of_ok (K := 3) dfaG (fun s ↦ s != 12) (fun s ↦ idx 0 dfaGL s.1)
    (fun s ↦ idx 0 dfaGVX s.1) (fun s ↦ idx 0 dfaGVY s.1)
    gSeqQLinear gSeq gSeq_eq_qlinear rfl rfl rfl rfl (fun s ↦ ?_) dfaG_dfaOk
  fin_cases s <;> simp only [dfaG, Set.mem_ofPred_eq] <;> decide

/-- The prefix `1`-count sequence `gSeq` of `bSeq` is `2`-synchronized. -/
theorem isSynchronizedSeq_gSeq : Computability.IsSynchronizedSeq 2 gSeq :=
  Computability.IsSynchronizedSeq.of_all_words (by decide) dfaG dfaG_spec

/-! ### 4. Minimal `19`-State Synchronized DFA `dfaW` for `wSeq` -/

private def wSeqQLinear : QLinearSeq 16 where
  baseVals s := idx 0 [0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 8, 9, 10, 11, 11, 12] s.1
  rules s := idx { A := 0, B := 0, C := 0, D := 0 } [
    { A := 12, B := 1, C := 0, D := -1 }, { A := 12, B := 2, C := 0, D := -1 },
    { A := 12, B := 2, C := 0, D := 0 }, { A := 12, B := 3, C := 0, D := 0 },
    { A := 12, B := 3, C := 0, D := 0 }, { A := 12, B := 4, C := 0, D := 0 },
    { A := 12, B := 5, C := 0, D := 0 }, { A := 12, B := 6, C := 0, D := 0 },
    { A := 12, B := 7, C := -1, D := 0 }, { A := 12, B := 8, C := -1, D := 0 },
    { A := 12, B := 8, C := 0, D := 0 }, { A := 12, B := 9, C := 0, D := 0 },
    { A := 12, B := 10, C := 0, D := 0 }, { A := 12, B := 11, C := 0, D := 0 },
    { A := 12, B := 11, C := 0, D := 0 }, { A := 12, B := 12, C := 0, D := 0 }] s.1

private lemma wSeq_two : wSeq 2 = 2 := by
  simpa using wSeq_four_mul_add_two 0

private lemma wSeq_four_mul_add_six (k : ℕ) : wSeq (4 * k + 6) = 3 * k + 5 := by
  rw [show 4 * k + 6 = 4 * (k + 1) + 2 by ring, wSeq_four_mul_add_two]
  ring

private lemma wSeq_eq_qlinear (n : ℕ) : (wSeq n : ℤ) = wSeqQLinear.eval n := by
  refine eq_qlinear_of_mod wSeq wSeqQLinear (fun ⟨i, hi⟩ ↦ ?_)
    (fun q ⟨r, hr⟩ hq1 ↦ ?_) n
  · have he1 : epsSeq 1 = 1 := by
      have h1 : regQ 1 = 0 := by simpa using regQ_four_mul_add_one 0
      rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, epsSeq_two_mul_add_one, h1]
    have he2 : epsSeq 2 = 1 := by simpa using epsSeq_two_mul 1
    interval_cases i <;> simp only [wSeqQLinear, idx_cons_zero, idx_cons_succ]
    · simp [wSeq_zero]
    · simp [wSeq_one]
    · simp [wSeq_two]
    · exact congrArg Nat.cast (wSeq_four_mul_add_three 0)
    · simpa [epsSeq_zero] using congrArg Nat.cast (wSeq_four_mul_add_four 0)
    · simpa [epsSeq_zero] using congrArg Nat.cast (wSeq_four_mul_add_five 0)
    · exact congrArg Nat.cast (wSeq_four_mul_add_six 0)
    · exact congrArg Nat.cast (wSeq_four_mul_add_three 1)
    · simpa [he1] using congrArg Nat.cast (wSeq_four_mul_add_four 1)
    · simpa [he1] using congrArg Nat.cast (wSeq_four_mul_add_five 1)
    · exact congrArg Nat.cast (wSeq_four_mul_add_six 1)
    · exact congrArg Nat.cast (wSeq_four_mul_add_three 2)
    · simpa [he2] using congrArg Nat.cast (wSeq_four_mul_add_four 2)
    · simpa [he2] using congrArg Nat.cast (wSeq_four_mul_add_five 2)
    · exact congrArg Nat.cast (wSeq_four_mul_add_six 2)
    · exact congrArg Nat.cast (wSeq_four_mul_add_three 3)
  · have hmod : q % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt q (by decide))
    interval_cases r <;> simp only [QLinear.eval_def, wSeqQLinear, idx_cons_zero, idx_cons_succ]
    · obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
      rw [show 16 * (k + 1) + 0 = 4 * (4 * k + 3) + 4 by ring,
        wSeq_four_mul_add_four, epsSeq_four_mul_add_three]
      have hqle : regQ (k + 1) ≤ 1 := Nat.le_of_lt_succ (regQ_lt_two _); omega
    · obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
      rw [show 16 * (k + 1) + 1 = 4 * (4 * k + 3) + 5 by ring,
        wSeq_four_mul_add_five, epsSeq_four_mul_add_three]
      have hqle : regQ (k + 1) ≤ 1 := Nat.le_of_lt_succ (regQ_lt_two _); omega
    · obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
      rw [show 16 * (k + 1) + 2 = 4 * (4 * k + 3) + 6 by ring, wSeq_four_mul_add_six]
      push_cast; ring
    · rw [show 16 * q + 3 = 4 * (4 * q) + 3 by ring, wSeq_four_mul_add_three]
      push_cast; ring
    · rw [show 16 * q + 4 = 4 * (4 * q) + 4 by ring,
        wSeq_four_mul_add_four, epsSeq_four_mul]; push_cast; ring
    · rw [show 16 * q + 5 = 4 * (4 * q) + 5 by ring,
        wSeq_four_mul_add_five, epsSeq_four_mul]; push_cast; ring
    · rw [show 16 * q + 6 = 4 * (4 * q) + 6 by ring, wSeq_four_mul_add_six]
      push_cast; ring
    · rw [show 16 * q + 7 = 4 * (4 * q + 1) + 3 by ring, wSeq_four_mul_add_three]
      push_cast; ring
    · rw [show 16 * q + 8 = 4 * (4 * q + 1) + 4 by ring,
        wSeq_four_mul_add_four, epsSeq_four_mul_add_one]; omega
    · rw [show 16 * q + 9 = 4 * (4 * q + 1) + 5 by ring,
        wSeq_four_mul_add_five, epsSeq_four_mul_add_one]; omega
    · rw [show 16 * q + 10 = 4 * (4 * q + 1) + 6 by ring, wSeq_four_mul_add_six]
      push_cast; ring
    · rw [show 16 * q + 11 = 4 * (4 * q + 2) + 3 by ring, wSeq_four_mul_add_three]
      push_cast; ring
    · rw [show 16 * q + 12 = 4 * (4 * q + 2) + 4 by ring,
        wSeq_four_mul_add_four, epsSeq_four_mul_add_two]; push_cast; ring
    · rw [show 16 * q + 13 = 4 * (4 * q + 2) + 5 by ring,
        wSeq_four_mul_add_five, epsSeq_four_mul_add_two]; push_cast; ring
    · rw [show 16 * q + 14 = 4 * (4 * q + 2) + 6 by ring, wSeq_four_mul_add_six]
      push_cast; ring
    · rw [show 16 * q + 15 = 4 * (4 * q + 3) + 3 by ring, wSeq_four_mul_add_three]
      push_cast; ring

/-- Minimal `19`-state synchronized `DFA` over `Fin 2 × Fin 2` (complete with dead state `15`)
recognizing the base-`2` graph of `wSeq`. -/
def dfaW : DFA (Fin 2 × Fin 2) (Fin 19) where
  step s d :=
    let q := idx (0, 0, 0, 0) [(1,2,3,1), (4,5,6,7), (8,9,10,11), (12,8,13,10), (4,14,15,15),
      (11,15,10,11), (10,11,15,15), (7,16,15,15), (8,17,15,15), (15,18,7,16),
      (15,15,6,7), (15,15,10,11), (10,15,6,7), (15,15,13,10), (11,15,15,15),
      (15,15,15,15), (11,18,15,15), (15,18,15,15), (15,15,7,16)] s.1
    match d.1.1, d.2.1 with
    | 0, 0 => q.1 | 0, _ => q.2.1 | _, 0 => q.2.2.1 | _, _ => q.2.2.2
  start := 0
  accept := {s | s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 7}

/-- Definitional unfolding of `dfaW`. -/
theorem dfaW_def :
    dfaW =
      { step := fun s d ↦
          let q := [(1,2,3,1), (4,5,6,7), (8,9,10,11), (12,8,13,10), (4,14,15,15),
            (11,15,10,11), (10,11,15,15), (7,16,15,15), (8,17,15,15), (15,18,7,16),
            (15,15,6,7), (15,15,10,11), (10,15,6,7), (15,15,13,10), (11,15,15,15),
            (15,15,15,15), (11,18,15,15), (15,18,15,15), (15,15,7,16)].getD s.1 (0, 0, 0, 0)
          match d.1.1, d.2.1 with
          | 0, 0 => q.1 | 0, _ => q.2.1 | _, 0 => q.2.2.1 | _, _ => q.2.2.2
        start := 0
        accept := {s | s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 7} } := by
  simp only [dfaW, idx_eq_getD]
  rfl

private def dfaWL : List ℕ := [0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3]
private def dfaWVX : List ℕ := [0, 0, 0, 1, 0, 0, 2, 2, 0, 0, 2, 2, 1, 3, 0, 4, 2, 0, 0]
private def dfaWVY : List ℕ := [0, 0, 1, 0, 0, 2, 0, 2, 1, 3, 1, 3, 0, 0, 4, 0, 6, 5, 7]

private theorem dfaW_dfaOk :
    dfaOk (K := 4) dfaW (fun s ↦ s != 15) (fun s ↦ idx 0 dfaWL s.1)
      (fun s ↦ idx 0 dfaWVX s.1) (fun s ↦ idx 0 dfaWVY s.1) wSeqQLinear = true := by
  decide

/-- All-word synchronized acceptance specification for `dfaW`. -/
theorem dfaW_spec :
    ∀ w : List (Fin 2 × Fin 2),
      w ∈ dfaW.accepts ↔
        Nat.ofDigits 2 (w.map fun p ↦ (p.2 : ℕ)) =
          wSeq (Nat.ofDigits 2 (w.map fun p ↦ (p.1 : ℕ))) := by
  refine dfa_spec_of_ok (K := 4) dfaW (fun s ↦ s != 15) (fun s ↦ idx 0 dfaWL s.1)
    (fun s ↦ idx 0 dfaWVX s.1) (fun s ↦ idx 0 dfaWVY s.1)
    wSeqQLinear wSeq wSeq_eq_qlinear rfl rfl rfl rfl (fun s ↦ ?_) dfaW_dfaOk
  fin_cases s <;> simp only [dfaW, Set.mem_ofPred_eq] <;> decide

/-- Cloitre's inverse sequence `wSeq` of `ePrime` is `2`-synchronized. -/
theorem isSynchronizedSeq_wSeq : Computability.IsSynchronizedSeq 2 wSeq :=
  Computability.IsSynchronizedSeq.of_all_words (by decide) dfaW dfaW_spec

/-! ### 5. Remaining Automaticity, Synchronization, and Walnut Checks -/

/-- The run-start sequence `sPrime` of `dPrime` is `2`-synchronized. -/
theorem isSynchronizedSeq_sPrime : Computability.IsSynchronizedSeq 2 sPrime := by
  refine isSynchronizedSeq_of_succ (by decide) sPrime_zero ?_
  simpa only [sPrime_succ] using isSynchronizedSeq_ePrime.add_const (by decide) 1

/-- The run-start sequence `sSeq` of `bSeq` is `2`-synchronized. -/
theorem isSynchronizedSeq_sSeq : Computability.IsSynchronizedSeq 2 sSeq := by
  refine isSynchronizedSeq_of_succ (by decide) sSeq_zero ?_
  simpa only [sSeq_succ] using isSynchronizedSeq_eSeq.add_const (by decide) 1

private lemma sigmaSeq_eq_two_mul_bSeq_all (n : ℕ) : sigmaSeq n = 2 * bSeq n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact sigmaSeq_eq_two_mul_bSeq (Nat.pos_of_ne_zero hn)

/-- The run-sum sequence `sigmaSeq` of `bSeq` is `2`-automatic. -/
theorem isAutomatic_sigmaSeq : TauCeti.IsAutomatic 2 sigmaSeq := by
  have hfun : sigmaSeq = fun n ↦ 2 * bSeq n := funext sigmaSeq_eq_two_mul_bSeq_all
  rw [hfun]
  exact isAutomatic_bSeq.map (2 * ·)

/-- The run-sum sequence `sigmaSeq` of `bSeq` is `2`-synchronized. -/
theorem isSynchronizedSeq_sigmaSeq : Computability.IsSynchronizedSeq 2 sigmaSeq :=
  Computability.IsSynchronizedSeq.of_isAutomatic (by decide) isAutomatic_sigmaSeq

private lemma rSeq_eq_ite_bSeq (n : ℕ) :
    rSeq n = if n % 2 = 0 then bSeq n else 2 * bSeq n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hmod : (2 * k) % 2 = 0 := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod h)]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have h1 := sigmaSeq_even k
      have h2 := sigmaSeq_eq_two_mul_bSeq (by omega : 1 ≤ 2 * k)
      omega
  · have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmod), ← sigmaSeq_odd k,
      sigmaSeq_eq_two_mul_bSeq (by omega)]

/-- The run-length sequence `rSeq` of `bSeq` is `2`-automatic. -/
theorem isAutomatic_rSeq : TauCeti.IsAutomatic 2 rSeq := by
  have hcond : TauCeti.IsAutomatic 2 fun n ↦ decide (n % 2 = 0) :=
    TauCeti.isAutomatic_of_eventually_periodic (N := 0) (p := 2) (by decide)
      fun n _ ↦ by simp [show (n + 2) % 2 = n % 2 by omega]
  have hcomb := hcond.ite_prop isAutomatic_bSeq (isAutomatic_bSeq.map (2 * ·))
  refine (TauCeti.isAutomatic_congr_of_eventually_eq (N := 0) fun n _ ↦ ?_).mp hcomb
  simpa using (rSeq_eq_ite_bSeq n).symm

/-- The run-length sequence `rSeq` of `bSeq` is `2`-synchronized. -/
theorem isSynchronizedSeq_rSeq : Computability.IsSynchronizedSeq 2 rSeq :=
  Computability.IsSynchronizedSeq.of_isAutomatic (by decide) isAutomatic_rSeq

/-- Walnut `g_correctness` equivalence (`cloitre.tex`, lines 552–558): for `n ≥ 1`,
`gSeq n = gSeq (n - 1)` if and only if `bSeq n = 2`. -/
theorem gSeq_eq_pred_iff_bSeq_eq_two {n : ℕ} (hn : 1 ≤ n) :
    (∃ x : ℕ, gSeq n = x ∧ gSeq (n - 1) = x) ↔ bSeq n = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, gSeq_succ]
  rcases bSeq_eq_one_or_two hn with hb | hb <;> simp [hb]

private lemma digits2_length_mono {m n : ℕ} (h : m ≤ n) :
    (Nat.digits 2 m).length ≤ (Nat.digits 2 n).length :=
  (Nat.digits_length_le_iff (by decide : 1 < 2) _).mpr
    (lt_of_le_of_lt h ((Nat.digits_length_le_iff (by decide : 1 < 2) _).mp le_rfl))

/-- Automaton form of Walnut's `g_correctness` (`cloitre.tex`, lines 555–558) relating `dfaG` and
`autB` directly for `n ≥ 1`. -/
theorem dfaG_step_eq_pred_iff_autB_eq_two {n : ℕ} (hn : 1 ≤ n) :
    (∃ x len : ℕ, (Nat.digits 2 n).length ≤ len ∧ (Nat.digits 2 x).length ≤ len ∧
      Computability.pairedDigits 2 n x len ∈ dfaG.accepts ∧
      Computability.pairedDigits 2 (n - 1) x len ∈ dfaG.accepts) ↔
      autB.output (autB.eval ((Nat.digits 2 n).map (Fin.ofNat 2))) = 2 := by
  rw [autB_spec, ← gSeq_eq_pred_iff_bSeq_eq_two hn]
  constructor
  · rintro ⟨x, len, hn_len, hx_len, hw1, hw2⟩
    have hn1_len : (Nat.digits 2 (n - 1)).length ≤ len :=
      le_trans (digits2_length_mono (Nat.sub_le n 1)) hn_len
    have h1 := (dfaG_spec _).mp hw1
    have h2 := (dfaG_spec _).mp hw2
    rw [Computability.ofDigits_fst_pairedDigits (by decide) (max_le hn_len hx_len),
      Computability.ofDigits_snd_pairedDigits (by decide) (max_le hn_len hx_len)] at h1
    rw [Computability.ofDigits_fst_pairedDigits (by decide) (max_le hn1_len hx_len),
      Computability.ofDigits_snd_pairedDigits (by decide) (max_le hn1_len hx_len)] at h2
    exact ⟨x, h1.symm, h2.symm⟩
  · rintro ⟨x, hx1, hx2⟩
    refine ⟨x, max (Nat.digits 2 n).length (Nat.digits 2 x).length,
      le_max_left _ _, le_max_right _ _, ?_, ?_⟩
    · rw [dfaG_spec,
        Computability.ofDigits_fst_pairedDigits (by decide) le_rfl,
        Computability.ofDigits_snd_pairedDigits (by decide) le_rfl, hx1]
    · have hn1_len : (Nat.digits 2 (n - 1)).length ≤
          max (Nat.digits 2 n).length (Nat.digits 2 x).length :=
        le_trans (digits2_length_mono (Nat.sub_le n 1)) (le_max_left _ _)
      rw [dfaG_spec,
        Computability.ofDigits_fst_pairedDigits (by decide) (max_le hn1_len (le_max_right _ _)),
        Computability.ofDigits_snd_pairedDigits (by decide) (max_le hn1_len (le_max_right _ _)),
        hx2]

/-- Walnut `inequality_check` (`cloitre.tex`, lines 560–564): every word accepted by `dfaG`
satisfies `2 * n ≤ 3 * x ≤ 2 * n + 4`. -/
theorem dfaG_accepts_bounds (w : List (Fin 2 × Fin 2)) (hw : w ∈ dfaG.accepts) :
    let n := Nat.ofDigits 2 (w.map fun p ↦ (p.1 : ℕ))
    let x := Nat.ofDigits 2 (w.map fun p ↦ (p.2 : ℕ))
    2 * n ≤ 3 * x ∧ 3 * x ≤ 2 * n + 4 := by
  intro n x
  have hx : x = gSeq n := (dfaG_spec w).mp hw
  rw [hx]
  exact theorem_one_nat_bounds n

/-! ### 6. Section 4 Verification-Criterion Erratum (`ep1`–`ep6`) -/

/-- The six Walnut verification checks `ep1`–`ep6` for a relation `R : ℕ → ℕ → Prop` intended to
specify the run endpoints `e'_n` of `dPrime`. -/
def ShallitEPChecks (R : ℕ → ℕ → Prop) : Prop :=
  (∀ n : ℕ, ∃ x : ℕ, R n x) ∧
  (¬ ∃ n x y : ℕ, x ≠ y ∧ R n x ∧ R n y) ∧
  (∀ n x y : ℕ, R n x ∧ R (n + 1) y → x < y) ∧
  (∀ n x : ℕ, R n x → dPrime x ≠ dPrime (x + 1)) ∧
  (∀ n x y t : ℕ, R (n - 1) x ∧ R n y ∧ t ≥ x + 2 ∧ t < y → dPrime t = dPrime (x + 1)) ∧
  R 1 1

/-- Definitional unfolding of `ShallitEPChecks`. -/
theorem shallitEPChecks_def (R : ℕ → ℕ → Prop) :
    ShallitEPChecks R =
      ((∀ n : ℕ, ∃ x : ℕ, R n x) ∧
       (¬ ∃ n x y : ℕ, x ≠ y ∧ R n x ∧ R n y) ∧
       (∀ n x y : ℕ, R n x ∧ R (n + 1) y → x < y) ∧
       (∀ n x : ℕ, R n x → dPrime x ≠ dPrime (x + 1)) ∧
       (∀ n x y t : ℕ, R (n - 1) x ∧ R n y ∧ t ≥ x + 2 ∧ t < y → dPrime t = dPrime (x + 1)) ∧
       R 1 1) := (rfl)

/-- Counterexample sequence skipping `ePrime 4 = 5` (`epCounterexample n = ePrime n` for `n ≤ 3`
and `ePrime (n + 1)` for `n ≥ 4`), which satisfies `ShallitEPChecks` while differing from `ePrime`
at `n = 4`. -/
noncomputable def epCounterexample (n : ℕ) : ℕ :=
  if n ≤ 3 then ePrime n else ePrime (n + 1)

/-- Definitional unfolding of `epCounterexample`. -/
theorem epCounterexample_def (n : ℕ) :
    epCounterexample n = if n ≤ 3 then ePrime n else ePrime (n + 1) := (rfl)

/-- At index `0`, `epCounterexample 0 = 0`. -/
@[simp, grind =]
theorem epCounterexample_zero : epCounterexample 0 = 0 := by
  simp [epCounterexample_def]

/-- The graph of `epCounterexample` satisfies all six conditions `ep1`–`ep6` of
`ShallitEPChecks`. -/
theorem shallitEPChecks_epCounterexample :
    ShallitEPChecks (fun n x ↦ x = epCounterexample n) := by
  refine ⟨fun n ↦ ⟨epCounterexample n, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨n, x, y, hne, rfl, rfl⟩; exact hne rfl
  · rintro n x y ⟨rfl, rfl⟩
    rw [epCounterexample_def, epCounterexample_def]
    split_ifs with h1 h2 h2
    · rw [ePrime_def, ePrime_def]
      exact InfiniteWord.runEnd_strictMono dPrime (Nat.lt_succ_self n)
    · have hn3 : n = 3 := by omega
      subst hn3
      rw [ePrime_def, ePrime_def]
      exact (InfiniteWord.runEnd_strictMono dPrime (by decide : 3 < 4)).trans
        (InfiniteWord.runEnd_strictMono dPrime (by decide : 4 < 5))
    · omega
    · rw [ePrime_def, ePrime_def]
      exact InfiniteWord.runEnd_strictMono dPrime (Nat.lt_succ_self (n + 1))
  · rintro n x rfl
    rw [epCounterexample_def]
    split_ifs with hn
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · rw [ePrime_def]
        exact (InfiniteWord.ne_succ_runEnd hasFiniteRuns_dPrime (Nat.pos_of_ne_zero hn0)).symm
    · rw [ePrime_def]
      exact (InfiniteWord.ne_succ_runEnd hasFiniteRuns_dPrime (Nat.succ_pos n)).symm
  · rintro n x y t ⟨rfl, rfl, h1, h2⟩
    rcases lt_or_ge n 5 with hn5 | hn5
    · interval_cases n
      · have hx : epCounterexample (0 - 1) = 0 := by simp [epCounterexample_def]
        have hy : epCounterexample 0 = 0 := epCounterexample_zero; omega
      · have hx : epCounterexample (1 - 1) = 0 := by simp [epCounterexample_def]
        have hy : epCounterexample 1 = 1 := by simp [epCounterexample_def, ePrime_one]
        omega
      · have hx : epCounterexample (2 - 1) = 1 := by simp [epCounterexample_def, ePrime_one]
        have hy : epCounterexample 2 = 2 := by
          simpa [epCounterexample_def] using ePrime_three_mul_add_two 0
        omega
      · have hx : epCounterexample (3 - 1) = 2 := by
          simpa [epCounterexample_def] using ePrime_three_mul_add_two 0
        have hy : epCounterexample 3 = 4 := by
          simpa [epCounterexample_def, epsSeq_zero] using ePrime_three_mul_add_three 0
        omega
      · have hx : epCounterexample (4 - 1) = 4 := by
          simpa [epCounterexample_def, epsSeq_zero] using ePrime_three_mul_add_three 0
        have hy : epCounterexample 4 = 6 := by
          simpa [epCounterexample_def] using ePrime_three_mul_add_two 1
        omega
    · have hx : epCounterexample (n - 1) = ePrime n := by
        rw [epCounterexample_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
          show n - 1 + 1 = n by omega]
      have hy : epCounterexample n = ePrime (n + 1) := by
        rw [epCounterexample_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      have h1' : InfiniteWord.runEnd dPrime n + 1 ≤ t := by
        rw [← ePrime_def, ← hx]; omega
      have h2' : t ≤ InfiniteWord.runEnd dPrime (n + 1) := by
        rw [← ePrime_def]; exact Nat.le_of_lt (by rw [← hy]; exact h2)
      rw [hx, ePrime_def]
      exact InfiniteWord.eq_of_mem_Icc_runEnd hasFiniteRuns_dPrime (n := n + 1)
        (Nat.succ_pos n) h1' h2'
  · simp [epCounterexample_def, ePrime_one]

/-- `epCounterexample 4 = 6` differs from `ePrime 4 = 5`. -/
theorem epCounterexample_four_ne : epCounterexample 4 ≠ ePrime 4 := by
  have hce : epCounterexample 4 = 6 := by
    simpa [epCounterexample_def] using ePrime_three_mul_add_two 1
  have hep : ePrime 4 = 5 := by
    simpa [epsSeq_zero] using ePrime_three_mul_add_four 0
  omega

/-- Repaired verification criterion differing from `ShallitEPChecks` strictly by replacing strict
inequality `t < y` in `ep5` with `t ≤ y`. -/
def RepairedEPChecks (R : ℕ → ℕ → Prop) : Prop :=
  (∀ n : ℕ, ∃ x : ℕ, R n x) ∧
  (¬ ∃ n x y : ℕ, x ≠ y ∧ R n x ∧ R n y) ∧
  (∀ n x y : ℕ, R n x ∧ R (n + 1) y → x < y) ∧
  (∀ n x : ℕ, R n x → dPrime x ≠ dPrime (x + 1)) ∧
  (∀ n x y t : ℕ, R (n - 1) x ∧ R n y ∧ t ≥ x + 2 ∧ t ≤ y → dPrime t = dPrime (x + 1)) ∧
  R 1 1

/-- Definitional unfolding of `RepairedEPChecks`. -/
theorem repairedEPChecks_def (R : ℕ → ℕ → Prop) :
    RepairedEPChecks R =
      ((∀ n : ℕ, ∃ x : ℕ, R n x) ∧
       (¬ ∃ n x y : ℕ, x ≠ y ∧ R n x ∧ R n y) ∧
       (∀ n x y : ℕ, R n x ∧ R (n + 1) y → x < y) ∧
       (∀ n x : ℕ, R n x → dPrime x ≠ dPrime (x + 1)) ∧
       (∀ n x y t : ℕ, R (n - 1) x ∧ R n y ∧ t ≥ x + 2 ∧ t ≤ y → dPrime t = dPrime (x + 1)) ∧
       R 1 1) := (rfl)

/-- The true run-endpoint relation `fun n x ↦ x = ePrime n` satisfies `RepairedEPChecks`. -/
theorem repairedEPChecks_ePrime : RepairedEPChecks (fun n x ↦ x = ePrime n) := by
  refine ⟨fun n ↦ ⟨ePrime n, rfl⟩, ?_, ?_, ?_, ?_, ePrime_one.symm⟩
  · rintro ⟨n, x, y, hne, rfl, rfl⟩; exact hne rfl
  · rintro n x y ⟨rfl, rfl⟩
    rw [ePrime_def, ePrime_def]
    exact InfiniteWord.runEnd_strictMono dPrime (Nat.lt_succ_self n)
  · rintro n x rfl
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [ePrime_def]
      exact (InfiniteWord.ne_succ_runEnd hasFiniteRuns_dPrime (Nat.pos_of_ne_zero hn0)).symm
  · rintro n x y t ⟨rfl, rfl, h1, h2⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Nat.zero_sub, ePrime_zero] at h1 h2
      omega
    · rw [ePrime_def] at h1 h2 ⊢
      exact InfiniteWord.eq_of_mem_Icc_runEnd hasFiniteRuns_dPrime (Nat.pos_of_ne_zero hn0)
        (by omega) h2

/-- Any relation `R` satisfying `RepairedEPChecks` coincides with `fun n x ↦ x = ePrime n`. -/
theorem eq_ePrime_of_repairedEPChecks {R : ℕ → ℕ → Prop} (hR : RepairedEPChecks R) :
    ∀ n x : ℕ, R n x ↔ x = ePrime n := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h11⟩ := hR
  let f : ℕ → ℕ := fun n ↦ Classical.choose (h1 n)
  have hf_spec : ∀ n : ℕ, R n (f n) := fun n ↦ Classical.choose_spec (h1 n)
  have hf_uniq : ∀ n x : ℕ, R n x → x = f n := by
    intro n x hx; by_contra hne; exact h2 ⟨n, x, f n, hne, hx, hf_spec n⟩
  have hf1 : f 1 = 1 := (hf_uniq 1 1 h11).symm
  have hf_lt : ∀ n : ℕ, f n < f (n + 1) :=
    fun n ↦ h3 n (f n) (f (n + 1)) ⟨hf_spec n, hf_spec (n + 1)⟩
  have hf0 : f 0 = 0 := by
    have hlt := hf_lt 0
    rw [hf1] at hlt
    omega
  have hf_eq : ∀ n j : ℕ, 1 ≤ n → f (n - 1) + 2 ≤ j → j ≤ f n →
      dPrime j = dPrime (f (n - 1) + 1) :=
    fun n j _ hj1 hj2 ↦ h5 n (f (n - 1)) (f n) j ⟨hf_spec (n - 1), hf_spec n, hj1, hj2⟩
  have hf_ne : ∀ n : ℕ, 1 ≤ n → dPrime (f n + 1) ≠ dPrime (f (n - 1) + 1) := by
    intro n hn
    have hlt : f (n - 1) < f n := by
      have h := hf_lt (n - 1); rwa [Nat.sub_add_cancel hn] at h
    have hfn_eq : dPrime (f n) = dPrime (f (n - 1) + 1) := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hgt
      · rw [← heq]
      · exact hf_eq n (f n) hn hgt le_rfl
    rw [← hfn_eq]
    exact (h4 n (f n) (hf_spec n)).symm
  have he_eq : ∀ n : ℕ, ePrime n = f n := by
    intro n
    rw [ePrime_def]
    exact InfiniteWord.runEnd_eq_of_spec' hf0 hf_lt hf_ne hf_eq n
  intro n x
  rw [he_eq n]
  exact ⟨hf_uniq n x, fun hx ↦ hx ▸ hf_spec n⟩

end Papers.arxiv_2501_00784
