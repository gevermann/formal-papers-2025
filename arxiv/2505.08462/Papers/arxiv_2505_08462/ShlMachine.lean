module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. C. Cem Say, "Short and useful quantum
   proofs for sublogarithmic-space verifiers", arXiv:2505.08462,
   https://arxiv.org/abs/2505.08462. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08462.BinaryPadding
public import Papers.arxiv_2505_08462.CounterMachine
public import Papers.arxiv_2505_08462.ShlCore

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2505_08462.CounterMachineCompiler

/-!
# Stearns–Hartmanis–Lewis `O(log log n)`-Space Verifier for `L_S`

This module proves the main loop invariant (`shlMainLoop_spec`) and reusable specification
(`shlCore_spec`) for `shlStepCode`, and instantiates it to construct the standalone compiled
deterministic two-way `O(log log n)`-space Turing machine `shlMachine` deciding `shlLang`
(`shlLang_decidable_loglog_space`, Stearns–Hartmanis–Lewis 1965).
-/

public section

namespace Papers.arxiv_2505_08462

section ShlMainLoop

variable {α : Type} (P : CounterProg α) (proj : α → UpperSym)
  (embed : ShlLbl → P.L) (onDone rej : P.L)
  (hnhE : ∀ l, embed l ≠ P.acc ∧ embed l ≠ P.rej)
  (hcodeE : ∀ l, P.code (embed l) = shlStepCode proj embed onDone rej l)
  (w : List α)

include hnhE hcodeE

-- Main loop invariant for `shlStepCode`, by strong induction on `rem = w.length - |shlWord k|`.
private theorem shlMainLoop_spec (rem : ℕ) :
    ∀ k : ℕ, 0 < k →
      (w.map proj).take (shlWord k).length = shlWord k →
      (shlWord k).length ≤ w.length →
      w.length - (shlWord k).length = rem →
      let M := Nat.log 2 (w.length + 1) + 1
      let L := Nat.log 2 k + 1
      (∃ k' > 0, w.map proj = shlWord k' ∧
        ∃ T ≤ (12 * w.length + 40) * rem + 1,
          P.ReachesNH w ⟨embed .mainLoop, (shlWord k).length + 1, mkRegs L 0 0 0⟩
            ⟨onDone, w.length + 1, mkRegs (Nat.log 2 k' + 1) 0 0 0⟩ T M.size) ∨
      (w.map proj ∉ shlLang ∧
        ∃ T ≤ (12 * w.length + 40) * rem + 1, ∃ posI' regs',
          P.ReachesNH w ⟨embed .mainLoop, (shlWord k).length + 1, mkRegs L 0 0 0⟩
            ⟨rej, posI', regs'⟩ T M.size) := by
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro k hk hpre hle hrem M L
    have hL_le : L ≤ M := by
      have hk_lt : k < w.length := lt_of_lt_of_le (shlWord_length_gt k) hle
      exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    by_cases hdone : (shlWord k).length = w.length
    · have hwm : w.map proj = shlWord k := by
        have hlenm : (shlWord k).length = (w.map proj).length := by simp [hdone]
        rw [hlenm, List.take_length] at hpre
        exact hpre
      left
      refine ⟨k, hk, hwm, 1, by omega, ?_⟩
      apply CounterProg.ReachesNH.step_branchI (hnhE .mainLoop) (hcodeE .mainLoop)
        (by omega) (maxRegSize_mkRegs hL_le (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
      simp only [hdone, read_rightEnd_eq proj w]
      exact CounterProg.ReachesNH.refl
        (maxRegSize_mkRegs hL_le (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    · have hlt_w : (shlWord k).length < w.length := by omega
      by_cases hsep_at : (w.map proj)[(shlWord k).length]? = some .sep
      · have hBinfo := getElem?_of_take_shlWord hk hpre
        set B := (shlWord k).length - L
        have hB1 : 1 ≤ B := hBinfo.1
        have hBL : B + L = (shlWord k).length := hBinfo.2.1
        have hBsep : (w.map proj)[B - 1]? = some .sep := hBinfo.2.2.1
        have hBblk : ∀ j (hj : j < L),
            (w.map proj)[B + j]? = some ((binUpper k)[j]'(by rw [binUpper_length]; exact hj)) :=
          hBinfo.2.2.2
        have hL_pos : 1 ≤ L := by omega
        have hL_le_w : L ≤ w.length := by omega
        have hk_ub : k ≤ 2 ^ L - 1 := by
          have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
          dsimp only [L]; omega
        have hstep_main : P.ReachesNH w
            ⟨embed .mainLoop, (shlWord k).length + 1, mkRegs L 0 0 0⟩
            ⟨embed .scanT_step, B + L + 1, mkRegs L 0 0 0⟩ 1 M.size := by
          apply CounterProg.ReachesNH.step_branchI (hnhE .mainLoop) (hcodeE .mainLoop)
            (by omega) (maxRegSize_mkRegs hL_le (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
          have hread : mapTapeSym proj (readInput w ((shlWord k).length + 1)) = .sym .sep :=
            read_sym_eq proj w (by omega) (by simpa using hsep_at)
          simp only [hread]
          rw [← hBL]
          exact CounterProg.ReachesNH.refl
            (maxRegSize_mkRegs hL_le (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
        by_cases hroll : k = 2 ^ L - 1
        · -- ROLLOVER CASE: `k = 2^L - 1`.
          have hbin_k : binUpper k = List.replicate L .one := by
            rw [hroll]; exact binUpper_two_pow_sub_one hL_pos
          have hones_k : ∀ j < L, (w.map proj)[B + j]? = some .one := by
            intro j hj; rw [hBblk j hj]; simp [hbin_k]
          have hto_clear1 : P.ReachesNH w
              ⟨embed .mainLoop, (shlWord k).length + 1, mkRegs L 0 0 0⟩
              ⟨embed .roll_clear1, (shlWord k).length + 1, mkRegs L L 0 0⟩ (5 * L + 5) M.size := by
            have h2 := scanT_reaches P proj embed onDone rej hnhE hcodeE w L 0 L (B + L + 1) M
              (by omega) (by omega) hL_le (by omega) fun j hj => by
                rw [show B + L + 1 - 2 - j = B + (L - 1 - j) by omega]
                exact hones_k (L - 1 - j) (by omega)
            rw [show B + L + 1 - L = B + 1 by omega, zero_add] at h2
            have h3 : P.ReachesNH w ⟨embed .scanT_step, B + 1, mkRegs L L 0 0⟩
                ⟨embed .roll_findSep, B, mkRegs L L 0 0⟩ 2 M.size := by
              apply CounterProg.ReachesNH.step_moveI (hnhE .scanT_step) (hcodeE .scanT_step)
                (by omega) ⟨by omega, fun _ h => by simp at h⟩
                (maxRegSize_mkRegs hL_le hL_le (Nat.zero_le _) (Nat.zero_le _))
              simp only [Move.apply_eq, Nat.add_sub_cancel]
              apply CounterProg.ReachesNH.step_branchI (hnhE .scanT_chk) (hcodeE .scanT_chk)
                (by omega) (maxRegSize_mkRegs hL_le hL_le (Nat.zero_le _) (Nat.zero_le _))
              simp only [read_sym_eq proj w hB1 hBsep]
              exact CounterProg.ReachesNH.refl
                (maxRegSize_mkRegs hL_le hL_le (Nat.zero_le _) (Nat.zero_le _))
            have h4 := roll_findSep_reaches P proj embed onDone rej hnhE hcodeE w L L L B M
              (by omega) hL_le hL_le hones_k (by rwa [hBL])
            rw [hBL] at h4
            simpa [max_self, show 1 + 3 * L + 2 + (2 * L + 2) = 5 * L + 5 by omega] using
              ((hstep_main.trans h2).trans h3).trans h4
          have hbin_succ : binUpper (k + 1) = .one :: List.replicate L .zero := by
            have hk1 : k + 1 = 2 ^ L := by have : 1 ≤ 2 ^ L := Nat.one_le_two_pow; omega
            rw [hk1]; exact binUpper_two_pow L
          have hlen_succ : (shlWord (k + 1)).length = (shlWord k).length + L + 2 := by
            simp [shlWord_succ, hbin_succ]; omega
          by_cases hone_next : (w.map proj)[(shlWord k).length + 1]? = some .one
          · have hlt_next : (shlWord k).length + 1 < w.length := by
              by_contra hge
              rw [List.getElem?_eq_none (by simp; omega)] at hone_next; simp at hone_next
            have hto_zloop : P.ReachesNH w
                ⟨embed .roll_clear1, (shlWord k).length + 1, mkRegs L L 0 0⟩
                ⟨embed .roll_zeroLoop, (shlWord k).length + 2, mkRegs L 0 L 0⟩ 4 M.size := by
              apply CounterProg.ReachesNH.step_clear (hnhE .roll_clear1) (hcodeE .roll_clear1)
                (by omega) (maxRegSize_mkRegs hL_le hL_le (Nat.zero_le _) (Nat.zero_le _))
              simp only [update_mkRegs_1]
              apply CounterProg.ReachesNH.step_moveI (hnhE .roll_stepOne) (hcodeE .roll_stepOne)
                (by omega) ⟨fun _ h => by simp at h, by omega⟩
                (maxRegSize_mkRegs hL_le (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
              simp only [Move.apply_eq,
                show (shlWord k).length + 1 + 1 = (shlWord k).length + 2 by omega]
              apply CounterProg.ReachesNH.step_branchI (hnhE .roll_chkOne) (hcodeE .roll_chkOne)
                (by omega) (maxRegSize_mkRegs hL_le (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
              have hread : mapTapeSym proj (readInput w ((shlWord k).length + 2)) = .sym .one :=
                read_sym_eq proj w (by omega) (by simpa using hone_next)
              simp only [hread]
              apply CounterProg.ReachesNH.step_copy (hnhE .roll_copyL) (hcodeE .roll_copyL)
                (by omega) (maxRegSize_mkRegs hL_le (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
              simp only [mkRegs_0, update_mkRegs_2]
              exact CounterProg.ReachesNH.refl
                (maxRegSize_mkRegs hL_le (Nat.zero_le _) hL_le (Nat.zero_le _))
            by_cases hzeros : ∀ j < L, (w.map proj)[(shlWord k).length + 2 + j]? = some .zero
            · have hlen_succ_le : (shlWord (k + 1)).length ≤ w.length := by
                have hz := hzeros (L - 1) (by omega)
                by_contra hgt
                rw [List.getElem?_eq_none (by simp; omega)] at hz; simp at hz
              have hL1_le : L + 1 ≤ M := by
                have hk1_lt : k + 1 < w.length :=
                  lt_of_lt_of_le (shlWord_length_gt (k + 1)) hlen_succ_le
                have hk1_eq : k + 1 = 2 ^ L := by have : 1 ≤ 2 ^ L := Nat.one_le_two_pow; omega
                have hlog : L ≤ Nat.log 2 (w.length + 1) :=
                  Nat.le_log_of_pow_le (by norm_num) (by omega)
                omega
              have hlog_succ : Nat.log 2 (k + 1) + 1 = L + 1 := by
                have hk1_eq : k + 1 = 2 ^ L := by have : 1 ≤ 2 ^ L := Nat.one_le_two_pow; omega
                rw [hk1_eq, Nat.log_pow (by norm_num)]
              have hzloop := checkZeros_reaches P proj embed onDone rej hnhE hcodeE w
                .roll_zeroLoop .roll_stepZero .roll_chkZero .roll_afterZeros rfl rfl rfl
                L 0 L ((shlWord k).length + 2) M (by omega) hL_le (Nat.zero_le _) hL_le hzeros
              have hafter : P.ReachesNH w
                  ⟨embed .roll_afterZeros, (shlWord k).length + 2 + L, mkRegs L 0 0 0⟩
                  ⟨embed .mainLoop, (shlWord (k + 1)).length + 1,
                    mkRegs (L + 1) 0 0 0⟩ 2 M.size := by
                apply CounterProg.ReachesNH.step_moveI (hnhE .roll_afterZeros)
                  (hcodeE .roll_afterZeros) (by omega) ⟨fun _ h => by simp at h, by omega⟩
                  (maxRegSize_mkRegs hL_le (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
                simp only [Move.apply_eq,
                  show (shlWord k).length + 2 + L + 1 = (shlWord (k + 1)).length + 1 by omega]
                apply CounterProg.ReachesNH.step_inc (hnhE .roll_incL) (hcodeE .roll_incL)
                  (by omega)
                  (maxRegSize_mkRegs hL_le (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
                simp only [mkRegs_0, update_mkRegs_0]
                exact CounterProg.ReachesNH.refl
                  (maxRegSize_mkRegs hL1_le (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
              have hpre_succ : (w.map proj).take (shlWord (k + 1)).length = shlWord (k + 1) := by
                apply take_shlWord_succ_of_elems hpre (by simpa using hlen_succ_le) hsep_at
                intro j hj
                cases j with
                | zero => simpa [hbin_succ] using hone_next
                | succ j =>
                  have hj' : j < L := by simp [hbin_succ] at hj; omega
                  rw [show (shlWord k).length + 1 + (j + 1) = (shlWord k).length + 2 + j by omega]
                  simpa [hbin_succ, hj'] using hzeros j hj'
              have hstep_all : P.ReachesNH w
                  ⟨embed .mainLoop, (shlWord k).length + 1, mkRegs L 0 0 0⟩
                  ⟨embed .mainLoop, (shlWord (k + 1)).length + 1,
                    mkRegs (Nat.log 2 (k + 1) + 1) 0 0 0⟩
                  (8 * L + 12) M.size := by
                rw [hlog_succ]
                simpa [max_self, show 5 * L + 5 + 4 + (3 * L + 1) + 2 = 8 * L + 12 by omega]
                  using ((hto_clear1.trans hto_zloop).trans hzloop).trans hafter
              set rem' := w.length - (shlWord (k + 1)).length
              have hrem_eq : rem = rem' + (L + 2) := by omega
              rcases ih rem' (by omega) (k + 1) (Nat.succ_pos k) hpre_succ hlen_succ_le rfl with
                ⟨k', hk', hwm, T', hT', hrec⟩ | ⟨hnot, T', hT', posI', regs', hrec⟩
              · left
                refine ⟨k', hk', hwm, 8 * L + 12 + T', by nlinarith, ?_⟩
                simpa [M, max_self] using hstep_all.trans hrec
              · right
                refine ⟨hnot, 8 * L + 12 + T', by nlinarith, posI', regs', ?_⟩
                simpa [M, max_self] using hstep_all.trans hrec
            · obtain ⟨T', hT', posI', regs', hrej⟩ := checkZeros_reject P proj embed onDone rej
                hnhE hcodeE w .roll_zeroLoop .roll_stepZero .roll_chkZero .roll_afterZeros
                rfl rfl rfl L 0 L ((shlWord k).length + 2) M (by omega) hL_le (Nat.zero_le _)
                hL_le hzeros
              have hnot : w.map proj ∉ shlLang := by
                apply not_mem_shlLang_of_prefix_ne hpre (by simp; omega)
                intro hbad; apply hzeros; intro j hj
                have hg := congrArg (fun l => l[(shlWord k).length + 2 + j]?) hbad
                rw [List.getElem?_take_of_lt (by omega)] at hg
                have hsub :
                    (shlWord k).length + 2 + j - (shlWord k ++ [UpperSym.sep]).length = j + 1 := by
                  simp; omega
                rw [hg, shlWord_succ, List.getElem?_append_right (by simp; omega), hsub]
                simp [hbin_succ, hj]
              right
              have hrem_pos : 1 ≤ rem := by omega
              refine ⟨hnot, 5 * L + 5 + 4 + T', by nlinarith, posI', regs', ?_⟩
              simpa [max_self] using (hto_clear1.trans hto_zloop).trans hrej
          · have hrej : P.ReachesNH w
                ⟨embed .roll_clear1, (shlWord k).length + 1, mkRegs L L 0 0⟩
                ⟨rej, (shlWord k).length + 2, mkRegs L 0 0 0⟩ 3 M.size := by
              apply CounterProg.ReachesNH.step_clear (hnhE .roll_clear1) (hcodeE .roll_clear1)
                (by omega) (maxRegSize_mkRegs hL_le hL_le (Nat.zero_le _) (Nat.zero_le _))
              simp only [update_mkRegs_1]
              apply CounterProg.ReachesNH.step_moveI (hnhE .roll_stepOne) (hcodeE .roll_stepOne)
                (by omega) ⟨fun _ h => by simp at h, by omega⟩
                (maxRegSize_mkRegs hL_le (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
              simp only [Move.apply_eq,
                show (shlWord k).length + 1 + 1 = (shlWord k).length + 2 by omega]
              apply CounterProg.ReachesNH.step_branchI (hnhE .roll_chkOne) (hcodeE .roll_chkOne)
                (by omega) (maxRegSize_mkRegs hL_le (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
              have hne := read_sym_ne proj w (pos := (shlWord k).length + 2) (s := .one) (by omega)
                (by simpa using hone_next)
              cases hm : mapTapeSym proj (readInput w ((shlWord k).length + 2)) with
              | leftEnd | rightEnd =>
                exact CounterProg.ReachesNH.refl
                  (maxRegSize_mkRegs hL_le (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
              | sym s =>
                cases s with
                | one => exact absurd hm hne
                | zero | sep =>
                  exact CounterProg.ReachesNH.refl
                    (maxRegSize_mkRegs hL_le (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
            have hnot : w.map proj ∉ shlLang := by
              apply not_mem_shlLang_of_prefix_ne hpre (by simp; omega)
              intro hbad; apply hone_next
              have hg := congrArg (fun l => l[(shlWord k).length + 1]?) hbad
              rw [List.getElem?_take_of_lt (by omega)] at hg
              rw [hg, shlWord_succ, List.getElem?_append_right (by simp)]
              simp [hbin_succ]
            right
            have hrem_pos : 1 ≤ rem := by omega
            refine ⟨hnot, 5 * L + 5 + 3, by nlinarith, (shlWord k).length + 2, mkRegs L 0 0 0, ?_⟩
            simpa [max_self] using hto_clear1.trans hrej
        · -- NON-ROLLOVER CASE: `k < 2^L - 1`.
          have hk_lt : k < 2 ^ L - 1 := by omega
          obtain ⟨t, ht_lt, ht_ones, ht_zero⟩ := exists_trailing_ones_lt hk hk_lt
          have ht_le : t ≤ M := by omega
          have hlog_succ : Nat.log 2 (k + 1) = Nat.log 2 k := log_succ_of_lt hk hk_lt
          have hlen_bin_succ : (binUpper (k + 1)).length = L := by rw [binUpper_length, hlog_succ]
          have hlen_succ : (shlWord (k + 1)).length = B + 2 * L + 1 := by
            simp [shlWord_succ, hlen_bin_succ]; omega
          have hbit_k : ∀ j (hj : j < L),
              (w.map proj)[B + j]? = some (boolToUpper (k.testBit (L - 1 - j))) := by
            intro j hj; rw [hBblk j hj, binUpper_getElem_of_pos hk hj]; rfl
          have hbit_succ : ∀ j (hj : j < L),
              (binUpper (k + 1))[j]'(by rw [hlen_bin_succ]; exact hj) =
                boolToUpper ((k + 1).testBit (L - 1 - j)) := by
            intro j hj
            rw [binUpper_getElem_of_pos (Nat.succ_pos k) (by rw [hlog_succ]; exact hj)]
            simp [hlog_succ, L]
          have htb_succ := testBit_succ_of_trailing_ones ht_ones ht_zero
          have hto_goR1 : P.ReachesNH w
              ⟨embed .mainLoop, (shlWord k).length + 1, mkRegs L 0 0 0⟩
              ⟨embed .nr_goR1_loop, B + L - t + 1, mkRegs L t L 0⟩ (3 * t + 5) M.size := by
            have h2 := scanT_reaches P proj embed onDone rej hnhE hcodeE w L 0 t (B + L + 1) M
              (by omega) (by omega) hL_le (by omega) fun j hj => by
                rw [show B + L + 1 - 2 - j = B + (L - 1 - j) by omega,
                  hbit_k (L - 1 - j) (by omega), show L - 1 - (L - 1 - j) = j by omega,
                  ht_ones j hj]; rfl
            rw [show B + L + 1 - t = B + L - t + 1 by omega, zero_add] at h2
            have h3 : P.ReachesNH w ⟨embed .scanT_step, B + L - t + 1, mkRegs L t 0 0⟩
                ⟨embed .nr_goR1_loop, B + L - t + 1, mkRegs L t L 0⟩ 4 M.size := by
              apply CounterProg.ReachesNH.step_moveI (hnhE .scanT_step) (hcodeE .scanT_step)
                (by omega) ⟨by omega, fun _ h => by simp at h⟩
                (maxRegSize_mkRegs hL_le ht_le (Nat.zero_le _) (Nat.zero_le _))
              simp only [Move.apply_eq, Nat.add_sub_cancel]
              apply CounterProg.ReachesNH.step_branchI (hnhE .scanT_chk) (hcodeE .scanT_chk)
                (by omega) (maxRegSize_mkRegs hL_le ht_le (Nat.zero_le _) (Nat.zero_le _))
              have hread : mapTapeSym proj (readInput w (B + L - t)) = .sym .zero := by
                apply read_sym_eq proj w (by omega)
                rw [show B + L - t - 1 = B + (L - 1 - t) by omega,
                  hbit_k (L - 1 - t) (by omega), show L - 1 - (L - 1 - t) = t by omega, ht_zero]
                rfl
              simp only [hread]
              apply CounterProg.ReachesNH.step_copy (hnhE .nr_copyL1) (hcodeE .nr_copyL1)
                (by omega) (maxRegSize_mkRegs hL_le ht_le (Nat.zero_le _) (Nat.zero_le _))
              simp only [mkRegs_0, update_mkRegs_2]
              apply CounterProg.ReachesNH.step_moveI (hnhE .nr_goR1_init) (hcodeE .nr_goR1_init)
                (by omega) ⟨fun _ h => by simp at h, by omega⟩
                (maxRegSize_mkRegs hL_le ht_le hL_le (Nat.zero_le _))
              simpa [Move.apply_eq] using CounterProg.ReachesNH.refl (P := P) (w := w)
                (maxRegSize_mkRegs hL_le ht_le hL_le (Nat.zero_le _))
            simpa [max_self, show 1 + 3 * t + 4 = 3 * t + 5 by omega] using
              (hstep_main.trans h2).trans h3
          have hshl_succ_elem : ∀ j (hj : j < L),
              (shlWord (k + 1))[B + L + 1 + j]? =
                some (boolToUpper ((k + 1).testBit (L - 1 - j))) := by
            intro j hj
            have hsub : B + L + 1 + j - (shlWord k ++ [UpperSym.sep]).length = j := by
              simp; omega
            rw [shlWord_succ, List.getElem?_append_right (by simp; omega), hsub,
              List.getElem?_eq_getElem (by rw [hlen_bin_succ]; exact hj), hbit_succ j hj]
          by_cases hgo_ok : B + L - t + 1 + L ≤ w.length
          · have hgo := nr_goR1_reaches P proj embed onDone rej hnhE hcodeE w L t L
              (B + L - t + 1) M
              hgo_ok hL_le ht_le hL_le
            rw [show B + L - t + 1 + L = B + 2 * L - t + 1 by omega] at hgo
            by_cases hone_t : (w.map proj)[B + 2 * L - t]? = some .one
            · have hto_zloop : P.ReachesNH w
                  ⟨embed .nr_chkOne, B + 2 * L - t + 1, mkRegs L t 0 0⟩
                  ⟨embed .nr_zeroLoop, B + 2 * L - t + 1, mkRegs L t t 0⟩ 2 M.size := by
                apply CounterProg.ReachesNH.step_branchI (hnhE .nr_chkOne) (hcodeE .nr_chkOne)
                  (by omega) (maxRegSize_mkRegs hL_le ht_le (Nat.zero_le _) (Nat.zero_le _))
                have hread : mapTapeSym proj (readInput w (B + 2 * L - t + 1)) = .sym .one :=
                  read_sym_eq proj w (by omega) (by simpa using hone_t)
                simp only [hread]
                apply CounterProg.ReachesNH.step_copy (hnhE .nr_copyT1) (hcodeE .nr_copyT1)
                  (by omega) (maxRegSize_mkRegs hL_le ht_le (Nat.zero_le _) (Nat.zero_le _))
                simp only [update_mkRegs_2]
                exact CounterProg.ReachesNH.refl
                  (maxRegSize_mkRegs hL_le ht_le ht_le (Nat.zero_le _))
              by_cases hzeros_t : ∀ j < t, (w.map proj)[B + 2 * L - t + 1 + j]? = some .zero
              · have hlen_succ_le : (shlWord (k + 1)).length ≤ w.length := by
                  cases t with
                  | zero => omega
                  | succ t' =>
                    have hz := hzeros_t t' (Nat.lt_succ_self t')
                    by_contra hgt
                    rw [List.getElem?_eq_none (by simp; omega)] at hz; simp at hz
                have hzloop := checkZeros_reaches P proj embed onDone rej hnhE hcodeE w
                  .nr_zeroLoop .nr_zeroStep .nr_zeroChk .nr_chkEnd rfl rfl rfl
                  L t t (B + 2 * L - t + 1) M (by omega) hL_le ht_le ht_le hzeros_t
                rw [show B + 2 * L - t + 1 + t = B + 2 * L + 1 by omega] at hzloop
                by_cases hend_ok : mapTapeSym proj (readInput w (B + 2 * L + 2)) = .sym .sep ∨
                    mapTapeSym proj (readInput w (B + 2 * L + 2)) = .rightEnd
                · have hto_pref : P.ReachesNH w
                      ⟨embed .nr_chkEnd, B + 2 * L + 1, mkRegs L t 0 0⟩
                      ⟨embed .nr_prefStep, B + 1 + (L - 1 - t), mkRegs L t 0 0⟩
                      (2 * t + 2 * L + 8) M.size := by
                    have hce : P.ReachesNH w ⟨embed .nr_chkEnd, B + 2 * L + 1, mkRegs L t 0 0⟩
                        ⟨embed .nr_backT_loop, B + 2 * L + 1, mkRegs L t t 0⟩ 4 M.size := by
                      apply CounterProg.ReachesNH.step_moveI (hnhE .nr_chkEnd) (hcodeE .nr_chkEnd)
                        (by omega) ⟨fun _ h => by simp at h, by omega⟩
                        (maxRegSize_mkRegs hL_le ht_le (Nat.zero_le _) (Nat.zero_le _))
                      simp only [Move.apply_eq, show B + 2 * L + 1 + 1 = B + 2 * L + 2 by omega]
                      apply CounterProg.ReachesNH.step_branchI (hnhE .nr_chkEndBr)
                        (hcodeE .nr_chkEndBr) (by omega)
                        (maxRegSize_mkRegs hL_le ht_le (Nat.zero_le _) (Nat.zero_le _))
                      have hcont : P.ReachesNH w
                          ⟨embed .nr_backT_copy, B + 2 * L + 2, mkRegs L t 0 0⟩
                          ⟨embed .nr_backT_loop, B + 2 * L + 1, mkRegs L t t 0⟩ 2 M.size := by
                        apply CounterProg.ReachesNH.step_copy (hnhE .nr_backT_copy)
                          (hcodeE .nr_backT_copy) (by omega)
                          (maxRegSize_mkRegs hL_le ht_le (Nat.zero_le _) (Nat.zero_le _))
                        simp only [update_mkRegs_2]
                        apply CounterProg.ReachesNH.step_moveI (hnhE .nr_backT_init)
                          (hcodeE .nr_backT_init) (by omega) ⟨by omega, fun _ h => by simp at h⟩
                          (maxRegSize_mkRegs hL_le ht_le ht_le (Nat.zero_le _))
                        simpa [Move.apply_eq, show B + 2 * L + 2 - 1 = B + 2 * L + 1 by omega] using
                          CounterProg.ReachesNH.refl (P := P) (w := w)
                            (maxRegSize_mkRegs hL_le ht_le ht_le (Nat.zero_le _))
                      rcases hend_ok with h | h <;> simp only [h] <;> exact hcont
                    have hbt := walkL_loop_reaches P proj embed onDone rej hnhE hcodeE w
                      .nr_backT_loop .nr_backT_step (embed .nr_backL_copy) rfl rfl
                      L t t (B + 2 * L + 1) M (by omega) (by omega) hL_le ht_le ht_le
                    have hbl_pre : P.ReachesNH w
                        ⟨embed .nr_backL_copy, B + 2 * L + 1 - t, mkRegs L t 0 0⟩
                        ⟨embed .nr_backL_loop, B + 2 * L - t, mkRegs L t L 0⟩ 2 M.size := by
                      apply CounterProg.ReachesNH.step_copy (hnhE .nr_backL_copy)
                        (hcodeE .nr_backL_copy) (by omega)
                        (maxRegSize_mkRegs hL_le ht_le (Nat.zero_le _) (Nat.zero_le _))
                      simp only [mkRegs_0, update_mkRegs_2]
                      apply CounterProg.ReachesNH.step_moveI (hnhE .nr_backL_init)
                        (hcodeE .nr_backL_init) (by omega) ⟨by omega, fun _ h => by simp at h⟩
                        (maxRegSize_mkRegs hL_le ht_le hL_le (Nat.zero_le _))
                      simpa [Move.apply_eq,
                        show B + 2 * L + 1 - t - 1 = B + 2 * L - t by omega] using
                        CounterProg.ReachesNH.refl (P := P) (w := w)
                          (maxRegSize_mkRegs hL_le ht_le hL_le (Nat.zero_le _))
                    have hbl := walkL_loop_reaches P proj embed onDone rej hnhE hcodeE w
                      .nr_backL_loop .nr_backL_step (embed .nr_prefStep) rfl rfl
                      L t L (B + 2 * L - t) M (by omega) (by omega) hL_le ht_le hL_le
                    rw [show B + 2 * L - t - L = B + 1 + (L - 1 - t) by omega] at hbl
                    simpa [max_self,
                      show 4 + (2 * t + 1) + (2 + (2 * L + 1)) = 2 * t + 2 * L + 8 by omega]
                      using (hce.trans hbt).trans (hbl_pre.trans hbl)
                  have hbits_p : ∀ j < L - 1 - t,
                      (w.map proj)[B + j]? = some .zero ∨ (w.map proj)[B + j]? = some .one := by
                    intro j hj; rw [hbit_k j (by omega)]
                    cases k.testBit (L - 1 - j) <;> simp [boolToUpper_eq]
                  by_cases hpref_ok : ∀ j < L - 1 - t,
                      (w.map proj)[B + L + 1 + j]? = (w.map proj)[B + j]?
                  · have hpref := nr_pref_reaches P proj embed onDone rej hnhE hcodeE w
                      B L t (L - 1 - t) M hB1 (by omega) hL_le ht_le hBsep hbits_p hpref_ok
                    have hadv : P.ReachesNH w ⟨embed .nr_done_clear1, B, mkRegs L t 0 0⟩
                        ⟨embed .mainLoop, (shlWord (k + 1)).length + 1, mkRegs L 0 0 0⟩
                        (4 * L + 7) M.size := by
                      have ha1_pre : P.ReachesNH w ⟨embed .nr_done_clear1, B, mkRegs L t 0 0⟩
                          ⟨embed .nr_adv1_loop, B + 1, mkRegs L 0 L 0⟩ 3 M.size := by
                        apply CounterProg.ReachesNH.step_clear (hnhE .nr_done_clear1)
                          (hcodeE .nr_done_clear1) (by omega)
                          (maxRegSize_mkRegs hL_le ht_le (Nat.zero_le _) (Nat.zero_le _))
                        simp only [update_mkRegs_1]
                        apply CounterProg.ReachesNH.step_copy (hnhE .nr_adv1_copy)
                          (hcodeE .nr_adv1_copy) (by omega)
                          (maxRegSize_mkRegs hL_le (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
                        simp only [mkRegs_0, update_mkRegs_2]
                        apply CounterProg.ReachesNH.step_moveI (hnhE .nr_adv1_init)
                          (hcodeE .nr_adv1_init) (by omega) ⟨fun _ h => by simp at h, by omega⟩
                          (maxRegSize_mkRegs hL_le (Nat.zero_le _) hL_le (Nat.zero_le _))
                        simpa [Move.apply_eq] using CounterProg.ReachesNH.refl (P := P) (w := w)
                          (maxRegSize_mkRegs hL_le (Nat.zero_le _) hL_le (Nat.zero_le _))
                      have ha1 := walkR_loop_reaches P proj embed onDone rej hnhE hcodeE w
                        .nr_adv1_loop .nr_adv1_step (embed .nr_adv2_copy) rfl rfl
                        L 0 L (B + 1) M (by omega) hL_le (Nat.zero_le _) hL_le
                      have ha2_pre : P.ReachesNH w ⟨embed .nr_adv2_copy, B + 1 + L, mkRegs L 0 0 0⟩
                          ⟨embed .nr_adv2_loop, B + 2 + L, mkRegs L 0 L 0⟩ 2 M.size := by
                        apply CounterProg.ReachesNH.step_copy (hnhE .nr_adv2_copy)
                          (hcodeE .nr_adv2_copy) (by omega)
                          (maxRegSize_mkRegs hL_le (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
                        simp only [mkRegs_0, update_mkRegs_2]
                        apply CounterProg.ReachesNH.step_moveI (hnhE .nr_adv2_init)
                          (hcodeE .nr_adv2_init) (by omega) ⟨fun _ h => by simp at h, by omega⟩
                          (maxRegSize_mkRegs hL_le (Nat.zero_le _) hL_le (Nat.zero_le _))
                        simpa [Move.apply_eq, show B + 1 + L + 1 = B + 2 + L by omega] using
                          CounterProg.ReachesNH.refl (P := P) (w := w)
                            (maxRegSize_mkRegs hL_le (Nat.zero_le _) hL_le (Nat.zero_le _))
                      have ha2 := walkR_loop_reaches P proj embed onDone rej hnhE hcodeE w
                        .nr_adv2_loop .nr_adv2_step (embed .mainLoop) rfl rfl
                        L 0 L (B + 2 + L) M (by omega) hL_le (Nat.zero_le _) hL_le
                      rw [show B + 2 + L + L = (shlWord (k + 1)).length + 1 by omega] at ha2
                      simpa [max_self,
                        show 3 + (2 * L + 1) + (2 + (2 * L + 1)) = 4 * L + 7 by omega]
                        using (ha1_pre.trans ha1).trans (ha2_pre.trans ha2)
                    have hpre_succ :
                        (w.map proj).take (shlWord (k + 1)).length = shlWord (k + 1) := by
                      apply take_shlWord_succ_of_elems hpre (by simpa using hlen_succ_le) hsep_at
                      intro j hj
                      have hjL : j < L := by omega
                      rw [hbit_succ j hjL, htb_succ (L - 1 - j)]
                      by_cases hlt1 : L - 1 - j < t
                      · simp only [hlt1, ↓reduceIte, boolToUpper_eq]
                        have hzj := hzeros_t (j - (L - t)) (by omega)
                        rwa [show B + 2 * L - t + 1 + (j - (L - t)) =
                          (shlWord k).length + 1 + j by omega] at hzj
                      · by_cases heq1 : L - 1 - j = t
                        · simp only [heq1, lt_irrefl, ↓reduceIte, boolToUpper_eq]
                          rwa [show B + 2 * L - t = (shlWord k).length + 1 + j by omega] at hone_t
                        · simp only [hlt1, heq1, ↓reduceIte]
                          have hpj := hpref_ok j (by omega)
                          rw [hbit_k j hjL] at hpj
                          rwa [show B + L + 1 + j = (shlWord k).length + 1 + j by omega] at hpj
                    have hstep_all :=
                      (((((hto_goR1.trans hgo).trans hto_zloop).trans hzloop).trans
                        hto_pref).trans hpref).trans hadv
                    have hstep_le :
                        3 * t + 5 + (3 * L + 2) + 2 + (3 * t + 1) + (2 * t + 2 * L + 8) +
                          ((L - 1 - t) * (4 * L + 9) + 2) + (4 * L + 7) ≤
                        (12 * w.length + 40) * (L + 1) := by
                      have h1 : (L - 1 - t) * (4 * L + 9) ≤ L * (4 * L + 9) :=
                        Nat.mul_le_mul_right _ (by omega)
                      have h2 : L * (4 * L + 9) ≤ (4 * w.length + 9) * L := by
                        have := Nat.mul_le_mul_right L hL_le_w
                        calc L * (4 * L + 9) = 4 * (L * L) + 9 * L := by ring
                          _ ≤ 4 * (w.length * L) + 9 * L := by omega
                          _ = (4 * w.length + 9) * L := by ring
                      have h3 : (12 * w.length + 40) * (L + 1) =
                          12 * (w.length * L) + 12 * w.length + 40 * L + 40 := by ring
                      have h4 : (4 * w.length + 9) * L = 4 * (w.length * L) + 9 * L := by ring
                      omega
                    set rem' := w.length - (shlWord (k + 1)).length
                    have hrem_eq : rem = rem' + (L + 1) := by omega
                    have hrec_call :=
                      ih rem' (by omega) (k + 1) (Nat.succ_pos k) hpre_succ hlen_succ_le rfl
                    have hL_eq : Nat.log 2 (k + 1) + 1 = L := by rw [hlog_succ]
                    rw [hL_eq] at hrec_call
                    rcases hrec_call with
                      ⟨k', hk', hwm, T', hT', hrec⟩ | ⟨hnot, T', hT', posI', regs', hrec⟩
                    · left
                      refine ⟨k', hk', hwm,
                        3 * t + 5 + (3 * L + 2) + 2 + (3 * t + 1) + (2 * t + 2 * L + 8) +
                          ((L - 1 - t) * (4 * L + 9) + 2) + (4 * L + 7) + T', ?_, ?_⟩
                      · have : (12 * w.length + 40) * (L + 1) + (12 * w.length + 40) * rem' =
                            (12 * w.length + 40) * rem := by rw [hrem_eq]; ring
                        omega
                      · simpa [M, max_self] using hstep_all.trans hrec
                    · right
                      refine ⟨hnot,
                        3 * t + 5 + (3 * L + 2) + 2 + (3 * t + 1) + (2 * t + 2 * L + 8) +
                          ((L - 1 - t) * (4 * L + 9) + 2) + (4 * L + 7) + T',
                        ?_, posI', regs', ?_⟩
                      · have : (12 * w.length + 40) * (L + 1) + (12 * w.length + 40) * rem' =
                            (12 * w.length + 40) * rem := by rw [hrem_eq]; ring
                        omega
                      · simpa [M, max_self] using hstep_all.trans hrec
                  · obtain ⟨T', hT', posI', regs', hrej⟩ := nr_pref_reject P proj embed onDone rej
                      hnhE hcodeE w B L t (L - 1 - t) M (by omega) hL_le ht_le hbits_p hpref_ok
                    have hnot : w.map proj ∉ shlLang := by
                      apply not_mem_shlLang_of_prefix_ne hpre (by simp; omega)
                      intro hbad; apply hpref_ok; intro j hj
                      have hg := congrArg (fun l => l[B + L + 1 + j]?) hbad
                      rw [List.getElem?_take_of_lt (by omega)] at hg
                      rw [hg, hshl_succ_elem j (by omega), hbit_k j (by omega),
                        htb_succ (L - 1 - j)]
                      have hgt1 : ¬ L - 1 - j < t := by omega
                      have hne1 : L - 1 - j ≠ t := by omega
                      simp [hgt1, hne1]
                    right
                    have h1 : (L - 1 - t) * (4 * L + 9) ≤ L * (4 * L + 9) :=
                      Nat.mul_le_mul_right _ (by omega)
                    have h2 : L * (4 * L + 9) ≤ 4 * (w.length * L) + 9 * L := by
                      have := Nat.mul_le_mul_right L hL_le_w
                      calc L * (4 * L + 9) = 4 * (L * L) + 9 * L := by ring
                        _ ≤ 4 * (w.length * L) + 9 * L := by omega
                    have h3 : (12 * w.length + 40) * (L + 1) ≤ (12 * w.length + 40) * rem :=
                      Nat.mul_le_mul_left _ (by omega)
                    have h4 : (12 * w.length + 40) * (L + 1) =
                        12 * (w.length * L) + 12 * w.length + 40 * L + 40 := by ring
                    refine ⟨hnot,
                      3 * t + 5 + (3 * L + 2) + 2 + (3 * t + 1) + (2 * t + 2 * L + 8) + T',
                      by omega, posI', regs', ?_⟩
                    simpa [max_self] using
                      (((((hto_goR1.trans hgo).trans hto_zloop).trans hzloop).trans hto_pref).trans
                        hrej)
                · have hrej : P.ReachesNH w ⟨embed .nr_chkEnd, B + 2 * L + 1, mkRegs L t 0 0⟩
                      ⟨rej, B + 2 * L + 2, mkRegs L t 0 0⟩ 2 M.size := by
                    apply CounterProg.ReachesNH.step_moveI (hnhE .nr_chkEnd) (hcodeE .nr_chkEnd)
                      (by omega) ⟨fun _ h => by simp at h, by omega⟩
                      (maxRegSize_mkRegs hL_le ht_le (Nat.zero_le _) (Nat.zero_le _))
                    simp only [Move.apply_eq, show B + 2 * L + 1 + 1 = B + 2 * L + 2 by omega]
                    apply CounterProg.ReachesNH.step_branchI (hnhE .nr_chkEndBr)
                      (hcodeE .nr_chkEndBr) (by omega)
                      (maxRegSize_mkRegs hL_le ht_le (Nat.zero_le _) (Nat.zero_le _))
                    push Not at hend_ok
                    cases hm : mapTapeSym proj (readInput w (B + 2 * L + 2)) with
                    | leftEnd =>
                      exact CounterProg.ReachesNH.refl
                        (maxRegSize_mkRegs hL_le ht_le (Nat.zero_le _) (Nat.zero_le _))
                    | rightEnd => exact absurd hm hend_ok.2
                    | sym s =>
                      cases s with
                      | sep => exact absurd hm hend_ok.1
                      | zero | one =>
                        exact CounterProg.ReachesNH.refl
                          (maxRegSize_mkRegs hL_le ht_le (Nat.zero_le _) (Nat.zero_le _))
                  have hnot : w.map proj ∉ shlLang := by
                    rintro ⟨k', hk', heq⟩
                    have hlen_le : (shlWord (k + 1)).length ≤ (shlWord k').length := by
                      have := congrArg List.length heq; simp at this; omega
                    rcases lt_trichotomy k' (k + 1) with hlt' | rfl | hgt'
                    · have hlen_k' : (shlWord k').length ≤ (shlWord k).length := by
                        rw [← shlWord_prefix_of_le (show k' ≤ k by omega)]; simp
                      omega
                    · apply hend_ok; right
                      rw [mapTapeSym_readInput, readInput_eq, heq]
                      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
                        show B + 2 * L + 2 - 1 = B + 2 * L + 1 by omega,
                        List.getElem?_eq_none
                          (show (shlWord (k + 1)).length ≤ B + 2 * L + 1 by omega)]
                    · apply hend_ok; left
                      rw [mapTapeSym_readInput, readInput_eq, heq]
                      have hsep' := shlWord_getElem_sep_of_lt hgt'
                      have hlt_k' : (shlWord (k + 1)).length < (shlWord k').length := by
                        have hlen' : (shlWord (k + 2)).length ≤ (shlWord k').length := by
                          rw [← shlWord_prefix_of_le (Nat.succ_le_of_lt hgt')]; simp
                        simp only [shlWord_succ, List.length_append, List.length_singleton] at hlen'
                        omega
                      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
                        show B + 2 * L + 2 - 1 = (shlWord (k + 1)).length by omega,
                        List.getElem?_eq_getElem hlt_k', hsep']
                  right
                  have hmul1 : 12 * w.length + 40 ≤ (12 * w.length + 40) * rem :=
                    Nat.le_mul_of_pos_right _ (by omega)
                  refine ⟨hnot, 3 * t + 5 + (3 * L + 2) + 2 + (3 * t + 1) + 2, by omega,
                    B + 2 * L + 2, mkRegs L t 0 0, ?_⟩
                  simpa [max_self] using
                    ((((hto_goR1.trans hgo).trans hto_zloop).trans hzloop).trans hrej)
              · obtain ⟨T', hT', posI', regs', hrej⟩ := checkZeros_reject P proj embed onDone rej
                  hnhE hcodeE w .nr_zeroLoop .nr_zeroStep .nr_zeroChk .nr_chkEnd rfl rfl rfl
                  L t t (B + 2 * L - t + 1) M (by omega) hL_le ht_le ht_le hzeros_t
                have hnot : w.map proj ∉ shlLang := by
                  apply not_mem_shlLang_of_prefix_ne hpre (by simp; omega)
                  intro hbad; apply hzeros_t; intro j hj
                  have hg := congrArg (fun l => l[B + 2 * L - t + 1 + j]?) hbad
                  rw [List.getElem?_take_of_lt (by omega)] at hg
                  rw [hg, show B + 2 * L - t + 1 + j = B + L + 1 + (L - t + j) by omega,
                    hshl_succ_elem (L - t + j) (by omega), htb_succ (L - 1 - (L - t + j))]
                  have hlt_t : L - 1 - (L - t + j) < t := by omega
                  simp [hlt_t, boolToUpper_eq]
                right
                have hmul1 : 12 * w.length + 40 ≤ (12 * w.length + 40) * rem :=
                  Nat.le_mul_of_pos_right _ (by omega)
                refine ⟨hnot, 3 * t + 5 + (3 * L + 2) + 2 + T', by omega, posI', regs', ?_⟩
                simpa [max_self] using (((hto_goR1.trans hgo).trans hto_zloop).trans hrej)
            · have hrej : P.ReachesNH w ⟨embed .nr_chkOne, B + 2 * L - t + 1, mkRegs L t 0 0⟩
                  ⟨rej, B + 2 * L - t + 1, mkRegs L t 0 0⟩ 1 M.size := by
                apply CounterProg.ReachesNH.step_branchI (hnhE .nr_chkOne) (hcodeE .nr_chkOne)
                  (by omega) (maxRegSize_mkRegs hL_le ht_le (Nat.zero_le _) (Nat.zero_le _))
                have hne := read_sym_ne proj w (pos := B + 2 * L - t + 1) (s := .one) (by omega)
                  (by simpa using hone_t)
                cases hm : mapTapeSym proj (readInput w (B + 2 * L - t + 1)) with
                | leftEnd | rightEnd =>
                  exact CounterProg.ReachesNH.refl
                    (maxRegSize_mkRegs hL_le ht_le (Nat.zero_le _) (Nat.zero_le _))
                | sym s =>
                  cases s with
                  | one => exact absurd hm hne
                  | zero | sep =>
                    exact CounterProg.ReachesNH.refl
                      (maxRegSize_mkRegs hL_le ht_le (Nat.zero_le _) (Nat.zero_le _))
              have hnot : w.map proj ∉ shlLang := by
                apply not_mem_shlLang_of_prefix_ne hpre (by simp; omega)
                intro hbad; apply hone_t
                have hg := congrArg (fun l => l[B + 2 * L - t]?) hbad
                rw [List.getElem?_take_of_lt (by omega)] at hg
                rw [hg, show B + 2 * L - t = B + L + 1 + (L - 1 - t) by omega,
                  hshl_succ_elem (L - 1 - t) (by omega),
                  show L - 1 - (L - 1 - t) = t by omega, htb_succ t]
                simp [boolToUpper_eq]
              right
              have hmul1 : 12 * w.length + 40 ≤ (12 * w.length + 40) * rem :=
                Nat.le_mul_of_pos_right _ (by omega)
              refine ⟨hnot, 3 * t + 5 + (3 * L + 2) + 1, by omega,
                B + 2 * L - t + 1, mkRegs L t 0 0, ?_⟩
              simpa [max_self] using (hto_goR1.trans hgo).trans hrej
          · obtain ⟨T', hT', posI', regs', hrej⟩ := nr_goR1_reject P proj embed onDone rej
              hnhE hcodeE w L t L (B + L - t + 1) M (by omega) (by omega) hL_le ht_le hL_le
            have hnot : w.map proj ∉ shlLang := by
              apply not_mem_shlLang_of_prefix_ne hpre (by simp; omega)
              intro hbad; have := congrArg List.length hbad; simp at this; omega
            right
            have hmul1 : 12 * w.length + 40 ≤ (12 * w.length + 40) * rem :=
              Nat.le_mul_of_pos_right _ (by omega)
            refine ⟨hnot, 3 * t + 5 + T', by omega, posI', regs', ?_⟩
            simpa [max_self] using hto_goR1.trans hrej
      · -- `mainLoop` sees something other than `.rightEnd` or `.sep`: reject in 1 step.
        have hnot : w.map proj ∉ shlLang := by
          apply not_mem_shlLang_of_prefix_ne hpre (by simp; omega)
          intro hbad; apply hsep_at
          have hg := congrArg (fun l => l[(shlWord k).length]?) hbad
          rw [List.getElem?_take_of_lt (by simp [shlWord_succ])] at hg
          rw [hg, shlWord_succ, List.append_assoc, List.getElem?_append_right (le_refl _)]
          simp
        right
        refine ⟨hnot, 1, by omega, (shlWord k).length + 1, mkRegs L 0 0 0, ?_⟩
        apply CounterProg.ReachesNH.step_branchI (hnhE .mainLoop) (hcodeE .mainLoop)
          (by omega) (maxRegSize_mkRegs hL_le (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
        have hne_end := read_ne_rightEnd proj w (pos := (shlWord k).length + 1) (by omega)
        have hne_sep := read_sym_ne proj w (pos := (shlWord k).length + 1) (s := .sep) (by omega)
          (by simpa using hsep_at)
        cases hm : mapTapeSym proj (readInput w ((shlWord k).length + 1)) with
        | leftEnd =>
          exact CounterProg.ReachesNH.refl
            (maxRegSize_mkRegs hL_le (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
        | rightEnd => exact absurd hm hne_end
        | sym s =>
          cases s with
          | sep => exact absurd hm hne_sep
          | zero | one =>
            exact CounterProg.ReachesNH.refl
              (maxRegSize_mkRegs hL_le (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))

end ShlMainLoop

/-! ### Reusable `shlCore_spec` Theorem and Standalone `shlMachine` -/

/-- Exact specification of the four-counter Stearns–Hartmanis–Lewis subroutine `shlStepCode`
embedded in any `CounterProg`: on every input `w`, it halts in quadratic abstract time and
`O(log log |w|)` register-size space, jumping to `onDone` (at `posI = |w| + 1`, `r0 = log₂ k + 1`)
iff `w.map proj = shlWord k` (`k > 0`), and jumping to `rej` iff `w.map proj ∉ shlLang`. -/
theorem shlCore_spec {α : Type} (P : CounterProg α) (proj : α → UpperSym)
    (embed : ShlLbl → P.L) (onDone rej : P.L)
    (hnhE : ∀ l, embed l ≠ P.acc ∧ embed l ≠ P.rej)
    (hcodeE : ∀ l, P.code (embed l) = shlStepCode proj embed onDone rej l)
    (w : List α) :
    let M := Nat.log 2 (w.length + 1) + 1
    (∃ k > 0, w.map proj = shlWord k ∧
      ∃ T ≤ (12 * w.length + 40) * w.length + 10,
        P.ReachesNH w ⟨embed .start, 0, fun _ => 0⟩
          ⟨onDone, w.length + 1, mkRegs (Nat.log 2 k + 1) 0 0 0⟩ T M.size) ∨
    (w.map proj ∉ shlLang ∧
      ∃ T ≤ (12 * w.length + 40) * w.length + 10, ∃ posI' regs',
        P.ReachesNH w ⟨embed .start, 0, fun _ => 0⟩ ⟨rej, posI', regs'⟩ T M.size) := by
  intro M
  have h1M : 1 ≤ M := by omega
  have h0M : maxRegSize (mkRegs 0 0 0 0) ≤ M.size :=
    maxRegSize_mkRegs (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have hshl1 : shlWord 1 = [.zero, .sep, .one] := by
    simp [shlWord_succ, shlWord_zero, binUpper_eq, binStr_eq, boolToUpper_eq]
  have hnot_of_get : ∀ (i : ℕ) (s : UpperSym),
      (shlWord 1)[i]? = some s → (w.map proj)[i]? ≠ some s →
      w.map proj ∉ shlLang := by
    rintro i s hs hne ⟨k, hk, heq⟩
    have hlt1 : i < (shlWord 1).length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hs; simp at hs
    have hg := congrArg (fun l => l[i]?) (shlWord_prefix_of_le hk)
    rw [List.getElem?_take_of_lt hlt1, ← heq] at hg
    exact hne (hg.trans hs)
  rw [← mkRegs_zero]
  by_cases h0 : (w.map proj)[0]? = some .zero
  · have hlen1 : 1 ≤ w.length := by
      by_contra hlt; rw [List.getElem?_eq_none (by simp only [List.length_map]; omega)] at h0
      simp at h0
    have hp02 : P.ReachesNH w ⟨embed .start, 0, mkRegs 0 0 0 0⟩
        ⟨embed .p2, 1, mkRegs 0 0 0 0⟩ 2 M.size := by
      apply CounterProg.ReachesNH.step_moveI (hnhE .start) (hcodeE .start)
        (by omega) ⟨fun _ h => by simp at h, by omega⟩ h0M
      apply CounterProg.ReachesNH.step_branchI (hnhE .p1) (hcodeE .p1)
        (by simp [Move.apply_eq]) h0M
      have hr : mapTapeSym proj (readInput w 1) = .sym .zero :=
        read_sym_eq proj w (by omega) (by simpa using h0)
      simp only [Move.apply_eq, hr]
      exact CounterProg.ReachesNH.refl h0M
    by_cases h1 : (w.map proj)[1]? = some .sep
    · have hlen2 : 2 ≤ w.length := by
        by_contra hlt; rw [List.getElem?_eq_none (by simp; omega)] at h1; simp at h1
      have hp24 : P.ReachesNH w ⟨embed .p2, 1, mkRegs 0 0 0 0⟩
          ⟨embed .p4, 2, mkRegs 0 0 0 0⟩ 2 M.size := by
        apply CounterProg.ReachesNH.step_moveI (hnhE .p2) (hcodeE .p2)
          (by omega) ⟨fun _ h => by simp at h, by omega⟩ h0M
        apply CounterProg.ReachesNH.step_branchI (hnhE .p3) (hcodeE .p3)
          (by simp [Move.apply_eq]; omega) h0M
        have hr : mapTapeSym proj (readInput w 2) = .sym .sep :=
          read_sym_eq proj w (by omega) (by simpa using h1)
        simp only [Move.apply_eq, hr]
        exact CounterProg.ReachesNH.refl h0M
      by_cases h2 : (w.map proj)[2]? = some .one
      · have hlen3 : 3 ≤ w.length := by
          by_contra hlt; rw [List.getElem?_eq_none (by simp; omega)] at h2; simp at h2
        have hpre1 : (w.map proj).take (shlWord 1).length = shlWord 1 := by
          apply List.ext_getElem
          · simp [hshl1]; omega
          · intro i hi1 hi2
            rw [List.getElem_take]
            have hlt_u : i < (w.map proj).length := by simp [hshl1] at hi2; simp; omega
            have hget : (w.map proj)[i]? = (shlWord 1)[i]? := by
              rw [hshl1] at hi2 ⊢
              match i with
              | 0 => simpa using h0 | 1 => simpa using h1
              | 2 => simpa using h2 | i + 3 => simp at hi2
            rw [List.getElem?_eq_getElem hlt_u, List.getElem?_eq_getElem hi2] at hget
            exact Option.some.inj hget
        have hp4m : P.ReachesNH w ⟨embed .p4, 2, mkRegs 0 0 0 0⟩
            ⟨embed .mainLoop, (shlWord 1).length + 1, mkRegs (Nat.log 2 1 + 1) 0 0 0⟩ 4 M.size := by
          apply CounterProg.ReachesNH.step_moveI (hnhE .p4) (hcodeE .p4)
            (by omega) ⟨fun _ h => by simp at h, by omega⟩ h0M
          apply CounterProg.ReachesNH.step_branchI (hnhE .p5) (hcodeE .p5)
            (by simp [Move.apply_eq]; omega) h0M
          have hr : mapTapeSym proj (readInput w 3) = .sym .one :=
            read_sym_eq proj w (by omega) (by simpa using h2)
          simp only [Move.apply_eq, hr]
          apply CounterProg.ReachesNH.step_moveI (hnhE .p6) (hcodeE .p6)
            (by omega) ⟨fun _ h => by simp at h, by omega⟩ h0M
          apply CounterProg.ReachesNH.step_inc (hnhE .p7) (hcodeE .p7)
            (by simp [Move.apply_eq]; omega) h0M
          simp only [Move.apply_eq, mkRegs_0, update_mkRegs_0,
            hshl1, List.length_cons, List.length_nil]
          exact CounterProg.ReachesNH.refl
            (maxRegSize_mkRegs h1M (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
        have hinit : P.ReachesNH w ⟨embed .start, 0, mkRegs 0 0 0 0⟩
            ⟨embed .mainLoop, (shlWord 1).length + 1, mkRegs (Nat.log 2 1 + 1) 0 0 0⟩ 8 M.size := by
          simpa [max_self] using (hp02.trans hp24).trans hp4m
        have hlen1_le : (shlWord 1).length ≤ w.length := by simp [hshl1]; omega
        have hmul : (12 * w.length + 40) * (w.length - (shlWord 1).length) ≤
            (12 * w.length + 40) * w.length := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        rcases shlMainLoop_spec P proj embed onDone rej hnhE hcodeE w
            (w.length - (shlWord 1).length) 1 (by omega) hpre1 hlen1_le rfl with
          ⟨k', hk', hwm, T', hT', hrec⟩ | ⟨hnot, T', hT', posI', regs', hrec⟩
        · left; refine ⟨k', hk', hwm, 8 + T', by omega,
            by simpa [M, max_self] using hinit.trans hrec⟩
        · right; refine ⟨hnot, 8 + T', by omega, posI', regs',
            by simpa [M, max_self] using hinit.trans hrec⟩
      · right
        have hp4r : P.ReachesNH w ⟨embed .p4, 2, mkRegs 0 0 0 0⟩
            ⟨rej, 3, mkRegs 0 0 0 0⟩ 2 M.size := by
          apply CounterProg.ReachesNH.step_moveI (hnhE .p4) (hcodeE .p4)
            (by omega) ⟨fun _ h => by simp at h, by omega⟩ h0M
          apply CounterProg.ReachesNH.step_branchI (hnhE .p5) (hcodeE .p5)
            (by simp [Move.apply_eq]; omega) h0M
          have hne := read_sym_ne proj w (pos := 3) (s := .one) (by omega) (by simpa using h2)
          simp only [Move.apply_eq]
          cases hm : mapTapeSym proj (readInput w 3) with
          | leftEnd | rightEnd => exact CounterProg.ReachesNH.refl h0M
          | sym s =>
            cases s with
            | one => exact absurd hm hne
            | zero | sep => exact CounterProg.ReachesNH.refl h0M
        refine ⟨hnot_of_get 2 .one (by simp [hshl1]) h2, 6, by omega, 3, mkRegs 0 0 0 0, ?_⟩
        simpa [max_self] using (hp02.trans hp24).trans hp4r
    · right
      have hp2r : P.ReachesNH w ⟨embed .p2, 1, mkRegs 0 0 0 0⟩
          ⟨rej, 2, mkRegs 0 0 0 0⟩ 2 M.size := by
        apply CounterProg.ReachesNH.step_moveI (hnhE .p2) (hcodeE .p2)
          (by omega) ⟨fun _ h => by simp at h, by omega⟩ h0M
        apply CounterProg.ReachesNH.step_branchI (hnhE .p3) (hcodeE .p3)
          (by simp [Move.apply_eq]; omega) h0M
        have hne := read_sym_ne proj w (pos := 2) (s := .sep) (by omega) (by simpa using h1)
        simp only [Move.apply_eq]
        cases hm : mapTapeSym proj (readInput w 2) with
        | leftEnd | rightEnd => exact CounterProg.ReachesNH.refl h0M
        | sym s =>
          cases s with
          | sep => exact absurd hm hne
          | zero | one => exact CounterProg.ReachesNH.refl h0M
      refine ⟨hnot_of_get 1 .sep (by simp [hshl1]) h1, 4, by omega, 2, mkRegs 0 0 0 0, ?_⟩
      simpa [max_self] using hp02.trans hp2r
  · right
    refine ⟨hnot_of_get 0 .zero (by simp [hshl1]) h0, 2, by omega, 1, mkRegs 0 0 0 0, ?_⟩
    apply CounterProg.ReachesNH.step_moveI (hnhE .start) (hcodeE .start)
      (by omega) ⟨fun _ h => by simp at h, by omega⟩ h0M
    apply CounterProg.ReachesNH.step_branchI (hnhE .p1) (hcodeE .p1)
      (by simp [Move.apply_eq]) h0M
    have hne := read_sym_ne proj w (pos := 1) (s := .zero) (by omega) (by simpa using h0)
    simp only [Move.apply_eq]
    cases hm : mapTapeSym proj (readInput w 1) with
    | leftEnd | rightEnd => exact CounterProg.ReachesNH.refl h0M
    | sym s =>
      cases s with
      | zero => exact absurd hm hne
      | one | sep => exact CounterProg.ReachesNH.refl h0M

/-- Standalone four-counter program deciding `shlLang`. -/
def shlProg : CounterProg UpperSym where
  L := ShlLbl ⊕ Bool
  init := Sum.inl .start
  acc := Sum.inr true
  rej := Sum.inr false
  hAccNeRej := by decide
  code
    | Sum.inl l => shlStepCode id Sum.inl (Sum.inr true) (Sum.inr false) l
    | Sum.inr _ => .branchI fun _ => Sum.inr false

/-- Compiled deterministic two-way `O(log log n)`-space Turing machine deciding `shlLang`
(Stearns–Hartmanis–Lewis 1965). -/
def shlMachine : ClassicalMachine UpperSym WorkCell :=
  shlProg.compile

/-- **Stearns–Hartmanis–Lewis (1965)**: `L_S = shlLang` is decided by a deterministic two-way
Turing machine (`shlMachine`) in `O(log log n)` work-tape space and polynomial time. -/
theorem shlLang_decidable_loglog_space :
    ∃ (c d : ℕ), ∀ w : List UpperSym,
      let S := (Nat.log 2 (w.length + 1) + 1).size
      let B := c * S + c
      let T := d * (w.length + 1) ^ 3 + d
      ∃ (cEnd : Cfg shlMachine) (t : ℕ),
        t ≤ T ∧
        shlMachine.Reaches w shlMachine.initCfg cEnd t B ∧
        (w ∈ shlLang → cEnd.s = shlMachine.sAcc) ∧
        (w ∉ shlLang → cEnd.s = shlMachine.sRej) := by
  refine ⟨4, 1500, fun w => ?_⟩
  intro S B T
  have hspec := shlCore_spec shlProg id Sum.inl (Sum.inr true) (Sum.inr false)
    (fun l => ⟨by simp [shlProg], by simp [shlProg]⟩)
    (fun _ => rfl) w
  have hS_le : S ≤ w.length + 1 := by
    have hlog : Nat.log 2 (w.length + 1) ≤ w.length := by
      have : Nat.log 2 (w.length + 1) < w.length + 1 := Nat.log_lt_self 2 (by omega)
      omega
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  rcases hspec with ⟨k, hk, hwm, T0, hT0, hreach⟩ | ⟨hnot, T0, hT0, posI', regs', hreach⟩
  · have hmem : w ∈ shlLang := ⟨k, hk, by simpa using hwm⟩
    obtain ⟨t, ht, hc⟩ := shlProg.compile_sound w (stFinal := _) hreach.1
    refine ⟨_, t, ?_, hc.mono_space (by omega), fun _ => rfl, fun hn => absurd hmem hn⟩
    change t ≤ (2 * S + 6) * T0 + 1 at ht
    have hT0' : T0 ≤ 62 * (w.length + 1) ^ 2 := by nlinarith
    have hS1 : 2 * S + 6 ≤ 8 * (w.length + 1) := by omega
    have hprod := Nat.mul_le_mul hS1 hT0'
    dsimp only [T]
    have hring : 8 * (w.length + 1) * (62 * (w.length + 1) ^ 2) =
        496 * (w.length + 1) ^ 3 := by ring
    omega
  · have hnot' : w ∉ shlLang := by simpa using hnot
    obtain ⟨t, ht, hc⟩ := shlProg.compile_sound w (stFinal := _) hreach.1
    refine ⟨_, t, ?_, hc.mono_space (by omega), fun hm => absurd hm hnot', fun _ => rfl⟩
    change t ≤ (2 * S + 6) * T0 + 1 at ht
    have hT0' : T0 ≤ 62 * (w.length + 1) ^ 2 := by nlinarith
    have hS1 : 2 * S + 6 ≤ 8 * (w.length + 1) := by omega
    have hprod := Nat.mul_le_mul hS1 hT0'
    dsimp only [T]
    have hring : 8 * (w.length + 1) * (62 * (w.length + 1) ^ 2) =
        496 * (w.length + 1) ^ 3 := by ring
    omega

end Papers.arxiv_2505_08462
