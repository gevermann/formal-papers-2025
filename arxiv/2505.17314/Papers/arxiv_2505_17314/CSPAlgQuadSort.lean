module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17314.CSPAlgQuadPrep

import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Increasing Odd-Memory Bucket Sort and `initCode` Certificate for Theorem 4.3(2)

Certifies the three-pass `O(n^2 + P^{a_r})` non-increasing bucket sort (`quadBucketSortCode`,
`exec_quadBucketSortCode`) and the complete `initCode` preprocessing phase (`quadInitCode0`,
`exec_quadInitCode0`) preparing clean even memory and sorted odd-memory tuple tables for the
dynamic rectangular matrix multiplication loop of Theorem 4.3(2).
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

private lemma finR_ne {R : ℕ} {a b : Fin R}
    (h : a.val ≠ b.val := by (try dsimp +zetaDelta only [qR]); decide) : a ≠ b :=
  fun e ↦ h (congrArg Fin.val e)

private lemma qd {p : Prop} (h : p := by (try dsimp +zetaDelta only [qR]); decide) : p := h

private lemma exec_bin_q {R w : ℕ} (op : BinOp) (d a b : Fin R) (x : Data R) (v : ℕ)
    (hv : op.eval (x.regs a) (x.regs b) = v) (hf : Fits w v) :
    ExecWithin w (.op (.bin op d a b)) x (x.set d v) 1 := by
  have hf' : Fits w (op.eval (x.regs a) (x.regs b)) := by rw [hv]; exact hf
  simpa only [hv] using (ExecWithin.bin hf' : ExecWithin w (.op (.bin op d a b)) x _ 1)

/-! ### 1. Execution Certificates for Three-Pass Odd-Memory Bucket Sort (`quadBucketSortCode`) -/

private lemma exec_quadSortPassAStep {F : ConstraintFamily} {k a w P : ℕ}
    (har : familyMaxArity F ≤ 2) (ha1 : 1 ≤ a) (hak : a ≤ k) (hP : 0 < P)
    (Φ : CSPInstance F) (oddStart slRaw slCnt totSlots : ℕ)
    (hdisj_raw : 2 * (Φ.n + 1) ^ 2 ≤ slRaw ∧ slRaw + P ^ a ≤ slCnt ∧
      slCnt + (2 * quadNodeShift Φ.constraints.length a + 2) ≤ totSlots)
    (refMem : ℕ → ℕ)
    (href_pos : ∀ addr < (Φ.n + 1) ^ 2,
      refMem (oddStart + 2 * addr) = brutePosCell 2 Φ.constraints addr)
    (href_neg : ∀ addr < (Φ.n + 1) ^ 2,
      refMem (oddStart + 2 * ((Φ.n + 1) ^ 2 + addr)) = bruteNegCell 2 Φ.constraints addr)
    (hfit : Fits w (oddStart + 2 * totSlots + 4 * (Φ.n + 1) ^ 2 +
      2 * quadNodeShift Φ.constraints.length a + P ^ a + (a + a * a) * 32 + 30)) :
    let R := quadBankSize F k
    let N_r := P ^ a
    let B_max := 2 * quadNodeShift Φ.constraints.length a + 1
    let keyFn (i : ℕ) := quadSortKey Φ P a i
    let T_step := 12 * (a + a * a) + 5 * a + 50
    let InvA (s : Data R) : Prop :=
      let c := s.regs (qR 26)
      c ≤ N_r ∧
      s.regs (qR 4) = Φ.n ∧
        s.regs (qR 5) = Φ.constraints.length ∧
      s.regs (qR 6) = oddStart ∧
        s.regs (qR 11) = P ∧
      s.regs (qR 24) = 1 ∧
        s.regs (qR 38) = slRaw ∧
      s.regs (qR 39) = slCnt ∧
        s.regs (qR 41) = N_r ∧
      (∀ i < c, s.mem (oddStart + 2 * (slRaw + i)) = keyFn i) ∧
      (∀ b ≤ B_max, s.mem (oddStart + 2 * (slCnt + b)) =
        ((List.range c).filter (fun i ↦ decide (keyFn i = b))).length) ∧
      (∀ a_m, (∀ i < N_r, a_m ≠ oddStart + 2 * (slRaw + i)) →
        (∀ b ≤ B_max, a_m ≠ oddStart + 2 * (slCnt + b)) → s.mem a_m = refMem a_m) ∧
      ∀ reg : Fin R, reg.val < 26 → s.regs reg = s.regs reg
    ∀ (s : Data R) (xRef : Data R),
      InvA s → (∀ reg : Fin R, reg.val < 26 ∨ reg.val ∈ ({35, 36, 37, 38, 39, 40, 41, 42} :
        Finset ℕ) → s.regs reg = xRef.regs reg) →
      s.regs (qR 26) < s.regs (qR 41) →
      ∃ t : Data R,
        ExecWithin w (quadSortPassABody F k a ha1 hak) s t (T_step - 2) ∧
        InvA t ∧
        (∀ reg : Fin R, reg.val < 26 ∨ reg.val ∈ ({35, 36, 37, 38, 39, 40, 41, 42} : Finset ℕ) →
          t.regs reg = xRef.regs reg) ∧
        t.regs (qR 26) = s.regs (qR 26) + 1 := by
  intro R N_r B_max keyFn T_step InvA s xRef hInv hs_ref hlt_idx
  obtain ⟨_, hs_n, hs_m, hs_os, hs_p, hs_1, hs_raw, hs_cnt, hs_nr, hmem_raw, hmem_cnt,
    hmem_out, _⟩ := hInv
  have hb_fits : ∀ v ≤ oddStart + 2 * totSlots + 4 * (Φ.n + 1) ^ 2 +
      2 * quadNodeShift Φ.constraints.length a + N_r + (a + a * a) * 32 + 30, Fits w v :=
    fun _ hv ↦ hfit.of_le hv
  let c := s.regs (qR 26)
  have hc_lt : c < N_r := by rwa [hs_nr] at hlt_idx
  let rN : Fin R := (qR 4)
  let rOddStart : Fin R := (qR 6)
  let rP : Fin R := (qR 11)
  let rOne : Fin R := (qR 24)
  let rIdx : Fin R := (qR 26)
  let rKey : Fin R := (qR 27)
  let rRem : Fin R := (qR 28)
  let rFlag : Fin R := (qR 32)
  let rTmp : Fin R := (qR 34)
  let rSlotRaw : Fin R := (qR 38)
  let rSlotCnt : Fin R := (qR 39)
  change s.regs rN = Φ.n at hs_n
  change s.regs rOddStart = oddStart at hs_os
  change s.regs rP = P at hs_p
  change s.regs rOne = 1 at hs_1
  change s.regs rSlotRaw = slRaw at hs_raw
  change s.regs rSlotCnt = slCnt at hs_cnt
  let rLast : Fin R := ⟨43 + (a - 1), lt_quadBankSize (by omega)⟩
  let tReg (i : Fin a) : Fin R := ⟨43 + i.val, lt_quadBankSize (by omega)⟩
  let uSrc (i : ℕ) : Fin R :=
    ⟨if i < a then 43 + i else 4, lt_quadBankSize (by split_ifs <;> omega)⟩
  let s1 := s.set rRem c
  have e1 : ExecWithin (B := .standard) w (.op (.copy rRem rIdx)) s s1 1 := ExecWithin.copy
  have hs1_p : s1.regs rP = P := by
    simp [s1, Function.update_of_ne (finR_ne : rP ≠ rRem), hs_p]
  have hs1_rem : s1.regs rRem = c := by simp [s1]
  have hP_le_Nr : P ≤ N_r := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ a := Nat.pow_le_pow_right hP ha1
  obtain ⟨s2, es2, hs2_mem, hs2_t, hs2_f⟩ :=
    exec_padDecodeCode (w := w) rRem rP (finR_ne) tReg
      (fun i j h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp [tReg] at hv; omega))
      (fun i ↦ finR_ne (by dsimp [rRem, tReg]; omega))
      (fun i ↦ finR_ne (by dsimp [rP, tReg]; omega)) s1
      (by rw [hs1_p]; exact hP)
      (hb_fits _ (by rw [hs1_rem]; omega))
      (hb_fits _ (by rw [hs1_p]; omega))
  rw [hs1_p, hs1_rem] at hs2_t
  obtain ⟨s3, es3, hs3_mem, hs3_flag, hs3_f⟩ :=
    exec_checkStrictCode (w := w) rFlag uSrc a s2
      (fun i hi ↦ finR_ne (by dsimp [rFlag, uSrc]; rw [ite_eq_left hi]; omega))
      (hb_fits 1 (by omega))
  have huSrc_eq : (List.ofFn fun i : Fin a ↦ s2.regs (uSrc i.val)) =
      (List.ofFn fun i : Fin a ↦ decodeBaseVec P a c i) := by
    refine List.ofFn_inj.mpr (funext fun i ↦ ?_)
    have hEq_r : uSrc i.val = tReg i := Fin.ext (by simp [uSrc, tReg, i.isLt])
    rw [hEq_r, hs2_t i]
  rw [huSrc_eq] at hs3_flag
  have hs3_mem_s : s3.mem = s.mem := hs3_mem.trans hs2_mem
  have hs3_keep : ∀ reg : Fin R, reg.val < 43 → reg.val ≠ 28 → reg.val ≠ 32 →
      s3.regs reg = s.regs reg := fun reg hlt43 h28 h32 ↦ by
    rw [hs3_f reg (fun e ↦ h32 (congrArg Fin.val e)),
      hs2_f reg (fun e ↦ h28 (congrArg Fin.val e))
        (fun i e ↦ by have hv := congrArg Fin.val e; dsimp [tReg] at hv; omega)]
    have hne28 : reg ≠ rRem := fun e ↦ h28 (congrArg Fin.val e)
    simp [s1, Function.update_of_ne hne28]
  have hs3_t : ∀ i : Fin a, s3.regs (tReg i) = decodeBaseVec P a c i := fun i ↦
    (hs3_f (tReg i) (finR_ne (by dsimp [tReg, rFlag]; omega))).trans (hs2_t i)
  have hmem_pos_s3 : ∀ addr < (Φ.n + 1) ^ 2,
      s3.mem (oddStart + 2 * addr) = brutePosCell 2 Φ.constraints addr := fun addr ha' ↦ by
    rw [hs3_mem_s, hmem_out _ (by omega) (by omega)]
    exact href_pos addr ha'
  have hmem_neg_s3 : ∀ addr < (Φ.n + 1) ^ 2,
      s3.mem (oddStart + 2 * ((Φ.n + 1) ^ 2 + addr)) = bruteNegCell 2 Φ.constraints addr :=
    fun addr ha' ↦ by
      rw [hs3_mem_s, hmem_out _ (by omega) (by omega)]
      exact href_neg addr ha'
  have hex_s4 : ∃ s4 : Data R,
      ExecWithin w
        (.branch (.eq rFlag rOne)
          (.branch (.lt rLast rN)
            (.seq (quadNodeWeightCode F k a hak) (.op (.bin .add rKey rKey rOne)))
            (.op (.const rKey 0)))
          (.op (.const rKey 0)))
        s3 s4 (12 * (a + a * a) + 25) ∧
      s4.mem = s.mem ∧
      s4.regs rKey = keyFn c ∧
      keyFn c ≤ B_max ∧
      ∀ reg : Fin R, reg.val < 43 → reg.val ∉ ({27, 28, 29, 30, 31, 32, 33, 34} : Finset ℕ) →
        s4.regs reg = s.regs reg := by
    by_cases hpw : (List.ofFn fun i : Fin a ↦ decodeBaseVec P a c i).Pairwise (· < ·)
    · have hc_fl : Cond.Holds (.eq rFlag rOne) s3 := by
        rw [Cond.holds_eq, hs3_flag, ite_eq_left hpw,
          hs3_keep rOne qd qd qd,
            hs_1]
      have hs3_last : s3.regs rLast = decodeBaseVec P a c ⟨a - 1, by omega⟩ :=
        hs3_t ⟨a - 1, by omega⟩
      have hs3_n : s3.regs rN = Φ.n :=
        (hs3_keep rN qd qd
          qd).trans hs_n
      by_cases hlast : decodeBaseVec P a c ⟨a - 1, by omega⟩ < Φ.n
      · have hc_ltN : Cond.Holds (.lt rLast rN) s3 := by
          simp [Cond.holds_lt, hs3_last, hs3_n, hlast]
        have hval_c : isQuadValidCode P Φ.n a c :=
          (isQuadValidCode_iff_last ha1).mpr ⟨hpw, hlast⟩
        let tTuple (i : Fin a) : Fin Φ.n := ⟨decodeBaseVec P a c i, hval_c.1 i⟩
        obtain ⟨u0, eu0, hu0_mem, hu0_out, hu0_f⟩ :=
          exec_quadNodeWeightCode (w := w) har hak Φ tTuple oddStart s3 hs3_n
            ((hs3_keep (qR 5) qd qd
              qd).trans hs_m)
            ((hs3_keep rOddStart qd qd
              qd).trans hs_os)
            ((hs3_keep rOne qd qd
              qd).trans hs_1)
            hs3_t hmem_pos_s3 hmem_neg_s3 (hb_fits _ (by omega))
        have hnw_le : quadNodeWeight Φ tTuple ≤ 2 * quadNodeShift Φ.constraints.length a :=
          (quadNodeWeight_bounds_and_eq har Φ tTuple).1
        let s4 := u0.set rKey (1 + quadNodeWeight Φ tTuple)
        have eu1 : ExecWithin w (.op (.bin .add rKey rKey rOne)) u0 s4 1 := by
          have hu0_1 : u0.regs rOne = 1 :=
            (hu0_f rOne qd).trans
              ((hs3_keep rOne qd qd
                qd).trans hs_1)
          have hev : BinOp.add.eval (u0.regs rKey) (u0.regs rOne) =
              1 + quadNodeWeight Φ tTuple := by
            change u0.regs (qR 27) + u0.regs rOne = _
            rw [hu0_out, hu0_1, Nat.add_comm]
          exact exec_bin_q _ _ _ _ _ _ hev (hb_fits _ (by omega))
        have hkey_eq : keyFn c = 1 + quadNodeWeight Φ tTuple :=
          quadSortKey_of_valid Φ hval_c
        refine ⟨s4,
          (alg_branch_pos hc_fl (alg_branch_pos hc_ltN (eu0.seq eu1))).mono (by omega),
          hu0_mem.trans hs3_mem_s,
          by simp [s4, hkey_eq],
          by rw [hkey_eq]; dsimp [B_max]; omega,
          fun reg hlt43 hnot ↦ ?_⟩
        have h27 : reg ≠ rKey := fun e ↦ hnot (by rw [e]; exact qd)
        simp only [s4, Data.set_regs, Function.update_of_ne h27]
        rw [hu0_f reg hnot,
          hs3_keep reg hlt43 (fun e ↦ hnot (by rw [e]; exact qd))
            (fun e ↦ hnot (by rw [e]; exact qd))]
      · have hc_nltN : ¬Cond.Holds (.lt rLast rN) s3 := by
          simp [Cond.holds_lt, hs3_last, hs3_n, hlast]
        have hnval : ¬isQuadValidCode P Φ.n a c :=
          fun hv ↦ hlast ((isQuadValidCode_iff_last ha1).mp hv).2
        have hkey0 : keyFn c = 0 := quadSortKey_of_invalid Φ hnval
        let s4 := s3.set rKey 0
        refine ⟨s4,
          (alg_branch_pos hc_fl
            (alg_branch_neg hc_nltN (ExecWithin.const (fits_zero w)))).mono (by omega),
          hs3_mem_s,
          by simp [s4, hkey0],
          by rw [hkey0]; exact Nat.zero_le _,
          fun reg hlt43 hnot ↦ ?_⟩
        have h27 : reg ≠ rKey := fun e ↦ hnot (by rw [e]; exact qd)
        simp only [s4, Data.set_regs, Function.update_of_ne h27]
        exact hs3_keep reg hlt43 (fun e ↦ hnot (by rw [e]; exact qd))
          (fun e ↦ hnot (by rw [e]; exact qd))
    · have hc_nfl : ¬Cond.Holds (.eq rFlag rOne) s3 := by
        rw [Cond.holds_eq, hs3_flag, ite_eq_right hpw,
          hs3_keep rOne qd qd qd,
            hs_1]
        decide
      have hnval : ¬isQuadValidCode P Φ.n a c :=
        fun hv ↦ hpw ((isQuadValidCode_iff_last ha1).mp hv).1
      have hkey0 : keyFn c = 0 := quadSortKey_of_invalid Φ hnval
      let s4 := s3.set rKey 0
      refine ⟨s4,
        (alg_branch_neg hc_nfl (ExecWithin.const (fits_zero w))).mono (by omega),
        hs3_mem_s,
        by simp [s4, hkey0],
        by rw [hkey0]; exact Nat.zero_le _,
        fun reg hlt43 hnot ↦ ?_⟩
      have h27 : reg ≠ rKey := fun e ↦ hnot (by rw [e]; exact qd)
      simp only [s4, Data.set_regs, Function.update_of_ne h27]
      exact hs3_keep reg hlt43 (fun e ↦ hnot (by rw [e]; exact qd))
        (fun e ↦ hnot (by rw [e]; exact qd))
  obtain ⟨s4, es4, hs4_mem, hs4_key, hkey_le_B, hs4_keep⟩ := hex_s4
  let kv := keyFn c
  have hs4_os : s4.regs rOddStart = oddStart :=
    (hs4_keep rOddStart qd qd).trans hs_os
  have hs4_1 : s4.regs rOne = 1 :=
    (hs4_keep rOne qd qd).trans hs_1
  have hs4_idx : s4.regs rIdx = c := hs4_keep rIdx qd qd
  have hs4_raw : s4.regs rSlotRaw = slRaw :=
    (hs4_keep rSlotRaw qd qd).trans hs_raw
  have hs4_cnt : s4.regs rSlotCnt = slCnt :=
    (hs4_keep rSlotCnt qd qd).trans hs_cnt
  let s5 := s4.set rRem (slRaw + c)
  have e5 : ExecWithin w (.op (.bin .add rRem rSlotRaw rIdx)) s4 s5 1 := by
    have hev : BinOp.add.eval (s4.regs rSlotRaw) (s4.regs rIdx) = slRaw + c := by
      simp [hs4_raw, hs4_idx, BinOp.eval]
    exact exec_bin_q _ _ _ _ _ _ hev (hb_fits _ (by omega))
  obtain ⟨s6, es6, hs6_mem, hs6_f⟩ :=
    exec_oddWriteCode (w := w) rOddStart rRem rKey rTmp
      (finR_ne) (finR_ne) s5
      (hb_fits _ (by
        simp [s5, Function.update_of_ne (finR_ne : rOddStart ≠ rRem), hs4_os]; omega))
  have hs6_addr : s5.regs rOddStart + 2 * s5.regs rRem = oddStart + 2 * (slRaw + c) := by
    simp [s5, Function.update_of_ne (finR_ne : rOddStart ≠ rRem), hs4_os]
  have hs6_kv : s5.regs rKey = kv := by
    simp [s5, Function.update_of_ne (finR_ne : rKey ≠ rRem), hs4_key, kv]
  rw [hs6_addr, hs6_kv] at hs6_mem
  have hs5_mem_s : s5.mem = s.mem := hs4_mem
  rw [hs5_mem_s] at hs6_mem
  have hs6_keep : ∀ reg : Fin R, reg ≠ rRem → reg ≠ rTmp → s6.regs reg = s4.regs reg :=
    fun reg h28 h34 ↦ (hs6_f reg h34).trans (by simp [s5, Function.update_of_ne h28])
  let s7 := s6.set rRem (slCnt + kv)
  have e7 : ExecWithin w (.op (.bin .add rRem rSlotCnt rKey)) s6 s7 1 := by
    have hev : BinOp.add.eval (s6.regs rSlotCnt) (s6.regs rKey) = slCnt + kv := by
      rw [hs6_keep rSlotCnt (finR_ne) (finR_ne),
        hs6_keep rKey (finR_ne) (finR_ne), hs4_cnt, hs4_key]
      rfl
    exact exec_bin_q _ _ _ _ _ _ hev (hb_fits _ (by dsimp only [B_max] at hkey_le_B; omega))
  have hs7_os : s7.regs rOddStart = oddStart := by
    simp only [s7, Data.set_regs, Function.update_of_ne (finR_ne : rOddStart ≠ rRem)]
    exact (hs6_keep rOddStart (finR_ne) (finR_ne)).trans hs4_os
  have hs7_rem : s7.regs rRem = slCnt + kv := by simp [s7]
  obtain ⟨s8, es8, hs8_mem, hs8_fl, hs8_f⟩ :=
    exec_oddReadCode (w := w) rFlag rOddStart rRem rTmp (finR_ne) s7
      (hb_fits _ (by rw [hs7_os, hs7_rem]; dsimp [B_max] at hkey_le_B; omega))
  let oldCnt := ((List.range c).filter (fun i ↦ decide (keyFn i = kv))).length
  have holdCnt_lt : oldCnt < N_r :=
    lt_of_le_of_lt ((List.length_filter_le _ _).trans (by simp)) hc_lt
  have hs8_fl_eq : s8.regs rFlag = oldCnt := by
    rw [hs8_fl, hs7_os, hs7_rem]
    simp only [s7, Data.set_mem, hs6_mem]
    rw [Function.update_of_ne (by dsimp [B_max] at hkey_le_B; omega)]
    exact hmem_cnt kv hkey_le_B
  have hs8_1 : s8.regs rOne = 1 := by
    rw [hs8_f rOne (finR_ne) (finR_ne)]
    simp only [s7, Data.set_regs, Function.update_of_ne (finR_ne : rOne ≠ rRem)]
    exact (hs6_keep rOne (finR_ne) (finR_ne)).trans hs4_1
  let s9 := s8.set rFlag (oldCnt + 1)
  have e9 : ExecWithin w (.op (.bin .add rFlag rFlag rOne)) s8 s9 1 := by
    have hev : BinOp.add.eval (s8.regs rFlag) (s8.regs rOne) = oldCnt + 1 := by
      simp [hs8_fl_eq, hs8_1, BinOp.eval]
    exact exec_bin_q _ _ _ _ _ _ hev (hb_fits _ (by omega))
  have hs9_os : s9.regs rOddStart = oddStart := by
    simp only [s9, Data.set_regs, Function.update_of_ne (finR_ne : rOddStart ≠ rFlag)]
    rw [hs8_f rOddStart (finR_ne) (finR_ne)]; exact hs7_os
  have hs9_rem : s9.regs rRem = slCnt + kv := by
    simp only [s9, Data.set_regs, Function.update_of_ne (finR_ne : rRem ≠ rFlag)]
    rw [hs8_f rRem (finR_ne) (finR_ne)]; exact hs7_rem
  obtain ⟨s10, es10, hs10_mem, hs10_f⟩ :=
    exec_oddWriteCode (w := w) rOddStart rRem rFlag rTmp
      (finR_ne) (finR_ne) s9
      (hb_fits _ (by rw [hs9_os, hs9_rem]; dsimp [B_max] at hkey_le_B; omega))
  rw [hs9_os, hs9_rem, show s9.regs rFlag = oldCnt + 1 from by simp [s9]] at hs10_mem
  have hs9_mem_s6 : s9.mem = s6.mem := by simp [s9, hs8_mem, s7]
  rw [hs9_mem_s6] at hs10_mem
  have hs10_keep : ∀ reg : Fin R, reg.val < 43 →
      reg.val ∉ ({27, 28, 29, 30, 31, 32, 33, 34} : Finset ℕ) → s10.regs reg = s.regs reg :=
    fun reg hlt43 hnot ↦ by
      have h28 : reg ≠ rRem := fun e ↦ hnot (by rw [e]; exact qd)
      have h32 : reg ≠ rFlag := fun e ↦ hnot (by rw [e]; exact qd)
      have h34 : reg ≠ rTmp := fun e ↦ hnot (by rw [e]; exact qd)
      rw [hs10_f reg h34]
      simp only [s9, Data.set_regs, Function.update_of_ne h32]
      rw [hs8_f reg h32 h34]
      simp only [s7, Data.set_regs, Function.update_of_ne h28]
      rw [hs6_keep reg h28 h34]
      exact hs4_keep reg hlt43 hnot
  let t := s10.set rIdx (c + 1)
  have e11 : ExecWithin w (.op (.bin .add rIdx rIdx rOne)) s10 t 1 := by
    have hev : BinOp.add.eval (s10.regs rIdx) (s10.regs rOne) = c + 1 := by
      rw [hs10_keep rIdx qd qd,
        hs10_keep rOne qd qd, hs_1]
      rfl
    exact exec_bin_q _ _ _ _ _ _ hev (hb_fits _ (by omega))
  have eAll := e1.seq (es2.seq (es3.seq (es4.seq (e5.seq (es6.seq (e7.seq (es8.seq
    (e9.seq (es10.seq e11)))))))))
  have ht_keep : ∀ reg : Fin R, reg.val < 26 ∨ reg.val ∈ ({35, 36, 37, 38, 39, 40, 41, 42} :
      Finset ℕ) → t.regs reg = s.regs reg := fun reg hrg ↦ by
    have hlt43 : reg.val < 43 := by
      rcases hrg with h | h
      · omega
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
    have hnot : reg.val ∉ ({27, 28, 29, 30, 31, 32, 33, 34} : Finset ℕ) := by
      intro hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hrg with h | h
      · omega
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
    have hne26 : reg ≠ rIdx := by
      intro e; subst e; dsimp [rIdx] at hrg; rcases hrg with h | h <;> [omega; simp at h]
    simp only [t, Data.set_regs, Function.update_of_ne hne26]
    exact hs10_keep reg hlt43 hnot
  refine ⟨t, eAll.mono (by dsimp [T_step]; omega),
    ⟨Nat.succ_le_of_lt hc_lt,
      (ht_keep (qR 4) (Or.inl qd)).trans hs_n,
      (ht_keep (qR 5) (Or.inl qd)).trans hs_m,
      (ht_keep (qR 6) (Or.inl qd)).trans hs_os,
      (ht_keep (qR 11) (Or.inl qd)).trans hs_p,
      (ht_keep (qR 24) (Or.inl qd)).trans hs_1,
      (ht_keep (qR 38) (Or.inr qd)).trans hs_raw,
      (ht_keep (qR 39) (Or.inr qd)).trans hs_cnt,
      (ht_keep (qR 41) (Or.inr qd)).trans hs_nr,
      fun i hi ↦ ?_,
      fun b hb ↦ ?_,
      fun a_m hnr hnc ↦ ?_,
      fun _ _ ↦ rfl⟩,
    fun reg hrg ↦ (ht_keep reg hrg).trans (hs_ref reg hrg),
    by simp [t, rIdx, c]⟩
  · change i < t.regs rIdx at hi
    simp only [t, Data.set_regs, Function.update_self] at hi
    simp only [t, Data.set_mem, hs10_mem, hs6_mem]
    have hne_cnt : oddStart + 2 * (slRaw + i) ≠ oddStart + 2 * (slCnt + kv) := by omega
    rw [Function.update_of_ne hne_cnt]
    by_cases hic : i = c
    · subst hic; rw [Function.update_self]
    · rw [Function.update_of_ne (by omega)]; exact hmem_raw i (by omega)
  · change t.mem _ = ((List.range (t.regs rIdx)).filter _).length
    simp only [t, Data.set_regs, Function.update_self, List.range_succ, List.filter_append,
      List.filter_cons, List.filter_nil, List.length_append]
    simp only [Data.set_mem, hs10_mem, hs6_mem]
    by_cases hbk : b = kv
    · subst hbk
      rw [Function.update_self]
      simp [kv, oldCnt]
    · rw [Function.update_of_ne (by omega),
        Function.update_of_ne (by dsimp [B_max] at hb; omega), hmem_cnt b hb]
      have hne_kb : ¬(keyFn c = b) := fun e ↦ hbk e.symm
      rw [ite_eq_right (by simpa using hne_kb)]; simp [c]
  · simp only [t, Data.set_mem, hs10_mem, hs6_mem]
    rw [Function.update_of_ne (hnc kv hkey_le_B), Function.update_of_ne (hnr c hc_lt)]
    exact hmem_out a_m hnr hnc

private lemma exec_quadSortPassBStep {F : ConstraintFamily} {k w N_r B_max : ℕ}
    (keyFn : ℕ → ℕ) (_hkey_le : ∀ i < N_r, keyFn i ≤ B_max)
    (oddStart slCnt slPos totSlots : ℕ)
    (hdisj : slCnt + (B_max + 1) ≤ slPos ∧ slPos + (B_max + 1) ≤ totSlots)
    (refMem : ℕ → ℕ)
    (href_cnt : ∀ b ≤ B_max,
      refMem (oddStart + 2 * (slCnt + b)) =
        ((List.range N_r).filter (fun i ↦ decide (keyFn i = b))).length)
    (hfit : Fits w (oddStart + 2 * totSlots + N_r + B_max + 20)) :
    let R := quadBankSize F k
    let gtCnt (b : ℕ) : ℕ := ((List.range N_r).filter (fun i ↦ decide (b < keyFn i))).length
    let InvB (s : Data R) : Prop :=
      let idx := s.regs (qR 26)
      idx ≤ B_max + 1 ∧
      s.regs (qR 6) = oddStart ∧
        s.regs (qR 24) = 1 ∧
      s.regs (qR 29) = B_max + 1 ∧
        s.regs (qR 39) = slCnt ∧
      s.regs (qR 40) = slPos ∧
        s.regs (qR 42) = B_max ∧
      s.regs (qR 28) =
        ((List.range N_r).filter (fun i ↦ decide (B_max + 1 - idx ≤ keyFn i))).length ∧
      (∀ b ≤ B_max, B_max + 1 - idx ≤ b → s.mem (oddStart + 2 * (slPos + b)) = gtCnt b) ∧
      ∀ a_m, (∀ b ≤ B_max, a_m ≠ oddStart + 2 * (slPos + b)) → s.mem a_m = refMem a_m
    ∀ (s : Data R) (xRef : Data R),
      InvB s →
      (∀ reg : Fin R, reg.val < 26 ∨ reg.val ∈ ({35, 36, 37, 38, 39, 40, 41, 42} : Finset ℕ) →
        s.regs reg = xRef.regs reg) →
      s.regs (qR 26) < s.regs (qR 29) →
      ∃ t : Data R,
        ExecWithin w (quadSortPassBBody F k) s t 15 ∧
        InvB t ∧
        (∀ reg : Fin R, reg.val < 26 ∨ reg.val ∈ ({35, 36, 37, 38, 39, 40, 41, 42} : Finset ℕ) →
          t.regs reg = xRef.regs reg) ∧
        t.regs (qR 26) = s.regs (qR 26) + 1 := by
  intro R gtCnt InvB s xRef hInv hs_ref hlt_idx
  obtain ⟨_, hs_os, hs_1, hs_lim, hs_cnt, hs_pos, hs_bm, hs_acc, hmem_pos, hmem_out⟩ := hInv
  have hb_fits : ∀ v ≤ oddStart + 2 * totSlots + N_r + B_max + 20, Fits w v :=
    fun _ hv ↦ hfit.of_le hv
  let idx := s.regs (qR 26)
  have hidx_lt : idx < B_max + 1 := by rwa [hs_lim] at hlt_idx
  let kv := B_max - idx
  have hkv_le : kv ≤ B_max := Nat.sub_le _ _
  have hacc_eq_gt :
      ((List.range N_r).filter (fun i ↦ decide (B_max + 1 - idx ≤ keyFn i))).length =
        gtCnt kv := by
    dsimp only [gtCnt, kv]
    congr 1
    refine List.filter_congr fun i _ ↦ ?_
    by_cases h : B_max - idx < keyFn i
    · rw [decide_eq_true h, decide_eq_true (by omega)]
    · rw [decide_eq_false h, decide_eq_false (by omega)]
  have hsplit_gt : gtCnt kv + ((List.range N_r).filter (fun i ↦ decide (keyFn i = kv))).length =
      ((List.range N_r).filter (fun i ↦ decide (B_max + 1 - (idx + 1) ≤ keyFn i))).length := by
    let F_gt := (Finset.range N_r).filter fun i ↦ kv < keyFn i
    let F_eq := (Finset.range N_r).filter fun i ↦ keyFn i = kv
    let F_ge := (Finset.range N_r).filter fun i ↦ B_max + 1 - (idx + 1) ≤ keyFn i
    have h1 : gtCnt kv = F_gt.card := by
      dsimp only [gtCnt]
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]; congr 1; ext x; simp [F_gt]
    have h2 : ((List.range N_r).filter (fun i ↦ decide (keyFn i = kv))).length = F_eq.card := by
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]; congr 1; ext x; simp [F_eq]
    have h3 : ((List.range N_r).filter
        (fun i ↦ decide (B_max + 1 - (idx + 1) ≤ keyFn i))).length = F_ge.card := by
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]; congr 1; ext x; simp [F_ge]
    have hdisj_f : Disjoint F_gt F_eq := Finset.disjoint_left.mpr fun x ha hb ↦ by
      have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
    have hunion : F_gt ∪ F_eq = F_ge := by
      ext x; simp only [F_gt, F_eq, F_ge, Finset.mem_union, Finset.mem_filter, ← and_or_left]
      exact and_congr_right fun _ ↦ by dsimp only [kv]; omega
    rw [h1, h2, h3, ← Finset.card_union_of_disjoint hdisj_f, hunion]
  have hge_le_Nr :
      ((List.range N_r).filter (fun i ↦ decide (B_max + 1 - (idx + 1) ≤ keyFn i))).length ≤ N_r :=
    (List.length_filter_le _ _).trans (by simp)
  let rOddStart : Fin R := (qR 6)
  let rOne : Fin R := (qR 24)
  let rIdx : Fin R := (qR 26)
  let rKey : Fin R := (qR 27)
  let rAcc : Fin R := (qR 28)
  let rSlot : Fin R := (qR 32)
  let rVal : Fin R := (qR 33)
  let rTmp : Fin R := (qR 34)
  let rSlotCnt : Fin R := (qR 39)
  let rSlotPos : Fin R := (qR 40)
  let rBMax : Fin R := (qR 42)
  change s.regs rOddStart = oddStart at hs_os
  change s.regs rOne = 1 at hs_1
  change s.regs rSlotCnt = slCnt at hs_cnt
  change s.regs rSlotPos = slPos at hs_pos
  change s.regs rBMax = B_max at hs_bm
  change s.regs rAcc = ((List.range N_r).filter
    (fun i ↦ decide (B_max + 1 - idx ≤ keyFn i))).length at hs_acc
  let s1 := s.set rKey kv
  let s2 := s1.set rSlot (slPos + kv)
  have e1 : ExecWithin w (.op (.bin .sub rKey rBMax rIdx)) s s1 1 := by
    have hev : BinOp.sub.eval (s.regs rBMax) (s.regs rIdx) = kv := by
      simp [hs_bm, rIdx, idx, kv, BinOp.eval]
    exact exec_bin_q _ _ _ _ _ _ hev (hb_fits _ (by omega))
  have e2 : ExecWithin w (.op (.bin .add rSlot rSlotPos rKey)) s1 s2 1 := by
    have hev : BinOp.add.eval (s1.regs rSlotPos) (s1.regs rKey) = slPos + kv := by
      simp [s1, Function.update_of_ne (finR_ne : rSlotPos ≠ rKey), hs_pos, BinOp.eval]
    exact exec_bin_q _ _ _ _ _ _ hev (hb_fits _ (by omega))
  obtain ⟨s3, es3, hs3_mem, hs3_f⟩ :=
    exec_oddWriteCode (w := w) rOddStart rSlot rAcc rTmp
      (finR_ne) (finR_ne) s2
      (hb_fits _ (by
        simp [s2, s1, Function.update_of_ne (finR_ne : rOddStart ≠ rSlot),
          Function.update_of_ne (finR_ne : rOddStart ≠ rKey), hs_os]; omega))
  have hs3_addr : s2.regs rOddStart + 2 * s2.regs rSlot = oddStart + 2 * (slPos + kv) := by
    simp [s2, s1, Function.update_of_ne (finR_ne : rOddStart ≠ rSlot),
      Function.update_of_ne (finR_ne : rOddStart ≠ rKey), hs_os]
  have hs2_acc : s2.regs rAcc = gtCnt kv := by
    simp only [s2, s1, Data.set_regs, Function.update_of_ne (finR_ne : rAcc ≠ rSlot),
      Function.update_of_ne (finR_ne : rAcc ≠ rKey), hs_acc, hacc_eq_gt]
  rw [hs3_addr, hs2_acc] at hs3_mem
  have hs2_mem_s : s2.mem = s.mem := rfl
  rw [hs2_mem_s] at hs3_mem
  let s4 := s3.set rSlot (slCnt + kv)
  have e4 : ExecWithin w (.op (.bin .add rSlot rSlotCnt rKey)) s3 s4 1 := by
    have hev : BinOp.add.eval (s3.regs rSlotCnt) (s3.regs rKey) = slCnt + kv := by
      rw [hs3_f rSlotCnt (finR_ne), hs3_f rKey (finR_ne)]
      simp [s2, s1, Function.update_of_ne (finR_ne : rSlotCnt ≠ rSlot),
        Function.update_of_ne (finR_ne : rSlotCnt ≠ rKey),
        Function.update_of_ne (finR_ne : rKey ≠ rSlot), hs_cnt, BinOp.eval]
    exact exec_bin_q _ _ _ _ _ _ hev (hb_fits _ (by omega))
  have hs4_os : s4.regs rOddStart = oddStart := by
    simp only [s4, Data.set_regs, Function.update_of_ne (finR_ne : rOddStart ≠ rSlot)]
    rw [hs3_f rOddStart (finR_ne)]
    simp [s2, s1, Function.update_of_ne (finR_ne : rOddStart ≠ rSlot),
      Function.update_of_ne (finR_ne : rOddStart ≠ rKey), hs_os]
  have hs4_sl : s4.regs rSlot = slCnt + kv := by simp [s4]
  obtain ⟨s5, es5, hs5_mem, hs5_val, hs5_f⟩ :=
    exec_oddReadCode (w := w) rVal rOddStart rSlot rTmp (finR_ne) s4
      (hb_fits _ (by rw [hs4_os, hs4_sl]; omega))
  let cntKv := ((List.range N_r).filter (fun i ↦ decide (keyFn i = kv))).length
  have hs5_val_eq : s5.regs rVal = cntKv := by
    rw [hs5_val, hs4_os, hs4_sl]
    simp only [s4, Data.set_mem, hs3_mem]
    rw [Function.update_of_ne (by omega), hmem_out _ (by omega), href_cnt kv hkv_le]
  have hs5_acc : s5.regs rAcc = gtCnt kv := by
    rw [hs5_f rAcc (finR_ne) (finR_ne)]
    simp only [s4, Data.set_regs, Function.update_of_ne (finR_ne : rAcc ≠ rSlot)]
    rw [hs3_f rAcc (finR_ne)]
    exact hs2_acc
  let s6 := s5.set rAcc (gtCnt kv + cntKv)
  have e6 : ExecWithin w (.op (.bin .add rAcc rAcc rVal)) s5 s6 1 := by
    have hev : BinOp.add.eval (s5.regs rAcc) (s5.regs rVal) = gtCnt kv + cntKv := by
      simp [hs5_acc, hs5_val_eq, BinOp.eval]
    exact exec_bin_q _ _ _ _ _ _ hev (hb_fits _ (by rw [hsplit_gt]; omega))
  have hs6_keep : ∀ reg : Fin R, reg ∉ ({rKey, rAcc, rSlot, rVal, rTmp} : Finset (Fin R)) →
      s6.regs reg = s.regs reg := fun reg hnot ↦ by
    simp only [s6, Data.set_regs,
      Function.update_of_ne (fun e : reg = rAcc ↦ hnot (by rw [e]; simp))]
    rw [hs5_f reg (fun e ↦ hnot (by rw [e]; simp)) (fun e ↦ hnot (by rw [e]; simp))]
    simp only [s4, Data.set_regs,
      Function.update_of_ne (fun e : reg = rSlot ↦ hnot (by rw [e]; simp))]
    rw [hs3_f reg (fun e ↦ hnot (by rw [e]; simp))]
    simp [s2, s1, Function.update_of_ne (fun e : reg = rSlot ↦ hnot (by rw [e]; simp)),
      Function.update_of_ne (fun e : reg = rKey ↦ hnot (by rw [e]; simp))]
  let t := s6.set rIdx (idx + 1)
  have e7 : ExecWithin w (.op (.bin .add rIdx rIdx rOne)) s6 t 1 := by
    have hev : BinOp.add.eval (s6.regs rIdx) (s6.regs rOne) = idx + 1 := by
      rw [hs6_keep rIdx (by simp [rIdx, rKey, rAcc, rSlot, rVal, rTmp, finR_ne]),
        hs6_keep rOne (by simp [rOne, rKey, rAcc, rSlot, rVal, rTmp, finR_ne]), hs_1]
      rfl
    exact exec_bin_q _ _ _ _ _ _ hev (hb_fits _ (by omega))
  have eAll := e1.seq (e2.seq (es3.seq (e4.seq (es5.seq (e6.seq e7)))))
  have ht_keep : ∀ reg : Fin R, reg.val < 26 ∨ reg.val ∈ ({35, 36, 37, 38, 39, 40, 41, 42} :
      Finset ℕ) → t.regs reg = s.regs reg := fun reg hrg ↦ by
    have hne26 : reg ≠ rIdx := by
      intro e; subst e; dsimp [rIdx] at hrg; rcases hrg with h | h <;> [omega; simp at h]
    have hnot : reg ∉ ({rKey, rAcc, rSlot, rVal, rTmp} : Finset (Fin R)) := by
      intro hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;>
        (rcases hrg with h | h <;> [dsimp [rKey, rAcc, rSlot, rVal, rTmp] at h; skip] <;>
          try omega) <;> simp [rKey, rAcc, rSlot, rVal, rTmp] at h
    simp [t, Function.update_of_ne hne26, hs6_keep reg hnot]
  refine ⟨t, eAll.mono (by decide),
    ⟨Nat.succ_le_of_lt hidx_lt,
      (ht_keep (qR 6) (Or.inl qd)).trans hs_os,
      (ht_keep (qR 24) (Or.inl qd)).trans hs_1,
      by
        simp only [t, Data.set_regs,
          Function.update_of_ne (finR_ne : ((qR 29) : Fin R) ≠
            rIdx)]
        exact (hs6_keep (qR 29)
          (by simp [rKey, rAcc, rSlot, rVal, rTmp, finR_ne])).trans hs_lim,
      (ht_keep (qR 39) (Or.inr qd)).trans hs_cnt,
      (ht_keep (qR 40) (Or.inr qd)).trans hs_pos,
      (ht_keep (qR 42) (Or.inr qd)).trans hs_bm,
      by
        change t.regs rAcc = _
        simp only [t, s6, Data.set_regs,
          Function.update_of_ne (finR_ne : rAcc ≠ rIdx), Function.update_self]
        change _ = ((List.range N_r).filter
          (fun i ↦ decide (B_max + 1 - t.regs rIdx ≤ keyFn i))).length
        simp only [t, Data.set_regs, Function.update_self]
        exact hsplit_gt,
      fun b hb hge ↦ ?_,
      fun a_m hnp ↦ ?_⟩,
    fun reg hrg ↦ (ht_keep reg hrg).trans (hs_ref reg hrg),
    by simp [t, rIdx, idx]⟩
  · change B_max + 1 - t.regs rIdx ≤ b at hge
    simp only [t, Data.set_regs, Function.update_self] at hge
    simp only [t, s6, Data.set_mem, hs5_mem, s4, hs3_mem]
    by_cases hbk : b = kv
    · subst hbk; rw [Function.update_self]
    · rw [Function.update_of_ne (by omega)]
      exact hmem_pos b hb (by dsimp [kv] at hbk; omega)
  · simp only [t, s6, Data.set_mem, hs5_mem, s4, hs3_mem]
    rw [Function.update_of_ne (hnp kv hkv_le)]
    exact hmem_out a_m hnp

private lemma exec_quadSortPassCStep {F : ConstraintFamily} {k w N_r B_max : ℕ}
    (keyFn : ℕ → ℕ) (hkey_le : ∀ i < N_r, keyFn i ≤ B_max)
    (oddStart slCode slVal slNW slRaw slPos totSlots : ℕ)
    (hdisj : slCode + N_r ≤ slVal ∧ slVal + N_r ≤ slNW ∧ slNW + N_r ≤ slRaw ∧
      slRaw + N_r ≤ slPos ∧ slPos + (B_max + 1) ≤ totSlots)
    (refMem : ℕ → ℕ)
    (href_raw : ∀ i < N_r, refMem (oddStart + 2 * (slRaw + i)) = keyFn i)
    (hfit : Fits w (oddStart + 2 * totSlots + N_r + B_max + 20)) :
    let R := quadBankSize F k
    let rk (i : Fin N_r) : Fin N_r := countingSortRank N_r keyFn i
    let gtCnt (b : ℕ) : ℕ := ((List.range N_r).filter (fun i ↦ decide (b < keyFn i))).length
    let InvC (s : Data R) : Prop :=
      let c := s.regs (qR 26)
      c ≤ N_r ∧
      s.regs (qR 6) = oddStart ∧
        s.regs (qR 24) = 1 ∧
      s.regs (qR 25) = 0 ∧
        s.regs (qR 35) = slCode ∧
      s.regs (qR 36) = slVal ∧
        s.regs (qR 37) = slNW ∧
      s.regs (qR 38) = slRaw ∧
        s.regs (qR 40) = slPos ∧
      s.regs (qR 41) = N_r ∧
      (∀ b ≤ B_max, s.mem (oddStart + 2 * (slPos + b)) =
        gtCnt b + ((List.range c).filter (fun i ↦ decide (keyFn i = b))).length) ∧
      (∀ (i : Fin N_r), i.val < c →
        s.mem (oddStart + 2 * (slCode + (rk i).val)) = i.val ∧
        s.mem (oddStart + 2 * (slVal + (rk i).val)) = (if 0 < keyFn i.val then 1 else 0) ∧
        s.mem (oddStart + 2 * (slNW + (rk i).val)) = keyFn i.val - 1) ∧
      ∀ a_m, (∀ v < N_r, a_m ≠ oddStart + 2 * (slCode + v)) →
        (∀ v < N_r, a_m ≠ oddStart + 2 * (slVal + v)) →
        (∀ v < N_r, a_m ≠ oddStart + 2 * (slNW + v)) →
        (∀ b ≤ B_max, a_m ≠ oddStart + 2 * (slPos + b)) → s.mem a_m = refMem a_m
    ∀ (s : Data R) (xRef : Data R),
      InvC s →
      (∀ reg : Fin R, reg.val < 26 ∨ reg.val ∈ ({35, 36, 37, 38, 39, 40, 41, 42} : Finset ℕ) →
        s.regs reg = xRef.regs reg) →
      s.regs (qR 26) < s.regs (qR 41) →
      ∃ t : Data R,
        ExecWithin w (quadSortPassCBody F k) s t 32 ∧
        InvC t ∧
        (∀ reg : Fin R, reg.val < 26 ∨ reg.val ∈ ({35, 36, 37, 38, 39, 40, 41, 42} : Finset ℕ) →
          t.regs reg = xRef.regs reg) ∧
        t.regs (qR 26) = s.regs (qR 26) + 1 := by
  intro R rk gtCnt InvC s xRef hInv hs_ref hlt_idx
  obtain ⟨_, hs_os, hs_1, hs_0, hs_sc, hs_sv, hs_sw, hs_sr, hs_sp, hs_nr, hmem_pos,
    hmem_out3, hmem_other⟩ := hInv
  have hb_fits : ∀ v ≤ oddStart + 2 * totSlots + N_r + B_max + 20, Fits w v :=
    fun _ hv ↦ hfit.of_le hv
  let c := s.regs (qR 26)
  have hc_lt : c < N_r := by rwa [hs_nr] at hlt_idx
  let cFin : Fin N_r := ⟨c, hc_lt⟩
  let kv := keyFn c
  have hkv_le : kv ≤ B_max := hkey_le c hc_lt
  let pVal := (rk cFin).val
  have hpVal_lt : pVal < N_r := (rk cFin).isLt
  have hpVal_eq : pVal = gtCnt kv +
      ((List.range c).filter (fun i ↦ decide (keyFn i = kv))).length := rfl
  have hrk_inj : Function.Injective rk := (countingSortRank_bijective_and_antitone keyFn).1.1
  let rOddStart : Fin R := (qR 6)
  let rOne : Fin R := (qR 24)
  let rZero : Fin R := (qR 25)
  let rIdx : Fin R := (qR 26)
  let rKey : Fin R := (qR 27)
  let rPos : Fin R := (qR 28)
  let rPos1 : Fin R := (qR 29)
  let rSlot : Fin R := (qR 32)
  let rVal : Fin R := (qR 33)
  let rTmp : Fin R := (qR 34)
  let rSlotOutCode : Fin R := (qR 35)
  let rSlotOutVal : Fin R := (qR 36)
  let rSlotOutNW : Fin R := (qR 37)
  let rSlotRaw : Fin R := (qR 38)
  let rSlotPos : Fin R := (qR 40)
  change s.regs rOddStart = oddStart at hs_os
  change s.regs rOne = 1 at hs_1
  change s.regs rZero = 0 at hs_0
  change s.regs rSlotRaw = slRaw at hs_sr
  change s.regs rSlotPos = slPos at hs_sp
  let s1 := s.set rSlot (slRaw + c)
  have e1 : ExecWithin w (.op (.bin .add rSlot rSlotRaw rIdx)) s s1 1 := by
    have hev : BinOp.add.eval (s.regs rSlotRaw) (s.regs rIdx) = slRaw + c := by
      simp [hs_sr, rIdx, c, BinOp.eval]
    exact exec_bin_q _ _ _ _ _ _ hev (hb_fits _ (by omega))
  obtain ⟨s2, es2, hs2_mem, hs2_key, hs2_f⟩ :=
    exec_oddReadCode (w := w) rKey rOddStart rSlot rTmp (finR_ne) s1
      (hb_fits _ (by
        simp [s1, Function.update_of_ne (finR_ne : rOddStart ≠ rSlot), hs_os]; omega))
  have hs2_key_eq : s2.regs rKey = kv := by
    rw [hs2_key]
    simp only [s1, Data.set_regs, Function.update_of_ne (finR_ne : rOddStart ≠ rSlot),
      Function.update_self, hs_os, Data.set_mem]
    rw [hmem_other _ (by omega) (by omega) (by omega) (by omega), href_raw c hc_lt]
  let s3 := s2.set rSlot (slPos + kv)
  have e3 : ExecWithin w (.op (.bin .add rSlot rSlotPos rKey)) s2 s3 1 := by
    have hev : BinOp.add.eval (s2.regs rSlotPos) (s2.regs rKey) = slPos + kv := by
      rw [hs2_f rSlotPos (finR_ne) (finR_ne), hs2_key_eq]
      simp [s1, Function.update_of_ne (finR_ne : rSlotPos ≠ rSlot), hs_sp, BinOp.eval]
    exact exec_bin_q _ _ _ _ _ _ hev (hb_fits _ (by omega))
  have hs3_os : s3.regs rOddStart = oddStart := by
    simp only [s3, Data.set_regs, Function.update_of_ne (finR_ne : rOddStart ≠ rSlot)]
    rw [hs2_f rOddStart (finR_ne) (finR_ne)]
    simp [s1, Function.update_of_ne (finR_ne : rOddStart ≠ rSlot), hs_os]
  obtain ⟨s4, es4, hs4_mem, hs4_pos, hs4_f⟩ :=
    exec_oddReadCode (w := w) rPos rOddStart rSlot rTmp (finR_ne) s3
      (hb_fits _ (by rw [hs3_os]; simp [s3]; omega))
  have hs4_pos_eq : s4.regs rPos = pVal := by
    rw [hs4_pos, hs3_os]
    simp only [s3, Data.set_regs, Function.update_self, Data.set_mem, hs2_mem, s1]
    rw [hmem_pos kv hkv_le, ← hpVal_eq]
  have hs4_1 : s4.regs rOne = 1 := by
    rw [hs4_f rOne (finR_ne) (finR_ne)]
    simp only [s3, Data.set_regs, Function.update_of_ne (finR_ne : rOne ≠ rSlot)]
    rw [hs2_f rOne (finR_ne) (finR_ne)]
    simp [s1, Function.update_of_ne (finR_ne : rOne ≠ rSlot), hs_1]
  let s5 := s4.set rPos1 (pVal + 1)
  have e5 : ExecWithin w (.op (.bin .add rPos1 rPos rOne)) s4 s5 1 := by
    have hev : BinOp.add.eval (s4.regs rPos) (s4.regs rOne) = pVal + 1 := by
      simp [hs4_pos_eq, hs4_1, BinOp.eval]
    exact exec_bin_q _ _ _ _ _ _ hev (hb_fits _ (by omega))
  have hs5_os : s5.regs rOddStart = oddStart := by
    simp only [s5, Data.set_regs, Function.update_of_ne (finR_ne : rOddStart ≠ rPos1)]
    rw [hs4_f rOddStart (finR_ne) (finR_ne)]; exact hs3_os
  have hs5_sl : s5.regs rSlot = slPos + kv := by
    simp only [s5, Data.set_regs, Function.update_of_ne (finR_ne : rSlot ≠ rPos1)]
    rw [hs4_f rSlot (finR_ne) (finR_ne)]; simp [s3]
  obtain ⟨s6, es6, hs6_mem, hs6_f⟩ :=
    exec_oddWriteCode (w := w) rOddStart rSlot rPos1 rTmp
      (finR_ne) (finR_ne) s5
      (hb_fits _ (by rw [hs5_os, hs5_sl]; omega))
  rw [hs5_os, hs5_sl, show s5.regs rPos1 = pVal + 1 from by simp [s5]] at hs6_mem
  have hs5_mem_s : s5.mem = s.mem := by simp [s5, hs4_mem, s3, hs2_mem, s1]
  rw [hs5_mem_s] at hs6_mem
  have hs6_keep : ∀ reg : Fin R, reg ∉ ({rKey, rPos, rPos1, rSlot, rTmp} : Finset (Fin R)) →
      s6.regs reg = s.regs reg := fun reg hnot ↦ by
    rw [hs6_f reg (fun e ↦ hnot (by rw [e]; simp))]
    simp only [s5, Data.set_regs,
      Function.update_of_ne (fun e : reg = rPos1 ↦ hnot (by rw [e]; simp))]
    rw [hs4_f reg (fun e ↦ hnot (by rw [e]; simp)) (fun e ↦ hnot (by rw [e]; simp))]
    simp only [s3, Data.set_regs,
      Function.update_of_ne (fun e : reg = rSlot ↦ hnot (by rw [e]; simp))]
    rw [hs2_f reg (fun e ↦ hnot (by rw [e]; simp)) (fun e ↦ hnot (by rw [e]; simp))]
    simp [s1, Function.update_of_ne (fun e : reg = rSlot ↦ hnot (by rw [e]; simp))]
  have hs6_pos : s6.regs rPos = pVal := by
    rw [hs6_f rPos (finR_ne)]
    simp [s5, Function.update_of_ne (finR_ne : rPos ≠ rPos1), hs4_pos_eq]
  have hs6_key : s6.regs rKey = kv := by
    rw [hs6_f rKey (finR_ne)]
    simp only [s5, Data.set_regs, Function.update_of_ne (finR_ne : rKey ≠ rPos1)]
    rw [hs4_f rKey (finR_ne) (finR_ne)]
    simp [s3, Function.update_of_ne (finR_ne : rKey ≠ rSlot), hs2_key_eq]
  let s7 := s6.set rSlot (slCode + pVal)
  have e7 : ExecWithin w (.op (.bin .add rSlot rSlotOutCode rPos)) s6 s7 1 := by
    have hev : BinOp.add.eval (s6.regs rSlotOutCode) (s6.regs rPos) = slCode + pVal := by
      rw [hs6_keep rSlotOutCode (by simp [rSlotOutCode, rKey, rPos, rPos1, rSlot, rTmp, finR_ne]),
        hs6_pos, hs_sc]
      rfl
    exact exec_bin_q _ _ _ _ _ _ hev (hb_fits _ (by omega))
  have hs7_os : s7.regs rOddStart = oddStart := by
    simp only [s7, Data.set_regs, Function.update_of_ne (finR_ne : rOddStart ≠ rSlot)]
    exact (hs6_keep rOddStart (by simp [rOddStart, rKey, rPos, rPos1, rSlot, rTmp, finR_ne])).trans
      hs_os
  have hs7_idx : s7.regs rIdx = c := by
    simp only [s7, Data.set_regs, Function.update_of_ne (finR_ne : rIdx ≠ rSlot)]
    exact hs6_keep rIdx (by simp [rIdx, rKey, rPos, rPos1, rSlot, rTmp, finR_ne])
  obtain ⟨s8, es8, hs8_mem, hs8_f⟩ :=
    exec_oddWriteCode (w := w) rOddStart rSlot rIdx rTmp
      (finR_ne) (finR_ne) s7
      (hb_fits _ (by rw [hs7_os]; simp [s7]; omega))
  rw [hs7_os, show s7.regs rSlot = slCode + pVal from by simp [s7], hs7_idx] at hs8_mem
  have hs7_mem_s6 : s7.mem = s6.mem := rfl
  rw [hs7_mem_s6] at hs8_mem
  have hs8_keep : ∀ reg : Fin R, reg ∉ ({rKey, rPos, rPos1, rSlot, rTmp} : Finset (Fin R)) →
      s8.regs reg = s.regs reg := fun reg hnot ↦ by
    rw [hs8_f reg (fun e ↦ hnot (by rw [e]; simp))]
    simp only [s7, Data.set_regs,
      Function.update_of_ne (fun e : reg = rSlot ↦ hnot (by rw [e]; simp))]
    exact hs6_keep reg hnot
  have hs8_pos : s8.regs rPos = pVal := by
    rw [hs8_f rPos (finR_ne)]
    simp [s7, Function.update_of_ne (finR_ne : rPos ≠ rSlot), hs6_pos]
  have hs8_key : s8.regs rKey = kv := by
    rw [hs8_f rKey (finR_ne)]
    simp [s7, Function.update_of_ne (finR_ne : rKey ≠ rSlot), hs6_key]
  have hs8_0 : s8.regs rZero = 0 :=
    (hs8_keep rZero (by simp [rZero, rKey, rPos, rPos1, rSlot, rTmp, finR_ne])).trans hs_0
  have hs8_1 : s8.regs rOne = 1 :=
    (hs8_keep rOne (by simp [rOne, rKey, rPos, rPos1, rSlot, rTmp, finR_ne])).trans hs_1
  have hs8_os : s8.regs rOddStart = oddStart :=
    (hs8_keep rOddStart (by simp [rOddStart, rKey, rPos, rPos1, rSlot, rTmp, finR_ne])).trans hs_os
  have hs8_sv : s8.regs rSlotOutVal = slVal :=
    (hs8_keep rSlotOutVal (by simp [rSlotOutVal, rKey, rPos, rPos1, rSlot, rTmp, finR_ne])).trans
      hs_sv
  have hs8_sw : s8.regs rSlotOutNW = slNW :=
    (hs8_keep rSlotOutNW (by simp [rSlotOutNW, rKey, rPos, rPos1, rSlot, rTmp, finR_ne])).trans
      hs_sw
  have hex_s9 : ∃ s9 : Data R,
      ExecWithin w
        (.branch (.lt rZero rKey)
          (.seq (.op (.bin .add rSlot rSlotOutVal rPos)) <|
           .seq (oddWriteCode rOddStart rSlot rOne rTmp) <|
           .seq (.op (.bin .sub rVal rKey rOne)) <|
           .seq (.op (.bin .add rSlot rSlotOutNW rPos)) <|
           oddWriteCode rOddStart rSlot rVal rTmp)
          (.seq (.op (.bin .add rSlot rSlotOutVal rPos)) <|
           .seq (oddWriteCode rOddStart rSlot rZero rTmp) <|
           .seq (.op (.bin .add rSlot rSlotOutNW rPos)) <|
           oddWriteCode rOddStart rSlot rZero rTmp))
        s8 s9 12 ∧
      s9.mem = Function.update
        (Function.update s8.mem (oddStart + 2 * (slVal + pVal)) (if 0 < kv then 1 else 0))
        (oddStart + 2 * (slNW + pVal)) (kv - 1) ∧
      ∀ reg : Fin R, reg ∉ ({rKey, rPos, rPos1, rSlot, rVal, rTmp} : Finset (Fin R)) →
        s9.regs reg = s.regs reg := by
    by_cases hkv_pos : 0 < kv
    · have hc_pos : Cond.Holds (.lt rZero rKey) s8 := by
        simp [Cond.holds_lt, hs8_0, hs8_key, hkv_pos]
      let u1 := s8.set rSlot (slVal + pVal)
      have eu1 : ExecWithin w (.op (.bin .add rSlot rSlotOutVal rPos)) s8 u1 1 := by
        have hev : BinOp.add.eval (s8.regs rSlotOutVal) (s8.regs rPos) = slVal + pVal := by
          simp [hs8_sv, hs8_pos, BinOp.eval]
        exact exec_bin_q _ _ _ _ _ _ hev (hb_fits _ (by omega))
      obtain ⟨u2, eu2, hu2_mem, hu2_f⟩ :=
        exec_oddWriteCode (w := w) rOddStart rSlot rOne rTmp
          (finR_ne) (finR_ne) u1
          (hb_fits _ (by
            simp [u1, Function.update_of_ne (finR_ne : rOddStart ≠ rSlot), hs8_os];
            omega))
      have hu2_keep : ∀ reg : Fin R, reg ≠ rSlot → reg ≠ rTmp → u2.regs reg = s8.regs reg :=
        fun reg h32 h34 ↦ (hu2_f reg h34).trans (by simp [u1, Function.update_of_ne h32])
      let u3 := u2.set rVal (kv - 1)
      have eu3 : ExecWithin w (.op (.bin .sub rVal rKey rOne)) u2 u3 1 := by
        have hev : BinOp.sub.eval (u2.regs rKey) (u2.regs rOne) = kv - 1 := by
          rw [hu2_keep rKey (finR_ne) (finR_ne),
            hu2_keep rOne (finR_ne) (finR_ne), hs8_key, hs8_1]
          rfl
        exact exec_bin_q _ _ _ _ _ _ hev (hb_fits _ (by omega))
      let u4 := u3.set rSlot (slNW + pVal)
      have eu4 : ExecWithin w (.op (.bin .add rSlot rSlotOutNW rPos)) u3 u4 1 := by
        have hev : BinOp.add.eval (u3.regs rSlotOutNW) (u3.regs rPos) = slNW + pVal := by
          simp only [u3, Data.set_regs,
            Function.update_of_ne (finR_ne : rSlotOutNW ≠ rVal),
            Function.update_of_ne (finR_ne : rPos ≠ rVal)]
          rw [hu2_keep rSlotOutNW (finR_ne) (finR_ne),
            hu2_keep rPos (finR_ne) (finR_ne), hs8_sw, hs8_pos]
          rfl
        exact exec_bin_q _ _ _ _ _ _ hev (hb_fits _ (by omega))
      have hu4_os : u4.regs rOddStart = oddStart := by
        simp only [u4, u3, Data.set_regs,
          Function.update_of_ne (finR_ne : rOddStart ≠ rSlot),
          Function.update_of_ne (finR_ne : rOddStart ≠ rVal)]
        exact (hu2_keep rOddStart (finR_ne) (finR_ne)).trans hs8_os
      obtain ⟨s9, es9, hs9_mem, hs9_f⟩ :=
        exec_oddWriteCode (w := w) rOddStart rSlot rVal rTmp
          (finR_ne) (finR_ne) u4
          (hb_fits _ (by rw [hu4_os]; simp [u4]; omega))
      refine ⟨s9,
        (alg_branch_pos hc_pos (eu1.seq (eu2.seq (eu3.seq (eu4.seq es9))))).mono (by decide),
        ?_, fun reg hnot ↦ ?_⟩
      · rw [hs9_mem, hu4_os]
        simp only [u4, u3, Data.set_regs, Function.update_self,
          Function.update_of_ne (finR_ne : rVal ≠ rSlot), Data.set_mem, hu2_mem, u1,
          Function.update_of_ne (finR_ne : rOddStart ≠ rSlot),
          Function.update_of_ne (finR_ne : rOne ≠ rSlot), hs8_os, hs8_1,
          ite_eq_left hkv_pos]
      · rw [hs9_f reg (fun e ↦ hnot (by rw [e]; simp))]
        simp only [u4, u3, Data.set_regs,
          Function.update_of_ne (fun e : reg = rSlot ↦ hnot (by rw [e]; simp)),
          Function.update_of_ne (fun e : reg = rVal ↦ hnot (by rw [e]; simp))]
        rw [hu2_keep reg (fun e ↦ hnot (by rw [e]; simp)) (fun e ↦ hnot (by rw [e]; simp))]
        exact hs8_keep reg (fun hm ↦ hnot (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp))
    · have hc_npos : ¬Cond.Holds (.lt rZero rKey) s8 := by
        simp [Cond.holds_lt, hs8_0, hs8_key, hkv_pos]
      have hkv0 : kv = 0 := by omega
      let u1 := s8.set rSlot (slVal + pVal)
      have eu1 : ExecWithin w (.op (.bin .add rSlot rSlotOutVal rPos)) s8 u1 1 := by
        have hev : BinOp.add.eval (s8.regs rSlotOutVal) (s8.regs rPos) = slVal + pVal := by
          simp [hs8_sv, hs8_pos, BinOp.eval]
        exact exec_bin_q _ _ _ _ _ _ hev (hb_fits _ (by omega))
      obtain ⟨u2, eu2, hu2_mem, hu2_f⟩ :=
        exec_oddWriteCode (w := w) rOddStart rSlot rZero rTmp
          (finR_ne) (finR_ne) u1
          (hb_fits _ (by
            simp [u1, Function.update_of_ne (finR_ne : rOddStart ≠ rSlot), hs8_os];
            omega))
      have hu2_keep : ∀ reg : Fin R, reg ≠ rSlot → reg ≠ rTmp → u2.regs reg = s8.regs reg :=
        fun reg h32 h34 ↦ (hu2_f reg h34).trans (by simp [u1, Function.update_of_ne h32])
      let u3 := u2.set rSlot (slNW + pVal)
      have eu3 : ExecWithin w (.op (.bin .add rSlot rSlotOutNW rPos)) u2 u3 1 := by
        have hev : BinOp.add.eval (u2.regs rSlotOutNW) (u2.regs rPos) = slNW + pVal := by
          rw [hu2_keep rSlotOutNW (finR_ne) (finR_ne),
            hu2_keep rPos (finR_ne) (finR_ne), hs8_sw, hs8_pos]
          rfl
        exact exec_bin_q _ _ _ _ _ _ hev (hb_fits _ (by omega))
      have hu3_os : u3.regs rOddStart = oddStart := by
        simp only [u3, Data.set_regs,
          Function.update_of_ne (finR_ne : rOddStart ≠ rSlot)]
        exact (hu2_keep rOddStart (finR_ne) (finR_ne)).trans hs8_os
      obtain ⟨s9, es9, hs9_mem, hs9_f⟩ :=
        exec_oddWriteCode (w := w) rOddStart rSlot rZero rTmp
          (finR_ne) (finR_ne) u3
          (hb_fits _ (by rw [hu3_os]; simp [u3]; omega))
      refine ⟨s9,
        (alg_branch_neg hc_npos (eu1.seq (eu2.seq (eu3.seq es9)))).mono (by decide),
        ?_, fun reg hnot ↦ ?_⟩
      · rw [hs9_mem, hu3_os]
        have hu3_z : u3.regs rZero = 0 := by
          simp only [u3, Data.set_regs,
            Function.update_of_ne (finR_ne : rZero ≠ rSlot)]
          exact (hu2_keep rZero (finR_ne) (finR_ne)).trans hs8_0
        rw [hu3_z]
        simp [u3, hu2_mem, u1, Function.update_of_ne (finR_ne : rOddStart ≠ rSlot),
          Function.update_of_ne (finR_ne : rZero ≠ rSlot), hs8_os, hs8_0, hkv0]
      · rw [hs9_f reg (fun e ↦ hnot (by rw [e]; simp))]
        simp only [u3, Data.set_regs,
          Function.update_of_ne (fun e : reg = rSlot ↦ hnot (by rw [e]; simp))]
        rw [hu2_keep reg (fun e ↦ hnot (by rw [e]; simp)) (fun e ↦ hnot (by rw [e]; simp))]
        exact hs8_keep reg (fun hm ↦ hnot (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp))
  obtain ⟨s9, es9, hs9_mem, hs9_keep⟩ := hex_s9
  let t := s9.set rIdx (c + 1)
  have e10 : ExecWithin w (.op (.bin .add rIdx rIdx rOne)) s9 t 1 := by
    have hev : BinOp.add.eval (s9.regs rIdx) (s9.regs rOne) = c + 1 := by
      rw [hs9_keep rIdx (by simp [rIdx, rKey, rPos, rPos1, rSlot, rVal, rTmp, finR_ne]),
        hs9_keep rOne (by simp [rOne, rKey, rPos, rPos1, rSlot, rVal, rTmp, finR_ne]), hs_1]
      rfl
    exact exec_bin_q _ _ _ _ _ _ hev (hb_fits _ (by omega))
  have eAll := e1.seq (es2.seq (e3.seq (es4.seq (e5.seq (es6.seq (e7.seq (es8.seq
    (es9.seq e10))))))))
  have ht_keep : ∀ reg : Fin R, reg.val < 26 ∨ reg.val ∈ ({35, 36, 37, 38, 39, 40, 41, 42} :
      Finset ℕ) → t.regs reg = s.regs reg := fun reg hrg ↦ by
    have hne26 : reg ≠ rIdx := by
      intro e; subst e; dsimp [rIdx] at hrg; rcases hrg with h | h <;> [omega; simp at h]
    have hnot : reg ∉ ({rKey, rPos, rPos1, rSlot, rVal, rTmp} : Finset (Fin R)) := by
      intro hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rcases hrg with h | h <;>
          [dsimp [rKey, rPos, rPos1, rSlot, rVal, rTmp] at h; skip] <;>
          try omega) <;> simp [rKey, rPos, rPos1, rSlot, rVal, rTmp] at h
    simp [t, Function.update_of_ne hne26, hs9_keep reg hnot]
  refine ⟨t, eAll.mono (by decide),
    ⟨Nat.succ_le_of_lt hc_lt,
      (ht_keep (qR 6) (Or.inl qd)).trans hs_os,
      (ht_keep (qR 24) (Or.inl qd)).trans hs_1,
      (ht_keep (qR 25) (Or.inl qd)).trans hs_0,
      (ht_keep (qR 35) (Or.inr qd)).trans hs_sc,
      (ht_keep (qR 36) (Or.inr qd)).trans hs_sv,
      (ht_keep (qR 37) (Or.inr qd)).trans hs_sw,
      (ht_keep (qR 38) (Or.inr qd)).trans hs_sr,
      (ht_keep (qR 40) (Or.inr qd)).trans hs_sp,
      (ht_keep (qR 41) (Or.inr qd)).trans hs_nr,
      fun b hb ↦ ?_,
      fun i hi ↦ ?_,
      fun a_m hnc hnv hnw hnp ↦ ?_⟩,
    fun reg hrg ↦ (ht_keep reg hrg).trans (hs_ref reg hrg),
    by simp [t, rIdx, c]⟩
  · change t.mem _ = gtCnt b + ((List.range (t.regs rIdx)).filter _).length
    simp only [t, Data.set_regs, Function.update_self, List.range_succ, List.filter_append,
      List.filter_cons, List.filter_nil, List.length_append]
    simp only [Data.set_mem, hs9_mem, hs8_mem, hs6_mem]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    by_cases hbk : b = kv
    · subst hbk
      rw [Function.update_self]
      simp [kv, hpVal_eq, Nat.add_assoc]
    · rw [Function.update_of_ne (by omega), hmem_pos b hb]
      have hne_kb : ¬(keyFn c = b) := fun e ↦ hbk e.symm
      rw [ite_eq_right (by simpa using hne_kb)]; simp [c]
  · change i < t.regs rIdx at hi
    simp only [t, Data.set_regs, Function.update_self] at hi
    simp only [t, Data.set_mem, hs9_mem, hs8_mem, hs6_mem]
    by_cases hic : i.val = c
    · have hi_eq : i = cFin := Fin.ext hic
      subst hi_eq
      change _ ∧ _ ∧ _
      refine ⟨?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]
      · rw [Function.update_of_ne (by omega), Function.update_self]
      · rw [Function.update_self]
    · have hlt_ic : i.val < c := by omega
      have hne_rk : (rk i).val ≠ pVal := fun e ↦ hic (congrArg Fin.val (hrk_inj (Fin.ext e)))
      have hi_prev := hmem_out3 i hlt_ic
      have hri_lt : (rk i).val < N_r := (rk i).isLt
      refine ⟨?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hi_prev.1
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hi_prev.2.1
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hi_prev.2.2
  · simp only [t, Data.set_mem, hs9_mem, hs8_mem, hs6_mem]
    rw [Function.update_of_ne (hnw pVal hpVal_lt), Function.update_of_ne (hnv pVal hpVal_lt),
      Function.update_of_ne (hnc pVal hpVal_lt), Function.update_of_ne (hnp kv hkv_le)]
    exact hmem_other a_m hnc hnv hnw hnp

private lemma quadSortedPart_of_countingSort {F : ConstraintFamily} (Φ : CSPInstance F)
    {P a oddStart slCode slVal slNW : ℕ} {mem : ℕ → ℕ}
    (hkey_le_B : ∀ c, quadSortKey Φ P a c ≤ 2 * quadNodeShift Φ.constraints.length a + 1)
    (hy_out3 : ∀ i : Fin (P ^ a),
      mem (oddStart + 2 * (slCode + (countingSortRank (P ^ a) (quadSortKey Φ P a) i).val)) =
        i.val ∧
      mem (oddStart + 2 * (slVal + (countingSortRank (P ^ a) (quadSortKey Φ P a) i).val)) =
        (if 0 < quadSortKey Φ P a i.val then 1 else 0) ∧
      mem (oddStart + 2 * (slNW + (countingSortRank (P ^ a) (quadSortKey Φ P a) i).val)) =
        quadSortKey Φ P a i.val - 1) :
    QuadSortedPart Φ P a
      (fun v ↦ mem (oddStart + 2 * (slCode + v)))
      (fun v ↦ mem (oddStart + 2 * (slVal + v)))
      (fun v ↦ mem (oddStart + 2 * (slNW + v))) := by
  let N_r := P ^ a
  let rk (i : Fin N_r) : Fin N_r := countingSortRank N_r (quadSortKey Φ P a) i
  obtain ⟨hrk_bij, hrk_anti⟩ :=
    countingSortRank_bijective_and_antitone (N := N_r) (quadSortKey Φ P a)
  refine ⟨fun v hv ↦ ?_, fun v hv hval1 ↦ ?_, fun v hv hval0 ↦ ?_,
    fun {u v} huv hv ↦ ?_, fun hnP t ht_strict ↦ ?_⟩
  · obtain ⟨i, hi_eq⟩ := hrk_bij.2 ⟨v, hv⟩
    have hv_eq : v = (rk i).val := (congrArg Fin.val hi_eq).symm
    rw [hv_eq]
    obtain ⟨_, hv_m, hw_m⟩ := hy_out3 i
    rw [hv_m, hw_m]
    have hk_le := hkey_le_B i.val
    refine ⟨by split_ifs <;> decide, by omega⟩
  · obtain ⟨i, hi_eq⟩ := hrk_bij.2 ⟨v, hv⟩
    have hv_eq : v = (rk i).val := (congrArg Fin.val hi_eq).symm
    rw [hv_eq] at hval1 ⊢
    obtain ⟨hc_m, hv_m, hw_m⟩ := hy_out3 i
    rw [hc_m, hw_m]; rw [hv_m] at hval1
    have hk_pos : 0 < quadSortKey Φ P a i.val := by
      by_contra hnp; rw [ite_eq_right hnp] at hval1; omega
    have hvalid : isQuadValidCode P Φ.n a i.val := (quadSortKey_pos_iff Φ).mp hk_pos
    rw [quadSortKey_of_valid Φ hvalid]
    refine ⟨hvalid.1, ?_, by omega⟩
    intro j₁ j₂ hj
    have hpw := List.pairwise_iff_getElem.mp hvalid.2 j₁.val j₂.val
      (by simp) (by simp) (Fin.lt_def.mp hj)
    simp only [List.getElem_ofFn] at hpw
    exact Fin.lt_def.mpr hpw
  · obtain ⟨i, hi_eq⟩ := hrk_bij.2 ⟨v, hv⟩
    have hv_eq : v = (rk i).val := (congrArg Fin.val hi_eq).symm
    rw [hv_eq] at hval0 ⊢
    obtain ⟨_, hv_m, hw_m⟩ := hy_out3 i
    rw [hw_m]; rw [hv_m] at hval0
    have hk0 : ¬(0 < quadSortKey Φ P a i.val) := fun hp ↦ by rw [ite_eq_left hp] at hval0; omega
    omega
  · obtain ⟨i_u, hiu_eq⟩ := hrk_bij.2 ⟨u, lt_of_le_of_lt huv hv⟩
    obtain ⟨i_v, hiv_eq⟩ := hrk_bij.2 ⟨v, hv⟩
    have hu_eq : u = (rk i_u).val := (congrArg Fin.val hiu_eq).symm
    have hv_eq : v = (rk i_v).val := (congrArg Fin.val hiv_eq).symm
    have hrk_le : countingSortRank N_r (quadSortKey Φ P a) i_u ≤
        countingSortRank N_r (quadSortKey Φ P a) i_v :=
      Fin.le_def.mpr (by dsimp only [rk] at hu_eq hv_eq; omega)
    have hkf_le := hrk_anti i_u i_v hrk_le
    rw [hu_eq, hv_eq, (hy_out3 i_u).2.2, (hy_out3 i_v).2.2]
    omega
  · let c := padBaseCode P (fun j : Fin a ↦ (t j).val)
    have hc_lt_Nr : c < N_r := padBaseCode_lt_pow _ fun j ↦ lt_of_lt_of_le (t j).isLt hnP
    have hdec_c : decodeBaseVec P a c = fun j : Fin a ↦ (t j).val :=
      decodeBaseVec_padBaseCode _ fun j ↦ lt_of_lt_of_le (t j).isLt hnP
    have hvalid_c : isQuadValidCode P Φ.n a c := by
      refine ⟨fun j ↦ by rw [congrFun hdec_c j]; exact (t j).isLt, ?_⟩
      rw [List.pairwise_iff_getElem]
      intro j₁ j₂ hj₁ hj₂ hlt_j
      simp only [List.length_ofFn] at hj₁ hj₂
      simp only [List.getElem_ofFn, congrFun hdec_c]
      exact Fin.lt_def.mp (ht_strict (Fin.lt_def.mpr hlt_j))
    let i_c : Fin N_r := ⟨c, hc_lt_Nr⟩
    obtain ⟨hc_m, hv_m, hw_m⟩ := hy_out3 i_c
    have hkey_c : quadSortKey Φ P a c = 1 + quadNodeWeight Φ t := by
      rw [quadSortKey_of_valid Φ hvalid_c]
      congr 2; funext j; exact Fin.ext (congrFun hdec_c j)
    refine ⟨(rk i_c).val, (rk i_c).isLt, ?_, fun j ↦ ?_, ?_⟩
    · rw [hv_m]; dsimp only [i_c]; rw [hkey_c]; simp
    · rw [hc_m]; exact congrFun hdec_c j
    · rw [hw_m]; dsimp only [i_c]; rw [hkey_c]; omega

private lemma quadSort_addr_ne {oddStart lo hi base off a_m : ℕ}
    (hnot : ¬(oddStart + 2 * lo ≤ a_m ∧ a_m < oddStart + 2 * hi ∧ a_m % 2 = oddStart % 2))
    (hlo : lo ≤ base) (hhi : base + off < hi) :
    a_m ≠ oddStart + 2 * (base + off) :=
  fun e ↦ hnot ⟨by omega, by omega, by omega⟩

private lemma quadSort_time_le (a N_r B_max T_step : ℕ) :
    (a + 2) + (1 + (1 + (1 + (1 + ((N_r * T_step + 2) +
      (1 + (1 + (1 + (((B_max + 1) * 17 + 2) + (1 + (N_r * 34 + 2))))))))))) ≤
    (T_step + 35) * (N_r + 1) + 20 * (B_max + 2) + a + 20 := by
  have h1 : N_r * T_step + N_r * 34 = (T_step + 34) * N_r := by ring
  have h2 : (T_step + 35) * (N_r + 1) = (T_step + 34) * N_r + N_r + T_step + 35 := by ring
  omega

/-- Execution certificate for `quadBucketSortCode`: runs in `O(P^a + B_max)` instructions and
populates `(outCode, outVal, outNW)` satisfying `QuadSortedPart Φ P a`. -/
theorem exec_quadBucketSortCode {F : ConstraintFamily} {k a w P : ℕ}
    (har : familyMaxArity F ≤ 2) (ha1 : 1 ≤ a) (hak : a ≤ k) (hP : 0 < P)
    (Φ : CSPInstance F)
    (oddStart slCode slVal slNW slRaw slCnt slPos totSlots : ℕ)
    (hdisj : 2 * (Φ.n + 1) ^ 2 ≤ slCode ∧
      slCode + P ^ a ≤ slVal ∧ slVal + P ^ a ≤ slNW ∧ slNW + P ^ a ≤ slRaw ∧
      slRaw + P ^ a ≤ slCnt ∧
      slCnt + (2 * quadNodeShift Φ.constraints.length a + 2) ≤ slPos ∧
      slPos + (2 * quadNodeShift Φ.constraints.length a + 2) ≤ totSlots)
    (x : Data (quadBankSize F k))
    (hr_n : x.regs (qR 4) = Φ.n)
    (hr_m : x.regs (qR 5) = Φ.constraints.length)
    (hr_os : x.regs (qR 6) = oddStart)
    (hr_p : x.regs (qR 11) = P)
    (hr_1 : x.regs (qR 24) = 1)
    (hr_0 : x.regs (qR 25) = 0)
    (hr_sc : x.regs (qR 35) = slCode)
    (hr_sv : x.regs (qR 36) = slVal)
    (hr_sw : x.regs (qR 37) = slNW)
    (hr_sr : x.regs (qR 38) = slRaw)
    (hr_sct : x.regs (qR 39) = slCnt)
    (hr_sp : x.regs (qR 40) = slPos)
    (hmem_pos : ∀ addr < (Φ.n + 1) ^ 2,
      x.mem (oddStart + 2 * addr) = brutePosCell 2 Φ.constraints addr)
    (hmem_neg : ∀ addr < (Φ.n + 1) ^ 2,
      x.mem (oddStart + 2 * ((Φ.n + 1) ^ 2 + addr)) = bruteNegCell 2 Φ.constraints addr)
    (hcnt_zero : ∀ b ≤ 2 * quadNodeShift Φ.constraints.length a + 1,
      x.mem (oddStart + 2 * (slCnt + b)) = 0)
    (hfit : Fits w (oddStart + 2 * totSlots + 4 * (Φ.n + 1) ^ 2 +
      2 * quadNodeShift Φ.constraints.length a + P ^ a + (a + a * a) * 32 + 30)) :
    let R := quadBankSize F k
    let N_r := P ^ a
    let B_max := 2 * quadNodeShift Φ.constraints.length a + 1
    let T_step := 12 * (a + a * a) + 5 * a + 50
    ∃ y : Data R,
      ExecWithin w (quadBucketSortCode F k a ha1 hak) x y
        ((T_step + 35) * (N_r + 1) + 20 * (B_max + 2) + a + 20) ∧
      QuadSortedPart Φ P a
        (fun v ↦ y.mem (oddStart + 2 * (slCode + v)))
        (fun v ↦ y.mem (oddStart + 2 * (slVal + v)))
        (fun v ↦ y.mem (oddStart + 2 * (slNW + v))) ∧
      (∀ a_m, ¬(oddStart + 2 * slCode ≤ a_m ∧ a_m < oddStart + 2 * (slPos + (B_max + 1)) ∧
          a_m % 2 = oddStart % 2) → y.mem a_m = x.mem a_m) ∧
      ∀ reg : Fin R, reg.val < 26 → y.regs reg = x.regs reg := by
  intro R N_r B_max T_step
  have hb_fits : ∀ v ≤ oddStart + 2 * totSlots + 4 * (Φ.n + 1) ^ 2 +
      2 * quadNodeShift Φ.constraints.length a + N_r + (a + a * a) * 32 + 30, Fits w v :=
    fun _ hv ↦ hfit.of_le hv
  let rM : Fin R := (qR 5)
  let rP : Fin R := (qR 11)
  let rOne : Fin R := (qR 24)
  let rIdx : Fin R := (qR 26)
  let rAcc : Fin R := (qR 28)
  let rLim : Fin R := (qR 29)
  let rNr : Fin R := (qR 41)
  let rBMax : Fin R := (qR 42)
  obtain ⟨u1, eu1, hu1_mem, hu1_nr, hu1_f⟩ :=
    exec_powRegCode (w := w) rNr rP a x (finR_ne)
      (hb_fits 1 (by omega)) (hb_fits _ (by rw [hr_p]; omega))
  rw [hr_p] at hu1_nr
  let u2 := u1.set rBMax ((a + a * a) * 32)
  let u3 := u2.set rBMax (2 * quadNodeShift Φ.constraints.length a)
  let u4 := u3.set rBMax B_max
  let u5 := u4.set rIdx 0
  have eu2 : ExecWithin (B := .standard) w (.op (.const rBMax ((a + a * a) * 32))) u1 u2 1 :=
    ExecWithin.const (hb_fits _ (by omega))
  have eu3 : ExecWithin w (.op (.bin .mul rBMax rBMax rM)) u2 u3 1 := by
    have hev : BinOp.mul.eval (u2.regs rBMax) (u2.regs rM) =
        2 * quadNodeShift Φ.constraints.length a := by
      simp only [u2, Data.set_regs, Function.update_self,
        Function.update_of_ne (finR_ne : rM ≠ rBMax), BinOp.eval]
      rw [hu1_f rM (finR_ne), hr_m]
      rw [quadNodeShift_eq]; ring
    exact exec_bin_q _ _ _ _ _ _ hev (hb_fits _ (by omega))
  have eu4 : ExecWithin w (.op (.bin .add rBMax rBMax rOne)) u3 u4 1 := by
    have hev : BinOp.add.eval (u3.regs rBMax) (u3.regs rOne) = B_max := by
      simp only [u3, u2, Data.set_regs, Function.update_self,
        Function.update_of_ne (finR_ne : rOne ≠ rBMax), BinOp.eval]
      rw [hu1_f rOne (finR_ne), hr_1]
    exact exec_bin_q _ _ _ _ _ _ hev (hb_fits _ (by dsimp only [B_max]; omega))
  have eu5 : ExecWithin (B := .standard) w (.op (.const rIdx 0)) u4 u5 1 :=
    ExecWithin.const (fits_zero w)
  have hu5_mem : u5.mem = x.mem := by simp [u5, u4, u3, u2, hu1_mem]
  have hu5_keep : ∀ reg : Fin R, reg.val < 26 ∨ reg.val ∈ ({35, 36, 37, 38, 39, 40} : Finset ℕ) →
      u5.regs reg = x.regs reg := fun reg hrg ↦ by
    have h26 : reg ≠ rIdx := by
      intro e; subst e; rcases hrg with h | h <;> [dsimp [rIdx] at h; skip] <;>
        [omega; simp [rIdx] at h]
    have h42 : reg ≠ rBMax := by
      intro e; subst e; rcases hrg with h | h <;> [dsimp [rBMax] at h; skip] <;>
        [omega; simp [rBMax] at h]
    have h41 : reg ≠ rNr := by
      intro e; subst e; rcases hrg with h | h <;> [dsimp [rNr] at h; skip] <;>
        [omega; simp [rNr] at h]
    simp [u5, u4, u3, u2, Function.update_of_ne h26, Function.update_of_ne h42, hu1_f reg h41]
  let keyFn (i : ℕ) := quadSortKey Φ P a i
  have hkey_le_B : ∀ i, keyFn i ≤ B_max := fun i ↦ by
    dsimp only [keyFn, B_max]
    by_cases hv : isQuadValidCode P Φ.n a i
    · rw [quadSortKey_of_valid Φ hv]
      have := (quadNodeWeight_bounds_and_eq har Φ (fun j : Fin a ↦ ⟨decodeBaseVec P a i j,
        hv.1 j⟩)).1
      omega
    · rw [quadSortKey_of_invalid Φ hv]; exact Nat.zero_le _
  let InvA (s : Data R) : Prop :=
    (let c := s.regs (qR 26)
     c ≤ N_r ∧
     s.regs (qR 4) = Φ.n ∧
       s.regs (qR 5) = Φ.constraints.length ∧
     s.regs (qR 6) = oddStart ∧
       s.regs (qR 11) = P ∧
     s.regs (qR 24) = 1 ∧ s.regs (qR 38) = slRaw ∧
     s.regs (qR 39) = slCnt ∧
       s.regs (qR 41) = N_r ∧
     (∀ i < c, s.mem (oddStart + 2 * (slRaw + i)) = keyFn i) ∧
     (∀ b ≤ B_max, s.mem (oddStart + 2 * (slCnt + b)) =
       ((List.range c).filter (fun i ↦ decide (keyFn i = b))).length) ∧
     (∀ a_m, (∀ i < N_r, a_m ≠ oddStart + 2 * (slRaw + i)) →
       (∀ b ≤ B_max, a_m ≠ oddStart + 2 * (slCnt + b)) → s.mem a_m = x.mem a_m) ∧
     ∀ reg : Fin R, reg.val < 26 → s.regs reg = s.regs reg) ∧
    ∀ reg : Fin R, reg.val < 26 ∨ reg.val ∈ ({35, 36, 37, 38, 39, 40, 41, 42} : Finset ℕ) →
      s.regs reg = u5.regs reg
  have hu5_idx0 : u5.regs rIdx = 0 := by simp [u5]
  have hInvA_init : InvA u5 :=
    ⟨⟨by rw [hu5_idx0]; exact Nat.zero_le _,
      (hu5_keep (qR 4) (Or.inl qd)).trans hr_n,
      (hu5_keep (qR 5) (Or.inl qd)).trans hr_m,
      (hu5_keep (qR 6) (Or.inl qd)).trans hr_os,
      (hu5_keep (qR 11) (Or.inl qd)).trans hr_p,
      (hu5_keep (qR 24) (Or.inl qd)).trans hr_1,
      (hu5_keep (qR 38) (Or.inr qd)).trans hr_sr,
      (hu5_keep (qR 39) (Or.inr qd)).trans hr_sct,
      by change u5.regs rNr =
        N_r; simp [u5, u4, u3, u2, Function.update_of_ne (finR_ne : rNr ≠ rIdx),
        Function.update_of_ne (finR_ne : rNr ≠ rBMax), hu1_nr, N_r],
      fun _ hi ↦ by rw [hu5_idx0] at hi; exact absurd hi (Nat.not_lt_zero _),
      fun b hb ↦ by rw [hu5_mem, hcnt_zero b hb, hu5_idx0]; rfl,
      fun _ _ _ ↦ by rw [hu5_mem],
      fun _ _ ↦ rfl⟩,
     fun _ _ ↦ rfl⟩
  obtain ⟨pA, epA, hpA_inv, hpA_ge⟩ :=
    alg_loop_count1 InvA (fun s hs ↦ hs.1.2.2.2.2.2.2.2.2.1)
      (fun s ⟨hs1, hs2⟩ hlt ↦ by
        obtain ⟨t, et, ht1, ht2, ht3⟩ :=
          exec_quadSortPassAStep har ha1 hak hP Φ oddStart slRaw slCnt totSlots
            ⟨by omega, by omega, by omega⟩ x.mem hmem_pos hmem_neg hfit s u5 hs1 hs2 hlt
        exact ⟨t, et, ⟨ht1, ht2⟩, ht3⟩)
      hInvA_init.1.1 hInvA_init
  have hpA_c : pA.regs rIdx = N_r :=
    le_antisymm hpA_inv.1.1 (by rwa [hpA_inv.1.2.2.2.2.2.2.2.2.1] at hpA_ge)
  obtain ⟨⟨_, _, _, hpA_os, _, hpA_1, hpA_sr, hpA_sct, hpA_nr, hpA_raw, hpA_cnt, hpA_out, _⟩,
    hpA_ref⟩ := hpA_inv
  rw [hpA_c] at hpA_raw hpA_cnt
  let b1 := pA.set rIdx 0
  let b2 := b1.set rAcc 0
  let b3 := b2.set rLim (B_max + 1)
  have eb1 : ExecWithin (B := .standard) w (.op (.const rIdx 0)) pA b1 1 :=
    ExecWithin.const (fits_zero w)
  have eb2 : ExecWithin (B := .standard) w (.op (.const rAcc 0)) b1 b2 1 :=
    ExecWithin.const (fits_zero w)
  have hpA_bm : pA.regs rBMax = B_max := by
    rw [hpA_ref rBMax (Or.inr qd)]
    simp [u5, u4, Function.update_of_ne (finR_ne : rBMax ≠ rIdx)]
  have hpA_1r : pA.regs rOne = 1 := hpA_1
  have eb3 : ExecWithin w (.op (.bin .add rLim rBMax rOne)) b2 b3 1 := by
    have hev : BinOp.add.eval (b2.regs rBMax) (b2.regs rOne) = B_max + 1 := by
      simp [b2, b1, Function.update_of_ne (finR_ne : rBMax ≠ rAcc),
        Function.update_of_ne (finR_ne : rBMax ≠ rIdx),
        Function.update_of_ne (finR_ne : rOne ≠ rAcc),
        Function.update_of_ne (finR_ne : rOne ≠ rIdx), hpA_bm, hpA_1r, BinOp.eval]
    exact exec_bin_q _ _ _ _ _ _ hev (hb_fits _ (by dsimp only [B_max]; omega))
  have hb3_mem : b3.mem = pA.mem := rfl
  have hb3_ref : ∀ reg : Fin R, reg.val < 26 ∨ reg.val ∈ ({35, 36, 37, 38, 39, 40, 41, 42} :
      Finset ℕ) → b3.regs reg = u5.regs reg := fun reg hrg ↦ by
    have h29 : reg ≠ rLim := by
      intro e; subst e; rcases hrg with h | h <;> [dsimp [rLim] at h; skip] <;>
        [omega; simp [rLim] at h]
    have h28 : reg ≠ rAcc := by
      intro e; subst e; rcases hrg with h | h <;> [dsimp [rAcc] at h; skip] <;>
        [omega; simp [rAcc] at h]
    have h26 : reg ≠ rIdx := by
      intro e; subst e; rcases hrg with h | h <;> [dsimp [rIdx] at h; skip] <;>
        [omega; simp [rIdx] at h]
    simp [b3, b2, b1, Function.update_of_ne h29, Function.update_of_ne h28,
      Function.update_of_ne h26, hpA_ref reg hrg]
  let gtCnt (b : ℕ) : ℕ := ((List.range N_r).filter (fun i ↦ decide (b < keyFn i))).length
  let InvB (s : Data R) : Prop :=
    (let idx := s.regs (qR 26)
     idx ≤ B_max + 1 ∧
     s.regs (qR 6) = oddStart ∧
       s.regs (qR 24) = 1 ∧
     s.regs (qR 29) = B_max + 1 ∧
       s.regs (qR 39) = slCnt ∧
     s.regs (qR 40) = slPos ∧
       s.regs (qR 42) = B_max ∧
     s.regs (qR 28) =
       ((List.range N_r).filter (fun i ↦ decide (B_max + 1 - idx ≤ keyFn i))).length ∧
     (∀ b ≤ B_max, B_max + 1 - idx ≤ b → s.mem (oddStart + 2 * (slPos + b)) = gtCnt b) ∧
     ∀ a_m, (∀ b ≤ B_max, a_m ≠ oddStart + 2 * (slPos + b)) → s.mem a_m = pA.mem a_m) ∧
    ∀ reg : Fin R, reg.val < 26 ∨ reg.val ∈ ({35, 36, 37, 38, 39, 40, 41, 42} : Finset ℕ) →
      s.regs reg = u5.regs reg
  have hb3_idx0 : b3.regs rIdx = 0 := by
    simp [b3, b2, b1, Function.update_of_ne (finR_ne : rIdx ≠ rLim),
      Function.update_of_ne (finR_ne : rIdx ≠ rAcc)]
  have hInvB_init : InvB b3 := by
    have hfilt_empty : ((List.range N_r).filter (fun i ↦ decide (B_max + 1 ≤ keyFn i))) = [] :=
      List.filter_eq_nil_iff.mpr fun i _ ↦ by
        have := hkey_le_B i; simp; omega
    exact ⟨⟨by rw [hb3_idx0]; exact Nat.zero_le _,
      (hb3_ref (qR 6) (Or.inl qd)).trans
        ((hu5_keep (qR 6) (Or.inl qd)).trans hr_os),
      (hb3_ref (qR 24) (Or.inl qd)).trans
        ((hu5_keep (qR 24) (Or.inl qd)).trans hr_1),
      by change b3.regs rLim = _; simp [b3],
      (hb3_ref (qR 39) (Or.inr qd)).trans
        ((hu5_keep (qR 39) (Or.inr qd)).trans hr_sct),
      (hb3_ref (qR 40) (Or.inr qd)).trans
        ((hu5_keep (qR 40) (Or.inr qd)).trans hr_sp),
      (hb3_ref (qR 42) (Or.inr qd)).trans
        (by change u5.regs rBMax =
          _; simp [u5, u4, Function.update_of_ne (finR_ne : rBMax ≠ rIdx)]),
      by
        change b3.regs rAcc =
          ((List.range N_r).filter (fun i ↦ decide (B_max + 1 - b3.regs rIdx ≤ keyFn i))).length
        simp only [b3, b2, Data.set_regs, Function.update_of_ne (finR_ne : rAcc ≠ rLim),
          Function.update_self, hb3_idx0, Nat.sub_zero, hfilt_empty, List.length_nil],
      fun b hb hge ↦ by rw [hb3_idx0] at hge; omega,
      fun _ _ ↦ rfl⟩,
     hb3_ref⟩
  obtain ⟨pB, epB, hpB_inv, hpB_ge⟩ :=
    alg_loop_count1 InvB (fun s hs ↦ hs.1.2.2.2.1)
      (fun s ⟨hs1, hs2⟩ hlt ↦ by
        obtain ⟨t, et, ht1, ht2, ht3⟩ :=
          exec_quadSortPassBStep (F := F) (k := k) (w := w) keyFn (fun i _ ↦ hkey_le_B i)
            oddStart slCnt slPos totSlots ⟨by dsimp [B_max]; omega, by dsimp [B_max]; omega⟩
            pA.mem hpA_cnt (hb_fits _ (by omega)) s u5 hs1 hs2 hlt
        exact ⟨t, et, ⟨ht1, ht2⟩, ht3⟩)
      hInvB_init.1.1 hInvB_init
  have hpB_idx : pB.regs rIdx = B_max + 1 :=
    le_antisymm hpB_inv.1.1 (by rwa [hpB_inv.1.2.2.2.1] at hpB_ge)
  obtain ⟨⟨_, hpB_os, hpB_1, _, _, hpB_sp, _, _, hpB_pos, hpB_out⟩, hpB_ref⟩ := hpB_inv
  rw [hpB_idx, Nat.sub_self] at hpB_pos
  let c0 := pB.set rIdx 0
  have ec0 : ExecWithin (B := .standard) w (.op (.const rIdx 0)) pB c0 1 :=
    ExecWithin.const (fits_zero w)
  have hc0_idx0 : c0.regs rIdx = 0 := by simp [c0]
  have hc0_ref : ∀ reg : Fin R, reg.val < 26 ∨ reg.val ∈ ({35, 36, 37, 38, 39, 40, 41, 42} :
      Finset ℕ) → c0.regs reg = u5.regs reg := fun reg hrg ↦ by
    have h26 : reg ≠ rIdx := by
      intro e; subst e; rcases hrg with h | h <;> [dsimp [rIdx] at h; skip] <;>
        [omega; simp [rIdx] at h]
    simp [c0, Function.update_of_ne h26, hpB_ref reg hrg]
  let rk (i : Fin N_r) : Fin N_r := countingSortRank N_r keyFn i
  let InvC (s : Data R) : Prop :=
    (let c := s.regs (qR 26)
     c ≤ N_r ∧
     s.regs (qR 6) = oddStart ∧
       s.regs (qR 24) = 1 ∧
     s.regs (qR 25) = 0 ∧
       s.regs (qR 35) = slCode ∧
     s.regs (qR 36) = slVal ∧
       s.regs (qR 37) = slNW ∧
     s.regs (qR 38) = slRaw ∧
       s.regs (qR 40) = slPos ∧
     s.regs (qR 41) = N_r ∧
     (∀ b ≤ B_max, s.mem (oddStart + 2 * (slPos + b)) =
       gtCnt b + ((List.range c).filter (fun i ↦ decide (keyFn i = b))).length) ∧
     (∀ (i : Fin N_r), i.val < c →
       s.mem (oddStart + 2 * (slCode + (rk i).val)) = i.val ∧
       s.mem (oddStart + 2 * (slVal + (rk i).val)) = (if 0 < keyFn i.val then 1 else 0) ∧
       s.mem (oddStart + 2 * (slNW + (rk i).val)) = keyFn i.val - 1) ∧
     ∀ a_m, (∀ v < N_r, a_m ≠ oddStart + 2 * (slCode + v)) →
       (∀ v < N_r, a_m ≠ oddStart + 2 * (slVal + v)) →
       (∀ v < N_r, a_m ≠ oddStart + 2 * (slNW + v)) →
       (∀ b ≤ B_max, a_m ≠ oddStart + 2 * (slPos + b)) → s.mem a_m = pB.mem a_m) ∧
    ∀ reg : Fin R, reg.val < 26 ∨ reg.val ∈ ({35, 36, 37, 38, 39, 40, 41, 42} : Finset ℕ) →
      s.regs reg = u5.regs reg
  have hInvC_init : InvC c0 :=
    ⟨⟨by rw [hc0_idx0]; exact Nat.zero_le _,
      (hc0_ref (qR 6) (Or.inl qd)).trans
        ((hu5_keep (qR 6) (Or.inl qd)).trans hr_os),
      (hc0_ref (qR 24) (Or.inl qd)).trans
        ((hu5_keep (qR 24) (Or.inl qd)).trans hr_1),
      (hc0_ref (qR 25) (Or.inl qd)).trans
        ((hu5_keep (qR 25) (Or.inl qd)).trans hr_0),
      (hc0_ref (qR 35) (Or.inr qd)).trans
        ((hu5_keep (qR 35) (Or.inr qd)).trans hr_sc),
      (hc0_ref (qR 36) (Or.inr qd)).trans
        ((hu5_keep (qR 36) (Or.inr qd)).trans hr_sv),
      (hc0_ref (qR 37) (Or.inr qd)).trans
        ((hu5_keep (qR 37) (Or.inr qd)).trans hr_sw),
      (hc0_ref (qR 38) (Or.inr qd)).trans
        ((hu5_keep (qR 38) (Or.inr qd)).trans hr_sr),
      (hc0_ref (qR 40) (Or.inr qd)).trans
        ((hu5_keep (qR 40) (Or.inr qd)).trans hr_sp),
      (hc0_ref (qR 41) (Or.inr qd)).trans
        (by change u5.regs rNr = N_r
            simp [u5, u4, u3, u2, Function.update_of_ne (finR_ne : rNr ≠ rIdx),
              Function.update_of_ne (finR_ne : rNr ≠ rBMax), hu1_nr, N_r]),
      fun b hb ↦ by rw [hc0_idx0]; simp [c0, hpB_pos b hb (Nat.zero_le b)],
      fun _ hi ↦ by rw [hc0_idx0] at hi; exact absurd hi (Nat.not_lt_zero _),
      fun _ _ _ _ _ ↦ rfl⟩,
     hc0_ref⟩
  have href_raw_pB : ∀ i < N_r, pB.mem (oddStart + 2 * (slRaw + i)) = keyFn i := fun i hi ↦ by
    rw [hpB_out _ (by dsimp [B_max]; omega), hpA_raw i hi]
  obtain ⟨y, epC, hy_inv, hy_ge⟩ :=
    alg_loop_count1 InvC (fun s hs ↦ hs.1.2.2.2.2.2.2.2.2.2.1)
      (fun s ⟨hs1, hs2⟩ hlt ↦ by
        obtain ⟨t, et, ht1, ht2, ht3⟩ :=
          exec_quadSortPassCStep (F := F) (k := k) (w := w) keyFn (fun i _ ↦ hkey_le_B i)
            oddStart slCode slVal slNW slRaw slPos totSlots
            ⟨by omega, by omega, by omega, by omega, by dsimp [B_max]; omega⟩
            pB.mem href_raw_pB (hb_fits _ (by omega)) s u5 hs1 hs2 hlt
        exact ⟨t, et, ⟨ht1, ht2⟩, ht3⟩)
      hInvC_init.1.1 hInvC_init
  have hy_c : y.regs (qR 26) = N_r :=
    le_antisymm hy_inv.1.1 (by rwa [hy_inv.1.2.2.2.2.2.2.2.2.2.1] at hy_ge)
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, hy_out3, hy_other⟩, hy_ref⟩ := hy_inv
  have eAll := eu1.seq (eu2.seq (eu3.seq (eu4.seq (eu5.seq (epA.seq (eb1.seq (eb2.seq
    (eb3.seq (epB.seq (ec0.seq epC))))))))))
  have htime_tot : (a + 2) + (1 + (1 + (1 + (1 + (((N_r - u5.regs (qR 26)) * T_step + 2) +
      (1 + (1 + (1 + (((B_max + 1 - b3.regs (qR 26)) * 17 + 2) +
        (1 + ((N_r - c0.regs (qR 26)) * 34 + 2))))))))))) ≤
      (T_step + 35) * (N_r + 1) + 20 * (B_max + 2) + a + 20 := by
    have hu5_0 : u5.regs (qR 26) = 0 := hu5_idx0
    have hb3_0 : b3.regs (qR 26) = 0 := hb3_idx0
    have hc0_0 : c0.regs (qR 26) = 0 := hc0_idx0
    rw [hu5_0, hb3_0, hc0_0, Nat.sub_zero, Nat.sub_zero]
    exact quadSort_time_le a N_r B_max T_step
  clear eu1 eu2 eu3 eu4 eu5 epA eb1 eb2 eb3 epB ec0 epC
  have hsorted : QuadSortedPart Φ P a
      (fun v ↦ y.mem (oddStart + 2 * (slCode + v)))
      (fun v ↦ y.mem (oddStart + 2 * (slVal + v)))
      (fun v ↦ y.mem (oddStart + 2 * (slNW + v))) :=
    quadSortedPart_of_countingSort Φ hkey_le_B (fun i ↦ hy_out3 i (hy_c.symm ▸ i.isLt))
  refine ⟨y, eAll.mono htime_tot, hsorted, fun a_m hnot_range ↦ ?_, fun reg hlt26 ↦ ?_⟩
  · have hnc : ∀ v < N_r, a_m ≠ oddStart + 2 * (slCode + v) := fun v hv ↦
      quadSort_addr_ne hnot_range le_rfl (by omega)
    have hnv : ∀ v < N_r, a_m ≠ oddStart + 2 * (slVal + v) := fun v hv ↦
      quadSort_addr_ne hnot_range (by omega) (by omega)
    have hnw : ∀ v < N_r, a_m ≠ oddStart + 2 * (slNW + v) := fun v hv ↦
      quadSort_addr_ne hnot_range (by omega) (by omega)
    have hnp : ∀ b ≤ B_max, a_m ≠ oddStart + 2 * (slPos + b) := fun b hb ↦
      quadSort_addr_ne hnot_range (by omega) (by dsimp only [B_max] at hb ⊢; omega)
    have hnr : ∀ i < N_r, a_m ≠ oddStart + 2 * (slRaw + i) := fun i hi ↦
      quadSort_addr_ne hnot_range (by omega) (by omega)
    have hnct : ∀ b ≤ B_max, a_m ≠ oddStart + 2 * (slCnt + b) := fun b hb ↦
      quadSort_addr_ne hnot_range (by omega) (by dsimp only [B_max] at hb ⊢; omega)
    rw [hy_other a_m hnc hnv hnw hnp, hpB_out a_m hnp, hpA_out a_m hnr hnct]
  · exact (hy_ref reg (Or.inl hlt26)).trans (hu5_keep reg (Or.inl hlt26))

end Papers.arxiv_2505_17314

end
