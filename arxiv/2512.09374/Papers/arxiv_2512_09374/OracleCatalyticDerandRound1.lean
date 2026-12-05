module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.OracleCatalyticDerandRound1Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Round 1 Trace for Two-Round Catalytic Derandomization

Proves the complete Round 1 trace theorem `derandRound1_trace` covering all three Round 1 entry
modes:
* Nice-input bypass (`md = 3`, `0` queries, tape untouched, preserves `ans`).
* Hard-truth-table derandomization (`md = 1`, `1` `qHard` query on `T_{kComp}` followed by
  reverse-order restoration of blocks `kComp - 1 .. 0`).
* Full compressed `PSPACE` mode (`md = 0`, `uIn = [b]`, reverse-order restoration of all `N`
  Case-A / Case-B compressed blocks over arbitrary `N`-bit Stage-1 scratch `trail'`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity

section Round1Trace

private noncomputable abbrev drR1BlockTape (S : DerandOracleSpec) (pN pCat : Polynomial ℕ)
    (x τ₀ : List Bool) (bms : ℕ → DrBlockMode) (k : ℕ) (trail : List Bool) : List Bool :=
  drCompPref (drBaseOff S.e pN pCat x.length) S.e x.length τ₀ bms k ++
    drRawSuf (drBaseOff S.e pN pCat x.length) (pN.eval x.length) (drL S.e x.length) τ₀ k ++ trail

private noncomputable abbrev drR1StepFn (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x uIn τIn : List Bool) (off : ℕ) : List Bool × List Bool → ℕ → List Bool × List Bool :=
  fun st r =>
    (derandRound1 S.e pN pCat cW).toStrong.ansStep.apply x (off + r)
      (drR1Ans S pN pCat cW x uIn τIn (off + r)) st.1 st.2

/-- Case B (`bms i = .caseB C`) sub-lemma of `drR1_restore_block`. -/
private theorem drR1_restore_block_caseB (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x uIn τ₀ trail0 trailCur : List Bool) (bms : ℕ → DrBlockMode)
    {md kComp ans s : ℕ} {C : List Bool}
    (hcat : drBaseOff S.e pN pCat x.length + pN.eval x.length * drL S.e x.length = τ₀.length)
    (huIn : uIn.length ≤ 16 * cW * (Nat.size x.length + 1))
    (hmdE : drR1EntryMode cW x.length uIn = md)
    (hkCE : drR1EntryKComp pN cW x.length uIn = kComp)
    (hkN : kComp ≤ pN.eval x.length) (hs : s < kComp)
    (hbms : ∀ t < kComp, IsDrCompressed S.e x.length
      (drBlkT (drBaseOff S.e pN pCat x.length) S.e x.length τ₀ t)
      (drBlkW (drBaseOff S.e pN pCat x.length) S.e x.length τ₀ t) (bms t))
    (hbm_eq : bms (kComp - 1 - s) = .caseB C)
    (htr0 : trail0.length = kComp)
    (htrCur : trailCur.length = kComp - s)
    (hidxB : 1 + pN.eval x.length * drStride1 S.e x.length < 2 ^ drWBits cW x.length)
    (hregB : drWMax S.e x.length + drM S.e x.length + pN.eval x.length + 16 <
      2 ^ drWBits cW x.length)
    (hmdB : md < 2 ^ drWBits cW x.length) (hansB : ans < 2 ^ drWBits cW x.length) :
    let τIn := drR1BlockTape S pN pCat x τ₀ bms kComp trail0
    let τCur := drR1BlockTape S pN pCat x τ₀ bms (kComp - 1 - s + 1) trailCur
    let u0 := drPack8 (drWBits cW x.length) md kComp ans 0 0 0 0 0
    let stepFn := drR1StepFn S pN pCat cW x uIn τIn
      ((if md = 1 then 1 else 0) + s * drStride1 S.e x.length)
    (∀ r ≤ drStride1 S.e x.length,
      ((List.range r).foldl stepFn (u0, τCur)).1.length ≤ 16 * cW * (Nat.size x.length + 1)) ∧
    (List.range (drStride1 S.e x.length)).foldl stepFn (u0, τCur) =
      (u0, drR1BlockTape S pN pCat x τ₀ bms (kComp - 1 - s) (trailCur.drop 1)) := by
  classical
  intro τIn τCur u0 stepFn
  let n := x.length
  let w := drWBits cW n
  let base := drBaseOff S.e pN pCat n
  let N := pN.eval n
  let s1 := drStride1 S.e n
  let pref := if md = 1 then 1 else 0
  let i := kComp - 1 - s
  let m := drM S.e n
  let wMax := drWMax S.e n
  let hLen := drHLen S.e n
  let B := drBW S.e n
  let LT := drLT S.e n
  let LW := drLW S.e n
  let L := drL S.e n
  let L' := drL' S.e n
  have hτCur_eq : τCur = drCompPref base S.e n τ₀ bms (i + 1) ++
      drRawSuf base N (drL S.e n) τ₀ (i + 1) ++ trailCur := rfl
  have hτIn_def : τIn = drCompPref base S.e n τ₀ bms kComp ++
      drRawSuf base N (drL S.e n) τ₀ kComp ++ trail0 := rfl
  have hcat' : base + N * L = τ₀.length := hcat
  have hkN' : kComp ≤ N := hkN
  have hidxB' : 1 + N * s1 < 2 ^ w := hidxB
  have hregB' : wMax + m + N + 16 < 2 ^ w := hregB
  have hw0 : 0 < 2 ^ w := Nat.two_pow_pos w
  have h1B : 1 < 2 ^ w := by omega
  have hkB : kComp < 2 ^ w := by omega
  have hm_pos : 1 ≤ m := drM_pos S.e n
  have hL'_eq : L' + 1 = L := drL'_add_one S.e n
  have hs1_eq : s1 = 2 * (wMax + 1) + (m + 2) + 2 := rfl
  have hs1_pos : 0 < s1 := by omega
  have hi_lt : i < kComp := by omega
  have htkU : uIn.take (16 * cW * (Nat.size n + 1)) = uIn := List.take_of_length_le huIn
  have hT_len : (drBlkT base S.e n τ₀ i).length = LT :=
    length_drBlkT (base := base) (e := S.e) (n := n) (τ₀ := τ₀) i
      (by have : (i + 1) * drL S.e n ≤ N * drL S.e n := Nat.mul_le_mul_right _ (by omega)
          have hcatL : base + N * drL S.e n = τ₀.length := hcat'; omega)
  have hW_len : (drBlkW base S.e n τ₀ i).length = LW :=
    length_drBlkW (base := base) (e := S.e) (n := n) (τ₀ := τ₀) i
      (by have : (i + 1) * drL S.e n ≤ N * drL S.e n := Nat.mul_le_mul_right _ (by omega)
          have hcatL : base + N * drL S.e n = τ₀.length := hcat'; omega)
  have hblk_len : (drBlk base L τ₀ i).length = L :=
    length_drBlk (base := base) (L := L) (τ₀ := τ₀) i
      (by have : (i + 1) * L ≤ N * L := Nat.mul_le_mul_right _ (by omega); omega)
  have hpLen_i : (drCompPref base S.e n τ₀ bms i).length = base + i * L' :=
    length_drCompPref (base := base) (e := S.e) (n := n) (τ₀ := τ₀) i
      (by have : i * drL S.e n ≤ N * drL S.e n := Nat.mul_le_mul_right _ (by omega)
          have hcatL : base + N * drL S.e n = τ₀.length := hcat'; omega)
      (fun t ht => hbms t (by omega))
  have hsufLen_i1 : (drRawSuf base N (drL S.e n) τ₀ (i + 1)).length = (N - 1 - i) * L := by
    rw [length_drRawSuf (base := base) (N := N) (L := drL S.e n) (τ₀ := τ₀) (k := i + 1)
      (by have : base + N * drL S.e n = τ₀.length := hcat'; omega) (by omega)]
    exact congrArg (· * L) (by omega)
  have hτCur_len : τCur.length = τ₀.length := by
    have hp1 := length_drCompPref (base := base) (e := S.e) (n := n) (τ₀ := τ₀) (bms := bms) (i + 1)
      (by have : (i + 1) * drL S.e n ≤ N * drL S.e n := Nat.mul_le_mul_right _ (by omega)
          have hcatL : base + N * drL S.e n = τ₀.length := hcat'; omega)
      (fun t ht => hbms t (by omega))
    rw [hτCur_eq]; simp only [List.length_append, hp1, hsufLen_i1, htrCur]
    have htr_eq : kComp - s = i + 1 := by omega
    rw [htr_eq]
    have h1 : (i + 1) * L' + (i + 1) = (i + 1) * L := by
      calc (i + 1) * L' + (i + 1) = (i + 1) * (L' + 1) := by ring
        _ = (i + 1) * L := by rw [hL'_eq]
    have h2 : (i + 1) * L + (N - 1 - i) * L = N * L := by
      rw [← Nat.add_mul]; exact congrArg (· * L) (by omega)
    have hL'd : (i + 1) * drL' S.e n = (i + 1) * L' := rfl
    omega
  have hdiv_r : ∀ r < s1, (pref + s * s1 + r - pref) / s1 = s := fun r hr => by
    rw [show pref + s * s1 + r - pref = s * s1 + r by omega,
      Nat.mul_comm s, Nat.mul_add_div hs1_pos, Nat.div_eq_of_lt hr, add_zero]
  have hmod_r : ∀ r < s1, (pref + s * s1 + r - pref) % s1 = r := fun r hr => by
    rw [show pref + s * s1 + r - pref = s * s1 + r by omega,
      Nat.mul_comm s, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hidx_lt : ∀ r < s1, pref + s * s1 + r < 2 ^ w := fun r hr => by
    have h1 : (s + 1) * s1 ≤ kComp * s1 := Nat.mul_le_mul_right _ hs
    have h2 : kComp * s1 ≤ N * s1 := Nat.mul_le_mul_right _ hkN
    have h3 : (s + 1) * s1 = s * s1 + s1 := by ring
    have hpref_le : pref ≤ 1 := by dsimp [pref]; split_ifs <;> omega
    omega
  have hqSlice : ∀ r < s1,
      (τIn.drop (drR1QOff S.e pN pCat cW (((n, uIn), τIn.length), pref + s * s1 + r))).take
        (drR1QLen S.e cW (((n, uIn), τIn.length), pref + s * s1 + r)) =
      drCBlk base S.e n τ₀ i (bms i) := fun r hr => by
    rw [drR1QOff_eq, drR1QLen_eq]; dsimp only
    rw [hmdE, hkCE, ite_eq_right (by omega : ¬ pref + s * s1 + r < pref),
      ite_eq_right (by omega : ¬ pref + s * s1 + r < pref), hdiv_r r hr]
    have hτIn' : τIn = drCompPref base S.e n τ₀ bms kComp ++
        (drRawSuf base N (drL S.e n) τ₀ kComp ++ trail0) := by
      rw [hτIn_def, List.append_assoc]
    rw [hτIn']
    exact drop_take_drCBlk_of_compPref (base := base) (e := S.e) (n := n) (τ₀ := τ₀)
      (by have : kComp * drL S.e n ≤ N * drL S.e n := Nat.mul_le_mul_right _ hkN'
          have hcatL : base + N * drL S.e n = τ₀.length := hcat'; omega) hi_lt hbms
  have hhdr_eq : (τCur.drop (base + i * L')).take (1 + hLen) =
      (drCBlk base S.e n τ₀ i (bms i)).take (1 + hLen) := by
    have hcur' : τCur = drCompPref base S.e n τ₀ bms (i + 1) ++
        (drRawSuf base N (drL S.e n) τ₀ (i + 1) ++ trailCur) := List.append_assoc _ _ _
    rw [hcur']
    exact drop_take_drHdr_of_compPref (base := base) (e := S.e) (n := n) (τ₀ := τ₀)
      (by have : (i + 1) * drL S.e n ≤ N * drL S.e n := Nat.mul_le_mul_right _ (by omega)
          have hcatL : base + N * drL S.e n = τ₀.length := hcat'; omega)
      (Nat.lt_succ_self i) (fun t ht => hbms t (by omega))
  have hans_at : ∀ r < s1,
      drR1Ans S pN pCat cW x uIn τIn (pref + s * s1 + r) =
        decide (encPair (encPair encBits encBits) encBits
          ((x, if r < wMax + 1 then encDerandMeta (5, r, 0)
               else if r < 2 * (wMax + 1) then encDerandMeta (6, r - (wMax + 1), 0)
               else if r < 2 * (wMax + 1) + (m + 2) then encDerandMeta (7, r - 2 * (wMax + 1), 0)
               else encDerandMeta (5, 0, 0)),
           drCBlk base S.e n τ₀ i (bms i)) ∈ derandOracle S) := fun r hr => by
    rw [drR1Ans_eq]; dsimp only
    rw [htkU, hqSlice r hr]
    apply congrArg (fun m' => decide (encPair (encPair encBits encBits) encBits
      ((x, m'), drCBlk base S.e n τ₀ i (bms i)) ∈ derandOracle S))
    rw [drR1QMeta_eq]; dsimp only
    have hpref_def : (if md = 1 then 1 else 0) = pref := rfl
    rw [hmdE, hpref_def, ite_eq_right (by omega : ¬ pref + s * s1 + r < pref), hmod_r r hr]
  have hbm_i := hbms i hi_lt
  rw [hbm_eq] at hbm_i
  obtain ⟨hCL, hCan⟩ := hbm_i
  have hm2_le : m + 2 ≤ LT := drM_add_two_le_LT S.e n
  -- Exact `qEval` oracle answer for every `k < m + 2`: `T_i.getD k false`!
  have hqEval : ∀ k < m + 2,
      drR1Ans S pN pCat cW x uIn τIn (pref + s * s1 + (2 * (wMax + 1) + k)) =
        (drBlkT base S.e n τ₀ i).getD k false := fun k hk => by
    rw [hans_at (2 * (wMax + 1) + k) (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), show 2 * (wMax + 1) + k - 2 * (wMax + 1) = k by omega, hbm_eq]
    have hcb : drCBlk base S.e n τ₀ i (.caseB C) =
        false :: (C ++ ((drBlkT base S.e n τ₀ i).drop (m + 2) ++ drBlkW base S.e n τ₀ i)) := by
      dsimp only [m]; simp [drCBlk_caseB, List.append_assoc]
    rw [hcb]
    have hmev := mem_derandOracle_qEval S x C
      ((drBlkT base S.e n τ₀ i).drop (m + 2) ++ drBlkW base S.e n τ₀ i) (k := k) hCL
    have hcert := derandCanonCert_eval_eq_getD hCan (k := k) (by change k < LT; omega)
    dsimp only at hmev hcert
    change decide (encDerandQuery ((x, (7, k, 0)), _) ∈ derandOracle S) = _
    cases hb : (drBlkT base S.e n τ₀ i).getD k false
    · rw [decide_eq_false_iff_not, hmev, hcert, hb]; exact Bool.false_ne_true
    · rw [decide_eq_true_iff, hmev, hcert, hb]
  -- Header on `r = 0` starts with `false`.
  have hhdrB0 : ((drCBlk base S.e n τ₀ i (.caseB C)).take (1 + hLen)).getD 0 false = false := by
    simp [drCBlk_caseB]
  set jB := decFixed (((drCBlk base S.e n τ₀ i (.caseB C)).take (1 + hLen)).drop 1)
  have hjB_lt : jB < 2 ^ w := by
    have h1 := decFixed_lt (((drCBlk base S.e n τ₀ i (.caseB C)).take (1 + hLen)).drop 1)
    have h2 : (((drCBlk base S.e n τ₀ i (.caseB C)).take (1 + hLen)).drop 1).length ≤ hLen := by
      rw [List.length_drop]; have := List.length_take_le (1 + hLen)
        (drCBlk base S.e n τ₀ i (.caseB C)); omega
    have h3 : 2 ^ (((drCBlk base S.e n τ₀ i (.caseB C)).take (1 + hLen)).drop 1).length ≤
        2 ^ B := Nat.pow_le_pow_right two_pos (by dsimp only [B]; rw [drBW_eq]; omega)
    have h4 : 2 ^ B ≤ 32 * m := two_pow_drBW_le S.e n
    have h5 : 32 * m ≤ wMax := by
      change 32 * m ≤ 32 * m * m; exact Nat.le_mul_of_pos_right _ hm_pos
    omega
  set uB0 := drPack8 w md kComp ans 0 0 0 jB 0
  -- Phases 1 & 2 (`r = 0 .. 2 * wMax + 1`): `isA = 0`, all no-ops after `r = 0` sets `hdrJ = jB`.
  have hph12 : ∀ d ≤ 2 * (wMax + 1), 1 ≤ d →
      (List.range d).foldl stepFn (u0, τCur) = (uB0, τCur) := by
    intro d
    induction d with
    | zero => intro _ h1; omega
    | succ d ih =>
      intro hd _
      by_cases hd0 : d = 0
      · subst hd0
        simp only [Nat.zero_add, List.range_one, List.foldl_cons, List.foldl_nil]
        have hnop : drR1Cmd S.e pN pCat cW
            ((n, u0), (pref + s * s1 + 0, drR1Ans S pN pCat cW x uIn τIn (pref + s * s1 + 0))) =
            encBlockCmd .nop := by
          rw [drR1Cmd_eq]; dsimp only [u0]
          rw [drGetReg_pack8_0 hmdB, ite_eq_right (by omega : ¬ pref + s * s1 + 0 < pref),
            hmod_r 0 hs1_pos, ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega)]
        dsimp only [stepFn, drR1StepFn]
        rw [drR1_nop_step S.e pN pCat cW x u0 τCur (pref + s * s1 + 0) _ (drPack8_len_le ..)
          (hidx_lt 0 hs1_pos) hnop]
        refine Prod.ext ?_ rfl
        have hoff0 : drR1HdrOff S.e pN pCat cW
            (((n, u0), (pref + s * s1 + 0, drR1Ans S pN pCat cW x uIn τIn (pref + s * s1 + 0))),
              τCur.length) = base + i * L' := by
          rw [drR1HdrOff_eq]; dsimp only [u0]
          rw [drGetReg_pack8_0 hmdB, drGetReg_pack8_1 hkB, hdiv_r 0 hs1_pos]
        rw [drR1StateCore_eq]; dsimp only
        rw [hoff0, hhdr_eq, hbm_eq, drGetReg_pack8_0 hmdB, drGetReg_pack8_1 hkB,
          drGetReg_pack8_2 hansB, ite_eq_right (by omega : ¬ pref + s * s1 + 0 < pref),
          hmod_r 0 hs1_pos, ite_eq_left rfl, hhdrB0]
        simp [uB0, jB]; rfl
      · rw [drFoldl_range_succ, ih (by omega) (by omega)]
        have hnop : drR1Cmd S.e pN pCat cW
            ((n, uB0), (pref + s * s1 + d, drR1Ans S pN pCat cW x uIn τIn (pref + s * s1 + d))) =
            encBlockCmd .nop := by
          rw [drR1Cmd_eq]; dsimp only [uB0]
          rw [drGetReg_pack8_0 hmdB, ite_eq_right (by omega : ¬ pref + s * s1 + d < pref),
            hmod_r d (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega)]
        dsimp only [stepFn, drR1StepFn]
        rw [drR1_nop_step S.e pN pCat cW x uB0 τCur (pref + s * s1 + d) _ (drPack8_len_le ..)
          (hidx_lt d (by omega)) hnop]
        refine Prod.ext ?_ rfl
        rw [drR1StateCore_eq]; dsimp only
        rw [drGetReg_pack8_0 hmdB, drGetReg_pack8_1 hkB, drGetReg_pack8_2 hansB,
          drGetReg_pack8_3 hw0, drGetReg_pack8_4 hw0, drGetReg_pack8_5 hw0,
          drGetReg_pack8_6 hjB_lt, ite_eq_right (by omega : ¬ pref + s * s1 + d < pref),
          hmod_r d (by omega), ite_eq_right hd0]
        by_cases hlt1 : d < wMax + 1
        · rw [ite_eq_left hlt1, ite_eq_right (by omega)]
        · rw [ite_eq_right hlt1, ite_eq_left (by change d < 2 * (wMax + 1); omega),
            ite_eq_right (by omega)]
  have hfold_p12 : (List.range (2 * (wMax + 1))).foldl stepFn (u0, τCur) = (uB0, τCur) :=
    hph12 (2 * (wMax + 1)) le_rfl (by omega)
  -- Phase 3a (`k = 0 .. m - 1`): overwrite `C` at `base + i * L' + 1 .. + m` with `T_i.take m`.
  have hov_len : base + i * L' + 1 + m ≤ τCur.length := by
    rw [hτCur_len]
    have h1 : i * L' ≤ i * L := Nat.mul_le_mul_left i (by omega)
    have h2 : (i + 1) * L ≤ N * L := Nat.mul_le_mul_right _ (by omega)
    have h3 : (i + 1) * L = i * L + L := by ring
    have hmL : 1 + m ≤ L := by
      have := drM_add_two_le_LT S.e n
      change 1 + drM S.e n ≤ drLT S.e n + drLW S.e n
      omega
    omega
  have hph3a : ∀ d ≤ m,
      (List.range d).foldl (fun st k => stepFn st (2 * (wMax + 1) + k)) (uB0, τCur) =
        (uB0, (List.range d).foldl
          (fun cur k => applyBlockCmd (.delWindow (base + i * L' + 1 + k) 0
            [(drBlkT base S.e n τ₀ i).getD k false]) cur) τCur) := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      rw [drFoldl_range_succ, ih (by omega), drFoldl_range_succ]
      set cur := (List.range d).foldl
        (fun cur k => applyBlockCmd (.delWindow (base + i * L' + 1 + k) 0
          [(drBlkT base S.e n τ₀ i).getD k false]) cur) τCur
      have hcur_len : cur.length = τCur.length := by
        dsimp only [cur]
        rw [overwriteRange_spec (base + i * L' + 1) d (drBlkT base S.e n τ₀ i) τCur
          (by omega) (by rw [hT_len]; omega)]
        simp [List.length_take, List.length_drop, hT_len]; omega
      set r := 2 * (wMax + 1) + d
      dsimp only [stepFn, drR1StepFn]
      rw [drR1_ansStep_apply S.e pN pCat cW x uB0 cur (pref + s * s1 + r) _ (drPack8_len_le ..)
        (hidx_lt r (by omega))]
      refine Prod.ext ?_ ?_
      · rw [drR1StateCore_eq]; dsimp only
        rw [drGetReg_pack8_0 hmdB, drGetReg_pack8_1 hkB, drGetReg_pack8_2 hansB,
          drGetReg_pack8_3 hw0, drGetReg_pack8_4 hw0, drGetReg_pack8_5 hw0,
          drGetReg_pack8_6 hjB_lt, ite_eq_right (by omega : ¬ pref + s * s1 + r < pref),
          hmod_r r (by omega), ite_eq_right (by omega : r ≠ 0),
          ite_eq_right (by omega : ¬ r < wMax + 1), ite_eq_right (by omega : ¬ r < 2 * (wMax +
            1)),
          ite_eq_left (by omega : r < 2 * (wMax + 1) + (m + 2)),
          show r - 2 * (wMax + 1) = d by omega,
          ite_eq_right (by change ¬ (0 = 0 ∧ d = m); omega),
          ite_eq_right (by change ¬ (0 = 0 ∧ d = m + 1); omega)]
      · have hcmd : drR1Cmd S.e pN pCat cW ((n, uB0), (pref + s * s1 + r,
            drR1Ans S pN pCat cW x uIn τIn (pref + s * s1 + r))) =
            encBlockCmd (.delWindow (base + i * L' + 1 + d) 0
              [(drBlkT base S.e n τ₀ i).getD d false]) := by
          rw [drR1Cmd_eq]; dsimp only [uB0]
          rw [drGetReg_pack8_0 hmdB, drGetReg_pack8_1 hkB, drGetReg_pack8_3 hw0,
            ite_eq_right (by omega : ¬ pref + s * s1 + r < pref), hdiv_r r (by omega),
            hmod_r r (by omega), ite_eq_left ⟨by omega, by change r < 2 * (wMax + 1) + m; omega,
              rfl⟩,
            show r - 2 * (wMax + 1) = d by omega, hqEval d (by omega)]
        rw [hcmd]
        exact oneWayBlockOpFn_delWindow (by simp [hcur_len]; omega)
  have hCL' : C.length = m := hCL
  set τB := drCompPref base S.e n τ₀ bms i ++
    ([false] ++ (drBlk base L τ₀ i).take m ++ (drBlk base L τ₀ i).drop (m + 2)) ++
    drRawSuf base N L τ₀ (i + 1) ++ trailCur
  have hτB_eq : τCur.take (base + i * L' + 1) ++ (drBlkT base S.e n τ₀ i).take m ++
      τCur.drop (base + i * L' + 1 + m) = τB := by
    have hcur' : τCur = (drCompPref base S.e n τ₀ bms i ++ [false]) ++
        (C ++ ((drBlkT base S.e n τ₀ i).drop (m + 2) ++ drBlkW base S.e n τ₀ i ++
          drRawSuf base N L τ₀ (i + 1) ++ trailCur)) := by
      rw [hτCur_eq, drCompPref_succ, hbm_eq]
      dsimp only [m, L]
      simp only [drCBlk_caseB, List.append_assoc]
    have hlen1 : (drCompPref base S.e n τ₀ bms i ++ [false]).length = base + i * L' + 1 := by
      simp [hpLen_i]
    have htk1 : τCur.take (base + i * L' + 1) = drCompPref base S.e n τ₀ bms i ++ [false] := by
      rw [hcur', ← hlen1, List.take_left]
    have hdr1 : τCur.drop (base + i * L' + 1 + m) =
        (drBlkT base S.e n τ₀ i).drop (m + 2) ++ drBlkW base S.e n τ₀ i ++
          drRawSuf base N L τ₀ (i + 1) ++ trailCur := by
      rw [hcur', ← List.drop_drop, ← hlen1, List.drop_left, ← hCL', List.drop_left]
    have hblk_tk : (drBlk base L τ₀ i).take m = (drBlkT base S.e n τ₀ i).take m := by
      rw [drBlk_eq_T_append_W, List.take_append_of_le_length (by omega)]
    have hblk_dr : (drBlk base L τ₀ i).drop (m + 2) =
        (drBlkT base S.e n τ₀ i).drop (m + 2) ++ drBlkW base S.e n τ₀ i := by
      rw [drBlk_eq_T_append_W, List.drop_append_of_le_length (by omega)]
    dsimp only [τB]
    rw [htk1, hdr1, hblk_tk, hblk_dr]
    simp only [List.append_assoc]
  have hfold_p3a : (List.range (2 * (wMax + 1) + m)).foldl stepFn (u0, τCur) = (uB0, τB) := by
    rw [drFoldl_range_add, hfold_p12, hph3a m le_rfl,
      overwriteRange_spec (base + i * L' + 1) m (drBlkT base S.e n τ₀ i) τCur hov_len
        (by rw [hT_len]; omega), hτB_eq]
  -- Phase 3b (`k = m`, `k = m + 1`): record `b0, b1` into `r4, r5`.
  set b0 := (drBlkT base S.e n τ₀ i).getD m false
  set b1 := (drBlkT base S.e n τ₀ i).getD (m + 1) false
  set b0N : ℕ := if b0 then 1 else 0
  set b1N : ℕ := if b1 then 1 else 0
  have hb0B : b0N < 2 ^ w := by dsimp [b0N]; split_ifs <;> omega
  have hb1B : b1N < 2 ^ w := by dsimp [b1N]; split_ifs <;> omega
  set uB1 := drPack8 w md kComp ans 0 b0N 0 jB 0
  set uB2 := drPack8 w md kComp ans 0 b0N b1N jB 0
  have hfold_p3b1 : (List.range (2 * (wMax + 1) + m + 1)).foldl stepFn (u0, τCur) =
    (uB1, τB) := by
    rw [drFoldl_range_succ, hfold_p3a]
    set r := 2 * (wMax + 1) + m
    have hnop : drR1Cmd S.e pN pCat cW
        ((n, uB0), (pref + s * s1 + r, drR1Ans S pN pCat cW x uIn τIn (pref + s * s1 + r))) =
        encBlockCmd .nop := by
      rw [drR1Cmd_eq]; dsimp only [uB0]
      rw [drGetReg_pack8_0 hmdB, ite_eq_right (by omega : ¬ pref + s * s1 + r < pref),
        hmod_r r (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
    dsimp only [stepFn, drR1StepFn]
    rw [drR1_nop_step S.e pN pCat cW x uB0 τB (pref + s * s1 + r) _ (drPack8_len_le ..)
      (hidx_lt r (by omega)) hnop]
    refine Prod.ext ?_ rfl
    rw [drR1StateCore_eq]; dsimp only
    rw [drGetReg_pack8_0 hmdB, drGetReg_pack8_1 hkB, drGetReg_pack8_2 hansB,
      drGetReg_pack8_3 hw0, drGetReg_pack8_5 hw0, drGetReg_pack8_6 hjB_lt,
      ite_eq_right (by omega : ¬ pref + s * s1 + r < pref), hmod_r r (by omega),
      ite_eq_right (by omega : r ≠ 0), ite_eq_right (by omega : ¬ r < wMax + 1),
      ite_eq_right (by omega : ¬ r < 2 * (wMax + 1)), ite_eq_left (by omega : r < 2 * (wMax + 1) +
        (m + 2)),
      show r - 2 * (wMax + 1) = m by omega, ite_eq_left ⟨rfl, rfl⟩, hqEval m (by omega)]
  have hfold_p3b2 : (List.range (s1 - 2)).foldl stepFn (u0, τCur) = (uB2, τB) := by
    rw [show s1 - 2 = (2 * (wMax + 1) + m + 1) + 1 by omega, drFoldl_range_succ, hfold_p3b1]
    set r := 2 * (wMax + 1) + (m + 1)
    rw [show 2 * (wMax + 1) + m + 1 = r by omega]
    have hnop : drR1Cmd S.e pN pCat cW
        ((n, uB1), (pref + s * s1 + r, drR1Ans S pN pCat cW x uIn τIn (pref + s * s1 + r))) =
        encBlockCmd .nop := by
      rw [drR1Cmd_eq]; dsimp only [uB1]
      rw [drGetReg_pack8_0 hmdB, ite_eq_right (by omega : ¬ pref + s * s1 + r < pref),
        hmod_r r (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
    dsimp only [stepFn, drR1StepFn]
    rw [drR1_nop_step S.e pN pCat cW x uB1 τB (pref + s * s1 + r) _ (drPack8_len_le ..)
      (hidx_lt r (by omega)) hnop]
    refine Prod.ext ?_ rfl
    rw [drR1StateCore_eq]; dsimp only
    rw [drGetReg_pack8_0 hmdB, drGetReg_pack8_1 hkB, drGetReg_pack8_2 hansB,
      drGetReg_pack8_3 hw0, drGetReg_pack8_4 hb0B, drGetReg_pack8_6 hjB_lt,
      ite_eq_right (by omega : ¬ pref + s * s1 + r < pref), hmod_r r (by omega),
      ite_eq_right (by omega : r ≠ 0), ite_eq_right (by omega : ¬ r < wMax + 1),
      ite_eq_right (by omega : ¬ r < 2 * (wMax + 1)), ite_eq_left (by omega : r < 2 * (wMax + 1) +
        (m + 2)),
      show r - 2 * (wMax + 1) = m + 1 by omega, ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩,
      hqEval (m + 1) (by omega)]
  -- Restoration trigger steps `s1 - 2` and `s1 - 1` via `restoreSlice_spec` (`off = m, B = 2`).
  have hτB_len : τB.length = τ₀.length := by
    rw [← hτB_eq]
    simp [List.length_take, List.length_drop, hT_len, hτCur_len]; omega
  have hrestB := restoreSlice_spec (pref := drCompPref base S.e n τ₀ bms i)
    (blk := drBlk base L τ₀ i) (suf := drRawSuf base N L τ₀ (i + 1)) (trail' := trailCur)
    (off := m) (B := 2) (hLen := 1) (Δ := 1) (hdr := [false]) rfl rfl
    (by rw [hblk_len]; dsimp only [L]; rw [drL_eq]; omega) (by omega)
  have hslotB_eq : ((drBlk base L τ₀ i).drop m).take 2 =
      [decide (b0N = 1), decide (b1N = 1)] := by
    have hb0_dec : decide (b0N = 1) = b0 := by cases h : b0 <;> simp [b0N, h]
    have hb1_dec : decide (b1N = 1) = b1 := by cases h : b1 <;> simp [b1N, h]
    rw [hb0_dec, hb1_dec, drBlk_eq_T_append_W, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    refine List.ext_getElem (by rw [List.length_take, List.length_drop, hT_len]; simp; omega)
      fun idx h1 h2 => ?_
    have hidx2 : idx = 0 ∨ idx = 1 := by simp at h2; omega
    rcases hidx2 with rfl | rfl
    · simp [b0, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show m < (drBlkT base S.e n τ₀ i).length by omega)]
    · simp [b1, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show m + 1 < (drBlkT base S.e n τ₀ i).length by omega)]
  set τ1 := applyBlockCmd (restoreSliceCmd1 (base + i * L') ((L - 2) + (N - 1 - i) * L) 1) τB
  have hstep_m2 : stepFn (uB2, τB) (s1 - 2) = (uB2, τ1) := by
    set r := s1 - 2
    dsimp only [stepFn, drR1StepFn]
    rw [drR1_ansStep_apply S.e pN pCat cW x uB2 τB (pref + s * s1 + r) _ (drPack8_len_le ..)
      (hidx_lt r (by omega))]
    refine Prod.ext ?_ ?_
    · rw [drR1StateCore_eq]; dsimp only
      rw [drGetReg_pack8_0 hmdB, drGetReg_pack8_1 hkB, drGetReg_pack8_2 hansB,
        drGetReg_pack8_3 hw0, drGetReg_pack8_4 hb0B, drGetReg_pack8_5 hb1B,
        drGetReg_pack8_6 hjB_lt, ite_eq_right (by omega : ¬ pref + s * s1 + r < pref),
        hmod_r r (by omega), ite_eq_right (by omega : r ≠ 0),
        ite_eq_right (by omega : ¬ r < wMax + 1), ite_eq_right (by omega : ¬ r < 2 * (wMax + 1)),
        ite_eq_right (by omega : ¬ r < 2 * (wMax + 1) + (m + 2)), ite_eq_left rfl]
    · have hcmd : drR1Cmd S.e pN pCat cW
        ((n, uB2), (pref + s * s1 + r, drR1Ans S pN pCat cW x uIn τIn (pref + s * s1 + r))) =
          encBlockCmd (restoreSliceCmd1 (base + i * L') ((L - 2) + (N - 1 - i) * L) 1) := by
        rw [drR1Cmd_eq]; dsimp only [uB2]
        rw [drGetReg_pack8_0 hmdB, drGetReg_pack8_1 hkB, drGetReg_pack8_3 hw0,
          ite_eq_right (by omega : ¬ pref + s * s1 + r < pref), hdiv_r r (by omega),
          hmod_r r (by omega), ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega)]
      rw [hcmd]
      have hbd1 : (base + i * L') + ((L - 2) + (N - 1 - i) * L) + 1 ≤ τB.length := by
        rw [hτB_len]
        have h1 : i * L' ≤ i * L := Nat.mul_le_mul_left i (by omega)
        have h2 := drR1_block_sum (L := L) (show i < N by omega)
        have hL4 : 4 ≤ L := drL_ge_four S.e n
        omega
      rw [oneWayBlockOpFn_restore1 (pref := base + i * L')
        (body := (L - 2) + (N - 1 - i) * L) (hLen := 1) (z := τB) hbd1]
  have hstep_m1 : stepFn (uB2, τ1) (s1 - 1) =
      (u0, applyBlockCmd (restoreSliceCmd2 (base + i * L') m
        ((L - (m + 2)) + (N - 1 - i) * L) [decide (b0N = 1), decide (b1N = 1)]) τ1) := by
    set r := s1 - 1
    dsimp only [stepFn, drR1StepFn]
    rw [drR1_ansStep_apply S.e pN pCat cW x uB2 τ1 (pref + s * s1 + r) _ (drPack8_len_le ..)
      (hidx_lt r (by omega))]
    refine Prod.ext ?_ ?_
    · rw [drR1StateCore_eq]; dsimp only
      rw [drGetReg_pack8_0 hmdB, drGetReg_pack8_1 hkB, drGetReg_pack8_2 hansB,
        ite_eq_right (by omega : ¬ pref + s * s1 + r < pref), hmod_r r (by omega),
        ite_eq_right (by omega : r ≠ 0), ite_eq_right (by omega : ¬ r < wMax + 1),
        ite_eq_right (by omega : ¬ r < 2 * (wMax + 1)),
        ite_eq_right (by omega : ¬ r < 2 * (wMax + 1) + (m + 2)),
        ite_eq_right (by omega : ¬ r = s1 - 2)]
    · have hcmd : drR1Cmd S.e pN pCat cW
        ((n, uB2), (pref + s * s1 + r, drR1Ans S pN pCat cW x uIn τIn (pref + s * s1 + r))) =
          encBlockCmd (restoreSliceCmd2 (base + i * L') m
            ((L - (m + 2)) + (N - 1 - i) * L) [decide (b0N = 1), decide (b1N = 1)]) := by
        rw [drR1Cmd_eq]; dsimp only [uB2]
        rw [drGetReg_pack8_0 hmdB, drGetReg_pack8_1 hkB, drGetReg_pack8_3 hw0,
          drGetReg_pack8_4 hb0B, drGetReg_pack8_5 hb1B,
          ite_eq_right (by omega : ¬ pref + s * s1 + r < pref), hdiv_r r (by omega),
          hmod_r r (by omega), ite_eq_right (by omega), ite_eq_right (by omega : ¬ r = s1 - 2),
          ite_eq_left rfl, ite_eq_right (by omega)]
      rw [hcmd]
      have hbd2 : (base + i * L' + m) + ((L - (m + 2)) + (N - 1 - i) * L) +
          ([decide (b0N = 1), decide (b1N = 1)] : List Bool).length ≤ τ1.length := by
        rw [length_applyBlockCmd, hτB_len]
        simp only [List.length_cons, List.length_nil]
        have h1 : i * L' ≤ i * L := Nat.mul_le_mul_left i (by omega)
        have h2 := drR1_block_sum (L := L) (show i < N by omega)
        have hLeq : L = LT + LW := rfl
        omega
      rw [oneWayBlockOpFn_restore2 (pref := base + i * L') (off := m)
        (tail := (L - (m + 2)) + (N - 1 - i) * L)
        (wSlot := [decide (b0N = 1), decide (b1N = 1)]) (z := τ1) hbd2]
  have hfold_m1 : (List.range (s1 - 1)).foldl stepFn (u0, τCur) = (uB2, τ1) := by
    rw [show s1 - 1 = (s1 - 2) + 1 by omega, drFoldl_range_succ, hfold_p3b2, hstep_m2]
  have hfold_all : (List.range s1).foldl stepFn (u0, τCur) =
      (u0, drCompPref base S.e n τ₀ bms i ++ drRawSuf base N L τ₀ i ++ trailCur.drop 1) := by
    rw [show s1 = (s1 - 1) + 1 by omega, drFoldl_range_succ, hfold_m1, hstep_m1]
    refine Prod.ext rfl ?_
    dsimp only [τ1]
    dsimp only [τB] at hrestB ⊢
    rw [hpLen_i, hblk_len, hsufLen_i1] at hrestB
    rw [← hslotB_eq, hrestB, drRawSuf_cons (show i < N by omega)]
    simp only [List.append_assoc]
  refine ⟨fun r hr => ?_, hfold_all⟩
  change r ≤ s1 at hr
  by_cases h0 : r = 0
  · subst h0; exact drPack8_len_le ..
  · by_cases h12 : r ≤ 2 * (wMax + 1)
    · rw [hph12 r h12 (by omega)]; exact drPack8_len_le ..
    · by_cases h3a : r ≤ 2 * (wMax + 1) + m
      · rw [show r = 2 * (wMax + 1) + (r - 2 * (wMax + 1)) by omega, drFoldl_range_add,
          hfold_p12, hph3a (r - 2 * (wMax + 1)) (by omega)]
        exact drPack8_len_le ..
      · have hcases : r = 2 * (wMax + 1) + m + 1 ∨ r = s1 - 2 ∨ r = s1 - 1 ∨ r = s1 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · rw [hfold_p3b1]; exact drPack8_len_le ..
        · rw [hfold_p3b2]; exact drPack8_len_le ..
        · rw [hfold_m1]; exact drPack8_len_le ..
        · rw [hfold_all]; exact drPack8_len_le ..


/-- Restore one compressed block `i = kComp - 1 - s` (`s < kComp`) in Round 1, uniformly handling
both Case A (`bms i = .caseA j`) and Case B (`bms i = .caseB C`). -/
private theorem drR1_restore_block (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x uIn τ₀ trail0 trailCur : List Bool) (bms : ℕ → DrBlockMode)
    {md kComp ans s : ℕ}
    (hcat : drBaseOff S.e pN pCat x.length + pN.eval x.length * drL S.e x.length = τ₀.length)
    (huIn : uIn.length ≤ 16 * cW * (Nat.size x.length + 1))
    (hmdE : drR1EntryMode cW x.length uIn = md)
    (hkCE : drR1EntryKComp pN cW x.length uIn = kComp)
    (hkN : kComp ≤ pN.eval x.length) (hs : s < kComp)
    (hbms : ∀ t < kComp, IsDrCompressed S.e x.length
      (drBlkT (drBaseOff S.e pN pCat x.length) S.e x.length τ₀ t)
      (drBlkW (drBaseOff S.e pN pCat x.length) S.e x.length τ₀ t) (bms t))
    (htr0 : trail0.length = kComp)
    (htrCur : trailCur.length = kComp - s)
    (hidxB : 1 + pN.eval x.length * drStride1 S.e x.length < 2 ^ drWBits cW x.length)
    (hregB : drWMax S.e x.length + drM S.e x.length + pN.eval x.length + 16 <
      2 ^ drWBits cW x.length)
    (hmdB : md < 2 ^ drWBits cW x.length) (hansB : ans < 2 ^ drWBits cW x.length) :
    let τIn := drR1BlockTape S pN pCat x τ₀ bms kComp trail0
    let τCur := drR1BlockTape S pN pCat x τ₀ bms (kComp - 1 - s + 1) trailCur
    let u0 := drPack8 (drWBits cW x.length) md kComp ans 0 0 0 0 0
    let stepFn := drR1StepFn S pN pCat cW x uIn τIn
      ((if md = 1 then 1 else 0) + s * drStride1 S.e x.length)
    (∀ r ≤ drStride1 S.e x.length,
      ((List.range r).foldl stepFn (u0, τCur)).1.length ≤ 16 * cW * (Nat.size x.length + 1)) ∧
    (List.range (drStride1 S.e x.length)).foldl stepFn (u0, τCur) =
      (u0, drR1BlockTape S pN pCat x τ₀ bms (kComp - 1 - s) (trailCur.drop 1)) := by
  cases hbm : bms (kComp - 1 - s) with
  | caseA j =>
    exact drR1_restore_block_caseA S pN pCat cW x uIn τ₀ trail0 trailCur bms hcat huIn hmdE hkCE
      hkN hs hbms hbm htr0 htrCur hidxB hregB hmdB hansB
  | caseB C =>
    exact drR1_restore_block_caseB S pN pCat cW x uIn τ₀ trail0 trailCur bms hcat huIn hmdE hkCE
      hkN hs hbms hbm htr0 htrCur hidxB hregB hmdB hansB

/-- Loop restoring all `kComp` compressed blocks in reverse order (`s = 0 .. kComp - 1`). -/
private theorem drR1_restore_loop (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x uIn τ₀ trail0 : List Bool) (bms : ℕ → DrBlockMode)
    {md kComp ans : ℕ}
    (hcat : drBaseOff S.e pN pCat x.length + pN.eval x.length * drL S.e x.length = τ₀.length)
    (huIn : uIn.length ≤ 16 * cW * (Nat.size x.length + 1))
    (hmdE : drR1EntryMode cW x.length uIn = md)
    (hkCE : drR1EntryKComp pN cW x.length uIn = kComp)
    (hkN : kComp ≤ pN.eval x.length)
    (hbms : ∀ t < kComp, IsDrCompressed S.e x.length
      (drBlkT (drBaseOff S.e pN pCat x.length) S.e x.length τ₀ t)
      (drBlkW (drBaseOff S.e pN pCat x.length) S.e x.length τ₀ t) (bms t))
    (htr0 : trail0.length = kComp)
    (hidxB : 1 + pN.eval x.length * drStride1 S.e x.length < 2 ^ drWBits cW x.length)
    (hregB : drWMax S.e x.length + drM S.e x.length + pN.eval x.length + 16 <
      2 ^ drWBits cW x.length)
    (hmdB : md < 2 ^ drWBits cW x.length) (hansB : ans < 2 ^ drWBits cW x.length) :
    let τIn := drR1BlockTape S pN pCat x τ₀ bms kComp trail0
    let u0 := drPack8 (drWBits cW x.length) md kComp ans 0 0 0 0 0
    let stepFn := drR1StepFn S pN pCat cW x uIn τIn (if md = 1 then 1 else 0)
    (∀ d ≤ kComp * drStride1 S.e x.length,
      ((List.range d).foldl stepFn (u0, τIn)).1.length ≤ 16 * cW * (Nat.size x.length + 1)) ∧
    (List.range (kComp * drStride1 S.e x.length)).foldl stepFn (u0, τIn) = (u0, τ₀) := by
  intro τIn u0 stepFn
  let n := x.length
  let w := drWBits cW n
  let base := drBaseOff S.e pN pCat n
  let N := pN.eval n
  let s1 := drStride1 S.e n
  let pref := if md = 1 then 1 else 0
  have hloop : ∀ k ≤ kComp,
      (∀ d ≤ k * s1, ((List.range d).foldl stepFn (u0, τIn)).1.length ≤
        16 * cW * (Nat.size n + 1)) ∧
      (List.range (k * s1)).foldl stepFn (u0, τIn) =
        (u0, drCompPref base S.e n τ₀ bms (kComp - k) ++
          drRawSuf base N (drL S.e n) τ₀ (kComp - k) ++ trail0.drop k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun d hd => by
        have : d = 0 := by omega
        subst this; exact drPack8_len_le ..,
        by simp only [Nat.zero_mul, List.range_zero, List.foldl_nil, Nat.sub_zero,
          List.drop_zero]; rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨hbd_prev, hfold_prev⟩ := ih (by omega)
      have hsub1 : kComp - k = (kComp - 1 - k) + 1 := by omega
      have htr_len : (trail0.drop k).length = kComp - k := by rw [List.length_drop, htr0]
      obtain ⟨hbd_blk, hfold_blk⟩ := drR1_restore_block S pN pCat cW x uIn τ₀ trail0
        (trail0.drop k) bms hcat huIn hmdE hkCE hkN (by omega) hbms htr0 htr_len hidxB hregB
        hmdB hansB
      have hstep_eq : (k + 1) * s1 = k * s1 + s1 := by ring
      have hfn_eq : (fun (st : List Bool × List Bool) (r : ℕ) => stepFn st (k * s1 + r)) =
          (fun (st : List Bool × List Bool) (r : ℕ) =>
            (derandRound1 S.e pN pCat cW).toStrong.ansStep.apply x (pref + k * s1 + r)
              (drR1Ans S pN pCat cW x uIn τIn (pref + k * s1 + r)) st.1 st.2) := by
        funext st r; dsimp only [stepFn, drR1StepFn]; rw [Nat.add_assoc]
      refine ⟨fun d hd => ?_, ?_⟩
      · by_cases hle : d ≤ k * s1
        · exact hbd_prev d hle
        · rw [show d = k * s1 + (d - k * s1) by omega, drFoldl_range_add, hfold_prev, hsub1,
            hfn_eq]
          have hs1_d : d - k * s1 ≤ drStride1 S.e x.length := by
            have : s1 = drStride1 S.e x.length := rfl; omega
          exact hbd_blk (d - k * s1) hs1_d
      · rw [hstep_eq, drFoldl_range_add, hfold_prev, hsub1, hfn_eq, hfold_blk, List.drop_drop,
          show kComp - 1 - k = kComp - (k + 1) by omega]
  obtain ⟨hbd, hfin⟩ := hloop kComp le_rfl
  refine ⟨hbd, ?_⟩
  rw [hfin, Nat.sub_self, drCompPref_zero, List.drop_of_length_le (by omega), List.append_nil,
    drUntouch_append_drRawSuf_zero hcat]

/-- **Complete Round 1 Trace Theorem (`derandRound1_trace`)** covering Nice (`md = 3`), Hard-TT
(`md = 1`), and Compressed `PSPACE` (`md = 0`) entry modes. -/
theorem derandRound1_trace (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x τ₀ : List Bool)
    (hcW : 1 ≤ cW)
    (hcat : drBaseOff S.e pN pCat x.length + pN.eval x.length * drL S.e x.length = τ₀.length)
    (hidxB : 1 + pN.eval x.length * drStride1 S.e x.length < 2 ^ drWBits cW x.length)
    (hregB : drWMax S.e x.length + drM S.e x.length + pN.eval x.length + 16 <
      2 ^ drWBits cW x.length) :
    let R1 := (derandRound1 S.e pN pCat cW).toStrong
    let A := derandOracle S
    let n := x.length
    let w := drWBits cW n
    let base := drBaseOff S.e pN pCat n
    let N := pN.eval n
    -- Mode 3: Nice input (`ans ∈ {0, 1}`, `0` queries, tape untouched).
    (∀ ans ≤ 1,
      let uIn := drPack8 w 3 0 ans 0 0 0 0 0
      let qs := R1.qGen ((x, uIn), τ₀)
      let ansL := qs.map fun q => @decide (q ∈ A) (Classical.propDecidable _)
      let init := R1.initStep.apply x 0 false uIn τ₀
      (∀ t ≤ ansL.length,
        ((ansL.zipIdx.take t).foldl (fun st p => R1.ansStep.apply x p.2 p.1 st.1 st.2)
          init).1.length ≤ 16 * cW * (Nat.size n + 1)) ∧
      R1.exec A x uIn τ₀ = (drPack8 w 3 0 ans 0 0 0 0 0, τ₀)) ∧
    -- Mode 1: Hard truth table at `kComp < N` (`1` `qHard` query + restore `kComp` blocks).
    (∀ (kComp : ℕ) (bms : ℕ → DrBlockMode), kComp < N →
      (∀ i < kComp, IsDrCompressed S.e n (drBlkT base S.e n τ₀ i)
        (drBlkW base S.e n τ₀ i) (bms i)) →
      let uIn := drPack8 w 1 kComp 0 0 0 0 0 0
      let τIn := drCompPref base S.e n τ₀ bms kComp ++ drRawSuf base N (drL S.e n) τ₀ kComp ++
        List.replicate kComp false
      let qs := R1.qGen ((x, uIn), τIn)
      let ansL := qs.map fun q => @decide (q ∈ A) (Classical.propDecidable _)
      let init := R1.initStep.apply x 0 false uIn τIn
      let T := drBlkT base S.e n τ₀ kComp
      let hardAns : Bool :=
        let _ := Classical.propDecidable
        decide (∃ y : List Bool, y.length = S.q.eval n ∧
          seedDecider (fun (u : (List Bool × List Bool) × List Bool) => S.W (u.1.1, u.1.2 ++ u.2))
            (fun _ => nwGenSTV 81 (drB S.e n) T (drSeed S.e n) (drTau S.e n - 1) (S.p.eval n))
            (fun _ => drSeed S.e n) (x, y) = true)
      (∀ t ≤ ansL.length,
        ((ansL.zipIdx.take t).foldl (fun st p => R1.ansStep.apply x p.2 p.1 st.1 st.2)
          init).1.length ≤ 16 * cW * (Nat.size n + 1)) ∧
      R1.exec A x uIn τIn = (drPack8 w 1 kComp (if hardAns then 1 else 0) 0 0 0 0 0, τ₀)) ∧
    -- Mode 0: Compressed Stage-1 `PSPACE` output `[b]` over arbitrary `N`-bit `trail'`.
    (∀ (b : Bool) (bms : ℕ → DrBlockMode) (trail' : List Bool),
      trail'.length = N →
      (∀ i < N, IsDrCompressed S.e n (drBlkT base S.e n τ₀ i)
        (drBlkW base S.e n τ₀ i) (bms i)) →
      let uIn := [b]
      let τIn := drCompPref base S.e n τ₀ bms N ++ trail'
      let qs := R1.qGen ((x, uIn), τIn)
      let ansL := qs.map fun q => @decide (q ∈ A) (Classical.propDecidable _)
      let init := R1.initStep.apply x 0 false uIn τIn
      (∀ t ≤ ansL.length,
        ((ansL.zipIdx.take t).foldl (fun st p => R1.ansStep.apply x p.2 p.1 st.1 st.2)
          init).1.length ≤ 16 * cW * (Nat.size n + 1)) ∧
      R1.exec A x uIn τIn = (drPack8 w 0 N (if b then 1 else 0) 0 0 0 0 0, τ₀)) := by
  classical
  intro R1 A n w base N
  have hregB' : drWMax S.e n + drM S.e n + N + 16 < 2 ^ w := hregB
  have hidxB' : 1 + N * drStride1 S.e n < 2 ^ w := hidxB
  have hw0 : 0 < 2 ^ w := Nat.two_pow_pos w
  have h1B : 1 < 2 ^ w := by omega
  have h3B : 3 < 2 ^ w := by omega
  have hw_ge1 : 1 ≤ w := by dsimp only [w]; rw [drWBits_eq]; nlinarith
  have hpack_gt1 : ∀ a0 a1 a2 a3 a4 a5 a6 a7,
      ¬ (drPack8 w a0 a1 a2 a3 a4 a5 a6 a7).length ≤ 1 := fun _ _ _ _ _ _ _ _ => by
    rw [length_drPack8]; omega
  refine ⟨?_, ?_, ?_⟩
  · -- Mode 3: Nice input (`0` queries).
    intro ans hans uIn qs ansL init
    have huLen : uIn.length ≤ 16 * cW * (Nat.size n + 1) := drPack8_len_le ..
    have hmd : drR1EntryMode cW n uIn = 3 := by
      rw [drR1EntryMode_eq]
      rw [ite_eq_right (hpack_gt1 3 0 ans 0 0 0 0 0), drGetReg_pack8_0 h3B]
    have hkC : drR1EntryKComp pN cW n uIn = 0 := by
      rw [drR1EntryKComp_eq]; rw [hmd, ite_eq_right (by omega), ite_eq_right (by omega)]
    have haE : drR1EntryAns cW n uIn = ans := by
      rw [drR1EntryAns_eq]
      rw [ite_eq_right (hpack_gt1 3 0 ans 0 0 0 0 0),
        drGetReg_pack8_2 (by change ans < 2 ^ w; omega)]
    have hansL_eq : ansL = [] := by
      have h := drR1_ansList_eq S pN pCat cW x uIn τ₀ huLen
      have h' : ansL = (List.range ((if drR1EntryMode cW n uIn = 1 then 1 else 0) +
          drR1EntryKComp pN cW n uIn * drStride1 S.e n)).map (drR1Ans S pN pCat cW x uIn τ₀) := h
      rw [hmd, hkC] at h'; simpa using h'
    have hinit_eq : init = (drPack8 w 3 0 ans 0 0 0 0 0, τ₀) := by
      change (drPack8 w (drR1EntryMode cW n (uIn.take (16 * cW * (Nat.size n + 1))))
        (drR1EntryKComp pN cW n (uIn.take (16 * cW * (Nat.size n + 1))))
        (drR1EntryAns cW n (uIn.take (16 * cW * (Nat.size n + 1)))) 0 0 0 0 0, τ₀) = _
      rw [List.take_of_length_le huLen, hmd, hkC, haE]
    refine ⟨fun t ht => ?_, ?_⟩
    · rw [hansL_eq] at ht ⊢
      simp only [List.zipIdx_nil, List.take_nil, List.foldl_nil, hinit_eq]
      exact drPack8_len_le ..
    · rw [NonAdaptiveStrongRound.exec_eq, NonAdaptiveStrongRound.processAnswers_eq]
      change (ansL.zipIdx.foldl (fun st p => R1.ansStep.apply x p.2 p.1 st.1 st.2) init) = _
      rw [hansL_eq, hinit_eq]; rfl
  · -- Mode 1: Hard truth table at `kComp < N`.
    intro kComp bms hkN hbms uIn τIn qs ansL init T hardAns
    have huLen : uIn.length ≤ 16 * cW * (Nat.size n + 1) := drPack8_len_le ..
    have hmd : drR1EntryMode cW n uIn = 1 := by
      rw [drR1EntryMode_eq]
      rw [ite_eq_right (hpack_gt1 1 kComp 0 0 0 0 0 0), drGetReg_pack8_0 h1B]
    have hkC : drR1EntryKComp pN cW n uIn = kComp := by
      rw [drR1EntryKComp_eq]
      rw [hmd, ite_eq_right (by omega), ite_eq_left rfl,
        drGetReg_pack8_1 (by change kComp < 2 ^ w; omega)]
    have haE : drR1EntryAns cW n uIn = 0 := by
      rw [drR1EntryAns_eq]
      rw [ite_eq_right (hpack_gt1 1 kComp 0 0 0 0 0 0), drGetReg_pack8_2 hw0]
    have hansL_eq : ansL = (List.range (1 + kComp * drStride1 S.e n)).map
        (drR1Ans S pN pCat cW x uIn τIn) := by
      have h := drR1_ansList_eq S pN pCat cW x uIn τIn huLen
      have h' : ansL = (List.range ((if drR1EntryMode cW n uIn = 1 then 1 else 0) +
          drR1EntryKComp pN cW n uIn * drStride1 S.e n)).map (drR1Ans S pN pCat cW x uIn τIn) := h
      rw [hmd, hkC, ite_eq_left rfl] at h'; exact h'
    have hinit_eq : init = (drPack8 w 1 kComp 0 0 0 0 0 0, τIn) := by
      change (drPack8 w (drR1EntryMode cW n (uIn.take (16 * cW * (Nat.size n + 1))))
        (drR1EntryKComp pN cW n (uIn.take (16 * cW * (Nat.size n + 1))))
        (drR1EntryAns cW n (uIn.take (16 * cW * (Nat.size n + 1)))) 0 0 0 0 0, τIn) = _
      rw [List.take_of_length_le huLen, hmd, hkC, haE]
    have hq0_eq : drR1Ans S pN pCat cW x uIn τIn 0 = hardAns := by
      have h := drR1Ans_qHard S pN pCat cW x uIn τ₀ (List.replicate kComp false) bms huLen
        hmd hkC hcat hkN hbms
      dsimp only at h
      cases hb : hardAns
      · rw [Bool.eq_false_iff]; intro ht
        have := h.mp ht
        have : hardAns = true := decide_eq_true this
        exact Bool.noConfusion (hb.symm.trans this)
      · exact h.mpr (of_decide_eq_true hb)
    -- Step 0 (`qHard`): updates register 2 to `if hardAns then 1 else 0`, tape untouched.
    set ansN : ℕ := if hardAns then 1 else 0
    have hstep0 : R1.ansStep.apply x 0 (drR1Ans S pN pCat cW x uIn τIn 0)
        (drPack8 w 1 kComp 0 0 0 0 0 0) τIn = (drPack8 w 1 kComp ansN 0 0 0 0 0, τIn) := by
      have hnop : drR1Cmd S.e pN pCat cW ((n, drPack8 w 1 kComp 0 0 0 0 0 0),
          (0, drR1Ans S pN pCat cW x uIn τIn 0)) = encBlockCmd .nop := by
        rw [drR1Cmd_eq]; dsimp only
        rw [drGetReg_pack8_0 h1B, ite_eq_left rfl, ite_eq_left (by omega)]
      change (derandRound1 S.e pN pCat cW).toStrong.ansStep.apply x 0 _ _ _ = _
      rw [drR1_nop_step S.e pN pCat cW x _ τIn 0 _ (drPack8_len_le ..) hw0 hnop]
      congr 1; rw [drR1StateCore_eq]; dsimp only
      rw [drGetReg_pack8_0 h1B, drGetReg_pack8_1 (by change kComp < 2 ^ w; omega),
        ite_eq_left rfl, ite_eq_left (by omega), hq0_eq]
    obtain ⟨hbd_loop, hfin_loop⟩ := drR1_restore_loop S pN pCat cW x uIn τ₀
      (List.replicate kComp false) bms hcat huLen hmd hkC hkN.le hbms List.length_replicate
      hidxB hregB h1B (by change ansN < 2 ^ w; dsimp only [ansN]; split_ifs <;> omega)
    simp only [↓reduceIte] at hbd_loop hfin_loop
    refine ⟨fun t ht => ?_, ?_⟩
    · rw [hansL_eq, List.length_map, List.length_range] at ht
      rw [hansL_eq, hinit_eq, drFoldl_zipIdx_take_range
        (fun st idx b => R1.ansStep.apply x idx b st.1 st.2) _ _ ht]
      by_cases ht0 : t = 0
      · subst ht0; exact drPack8_len_le ..
      · rw [show t = 1 + (t - 1) by omega, drFoldl_range_add]
        simp only [List.range_one, List.foldl_cons, List.foldl_nil, hstep0]
        have ht1 : t - 1 ≤ kComp * drStride1 S.e x.length := by
          have : kComp * drStride1 S.e n = kComp * drStride1 S.e x.length := rfl; omega
        exact hbd_loop (t - 1) ht1
    · rw [NonAdaptiveStrongRound.exec_eq, NonAdaptiveStrongRound.processAnswers_eq]
      change (ansL.zipIdx.foldl (fun st p => R1.ansStep.apply x p.2 p.1 st.1 st.2) init) = _
      rw [hansL_eq, hinit_eq, drFoldl_zipIdx_range
        (fun st idx b => R1.ansStep.apply x idx b st.1 st.2) _ _ _, drFoldl_range_add]
      simp only [List.range_one, List.foldl_cons, List.foldl_nil, hstep0]
      exact hfin_loop
  · -- Mode 0: Stage 1 `PSPACE` returned `[b]` over arbitrary `N`-bit `trail'`.
    intro b bms trail' htrN hbms uIn τIn qs ansL init
    have huLen : uIn.length ≤ 16 * cW * (Nat.size n + 1) := by simp [uIn]; nlinarith
    have hmd : drR1EntryMode cW n uIn = 0 := by rw [drR1EntryMode_eq]; simp [uIn]
    have hkC : drR1EntryKComp pN cW n uIn = N := by
      rw [drR1EntryKComp_eq]; rw [hmd, ite_eq_left rfl]
    have haE : drR1EntryAns cW n uIn = if b then 1 else 0 := by
      rw [drR1EntryAns_eq]; simp [uIn]
    have hτIn_eq : drR1BlockTape S pN pCat x τ₀ bms N trail' = τIn := by
      simp only [drR1BlockTape, τIn, base, N, n, drRawSuf_N, List.append_nil]
    have hansL_eq : ansL = (List.range (N * drStride1 S.e n)).map
        (drR1Ans S pN pCat cW x uIn τIn) := by
      have h := drR1_ansList_eq S pN pCat cW x uIn τIn huLen
      have h' : ansL = (List.range ((if drR1EntryMode cW n uIn = 1 then 1 else 0) +
          drR1EntryKComp pN cW n uIn * drStride1 S.e n)).map (drR1Ans S pN pCat cW x uIn τIn) := h
      rw [hmd, hkC] at h'; simpa using h'
    have hinit_eq : init = (drPack8 w 0 N (if b then 1 else 0) 0 0 0 0 0, τIn) := by
      change (drPack8 w (drR1EntryMode cW n (uIn.take (16 * cW * (Nat.size n + 1))))
        (drR1EntryKComp pN cW n (uIn.take (16 * cW * (Nat.size n + 1))))
        (drR1EntryAns cW n (uIn.take (16 * cW * (Nat.size n + 1)))) 0 0 0 0 0, τIn) = _
      rw [List.take_of_length_le huLen, hmd, hkC, haE]
    obtain ⟨hbd_loop, hfin_loop⟩ := drR1_restore_loop S pN pCat cW x uIn τ₀ trail' bms hcat huLen
      hmd hkC le_rfl hbms htrN hidxB hregB hw0
      (by change (if b then 1 else 0) < 2 ^ w; split_ifs <;> omega)
    have hstep_eq : drR1StepFn S pN pCat cW x uIn τIn 0 =
        fun st r => R1.ansStep.apply x r (drR1Ans S pN pCat cW x uIn τIn r) st.1 st.2 := by
      funext st r; simp only [drR1StepFn, Nat.zero_add]; rfl
    rw [hτIn_eq, show (if (0 : ℕ) = 1 then 1 else 0) = 0 from rfl, hstep_eq] at hbd_loop hfin_loop
    refine ⟨fun t ht => ?_, ?_⟩
    · rw [hansL_eq, List.length_map, List.length_range] at ht
      rw [hansL_eq, hinit_eq, drFoldl_zipIdx_take_range
        (fun st idx b => R1.ansStep.apply x idx b st.1 st.2) _ _ ht]
      exact hbd_loop t ht
    · rw [NonAdaptiveStrongRound.exec_eq, NonAdaptiveStrongRound.processAnswers_eq]
      change (ansL.zipIdx.foldl (fun st p => R1.ansStep.apply x p.2 p.1 st.1 st.2) init) = _
      rw [hansL_eq, hinit_eq, drFoldl_zipIdx_range
        (fun st idx b => R1.ansStep.apply x idx b st.1 st.2) _ _ _]
      exact hfin_loop

end Round1Trace

end Papers.arxiv_2512_09374
