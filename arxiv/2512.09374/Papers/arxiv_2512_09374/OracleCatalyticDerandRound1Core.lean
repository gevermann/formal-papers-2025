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

public import Papers.arxiv_2512_09374.OracleCatalyticDerandBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Round 1 Core & Case-A Restoration for Two-Round Catalytic Derandomization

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

theorem oneWayBlockOpFn_restore1 {pref body hLen : ℕ} {z : List Bool}
    (h : pref + body + hLen ≤ z.length) :
    oneWayBlockOpFn (encBlockCmd (restoreSliceCmd1 pref body hLen), z) =
      applyBlockCmd (restoreSliceCmd1 pref body hLen) z :=
  oneWayBlockOpFn_delWindow (by simpa [List.length_replicate] using h)

theorem oneWayBlockOpFn_restore2 {pref off tail : ℕ} {wSlot z : List Bool}
    (h : (pref + off) + tail + wSlot.length ≤ z.length) :
    oneWayBlockOpFn (encBlockCmd (restoreSliceCmd2 pref off tail wSlot), z) =
      applyBlockCmd (restoreSliceCmd2 pref off tail wSlot) z :=
  oneWayBlockOpFn_insWindow h

theorem drR1_block_sum {i N L : ℕ} (hi : i < N) :
    i * L + L + (N - 1 - i) * L = N * L := by
  have : i + 1 + (N - 1 - i) = N := by omega
  calc i * L + L + (N - 1 - i) * L = (i + 1 + (N - 1 - i)) * L := by ring
    _ = N * L := by rw [this]

theorem drR1_ansStep_apply (e : ℕ) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x u τ : List Bool) (idx : ℕ) (bit : Bool)
    (hu : u.length ≤ 16 * cW * (Nat.size x.length + 1))
    (hidx : idx < 2 ^ drWBits cW x.length) :
    let ctx : StateCtx := (((x.length, u), (idx, bit)), τ.length)
    let sl := (τ.drop (drR1HdrOff e pN pCat cW ctx)).take (1 + drHLen e x.length)
    (derandRound1 e pN pCat cW).toStrong.ansStep.apply x idx bit u τ =
      (drR1StateCore e cW (ctx, sl),
       oneWayBlockOpFn (drR1Cmd e pN pCat cW ((x.length, u), (idx, bit)), τ)) := by
  intro ctx sl
  rw [InPlaceRoundStep.apply_eq, NonAdaptiveRound.toStrong_ansStep,
    OneWayInPlaceRoundStep.toInPlace_stateFn, OneWayInPlaceRoundStep.toInPlace_tapeFn,
    derandRound1_ansStep_stateFn, derandRound1_ansStep_tapeFn]
  dsimp only
  have htakeU : u.take (16 * cW * (Nat.size x.length + 1)) = u := List.take_of_length_le hu
  have htakeI : decFixed ((Nat.bits idx).take (4 * cW * (Nat.size x.length + 1))) = idx :=
    drTake_natBits_of_lt hidx (drWBits_le_capI cW x.length)
  have hminS : min (1 + drHLen e x.length) (drHdrCap e * (Nat.size x.length + 1)) =
      1 + drHLen e x.length := Nat.min_eq_left (one_add_drHLen_le_cap e x.length)
  simp only [ctxReadSlice_eq, htakeU, htakeI, drR1HdrLen_eq, hminS, auxReadFn_eq, auxParse_encPair,
    Option.elim_some]
  rfl

theorem drR1_nop_step (e : ℕ) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x u τ : List Bool) (idx : ℕ) (bit : Bool)
    (hu : u.length ≤ 16 * cW * (Nat.size x.length + 1))
    (hidx : idx < 2 ^ drWBits cW x.length)
    (hnop : drR1Cmd e pN pCat cW ((x.length, u), (idx, bit)) = encBlockCmd .nop) :
    let ctx : StateCtx := (((x.length, u), (idx, bit)), τ.length)
    let sl := (τ.drop (drR1HdrOff e pN pCat cW ctx)).take (1 + drHLen e x.length)
    (derandRound1 e pN pCat cW).toStrong.ansStep.apply x idx bit u τ =
      (drR1StateCore e cW (ctx, sl), τ) := by
  intro ctx sl
  rw [drR1_ansStep_apply e pN pCat cW x u τ idx bit hu hidx, hnop, oneWayBlockOpFn_nop]

/-- Oracle answer function for Round 1 queries on `(S, x, uIn, τIn)`. -/
@[expose] noncomputable def drR1Ans (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x uIn τIn : List Bool) (idx : ℕ) : Bool :=
  let _ := Classical.propDecidable
  let n := x.length
  let uCap := uIn.take (16 * cW * (Nat.size n + 1))
  let q := encPair (encPair encBits encBits) encBits
    ((x, drR1QMeta S.e cW (((n, uCap), τIn.length), idx)),
     (τIn.drop (drR1QOff S.e pN pCat cW (((n, uCap), τIn.length), idx))).take
       (drR1QLen S.e cW (((n, uCap), τIn.length), idx)))
  decide (q ∈ derandOracle S)

theorem drR1Ans_eq (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x uIn τIn : List Bool) (idx : ℕ) :
    drR1Ans S pN pCat cW x uIn τIn idx =
      (let n := x.length
      let uCap := uIn.take (16 * cW * (Nat.size n + 1))
      let q := encPair (encPair encBits encBits) encBits
        ((x, drR1QMeta S.e cW (((n, uCap), τIn.length), idx)),
         (τIn.drop (drR1QOff S.e pN pCat cW (((n, uCap), τIn.length), idx))).take
           (drR1QLen S.e cW (((n, uCap), τIn.length), idx)))
      @decide (q ∈ derandOracle S) (Classical.propDecidable _)) := rfl

theorem drR1_ansList_eq (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x uIn τIn : List Bool) (hu : uIn.length ≤ 16 * cW * (Nat.size x.length + 1)) :
    let n := x.length
    let pref := if drR1EntryMode cW n uIn = 1 then 1 else 0
    let kComp := drR1EntryKComp pN cW n uIn
    ((derandRound1 S.e pN pCat cW).toStrong.qGen ((x, uIn), τIn)).map
        (fun q => @decide (q ∈ derandOracle S) (Classical.propDecidable _)) =
      (List.range (pref + kComp * drStride1 S.e n)).map (drR1Ans S pN pCat cW x uIn τIn) := by
  intro n pref kComp
  have htk : uIn.take (16 * cW * (Nat.size x.length + 1)) = uIn := List.take_of_length_le hu
  rw [NonAdaptiveRound.toStrong_qGen, derandRound1_qGen, sliceQueryList_eq]
  dsimp only; rw [drR1QCount_eq]
  rw [List.map_map, htk]
  refine List.map_congr_left fun _ _ => ?_
  dsimp only [Function.comp_def, drR1Ans]
  rw [htk]

theorem drR1Ans_qHard (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x uIn τ₀ trail : List Bool) (bms : ℕ → DrBlockMode) {kComp : ℕ}
    (hu : uIn.length ≤ 16 * cW * (Nat.size x.length + 1))
    (hmd : drR1EntryMode cW x.length uIn = 1)
    (hkC : drR1EntryKComp pN cW x.length uIn = kComp)
    (hcat : drBaseOff S.e pN pCat x.length + pN.eval x.length * drL S.e x.length = τ₀.length)
    (hk : kComp < pN.eval x.length)
    (hbms : ∀ i < kComp, IsDrCompressed S.e x.length
      (drBlkT (drBaseOff S.e pN pCat x.length) S.e x.length τ₀ i)
      (drBlkW (drBaseOff S.e pN pCat x.length) S.e x.length τ₀ i) (bms i)) :
    let n := x.length
    let base := drBaseOff S.e pN pCat n
    let N := pN.eval n
    let τIn := drCompPref base S.e n τ₀ bms kComp ++ drRawSuf base N (drL S.e n) τ₀ kComp ++ trail
    let T := drBlkT base S.e n τ₀ kComp
    drR1Ans S pN pCat cW x uIn τIn 0 = true ↔
      ∃ y : List Bool, y.length = S.q.eval n ∧
        seedDecider (fun (u : (List Bool × List Bool) × List Bool) => S.W (u.1.1, u.1.2 ++ u.2))
          (fun _ => nwGenSTV 81 (drB S.e n) T (drSeed S.e n) (drTau S.e n - 1) (S.p.eval n))
          (fun _ => drSeed S.e n) (x, y) = true := by
  classical
  intro n base N τIn T
  have htk : uIn.take (16 * cW * (Nat.size n + 1)) = uIn := List.take_of_length_le hu
  have hcat' : base + N * drL S.e n = τ₀.length := hcat
  have hsl : (τIn.drop (base + kComp * drL' S.e n)).take (drLT S.e n) = T :=
    drop_take_drBlkT_of_compPref (by omega) hk hbms
  unfold drR1Ans; dsimp only
  rw [decide_eq_true_eq, drR1QMeta_eq, drR1QOff_eq, drR1QLen_eq]; dsimp only
  rw [htk, hmd, hkC, ite_eq_left rfl, ite_eq_left (by omega : 0 < 1),
    ite_eq_left (by omega : 0 < 1), ite_eq_left (by omega : 0 < 1), hsl]
  exact mem_derandOracle_qHard S x T

/-- Phases 1–3 scan sub-lemma of `drR1_restore_block_caseA`. -/
private theorem drR1_caseA_scan (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x uIn τ₀ trail0 trailCur : List Bool) (bms : ℕ → DrBlockMode)
    {md kComp ans s j : ℕ}
    (hcat : drBaseOff S.e pN pCat x.length + pN.eval x.length * drL S.e x.length = τ₀.length)
    (huIn : uIn.length ≤ 16 * cW * (Nat.size x.length + 1))
    (hmdE : drR1EntryMode cW x.length uIn = md)
    (hkCE : drR1EntryKComp pN cW x.length uIn = kComp)
    (hkN : kComp ≤ pN.eval x.length) (hs : s < kComp)
    (hbms : ∀ t < kComp, IsDrCompressed S.e x.length
      (drBlkT (drBaseOff S.e pN pCat x.length) S.e x.length τ₀ t)
      (drBlkW (drBaseOff S.e pN pCat x.length) S.e x.length τ₀ t) (bms t))
    (hbm_eq : bms (kComp - 1 - s) = .caseA j)
    (htr0 : trail0.length = kComp)
    (htrCur : trailCur.length = kComp - s)
    (hidxB : 1 + pN.eval x.length * drStride1 S.e x.length < 2 ^ drWBits cW x.length)
    (hregB : drWMax S.e x.length + drM S.e x.length + pN.eval x.length + 16 <
      2 ^ drWBits cW x.length)
    (hmdB : md < 2 ^ drWBits cW x.length) (hansB : ans < 2 ^ drWBits cW x.length) :
    let n := x.length
    let w := drWBits cW n
    let base := drBaseOff S.e pN pCat n
    let N := pN.eval n
    let s1 := drStride1 S.e n
    let pref := if md = 1 then 1 else 0
    let i := kComp - 1 - s
    let τIn := drCompPref base S.e n τ₀ bms kComp ++ drRawSuf base N (drL S.e n) τ₀ kComp ++ trail0
    let τCur := drCompPref base S.e n τ₀ bms (i + 1) ++ drRawSuf base N (drL S.e n) τ₀ (i + 1) ++
      trailCur
    let u0 := drPack8 w md kComp ans 0 0 0 0 0
    let stepFn := fun (st : List Bool × List Bool) (r : ℕ) =>
      (derandRound1 S.e pN pCat cW).toStrong.ansStep.apply x (pref + s * s1 + r)
        (drR1Ans S pN pCat cW x uIn τIn (pref + s * s1 + r)) st.1 st.2
    ∃ w0 w1 : ℕ, w0 ≤ drWMax S.e n ∧ w1 ≤ drWMax S.e n ∧
      blockWeightAt (drBW S.e n) (drBlkW base S.e n τ₀ i) j = w1 - w0 ∧
      (∀ r ≤ s1 - 2, ((List.range r).foldl stepFn (u0, τCur)).1.length ≤
        16 * cW * (Nat.size n + 1)) ∧
      (List.range (s1 - 2)).foldl stepFn (u0, τCur) =
        (drPack8 w md kComp ans 1 (w0 + 1) (w1 + 1) j 0, τCur) := by
  classical
  intro n w base N s1 pref i τIn τCur u0 stepFn
  let m := drM S.e n
  let wMax := drWMax S.e n
  let hLen := drHLen S.e n
  let B := drBW S.e n
  let LT := drLT S.e n
  let LW := drLW S.e n
  let L := drL S.e n
  let L' := drL' S.e n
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
    simp only [τCur, List.length_append, hp1, hsufLen_i1, htrCur]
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
        (drRawSuf base N (drL S.e n) τ₀ kComp ++ trail0) := by simp [τIn, List.append_assoc]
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
    dsimp only [drR1Ans]
    rw [htkU, hqSlice r hr]
    apply congrArg (fun m' => decide (encPair (encPair encBits encBits) encBits
      ((x, m'), drCBlk base S.e n τ₀ i (bms i)) ∈ derandOracle S))
    rw [drR1QMeta_eq]; dsimp only
    have hpref_def : (if md = 1 then 1 else 0) = pref := rfl
    rw [hmdE, hpref_def, ite_eq_right (by omega : ¬ pref + s * s1 + r < pref), hmod_r r hr]
  have hbm_i := hbms i hi_lt
  rw [hbm_eq] at hbm_i
  obtain ⟨hj, wMin, hwMin_le, hwMin_t, hwMin_f⟩ := hbm_i
  have hj' : j < m := hj
  have hj_pow : j < 2 ^ hLen := hj.trans (drM_lt_two_pow_hLen S.e n)
  have hW_j : (j + 1) * B ≤ (drBlkW base S.e n τ₀ i).length := by
    rw [hW_len]; dsimp only [LW]; rw [drLW_eq]; exact Nat.mul_le_mul_right _ hj
  obtain ⟨wMin', ⟨C0, hC0L, hC0Can, hwm'⟩, hwm'_le, _, hthresh⟩ :=
    minWeight_iso_or_threshold (m := m) (B := B) (W := drBlkW base S.e n τ₀ i)
      (P := fun C => derandCanonCert S.e n (drBlkT base S.e n τ₀ i) C = true)
      (by rw [hW_len]; rfl) (let ⟨C, hCL, hCan, _, _⟩ := hwMin_t; ⟨C, hCL, hCan⟩)
  have hwm_eq : wMin' = wMin := by
    obtain ⟨Ct, hCtL, hCtCan, _, hCtw⟩ := hwMin_t
    have h1 := hwm'_le Ct hCtL hCtCan
    have h2 := hwMin_le C0 hC0L hC0Can
    dsimp only [m, B, base, n] at h1 hwm'
    omega
  subst hwm_eq
  obtain ⟨w0, w1, hw0_ex, hw0_le, hw1_ex, hw1_le, hw1_eq, hw0_add, hdiff⟩ :=
    hthresh j hj hwMin_t hwMin_f
  have hw0_max : w0 ≤ wMax := by
    obtain ⟨C, _, _, _, hwC⟩ := hw0_ex
    exact hwC ▸ drWeightSum_le_drWMax S.e n _ _
  have hw1_max : w1 ≤ wMax := by
    obtain ⟨C, _, _, _, hwC⟩ := hw1_ex
    exact hwC ▸ drWeightSum_le_drWMax S.e n _ _
  have hq4_iff : ∀ r ≤ wMax,
      drR1Ans S pN pCat cW x uIn τIn (pref + s * s1 + r) = true ↔ w0 ≤ r := fun r hr => by
    rw [hans_at r (by omega), ite_eq_left (by omega), decide_eq_true_eq, hbm_eq]
    have h4 := mem_derandOracle_q4 S x (drBlkT base S.e n τ₀ i) (drBlkW base S.e n τ₀ i)
      (wBound := r) hj_pow hT_len hW_j
    dsimp only at h4
    rw [drCBlk_caseA]
    change encDerandQuery ((x, (5, r, 0)), _) ∈ derandOracle S ↔ _
    rw [h4]
    constructor
    · rintro ⟨C, hCL, hCan, hCj, hle⟩
      exact (hw0_le C hCL hCan hCj).trans hle
    · intro hle
      obtain ⟨C, hCL, hCan, hCj, heq⟩ := hw0_ex
      exact ⟨C, hCL, hCan, hCj, heq.le.trans hle⟩
  have hq5_iff : ∀ k ≤ wMax,
      drR1Ans S pN pCat cW x uIn τIn (pref + s * s1 + (wMax + 1 + k)) = true ↔
        w1 ≤ k := fun k hk => by
    rw [hans_at (wMax + 1 + k) (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show wMax + 1 + k - (wMax + 1) = k by omega, decide_eq_true_eq, hbm_eq]
    have h5 := mem_derandOracle_q5 S x (drBlkT base S.e n τ₀ i) (drBlkW base S.e n τ₀ i)
      (wBound := k) hj_pow hT_len hW_j
    dsimp only at h5
    rw [drCBlk_caseA]
    change encDerandQuery ((x, (6, k, 0)), _) ∈ derandOracle S ↔ _
    rw [h5]
    constructor
    · rintro ⟨C, hCL, hCan, hCj, hle⟩
      exact (hw1_le C hCL hCan hCj).trans hle
    · intro hle
      obtain ⟨C, hCL, hCan, hCj, heq⟩ := hw1_ex
      exact ⟨C, hCL, hCan, hCj, heq.le.trans hle⟩
  -- Header decoding on `r = 0`.
  have hhdrA : (drCBlk base S.e n τ₀ i (.caseA j)).take (1 + hLen) =
      true :: encFixed hLen j := by
    rw [drCBlk_caseA]
    have h1 : (true :: encFixed hLen j).length = 1 + hLen := by simp [length_encFixed]; omega
    simp only [List.append_assoc]
    rw [← h1, List.take_left]
  -- Phase 1 (`r = 0 .. wMax`): latch `r4 = w0 + 1` (with `isA = 1`, `hdrJ = j`).
  have hph1 : ∀ d ≤ wMax + 1, 1 ≤ d →
      (List.range d).foldl stepFn (u0, τCur) =
        (drPack8 w md kComp ans 1 (if w0 < d then w0 + 1 else 0) 0 j 0, τCur) := by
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
        dsimp only [stepFn]
        rw [drR1_nop_step S.e pN pCat cW x u0 τCur (pref + s * s1 + 0) _ (drPack8_len_le ..)
          (hidx_lt 0 hs1_pos) hnop]
        refine Prod.ext ?_ rfl
        have hoff0 : drR1HdrOff S.e pN pCat cW
            (((n, u0), (pref + s * s1 + 0, drR1Ans S pN pCat cW x uIn τIn (pref + s * s1 + 0))),
              τCur.length) = base + i * L' := by
          rw [drR1HdrOff_eq]; dsimp only [u0]
          rw [drGetReg_pack8_0 hmdB, drGetReg_pack8_1 hkB, hdiv_r 0 hs1_pos]
        rw [drR1StateCore_eq]; dsimp only
        rw [hoff0, hhdr_eq, hbm_eq, hhdrA, drGetReg_pack8_0 hmdB, drGetReg_pack8_1 hkB,
          drGetReg_pack8_2 hansB, ite_eq_right (by omega : ¬ pref + s * s1 + 0 < pref),
          hmod_r 0 hs1_pos, ite_eq_left rfl]
        simp only [List.getD_cons_zero, ↓reduceIte, List.drop_succ_cons, List.drop_zero,
          decFixed_encFixed hj_pow]
        by_cases hw0_0 : w0 = 0
        · have hq0 : drR1Ans S pN pCat cW x uIn τIn (pref + s * s1 + 0) = true :=
            (hq4_iff 0 (Nat.zero_le _)).mpr (by omega)
          rw [hq0, ite_eq_left (by simp), ite_eq_left (by omega), hw0_0]
        · have hq0 : drR1Ans S pN pCat cW x uIn τIn (pref + s * s1 + 0) = false := by
            rw [Bool.eq_false_iff]; intro ht
            have := (hq4_iff 0 (Nat.zero_le _)).mp ht; omega
          rw [hq0, ite_eq_right (by simp), ite_eq_right (by omega)]
      · rw [drFoldl_range_succ, ih (by omega) (by omega)]
        set r4p := if w0 < d then w0 + 1 else 0
        set uP := drPack8 w md kComp ans 1 r4p 0 j 0
        have hr4B : r4p < 2 ^ w := by dsimp [r4p]; split_ifs <;> omega
        have hjB : j < 2 ^ w := by omega
        have hnop : drR1Cmd S.e pN pCat cW
            ((n, uP), (pref + s * s1 + d, drR1Ans S pN pCat cW x uIn τIn (pref + s * s1 + d))) =
            encBlockCmd .nop := by
          rw [drR1Cmd_eq]; dsimp only [uP]
          rw [drGetReg_pack8_0 hmdB, ite_eq_right (by omega : ¬ pref + s * s1 + d < pref),
            hmod_r d (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega)]
        dsimp only [stepFn]
        rw [drR1_nop_step S.e pN pCat cW x uP τCur (pref + s * s1 + d) _ (drPack8_len_le ..)
          (hidx_lt d (by omega)) hnop]
        refine Prod.ext ?_ rfl
        rw [drR1StateCore_eq]; dsimp only
        rw [drGetReg_pack8_0 hmdB, drGetReg_pack8_1 hkB, drGetReg_pack8_2 hansB,
          drGetReg_pack8_3 h1B, drGetReg_pack8_4 hr4B, drGetReg_pack8_5 hw0,
          drGetReg_pack8_6 hjB, ite_eq_right (by omega : ¬ pref + s * s1 + d < pref),
          hmod_r d (by omega), ite_eq_right hd0, ite_eq_left (by omega : d < wMax + 1)]
        by_cases hlt : w0 < d
        · have hr4ne : r4p ≠ 0 := by dsimp [r4p]; rw [ite_eq_left hlt]; omega
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          simp [r4p, hlt]; rfl
        · by_cases heq : w0 = d
          · have hr4z : r4p = 0 := by dsimp [r4p]; rw [ite_eq_right hlt]
            have hqd : drR1Ans S pN pCat cW x uIn τIn (pref + s * s1 + d) = true :=
              (hq4_iff d (by omega)).mpr (by omega)
            rw [hqd, ite_eq_left ⟨rfl, hr4z, rfl⟩, ite_eq_left (by omega), heq]
          · have hqd : drR1Ans S pN pCat cW x uIn τIn (pref + s * s1 + d) = false := by
              rw [Bool.eq_false_iff]; intro ht
              have := (hq4_iff d (by omega)).mp ht; omega
            rw [hqd, ite_eq_right (by simp), ite_eq_right (by omega)]
            simp [r4p, hlt]; rfl
  have hfold_p1 : (List.range (wMax + 1)).foldl stepFn (u0, τCur) =
      (drPack8 w md kComp ans 1 (w0 + 1) 0 j 0, τCur) := by
    rw [hph1 (wMax + 1) le_rfl (by omega), ite_eq_left (by omega)]
  -- Phase 2 (`r = wMax + 1 .. 2 * wMax + 1`): latch `r5 = w1 + 1`.
  have hph2 : ∀ d ≤ wMax + 1,
      (List.range d).foldl (fun st k => stepFn st (wMax + 1 + k))
        (drPack8 w md kComp ans 1 (w0 + 1) 0 j 0, τCur) =
        (drPack8 w md kComp ans 1 (w0 + 1) (if w1 < d then w1 + 1 else 0) j 0, τCur) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      rw [drFoldl_range_succ, ih (by omega)]
      set r5p := if w1 < d then w1 + 1 else 0
      set uP := drPack8 w md kComp ans 1 (w0 + 1) r5p j 0
      have hr4B : w0 + 1 < 2 ^ w := by omega
      have hr5B : r5p < 2 ^ w := by dsimp [r5p]; split_ifs <;> omega
      have hjB : j < 2 ^ w := by omega
      set r := wMax + 1 + d
      have hnop : drR1Cmd S.e pN pCat cW
          ((n, uP), (pref + s * s1 + r, drR1Ans S pN pCat cW x uIn τIn (pref + s * s1 + r))) =
          encBlockCmd .nop := by
        rw [drR1Cmd_eq]; dsimp only [uP]
        rw [drGetReg_pack8_0 hmdB, ite_eq_right (by omega : ¬ pref + s * s1 + r < pref),
          hmod_r r (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega)]
      dsimp only [stepFn]
      rw [drR1_nop_step S.e pN pCat cW x uP τCur (pref + s * s1 + r) _ (drPack8_len_le ..)
        (hidx_lt r (by omega)) hnop]
      refine Prod.ext ?_ rfl
      rw [drR1StateCore_eq]; dsimp only
      rw [drGetReg_pack8_0 hmdB, drGetReg_pack8_1 hkB, drGetReg_pack8_2 hansB,
        drGetReg_pack8_3 h1B, drGetReg_pack8_4 hr4B, drGetReg_pack8_5 hr5B,
        drGetReg_pack8_6 hjB, ite_eq_right (by omega : ¬ pref + s * s1 + r < pref),
        hmod_r r (by omega), ite_eq_right (by omega : r ≠ 0),
        ite_eq_right (by omega : ¬ r < wMax + 1), ite_eq_left (by omega : r < 2 * (wMax + 1)),
        show r - (wMax + 1) = d by omega]
      by_cases hlt : w1 < d
      · have hr5ne : r5p ≠ 0 := by dsimp [r5p]; rw [ite_eq_left hlt]; omega
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        simp [r5p, hlt]; rfl
      · by_cases heq : w1 = d
        · have hr5z : r5p = 0 := by dsimp [r5p]; rw [ite_eq_right hlt]
          have hqd : drR1Ans S pN pCat cW x uIn τIn (pref + s * s1 + r) = true :=
            (hq5_iff d (by omega)).mpr (by omega)
          rw [hqd, ite_eq_left ⟨rfl, hr5z, rfl⟩, ite_eq_left (by omega), heq]
        · have hqd : drR1Ans S pN pCat cW x uIn τIn (pref + s * s1 + r) = false := by
            rw [Bool.eq_false_iff]; intro ht
            have := (hq5_iff d (by omega)).mp ht; omega
          rw [hqd, ite_eq_right (by simp), ite_eq_right (by omega)]
          simp [r5p, hlt]; rfl
  set uA := drPack8 w md kComp ans 1 (w0 + 1) (w1 + 1) j 0
  have hw0B : w0 + 1 < 2 ^ w := by omega
  have hw1B : w1 + 1 < 2 ^ w := by omega
  have hjB : j < 2 ^ w := by omega
  have hfold_p2 : (List.range (2 * (wMax + 1))).foldl stepFn (u0, τCur) = (uA, τCur) := by
    rw [show 2 * (wMax + 1) = (wMax + 1) + (wMax + 1) by omega, drFoldl_range_add, hfold_p1,
      hph2 (wMax + 1) le_rfl, ite_eq_left (by omega)]
  -- Phase 3 (`m + 2` Case-B eval queries): all no-ops since `isA = 1 ≠ 0`.
  have hph3 : ∀ d ≤ m + 2,
      (List.range d).foldl (fun st k => stepFn st (2 * (wMax + 1) + k)) (uA, τCur) =
        (uA, τCur) := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      rw [drFoldl_range_succ, ih (by omega)]
      set r := 2 * (wMax + 1) + d
      have hnop : drR1Cmd S.e pN pCat cW
          ((n, uA), (pref + s * s1 + r, drR1Ans S pN pCat cW x uIn τIn (pref + s * s1 + r))) =
          encBlockCmd .nop := by
        rw [drR1Cmd_eq]; dsimp only [uA]
        rw [drGetReg_pack8_0 hmdB, drGetReg_pack8_3 h1B,
          ite_eq_right (by omega : ¬ pref + s * s1 + r < pref), hmod_r r (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      dsimp only [stepFn]
      rw [drR1_nop_step S.e pN pCat cW x uA τCur (pref + s * s1 + r) _ (drPack8_len_le ..)
        (hidx_lt r (by omega)) hnop]
      refine Prod.ext ?_ rfl
      rw [drR1StateCore_eq]; dsimp only
      rw [drGetReg_pack8_0 hmdB, drGetReg_pack8_1 hkB, drGetReg_pack8_2 hansB,
        drGetReg_pack8_3 h1B, drGetReg_pack8_4 hw0B, drGetReg_pack8_5 hw1B,
        drGetReg_pack8_6 hjB, ite_eq_right (by omega : ¬ pref + s * s1 + r < pref),
        hmod_r r (by omega), ite_eq_right (by omega : r ≠ 0),
        ite_eq_right (by omega : ¬ r < wMax + 1), ite_eq_right (by omega : ¬ r < 2 * (wMax + 1)),
        ite_eq_left (by omega : r < 2 * (wMax + 1) + (m + 2)),
        ite_eq_right (by omega), ite_eq_right (by omega)]
  have hfold_p3 : (List.range (s1 - 2)).foldl stepFn (u0, τCur) = (uA, τCur) := by
    rw [show s1 - 2 = 2 * (wMax + 1) + (m + 2) by omega, drFoldl_range_add, hfold_p2,
      hph3 (m + 2) le_rfl]
  refine ⟨w0, w1, hw0_max, hw1_max, hdiff, fun r hr => ?_, hfold_p3⟩
  by_cases h0 : r = 0
  · subst h0; exact drPack8_len_le ..
  · by_cases h1 : r ≤ wMax + 1
    · rw [hph1 r h1 (by omega)]; exact drPack8_len_le ..
    · by_cases h2 : r ≤ 2 * (wMax + 1)
      · rw [show r = (wMax + 1) + (r - (wMax + 1)) by omega, drFoldl_range_add, hfold_p1,
          hph2 (r - (wMax + 1)) (by omega)]
        exact drPack8_len_le ..
      · rw [show r = 2 * (wMax + 1) + (r - 2 * (wMax + 1)) by omega, drFoldl_range_add,
          hfold_p2, hph3 (r - 2 * (wMax + 1)) (by omega)]
        exact drPack8_len_le ..

/-- Case A (`bms i = .caseA j`) sub-lemma of `drR1_restore_block`. -/
theorem drR1_restore_block_caseA (S : DerandOracleSpec) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x uIn τ₀ trail0 trailCur : List Bool) (bms : ℕ → DrBlockMode)
    {md kComp ans s j : ℕ}
    (hcat : drBaseOff S.e pN pCat x.length + pN.eval x.length * drL S.e x.length = τ₀.length)
    (huIn : uIn.length ≤ 16 * cW * (Nat.size x.length + 1))
    (hmdE : drR1EntryMode cW x.length uIn = md)
    (hkCE : drR1EntryKComp pN cW x.length uIn = kComp)
    (hkN : kComp ≤ pN.eval x.length) (hs : s < kComp)
    (hbms : ∀ t < kComp, IsDrCompressed S.e x.length
      (drBlkT (drBaseOff S.e pN pCat x.length) S.e x.length τ₀ t)
      (drBlkW (drBaseOff S.e pN pCat x.length) S.e x.length τ₀ t) (bms t))
    (hbm_eq : bms (kComp - 1 - s) = .caseA j)
    (htr0 : trail0.length = kComp)
    (htrCur : trailCur.length = kComp - s)
    (hidxB : 1 + pN.eval x.length * drStride1 S.e x.length < 2 ^ drWBits cW x.length)
    (hregB : drWMax S.e x.length + drM S.e x.length + pN.eval x.length + 16 <
      2 ^ drWBits cW x.length)
    (hmdB : md < 2 ^ drWBits cW x.length) (hansB : ans < 2 ^ drWBits cW x.length) :
    let n := x.length
    let w := drWBits cW n
    let base := drBaseOff S.e pN pCat n
    let N := pN.eval n
    let s1 := drStride1 S.e n
    let pref := if md = 1 then 1 else 0
    let i := kComp - 1 - s
    let τIn := drCompPref base S.e n τ₀ bms kComp ++ drRawSuf base N (drL S.e n) τ₀ kComp ++ trail0
    let τCur := drCompPref base S.e n τ₀ bms (i + 1) ++ drRawSuf base N (drL S.e n) τ₀ (i + 1) ++
      trailCur
    let u0 := drPack8 w md kComp ans 0 0 0 0 0
    let stepFn := fun (st : List Bool × List Bool) (r : ℕ) =>
      (derandRound1 S.e pN pCat cW).toStrong.ansStep.apply x (pref + s * s1 + r)
        (drR1Ans S pN pCat cW x uIn τIn (pref + s * s1 + r)) st.1 st.2
    (∀ r ≤ s1, ((List.range r).foldl stepFn (u0, τCur)).1.length ≤ 16 * cW * (Nat.size n + 1)) ∧
    (List.range s1).foldl stepFn (u0, τCur) =
      (u0, drCompPref base S.e n τ₀ bms i ++ drRawSuf base N (drL S.e n) τ₀ i ++
        trailCur.drop 1) := by
  classical
  intro n w base N s1 pref i τIn τCur u0 stepFn
  let m := drM S.e n
  let wMax := drWMax S.e n
  let hLen := drHLen S.e n
  let B := drBW S.e n
  let LT := drLT S.e n
  let LW := drLW S.e n
  let L := drL S.e n
  let L' := drL' S.e n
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
    simp only [τCur, List.length_append, hp1, hsufLen_i1, htrCur]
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
  have hbm_i := hbms i hi_lt
  rw [hbm_eq] at hbm_i
  obtain ⟨hj, -⟩ := hbm_i
  obtain ⟨w0, w1, hw0_max, hw1_max, hdiff, hbd_scan, hfold_p3⟩ :=
    drR1_caseA_scan S pN pCat cW x uIn τ₀ trail0 trailCur bms hcat huIn hmdE hkCE hkN hs hbms
      hbm_eq htr0 htrCur hidxB hregB hmdB hansB
  set uA := drPack8 w md kComp ans 1 (w0 + 1) (w1 + 1) j 0
  have hw0_max' : w0 ≤ wMax := hw0_max
  have hw1_max' : w1 ≤ wMax := hw1_max
  have hj' : j < m := hj
  have hw0B : w0 + 1 < 2 ^ w := by omega
  have hw1B : w1 + 1 < 2 ^ w := by omega
  have hjB : j < 2 ^ w := by omega
  -- Restoration trigger steps `s1 - 2` and `s1 - 1` via `restoreSlice_spec`.
  have hoff_le : LT + j * B + B ≤ (drBlk base L τ₀ i).length := by
    rw [hblk_len]
    have : (j + 1) * B ≤ LW := by dsimp only [LW]; rw [drLW_eq]; exact Nat.mul_le_mul_right _ hj
    have : (j + 1) * B = j * B + B := by ring
    dsimp only [L]; rw [drL_eq]; omega
  have hrestA := restoreSlice_spec (pref := drCompPref base S.e n τ₀ bms i)
    (blk := drBlk base L τ₀ i) (suf := drRawSuf base N L τ₀ (i + 1)) (trail' := trailCur)
    (off := LT + j * B) (B := B) (hLen := 1 + hLen) (Δ := 1)
    (hdr := true :: encFixed hLen j) (by simp [length_encFixed]; omega)
    (by dsimp only [B]; rw [drBW_eq]; omega) hoff_le (by omega)
  have hcblkA_eq : (true :: encFixed hLen j) ++ (drBlk base L τ₀ i).take (LT + j * B) ++
      (drBlk base L τ₀ i).drop (LT + j * B + B) = drCBlk base S.e n τ₀ i (.caseA j) := by
    have htA : (drBlk base L τ₀ i).take (LT + j * B) =
        drBlkT base S.e n τ₀ i ++ (drBlkW base S.e n τ₀ i).take (j * B) := by
      rw [drBlk_eq_T_append_W, List.take_append, hT_len, List.take_of_length_le (by omega),
        Nat.add_sub_cancel_left]
    have hdA : (drBlk base L τ₀ i).drop (LT + j * B + B) =
        (drBlkW base S.e n τ₀ i).drop ((j + 1) * B) := by
      rw [drBlk_eq_T_append_W, List.drop_append, hT_len, List.drop_of_length_le (by omega),
        List.nil_append, show LT + j * B + B - LT = (j + 1) * B by
          have : (j + 1) * B = j * B + B := by ring
          omega]
    rw [htA, hdA]; dsimp only [hLen, B]; simp only [drCBlk_caseA, List.append_assoc]
  have hwSlot_eq : ((drBlk base L τ₀ i).drop (LT + j * B)).take B =
      encFixed B ((w1 + 1) - (w0 + 1)) := by
    have hd : (drBlk base L τ₀ i).drop (LT + j * B) =
        (drBlkW base S.e n τ₀ i).drop (j * B) := by
      rw [drBlk_eq_T_append_W, List.drop_append, hT_len, List.drop_of_length_le (by omega),
        List.nil_append, Nat.add_sub_cancel_left]
    rw [hd, show (w1 + 1) - (w0 + 1) = w1 - w0 by omega, ← hdiff]
    rw [blockWeightAt_eq]
    have hlen_w : (((drBlkW base S.e n τ₀ i).drop (j * B)).take B).length = B := by
      rw [List.length_take, List.length_drop, hW_len]
      have : (j + 1) * B ≤ LW := by dsimp only [LW]; rw [drLW_eq]; exact Nat.mul_le_mul_right _ hj
      have : (j + 1) * B = j * B + B := by ring
      omega
    have he := encFixed_decFixed (((drBlkW base S.e n τ₀ i).drop (j * B)).take B)
    rw [hlen_w] at he
    exact he.symm
  have hsub_LW : L - (LT + j * B + B) = LW - (j + 1) * B := by
    have : (j + 1) * B = j * B + B := by ring
    dsimp only [L]; rw [drL_eq]; omega
  have hτCur_split : τCur = drCompPref base S.e n τ₀ bms i ++
      drCBlk base S.e n τ₀ i (.caseA j) ++ drRawSuf base N L τ₀ (i + 1) ++ trailCur := by
    dsimp only [τCur, L]
    rw [drCompPref_succ, hbm_eq]
  set τ1 := applyBlockCmd (restoreSliceCmd1 (base + i * L') ((L - B) + (N - 1 - i) * L)
    (1 + hLen)) τCur
  have hstep_m2 : stepFn (uA, τCur) (s1 - 2) = (uA, τ1) := by
    set r := s1 - 2
    dsimp only [stepFn]
    rw [drR1_ansStep_apply S.e pN pCat cW x uA τCur (pref + s * s1 + r) _ (drPack8_len_le ..)
      (hidx_lt r (by omega))]
    refine Prod.ext ?_ ?_
    · rw [drR1StateCore_eq]; dsimp only
      rw [drGetReg_pack8_0 hmdB, drGetReg_pack8_1 hkB, drGetReg_pack8_2 hansB,
        drGetReg_pack8_3 h1B, drGetReg_pack8_4 hw0B, drGetReg_pack8_5 hw1B,
        drGetReg_pack8_6 hjB, ite_eq_right (by omega : ¬ pref + s * s1 + r < pref),
        hmod_r r (by omega), ite_eq_right (by omega : r ≠ 0),
        ite_eq_right (by omega : ¬ r < wMax + 1), ite_eq_right (by omega : ¬ r < 2 * (wMax + 1)),
        ite_eq_right (by omega : ¬ r < 2 * (wMax + 1) + (m + 2)), ite_eq_left rfl]
    · have hcmd : drR1Cmd S.e pN pCat cW
        ((n, uA), (pref + s * s1 + r, drR1Ans S pN pCat cW x uIn τIn (pref + s * s1 + r))) =
          encBlockCmd (restoreSliceCmd1 (base + i * L') ((L - B) + (N - 1 - i) * L)
            (1 + hLen)) := by
        rw [drR1Cmd_eq]; dsimp only [uA]
        rw [drGetReg_pack8_0 hmdB, drGetReg_pack8_1 hkB, drGetReg_pack8_3 h1B,
          ite_eq_right (by omega : ¬ pref + s * s1 + r < pref), hdiv_r r (by omega),
          hmod_r r (by omega), ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left rfl]
      rw [hcmd]
      have hbd1 : (base + i * L') + ((L - B) + (N - 1 - i) * L) + (1 + hLen) ≤ τCur.length := by
        rw [hτCur_len]
        have h1 : i * L' ≤ i * L := Nat.mul_le_mul_left i (by omega)
        have h2 := drR1_block_sum (L := L) (show i < N by omega)
        have hbw : B = hLen + 2 := rfl
        have hbw_le : B ≤ L := (Nat.le_mul_of_pos_left _ hm_pos).trans (Nat.le_add_left _ _)
        omega
      rw [oneWayBlockOpFn_restore1 (pref := base + i * L')
        (body := (L - B) + (N - 1 - i) * L) (hLen := 1 + hLen) (z := τCur) hbd1]
  have hstep_m1 : stepFn (uA, τ1) (s1 - 1) =
      (u0, applyBlockCmd (restoreSliceCmd2 (base + i * L') (LT + j * B)
        ((LW - (j + 1) * B) + (N - 1 - i) * L) (encFixed B ((w1 + 1) - (w0 + 1)))) τ1) := by
    set r := s1 - 1
    dsimp only [stepFn]
    rw [drR1_ansStep_apply S.e pN pCat cW x uA τ1 (pref + s * s1 + r) _ (drPack8_len_le ..)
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
        ((n, uA), (pref + s * s1 + r, drR1Ans S pN pCat cW x uIn τIn (pref + s * s1 + r))) =
          encBlockCmd (restoreSliceCmd2 (base + i * L') (LT + j * B)
            ((LW - (j + 1) * B) + (N - 1 - i) * L) (encFixed B ((w1 + 1) - (w0 + 1)))) := by
        rw [drR1Cmd_eq]; dsimp only [uA]
        rw [drGetReg_pack8_0 hmdB, drGetReg_pack8_1 hkB, drGetReg_pack8_3 h1B,
          drGetReg_pack8_4 hw0B, drGetReg_pack8_5 hw1B, drGetReg_pack8_6 hjB,
          ite_eq_right (by omega : ¬ pref + s * s1 + r < pref), hdiv_r r (by omega),
          hmod_r r (by omega), ite_eq_right (by omega), ite_eq_right (by omega : ¬ r = s1 - 2),
          ite_eq_left rfl, ite_eq_left rfl]
      rw [hcmd]
      have hbd2 : (base + i * L' + (LT + j * B)) + ((LW - (j + 1) * B) + (N - 1 - i) * L) +
          (encFixed B ((w1 + 1) - (w0 + 1))).length ≤ τ1.length := by
        rw [length_applyBlockCmd, hτCur_len, length_encFixed]
        have h1 : i * L' ≤ i * L := Nat.mul_le_mul_left i (by omega)
        have h2 := drR1_block_sum (L := L) (show i < N by omega)
        have h3 : (j + 1) * B ≤ LW := Nat.mul_le_mul_right _ hj
        have h4 : (j + 1) * B = j * B + B := by ring
        have hLeq : L = LT + LW := rfl
        omega
      rw [oneWayBlockOpFn_restore2 (pref := base + i * L') (off := LT + j * B)
        (tail := (LW - (j + 1) * B) + (N - 1 - i) * L)
        (wSlot := encFixed B ((w1 + 1) - (w0 + 1))) (z := τ1) hbd2]
  have hfold_m1 : (List.range (s1 - 1)).foldl stepFn (u0, τCur) = (uA, τ1) := by
    rw [show s1 - 1 = (s1 - 2) + 1 by omega, drFoldl_range_succ, hfold_p3, hstep_m2]
  have hfold_all : (List.range s1).foldl stepFn (u0, τCur) =
      (u0, drCompPref base S.e n τ₀ bms i ++ drRawSuf base N L τ₀ i ++ trailCur.drop 1) := by
    rw [show s1 = (s1 - 1) + 1 by omega, drFoldl_range_succ, hfold_m1, hstep_m1]
    refine Prod.ext rfl ?_
    dsimp only [τ1]
    dsimp only at hrestA
    rw [hpLen_i, hblk_len, hsufLen_i1, hsub_LW] at hrestA
    rw [hτCur_split, ← hcblkA_eq, ← hwSlot_eq, hrestA, drRawSuf_cons (show i < N by omega)]
    simp only [List.append_assoc]
  refine ⟨fun r hr => ?_, hfold_all⟩
  by_cases h3 : r ≤ s1 - 2
  · exact hbd_scan r h3
  · have hcases : r = s1 - 1 ∨ r = s1 := by omega
    rcases hcases with rfl | rfl
    · rw [hfold_m1]; exact drPack8_len_le ..
    · rw [hfold_all]; exact drPack8_len_le ..

end Round1Trace

end Papers.arxiv_2512_09374
