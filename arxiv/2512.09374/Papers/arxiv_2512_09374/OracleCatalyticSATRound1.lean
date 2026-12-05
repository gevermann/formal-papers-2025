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

public import Papers.arxiv_2512_09374.OracleCatalyticSATRound0
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Round 1 Trace for Two-Round `CL^{NP}_{2-round}` SAT Algorithms

Proves the complete Round 1 isolation-emission and reverse-order catalytic restoration invariants:

* `satR1_isoPrefix_trace`: in isolating mode (`mode = 2`), emits `encCNF (uniqueExt φ yStar)`
  (`modeUnique = true`) or `encOption encBits (some yStar)` (`modeUnique = false`) without
  modifying the catalytic tape.
* `satR1_restoreLoop`: in both isolating (`mode = 2`) and compressed (`mode = 0`) modes, restores
  all `kComp` compressed blocks in reverse order (`kComp - 1` down to `0`) identically back to `τ₀`
  while tolerating arbitrary trailing scratch of length `kComp`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Logic.PL

section Round1Trace

/-- Oracle answer function for Round 1 queries on `(φ, u1, τ1)`. -/
@[expose] noncomputable def satR1Ans (modeUnique : Bool) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (φ : CNF ℕ) (u1 τ1 : List Bool) (idx : ℕ) : Bool :=
  let _ := Classical.propDecidable
  let x := encCNF φ
  let n := x.length
  let ctx : QueryCtx := ((n, u1), τ1.length)
  let q := encPair (encPair encBits encBits) encBits
    ((x, satR1QMeta modeUnique cW (ctx, idx)),
     (τ1.drop (satR1QOff modeUnique pN pCat cW (ctx, idx))).take
       (satR1QLen modeUnique cW (ctx, idx)))
  decide (q ∈ satOracle)

private theorem satRound1_ansStep_apply (modeUnique : Bool) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (x u τ out : List Bool) (idx : ℕ) (bit : Bool)
    (hu : u.length ≤ 16 * cW * (Nat.size x.length + 1))
    (hidx : idx < 2 ^ satWBits cW x.length) :
    let ctx : StateCtx := (((x.length, u), (idx, bit)), τ.length)
    let sl := (τ.drop (satR1HdrOff modeUnique pN pCat cW ctx)).take (satHLen x.length)
    (satRound1 modeUnique pN pCat cW).ansStep.apply x idx bit u τ out =
      (satR1StateCore modeUnique cW (ctx, sl),
       oneWayBlockOpFn (satR1Cmd modeUnique pN pCat cW ((x.length, u), (idx, bit)), τ),
       out ++ satR1AnsEmitOut modeUnique cW (ctx, [])) := by
  intro ctx sl
  rw [OneWayInPlaceStreamStep.apply_eq, satRound1_ansStep_stateFn,
    satRound1_ansStep_tapeFn, satRound1_ansStep_emitFn]
  dsimp only
  have htakeU : u.take (16 * cW * (Nat.size x.length + 1)) = u := List.take_of_length_le hu
  have htakeI : decFixed ((Nat.bits idx).take (4 * cW * (Nat.size x.length + 1))) = idx :=
    take_natBits_of_lt hidx (satWBits_le_capI cW x.length)
  have hminS : min (satHLen x.length) (2 * (Nat.size x.length + 1)) = satHLen x.length :=
    Nat.min_eq_left (satHLen_le_two_size x.length)
  simp only [ctxReadSlice_eq, satR1HdrLen_eq, htakeU, htakeI, hminS, auxReadFn_eq, auxParse_encPair,
    Option.elim_some, Nat.zero_mul, Nat.min_zero, List.take_zero]
  rfl

private theorem satR1Cmd_nop_of_mod_ne (modeUnique : Bool) (pN pCat : Polynomial ℕ)
    (cW n : ℕ) (u : List Bool) (idx : ℕ) (bit : Bool) {md : ℕ}
    (hmd : getReg (satWBits cW n) u 0 = md)
    (hge : ¬ idx < (if md = 2 then satIsoCount modeUnique n else 0))
    (h1 : (idx - (if md = 2 then satIsoCount modeUnique n else 0)) % satStride1 n ≠
      satStride1 n - 2)
    (h2 : (idx - (if md = 2 then satIsoCount modeUnique n else 0)) % satStride1 n ≠
      satStride1 n - 1) :
    satR1Cmd modeUnique pN pCat cW ((n, u), (idx, bit)) = encBlockCmd .nop := by
  rw [satR1Cmd_eq]; dsimp only
  rw [hmd, ite_eq_right hge, ite_eq_right h1, ite_eq_right h2]

private theorem satR1AnsEmitOut_nil_of_ge (modeUnique : Bool) (cW n : ℕ) (u : List Bool)
    (idx : ℕ) (bit : Bool) (tLen : ℕ) {md : ℕ}
    (hmd : getReg (satWBits cW n) u 0 = md)
    (hge : ¬ idx < (if md = 2 then satIsoCount modeUnique n else 0)) :
    satR1AnsEmitOut modeUnique cW ((((n, u), (idx, bit)), tLen), []) = [] := by
  rw [satR1AnsEmitOut_eq]; dsimp only
  rw [hmd, ite_eq_right hge]

private theorem satR1Ans_iso_false (pN pCat : Polynomial ℕ) (cW : ℕ) (φ : CNF ℕ)
    (u1 τ1 : List Bool) {kComp wMin d : ℕ}
    (hmd : satR1EntryMode cW (encCNF φ).length u1 = 2)
    (hk : satR1EntryKComp pN cW (encCNF φ).length u1 = kComp)
    (hiw : satR1EntryIsoW cW (encCNF φ).length u1 = wMin)
    (hd : d < satM (encCNF φ).length) :
    satR1Ans false pN pCat cW φ u1 τ1 d = true ↔
      ∃ y : List Bool, y.length = satM (encCNF φ).length ∧
        satCanonical (satM (encCNF φ).length) φ y = true ∧
        y.getD d false = true ∧
        weightSum (satM (encCNF φ).length) (satB (encCNF φ).length)
          ((τ1.drop (satBaseOff pN pCat (encCNF φ).length +
            kComp * satL' (encCNF φ).length)).take (satL (encCNF φ).length)) y = wMin := by
  classical
  have hd_iso : d < satIsoCount false (encCNF φ).length := hd
  have hmeta : satR1QMeta false cW ((((encCNF φ).length, u1), τ1.length), d) =
      encSatMeta (1, wMin, d) := by
    rw [satR1QMeta_eq]; dsimp only
    rw [hmd, hiw, ite_eq_left rfl, ite_eq_left hd_iso]; rfl
  have hoff : satR1QOff false pN pCat cW ((((encCNF φ).length, u1), τ1.length), d) =
      satBaseOff pN pCat (encCNF φ).length + kComp * satL' (encCNF φ).length := by
    rw [satR1QOff_eq]; dsimp only
    rw [hmd, hk, ite_eq_left rfl, ite_eq_left hd_iso]
  have hlen : satR1QLen false cW ((((encCNF φ).length, u1), τ1.length), d) =
      satL (encCNF φ).length := by
    rw [satR1QLen_eq]; dsimp only
    rw [hmd, ite_eq_left rfl, ite_eq_left hd_iso]
  unfold satR1Ans; dsimp only
  rw [hmeta, hoff, hlen]
  change decide (encSatQuery (((encCNF φ), (1, wMin, d)), _) ∈ satOracle) = true ↔ _
  rw [decide_eq_true_iff]
  exact mem_satOracle_q2 φ wMin d _

private theorem satR1Ans_iso_true_len (pN pCat : Polynomial ℕ) (cW : ℕ) (φ : CNF ℕ)
    (u1 τ1 : List Bool) {kComp wMin t : ℕ}
    (hmd : satR1EntryMode cW (encCNF φ).length u1 = 2)
    (hk : satR1EntryKComp pN cW (encCNF φ).length u1 = kComp)
    (hiw : satR1EntryIsoW cW (encCNF φ).length u1 = wMin)
    (ht : t < 3 * (encCNF φ).length + 1) :
    satR1Ans true pN pCat cW φ u1 τ1 (2 * t) = true ↔
      ∃ y : List Bool, y.length = satM (encCNF φ).length ∧
        satCanonical (satM (encCNF φ).length) φ y = true ∧
        weightSum (satM (encCNF φ).length) (satB (encCNF φ).length)
          ((τ1.drop (satBaseOff pN pCat (encCNF φ).length +
            kComp * satL' (encCNF φ).length)).take (satL (encCNF φ).length)) y = wMin ∧
        t < (encCNF (uniqueExt φ y)).length := by
  classical
  have hlt2 : 2 * t < satIsoCount true (encCNF φ).length := by
    simp only [satIsoCount_eq, ↓reduceIte]; omega
  have hm2 : (2 * t) % 2 = 0 := by omega
  have hd2 : (2 * t) / 2 = t := by omega
  have hmeta : satR1QMeta true cW ((((encCNF φ).length, u1), τ1.length), 2 * t) =
      encSatMeta (5, wMin, t) := by
    rw [satR1QMeta_eq]; dsimp only
    rw [hmd, hiw, ite_eq_left rfl, ite_eq_left hlt2, ite_eq_left rfl, hm2, ite_eq_left rfl, hd2]
  have hoff : satR1QOff true pN pCat cW ((((encCNF φ).length, u1), τ1.length), 2 * t) =
      satBaseOff pN pCat (encCNF φ).length + kComp * satL' (encCNF φ).length := by
    rw [satR1QOff_eq]; dsimp only
    rw [hmd, hk, ite_eq_left rfl, ite_eq_left hlt2]
  have hlen : satR1QLen true cW ((((encCNF φ).length, u1), τ1.length), 2 * t) =
      satL (encCNF φ).length := by
    rw [satR1QLen_eq]; dsimp only
    rw [hmd, ite_eq_left rfl, ite_eq_left hlt2]
  unfold satR1Ans; dsimp only
  rw [hmeta, hoff, hlen]
  change decide (encSatQuery (((encCNF φ), (5, wMin, t)), _) ∈ satOracle) = true ↔ _
  rw [decide_eq_true_iff]
  exact mem_satOracle_qOutLen φ wMin t _

private theorem satR1Ans_iso_true_bit (pN pCat : Polynomial ℕ) (cW : ℕ) (φ : CNF ℕ)
    (u1 τ1 : List Bool) {kComp wMin t : ℕ}
    (hmd : satR1EntryMode cW (encCNF φ).length u1 = 2)
    (hk : satR1EntryKComp pN cW (encCNF φ).length u1 = kComp)
    (hiw : satR1EntryIsoW cW (encCNF φ).length u1 = wMin)
    (ht : t < 3 * (encCNF φ).length + 1) :
    satR1Ans true pN pCat cW φ u1 τ1 (2 * t + 1) = true ↔
      ∃ y : List Bool, y.length = satM (encCNF φ).length ∧
        satCanonical (satM (encCNF φ).length) φ y = true ∧
        weightSum (satM (encCNF φ).length) (satB (encCNF φ).length)
          ((τ1.drop (satBaseOff pN pCat (encCNF φ).length +
            kComp * satL' (encCNF φ).length)).take (satL (encCNF φ).length)) y = wMin ∧
        (encCNF (uniqueExt φ y)).getD t false = true := by
  classical
  have hlt2 : 2 * t + 1 < satIsoCount true (encCNF φ).length := by
    simp only [satIsoCount_eq, ↓reduceIte]; omega
  have hm2 : (2 * t + 1) % 2 ≠ 0 := by omega
  have hd2 : (2 * t + 1) / 2 = t := by omega
  have hmeta : satR1QMeta true cW ((((encCNF φ).length, u1), τ1.length), 2 * t + 1) =
      encSatMeta (6, wMin, t) := by
    rw [satR1QMeta_eq]; dsimp only
    rw [hmd, hiw, ite_eq_left rfl, ite_eq_left hlt2, ite_eq_left rfl, ite_eq_right hm2, hd2]
  have hoff : satR1QOff true pN pCat cW ((((encCNF φ).length, u1), τ1.length), 2 * t + 1) =
      satBaseOff pN pCat (encCNF φ).length + kComp * satL' (encCNF φ).length := by
    rw [satR1QOff_eq]; dsimp only
    rw [hmd, hk, ite_eq_left rfl, ite_eq_left hlt2]
  have hlen : satR1QLen true cW ((((encCNF φ).length, u1), τ1.length), 2 * t + 1) =
      satL (encCNF φ).length := by
    rw [satR1QLen_eq]; dsimp only
    rw [hmd, ite_eq_left rfl, ite_eq_left hlt2]
  unfold satR1Ans; dsimp only
  rw [hmeta, hoff, hlen]
  change decide (encSatQuery (((encCNF φ), (6, wMin, t)), _) ∈ satOracle) = true ↔ _
  rw [decide_eq_true_iff]
  exact mem_satOracle_qOutBit φ wMin t _

/-- Step function for Round 1 of the SAT catalytic reduction. -/
noncomputable abbrev satR1StepFn (modeUnique : Bool) (pN pFree : Polynomial ℕ) (cW : ℕ)
    (φ : CNF ℕ) (u1 τ1 : List Bool) :
    List Bool × List Bool × List Bool → ℕ → List Bool × List Bool × List Bool :=
  fun st idx =>
    (satRound1 modeUnique pN (pFree + pN) cW).ansStep.apply (encCNF φ) idx
      (satR1Ans modeUnique pN (pFree + pN) cW φ u1 τ1 idx) st.1 st.2.1 st.2.2

/-- Compressed-prefix + raw-suffix + trailing-scratch catalytic tape layout for Round 1. -/
noncomputable abbrev satR1Tape (pN pFree : Polynomial ℕ) (φ : CNF ℕ) (τ₀ : List Bool) (js : ℕ → ℕ)
    (k : ℕ) (trail : List Bool) : List Bool :=
  let n := (encCNF φ).length
  satCompPref (satBaseOff pN (pFree + pN) n) (satL n) (satHLen n) (satB n) τ₀ js k ++
    satRawSuf (satBaseOff pN (pFree + pN) n) (pN.eval n) (satL n) τ₀ k ++ trail

/-- Definitional characterization of `satR1Tape`. -/
theorem satR1Tape_eq (pN pFree : Polynomial ℕ) (φ : CNF ℕ) (τ₀ : List Bool) (js : ℕ → ℕ)
    (k : ℕ) (trail : List Bool) :
    satR1Tape pN pFree φ τ₀ js k trail =
      let n := (encCNF φ).length
      satCompPref (satBaseOff pN (pFree + pN) n) (satL n) (satHLen n) (satB n) τ₀ js k ++
        satRawSuf (satBaseOff pN (pFree + pN) n) (pN.eval n) (satL n) τ₀ k ++ trail := rfl

/-- Prefix isolation emission for Round 1 (`mode = 2`): emits `encCNF (uniqueExt φ yStar)`
(when `modeUnique = true`) or `encOption encBits (some yStar)` (when `modeUnique = false`),
keeping `τ1` untouched. -/
theorem satR1_isoPrefix_trace (modeUnique : Bool) (pN pFree : Polynomial ℕ) (cW : ℕ)
    (φ : CNF ℕ) (τ₀ : List Bool) (js : ℕ → ℕ) {kComp wMin : ℕ} {yStar : List Bool}
    (hcW : 1 ≤ cW)
    (hcat : (pFree + pN).eval (encCNF φ).length = τ₀.length)
    (hL_le : pN.eval (encCNF φ).length * satL (encCNF φ).length ≤ pFree.eval (encCNF φ).length)
    (hkComp : kComp < pN.eval (encCNF φ).length)
    (hjs : ∀ r < kComp, IsSatThresh (satBaseOff pN (pFree + pN) (encCNF φ).length)
      (satL (encCNF φ).length) (satB (encCNF φ).length) φ τ₀ r (js r))
    (hiso : IsSatIso (satBaseOff pN (pFree + pN) (encCNF φ).length)
      (satL (encCNF φ).length) (satB (encCNF φ).length) φ τ₀ kComp wMin yStar)
    (hidxB : satIsoCount modeUnique (encCNF φ).length +
        pN.eval (encCNF φ).length * satStride1 (encCNF φ).length <
      2 ^ satWBits cW (encCNF φ).length)
    (hwB : satWMax (encCNF φ).length + pN.eval (encCNF φ).length + 4 <
      2 ^ satWBits cW (encCNF φ).length) :
    let n := (encCNF φ).length
    let u1 := pack8 (satWBits cW n) 2 kComp wMin 0 0 0 0 0
    let τ1 := satR1Tape pN pFree φ τ₀ js kComp (List.replicate kComp false)
    let pref := satIsoCount modeUnique n
    let out0 := if modeUnique then [] else [true]
    let stepFn := satR1StepFn modeUnique pN pFree cW φ u1 τ1
    (∀ d ≤ pref,
      ((List.range d).foldl stepFn (u1, τ1, out0)).1.length ≤
        32 * (cW + 1) * (Nat.size n + 1)) ∧
    ∃ aux7 ≤ 1,
      (List.range pref).foldl stepFn (u1, τ1, out0) =
        (pack8 (satWBits cW n) 2 kComp wMin 0 0 0 0 aux7, τ1,
         if modeUnique then encCNF (uniqueExt φ yStar) else encOption encBits (some yStar)) := by
  classical
  intro n u1 τ1 pref out0 stepFn
  let pCat := pFree + pN; let x := encCNF φ; let w := satWBits cW n
  let base := satBaseOff pN pCat n; let N := pN.eval n; let L := satL n
  let hLen := satHLen n; let B := satB n
  change N * L ≤ pFree.eval n at hL_le
  change kComp < N at hkComp
  change pref + N * satStride1 n < 2 ^ w at hidxB
  change satWMax n + N + 4 < 2 ^ w at hwB
  have hbase_cat : base + N * L = τ₀.length := (satBaseOff_eqs pN pFree n hL_le).1.trans hcat
  have hw_ge2 : 2 ≤ w := by
    dsimp only [w]; rw [satWBits_eq]
    have : 1 ≤ Nat.size (n + 1) := Nat.size_pos.mpr (Nat.succ_pos n)
    nlinarith
  have h0_lt : 0 < 2 ^ w := by omega
  have h1_lt : 1 < 2 ^ w := by omega
  have h2_lt : 2 < 2 ^ w := by omega
  have hk_lt : kComp < 2 ^ w := by omega
  have hwMin_lt : wMin < 2 ^ w := by
    have h1 : wMin ≤ satWMax n := hiso.1
    omega
  have hu1_len : ¬ u1.length ≤ 1 := by rw [length_pack8]; omega
  have hentry_md : satR1EntryMode cW n u1 = 2 := by
    rw [satR1EntryMode_eq]; rw [ite_eq_right hu1_len, getReg_pack8_0 h2_lt]
  have hentry_k : satR1EntryKComp pN cW n u1 = kComp := by
    rw [satR1EntryKComp_eq]; rw [hentry_md]
    simp only [show (2 : ℕ) ≠ 0 by omega, ↓reduceIte]
    exact getReg_pack8_1 hk_lt
  have hentry_iw : satR1EntryIsoW cW n u1 = wMin := by
    rw [satR1EntryIsoW_eq]; rw [hentry_md]
    simp only [↓reduceIte]
    exact getReg_pack8_2 hwMin_lt
  have hblk_drop : (τ1.drop (base + kComp * satL' n)).take L = satBlk base L τ₀ kComp :=
    drop_take_satBlk_of_compPref rfl (by have := satL_ge_two n; omega)
      hbase_cat.le hkComp (fun r hr => Nat.mul_le_mul_right B (hjs r hr).1)
  cases modeUnique with
  | false =>
    have hpref_eq : pref = satM n := rfl
    have hinv : ∀ d ≤ satM n,
        (List.range d).foldl stepFn (u1, τ1, [true]) = (u1, τ1, [true] ++ yStar.take d) := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        rw [foldl_range_succ, ih (by omega)]
        have hd_lt : d < satM n := by omega
        have hd_w : d < 2 ^ w := by rw [hpref_eq] at hidxB; omega
        have hnop : satR1Cmd false pN pCat cW
            ((n, u1), (d, satR1Ans false pN pCat cW φ u1 τ1 d)) = encBlockCmd .nop := by
          rw [satR1Cmd_eq]; dsimp only [u1]; rw [getReg_pack8_0 h2_lt]; simp [satIsoCount_eq, hd_lt]
        dsimp only [stepFn, satR1StepFn]
        rw [satRound1_ansStep_apply false pN pCat cW x u1 τ1 ([true] ++ yStar.take d) d _
          (satR0_uLen_pack8 cW n _ _ _ _ _ _ _ _) hd_w, hnop, oneWayBlockOpFn_nop]
        have hst : satR1StateCore false cW
            ((((n, u1), (d, satR1Ans false pN pCat cW φ u1 τ1 d)), τ1.length),
             (τ1.drop (satR1HdrOff false pN pCat cW
               (((n, u1), (d, satR1Ans false pN pCat cW φ u1 τ1 d)), τ1.length))).take hLen) =
            u1 := by
          rw [satR1StateCore_eq]; dsimp only [u1, w]
          rw [getReg_pack8_0 h2_lt, getReg_pack8_1 hk_lt, getReg_pack8_2 hwMin_lt,
            getReg_pack8_3 h0_lt, getReg_pack8_4 h0_lt, getReg_pack8_5 h0_lt,
            getReg_pack8_6 h0_lt, getReg_pack8_7 h0_lt]
          simp [satIsoCount_eq, hd_lt]
        have hemit : satR1AnsEmitOut false cW
            ((((n, u1), (d, satR1Ans false pN pCat cW φ u1 τ1 d)), τ1.length), []) =
            [satR1Ans false pN pCat cW φ u1 τ1 d] := by
          rw [satR1AnsEmitOut_eq]; dsimp only [u1, w]
          rw [getReg_pack8_0 h2_lt]; simp [satIsoCount_eq, hd_lt]
        have hbit : satR1Ans false pN pCat cW φ u1 τ1 d =
            yStar[d]'(by rw [hiso.2.1]; exact hd_lt) := by
          have hget : yStar.getD d false = yStar[d]'(by rw [hiso.2.1]; exact hd_lt) := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [hiso.2.1]; exact hd_lt)]
            rfl
          rw [← hget]
          have hiff : satR1Ans false pN pCat cW φ u1 τ1 d = true ↔ yStar.getD d false = true := by
            have h1 := satR1Ans_iso_false pN pCat cW φ u1 τ1 hentry_md hentry_k hentry_iw hd_lt
            change satR1Ans false pN pCat cW φ u1 τ1 d = true ↔
              ∃ y, y.length = satM n ∧ satCanonical (satM n) φ y = true ∧ y.getD d false = true ∧
                weightSum (satM n) B ((τ1.drop (base + kComp * satL' n)).take L) y = wMin at h1
            rw [hblk_drop] at h1
            exact h1.trans (hiso.2.2.2.2.2 d hd_lt).symm
          cases ha : satR1Ans false pN pCat cW φ u1 τ1 d <;> cases hb : yStar.getD d false <;>
            simp_all
        rw [hst, hemit, hbit, List.append_assoc, List.take_succ_eq_append_getElem]
    refine ⟨fun d hd => by
      simp only [out0, Bool.false_eq_true, ↓reduceIte]
      rw [hinv d hd]; exact satR0_uLen_le_uBound cW n _ _ _ _ _ _ _ _,
      0, Nat.zero_le 1, ?_⟩
    have hf := hinv (satM n) le_rfl
    rw [List.take_of_length_le hiso.2.1.le] at hf
    exact hf
  | true =>
    have hpref_eq : pref = 2 * (3 * n + 1) := rfl
    set ext := encCNF (uniqueExt φ yStar)
    have hext_le : ext.length ≤ 3 * n := length_encCNF_uniqueExt_le φ yStar
    have hq_len : ∀ t < 3 * n + 1,
        satR1Ans true pN pCat cW φ u1 τ1 (2 * t) = decide (t < ext.length) := by
      intro t ht
      have hiff : satR1Ans true pN pCat cW φ u1 τ1 (2 * t) = true ↔ t < ext.length := by
        have h1 := satR1Ans_iso_true_len pN pCat cW φ u1 τ1 hentry_md hentry_k hentry_iw ht
        change satR1Ans true pN pCat cW φ u1 τ1 (2 * t) = true ↔
          ∃ y, y.length = satM n ∧ satCanonical (satM n) φ y = true ∧
            weightSum (satM n) B ((τ1.drop (base + kComp * satL' n)).take L) y = wMin ∧
            t < (encCNF (uniqueExt φ y)).length at h1
        rw [hblk_drop] at h1
        rw [h1]
        constructor
        · rintro ⟨y, hyL, hyC, hyW, hlt⟩
          have hy_eq : y = yStar := hiso.2.2.2.2.1 y hyL hyC hyW
          rwa [hy_eq] at hlt
        · intro hlt
          exact ⟨yStar, hiso.2.1, hiso.2.2.1, hiso.2.2.2.1, hlt⟩
      cases ha : satR1Ans true pN pCat cW φ u1 τ1 (2 * t) <;>
        by_cases hlt : t < ext.length <;> simp_all
    have hq_bit : ∀ t < 3 * n + 1,
        satR1Ans true pN pCat cW φ u1 τ1 (2 * t + 1) = ext.getD t false := by
      intro t ht
      have hiff : satR1Ans true pN pCat cW φ u1 τ1 (2 * t + 1) = true ↔
          ext.getD t false = true := by
        have h1 := satR1Ans_iso_true_bit pN pCat cW φ u1 τ1 hentry_md hentry_k hentry_iw ht
        change satR1Ans true pN pCat cW φ u1 τ1 (2 * t + 1) = true ↔
          ∃ y, y.length = satM n ∧ satCanonical (satM n) φ y = true ∧
            weightSum (satM n) B ((τ1.drop (base + kComp * satL' n)).take L) y = wMin ∧
            (encCNF (uniqueExt φ y)).getD t false = true at h1
        rw [hblk_drop] at h1
        rw [h1]
        constructor
        · rintro ⟨y, hyL, hyC, hyW, hbt⟩
          have hy_eq : y = yStar := hiso.2.2.2.2.1 y hyL hyC hyW
          rwa [hy_eq] at hbt
        · intro hbt
          exact ⟨yStar, hiso.2.1, hiso.2.2.1, hiso.2.2.2.1, hbt⟩
      cases ha : satR1Ans true pN pCat cW φ u1 τ1 (2 * t + 1) <;>
        cases hb : ext.getD t false <;> simp_all
    have hinv : ∀ d ≤ 2 * (3 * n + 1),
        ∃ a7 ≤ 1,
          (List.range d).foldl stepFn (u1, τ1, []) =
            (pack8 w 2 kComp wMin 0 0 0 0 a7, τ1, ext.take (d / 2)) ∧
          (d % 2 = 1 → a7 = if d / 2 < ext.length then 1 else 0) := by
      intro d hd
      induction d with
      | zero => exact ⟨0, Nat.zero_le 1, by simp [u1, w], by omega⟩
      | succ d ih =>
        obtain ⟨a7, ha7_le, hrun, ha7_odd⟩ := ih (by omega)
        have ha7_lt : a7 < 2 ^ w := by omega
        set uCur := pack8 w 2 kComp wMin 0 0 0 0 a7
        have hd_lt : d < 2 * (3 * n + 1) := by omega
        have hd_w : d < 2 ^ w := by rw [hpref_eq] at hidxB; omega
        have hnop : satR1Cmd true pN pCat cW
            ((n, uCur), (d, satR1Ans true pN pCat cW φ u1 τ1 d)) = encBlockCmd .nop := by
          rw [satR1Cmd_eq]; dsimp only [uCur]; rw [getReg_pack8_0 h2_lt]; simp [satIsoCount_eq,
            hd_lt]
        rw [foldl_range_succ, hrun]
        dsimp only [stepFn, satR1StepFn]
        rw [satRound1_ansStep_apply true pN pCat cW x uCur τ1 (ext.take (d / 2)) d _
          (satR0_uLen_pack8 cW n _ _ _ _ _ _ _ _) hd_w, hnop, oneWayBlockOpFn_nop]
        by_cases heven : d % 2 = 0
        · set t := d / 2
          have hd_eq : d = 2 * t := by omega
          have ht_lt : t < 3 * n + 1 := by omega
          have hst : satR1StateCore true cW
              ((((n, uCur), (d, satR1Ans true pN pCat cW φ u1 τ1 d)), τ1.length),
               (τ1.drop (satR1HdrOff true pN pCat cW
                 (((n, uCur), (d, satR1Ans true pN pCat cW φ u1 τ1 d)), τ1.length))).take hLen) =
              pack8 w 2 kComp wMin 0 0 0 0 (if t < ext.length then 1 else 0) := by
            rw [satR1StateCore_eq]; dsimp only [uCur, w]
            rw [getReg_pack8_0 h2_lt, getReg_pack8_1 hk_lt, getReg_pack8_2 hwMin_lt,
              getReg_pack8_3 h0_lt, getReg_pack8_4 h0_lt, getReg_pack8_5 h0_lt,
              getReg_pack8_6 h0_lt, getReg_pack8_7 ha7_lt,
              satIsoCount_eq, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hd_lt,
              ite_eq_left ⟨rfl, heven⟩, hd_eq, hq_len t ht_lt]
            simp only [decide_eq_true_eq]
          have hemit : satR1AnsEmitOut true cW
              ((((n, uCur), (d, satR1Ans true pN pCat cW φ u1 τ1 d)), τ1.length), []) = [] := by
            rw [satR1AnsEmitOut_eq]; dsimp only [uCur, w]
            rw [getReg_pack8_0 h2_lt]; simp [satIsoCount_eq, hd_lt, heven]
          rw [hst, hemit, List.append_nil]
          have hd1_div : (d + 1) / 2 = t := by omega
          rw [hd1_div]
          exact ⟨if t < ext.length then 1 else 0, by split_ifs <;> omega, rfl, fun _ => rfl⟩
        · have hd_odd : d % 2 = 1 := by omega
          set t := d / 2
          have hd_eq : d = 2 * t + 1 := by omega
          have ht_lt : t < 3 * n + 1 := by omega
          have ha7_val := ha7_odd hd_odd
          have hst : satR1StateCore true cW
              ((((n, uCur), (d, satR1Ans true pN pCat cW φ u1 τ1 d)), τ1.length),
               (τ1.drop (satR1HdrOff true pN pCat cW
                 (((n, uCur), (d, satR1Ans true pN pCat cW φ u1 τ1 d)), τ1.length))).take hLen) =
              uCur := by
            rw [satR1StateCore_eq]; dsimp only [uCur, w]
            rw [getReg_pack8_0 h2_lt, getReg_pack8_1 hk_lt, getReg_pack8_2 hwMin_lt,
              getReg_pack8_3 h0_lt, getReg_pack8_4 h0_lt, getReg_pack8_5 h0_lt,
              getReg_pack8_6 h0_lt, getReg_pack8_7 ha7_lt]
            simp [satIsoCount_eq, hd_lt, heven]
          have hemit : satR1AnsEmitOut true cW
              ((((n, uCur), (d, satR1Ans true pN pCat cW φ u1 τ1 d)), τ1.length), []) =
              if t < ext.length then [ext.getD t false] else [] := by
            rw [satR1AnsEmitOut_eq]; dsimp only [uCur, w]
            rw [getReg_pack8_0 h2_lt, getReg_pack8_7 ha7_lt, ha7_val, hd_eq, hq_bit t ht_lt]
            have hlt' : 2 * t + 1 < satIsoCount true n := by
              simp only [satIsoCount_eq, ↓reduceIte]; omega
            have hm' : (2 * t + 1) % 2 = 1 := by omega
            by_cases hlt : t < ext.length <;> simp [hlt, hlt', hm']
          rw [hst, hemit]
          have hd1_div : (d + 1) / 2 = t + 1 := by omega
          have htake_eq : ext.take t ++ (if t < ext.length then [ext.getD t false] else []) =
              ext.take (t + 1) := by
            by_cases hlt : t < ext.length
            · rw [ite_eq_left hlt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
                Option.getD_some, List.take_succ_eq_append_getElem hlt]
            · rw [ite_eq_right hlt, List.append_nil, List.take_of_length_le (by omega),
                List.take_of_length_le (by omega)]
          rw [hd1_div, htake_eq]
          exact ⟨a7, ha7_le, rfl, by omega⟩
    obtain ⟨a7, ha7_le, hfin, _⟩ := hinv (2 * (3 * n + 1)) le_rfl
    have hdiv_end : (2 * (3 * n + 1)) / 2 = 3 * n + 1 := by omega
    rw [hdiv_end, List.take_of_length_le (by omega)] at hfin
    refine ⟨fun d hd => ?_, a7, ha7_le, hfin⟩
    obtain ⟨_, _, hrun, _⟩ := hinv d hd
    simp only [out0, ↓reduceIte]; rw [hrun]; exact satR0_uLen_le_uBound cW n _ _ _ _ _ _ _ _

private theorem satR1_restore_phase1 (modeUnique : Bool) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (φ : CNF ℕ) (τ₀ u1 τ1 τIn outCur : List Bool) {md kComp isoW s a7 jI w0 : ℕ}
    (hs : s < kComp)
    (hmd_lt : md < 2 ^ satWBits cW (encCNF φ).length)
    (hk_lt : kComp < 2 ^ satWBits cW (encCNF φ).length)
    (hisoW : isoW < 2 ^ satWBits cW (encCNF φ).length)
    (ha7 : a7 < 2 ^ satWBits cW (encCNF φ).length)
    (hj_hLen : jI < 2 ^ satHLen (encCNF φ).length)
    (hj_w : jI < 2 ^ satWBits cW (encCNF φ).length)
    (hw0_max : w0 ≤ satWMax (encCNF φ).length)
    (hw0_lt : w0 < 2 ^ satWBits cW (encCNF φ).length)
    (hidxB : (if md = 2 then satIsoCount modeUnique (encCNF φ).length else 0) +
        kComp * satStride1 (encCNF φ).length < 2 ^ satWBits cW (encCNF φ).length)
    (hhdr : (τIn.drop (satBaseOff pN pCat (encCNF φ).length +
        (kComp - 1 - s) * satL' (encCNF φ).length)).take (satHLen (encCNF φ).length) =
      encFixed (satHLen (encCNF φ).length) jI)
    (hq4 : ∀ r < satWMax (encCNF φ).length + 1,
      satR1Ans modeUnique pN pCat cW φ u1 τ1
        ((if md = 2 then satIsoCount modeUnique (encCNF φ).length else 0) +
          s * satStride1 (encCNF φ).length + r) = true ↔
        ∃ y, y.length = satM (encCNF φ).length ∧
          satCanonical (satM (encCNF φ).length) φ y = true ∧
          y.getD jI false = true ∧
          weightSum (satM (encCNF φ).length) (satB (encCNF φ).length)
            (zeroBlockWeight (satB (encCNF φ).length) jI
              (satBlk (satBaseOff pN pCat (encCNF φ).length) (satL (encCNF φ).length) τ₀
                (kComp - 1 - s))) y = r)
    (hw0_ex : ∃ y, y.length = satM (encCNF φ).length ∧
      satCanonical (satM (encCNF φ).length) φ y = true ∧ y.getD jI false = true ∧
      weightSum (satM (encCNF φ).length) (satB (encCNF φ).length)
        (zeroBlockWeight (satB (encCNF φ).length) jI
          (satBlk (satBaseOff pN pCat (encCNF φ).length) (satL (encCNF φ).length) τ₀
            (kComp - 1 - s))) y = w0)
    (hw0_le : ∀ y, y.length = satM (encCNF φ).length →
      satCanonical (satM (encCNF φ).length) φ y = true → y.getD jI false = true →
      w0 ≤ weightSum (satM (encCNF φ).length) (satB (encCNF φ).length)
        (zeroBlockWeight (satB (encCNF φ).length) jI
          (satBlk (satBaseOff pN pCat (encCNF φ).length) (satL (encCNF φ).length) τ₀
            (kComp - 1 - s))) y) :
    let x := encCNF φ
    let n := x.length
    let w := satWBits cW n
    let s1 := satStride1 n
    let pref := if md = 2 then satIsoCount modeUnique n else 0
    let uStart := pack8 w md kComp isoW 0 0 0 0 a7
    let stepFn := fun (st : List Bool × List Bool × List Bool) (idx : ℕ) =>
      (satRound1 modeUnique pN pCat cW).ansStep.apply x idx
        (satR1Ans modeUnique pN pCat cW φ u1 τ1 idx) st.1 st.2.1 st.2.2
    ∀ d, 1 ≤ d → d ≤ satWMax n + 1 →
      (List.range d).foldl (fun st r => stepFn st (pref + s * s1 + r)) (uStart, τIn, outCur) =
        (if d ≤ w0 then pack8 w md kComp isoW 0 0 0 0 jI
         else pack8 w md kComp isoW 1 w0 0 0 jI, τIn, outCur) := by
  intro x n w s1 pref uStart stepFn d hd1 hd2
  change md < 2 ^ w at hmd_lt; change kComp < 2 ^ w at hk_lt
  change isoW < 2 ^ w at hisoW; change a7 < 2 ^ w at ha7
  change jI < 2 ^ satHLen n at hj_hLen; change jI < 2 ^ w at hj_w
  change w0 ≤ satWMax n at hw0_max; change w0 < 2 ^ w at hw0_lt
  change pref + kComp * s1 < 2 ^ w at hidxB
  have hs1_def : s1 = 2 * (satWMax n + 1) + 2 := rfl
  have hs1_pos : 0 < s1 := by omega
  have h0_lt : 0 < 2 ^ w := by omega
  have h1_lt : 1 < 2 ^ w := by
    have : 4 ≤ s1 := by omega
    have : s1 ≤ kComp * s1 := Nat.le_mul_of_pos_left s1 (by omega)
    omega
  have hidx_lt : ∀ r < s1, pref + s * s1 + r < 2 ^ w := fun r hr => by
    have : (s + 1) * s1 ≤ kComp * s1 := Nat.mul_le_mul_right s1 hs
    nlinarith
  have hrel_div : ∀ r < s1, (pref + s * s1 + r - pref) / s1 = s := fun r hr => by
    rw [show pref + s * s1 + r - pref = s * s1 + r by omega, Nat.mul_comm s,
      Nat.mul_add_div hs1_pos, Nat.div_eq_of_lt hr, add_zero]
  have hrel_mod : ∀ r < s1, (pref + s * s1 + r - pref) % s1 = r := fun r hr => by
    rw [show pref + s * s1 + r - pref = s * s1 + r by omega, Nat.mul_comm s,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hge_pref : ∀ r, ¬ pref + s * s1 + r < pref := fun r => by omega
  induction d with
  | zero => omega
  | succ d ih =>
    rw [foldl_range_succ]
    cases d with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, add_zero]
      have hmod0 : (pref + s * s1 - pref) % s1 = 0 := by
        have h := hrel_mod 0 hs1_pos; rwa [add_zero] at h
      have hdiv0 : (pref + s * s1 - pref) / s1 = s := by
        have h := hrel_div 0 hs1_pos; rwa [add_zero] at h
      have hge0 : ¬ pref + s * s1 < pref := by omega
      have hnop : satR1Cmd modeUnique pN pCat cW
          ((n, uStart), (pref + s * s1, satR1Ans modeUnique pN pCat cW φ u1 τ1 (pref + s * s1))) =
          encBlockCmd .nop :=
        satR1Cmd_nop_of_mod_ne modeUnique pN pCat cW n uStart _ _ (getReg_pack8_0 hmd_lt) hge0
          (by rw [hmod0]; omega) (by rw [hmod0]; omega)
      have hemit : satR1AnsEmitOut modeUnique cW
          ((((n, uStart), (pref + s * s1, satR1Ans modeUnique pN pCat cW φ u1 τ1
            (pref + s * s1))), τIn.length), []) = [] :=
        satR1AnsEmitOut_nil_of_ge modeUnique cW n uStart _ _ _ (getReg_pack8_0 hmd_lt) hge0
      have hhdrOff : satR1HdrOff modeUnique pN pCat cW
          (((n, uStart), (pref + s * s1, satR1Ans modeUnique pN pCat cW φ u1 τ1
            (pref + s * s1))), τIn.length) =
          satBaseOff pN pCat n + (kComp - 1 - s) * satL' n := by
        rw [satR1HdrOff_eq]; dsimp only [uStart, w, s1]
        rw [getReg_pack8_0 hmd_lt, getReg_pack8_1 hk_lt, hdiv0]
      dsimp only [stepFn]
      rw [satRound1_ansStep_apply modeUnique pN pCat cW x uStart τIn outCur (pref + s * s1) _
        (satR0_uLen_pack8 cW n _ _ _ _ _ _ _ _) (by simpa using hidx_lt 0 hs1_pos),
        hnop, oneWayBlockOpFn_nop, hemit, List.append_nil, hhdrOff, hhdr]
      congr 1
      rw [satR1StateCore_eq]; dsimp only [uStart, w, s1]
      rw [getReg_pack8_0 hmd_lt, getReg_pack8_1 hk_lt, getReg_pack8_2 hisoW,
        getReg_pack8_3 h0_lt, getReg_pack8_4 h0_lt, getReg_pack8_5 h0_lt,
        getReg_pack8_6 h0_lt, getReg_pack8_7 ha7, ite_eq_right hge0, hmod0,
        ite_eq_left rfl, decFixed_encFixed hj_hLen]
      by_cases hw0z : w0 = 0
      · rw [ite_eq_right (by omega : ¬ 1 ≤ w0), hw0z]
        have ht : satR1Ans modeUnique pN pCat cW φ u1 τ1 (pref + s * s1) = true := by
          simpa using (hq4 0 (Nat.succ_pos _)).mpr (hw0z ▸ hw0_ex)
        rw [ht, ite_eq_left rfl]
      · rw [ite_eq_left (by omega : 1 ≤ w0)]
        have hf : satR1Ans modeUnique pN pCat cW φ u1 τ1 (pref + s * s1) = false := by
          refine Bool.eq_false_iff.mpr fun ht => ?_
          obtain ⟨y, hy, hc, hby, hwy⟩ := (hq4 0 (Nat.succ_pos _)).mp (by simpa using ht)
          have := hw0_le y hy hc hby; omega
        rw [hf, ite_eq_right (by decide)]
    | succ d =>
      set r := d + 1
      have hr_lt : r < satWMax n + 1 := by omega
      have hr_s1 : r < s1 := by omega
      rw [ih (by omega) (by omega)]
      dsimp only [stepFn]
      by_cases hrw : r < w0
      · rw [ite_eq_left (by omega : r ≤ w0), ite_eq_left (by omega : r + 1 ≤ w0)]
        set uC := pack8 w md kComp isoW 0 0 0 0 jI
        have hnop := satR1Cmd_nop_of_mod_ne modeUnique pN pCat cW n uC (pref + s * s1 + r)
          (satR1Ans modeUnique pN pCat cW φ u1 τ1 (pref + s * s1 + r))
          (getReg_pack8_0 hmd_lt) (hge_pref r)
          (by rw [hrel_mod r hr_s1]; omega) (by rw [hrel_mod r hr_s1]; omega)
        have hemit := satR1AnsEmitOut_nil_of_ge modeUnique cW n uC (pref + s * s1 + r)
          (satR1Ans modeUnique pN pCat cW φ u1 τ1 (pref + s * s1 + r)) τIn.length
          (getReg_pack8_0 hmd_lt) (hge_pref r)
        rw [satRound1_ansStep_apply modeUnique pN pCat cW x uC τIn outCur (pref + s * s1 + r) _
          (satR0_uLen_pack8 cW n _ _ _ _ _ _ _ _) (hidx_lt r hr_s1),
          hnop, oneWayBlockOpFn_nop, hemit, List.append_nil]
        have hf : satR1Ans modeUnique pN pCat cW φ u1 τ1 (pref + s * s1 + r) = false := by
          refine Bool.eq_false_iff.mpr fun ht => ?_
          obtain ⟨y, hy, hc, hby, hwy⟩ := (hq4 r hr_lt).mp ht
          have := hw0_le y hy hc hby; omega
        congr 1
        rw [satR1StateCore_eq]; dsimp only [uC, w, s1]
        rw [getReg_pack8_0 hmd_lt, getReg_pack8_1 hk_lt, getReg_pack8_2 hisoW,
          getReg_pack8_3 h0_lt, getReg_pack8_4 h0_lt, getReg_pack8_5 h0_lt,
          getReg_pack8_6 h0_lt, getReg_pack8_7 hj_w, ite_eq_right (hge_pref r),
          hrel_mod r hr_s1, ite_eq_right (by omega : r ≠ 0), ite_eq_left hr_lt,
          hf, ite_eq_right (by simp)]
      · by_cases hreq : r = w0
        · rw [ite_eq_left (by omega : r ≤ w0), ite_eq_right (by omega : ¬ r + 1 ≤ w0)]
          set uC := pack8 w md kComp isoW 0 0 0 0 jI
          have hnop := satR1Cmd_nop_of_mod_ne modeUnique pN pCat cW n uC (pref + s * s1 + r)
            (satR1Ans modeUnique pN pCat cW φ u1 τ1 (pref + s * s1 + r))
            (getReg_pack8_0 hmd_lt) (hge_pref r)
            (by rw [hrel_mod r hr_s1]; omega) (by rw [hrel_mod r hr_s1]; omega)
          have hemit := satR1AnsEmitOut_nil_of_ge modeUnique cW n uC (pref + s * s1 + r)
            (satR1Ans modeUnique pN pCat cW φ u1 τ1 (pref + s * s1 + r)) τIn.length
            (getReg_pack8_0 hmd_lt) (hge_pref r)
          rw [satRound1_ansStep_apply modeUnique pN pCat cW x uC τIn outCur (pref + s * s1 + r) _
            (satR0_uLen_pack8 cW n _ _ _ _ _ _ _ _) (hidx_lt r hr_s1),
            hnop, oneWayBlockOpFn_nop, hemit, List.append_nil]
          have ht : satR1Ans modeUnique pN pCat cW φ u1 τ1 (pref + s * s1 + r) = true :=
            (hq4 r hr_lt).mpr (hreq ▸ hw0_ex)
          congr 1
          rw [satR1StateCore_eq]; dsimp only [uC, w, s1]
          rw [getReg_pack8_0 hmd_lt, getReg_pack8_1 hk_lt, getReg_pack8_2 hisoW,
            getReg_pack8_3 h0_lt, getReg_pack8_4 h0_lt, getReg_pack8_5 h0_lt,
            getReg_pack8_6 h0_lt, getReg_pack8_7 hj_w, ite_eq_right (hge_pref r),
            hrel_mod r hr_s1, ite_eq_right (by omega : r ≠ 0), ite_eq_left hr_lt,
            ht, ite_eq_left ⟨rfl, rfl⟩, hreq]
        · rw [ite_eq_right (by omega : ¬ r ≤ w0), ite_eq_right (by omega : ¬ r + 1 ≤ w0)]
          set uC := pack8 w md kComp isoW 1 w0 0 0 jI
          have hnop := satR1Cmd_nop_of_mod_ne modeUnique pN pCat cW n uC (pref + s * s1 + r)
            (satR1Ans modeUnique pN pCat cW φ u1 τ1 (pref + s * s1 + r))
            (getReg_pack8_0 hmd_lt) (hge_pref r)
            (by rw [hrel_mod r hr_s1]; omega) (by rw [hrel_mod r hr_s1]; omega)
          have hemit := satR1AnsEmitOut_nil_of_ge modeUnique cW n uC (pref + s * s1 + r)
            (satR1Ans modeUnique pN pCat cW φ u1 τ1 (pref + s * s1 + r)) τIn.length
            (getReg_pack8_0 hmd_lt) (hge_pref r)
          rw [satRound1_ansStep_apply modeUnique pN pCat cW x uC τIn outCur (pref + s * s1 + r) _
            (satR0_uLen_pack8 cW n _ _ _ _ _ _ _ _) (hidx_lt r hr_s1),
            hnop, oneWayBlockOpFn_nop, hemit, List.append_nil]
          congr 1
          rw [satR1StateCore_eq]; dsimp only [uC, w, s1]
          rw [getReg_pack8_0 hmd_lt, getReg_pack8_1 hk_lt, getReg_pack8_2 hisoW,
            getReg_pack8_3 h1_lt, getReg_pack8_4 hw0_lt, getReg_pack8_5 h0_lt,
            getReg_pack8_6 h0_lt, getReg_pack8_7 hj_w, ite_eq_right (hge_pref r),
            hrel_mod r hr_s1, ite_eq_right (by omega : r ≠ 0), ite_eq_left hr_lt,
            ite_eq_right (by omega)]

private theorem satR1_restore_phase2 (modeUnique : Bool) (pN pCat : Polynomial ℕ) (cW : ℕ)
    (φ : CNF ℕ) (τ₀ u1 τ1 τIn outCur : List Bool) {md kComp isoW s a7 jI w0 w1 : ℕ}
    (hs : s < kComp)
    (hmd_lt : md < 2 ^ satWBits cW (encCNF φ).length)
    (hk_lt : kComp < 2 ^ satWBits cW (encCNF φ).length)
    (hisoW : isoW < 2 ^ satWBits cW (encCNF φ).length)
    (hj_w : jI < 2 ^ satWBits cW (encCNF φ).length)
    (hw0_lt : w0 < 2 ^ satWBits cW (encCNF φ).length)
    (hw1_max : w1 ≤ satWMax (encCNF φ).length)
    (hw1_lt : w1 < 2 ^ satWBits cW (encCNF φ).length)
    (hidxB : (if md = 2 then satIsoCount modeUnique (encCNF φ).length else 0) +
        kComp * satStride1 (encCNF φ).length < 2 ^ satWBits cW (encCNF φ).length)
    (hstart :
      (List.range (satWMax (encCNF φ).length + 1)).foldl
        (fun st r => (satRound1 modeUnique pN pCat cW).ansStep.apply (encCNF φ)
          ((if md = 2 then satIsoCount modeUnique (encCNF φ).length else 0) +
            s * satStride1 (encCNF φ).length + r)
          (satR1Ans modeUnique pN pCat cW φ u1 τ1
            ((if md = 2 then satIsoCount modeUnique (encCNF φ).length else 0) +
              s * satStride1 (encCNF φ).length + r))
          st.1 st.2.1 st.2.2)
        (pack8 (satWBits cW (encCNF φ).length) md kComp isoW 0 0 0 0 a7, τIn, outCur) =
      (pack8 (satWBits cW (encCNF φ).length) md kComp isoW 1 w0 0 0 jI, τIn, outCur))
    (hq5 : ∀ r < satWMax (encCNF φ).length + 1,
      satR1Ans modeUnique pN pCat cW φ u1 τ1
        ((if md = 2 then satIsoCount modeUnique (encCNF φ).length else 0) +
          s * satStride1 (encCNF φ).length + (satWMax (encCNF φ).length + 1 + r)) = true ↔
        ∃ y, y.length = satM (encCNF φ).length ∧
          satCanonical (satM (encCNF φ).length) φ y = true ∧
          y.getD jI false = false ∧
          weightSum (satM (encCNF φ).length) (satB (encCNF φ).length)
            (zeroBlockWeight (satB (encCNF φ).length) jI
              (satBlk (satBaseOff pN pCat (encCNF φ).length) (satL (encCNF φ).length) τ₀
                (kComp - 1 - s))) y = r)
    (hw1_ex : ∃ y, y.length = satM (encCNF φ).length ∧
      satCanonical (satM (encCNF φ).length) φ y = true ∧ y.getD jI false = false ∧
      weightSum (satM (encCNF φ).length) (satB (encCNF φ).length)
        (zeroBlockWeight (satB (encCNF φ).length) jI
          (satBlk (satBaseOff pN pCat (encCNF φ).length) (satL (encCNF φ).length) τ₀
            (kComp - 1 - s))) y = w1)
    (hw1_le : ∀ y, y.length = satM (encCNF φ).length →
      satCanonical (satM (encCNF φ).length) φ y = true → y.getD jI false = false →
      w1 ≤ weightSum (satM (encCNF φ).length) (satB (encCNF φ).length)
        (zeroBlockWeight (satB (encCNF φ).length) jI
          (satBlk (satBaseOff pN pCat (encCNF φ).length) (satL (encCNF φ).length) τ₀
            (kComp - 1 - s))) y) :
    let x := encCNF φ
    let n := x.length
    let w := satWBits cW n
    let s1 := satStride1 n
    let pref := if md = 2 then satIsoCount modeUnique n else 0
    let uStart := pack8 w md kComp isoW 0 0 0 0 a7
    let stepFn := fun (st : List Bool × List Bool × List Bool) (idx : ℕ) =>
      (satRound1 modeUnique pN pCat cW).ansStep.apply x idx
        (satR1Ans modeUnique pN pCat cW φ u1 τ1 idx) st.1 st.2.1 st.2.2
    ∀ d ≤ satWMax n + 1,
      (List.range ((satWMax n + 1) + d)).foldl
        (fun st r => stepFn st (pref + s * s1 + r)) (uStart, τIn, outCur) =
        (if d ≤ w1 then pack8 w md kComp isoW 1 w0 0 0 jI
         else pack8 w md kComp isoW 1 w0 1 w1 jI, τIn, outCur) := by
  intro x n w s1 pref uStart stepFn d hd
  change md < 2 ^ w at hmd_lt; change kComp < 2 ^ w at hk_lt
  change isoW < 2 ^ w at hisoW; change jI < 2 ^ w at hj_w
  change w0 < 2 ^ w at hw0_lt; change w1 ≤ satWMax n at hw1_max
  change w1 < 2 ^ w at hw1_lt; change pref + kComp * s1 < 2 ^ w at hidxB
  have hs1_def : s1 = 2 * (satWMax n + 1) + 2 := rfl
  have hs1_pos : 0 < s1 := by omega
  have h0_lt : 0 < 2 ^ w := by omega
  have h1_lt : 1 < 2 ^ w := by
    have : 4 ≤ s1 := by omega
    have : s1 ≤ kComp * s1 := Nat.le_mul_of_pos_left s1 (by omega)
    omega
  have hidx_lt : ∀ r < s1, pref + s * s1 + r < 2 ^ w := fun r hr => by
    have : (s + 1) * s1 ≤ kComp * s1 := Nat.mul_le_mul_right s1 hs
    nlinarith
  have hrel_mod : ∀ r < s1, (pref + s * s1 + r - pref) % s1 = r := fun r hr => by
    rw [show pref + s * s1 + r - pref = s * s1 + r by omega, Nat.mul_comm s,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hge_pref : ∀ r, ¬ pref + s * s1 + r < pref := fun r => by omega
  induction d with
  | zero => simpa using hstart
  | succ d ih =>
    set r := satWMax n + 1 + d
    have hr_s1 : r < s1 := by omega
    rw [show (satWMax n + 1) + (d + 1) = r + 1 by omega, foldl_range_succ, ih (by omega)]
    dsimp only [stepFn]
    by_cases hdw : d < w1
    · rw [ite_eq_left (by omega : d ≤ w1), ite_eq_left (by omega : d + 1 ≤ w1)]
      set uC := pack8 w md kComp isoW 1 w0 0 0 jI
      have hnop := satR1Cmd_nop_of_mod_ne modeUnique pN pCat cW n uC (pref + s * s1 + r)
        (satR1Ans modeUnique pN pCat cW φ u1 τ1 (pref + s * s1 + r))
        (getReg_pack8_0 hmd_lt) (hge_pref r)
        (by rw [hrel_mod r hr_s1]; omega) (by rw [hrel_mod r hr_s1]; omega)
      have hemit := satR1AnsEmitOut_nil_of_ge modeUnique cW n uC (pref + s * s1 + r)
        (satR1Ans modeUnique pN pCat cW φ u1 τ1 (pref + s * s1 + r)) τIn.length
        (getReg_pack8_0 hmd_lt) (hge_pref r)
      rw [satRound1_ansStep_apply modeUnique pN pCat cW x uC τIn outCur (pref + s * s1 + r) _
        (satR0_uLen_pack8 cW n _ _ _ _ _ _ _ _) (hidx_lt r hr_s1),
        hnop, oneWayBlockOpFn_nop, hemit, List.append_nil]
      have hf : satR1Ans modeUnique pN pCat cW φ u1 τ1 (pref + s * s1 + r) = false := by
        refine Bool.eq_false_iff.mpr fun ht => ?_
        obtain ⟨y, hy, hc, hby, hwy⟩ := (hq5 d (by change d < satWMax n + 1; omega)).mp ht
        have := hw1_le y hy hc hby; omega
      congr 1
      rw [satR1StateCore_eq]; dsimp only [uC, w, s1]
      rw [getReg_pack8_0 hmd_lt, getReg_pack8_1 hk_lt, getReg_pack8_2 hisoW,
        getReg_pack8_3 h1_lt, getReg_pack8_4 hw0_lt, getReg_pack8_5 h0_lt,
        getReg_pack8_6 h0_lt, getReg_pack8_7 hj_w, ite_eq_right (hge_pref r),
        hrel_mod r hr_s1, ite_eq_right (by omega : r ≠ 0),
        ite_eq_right (by omega : ¬ r < satWMax n + 1),
        ite_eq_left (by omega : r < 2 * (satWMax n + 1)), hf, ite_eq_right (by simp)]
    · by_cases hdeq : d = w1
      · rw [ite_eq_left (by omega : d ≤ w1), ite_eq_right (by omega : ¬ d + 1 ≤ w1)]
        set uC := pack8 w md kComp isoW 1 w0 0 0 jI
        have hnop := satR1Cmd_nop_of_mod_ne modeUnique pN pCat cW n uC (pref + s * s1 + r)
          (satR1Ans modeUnique pN pCat cW φ u1 τ1 (pref + s * s1 + r))
          (getReg_pack8_0 hmd_lt) (hge_pref r)
          (by rw [hrel_mod r hr_s1]; omega) (by rw [hrel_mod r hr_s1]; omega)
        have hemit := satR1AnsEmitOut_nil_of_ge modeUnique cW n uC (pref + s * s1 + r)
          (satR1Ans modeUnique pN pCat cW φ u1 τ1 (pref + s * s1 + r)) τIn.length
          (getReg_pack8_0 hmd_lt) (hge_pref r)
        rw [satRound1_ansStep_apply modeUnique pN pCat cW x uC τIn outCur (pref + s * s1 + r) _
          (satR0_uLen_pack8 cW n _ _ _ _ _ _ _ _) (hidx_lt r hr_s1),
          hnop, oneWayBlockOpFn_nop, hemit, List.append_nil]
        have ht : satR1Ans modeUnique pN pCat cW φ u1 τ1 (pref + s * s1 + r) = true :=
          (hq5 d (by change d < satWMax n + 1; omega)).mpr (hdeq ▸ hw1_ex)
        congr 1
        rw [satR1StateCore_eq]; dsimp only [uC, w, s1]
        rw [getReg_pack8_0 hmd_lt, getReg_pack8_1 hk_lt, getReg_pack8_2 hisoW,
          getReg_pack8_3 h1_lt, getReg_pack8_4 hw0_lt, getReg_pack8_5 h0_lt,
          getReg_pack8_6 h0_lt, getReg_pack8_7 hj_w, ite_eq_right (hge_pref r),
          hrel_mod r hr_s1, ite_eq_right (by omega : r ≠ 0),
          ite_eq_right (by omega : ¬ r < satWMax n + 1),
          ite_eq_left (by omega : r < 2 * (satWMax n + 1)), ht, ite_eq_left ⟨rfl, rfl⟩,
          show r - (satWMax n + 1) = w1 by omega]
      · rw [ite_eq_right (by omega : ¬ d ≤ w1), ite_eq_right (by omega : ¬ d + 1 ≤ w1)]
        set uC := pack8 w md kComp isoW 1 w0 1 w1 jI
        have hnop := satR1Cmd_nop_of_mod_ne modeUnique pN pCat cW n uC (pref + s * s1 + r)
          (satR1Ans modeUnique pN pCat cW φ u1 τ1 (pref + s * s1 + r))
          (getReg_pack8_0 hmd_lt) (hge_pref r)
          (by rw [hrel_mod r hr_s1]; omega) (by rw [hrel_mod r hr_s1]; omega)
        have hemit := satR1AnsEmitOut_nil_of_ge modeUnique cW n uC (pref + s * s1 + r)
          (satR1Ans modeUnique pN pCat cW φ u1 τ1 (pref + s * s1 + r)) τIn.length
          (getReg_pack8_0 hmd_lt) (hge_pref r)
        rw [satRound1_ansStep_apply modeUnique pN pCat cW x uC τIn outCur (pref + s * s1 + r) _
          (satR0_uLen_pack8 cW n _ _ _ _ _ _ _ _) (hidx_lt r hr_s1),
          hnop, oneWayBlockOpFn_nop, hemit, List.append_nil]
        congr 1
        rw [satR1StateCore_eq]; dsimp only [uC, w, s1]
        rw [getReg_pack8_0 hmd_lt, getReg_pack8_1 hk_lt, getReg_pack8_2 hisoW,
          getReg_pack8_3 h1_lt, getReg_pack8_4 hw0_lt, getReg_pack8_5 h1_lt,
          getReg_pack8_6 hw1_lt, getReg_pack8_7 hj_w, ite_eq_right (hge_pref r),
          hrel_mod r hr_s1, ite_eq_right (by omega : r ≠ 0),
          ite_eq_right (by omega : ¬ r < satWMax n + 1),
          ite_eq_left (by omega : r < 2 * (satWMax n + 1)), ite_eq_right (by omega)]

/-- Single-block reverse-restoration step in Round 1: restores compressed block `i = kComp - 1 - s`
back to `blk_i` identically while dropping 1 bit of arbitrary trailing scratch `trail'`. -/
private theorem satR1_restoreBlock_step (modeUnique : Bool) (pN pFree : Polynomial ℕ) (cW : ℕ)
    (φ : CNF ℕ) (τ₀ u1 τ1 outCur trail' : List Bool) (js : ℕ → ℕ)
    {md kComp isoW s a7 : ℕ}
    (hmd_case : md = 0 ∨ md = 2)
    (hcat : (pFree + pN).eval (encCNF φ).length = τ₀.length)
    (hL_le : pN.eval (encCNF φ).length * satL (encCNF φ).length ≤ pFree.eval (encCNF φ).length)
    (hkComp_le : kComp ≤ pN.eval (encCNF φ).length)
    (hs : s < kComp)
    (hjs : ∀ r < kComp, IsSatThresh (satBaseOff pN (pFree + pN) (encCNF φ).length)
      (satL (encCNF φ).length) (satB (encCNF φ).length) φ τ₀ r (js r))
    (hEntry : satR1EntryMode cW (encCNF φ).length u1 = md ∧
      satR1EntryKComp pN cW (encCNF φ).length u1 = kComp ∧
      satR1EntryIsoW cW (encCNF φ).length u1 = isoW)
    (hτ1_cblk :
      let base := satBaseOff pN (pFree + pN) (encCNF φ).length
      let n := (encCNF φ).length
      let i := kComp - 1 - s
      (τ1.drop (base + i * satL' n)).take (satL' n) =
        satCBlk base (satL n) (satHLen n) (satB n) τ₀ i (js i))
    (htrail : trail'.length = kComp - s)
    (hisoW : isoW < 2 ^ satWBits cW (encCNF φ).length)
    (ha7 : a7 < 2 ^ satWBits cW (encCNF φ).length)
    (hidxB : (if md = 2 then satIsoCount modeUnique (encCNF φ).length else 0) +
        kComp * satStride1 (encCNF φ).length < 2 ^ satWBits cW (encCNF φ).length)
    (hwB : satWMax (encCNF φ).length + pN.eval (encCNF φ).length + satM (encCNF φ).length + 4 <
      2 ^ satWBits cW (encCNF φ).length) :
    let n := (encCNF φ).length
    let s1 := satStride1 n
    let pref := if md = 2 then satIsoCount modeUnique n else 0
    let i := kComp - 1 - s
    let uStart := pack8 (satWBits cW n) md kComp isoW 0 0 0 0 a7
    let τIn := satR1Tape pN pFree φ τ₀ js (i + 1) trail'
    let stepFn := satR1StepFn modeUnique pN pFree cW φ u1 τ1
    let blockRun := fun d =>
      (List.range d).foldl (fun st r => stepFn st (pref + s * s1 + r)) (uStart, τIn, outCur)
    (∀ d ≤ s1, (blockRun d).1.length ≤ 32 * (cW + 1) * (Nat.size n + 1)) ∧
    blockRun s1 =
      (pack8 (satWBits cW n) md kComp isoW 0 0 0 0 0,
       satR1Tape pN pFree φ τ₀ js i (trail'.drop 1), outCur) := by
  classical
  intro n s1 pref i uStart τIn stepFn blockRun
  let x := encCNF φ; let w := satWBits cW n; let pCat := pFree + pN
  let base := satBaseOff pN pCat n; let N := pN.eval n
  let L := satL n; let hLen := satHLen n; let B := satB n
  change pCat.eval n = τ₀.length at hcat
  change N * L ≤ pFree.eval n at hL_le
  change kComp ≤ N at hkComp_le
  change ∀ r < kComp, IsSatThresh base L B φ τ₀ r (js r) at hjs
  change satR1EntryMode cW n u1 = md ∧ satR1EntryKComp pN cW n u1 = kComp ∧
    satR1EntryIsoW cW n u1 = isoW at hEntry
  change (τ1.drop (base + i * satL' n)).take (satL' n) = satCBlk base L hLen B τ₀ i (js i)
    at hτ1_cblk
  change isoW < 2 ^ w at hisoW
  change a7 < 2 ^ w at ha7
  change pref + kComp * s1 < 2 ^ w at hidxB
  change satWMax n + N + satM n + 4 < 2 ^ w at hwB
  have hbase_cat : base + N * L = τ₀.length := (satBaseOff_eqs pN pFree n hL_le).1.trans hcat
  have hB_eq : B = hLen + 1 := rfl
  have hL_ge : 1 ≤ L := by have := satL_ge_two n; omega
  have hhLen_le_L' : hLen ≤ L - 1 := by
    have hB_le : B ≤ L := by dsimp only [L]; rw [satL_eq, satM_eq]; nlinarith
    omega
  have hi_lt_k : i < kComp := by omega
  have hi_lt_N : i < N := by omega
  have h0_lt : 0 < 2 ^ w := by omega
  have h1_lt : 1 < 2 ^ w := by omega
  have hmd_lt : md < 2 ^ w := by rcases hmd_case with rfl | rfl <;> omega
  have hk_lt : kComp < 2 ^ w := by omega
  have hs1_def : s1 = 2 * (satWMax n + 1) + 2 := rfl
  have hs1_pos : 0 < s1 := by omega
  have hidx_lt : ∀ r < s1, pref + s * s1 + r < 2 ^ w := fun r hr => by
    have : (s + 1) * s1 ≤ kComp * s1 := Nat.mul_le_mul_right s1 hs
    nlinarith
  have hrel_div : ∀ r < s1, (pref + s * s1 + r - pref) / s1 = s := fun r hr => by
    rw [show pref + s * s1 + r - pref = s * s1 + r by omega, Nat.mul_comm s,
      Nat.mul_add_div hs1_pos, Nat.div_eq_of_lt hr, add_zero]
  have hrel_mod : ∀ r < s1, (pref + s * s1 + r - pref) % s1 = r := fun r hr => by
    rw [show pref + s * s1 + r - pref = s * s1 + r by omega, Nat.mul_comm s,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hge_pref : ∀ r, ¬ pref + s * s1 + r < pref := fun r => by omega
  have hblockRun_succ : ∀ k, blockRun (k + 1) = stepFn (blockRun k) (pref + s * s1 + k) := fun k =>
    foldl_range_succ (fun st r => stepFn st (pref + s * s1 + r)) (uStart, τIn, outCur) k
  obtain ⟨hj_lt, wMin, hwMin_le, h2j, h3j, hwMin_le_all⟩ := hjs i hi_lt_k
  change js i < satM n at hj_lt
  change wMin ≤ satWMax n at hwMin_le
  change ∃ y, y.length = satM n ∧ satCanonical (satM n) φ y = true ∧ y.getD (js i) false = true ∧
    weightSum (satM n) B (satBlk base L τ₀ i) y = wMin at h2j
  change ∃ y, y.length = satM n ∧ satCanonical (satM n) φ y = true ∧ y.getD (js i) false = false ∧
    weightSum (satM n) B (satBlk base L τ₀ i) y = wMin at h3j
  change ∀ y, y.length = satM n → satCanonical (satM n) φ y = true →
    wMin ≤ weightSum (satM n) B (satBlk base L τ₀ i) y at hwMin_le_all
  have hj_w : js i < 2 ^ w := by omega
  have hj_hLen : js i < 2 ^ hLen := lt_trans hj_lt (satM_lt_two_pow_hLen n)
  have hblk_len : (satBlk base L τ₀ i).length = L :=
    length_satBlk i (by have : (i + 1) * L ≤ N * L := Nat.mul_le_mul_right L hi_lt_N; omega)
  have hjB_le : (js i + 1) * B ≤ L := Nat.mul_le_mul_right B hj_lt
  obtain ⟨wMin', hwMin'_ex, hwMin'_le, _, hthresh⟩ :=
    minWeight_iso_or_threshold (m := satM n) (B := B) (W := satBlk base L τ₀ i)
      (P := fun y => satCanonical (satM n) φ y = true) (by rw [hblk_len]; rfl)
      (by obtain ⟨y, hy, hcan, _, _⟩ := h2j; exact ⟨y, hy, hcan⟩)
  have hwMin_eq : wMin' = wMin := by
    obtain ⟨y1, hy1, hc1, _, hw1⟩ := h2j
    obtain ⟨y2, hy2, hc2, hw2⟩ := hwMin'_ex
    have hle1 := hwMin'_le y1 hy1 hc1
    have hle2 := hwMin_le_all y2 hy2 hc2
    omega
  subst hwMin_eq
  obtain ⟨w0, w1, hw0_ex, hw0_le, hw1_ex, hw1_le, hw1_eq, hw0_add, hdiff⟩ :=
    hthresh (js i) hj_lt h2j h3j
  have hw1_le_max : w1 ≤ satWMax n := by omega
  have hw0_le_max : w0 ≤ satWMax n := by omega
  have hw0_lt : w0 < 2 ^ w := by omega
  have hw1_lt : w1 < 2 ^ w := by omega
  have hq4_iff : ∀ r < satWMax n + 1,
      satR1Ans modeUnique pN pCat cW φ u1 τ1 (pref + s * s1 + r) = true ↔
        ∃ y, y.length = satM n ∧ satCanonical (satM n) φ y = true ∧
          y.getD (js i) false = true ∧
          weightSum (satM n) B (zeroBlockWeight B (js i) (satBlk base L τ₀ i)) y = r := by
    intro r hr
    have hmeta : satR1QMeta modeUnique cW (((n, u1), τ1.length), pref + s * s1 + r) =
        encSatMeta (3, r, 0) := by
      rw [satR1QMeta_eq]; dsimp only
      rw [hEntry.1, ite_eq_right (hge_pref r), hrel_mod r (by omega), ite_eq_left hr]
    have hoff : satR1QOff modeUnique pN pCat cW (((n, u1), τ1.length), pref + s * s1 + r) =
        base + i * satL' n := by
      rw [satR1QOff_eq]; dsimp only
      rw [hEntry.1, hEntry.2.1, ite_eq_right (hge_pref r), hrel_div r (by omega)]
    have hlen : satR1QLen modeUnique cW (((n, u1), τ1.length), pref + s * s1 + r) = satL' n := by
      rw [satR1QLen_eq]; dsimp only
      rw [hEntry.1, ite_eq_right (hge_pref r)]
    unfold satR1Ans; dsimp only
    rw [hmeta, hoff, hlen, hτ1_cblk]
    change decide (encSatQuery ((x, (3, r, 0)), satCBlk base L hLen B τ₀ i (js i)) ∈ satOracle) =
      true ↔ _
    rw [decide_eq_true_iff]
    exact mem_satOracle_q4 φ r (js i) (satBlk base L τ₀ i) hj_hLen (by rw [hblk_len]; exact hjB_le)
  have hq5_iff : ∀ r < satWMax n + 1,
      satR1Ans modeUnique pN pCat cW φ u1 τ1 (pref + s * s1 + (satWMax n + 1 + r)) = true ↔
        ∃ y, y.length = satM n ∧ satCanonical (satM n) φ y = true ∧
          y.getD (js i) false = false ∧
          weightSum (satM n) B (zeroBlockWeight B (js i) (satBlk base L τ₀ i)) y = r := by
    intro r hr
    have hmeta : satR1QMeta modeUnique cW
        (((n, u1), τ1.length), pref + s * s1 + (satWMax n + 1 + r)) = encSatMeta (4, r, 0) := by
      rw [satR1QMeta_eq]; dsimp only
      rw [hEntry.1, ite_eq_right (hge_pref _), hrel_mod _ (by omega),
        ite_eq_right (by omega : ¬ satWMax n + 1 + r < satWMax n + 1),
        ite_eq_left (by omega : satWMax n + 1 + r < 2 * (satWMax n + 1)),
        show satWMax n + 1 + r - (satWMax n + 1) = r by omega]
    have hoff : satR1QOff modeUnique pN pCat cW
        (((n, u1), τ1.length), pref + s * s1 + (satWMax n + 1 + r)) = base + i * satL' n := by
      rw [satR1QOff_eq]; dsimp only
      rw [hEntry.1, hEntry.2.1, ite_eq_right (hge_pref _), hrel_div _ (by omega)]
    have hlen : satR1QLen modeUnique cW
        (((n, u1), τ1.length), pref + s * s1 + (satWMax n + 1 + r)) = satL' n := by
      rw [satR1QLen_eq]; dsimp only
      rw [hEntry.1, ite_eq_right (hge_pref _)]
    unfold satR1Ans; dsimp only
    rw [hmeta, hoff, hlen, hτ1_cblk]
    change decide (encSatQuery ((x, (4, r, 0)), satCBlk base L hLen B τ₀ i (js i)) ∈ satOracle) =
      true ↔ _
    rw [decide_eq_true_iff]
    exact mem_satOracle_q5 φ r (js i) (satBlk base L τ₀ i) hj_hLen (by rw [hblk_len]; exact hjB_le)
  have hhdr_slice : (τIn.drop (base + i * satL' n)).take hLen = encFixed hLen (js i) := by
    have h1 := drop_take_hdr_of_compPref (base := base) (L := L) (hLen := hLen) (B := B)
      (τ₀ := τ₀) (js := js) (k := i + 1) (i := i)
      (suf := satRawSuf base N L τ₀ (i + 1) ++ trail') hB_eq hL_ge hhLen_le_L'
      (by have : (i + 1) * L ≤ N * L := Nat.mul_le_mul_right L hi_lt_N; omega)
      (Nat.lt_succ_self i) (fun r hr => Nat.mul_le_mul_right B (hjs r (by omega)).1)
    have hL' : satL' n = L - 1 := rfl
    rw [hL']; simpa [τIn, satR1Tape, List.append_assoc] using h1
  -- Phase 1 (`r = 0 .. wMax`) & Phase 2 (`r = wMax + 1 .. s1 - 3`)
  have hph1 := satR1_restore_phase1 modeUnique pN pCat cW φ τ₀ u1 τ1 τIn outCur hs
    hmd_lt hk_lt hisoW ha7 hj_hLen hj_w hw0_le_max hw0_lt hidxB hhdr_slice hq4_iff hw0_ex hw0_le
  have hst1 :
      (List.range (satWMax n + 1)).foldl
        (fun st r => stepFn st (pref + s * s1 + r)) (uStart, τIn, outCur) =
      (pack8 w md kComp isoW 1 w0 0 0 (js i), τIn, outCur) := by
    have h := hph1 (satWMax n + 1) (Nat.succ_pos _) le_rfl
    rw [ite_eq_right (by omega : ¬ satWMax n + 1 ≤ w0)] at h
    exact h
  have hph2 := satR1_restore_phase2 modeUnique pN pCat cW φ τ₀ u1 τ1 τIn outCur (a7 := a7) hs
    hmd_lt hk_lt hisoW hj_w hw0_lt hw1_le_max hw1_lt hidxB hst1 hq5_iff hw1_ex hw1_le
  change ∀ d, 1 ≤ d → d ≤ satWMax n + 1 →
    blockRun d = (if d ≤ w0 then pack8 w md kComp isoW 0 0 0 0 (js i)
      else pack8 w md kComp isoW 1 w0 0 0 (js i), τIn, outCur) at hph1
  change ∀ d ≤ satWMax n + 1,
    blockRun ((satWMax n + 1) + d) = (if d ≤ w1 then pack8 w md kComp isoW 1 w0 0 0 (js i)
      else pack8 w md kComp isoW 1 w0 1 w1 (js i), τIn, outCur) at hph2
  set uRdy := pack8 w md kComp isoW 1 w0 1 w1 (js i)
  have hpre2 : blockRun (s1 - 2) = (uRdy, τIn, outCur) := by
    have h := hph2 (satWMax n + 1) le_rfl
    rw [show (satWMax n + 1) + (satWMax n + 1) = s1 - 2 by omega,
      ite_eq_right (by omega : ¬ satWMax n + 1 ≤ w1)] at h
    exact h
  have hbd_pre : ∀ d ≤ s1 - 2,
      (blockRun d).1.length ≤ 32 * (cW + 1) * (Nat.size n + 1) := by
    intro d hd
    by_cases hd0 : d = 0
    · subst hd0; exact satR0_uLen_le_uBound cW n _ _ _ _ _ _ _ _
    · by_cases hd1 : d ≤ satWMax n + 1
      · rw [hph1 d (by omega) hd1]
        split_ifs <;> exact satR0_uLen_le_uBound cW n _ _ _ _ _ _ _ _
      · have h2 := hph2 (d - (satWMax n + 1)) (by omega)
        rw [show (satWMax n + 1) + (d - (satWMax n + 1)) = d by omega] at h2
        rw [h2]; split_ifs <;> exact satR0_uLen_le_uBound cW n _ _ _ _ _ _ _ _
  clear hph1 hph2 hst1 hq4_iff hq5_iff hhdr_slice hw0_ex hw0_le hw1_ex hw1_le hthresh
    hwMin'_ex hwMin'_le h2j h3j hwMin_le_all
  have hjs_B : ∀ r < i, (js r + 1) * B ≤ L := fun r hr =>
    Nat.mul_le_mul_right B (hjs r (by omega)).1
  have hpref_len : (satCompPref base L hLen B τ₀ js i).length = base + i * satL' n :=
    length_satCompPref i hB_eq hL_ge
      (by have : i * L ≤ N * L := Nat.mul_le_mul_right L hi_lt_N.le; omega) hjs_B
  have hsuf_len : (satRawSuf base N L τ₀ (i + 1)).length = (N - 1 - i) * L := by
    rw [length_satRawSuf (by omega) hi_lt_N]; congr 1; omega
  have hτIn_eq : τIn = satCompPref base L hLen B τ₀ js i ++
      satCBlk base L hLen B τ₀ i (js i) ++ satRawSuf base N L τ₀ (i + 1) ++ trail' := by
    dsimp only [τIn, satR1Tape]; rw [satCompPref_succ]
  have hτIn_len : τIn.length = τ₀.length := by
    rw [hτIn_eq]
    have hcLen := length_satCBlk (base := base) (L := L) (hLen := hLen) (B := B) (τ₀ := τ₀)
      i (js i) hB_eq
      (by have : (i + 1) * L ≤ N * L := Nat.mul_le_mul_right L hi_lt_N; omega) hjB_le
    simp only [List.length_append, hpref_len, hcLen, hsuf_len, htrail]
    have hL' : satL' n + 1 = L := satL'_add_one n
    have h1 : (i + 1) * satL' n + (i + 1) = (i + 1) * L := by
      calc (i + 1) * satL' n + (i + 1) = (i + 1) * (satL' n + 1) := by ring
        _ = (i + 1) * L := by rw [hL']
    have h2 : (i + 1) * L + (N - 1 - i) * L = N * L := by
      have hN1 : (i + 1) + (N - 1 - i) = N := by omega
      calc (i + 1) * L + (N - 1 - i) * L = ((i + 1) + (N - 1 - i)) * L := by ring
        _ = N * L := by rw [hN1]
    have hi_s : kComp - s = i + 1 := by omega
    have h3 : i * satL' n + (L - 1) = (i + 1) * satL' n := by
      have : L - 1 = satL' n := rfl
      rw [this]; ring
    omega
  have hsum_le : i * satL' n + L + (N - 1 - i) * L ≤ N * L := by
    have hL' : satL' n + 1 = L := satL'_add_one n
    have : i * satL' n ≤ i * L := Nat.mul_le_mul_left i (by omega)
    have hN1 : i + 1 + (N - 1 - i) = N := by omega
    calc i * satL' n + L + (N - 1 - i) * L
        ≤ i * L + L + (N - 1 - i) * L := by omega
      _ = (i + 1 + (N - 1 - i)) * L := by ring
      _ = N * L := by rw [hN1]
  have hwSlot_eq : encFixed B (w1 - w0) = ((satBlk base L τ₀ i).drop (js i * B)).take B := by
    rw [← hdiff]
    rw [blockWeightAt_eq]
    have hlen : (((satBlk base L τ₀ i).drop (js i * B)).take B).length = B := by
      rw [List.length_take, List.length_drop, hblk_len]
      have : js i * B + B = (js i + 1) * B := by ring
      omega
    have hdec := encFixed_decFixed (((satBlk base L τ₀ i).drop (js i * B)).take B)
    rwa [hlen] at hdec
  have hrest := restoreSlice_spec
    (pref := satCompPref base L hLen B τ₀ js i) (blk := satBlk base L τ₀ i)
    (suf := satRawSuf base N L τ₀ (i + 1)) (trail' := trail')
    (hdr := encFixed hLen (js i)) (off := js i * B) (B := B) (hLen := hLen) (Δ := 1)
    (length_encFixed hLen (js i)) hB_eq
    (by
      rw [hblk_len]
      have : js i * B + B = (js i + 1) * B := by ring
      omega) (by omega)
  set cmd1 := restoreSliceCmd1 (base + i * satL' n) ((L - B) + (N - 1 - i) * L) hLen
  set τMid := applyBlockCmd cmd1 τIn
  have hcmd1_bound : (base + i * satL' n) + ((L - B) + (N - 1 - i) * L) +
      (List.replicate hLen false).length ≤ τIn.length := by
    rw [hτIn_len, List.length_replicate]
    have hB_le : B ≤ L := le_trans (Nat.le_mul_of_pos_left B (by omega : 0 < js i + 1)) hjB_le
    omega
  have hstep_m2 : blockRun (s1 - 1) = (uRdy, τMid, outCur) := by
    rw [show s1 - 1 = (s1 - 2) + 1 by omega, hblockRun_succ (s1 - 2), hpre2]
    dsimp only [stepFn, satR1StepFn]
    rw [satRound1_ansStep_apply modeUnique pN pCat cW x uRdy τIn outCur
      (pref + s * s1 + (s1 - 2)) _ (satR0_uLen_pack8 cW n _ _ _ _ _ _ _ _)
      (hidx_lt (s1 - 2) (by omega))]
    have hcmd_eq : satR1Cmd modeUnique pN pCat cW
        ((n, uRdy), (pref + s * s1 + (s1 - 2), satR1Ans modeUnique pN pCat cW φ u1 τ1
          (pref + s * s1 + (s1 - 2)))) = encBlockCmd cmd1 := by
      rw [satR1Cmd_eq]; dsimp only [uRdy, w, s1, base, N, L, hLen, B, cmd1]
      rw [getReg_pack8_0 hmd_lt, getReg_pack8_1 hk_lt, ite_eq_right (hge_pref _),
        hrel_div _ (by omega), hrel_mod _ (by omega), ite_eq_left rfl]
    have hemit := satR1AnsEmitOut_nil_of_ge modeUnique cW n uRdy (pref + s * s1 + (s1 - 2))
      (satR1Ans modeUnique pN pCat cW φ u1 τ1 (pref + s * s1 + (s1 - 2))) τIn.length
      (getReg_pack8_0 hmd_lt) (hge_pref _)
    have hst : satR1StateCore modeUnique cW
        ((((n, uRdy), (pref + s * s1 + (s1 - 2), satR1Ans modeUnique pN pCat cW φ u1 τ1
          (pref + s * s1 + (s1 - 2)))), τIn.length),
         (τIn.drop (satR1HdrOff modeUnique pN pCat cW
           (((n, uRdy), (pref + s * s1 + (s1 - 2), satR1Ans modeUnique pN pCat cW φ u1 τ1
             (pref + s * s1 + (s1 - 2)))), τIn.length))).take hLen) = uRdy := by
      rw [satR1StateCore_eq]; dsimp only [uRdy, w, s1]
      rw [getReg_pack8_0 hmd_lt, getReg_pack8_1 hk_lt, getReg_pack8_2 hisoW,
        getReg_pack8_3 h1_lt, getReg_pack8_4 hw0_lt, getReg_pack8_5 h1_lt,
        getReg_pack8_6 hw1_lt, getReg_pack8_7 hj_w,
        ite_eq_right (hge_pref _), hrel_mod _ (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    rw [hcmd_eq, hemit, hst, List.append_nil]
    dsimp only [τMid, cmd1]; rw [restoreSliceCmd1_eq]
    rw [oneWayBlockOpFn_delWindow hcmd1_bound]
  set cmd2 := restoreSliceCmd2 (base + i * satL' n) (js i * B)
    ((L - (js i + 1) * B) + (N - 1 - i) * L) (encFixed B (w1 - w0))
  have hτMid_len : τMid.length = τIn.length := by
    dsimp only [τMid, cmd1]; rw [restoreSliceCmd1_eq, applyBlockCmd_delWindow]
    rw [ite_eq_left hcmd1_bound]
    have hsub : (base + i * satL' n) + ((L - B) + (N - 1 - i) * L) + hLen ≤ τIn.length := by
      simpa [List.length_replicate] using hcmd1_bound
    simp only [List.length_append, List.length_take, List.length_drop, List.length_replicate]
    omega
  have hcmd2_bound : (base + i * satL' n + js i * B) +
      ((L - (js i + 1) * B) + (N - 1 - i) * L) + (encFixed B (w1 - w0)).length ≤ τMid.length := by
    rw [hτMid_len, hτIn_len, length_encFixed]
    have : js i * B + B = (js i + 1) * B := by ring
    omega
  have hτOut_eq : applyBlockCmd cmd2 τMid =
      satCompPref base L hLen B τ₀ js i ++ satRawSuf base N L τ₀ i ++ trail'.drop 1 := by
    rw [hpref_len, hblk_len, hsuf_len, ← hwSlot_eq,
      show L - (js i * B + B) = L - (js i + 1) * B by congr 1; ring,
      show js i * B + B = (js i + 1) * B by ring] at hrest
    have hτIn' : satCompPref base L hLen B τ₀ js i ++
        (encFixed hLen (js i) ++ (satBlk base L τ₀ i).take (js i * B) ++
          (satBlk base L τ₀ i).drop ((js i + 1) * B)) ++
        satRawSuf base N L τ₀ (i + 1) ++ trail' = τIn := hτIn_eq.symm
    dsimp only at hrest
    rw [hτIn'] at hrest
    dsimp only [τMid, cmd1, cmd2]
    rw [hrest, satRawSuf_cons hi_lt_N]; simp only [List.append_assoc]
  have hstep_m1 : blockRun s1 =
      (pack8 w md kComp isoW 0 0 0 0 0,
       satCompPref base L hLen B τ₀ js i ++ satRawSuf base N L τ₀ i ++ trail'.drop 1, outCur) := by
    rw [show s1 = (s1 - 1) + 1 by omega, hblockRun_succ (s1 - 1), hstep_m2]
    dsimp only [stepFn, satR1StepFn]
    rw [satRound1_ansStep_apply modeUnique pN pCat cW x uRdy τMid outCur
      (pref + s * s1 + (s1 - 1)) _ (satR0_uLen_pack8 cW n _ _ _ _ _ _ _ _)
      (hidx_lt (s1 - 1) (by omega))]
    have hcmd_eq : satR1Cmd modeUnique pN pCat cW
        ((n, uRdy), (pref + s * s1 + (s1 - 1), satR1Ans modeUnique pN pCat cW φ u1 τ1
          (pref + s * s1 + (s1 - 1)))) = encBlockCmd cmd2 := by
      rw [satR1Cmd_eq]; dsimp only [uRdy, w, s1, base, N, L, hLen, B, cmd2]
      rw [getReg_pack8_0 hmd_lt, getReg_pack8_1 hk_lt, getReg_pack8_4 hw0_lt,
        getReg_pack8_6 hw1_lt, getReg_pack8_7 hj_w, ite_eq_right (hge_pref _),
        hrel_div _ (by omega), hrel_mod _ (by omega),
        ite_eq_right (by omega), ite_eq_left rfl]
    have hemit := satR1AnsEmitOut_nil_of_ge modeUnique cW n uRdy (pref + s * s1 + (s1 - 1))
      (satR1Ans modeUnique pN pCat cW φ u1 τ1 (pref + s * s1 + (s1 - 1))) τMid.length
      (getReg_pack8_0 hmd_lt) (hge_pref _)
    have hst : satR1StateCore modeUnique cW
        ((((n, uRdy), (pref + s * s1 + (s1 - 1), satR1Ans modeUnique pN pCat cW φ u1 τ1
          (pref + s * s1 + (s1 - 1)))), τMid.length),
         (τMid.drop (satR1HdrOff modeUnique pN pCat cW
           (((n, uRdy), (pref + s * s1 + (s1 - 1), satR1Ans modeUnique pN pCat cW φ u1 τ1
             (pref + s * s1 + (s1 - 1)))), τMid.length))).take hLen) =
        pack8 w md kComp isoW 0 0 0 0 0 := by
      rw [satR1StateCore_eq]; dsimp only [uRdy, w, s1]
      rw [getReg_pack8_0 hmd_lt, getReg_pack8_1 hk_lt, getReg_pack8_2 hisoW,
        ite_eq_right (hge_pref _), hrel_mod _ (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    rw [hcmd_eq, hemit, hst, List.append_nil]
    dsimp only [cmd2]; rw [restoreSliceCmd2_eq]
    rw [oneWayBlockOpFn_insWindow hcmd2_bound]
    exact Prod.ext rfl (Prod.ext hτOut_eq rfl)
  refine ⟨fun d hd => ?_, hstep_m1⟩
  by_cases hd2 : d ≤ s1 - 2
  · exact hbd_pre d hd2
  · by_cases hd3 : d = s1 - 1
    · rw [hd3, hstep_m2]; exact satR0_uLen_le_uBound cW n _ _ _ _ _ _ _ _
    · have : d = s1 := by omega
      rw [this, hstep_m1]; exact satR0_uLen_le_uBound cW n _ _ _ _ _ _ _ _

/-- Reverse-order restoration of all `kComp` compressed blocks (`s = 0 .. kComp - 1`) in Round 1,
restoring `τ₀` identically from arbitrary trailing scratch `trail'` of length `kComp`. -/
theorem satR1_restoreLoop (modeUnique : Bool) (pN pFree : Polynomial ℕ) (cW : ℕ)
    (φ : CNF ℕ) (τ₀ u1 τ1 outCur trail' : List Bool) (js : ℕ → ℕ)
    {md kComp isoW a7 : ℕ}
    (hmd_case : md = 0 ∨ md = 2)
    (hcat : (pFree + pN).eval (encCNF φ).length = τ₀.length)
    (hL_le : pN.eval (encCNF φ).length * satL (encCNF φ).length ≤ pFree.eval (encCNF φ).length)
    (hkComp_le : kComp ≤ pN.eval (encCNF φ).length)
    (hjs : ∀ r < kComp, IsSatThresh (satBaseOff pN (pFree + pN) (encCNF φ).length)
      (satL (encCNF φ).length) (satB (encCNF φ).length) φ τ₀ r (js r))
    (hEntry : satR1EntryMode cW (encCNF φ).length u1 = md ∧
      satR1EntryKComp pN cW (encCNF φ).length u1 = kComp ∧
      satR1EntryIsoW cW (encCNF φ).length u1 = isoW)
    (hτ1_cblk : ∀ i < kComp,
      let base := satBaseOff pN (pFree + pN) (encCNF φ).length
      let n := (encCNF φ).length
      (τ1.drop (base + i * satL' n)).take (satL' n) =
        satCBlk base (satL n) (satHLen n) (satB n) τ₀ i (js i))
    (htrail : trail'.length = kComp)
    (hisoW : isoW < 2 ^ satWBits cW (encCNF φ).length)
    (ha7 : a7 < 2 ^ satWBits cW (encCNF φ).length)
    (hidxB : (if md = 2 then satIsoCount modeUnique (encCNF φ).length else 0) +
        kComp * satStride1 (encCNF φ).length < 2 ^ satWBits cW (encCNF φ).length)
    (hwB : satWMax (encCNF φ).length + pN.eval (encCNF φ).length + satM (encCNF φ).length + 4 <
      2 ^ satWBits cW (encCNF φ).length) :
    let n := (encCNF φ).length
    let s1 := satStride1 n
    let pref := if md = 2 then satIsoCount modeUnique n else 0
    let uStart := pack8 (satWBits cW n) md kComp isoW 0 0 0 0 a7
    let τStart := satR1Tape pN pFree φ τ₀ js kComp trail'
    let stepFn := satR1StepFn modeUnique pN pFree cW φ u1 τ1
    (∀ d ≤ kComp * s1,
      ((List.range d).foldl (fun st r => stepFn st (pref + r)) (uStart, τStart, outCur)).1.length ≤
        32 * (cW + 1) * (Nat.size n + 1)) ∧
    (List.range (kComp * s1)).foldl (fun st r => stepFn st (pref + r)) (uStart, τStart, outCur) =
      (pack8 (satWBits cW n) md kComp isoW 0 0 0 0 (if kComp = 0 then a7 else 0), τ₀, outCur) := by
  intro n s1 pref uStart τStart stepFn
  let pCat := pFree + pN; let x := encCNF φ; let w := satWBits cW n
  let base := satBaseOff pN pCat n; let N := pN.eval n; let L := satL n
  let hLen := satHLen n; let B := satB n
  change pCat.eval n = τ₀.length at hcat
  change N * L ≤ pFree.eval n at hL_le
  change kComp ≤ N at hkComp_le
  change isoW < 2 ^ w at hisoW
  change a7 < 2 ^ w at ha7
  change satWMax n + N + satM n + 4 < 2 ^ w at hwB
  have hbase_cat : base + N * L = τ₀.length := (satBaseOff_eqs pN pFree n hL_le).1.trans hcat
  have h0_lt : 0 < 2 ^ w := by omega
  have hind : ∀ s ≤ kComp,
      (∀ d ≤ s * s1,
        ((List.range d).foldl (fun st r => stepFn st (pref + r))
          (uStart, τStart, outCur)).1.length ≤ 32 * (cW + 1) * (Nat.size n + 1)) ∧
      (List.range (s * s1)).foldl (fun st r => stepFn st (pref + r)) (uStart, τStart, outCur) =
        (pack8 w md kComp isoW 0 0 0 0 (if s = 0 then a7 else 0),
         satCompPref base L hLen B τ₀ js (kComp - s) ++ satRawSuf base N L τ₀ (kComp - s) ++
           trail'.drop s, outCur) := by
    intro s hs
    induction s with
    | zero =>
      refine ⟨fun d hd => by
        have : d = 0 := by omega
        subst this; exact satR0_uLen_le_uBound cW n _ _ _ _ _ _ _ _,
        by simp only [Nat.zero_mul, List.range_zero, List.foldl_nil, Nat.sub_zero, List.drop_zero,
          ↓reduceIte]; rfl⟩
    | succ s ih =>
      obtain ⟨hbd_s, hst_s⟩ := ih (by omega)
      have hm_succ : (s + 1) * s1 = s * s1 + s1 := by ring
      have ha7' : (if s = 0 then a7 else 0) < 2 ^ w := by split_ifs <;> omega
      have hi_eq : kComp - 1 - s + 1 = kComp - s := by omega
      have hstep := satR1_restoreBlock_step modeUnique pN pFree cW φ τ₀ u1 τ1 outCur
        (trail'.drop s) js hmd_case hcat hL_le hkComp_le (by omega : s < kComp) hjs hEntry
        (hτ1_cblk (kComp - 1 - s) (by omega)) (by rw [List.length_drop, htrail])
        hisoW ha7' hidxB hwB
      change (∀ d ≤ s1,
          ((List.range d).foldl (fun st r => stepFn st (pref + s * s1 + r))
            (pack8 w md kComp isoW 0 0 0 0 (if s = 0 then a7 else 0),
             satCompPref base L hLen B τ₀ js (kComp - 1 - s + 1) ++
               satRawSuf base N L τ₀ (kComp - 1 - s + 1) ++ trail'.drop s, outCur)).1.length ≤
            32 * (cW + 1) * (Nat.size n + 1)) ∧
        (List.range s1).foldl (fun st r => stepFn st (pref + s * s1 + r))
          (pack8 w md kComp isoW 0 0 0 0 (if s = 0 then a7 else 0),
           satCompPref base L hLen B τ₀ js (kComp - 1 - s + 1) ++
             satRawSuf base N L τ₀ (kComp - 1 - s + 1) ++ trail'.drop s, outCur) =
          (pack8 w md kComp isoW 0 0 0 0 0,
           satCompPref base L hLen B τ₀ js (kComp - 1 - s) ++
             satRawSuf base N L τ₀ (kComp - 1 - s) ++ (trail'.drop s).drop 1, outCur) at hstep
      have hfold_eq : ∀ d,
          (List.range (s * s1 + d)).foldl (fun st r => stepFn st (pref + r))
              (uStart, τStart, outCur) =
            (List.range d).foldl (fun st r => stepFn st (pref + s * s1 + r))
              (pack8 w md kComp isoW 0 0 0 0 (if s = 0 then a7 else 0),
               satCompPref base L hLen B τ₀ js (kComp - 1 - s + 1) ++
                 satRawSuf base N L τ₀ (kComp - 1 - s + 1) ++ trail'.drop s, outCur) := by
        intro d
        rw [foldl_range_add, hst_s, hi_eq]
        congr 1; funext st r; congr 1; omega
      refine ⟨fun d hd => ?_, ?_⟩
      · by_cases hds : d ≤ s * s1
        · exact hbd_s d hds
        · rw [show d = s * s1 + (d - s * s1) by omega, hfold_eq]
          exact hstep.1 (d - s * s1) (by omega)
      · rw [hm_succ, hfold_eq s1, hstep.2, List.drop_drop,
          show kComp - 1 - s = kComp - (s + 1) by omega]
        simp
  obtain ⟨hbd, hfin⟩ := hind kComp le_rfl
  refine ⟨hbd, ?_⟩
  rw [hfin]
  simp only [Nat.sub_self, satCompPref_zero, List.drop_of_length_le htrail.le, List.append_nil]
  rw [satUntouch_append_satRawSuf_zero hbase_cat]

end Round1Trace

end Papers.arxiv_2512_09374
