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

public import Papers.arxiv_2512_09374.OracleCatalyticSATOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Simps.Basic

/-!
# Explicit `FL` and `1way-inplaceFL` Rounds for Two-Round Catalytic SAT

This module constructs the two `NonAdaptiveStreamRound`s (`satRound0` and `satRound1`) powering
both the Unique-SAT Lemma (`oracle.tex:248-254`) and Theorem `thm:fsat` (`oracle.tex:266-275`):

* `satRound0`: asks `(q_1, q_2, q_3)` across all `N` blocks; discovers UNSAT, an isolating block
  `i*`, or compresses every block `0 .. N - 1` via `compressSliceCmd1` / `compressSliceCmd2` to
  free the trailing slice `[pFree.eval |x|, pCat.eval |x|)`.
* `satRound1`: emits the UNSAT / isolation output onto the persistent write-only output tape and
  restores every compressed block in reverse order via `restoreSliceCmd1` / `restoreSliceCmd2`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
open Cslib Cslib.Complexity Cslib.Logic.PL

/-! ### 1. Packed-Register Width and Space Combinators -/

section RegHelpers

/-- Register bit-width `cW * (Nat.size (n + 1) + 1)` holding all polynomial-bounded counters. -/
@[expose] def satWBits (cW n : ℕ) : ℕ := cW * (Nat.size (n + 1) + 1)

theorem satWBits_eq (cW n : ℕ) :
    satWBits cW n = cW * (Nat.size (n + 1) + 1) := rfl

/-- Pack 8 natural-number registers of width `w`. -/
@[expose] def pack8 (w a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) : List Bool :=
  packRegs w [a0, a1, a2, a3, a4, a5, a6, a7]

theorem length_pack8 (w a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) :
    (pack8 w a0 a1 a2 a3 a4 a5 a6 a7).length = 8 * w := by
  simpa [pack8] using length_packRegs w [a0, a1, a2, a3, a4, a5, a6, a7]

theorem oc_budget_boolAnd {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {a b : α → Bool}
    (ha : ComputableInSpace a encIn encBool Bs) (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => a x && b x) encIn encBool Bs :=
  (budget_ite ha hb (budget_const false)).of_enc_eq fun x => by cases a x <;> rfl

theorem oc_budget_boolNot {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {a : α → Bool}
    (ha : ComputableInSpace a encIn encBool Bs) :
    ComputableInSpace (fun x => !a x) encIn encBool Bs :=
  (budget_ite ha (budget_const false) (budget_const true)).of_enc_eq fun x => by cases a x <;> rfl

theorem budget_satWBits {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} (cW : ℕ) {n : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) :
    ComputableInSpace (fun a => satWBits cW (n a)) encIn encNat Bs :=
  budget_natMul (budget_const cW) (budget_natSucc (budget_natSize (budget_natSucc hn)))

theorem satWBits_bound_of_size {α : Type} {Bs : α → ℕ} (cW : ℕ) {n : α → ℕ}
    (hsz : ∀ a, Nat.size (n a) ≤ Bs a) : (fun a => satWBits cW (n a)) ≼ Bs :=
  ⟨2 * cW, fun a => by
    unfold satWBits
    have h1 := size_succ_le_size_add_one (n a)
    have h2 := hsz a
    nlinarith⟩

theorem satHLen_bound_of_size {α : Type} {Bs : α → ℕ} {n : α → ℕ}
    (hsz : ∀ a, Nat.size (n a) ≤ Bs a) : (fun a => satHLen (n a)) ≼ Bs :=
  ⟨2, fun a => by
    dsimp only; rw [satHLen_eq]
    have h1 := size_succ_le_size_add_one (n a)
    have h2 := hsz a
    omega⟩

theorem satB_bound_of_size {α : Type} {Bs : α → ℕ} {n : α → ℕ}
    (hsz : ∀ a, Nat.size (n a) ≤ Bs a) : (fun a => satB (n a)) ≼ Bs :=
  ⟨3, fun a => by
    dsimp only; rw [satB_eq]
    have h1 := size_succ_le_size_add_one (n a)
    have h2 := hsz a
    omega⟩

theorem size_stateCtx_fst_le (p : StateCtx × List Bool) :
    Nat.size p.1.1.1.1 ≤ (encPair encStateCtx encBits p).length := by
  have hlen : Nat.size p.1.1.1.1 = (Nat.bits p.1.1.1.1).length := (Nat.size_eq_bits_len _).symm
  rw [hlen]
  simp only [encStateCtx_apply, length_encPair, encNat_apply, encBits_apply, encBool_apply,
    List.length_singleton]
  omega

theorem size_auxCtx_fst_le (c : AuxCtx) :
    Nat.size c.1.1 ≤ (encAuxCtx c).length := by
  have hlen : Nat.size c.1.1 = (Nat.bits c.1.1).length := (Nat.size_eq_bits_len _).symm
  rw [hlen]
  simp only [encAuxCtx_apply, length_encPair, encNat_apply, encBits_apply, encBool_apply,
    List.length_singleton]
  omega

theorem budget_pack8 {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {w a0 a1 a2 a3 a4 a5 a6 a7 : α → ℕ}
    (hw : ComputableInSpace w encIn encNat Bs) (hwB : w ≼ Bs)
    (h0 : ComputableInSpace a0 encIn encNat Bs) (h1 : ComputableInSpace a1 encIn encNat Bs)
    (h2 : ComputableInSpace a2 encIn encNat Bs) (h3 : ComputableInSpace a3 encIn encNat Bs)
    (h4 : ComputableInSpace a4 encIn encNat Bs) (h5 : ComputableInSpace a5 encIn encNat Bs)
    (h6 : ComputableInSpace a6 encIn encNat Bs) (h7 : ComputableInSpace a7 encIn encNat Bs) :
    ComputableInSpace
      (fun a => pack8 (w a) (a0 a) (a1 a) (a2 a) (a3 a) (a4 a) (a5 a) (a6 a) (a7 a))
      encIn encBits Bs := by
  have hcat :=
    budget_bitsAppend (budget_encFixed hw h0 hwB)
    (budget_bitsAppend (budget_encFixed hw h1 hwB)
    (budget_bitsAppend (budget_encFixed hw h2 hwB)
    (budget_bitsAppend (budget_encFixed hw h3 hwB)
    (budget_bitsAppend (budget_encFixed hw h4 hwB)
    (budget_bitsAppend (budget_encFixed hw h5 hwB)
    (budget_bitsAppend (budget_encFixed hw h6 hwB) (budget_encFixed hw h7 hwB)))))))
  exact hcat.of_enc_eq fun a => by
    simp [pack8, packRegs_eq]

theorem satWBits_mul_le (cW n : ℕ) : 8 * satWBits cW n ≤ 16 * cW * (Nat.size n + 1) := by
  unfold satWBits
  have h := size_succ_le_size_add_one n
  nlinarith

theorem length_frame_pack8_le (cW n a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) :
    (false :: frame (pack8 (satWBits cW n) a0 a1 a2 a3 a4 a5 a6 a7)).length ≤
      32 * (cW + 1) * (Nat.size n + 1) := by
  simp only [List.length_cons, length_frame, length_pack8]
  have h := satWBits_mul_le cW n
  nlinarith

/-- End-aligned base offset `pCat.eval n - pN.eval n * satL n` placing the `N` blocks directly
adjacent to the end of the catalytic tape. -/
@[expose] def satBaseOff (pN pCat : Polynomial ℕ) (n : ℕ) : ℕ :=
  pCat.eval n - pN.eval n * satL n

theorem satBaseOff_eq (pN pCat : Polynomial ℕ) (n : ℕ) :
    satBaseOff pN pCat n =
      (pCat.eval n - pN.eval n * satL n) := rfl

theorem budget_satBaseOff {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    (pN pCat : Polynomial ℕ) {n : α → ℕ} (hn : ComputableInSpace n encIn encNat Bs) :
    ComputableInSpace (fun a => satBaseOff pN pCat (n a)) encIn encNat Bs :=
  budget_natSub (budget_polyEval pCat hn) (budget_natMul (budget_polyEval pN hn) (budget_satL hn))

end RegHelpers

/-! ### 2. Round 0 (`satRound0`): Weight-Isolation Scan and In-Place Block Compression -/

section Round0

variable (pN pCat : Polynomial ℕ) (cW : ℕ)

/-- Number of queries emitted by Round 0: `pN.eval n * satStride0 n`. -/
@[expose] def satR0QCount (ctx : QueryCtx) : ℕ :=
  pN.eval ctx.1.1 * satStride0 ctx.1.1

theorem satR0QCount_eq (ctx : QueryCtx) :
    satR0QCount pN ctx =
      (pN.eval ctx.1.1 * satStride0 ctx.1.1) := rfl

/-- Catalytic slice offset for Round 0 query `p.2`: `satBaseOff + (idx / stride0) * L`. -/
@[expose] def satR0QOff (p : QueryCtx × ℕ) : ℕ :=
  let n := p.1.1.1
  let i := p.2 / satStride0 n
  satBaseOff pN pCat n + i * satL n

theorem satR0QOff_eq (p : QueryCtx × ℕ) :
    satR0QOff pN pCat p =
      (let n := p.1.1.1
      let i := p.2 / satStride0 n
      satBaseOff pN pCat n + i * satL n) := rfl

/-- Catalytic slice length for Round 0 query `p.2`: `satL n`. -/
@[expose] def satR0QLen (p : QueryCtx × ℕ) : ℕ :=
  satL p.1.1.1

theorem satR0QLen_eq (p : QueryCtx × ℕ) :
    satR0QLen p =
      (satL p.1.1.1) := rfl

/-- Metadata encoding for Round 0 query `p.2` (`q_1`, `q_2`, `q_3`, or dummy `q_1(0)`). -/
@[expose] def satR0QMeta (p : QueryCtx × ℕ) : List Bool :=
  let n := p.1.1.1
  let m := satM n
  let wMax := satWMax n
  let r := p.2 % satStride0 n
  if r < wMax + 1 then encSatMeta (0, r, 0)
  else if r < (wMax + 1) * (2 * m + 1) then
    let t := r - (wMax + 1)
    let w := t / (2 * m)
    let rem := t % (2 * m)
    let j := rem / 2
    let qKind := if rem % 2 = 0 then 1 else 2
    encSatMeta (qKind, w, j)
  else encSatMeta (0, 0, 0)

theorem satR0QMeta_eq (p : QueryCtx × ℕ) :
    satR0QMeta p =
      (let n := p.1.1.1
      let m := satM n
      let wMax := satWMax n
      let r := p.2 % satStride0 n
      if r < wMax + 1 then encSatMeta (0, r, 0)
      else if r < (wMax + 1) * (2 * m + 1) then
        let t := r - (wMax + 1)
        let w := t / (2 * m)
        let rem := t % (2 * m)
        let j := rem / 2
        let qKind := if rem % 2 = 0 then 1 else 2
        encSatMeta (qKind, w, j)
      else encSatMeta (0, 0, 0)) := rfl

/-- Round 0 `initStep` state output: 8 zeroed registers of width `satWBits cW n`. -/
@[expose] def satR0InitOut (p : StateCtx × List Bool) : List Bool :=
  pack8 (satWBits cW p.1.1.1.1) 0 0 0 0 0 0 0 0

/-- Round 0 `ansStep` pure state update on `((n, u), (idx, bit))`. -/
@[expose] def satR0StateCore (n : ℕ) (u : List Bool) (idx : ℕ) (bit : Bool) : List Bool :=
  let w := satWBits cW n
  let m := satM n
  let wMax := satWMax n
  let s0 := satStride0 n
  let N := pN.eval n
  let i := idx / s0
  let r := idx % s0
  let mode := getReg w u 0
  let satSeen := getReg w u 1
  let wMin := getReg w u 2
  let hasT := getReg w u 3
  let jT := getReg w u 4
  let b2 := getReg w u 5
  let isoI := getReg w u 6
  let isoW := getReg w u 7
  let nextRegs : List Bool :=
    if mode ≠ 0 then
      pack8 w mode satSeen wMin hasT jT b2 isoI isoW
    else if r < wMax + 1 then
      if satSeen = 0 ∧ bit = true then pack8 w 0 1 r 0 0 0 isoI isoW
      else pack8 w 0 satSeen wMin hasT jT b2 isoI isoW
    else if r < (wMax + 1) * (2 * m + 1) then
      let t := r - (wMax + 1)
      let wv := t / (2 * m)
      let rem := t % (2 * m)
      let j := rem / 2
      let isQ3 := rem % 2
      if satSeen = 1 ∧ wv = wMin then
        if isQ3 = 0 then
          pack8 w 0 1 wMin hasT jT (if bit then 1 else 0) isoI isoW
        else if hasT = 0 ∧ b2 = 1 ∧ bit = true then
          pack8 w 0 1 wMin 1 j b2 isoI isoW
        else pack8 w 0 1 wMin hasT jT b2 isoI isoW
      else pack8 w 0 satSeen wMin hasT jT b2 isoI isoW
    else if r = s0 - 2 then
      if satSeen = 0 then pack8 w 1 0 0 0 0 0 0 0
      else if hasT = 0 then pack8 w 2 1 wMin 0 0 0 i wMin
      else pack8 w 0 1 wMin 1 jT b2 isoI isoW
    else
      pack8 w 0 0 0 0 0 0 isoI isoW
  if idx + 1 = N * s0 then
    let mode' := getReg w nextRegs 0
    let isoI' := getReg w nextRegs 6
    let isoW' := getReg w nextRegs 7
    if mode' = 0 then [true]
    else false :: frame (pack8 w mode' isoI' isoW' 0 0 0 0 0)
  else nextRegs

theorem satR0StateCore_eq (n : ℕ) (u : List Bool) (idx : ℕ) (bit : Bool) :
    satR0StateCore pN cW n u idx bit =
      (let w := satWBits cW n
      let m := satM n
      let wMax := satWMax n
      let s0 := satStride0 n
      let N := pN.eval n
      let i := idx / s0
      let r := idx % s0
      let mode := getReg w u 0
      let satSeen := getReg w u 1
      let wMin := getReg w u 2
      let hasT := getReg w u 3
      let jT := getReg w u 4
      let b2 := getReg w u 5
      let isoI := getReg w u 6
      let isoW := getReg w u 7
      let nextRegs : List Bool :=
        if mode ≠ 0 then
          pack8 w mode satSeen wMin hasT jT b2 isoI isoW
        else if r < wMax + 1 then
          if satSeen = 0 ∧ bit = true then pack8 w 0 1 r 0 0 0 isoI isoW
          else pack8 w 0 satSeen wMin hasT jT b2 isoI isoW
        else if r < (wMax + 1) * (2 * m + 1) then
          let t := r - (wMax + 1)
          let wv := t / (2 * m)
          let rem := t % (2 * m)
          let j := rem / 2
          let isQ3 := rem % 2
          if satSeen = 1 ∧ wv = wMin then
            if isQ3 = 0 then
              pack8 w 0 1 wMin hasT jT (if bit then 1 else 0) isoI isoW
            else if hasT = 0 ∧ b2 = 1 ∧ bit = true then
              pack8 w 0 1 wMin 1 j b2 isoI isoW
            else pack8 w 0 1 wMin hasT jT b2 isoI isoW
          else pack8 w 0 satSeen wMin hasT jT b2 isoI isoW
        else if r = s0 - 2 then
          if satSeen = 0 then pack8 w 1 0 0 0 0 0 0 0
          else if hasT = 0 then pack8 w 2 1 wMin 0 0 0 i wMin
          else pack8 w 0 1 wMin 1 jT b2 isoI isoW
        else
          pack8 w 0 0 0 0 0 0 isoI isoW
      if idx + 1 = N * s0 then
        let mode' := getReg w nextRegs 0
        let isoI' := getReg w nextRegs 6
        let isoW' := getReg w nextRegs 7
        if mode' = 0 then [true]
        else false :: frame (pack8 w mode' isoI' isoW' 0 0 0 0 0)
      else nextRegs) := rfl

/-- Round 0 `ansStep` tape command on `AuxCtx`. -/
@[expose] def satR0Cmd (c : AuxCtx) : List Bool :=
  let n := c.1.1
  let u := c.1.2
  let idx := c.2.1
  let w := satWBits cW n
  let hLen := satHLen n
  let B := satB n
  let L := satL n
  let L' := satL' n
  let s0 := satStride0 n
  let N := pN.eval n
  let base := satBaseOff pN pCat n
  let i := idx / s0
  let r := idx % s0
  let mode := getReg w u 0
  let satSeen := getReg w u 1
  let hasT := getReg w u 3
  let jT := getReg w u 4
  if mode = 0 ∧ satSeen = 1 ∧ hasT = 1 then
    if r = s0 - 2 then
      encBlockCmd (compressSliceCmd1 (base + i * L') (jT * B) B
        ((L - (jT + 1) * B) + (N - 1 - i) * L))
    else if r = s0 - 1 then
      encBlockCmd (compressSliceCmd2 (base + i * L') ((L - B) + (N - 1 - i) * L)
        (encFixed hLen jT))
    else encBlockCmd .nop
  else encBlockCmd .nop

theorem satR0Cmd_eq (c : AuxCtx) :
    satR0Cmd pN pCat cW c =
      (let n := c.1.1
      let u := c.1.2
      let idx := c.2.1
      let w := satWBits cW n
      let hLen := satHLen n
      let B := satB n
      let L := satL n
      let L' := satL' n
      let s0 := satStride0 n
      let N := pN.eval n
      let base := satBaseOff pN pCat n
      let i := idx / s0
      let r := idx % s0
      let mode := getReg w u 0
      let satSeen := getReg w u 1
      let hasT := getReg w u 3
      let jT := getReg w u 4
      if mode = 0 ∧ satSeen = 1 ∧ hasT = 1 then
        if r = s0 - 2 then
          encBlockCmd (compressSliceCmd1 (base + i * L') (jT * B) B
            ((L - (jT + 1) * B) + (N - 1 - i) * L))
        else if r = s0 - 1 then
          encBlockCmd (compressSliceCmd2 (base + i * L') ((L - B) + (N - 1 - i) * L)
            (encFixed hLen jT))
        else encBlockCmd .nop
      else encBlockCmd .nop) := rfl

theorem satR0_qGen_inLogSpace :
    ComputableInLogSpace
      (sliceQueryList (16 * cW) (satR0QCount pN) satR0QMeta (satR0QOff pN pCat) satR0QLen)
      (encPair (encPair encBits encBits) encBits) (encList encBits) := by
  have hqC : ComputableInSpace (satR0QCount pN) encQueryCtx encNat
      fun c => (encQueryCtx c).length := by
    have hn : ComputableInSpace (fun c : QueryCtx => c.1.1) encQueryCtx encNat
        fun c => (encQueryCtx c).length :=
      fst' (fst' (budget_id (enc := encQueryCtx) (.refl _)))
    exact budget_natMul (budget_polyEval pN hn) (budget_satStride0 hn)
  let encQI := encPair encQueryCtx encNat
  have hctx := fst encQueryCtx encNat
  have hn : ComputableInSpace (fun p : QueryCtx × ℕ => p.1.1.1) encQI encNat
      fun p => (encQI p).length := fst' (fst' hctx)
  have hidx := snd encQueryCtx encNat
  have hs0 := budget_satStride0 hn
  have hi := budget_natDiv hidx hs0
  have hr := budget_natMod hidx hs0
  have hOff : ComputableInSpace (satR0QOff pN pCat) encQI encNat
      fun p => (encQI p).length :=
    budget_natAdd (budget_satBaseOff pN pCat hn) (budget_natMul hi (budget_satL hn))
  have hLen : ComputableInSpace satR0QLen encQI encNat fun p => (encQI p).length := budget_satL hn
  have hMeta : ComputableInSpace satR0QMeta encQI encBits fun p => (encQI p).length := by
    have hm := budget_satM hn
    have hwMax := budget_satWMax hn
    have hw1 := budget_natSucc hwMax
    have h2m := budget_natMul (budget_const 2) hm
    have hlim := budget_natMul hw1 (budget_natSucc h2m)
    have ht := budget_natSub hr hw1
    have hwv := budget_natDiv ht h2m
    have hrem := budget_natMod ht h2m
    have hj := budget_natDiv hrem (budget_const 2)
    have hqk : ComputableInSpace
        (fun x : QueryCtx × ℕ =>
          if decide ((x.2 % satStride0 x.1.1.1 - (satWMax x.1.1.1 + 1)) %
              (2 * satM x.1.1.1) % 2 = 0) = true then 1 else 2)
        encQI encNat (fun p => (encQI p).length) :=
      budget_ite (budget_natEq (budget_natMod hrem (budget_const 2)) (budget_const 0))
        (budget_const 1) (budget_const 2)
    exact (budget_ite (budget_natLt hr hw1)
      (budget_encSatMeta (budget_const 0) hr (budget_const 0))
      (budget_ite (budget_natLt hr hlim)
        (budget_encSatMeta hqk hwv hj)
        (budget_encSatMeta (budget_const 0) (budget_const 0) (budget_const 0)))).of_enc_eq
      fun p => by unfold satR0QMeta; simp only [decide_eq_true_eq]
  exact computableInLogSpace_sliceQueryList (16 * cW) hqC hMeta hOff hLen

theorem satR0_initState_inLogSpace :
    ComputableInLogSpace
      (ctxReadSlice (16 * cW) (4 * cW) 0 (fun _ => 0) (fun _ => 0) (satR0InitOut cW))
      encStateIn encBits := by
  have hs : ComputableInSpace (fun _ : StateCtx => 0) encStateCtx encNat
      fun c => (encStateCtx c).length := budget_const 0
  have hout : ComputableInSpace (satR0InitOut cW) (encPair encStateCtx encBits) encBits
      fun p => (encPair encStateCtx encBits p).length := by
    let encP := encPair encStateCtx encBits
    have hn : ComputableInSpace (fun p : StateCtx × List Bool => p.1.1.1.1) encP encNat
        fun p => (encP p).length := fst' (fst' (fst' (fst encStateCtx encBits)))
    exact budget_pack8 (budget_satWBits cW hn) (satWBits_bound_of_size cW size_stateCtx_fst_le)
      (budget_const 0) (budget_const 0) (budget_const 0) (budget_const 0)
      (budget_const 0) (budget_const 0) (budget_const 0) (budget_const 0)
  exact computableInLogSpace_ctxReadSlice (16 * cW) (4 * cW) 0 hs hs hout

private theorem satStatePair_proj :
    let encP := encPair encStateCtx encBits
    ComputableInSpace (fun p : StateCtx × List Bool => p.1.1.1.1) encP encNat
      (fun p => (encP p).length) ∧
    ComputableInSpace (fun p : StateCtx × List Bool => p.1.1.1.2) encP encBits
      (fun p => (encP p).length) ∧
    ComputableInSpace (fun p : StateCtx × List Bool => p.1.1.2.1) encP encNat
      (fun p => (encP p).length) ∧
    ComputableInSpace (fun p : StateCtx × List Bool => p.1.1.2.2) encP encBool
      (fun p => (encP p).length) := by
  have hp1 := fst encStateCtx encBits
  exact ⟨fst' (fst' (fst' hp1)), snd' (fst' (fst' hp1)),
    fst' (snd' (fst' hp1)), snd' (snd' (fst' hp1))⟩

theorem satR0_ansState_inLogSpace :
    ComputableInLogSpace
      (ctxReadSlice (16 * cW) (4 * cW) 0 (fun _ => 0) (fun _ => 0)
        (fun p => satR0StateCore pN cW p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2))
      encStateIn encBits := by
  have hs : ComputableInSpace (fun _ : StateCtx => 0) encStateCtx encNat
      fun c => (encStateCtx c).length := budget_const 0
  let encP := encPair encStateCtx encBits
  obtain ⟨hn, hu, hidx, hbit⟩ := satStatePair_proj
  have hw := budget_satWBits cW hn
  have hwB := satWBits_bound_of_size cW size_stateCtx_fst_le
  have hm := budget_satM hn
  have hwMax := budget_satWMax hn
  have hs0 := budget_satStride0 hn
  have hN := budget_polyEval pN hn
  have hi := budget_natDiv hidx hs0
  have hr := budget_natMod hidx hs0
  have hmode := budget_getReg 0 hw hu
  have hsat := budget_getReg 1 hw hu
  have hwMin := budget_getReg 2 hw hu
  have hhasT := budget_getReg 3 hw hu
  have hjT := budget_getReg 4 hw hu
  have hb2 := budget_getReg 5 hw hu
  have hisoI := budget_getReg 6 hw hu
  have hisoW := budget_getReg 7 hw hu
  have hkeep := budget_pack8 hw hwB hmode hsat hwMin hhasT hjT hb2 hisoI hisoW
  have hkeep0 := budget_pack8 hw hwB (budget_const 0) hsat hwMin hhasT hjT hb2 hisoI hisoW
  have hw1 := budget_natSucc hwMax
  have h2m := budget_natMul (budget_const 2) hm
  have hlim := budget_natMul hw1 (budget_natSucc h2m)
  have ht := budget_natSub hr hw1
  have hwv := budget_natDiv ht h2m
  have hrem := budget_natMod ht h2m
  have hj := budget_natDiv hrem (budget_const 2)
  have hisQ3 := budget_natMod hrem (budget_const 2)
  have hbr1 := budget_ite
    (oc_budget_boolAnd (budget_natEq hsat (budget_const 0)) hbit)
    (budget_pack8 hw hwB (budget_const 0) (budget_const 1) hr (budget_const 0)
      (budget_const 0) (budget_const 0) hisoI hisoW)
    hkeep0
  have hbitN : ComputableInSpace
      (fun p : StateCtx × List Bool => if p.1.1.2.2 = true then 1 else 0)
      encP encNat (fun p => (encP p).length) :=
    budget_ite hbit (budget_const 1) (budget_const 0)
  have hbr2 := budget_ite
    (oc_budget_boolAnd (budget_natEq hsat (budget_const 1)) (budget_natEq hwv hwMin))
    (budget_ite (budget_natEq hisQ3 (budget_const 0))
      (budget_pack8 hw hwB (budget_const 0) (budget_const 1) hwMin hhasT hjT hbitN hisoI hisoW)
      (budget_ite
        (oc_budget_boolAnd (oc_budget_boolAnd (budget_natEq hhasT (budget_const 0))
          (budget_natEq hb2 (budget_const 1))) hbit)
        (budget_pack8 hw hwB (budget_const 0) (budget_const 1) hwMin (budget_const 1) hj hb2 hisoI
          hisoW)
        (budget_pack8 hw hwB (budget_const 0) (budget_const 1) hwMin hhasT hjT hb2 hisoI hisoW)))
    hkeep0
  have hbr3 := budget_ite (budget_natEq hsat (budget_const 0))
    (budget_pack8 hw hwB (budget_const 1) (budget_const 0) (budget_const 0) (budget_const 0)
      (budget_const 0) (budget_const 0) (budget_const 0) (budget_const 0))
    (budget_ite (budget_natEq hhasT (budget_const 0))
      (budget_pack8 hw hwB (budget_const 2) (budget_const 1) hwMin (budget_const 0)
        (budget_const 0) (budget_const 0) hi hwMin)
      (budget_pack8 hw hwB (budget_const 0) (budget_const 1) hwMin (budget_const 1) hjT hb2 hisoI
        hisoW))
  have hbr4 := budget_pack8 hw hwB (budget_const 0) (budget_const 0) (budget_const 0)
    (budget_const 0) (budget_const 0) (budget_const 0) hisoI hisoW
  have hnext := budget_ite (oc_budget_boolNot (budget_natEq hmode (budget_const 0))) hkeep
    (budget_ite (budget_natLt hr hw1) hbr1
    (budget_ite (budget_natLt hr hlim) hbr2
    (budget_ite (budget_natEq hr (budget_natSub hs0 (budget_const 2))) hbr3 hbr4)))
  have hmode' := budget_getReg 0 hw hnext
  have hisoI' := budget_getReg 6 hw hnext
  have hisoW' := budget_getReg 7 hw hnext
  have hhand := budget_ite (budget_natEq hmode' (budget_const 0)) (budget_const [true])
    (budget_bitsCons (budget_const false)
      (budget_frame (budget_pack8 hw hwB hmode' hisoI' hisoW' (budget_const 0)
        (budget_const 0) (budget_const 0) (budget_const 0) (budget_const 0))))
  have hout : ComputableInSpace
      (fun p : StateCtx × List Bool =>
        satR0StateCore pN cW p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2)
      encP encBits fun p => (encP p).length :=
    (budget_ite (budget_natEq (budget_natSucc hidx) (budget_natMul hN hs0)) hhand hnext).of_enc_eq
      fun p => by
        unfold satR0StateCore
        simp only [Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq,
          decide_eq_false_iff_not, and_assoc]
  exact computableInLogSpace_ctxReadSlice (16 * cW) (4 * cW) 0 hs hs hout

theorem satR0_ansTape_oneWay :
    OneWayInPlaceFLWithAux (fun p => oneWayBlockOpFn (auxReadFn (16 * cW) (4 * cW)
      (satR0Cmd pN pCat cW) p.1, p.2)) := by
  refine oneWayBlockOp_of_auxFn (16 * cW) (4 * cW) ?_
  have hc := budget_id (enc := encAuxCtx) (.refl _)
  have hn : ComputableInSpace (fun c : AuxCtx => c.1.1) encAuxCtx encNat
      fun c => (encAuxCtx c).length := fst' (fst' hc)
  have hu : ComputableInSpace (fun c : AuxCtx => c.1.2) encAuxCtx encBits
      fun c => (encAuxCtx c).length := snd' (fst' hc)
  have hidx : ComputableInSpace (fun c : AuxCtx => c.2.1) encAuxCtx encNat
      fun c => (encAuxCtx c).length := fst' (snd' hc)
  have hw := budget_satWBits cW hn
  have hhLen := budget_satHLen hn
  have hhLenB := satHLen_bound_of_size size_auxCtx_fst_le
  have hB := budget_satB hn
  have hBB := satB_bound_of_size size_auxCtx_fst_le
  have hL := budget_satL hn
  have hL' := budget_satL' hn
  have hs0 := budget_satStride0 hn
  have hN := budget_polyEval pN hn
  have hbase := budget_satBaseOff pN pCat hn
  have hi := budget_natDiv hidx hs0
  have hr := budget_natMod hidx hs0
  have hmode := budget_getReg 0 hw hu
  have hsat := budget_getReg 1 hw hu
  have hhasT := budget_getReg 3 hw hu
  have hjT := budget_getReg 4 hw hu
  have hpref := budget_natAdd hbase (budget_natMul hi hL')
  have hsuf := budget_natMul (budget_natSub (budget_natSub hN (budget_const 1)) hi) hL
  have hcmd1 := budget_encBlockCmd_delWindow
    (budget_natAdd hpref (budget_natMul hjT hB))
    (budget_natAdd (budget_natSub hL (budget_natMul (budget_natSucc hjT) hB)) hsuf)
    (budget_bitsReplicateFalse hB hBB)
  have hcmd2 := budget_encBlockCmd_insWindow hpref
    (budget_natAdd (budget_natSub hL hB) hsuf)
    (budget_encFixed hhLen hjT hhLenB)
  have hcond := oc_budget_boolAnd (oc_budget_boolAnd (budget_natEq hmode (budget_const 0))
    (budget_natEq hsat (budget_const 1))) (budget_natEq hhasT (budget_const 1))
  exact (budget_ite hcond
    (budget_ite (budget_natEq hr (budget_natSub hs0 (budget_const 2))) hcmd1
      (budget_ite (budget_natEq hr (budget_natSub hs0 (budget_const 1))) hcmd2
        (budget_const [false])))
    (budget_const [false])).of_enc_eq fun c => by
      unfold satR0Cmd; simp only [compressSliceCmd1_eq, compressSliceCmd2_eq, encBlockCmd_nop,
        encBlockCmd_delWindow, encBlockCmd_insWindow]
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- Complete Round 0 `NonAdaptiveStreamRound` for both Unique-SAT and `thm:fsat`. -/
@[simps -isSimp, expose] def satRound0 : NonAdaptiveStreamRound where
  qGen := sliceQueryList (16 * cW) (satR0QCount pN) satR0QMeta (satR0QOff pN pCat) satR0QLen
  qGen_inLogSpace := satR0_qGen_inLogSpace pN pCat cW
  initStep :=
    { tapeFn := fun p => p.2
      tape_oneWay := oneWayInPlaceFLWithAux_id
      stateFn := ctxReadSlice (16 * cW) (4 * cW) 0 (fun _ => 0) (fun _ => 0) (satR0InitOut cW)
      state_inLogSpace := satR0_initState_inLogSpace cW
      emitFn := fun _ => []
      emit_inLogSpace := ComputableInLogSpace.const [] }
  ansStep :=
    { tapeFn := fun p => oneWayBlockOpFn (auxReadFn (16 * cW) (4 * cW)
        (satR0Cmd pN pCat cW) p.1, p.2)
      tape_oneWay := satR0_ansTape_oneWay pN pCat cW
      stateFn := ctxReadSlice (16 * cW) (4 * cW) 0 (fun _ => 0) (fun _ => 0)
        (fun p => satR0StateCore pN cW p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2)
      state_inLogSpace := satR0_ansState_inLogSpace pN cW
      emitFn := fun _ => []
      emit_inLogSpace := ComputableInLogSpace.const [] }

end Round0

/-! ### 3. Round 1 (`satRound1`): Isolation Emission and Reverse-Order Tape Restoration -/

section Round1

variable (modeUnique : Bool) (pN pCat : Polynomial ℕ) (cW : ℕ)

/-- Decode the Round 1 entry mode from `u`: `0` if `u.length ≤ 1` (compressed), else `getReg 0`. -/
@[expose] def satR1EntryMode (n : ℕ) (u : List Bool) : ℕ :=
  if u.length ≤ 1 then 0 else getReg (satWBits cW n) u 0

theorem satR1EntryMode_eq (n : ℕ) (u : List Bool) :
    satR1EntryMode cW n u =
      (if u.length ≤ 1 then 0 else getReg (satWBits cW n) u 0) := rfl

/-- Decode `kComp` (number of compressed blocks to restore) from Round 1 entry state `u`. -/
@[expose] def satR1EntryKComp (n : ℕ) (u : List Bool) : ℕ :=
  let md := satR1EntryMode cW n u
  if md = 0 then pN.eval n
  else if md = 2 then getReg (satWBits cW n) u 1
  else 0

theorem satR1EntryKComp_eq (n : ℕ) (u : List Bool) :
    satR1EntryKComp pN cW n u =
      (let md := satR1EntryMode cW n u
      if md = 0 then pN.eval n
      else if md = 2 then getReg (satWBits cW n) u 1
      else 0) := rfl

/-- Decode `isoWMin` from Round 1 entry state `u`. -/
@[expose] def satR1EntryIsoW (n : ℕ) (u : List Bool) : ℕ :=
  if satR1EntryMode cW n u = 2 then getReg (satWBits cW n) u 2 else 0

theorem satR1EntryIsoW_eq (n : ℕ) (u : List Bool) :
    satR1EntryIsoW cW n u =
      (if satR1EntryMode cW n u = 2 then getReg (satWBits cW n) u 2 else 0) := rfl

/-- Number of Round 1 queries: `0` on UNSAT, `isoCount + kComp * stride1` on ISO, `N * stride1`
on compressed mode. -/
@[expose] def satR1QCount (ctx : QueryCtx) : ℕ :=
  let n := ctx.1.1
  let u := ctx.1.2
  let md := satR1EntryMode cW n u
  let kComp := satR1EntryKComp pN cW n u
  let pref := if md = 2 then satIsoCount modeUnique n else 0
  if md = 1 then 0 else pref + kComp * satStride1 n

theorem satR1QCount_eq (ctx : QueryCtx) :
    satR1QCount modeUnique pN cW ctx =
      (let n := ctx.1.1
      let u := ctx.1.2
      let md := satR1EntryMode cW n u
      let kComp := satR1EntryKComp pN cW n u
      let pref := if md = 2 then satIsoCount modeUnique n else 0
      if md = 1 then 0 else pref + kComp * satStride1 n) := rfl

/-- Catalytic slice offset for Round 1 query `p.2`. -/
@[expose] def satR1QOff (p : QueryCtx × ℕ) : ℕ :=
  let n := p.1.1.1
  let u := p.1.1.2
  let idx := p.2
  let md := satR1EntryMode cW n u
  let kComp := satR1EntryKComp pN cW n u
  let pref := if md = 2 then satIsoCount modeUnique n else 0
  let base := satBaseOff pN pCat n
  let L' := satL' n
  if idx < pref then base + kComp * L'
  else
    let s := (idx - pref) / satStride1 n
    let i := kComp - 1 - s
    base + i * L'

theorem satR1QOff_eq (p : QueryCtx × ℕ) :
    satR1QOff modeUnique pN pCat cW p =
      (let n := p.1.1.1
      let u := p.1.1.2
      let idx := p.2
      let md := satR1EntryMode cW n u
      let kComp := satR1EntryKComp pN cW n u
      let pref := if md = 2 then satIsoCount modeUnique n else 0
      let base := satBaseOff pN pCat n
      let L' := satL' n
      if idx < pref then base + kComp * L'
      else
        let s := (idx - pref) / satStride1 n
        let i := kComp - 1 - s
        base + i * L') := rfl

/-- Catalytic slice length for Round 1 query `p.2`. -/
@[expose] def satR1QLen (p : QueryCtx × ℕ) : ℕ :=
  let n := p.1.1.1
  let u := p.1.1.2
  let md := satR1EntryMode cW n u
  let pref := if md = 2 then satIsoCount modeUnique n else 0
  if p.2 < pref then satL n else satL' n

theorem satR1QLen_eq (p : QueryCtx × ℕ) :
    satR1QLen modeUnique cW p =
      (let n := p.1.1.1
      let u := p.1.1.2
      let md := satR1EntryMode cW n u
      let pref := if md = 2 then satIsoCount modeUnique n else 0
      if p.2 < pref then satL n else satL' n) := rfl

/-- Metadata encoding for Round 1 query `p.2`. -/
@[expose] def satR1QMeta (p : QueryCtx × ℕ) : List Bool :=
  let n := p.1.1.1
  let u := p.1.1.2
  let idx := p.2
  let md := satR1EntryMode cW n u
  let isoW := satR1EntryIsoW cW n u
  let pref := if md = 2 then satIsoCount modeUnique n else 0
  let wMax := satWMax n
  if idx < pref then
    if modeUnique then
      encSatMeta (if idx % 2 = 0 then 5 else 6, isoW, idx / 2)
    else
      encSatMeta (1, isoW, idx)
  else
    let r := (idx - pref) % satStride1 n
    if r < wMax + 1 then encSatMeta (3, r, 0)
    else if r < 2 * (wMax + 1) then encSatMeta (4, r - (wMax + 1), 0)
    else encSatMeta (3, 0, 0)

theorem satR1QMeta_eq (p : QueryCtx × ℕ) :
    satR1QMeta modeUnique cW p =
      (let n := p.1.1.1
      let u := p.1.1.2
      let idx := p.2
      let md := satR1EntryMode cW n u
      let isoW := satR1EntryIsoW cW n u
      let pref := if md = 2 then satIsoCount modeUnique n else 0
      let wMax := satWMax n
      if idx < pref then
        if modeUnique then
          encSatMeta (if idx % 2 = 0 then 5 else 6, isoW, idx / 2)
        else
          encSatMeta (1, isoW, idx)
      else
        let r := (idx - pref) % satStride1 n
        if r < wMax + 1 then encSatMeta (3, r, 0)
        else if r < 2 * (wMax + 1) then encSatMeta (4, r - (wMax + 1), 0)
        else encSatMeta (3, 0, 0)) := rfl

/-- Round 1 `initStep` state output: normalized 8-register vector
`[md, kComp, isoW, 0, 0, 0, 0, 0]`. -/
@[expose] def satR1InitOut (p : StateCtx × List Bool) : List Bool :=
  let n := p.1.1.1.1
  let u := p.1.1.1.2
  pack8 (satWBits cW n) (satR1EntryMode cW n u) (satR1EntryKComp pN cW n u)
    (satR1EntryIsoW cW n u) 0 0 0 0 0

theorem satR1InitOut_eq (p : StateCtx × List Bool) :
    satR1InitOut pN cW p =
      (let n := p.1.1.1.1
      let u := p.1.1.1.2
      pack8 (satWBits cW n) (satR1EntryMode cW n u) (satR1EntryKComp pN cW n u)
        (satR1EntryIsoW cW n u) 0 0 0 0 0) := rfl

/-- Round 1 `initStep` write-only output emission: emits UNSAT output (`x ++ [false]` or `[]`)
when `md = 1`, emits `[true]` (`some` tag) when `md = 2 ∧ !modeUnique`, else `[]`. -/
@[expose] def satR1InitEmit (p : ((List Bool × List Bool) × (ℕ × Bool)) × List Bool) : List Bool :=
  let x := p.1.1.1
  let uCap := p.1.1.2.take (16 * cW * (Nat.size x.length + 1))
  let md := satR1EntryMode cW x.length uCap
  if md = 1 then
    if modeUnique then x ++ [false] else []
  else if md = 2 then
    if modeUnique then [] else [true]
  else []

theorem satR1InitEmit_eq (p : ((List Bool × List Bool) × (ℕ × Bool)) × List Bool) :
    satR1InitEmit modeUnique cW p =
      (let x := p.1.1.1
      let uCap := p.1.1.2.take (16 * cW * (Nat.size x.length + 1))
      let md := satR1EntryMode cW x.length uCap
      if md = 1 then
        if modeUnique then x ++ [false] else []
      else if md = 2 then
        if modeUnique then [] else [true]
      else []) := rfl

/-- Round 1 `ansStep` catalytic header slice offset (reads `cblk_i`'s `hLen`-bit header). -/
@[expose] def satR1HdrOff (ctx : StateCtx) : ℕ :=
  let n := ctx.1.1.1
  let u := ctx.1.1.2
  let idx := ctx.1.2.1
  let w := satWBits cW n
  let md := getReg w u 0
  let kComp := getReg w u 1
  let pref := if md = 2 then satIsoCount modeUnique n else 0
  let s := (idx - pref) / satStride1 n
  let i := kComp - 1 - s
  satBaseOff pN pCat n + i * satL' n

theorem satR1HdrOff_eq (ctx : StateCtx) :
    satR1HdrOff modeUnique pN pCat cW ctx =
      (let n := ctx.1.1.1
      let u := ctx.1.1.2
      let idx := ctx.1.2.1
      let w := satWBits cW n
      let md := getReg w u 0
      let kComp := getReg w u 1
      let pref := if md = 2 then satIsoCount modeUnique n else 0
      let s := (idx - pref) / satStride1 n
      let i := kComp - 1 - s
      satBaseOff pN pCat n + i * satL' n) := rfl

/-- Round 1 `ansStep` catalytic header slice length (`satHLen n`). -/
@[expose] def satR1HdrLen (ctx : StateCtx) : ℕ :=
  satHLen ctx.1.1.1

theorem satR1HdrLen_eq (ctx : StateCtx) :
    satR1HdrLen ctx =
      (satHLen ctx.1.1.1) := rfl

/-- Round 1 `ansStep` pure state update using the header slice `sl`. -/
@[expose] def satR1StateCore (p : StateCtx × List Bool) : List Bool :=
  let n := p.1.1.1.1
  let u := p.1.1.1.2
  let idx := p.1.1.2.1
  let bit := p.1.1.2.2
  let sl := p.2
  let w := satWBits cW n
  let wMax := satWMax n
  let s1 := satStride1 n
  let md := getReg w u 0
  let kComp := getReg w u 1
  let isoW := getReg w u 2
  let w0F := getReg w u 3
  let w0 := getReg w u 4
  let w1F := getReg w u 5
  let w1 := getReg w u 6
  let aux7 := getReg w u 7
  let pref := if md = 2 then satIsoCount modeUnique n else 0
  if idx < pref then
    if modeUnique ∧ idx % 2 = 0 then
      pack8 w md kComp isoW w0F w0 w1F w1 (if bit then 1 else 0)
    else
      pack8 w md kComp isoW w0F w0 w1F w1 aux7
  else
    let r := (idx - pref) % s1
    if r = 0 then
      let hdrJ := decFixed sl
      if bit then pack8 w md kComp isoW 1 0 0 0 hdrJ
      else pack8 w md kComp isoW 0 0 0 0 hdrJ
    else if r < wMax + 1 then
      if w0F = 0 ∧ bit = true then pack8 w md kComp isoW 1 r w1F w1 aux7
      else pack8 w md kComp isoW w0F w0 w1F w1 aux7
    else if r < 2 * (wMax + 1) then
      if w1F = 0 ∧ bit = true then pack8 w md kComp isoW w0F w0 1 (r - (wMax + 1)) aux7
      else pack8 w md kComp isoW w0F w0 w1F w1 aux7
    else if r = s1 - 2 then
      pack8 w md kComp isoW w0F w0 w1F w1 aux7
    else
      pack8 w md kComp isoW 0 0 0 0 0

theorem satR1StateCore_eq (p : StateCtx × List Bool) :
    satR1StateCore modeUnique cW p =
      (let n := p.1.1.1.1
      let u := p.1.1.1.2
      let idx := p.1.1.2.1
      let bit := p.1.1.2.2
      let sl := p.2
      let w := satWBits cW n
      let wMax := satWMax n
      let s1 := satStride1 n
      let md := getReg w u 0
      let kComp := getReg w u 1
      let isoW := getReg w u 2
      let w0F := getReg w u 3
      let w0 := getReg w u 4
      let w1F := getReg w u 5
      let w1 := getReg w u 6
      let aux7 := getReg w u 7
      let pref := if md = 2 then satIsoCount modeUnique n else 0
      if idx < pref then
        if modeUnique ∧ idx % 2 = 0 then
          pack8 w md kComp isoW w0F w0 w1F w1 (if bit then 1 else 0)
        else
          pack8 w md kComp isoW w0F w0 w1F w1 aux7
      else
        let r := (idx - pref) % s1
        if r = 0 then
          let hdrJ := decFixed sl
          if bit then pack8 w md kComp isoW 1 0 0 0 hdrJ
          else pack8 w md kComp isoW 0 0 0 0 hdrJ
        else if r < wMax + 1 then
          if w0F = 0 ∧ bit = true then pack8 w md kComp isoW 1 r w1F w1 aux7
          else pack8 w md kComp isoW w0F w0 w1F w1 aux7
        else if r < 2 * (wMax + 1) then
          if w1F = 0 ∧ bit = true then pack8 w md kComp isoW w0F w0 1 (r - (wMax + 1)) aux7
          else pack8 w md kComp isoW w0F w0 w1F w1 aux7
        else if r = s1 - 2 then
          pack8 w md kComp isoW w0F w0 w1F w1 aux7
        else
          pack8 w md kComp isoW 0 0 0 0 0) := rfl

/-- Round 1 `ansStep` write-only output emission on `StateCtx × List Bool`. -/
@[expose] def satR1AnsEmitOut (p : StateCtx × List Bool) : List Bool :=
  let n := p.1.1.1.1
  let u := p.1.1.1.2
  let idx := p.1.1.2.1
  let bit := p.1.1.2.2
  let w := satWBits cW n
  let md := getReg w u 0
  let aux7 := getReg w u 7
  let pref := if md = 2 then satIsoCount modeUnique n else 0
  if idx < pref then
    if modeUnique then
      if idx % 2 = 1 ∧ aux7 = 1 then [bit] else []
    else [bit]
  else []

theorem satR1AnsEmitOut_eq (p : StateCtx × List Bool) :
    satR1AnsEmitOut modeUnique cW p =
      (let n := p.1.1.1.1
      let u := p.1.1.1.2
      let idx := p.1.1.2.1
      let bit := p.1.1.2.2
      let w := satWBits cW n
      let md := getReg w u 0
      let aux7 := getReg w u 7
      let pref := if md = 2 then satIsoCount modeUnique n else 0
      if idx < pref then
        if modeUnique then
          if idx % 2 = 1 ∧ aux7 = 1 then [bit] else []
        else [bit]
      else []) := rfl

/-- Round 1 `ansStep` tape command on `AuxCtx`. -/
@[expose] def satR1Cmd (c : AuxCtx) : List Bool :=
  let n := c.1.1
  let u := c.1.2
  let idx := c.2.1
  let w := satWBits cW n
  let hLen := satHLen n
  let B := satB n
  let L := satL n
  let L' := satL' n
  let s1 := satStride1 n
  let N := pN.eval n
  let base := satBaseOff pN pCat n
  let md := getReg w u 0
  let kComp := getReg w u 1
  let w0 := getReg w u 4
  let w1 := getReg w u 6
  let hdrJ := getReg w u 7
  let pref := if md = 2 then satIsoCount modeUnique n else 0
  if idx < pref then encBlockCmd .nop
  else
    let rel := idx - pref
    let s := rel / s1
    let r := rel % s1
    let i := kComp - 1 - s
    if r = s1 - 2 then
      encBlockCmd (restoreSliceCmd1 (base + i * L') ((L - B) + (N - 1 - i) * L) hLen)
    else if r = s1 - 1 then
      encBlockCmd (restoreSliceCmd2 (base + i * L') (hdrJ * B)
        ((L - (hdrJ + 1) * B) + (N - 1 - i) * L) (encFixed B (w1 - w0)))
    else encBlockCmd .nop

theorem satR1Cmd_eq (c : AuxCtx) :
    satR1Cmd modeUnique pN pCat cW c =
      (let n := c.1.1
      let u := c.1.2
      let idx := c.2.1
      let w := satWBits cW n
      let hLen := satHLen n
      let B := satB n
      let L := satL n
      let L' := satL' n
      let s1 := satStride1 n
      let N := pN.eval n
      let base := satBaseOff pN pCat n
      let md := getReg w u 0
      let kComp := getReg w u 1
      let w0 := getReg w u 4
      let w1 := getReg w u 6
      let hdrJ := getReg w u 7
      let pref := if md = 2 then satIsoCount modeUnique n else 0
      if idx < pref then encBlockCmd .nop
      else
        let rel := idx - pref
        let s := rel / s1
        let r := rel % s1
        let i := kComp - 1 - s
        if r = s1 - 2 then
          encBlockCmd (restoreSliceCmd1 (base + i * L') ((L - B) + (N - 1 - i) * L) hLen)
        else if r = s1 - 1 then
          encBlockCmd (restoreSliceCmd2 (base + i * L') (hdrJ * B)
            ((L - (hdrJ + 1) * B) + (N - 1 - i) * L) (encFixed B (w1 - w0)))
        else encBlockCmd .nop) := rfl

private theorem budget_satR1Entry {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {n : α → ℕ} {u : α → List Bool}
    (hn : ComputableInSpace n encIn encNat Bs) (hu : ComputableInSpace u encIn encBits Bs) :
    ComputableInSpace (fun a => satR1EntryMode cW (n a) (u a)) encIn encNat Bs ∧
    ComputableInSpace (fun a => satR1EntryKComp pN cW (n a) (u a)) encIn encNat Bs ∧
    ComputableInSpace (fun a => satR1EntryIsoW cW (n a) (u a)) encIn encNat Bs := by
  have hw := budget_satWBits cW hn
  have hmd : ComputableInSpace (fun a => satR1EntryMode cW (n a) (u a)) encIn encNat Bs :=
    (budget_ite (budget_natLt (budget_bitsLength hu) (budget_const 2)) (budget_const 0)
      (budget_getReg 0 hw hu)).of_enc_eq fun a => by
        unfold satR1EntryMode; congr 1
        by_cases h : (u a).length ≤ 1 <;>
          simp [h, show ((u a).length < 2) ↔ (u a).length ≤ 1 by omega]
  have hk : ComputableInSpace (fun a => satR1EntryKComp pN cW (n a) (u a)) encIn encNat Bs :=
    (budget_ite (budget_natEq hmd (budget_const 0)) (budget_polyEval pN hn)
      (budget_ite (budget_natEq hmd (budget_const 2)) (budget_getReg 1 hw hu)
        (budget_const 0))).of_enc_eq fun a => by
          unfold satR1EntryKComp; simp only [decide_eq_true_eq]
  have hiw : ComputableInSpace (fun a => satR1EntryIsoW cW (n a) (u a)) encIn encNat Bs :=
    (budget_ite (budget_natEq hmd (budget_const 2)) (budget_getReg 2 hw hu)
      (budget_const 0)).of_enc_eq fun a => by
        unfold satR1EntryIsoW; simp only [decide_eq_true_eq]
  exact ⟨hmd, hk, hiw⟩

theorem satR1_qGen_inLogSpace :
    ComputableInLogSpace
      (sliceQueryList (16 * cW) (satR1QCount modeUnique pN cW) (satR1QMeta modeUnique cW)
        (satR1QOff modeUnique pN pCat cW) (satR1QLen modeUnique cW))
      (encPair (encPair encBits encBits) encBits) (encList encBits) := by
  have hqC : ComputableInSpace (satR1QCount modeUnique pN cW) encQueryCtx encNat
      fun c => (encQueryCtx c).length := by
    have hc := budget_id (enc := encQueryCtx) (.refl _)
    have hn : ComputableInSpace (fun c : QueryCtx => c.1.1) encQueryCtx encNat
        fun c => (encQueryCtx c).length := fst' (fst' hc)
    have hu : ComputableInSpace (fun c : QueryCtx => c.1.2) encQueryCtx encBits
        fun c => (encQueryCtx c).length := snd' (fst' hc)
    obtain ⟨hmd, hk, _⟩ := budget_satR1Entry pN cW hn hu
    have hpref := budget_ite (budget_natEq hmd (budget_const 2))
      (budget_satIsoCount modeUnique hn) (budget_const 0)
    exact (budget_ite (budget_natEq hmd (budget_const 1)) (budget_const 0)
      (budget_natAdd hpref (budget_natMul hk (budget_satStride1 hn)))).of_enc_eq fun c => by
        unfold satR1QCount; simp only [decide_eq_true_eq]
  let encQI := encPair encQueryCtx encNat
  have hctx := fst encQueryCtx encNat
  have hn : ComputableInSpace (fun p : QueryCtx × ℕ => p.1.1.1) encQI encNat
      fun p => (encQI p).length := fst' (fst' hctx)
  have hu : ComputableInSpace (fun p : QueryCtx × ℕ => p.1.1.2) encQI encBits
      fun p => (encQI p).length := snd' (fst' hctx)
  have hidx := snd encQueryCtx encNat
  obtain ⟨hmd, hk, hiw⟩ := budget_satR1Entry pN cW hn hu
  have hpref := budget_ite (budget_natEq hmd (budget_const 2))
    (budget_satIsoCount modeUnique hn) (budget_const 0)
  have hs1 := budget_satStride1 hn
  have hrel := budget_natSub hidx hpref
  have hs := budget_natDiv hrel hs1
  have hr := budget_natMod hrel hs1
  have hi := budget_natSub (budget_natSub hk (budget_const 1)) hs
  have hOff : ComputableInSpace (satR1QOff modeUnique pN pCat cW) encQI encNat
      fun p => (encQI p).length :=
    (budget_ite (budget_natLt hidx hpref)
      (budget_natAdd (budget_satBaseOff pN pCat hn) (budget_natMul hk (budget_satL' hn)))
      (budget_natAdd (budget_satBaseOff pN pCat hn) (budget_natMul hi (budget_satL' hn)))).of_enc_eq
      fun p => by unfold satR1QOff; simp only [decide_eq_true_eq]
  have hLen : ComputableInSpace (satR1QLen modeUnique cW) encQI encNat
      fun p => (encQI p).length :=
    (budget_ite (budget_natLt hidx hpref) (budget_satL hn) (budget_satL' hn)).of_enc_eq fun p => by
      unfold satR1QLen; simp only [decide_eq_true_eq]
  have hMeta : ComputableInSpace (satR1QMeta modeUnique cW) encQI encBits
      fun p => (encQI p).length := by
    have hw1 := budget_natSucc (budget_satWMax hn)
    have h2w1 := budget_natMul (budget_const 2) hw1
    have hiso : ComputableInSpace
        (fun p : QueryCtx × ℕ =>
          if modeUnique then encSatMeta (if p.2 % 2 = 0 then 5 else 6,
            satR1EntryIsoW cW p.1.1.1 p.1.1.2, p.2 / 2)
          else encSatMeta (1, satR1EntryIsoW cW p.1.1.1 p.1.1.2, p.2))
        encQI encBits fun p => (encQI p).length := by
      cases modeUnique with
      | true =>
        exact (budget_encSatMeta
          (budget_ite (budget_natEq (budget_natMod hidx (budget_const 2)) (budget_const 0))
            (budget_const 5) (budget_const 6))
          hiw (budget_natDiv hidx (budget_const 2))).of_enc_eq fun p => by
            simp only [decide_eq_true_eq, ↓reduceIte]
      | false =>
        exact (budget_encSatMeta (budget_const 1) hiw hidx).of_enc_eq fun _ => rfl
    have hrest := budget_ite (budget_natLt hr hw1)
      (budget_encSatMeta (budget_const 3) hr (budget_const 0))
      (budget_ite (budget_natLt hr h2w1)
        (budget_encSatMeta (budget_const 4) (budget_natSub hr hw1) (budget_const 0))
        (budget_encSatMeta (budget_const 3) (budget_const 0) (budget_const 0)))
    exact (budget_ite (budget_natLt hidx hpref) hiso hrest).of_enc_eq fun p => by
      unfold satR1QMeta; simp only [decide_eq_true_eq]
  exact computableInLogSpace_sliceQueryList (16 * cW) hqC hMeta hOff hLen

theorem satR1_initState_inLogSpace :
    ComputableInLogSpace
      (ctxReadSlice (16 * cW) (4 * cW) 0 (fun _ => 0) (fun _ => 0) (satR1InitOut pN cW))
      encStateIn encBits := by
  have hs : ComputableInSpace (fun _ : StateCtx => 0) encStateCtx encNat
      fun c => (encStateCtx c).length := budget_const 0
  let encP := encPair encStateCtx encBits
  obtain ⟨hn, hu, _, _⟩ := satStatePair_proj
  obtain ⟨hmd, hk, hiw⟩ := budget_satR1Entry pN cW hn hu
  have hout := budget_pack8 (budget_satWBits cW hn) (satWBits_bound_of_size cW size_stateCtx_fst_le)
    hmd hk hiw (budget_const 0) (budget_const 0) (budget_const 0) (budget_const 0) (budget_const 0)
  exact computableInLogSpace_ctxReadSlice (16 * cW) (4 * cW) 0 hs hs hout

theorem satR1_initEmit_inLogSpace :
    ComputableInLogSpace (satR1InitEmit modeUnique cW) encStateIn encBits := by
  have hs : ComputableInSpace (fun _ : StateCtx => 0) encStateCtx encNat
      fun c => (encStateCtx c).length := budget_const 0
  let encP := encPair encStateCtx encBits
  obtain ⟨hn, hu, _, _⟩ := satStatePair_proj
  have hmd := (budget_satR1Entry 0 cW hn hu).1
  have hcond1_bits : ComputableInLogSpace
      (ctxReadSlice (16 * cW) (4 * cW) 0 (fun _ => 0) (fun _ => 0)
        (fun p => [decide (satR1EntryMode cW p.1.1.1.1 p.1.1.1.2 = 1)])) encStateIn encBits :=
    computableInLogSpace_ctxReadSlice (16 * cW) (4 * cW) 0 hs hs
      (budget_bitsCons (budget_natEq hmd (budget_const 1)) (budget_const []))
  have hcond1 : ComputableInLogSpace
      (fun p : ((List Bool × List Bool) × (ℕ × Bool)) × List Bool =>
        decide (satR1EntryMode cW p.1.1.1.length
          (p.1.1.2.take (16 * cW * (Nat.size p.1.1.1.length + 1))) = 1)) encStateIn encBool := by
    obtain ⟨t, c, k, S, hF, tm, htm⟩ := hcond1_bits
    exact ⟨t, c, k, S, hF, tm, htm⟩
  have hcond2_bits : ComputableInLogSpace
      (ctxReadSlice (16 * cW) (4 * cW) 0 (fun _ => 0) (fun _ => 0)
        (fun p => [decide (satR1EntryMode cW p.1.1.1.1 p.1.1.1.2 = 2)])) encStateIn encBits :=
    computableInLogSpace_ctxReadSlice (16 * cW) (4 * cW) 0 hs hs
      (budget_bitsCons (budget_natEq hmd (budget_const 2)) (budget_const []))
  have hcond2 : ComputableInLogSpace
      (fun p : ((List Bool × List Bool) × (ℕ × Bool)) × List Bool =>
        decide (satR1EntryMode cW p.1.1.1.length
          (p.1.1.2.take (16 * cW * (Nat.size p.1.1.1.length + 1))) = 2)) encStateIn encBool := by
    obtain ⟨t, c, k, S, hF, tm, htm⟩ := hcond2_bits
    exact ⟨t, c, k, S, hF, tm, htm⟩
  have hx : ComputableInLogSpace
      (fun p : ((List Bool × List Bool) × (ℕ × Bool)) × List Bool => p.1.1.1) encStateIn encBits :=
    (ComputableInLogSpace.fst encBits encBits).comp
      ((ComputableInLogSpace.fst (encPair encBits encBits) (encPair encNat encBool)).comp
        (ComputableInLogSpace.fst (encPair (encPair encBits encBits) (encPair encNat encBool))
          encBits))
  have hb1 : ComputableInLogSpace
      (fun p : ((List Bool × List Bool) × (ℕ × Bool)) × List Bool =>
        if modeUnique then p.1.1.1 ++ [false] else []) encStateIn encBits := by
    cases modeUnique with
    | true => exact ComputableInLogSpace.bitsAppend hx (ComputableInLogSpace.const [false])
    | false => exact ComputableInLogSpace.const []
  have hb2 : ComputableInLogSpace
      (fun _ : ((List Bool × List Bool) × (ℕ × Bool)) × List Bool =>
        if modeUnique then [] else [true]) encStateIn encBits :=
    ComputableInLogSpace.const (if modeUnique then [] else [true])
  exact (ComputableInLogSpace.ite hcond1 hb1
    (ComputableInLogSpace.ite hcond2 hb2 (ComputableInLogSpace.const []))).congr_fun fun p => by
      unfold satR1InitEmit; simp only [decide_eq_true_eq]

theorem satR1_ansState_inLogSpace :
    ComputableInLogSpace
      (ctxReadSlice (16 * cW) (4 * cW) 2 (satR1HdrOff modeUnique pN pCat cW) satR1HdrLen
        (satR1StateCore modeUnique cW))
      encStateIn encBits := by
  have hc := budget_id (enc := encStateCtx) (.refl _)
  have hnC : ComputableInSpace (fun c : StateCtx => c.1.1.1) encStateCtx encNat
      fun c => (encStateCtx c).length := fst' (fst' (fst' hc))
  have huC : ComputableInSpace (fun c : StateCtx => c.1.1.2) encStateCtx encBits
      fun c => (encStateCtx c).length := snd' (fst' (fst' hc))
  have hidxC : ComputableInSpace (fun c : StateCtx => c.1.2.1) encStateCtx encNat
      fun c => (encStateCtx c).length := fst' (snd' (fst' hc))
  have hwC := budget_satWBits cW hnC
  have hmdC := budget_getReg 0 hwC huC
  have hkC := budget_getReg 1 hwC huC
  have hprefC := budget_ite (budget_natEq hmdC (budget_const 2))
    (budget_satIsoCount modeUnique hnC) (budget_const 0)
  have hsC := budget_natDiv (budget_natSub hidxC hprefC) (budget_satStride1 hnC)
  have hiC := budget_natSub (budget_natSub hkC (budget_const 1)) hsC
  have hOff : ComputableInSpace (satR1HdrOff modeUnique pN pCat cW) encStateCtx encNat
      fun c => (encStateCtx c).length :=
    (budget_natAdd (budget_satBaseOff pN pCat hnC) (budget_natMul hiC (budget_satL' hnC))).of_enc_eq
      fun c => by unfold satR1HdrOff; simp only [decide_eq_true_eq]
  have hLen : ComputableInSpace satR1HdrLen encStateCtx encNat
      fun c => (encStateCtx c).length := budget_satHLen hnC
  let encP := encPair encStateCtx encBits
  obtain ⟨hn, hu, hidx, hbit⟩ := satStatePair_proj
  have hsl : ComputableInSpace (fun p : StateCtx × List Bool => p.2) encP encBits
      fun p => (encP p).length := snd encStateCtx encBits
  have hw := budget_satWBits cW hn
  have hwB := satWBits_bound_of_size cW size_stateCtx_fst_le
  have hw1 := budget_natSucc (budget_satWMax hn)
  have h2w1 := budget_natMul (budget_const 2) hw1
  have hs1 := budget_satStride1 hn
  have hmd := budget_getReg 0 hw hu
  have hk := budget_getReg 1 hw hu
  have hiw := budget_getReg 2 hw hu
  have hw0F := budget_getReg 3 hw hu
  have hw0 := budget_getReg 4 hw hu
  have hw1F := budget_getReg 5 hw hu
  have hw1v := budget_getReg 6 hw hu
  have haux7 := budget_getReg 7 hw hu
  have hpref := budget_ite (budget_natEq hmd (budget_const 2))
    (budget_satIsoCount modeUnique hn) (budget_const 0)
  have hr := budget_natMod (budget_natSub hidx hpref) hs1
  have hkeep := budget_pack8 hw hwB hmd hk hiw hw0F hw0 hw1F hw1v haux7
  have hbitN : ComputableInSpace
      (fun p : StateCtx × List Bool => if p.1.1.2.2 = true then 1 else 0)
      encP encNat (fun p => (encP p).length) :=
    budget_ite hbit (budget_const 1) (budget_const 0)
  have hisoBr := budget_ite
    (oc_budget_boolAnd (budget_const modeUnique)
      (budget_natEq (budget_natMod hidx (budget_const 2)) (budget_const 0)))
    (budget_pack8 hw hwB hmd hk hiw hw0F hw0 hw1F hw1v hbitN)
    hkeep
  have hhdrJ := budget_decFixed hsl
  have hr0Br := budget_ite hbit
    (budget_pack8 hw hwB hmd hk hiw (budget_const 1) (budget_const 0) (budget_const 0)
      (budget_const 0) hhdrJ)
    (budget_pack8 hw hwB hmd hk hiw (budget_const 0) (budget_const 0) (budget_const 0)
      (budget_const 0) hhdrJ)
  have hr1Br := budget_ite (oc_budget_boolAnd (budget_natEq hw0F (budget_const 0)) hbit)
    (budget_pack8 hw hwB hmd hk hiw (budget_const 1) hr hw1F hw1v haux7) hkeep
  have hr2Br := budget_ite (oc_budget_boolAnd (budget_natEq hw1F (budget_const 0)) hbit)
    (budget_pack8 hw hwB hmd hk hiw hw0F hw0 (budget_const 1) (budget_natSub hr hw1) haux7) hkeep
  have hreset := budget_pack8 hw hwB hmd hk hiw (budget_const 0) (budget_const 0) (budget_const 0)
    (budget_const 0) (budget_const 0)
  have hrestBr := budget_ite (budget_natEq hr (budget_const 0)) hr0Br
    (budget_ite (budget_natLt hr hw1) hr1Br
    (budget_ite (budget_natLt hr h2w1) hr2Br
    (budget_ite (budget_natEq hr (budget_natSub hs1 (budget_const 2))) hkeep hreset)))
  have hout : ComputableInSpace (satR1StateCore modeUnique cW) encP encBits
      fun p => (encP p).length :=
    (budget_ite (budget_natLt hidx hpref) hisoBr hrestBr).of_enc_eq fun p => by
      unfold satR1StateCore
      simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact computableInLogSpace_ctxReadSlice (16 * cW) (4 * cW) 2 hOff hLen hout

theorem satR1_ansEmit_inLogSpace :
    ComputableInLogSpace
      (ctxReadSlice (16 * cW) (4 * cW) 0 (fun _ => 0) (fun _ => 0)
        (satR1AnsEmitOut modeUnique cW))
      encStateIn encBits := by
  have hs : ComputableInSpace (fun _ : StateCtx => 0) encStateCtx encNat
      fun c => (encStateCtx c).length := budget_const 0
  let encP := encPair encStateCtx encBits
  obtain ⟨hn, hu, hidx, hbit⟩ := satStatePair_proj
  have hw := budget_satWBits cW hn
  have hmd := budget_getReg 0 hw hu
  have haux7 := budget_getReg 7 hw hu
  have hpref := budget_ite (budget_natEq hmd (budget_const 2))
    (budget_satIsoCount modeUnique hn) (budget_const 0)
  have hbitList := budget_bitsCons hbit (budget_const [])
  have hiso := budget_ite (budget_const modeUnique)
    (budget_ite
      (oc_budget_boolAnd (budget_natEq (budget_natMod hidx (budget_const 2)) (budget_const 1))
        (budget_natEq haux7 (budget_const 1)))
      hbitList (budget_const []))
    hbitList
  have hout : ComputableInSpace (satR1AnsEmitOut modeUnique cW) encP encBits
      fun p => (encP p).length :=
    (budget_ite (budget_natLt hidx hpref) hiso (budget_const [])).of_enc_eq fun p => by
      unfold satR1AnsEmitOut
      simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact computableInLogSpace_ctxReadSlice (16 * cW) (4 * cW) 0 hs hs hout

theorem satR1_ansTape_oneWay :
    OneWayInPlaceFLWithAux (fun p => oneWayBlockOpFn (auxReadFn (16 * cW) (4 * cW)
      (satR1Cmd modeUnique pN pCat cW) p.1, p.2)) := by
  refine oneWayBlockOp_of_auxFn (16 * cW) (4 * cW) ?_
  have hc := budget_id (enc := encAuxCtx) (.refl _)
  have hn : ComputableInSpace (fun c : AuxCtx => c.1.1) encAuxCtx encNat
      fun c => (encAuxCtx c).length := fst' (fst' hc)
  have hu : ComputableInSpace (fun c : AuxCtx => c.1.2) encAuxCtx encBits
      fun c => (encAuxCtx c).length := snd' (fst' hc)
  have hidx : ComputableInSpace (fun c : AuxCtx => c.2.1) encAuxCtx encNat
      fun c => (encAuxCtx c).length := fst' (snd' hc)
  have hw := budget_satWBits cW hn
  have hhLen := budget_satHLen hn
  have hhLenB := satHLen_bound_of_size size_auxCtx_fst_le
  have hB := budget_satB hn
  have hBB := satB_bound_of_size size_auxCtx_fst_le
  have hL := budget_satL hn
  have hL' := budget_satL' hn
  have hs1 := budget_satStride1 hn
  have hN := budget_polyEval pN hn
  have hbase := budget_satBaseOff pN pCat hn
  have hmd := budget_getReg 0 hw hu
  have hk := budget_getReg 1 hw hu
  have hw0 := budget_getReg 4 hw hu
  have hw1 := budget_getReg 6 hw hu
  have hhdrJ := budget_getReg 7 hw hu
  have hpref := budget_ite (budget_natEq hmd (budget_const 2))
    (budget_satIsoCount modeUnique hn) (budget_const 0)
  have hrel := budget_natSub hidx hpref
  have hs := budget_natDiv hrel hs1
  have hr := budget_natMod hrel hs1
  have hi := budget_natSub (budget_natSub hk (budget_const 1)) hs
  have hprefOff := budget_natAdd hbase (budget_natMul hi hL')
  have hsuf := budget_natMul (budget_natSub (budget_natSub hN (budget_const 1)) hi) hL
  have hcmd1 := budget_encBlockCmd_delWindow hprefOff
    (budget_natAdd (budget_natSub hL hB) hsuf) (budget_bitsReplicateFalse hhLen hhLenB)
  have hcmd2 := budget_encBlockCmd_insWindow
    (budget_natAdd hprefOff (budget_natMul hhdrJ hB))
    (budget_natAdd (budget_natSub hL (budget_natMul (budget_natSucc hhdrJ) hB)) hsuf)
    (budget_encFixed hB (budget_natSub hw1 hw0) hBB)
  exact (budget_ite (budget_natLt hidx hpref) (budget_const [false])
    (budget_ite (budget_natEq hr (budget_natSub hs1 (budget_const 2))) hcmd1
      (budget_ite (budget_natEq hr (budget_natSub hs1 (budget_const 1))) hcmd2
        (budget_const [false])))).of_enc_eq fun c => by
      unfold satR1Cmd; simp only [restoreSliceCmd1_eq, restoreSliceCmd2_eq, encBlockCmd_nop,
        encBlockCmd_delWindow, encBlockCmd_insWindow]
      simp only [decide_eq_true_eq]

/-- Complete Round 1 `NonAdaptiveStreamRound` for both Unique-SAT and `thm:fsat`. -/
@[simps -isSimp, expose] def satRound1 : NonAdaptiveStreamRound where
  qGen := sliceQueryList (16 * cW) (satR1QCount modeUnique pN cW) (satR1QMeta modeUnique cW)
    (satR1QOff modeUnique pN pCat cW) (satR1QLen modeUnique cW)
  qGen_inLogSpace := satR1_qGen_inLogSpace modeUnique pN pCat cW
  initStep :=
    { tapeFn := fun p => p.2
      tape_oneWay := oneWayInPlaceFLWithAux_id
      stateFn := ctxReadSlice (16 * cW) (4 * cW) 0 (fun _ => 0) (fun _ => 0) (satR1InitOut pN cW)
      state_inLogSpace := satR1_initState_inLogSpace pN cW
      emitFn := satR1InitEmit modeUnique cW
      emit_inLogSpace := satR1_initEmit_inLogSpace modeUnique cW }
  ansStep :=
    { tapeFn := fun p => oneWayBlockOpFn (auxReadFn (16 * cW) (4 * cW)
        (satR1Cmd modeUnique pN pCat cW) p.1, p.2)
      tape_oneWay := satR1_ansTape_oneWay modeUnique pN pCat cW
      stateFn := ctxReadSlice (16 * cW) (4 * cW) 2 (satR1HdrOff modeUnique pN pCat cW) satR1HdrLen
        (satR1StateCore modeUnique cW)
      state_inLogSpace := satR1_ansState_inLogSpace modeUnique pN pCat cW
      emitFn := ctxReadSlice (16 * cW) (4 * cW) 0 (fun _ => 0) (fun _ => 0)
        (satR1AnsEmitOut modeUnique cW)
      emit_inLogSpace := satR1_ansEmit_inLogSpace modeUnique cW }

end Round1

end Papers.arxiv_2512_09374
