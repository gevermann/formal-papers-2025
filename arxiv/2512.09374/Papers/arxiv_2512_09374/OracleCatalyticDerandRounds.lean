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

public import Papers.arxiv_2512_09374.OracleCatalyticDerandOracle
public import Papers.arxiv_2512_09374.OracleCatalyticSATOracle
public import Papers.arxiv_2512_09374.OracleCatalyticStateGen
public import Papers.arxiv_2512_09374.OracleCatalyticAuxGen
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Simps.Basic

/-!
# Explicit `FL` and `1way-inplaceFL` Rounds for Two-Round Catalytic Derandomization

This module constructs the two `NonAdaptiveRound`s (`derandRound0` and `derandRound1`) and the
logspace final decision extractor (`derandStage2Out`) powering
`BPP, MA, coMA, ZPP^{NP[1]} ⊆ CL^{NP}_{2-round}` (`oracle.tex:293-312`):

* `derandRound0`: asks `qYes`/`qNo` (nice-input test), then scans `N` catalytic `(T_i, W_i)` blocks
  with period `P = 3 * m + 1` per weight (`q1`, `q2`/`q3` threshold test, and `q2` isolated-circuit
  write). Every non-hard block compresses from `L` to `L - 1 = L'` via Case A (threshold weight
  deletion + `true :: encFixed hLen j` header) or Case B (overwriting `T_i[0..m)` with `C_i`,
  deleting `T_i[m..m+2)`, and prepending `[false]`).
* `derandRound1`: evaluates `qHard` on `T_{kComp}` in hard-truth-table mode (`md = 1`), preserves
  the Stage-1 `PSPACE` answer in compressed mode (`md = 0`) or nice answer (`md = 3`), and restores
  every compressed block in reverse order via Case A (`q4`/`q5`) or Case B (`m + 2` `qEval` calls).
* `derandStage2Out`: logspace Stage 2 output function extracting register 2 (`ans`) as `encBool`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
open Cslib Cslib.Complexity

/-! ### 1. Packed-Register Helpers and Space-Budget Bounds -/

section DerandRegHelpers

/-- Register bit-width `cW * (Nat.size (n + 1) + 1)` holding all polynomial-bounded counters. -/
@[expose] def drWBits (cW n : ℕ) : ℕ := cW * (Nat.size (n + 1) + 1)

theorem drWBits_eq (cW n : ℕ) :
    drWBits cW n = cW * (Nat.size (n + 1) + 1) := rfl

/-- Pack 8 natural-number registers of width `w`. -/
@[expose] def drPack8 (w a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) : List Bool :=
  packRegs w [a0, a1, a2, a3, a4, a5, a6, a7]

/-- Header slice read-cap `cS` guaranteeing `1 + drHLen e n ≤ drHdrCap e * (size n + 1)`. -/
@[expose] def drHdrCap (e : ℕ) : ℕ := 16200 * (e + 10) + 10

theorem length_drPack8 (w a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) :
    (drPack8 w a0 a1 a2 a3 a4 a5 a6 a7).length = 8 * w := by
  simpa [drPack8] using length_packRegs w [a0, a1, a2, a3, a4, a5, a6, a7]

theorem drWBits_mul_le (cW n : ℕ) : 8 * drWBits cW n ≤ 16 * cW * (Nat.size n + 1) := by
  unfold drWBits
  have h := size_succ_le_size_add_one n
  nlinarith

theorem drWBits_le_capI (cW n : ℕ) : drWBits cW n ≤ 4 * cW * (Nat.size n + 1) := by
  unfold drWBits
  have h := size_succ_le_size_add_one n
  nlinarith

theorem drLog2_le_size (n : ℕ) : Nat.log2 n ≤ Nat.size n := by
  rw [Nat.log2_eq_log_two]
  by_cases h0 : n = 0
  · simp [h0]
  · by_contra hge
    have hlt := Nat.lt_size_self n
    have hle := Nat.pow_le_pow_right two_pos (show Nat.size n ≤ Nat.log 2 n by omega)
    have hlog := Nat.pow_log_le_self 2 h0
    omega

theorem drSize_drM_le (e n : ℕ) : Nat.size (drM e n) ≤ 16200 * (e + 10) * (Nat.size n + 1) := by
  have hm : drM e n < 2 ^ (16200 * drTau e n) := by
    have h1 := drTwoMulM_lt_LT e n
    have h2 : drLT e n = 2 ^ (16200 * drTau e n) := by
      rw [drLT_eq, drNSTV_eq, drB_eq]; congr 1; ring
    omega
  have hsz : Nat.size (drM e n) ≤ 16200 * drTau e n := Nat.size_le.mpr hm
  have hlog := drLog2_le_size n
  rw [drTau_eq] at hsz
  nlinarith

theorem one_add_drHLen_le_cap (e n : ℕ) :
    1 + drHLen e n ≤ drHdrCap e * (Nat.size n + 1) := by
  have h := drSize_drM_le e n
  rw [drHLen_eq]; unfold drHdrCap
  nlinarith

theorem drLog_of_size {α : Type} {Bs : α → ℕ} {n : α → ℕ}
    (hsz : ∀ a, Nat.size (n a) ≤ Bs a) : ∃ C, ∀ a, Nat.log2 (n a) ≤ C * (Bs a + 1) :=
  ⟨1, fun a => by have := drLog2_le_size (n a); have := hsz a; omega⟩

theorem drWBits_bound_of_size {α : Type} {Bs : α → ℕ} (cW : ℕ) {n : α → ℕ}
    (hsz : ∀ a, Nat.size (n a) ≤ Bs a) : (fun a => drWBits cW (n a)) ≼ Bs :=
  ⟨2 * cW, fun a => by
    unfold drWBits
    have h1 := size_succ_le_size_add_one (n a)
    have h2 := hsz a
    nlinarith⟩

theorem drHLen_bound_of_size {α : Type} {Bs : α → ℕ} (e : ℕ) {n : α → ℕ}
    (hsz : ∀ a, Nat.size (n a) ≤ Bs a) : (fun a => drHLen e (n a)) ≼ Bs :=
  ⟨drHdrCap e, fun a => by
    dsimp only
    have h1 := one_add_drHLen_le_cap e (n a)
    have h2 := hsz a
    have h3 : drHdrCap e * (Nat.size (n a) + 1) ≤ drHdrCap e * (Bs a + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega⟩

theorem drBW_bound_of_size {α : Type} {Bs : α → ℕ} (e : ℕ) {n : α → ℕ}
    (hsz : ∀ a, Nat.size (n a) ≤ Bs a) : (fun a => drBW e (n a)) ≼ Bs :=
  ⟨drHdrCap e + 2, fun a => by
    have h1 := one_add_drHLen_le_cap e (n a)
    have h2 := hsz a
    dsimp only; rw [drBW_eq]
    nlinarith⟩

theorem drSize_queryCtx_le (c : QueryCtx) : Nat.size c.1.1 ≤ (encQueryCtx c).length := by
  have hlen : Nat.size c.1.1 = (Nat.bits c.1.1).length := (Nat.size_eq_bits_len _).symm
  rw [hlen]
  simp only [encQueryCtx_apply, length_encPair, encNat_apply, encBits_apply]
  omega

theorem drSize_queryCtxIdx_le (p : QueryCtx × ℕ) :
    Nat.size p.1.1.1 ≤ (encPair encQueryCtx encNat p).length := by
  have h := drSize_queryCtx_le p.1
  rw [length_encPair]
  omega

theorem drSize_stateCtx_le (c : StateCtx) : Nat.size c.1.1.1 ≤ (encStateCtx c).length := by
  have hlen : Nat.size c.1.1.1 = (Nat.bits c.1.1.1).length := (Nat.size_eq_bits_len _).symm
  rw [hlen]
  simp only [encStateCtx_apply, length_encPair, encNat_apply, encBits_apply, encBool_apply,
    List.length_singleton]
  omega

theorem drSize_statePair_le (p : StateCtx × List Bool) :
    Nat.size p.1.1.1.1 ≤ (encPair encStateCtx encBits p).length := by
  have h := drSize_stateCtx_le p.1
  rw [length_encPair]
  omega

theorem drSize_auxCtx_le (c : AuxCtx) : Nat.size c.1.1 ≤ (encAuxCtx c).length := by
  have hlen : Nat.size c.1.1 = (Nat.bits c.1.1).length := (Nat.size_eq_bits_len _).symm
  rw [hlen]
  simp only [encAuxCtx_apply, length_encPair, encNat_apply, encBits_apply, encBool_apply,
    List.length_singleton]
  omega

theorem budget_drBoolAnd {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {a b : α → Bool}
    (ha : ComputableInSpace a encIn encBool Bs) (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => a x && b x) encIn encBool Bs :=
  (budget_ite ha hb (budget_const false)).of_enc_eq fun x => by cases a x <;> rfl

theorem budget_drBoolNot {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {a : α → Bool}
    (ha : ComputableInSpace a encIn encBool Bs) :
    ComputableInSpace (fun x => !a x) encIn encBool Bs :=
  (budget_ite ha (budget_const false) (budget_const true)).of_enc_eq fun x => by cases a x <;> rfl

theorem budget_drNatLe {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {a b : α → ℕ}
    (ha : ComputableInSpace a encIn encNat Bs) (hb : ComputableInSpace b encIn encNat Bs) :
    ComputableInSpace (fun x => decide (a x ≤ b x)) encIn encBool Bs :=
  (budget_drBoolNot (budget_natLt hb ha)).of_enc_eq fun x => by
    congr 1; by_cases h : a x ≤ b x <;> simp [h]; omega

theorem budget_drWBits {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} (cW : ℕ) {n : α → ℕ}
    (hn : ComputableInSpace n encIn encNat Bs) :
    ComputableInSpace (fun a => drWBits cW (n a)) encIn encNat Bs :=
  budget_natMul (budget_const cW) (budget_natSucc (budget_natSize (budget_natSucc hn)))

theorem budget_drPack8 {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {w a0 a1 a2 a3 a4 a5 a6 a7 : α → ℕ}
    (hw : ComputableInSpace w encIn encNat Bs) (hwB : w ≼ Bs)
    (h0 : ComputableInSpace a0 encIn encNat Bs) (h1 : ComputableInSpace a1 encIn encNat Bs)
    (h2 : ComputableInSpace a2 encIn encNat Bs) (h3 : ComputableInSpace a3 encIn encNat Bs)
    (h4 : ComputableInSpace a4 encIn encNat Bs) (h5 : ComputableInSpace a5 encIn encNat Bs)
    (h6 : ComputableInSpace a6 encIn encNat Bs) (h7 : ComputableInSpace a7 encIn encNat Bs) :
    ComputableInSpace
      (fun a => drPack8 (w a) (a0 a) (a1 a) (a2 a) (a3 a) (a4 a) (a5 a) (a6 a) (a7 a))
      encIn encBits Bs := by
  have hcat :=
    budget_bitsAppend (budget_encFixed hw h0 hwB)
    (budget_bitsAppend (budget_encFixed hw h1 hwB)
    (budget_bitsAppend (budget_encFixed hw h2 hwB)
    (budget_bitsAppend (budget_encFixed hw h3 hwB)
    (budget_bitsAppend (budget_encFixed hw h4 hwB)
    (budget_bitsAppend (budget_encFixed hw h5 hwB)
    (budget_bitsAppend (budget_encFixed hw h6 hwB) (budget_encFixed hw h7 hwB)))))))
  exact hcat.of_enc_eq fun a => by simp [drPack8, packRegs_eq]

theorem budget_encDerandMeta {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {t a b : α → ℕ}
    (ht : ComputableInSpace t encIn encNat Bs) (ha : ComputableInSpace a encIn encNat Bs)
    (hb : ComputableInSpace b encIn encNat Bs) :
    ComputableInSpace (fun x => encDerandMeta (t x, a x, b x)) encIn encBits Bs :=
  (budget_prod ht (budget_prod ha hb)).of_enc_eq fun _ => rfl

end DerandRegHelpers

/-! ### 2. Round 0 (`derandRound0`): Nice Check, Circuit Isolation, and Uniform Compression -/

section DerandRound0

variable (e : ℕ) (pN pCat : Polynomial ℕ) (cW : ℕ)

/-- Number of queries emitted by Round 0: `2 + pN.eval n * drStride0 e n`. -/
@[expose] def drR0QCount (ctx : QueryCtx) : ℕ :=
  2 + pN.eval ctx.1.1 * drStride0 e ctx.1.1

theorem drR0QCount_eq (ctx : QueryCtx) :
    drR0QCount e pN ctx =
      (2 + pN.eval ctx.1.1 * drStride0 e ctx.1.1) := rfl

/-- Catalytic slice offset for Round 0 query `p.2`: `0` on nice checks, else `base + i * L`. -/
@[expose] def drR0QOff (p : QueryCtx × ℕ) : ℕ :=
  let n := p.1.1.1
  if p.2 < 2 then 0
  else
    let i := (p.2 - 2) / drStride0 e n
    drBaseOff e pN pCat n + i * drL e n

theorem drR0QOff_eq (p : QueryCtx × ℕ) :
    drR0QOff e pN pCat p =
      (let n := p.1.1.1
      if p.2 < 2 then 0
      else
        let i := (p.2 - 2) / drStride0 e n
        drBaseOff e pN pCat n + i * drL e n) := rfl

/-- Catalytic slice length for Round 0 query `p.2`: `0` on nice checks, else `drL e n`. -/
@[expose] def drR0QLen (p : QueryCtx × ℕ) : ℕ :=
  if p.2 < 2 then 0 else drL e p.1.1.1

theorem drR0QLen_eq (p : QueryCtx × ℕ) :
    drR0QLen e p =
      (if p.2 < 2 then 0 else drL e p.1.1.1) := rfl

/-- Metadata encoding for Round 0 query `p.2` (`qYes`, `qNo`, `q1`, `q2`, `q3`, `q2` write). -/
@[expose] def drR0QMeta (p : QueryCtx × ℕ) : List Bool :=
  let n := p.1.1.1
  let idx := p.2
  if idx = 0 then encDerandMeta (0, 0, 0)
  else if idx = 1 then encDerandMeta (1, 0, 0)
  else
    let m := drM e n
    let wMax := drWMax e n
    let P := 3 * m + 1
    let r := (idx - 2) % drStride0 e n
    if r < (wMax + 1) * P then
      let wv := r / P
      let sub := r % P
      if sub = 0 then encDerandMeta (2, wv, 0)
      else if sub ≤ 2 * m then
        let u := sub - 1
        let j := u / 2
        let tag := if u % 2 = 0 then 3 else 4
        encDerandMeta (tag, wv, j)
      else encDerandMeta (3, wv, sub - (2 * m + 1))
    else encDerandMeta (2, 0, 0)

theorem drR0QMeta_eq (p : QueryCtx × ℕ) :
    drR0QMeta e p =
      (let n := p.1.1.1
      let idx := p.2
      if idx = 0 then encDerandMeta (0, 0, 0)
      else if idx = 1 then encDerandMeta (1, 0, 0)
      else
        let m := drM e n; let wMax := drWMax e n
        let P := 3 * m + 1; let r := (idx - 2) % drStride0 e n
        if r < (wMax + 1) * P then
          let wv := r / P; let sub := r % P
          if sub = 0 then encDerandMeta (2, wv, 0)
          else if sub ≤ 2 * m then
            let u := sub - 1; let j := u / 2
            let tag := if u % 2 = 0 then 3 else 4
            encDerandMeta (tag, wv, j)
          else encDerandMeta (3, wv, sub - (2 * m + 1))
        else encDerandMeta (2, 0, 0)) := rfl

/-- Round 0 `initStep` state output: 8 zeroed registers of width `drWBits cW n`. -/
@[expose] def drR0InitOut (p : StateCtx × List Bool) : List Bool :=
  drPack8 (drWBits cW p.1.1.1.1) 0 0 0 0 0 0 0 0

theorem drR0InitOut_eq (p : StateCtx × List Bool) :
    drR0InitOut cW p =
      (drPack8 (drWBits cW p.1.1.1.1) 0 0 0 0 0 0 0 0) := rfl

/-- Round 0 `ansStep` pure state update on `((n, u), (idx, bit))`. -/
@[expose] def drR0StateCore (n : ℕ) (u : List Bool) (idx : ℕ) (bit : Bool) : List Bool :=
  let w := drWBits cW n
  let m := drM e n
  let wMax := drWMax e n
  let P := 3 * m + 1
  let s0 := drStride0 e n
  let N := pN.eval n
  let md := getReg w u 0
  let fFound := getReg w u 1
  let wMin := getReg w u 2
  let tFound := getReg w u 3
  let tIdx := getReg w u 4
  let b2 := getReg w u 5
  let kComp := getReg w u 6
  let ans := getReg w u 7
  let nextRegs : List Bool :=
    if idx = 0 then
      if bit then drPack8 w 3 0 0 0 0 0 0 1 else drPack8 w 0 0 0 0 0 0 0 0
    else if idx = 1 then
      if md ≠ 0 then drPack8 w md fFound wMin tFound tIdx b2 kComp ans
      else if bit then drPack8 w 3 0 0 0 0 0 0 0
      else drPack8 w 0 0 0 0 0 0 0 0
    else if md ≠ 0 then
      drPack8 w md fFound wMin tFound tIdx b2 kComp ans
    else
      let idx' := idx - 2
      let i := idx' / s0
      let r := idx' % s0
      if r < (wMax + 1) * P then
        let wv := r / P
        let sub := r % P
        if sub = 0 then
          if fFound = 0 ∧ bit = true then drPack8 w 0 1 wv 0 0 0 kComp ans
          else drPack8 w 0 fFound wMin tFound tIdx b2 kComp ans
        else if sub ≤ 2 * m then
          let u' := sub - 1
          let j := u' / 2
          let isQ3 := u' % 2
          if fFound = 1 ∧ wv = wMin then
            if isQ3 = 0 then
              drPack8 w 0 1 wMin tFound tIdx (if bit then 1 else 0) kComp ans
            else if tFound = 0 ∧ b2 = 1 ∧ bit = true then
              drPack8 w 0 1 wMin 1 j b2 kComp ans
            else drPack8 w 0 1 wMin tFound tIdx b2 kComp ans
          else drPack8 w 0 fFound wMin tFound tIdx b2 kComp ans
        else drPack8 w 0 fFound wMin tFound tIdx b2 kComp ans
      else if r = s0 - 2 then
        if fFound = 0 then drPack8 w 1 0 0 0 0 0 i 0
        else drPack8 w 0 1 wMin tFound tIdx b2 kComp ans
      else drPack8 w 0 0 0 0 0 0 kComp ans
  if idx + 1 = 2 + N * s0 then
    let md' := getReg w nextRegs 0
    let kComp' := getReg w nextRegs 6
    let ans' := getReg w nextRegs 7
    if md' = 0 then [true]
    else false :: drPack8 w md' kComp' ans' 0 0 0 0 0
  else nextRegs

theorem drR0StateCore_eq (n : ℕ) (u : List Bool) (idx : ℕ) (bit : Bool) :
    drR0StateCore e pN cW n u idx bit =
      (let w := drWBits cW n
      let m := drM e n; let wMax := drWMax e n
      let P := 3 * m + 1; let s0 := drStride0 e n
      let N := pN.eval n; let md := getReg w u 0
      let fFound := getReg w u 1; let wMin := getReg w u 2
      let tFound := getReg w u 3; let tIdx := getReg w u 4
      let b2 := getReg w u 5; let kComp := getReg w u 6
      let ans := getReg w u 7
      let nextRegs : List Bool :=
        if idx = 0 then
          if bit then drPack8 w 3 0 0 0 0 0 0 1 else drPack8 w 0 0 0 0 0 0 0 0
        else if idx = 1 then
          if md ≠ 0 then drPack8 w md fFound wMin tFound tIdx b2 kComp ans
          else if bit then drPack8 w 3 0 0 0 0 0 0 0
          else drPack8 w 0 0 0 0 0 0 0 0
        else if md ≠ 0 then
          drPack8 w md fFound wMin tFound tIdx b2 kComp ans
        else
          let idx' := idx - 2; let i := idx' / s0
          let r := idx' % s0
          if r < (wMax + 1) * P then
            let wv := r / P; let sub := r % P
            if sub = 0 then
              if fFound = 0 ∧ bit = true then drPack8 w 0 1 wv 0 0 0 kComp ans
              else drPack8 w 0 fFound wMin tFound tIdx b2 kComp ans
            else if sub ≤ 2 * m then
              let u' := sub - 1; let j := u' / 2
              let isQ3 := u' % 2
              if fFound = 1 ∧ wv = wMin then
                if isQ3 = 0 then
                  drPack8 w 0 1 wMin tFound tIdx (if bit then 1 else 0) kComp ans
                else if tFound = 0 ∧ b2 = 1 ∧ bit = true then
                  drPack8 w 0 1 wMin 1 j b2 kComp ans
                else drPack8 w 0 1 wMin tFound tIdx b2 kComp ans
              else drPack8 w 0 fFound wMin tFound tIdx b2 kComp ans
            else drPack8 w 0 fFound wMin tFound tIdx b2 kComp ans
          else if r = s0 - 2 then
            if fFound = 0 then drPack8 w 1 0 0 0 0 0 i 0
            else drPack8 w 0 1 wMin tFound tIdx b2 kComp ans
          else drPack8 w 0 0 0 0 0 0 kComp ans
      if idx + 1 = 2 + N * s0 then
        let md' := getReg w nextRegs 0; let kComp' := getReg w nextRegs 6
        let ans' := getReg w nextRegs 7
        if md' = 0 then [true]
        else false :: drPack8 w md' kComp' ans' 0 0 0 0 0
      else nextRegs) := rfl

/-- Round 0 `ansStep` tape command on `AuxCtx`. -/
@[expose] def drR0Cmd (c : AuxCtx) : List Bool :=
  let n := c.1.1
  let u := c.1.2
  let idx := c.2.1
  let bit := c.2.2
  if idx < 2 then encBlockCmd .nop
  else
    let w := drWBits cW n
    let m := drM e n
    let hLen := drHLen e n
    let B := drBW e n
    let LT := drLT e n
    let LW := drLW e n
    let L := drL e n
    let L' := drL' e n
    let wMax := drWMax e n
    let P := 3 * m + 1
    let s0 := drStride0 e n
    let N := pN.eval n
    let base := drBaseOff e pN pCat n
    let idx' := idx - 2
    let i := idx' / s0
    let r := idx' % s0
    let md := getReg w u 0
    let fFound := getReg w u 1
    let wMin := getReg w u 2
    let tFound := getReg w u 3
    let tIdx := getReg w u 4
    let pref := base + i * L'
    let suf := (N - 1 - i) * L
    if md = 0 ∧ fFound = 1 then
      if r < (wMax + 1) * P then
        let wv := r / P
        let sub := r % P
        if 2 * m < sub ∧ wv = wMin ∧ tFound = 0 then
          encBlockCmd (.delWindow (pref + (sub - (2 * m + 1))) 0 [bit])
        else encBlockCmd .nop
      else if tFound = 1 then
        if r = s0 - 2 then
          encBlockCmd (compressSliceCmd1 pref (LT + tIdx * B) B ((LW - (tIdx + 1) * B) + suf))
        else if r = s0 - 1 then
          encBlockCmd (compressSliceCmd2 pref ((L - B) + suf) (true :: encFixed hLen tIdx))
        else encBlockCmd .nop
      else
        if r = s0 - 2 then
          encBlockCmd (compressSliceCmd1 pref m 2 ((L - (m + 2)) + suf))
        else if r = s0 - 1 then
          encBlockCmd (compressSliceCmd2 pref ((L - 2) + suf) [false])
        else encBlockCmd .nop
    else encBlockCmd .nop

theorem drR0Cmd_eq (c : AuxCtx) :
    drR0Cmd e pN pCat cW c =
      (let n := c.1.1
      let u := c.1.2; let idx := c.2.1
      let bit := c.2.2
      if idx < 2 then encBlockCmd .nop
      else
        let w := drWBits cW n; let m := drM e n
        let hLen := drHLen e n; let B := drBW e n
        let LT := drLT e n; let LW := drLW e n
        let L := drL e n; let L' := drL' e n
        let wMax := drWMax e n; let P := 3 * m + 1
        let s0 := drStride0 e n; let N := pN.eval n
        let base := drBaseOff e pN pCat n; let idx' := idx - 2
        let i := idx' / s0; let r := idx' % s0
        let md := getReg w u 0; let fFound := getReg w u 1
        let wMin := getReg w u 2; let tFound := getReg w u 3
        let tIdx := getReg w u 4; let pref := base + i * L'
        let suf := (N - 1 - i) * L
        if md = 0 ∧ fFound = 1 then
          if r < (wMax + 1) * P then
            let wv := r / P; let sub := r % P
            if 2 * m < sub ∧ wv = wMin ∧ tFound = 0 then
              encBlockCmd (.delWindow (pref + (sub - (2 * m + 1))) 0 [bit])
            else encBlockCmd .nop
          else if tFound = 1 then
            if r = s0 - 2 then
              encBlockCmd (compressSliceCmd1 pref (LT + tIdx * B) B ((LW - (tIdx + 1) * B) + suf))
            else if r = s0 - 1 then
              encBlockCmd (compressSliceCmd2 pref ((L - B) + suf) (true :: encFixed hLen tIdx))
            else encBlockCmd .nop
          else
            if r = s0 - 2 then
              encBlockCmd (compressSliceCmd1 pref m 2 ((L - (m + 2)) + suf))
            else if r = s0 - 1 then
              encBlockCmd (compressSliceCmd2 pref ((L - 2) + suf) [false])
            else encBlockCmd .nop
        else encBlockCmd .nop) := rfl

theorem drR0_qGen_inLogSpace :
    ComputableInLogSpace
      (sliceQueryList (16 * cW) (drR0QCount e pN) (drR0QMeta e)
        (drR0QOff e pN pCat) (drR0QLen e))
      (encPair (encPair encBits encBits) encBits) (encList encBits) := by
  have hqC : ComputableInSpace (drR0QCount e pN) encQueryCtx encNat
      fun c => (encQueryCtx c).length := by
    have hn : ComputableInSpace (fun c : QueryCtx => c.1.1) encQueryCtx encNat
        fun c => (encQueryCtx c).length :=
      fst' (fst' (budget_id (enc := encQueryCtx) (.refl _)))
    have hlog := drLog_of_size drSize_queryCtx_le
    exact budget_natAdd (budget_const 2)
      (budget_natMul (budget_polyEval pN hn) (budget_drStride0 e hn hlog))
  let encQI := encPair encQueryCtx encNat
  have hctx := fst encQueryCtx encNat
  have hn : ComputableInSpace (fun p : QueryCtx × ℕ => p.1.1.1) encQI encNat
      fun p => (encQI p).length := fst' (fst' hctx)
  have hidx := snd encQueryCtx encNat
  have hlog := drLog_of_size drSize_queryCtxIdx_le
  have hs0 := budget_drStride0 e hn hlog
  have hL := budget_drL e hn hlog
  have hbase := budget_drBaseOff e pN pCat hn hlog
  have hidx' := budget_natSub hidx (budget_const 2)
  have hi := budget_natDiv hidx' hs0
  have hr := budget_natMod hidx' hs0
  have hOff : ComputableInSpace (drR0QOff e pN pCat) encQI encNat
      fun p => (encQI p).length :=
    (budget_ite (budget_natLt hidx (budget_const 2)) (budget_const 0)
      (budget_natAdd hbase (budget_natMul hi hL))).of_enc_eq fun p => by
        unfold drR0QOff; simp only [decide_eq_true_eq]
  have hLen : ComputableInSpace (drR0QLen e) encQI encNat fun p => (encQI p).length :=
    (budget_ite (budget_natLt hidx (budget_const 2)) (budget_const 0) hL).of_enc_eq fun p => by
      unfold drR0QLen; simp only [decide_eq_true_eq]
  have hMeta : ComputableInSpace (drR0QMeta e) encQI encBits fun p => (encQI p).length := by
    have hm := budget_drM e hn hlog
    have hwMax := budget_drWMax e hn hlog
    have h2m := budget_natMul (budget_const 2) hm
    have hP := budget_natAdd (budget_natMul (budget_const 3) hm) (budget_const 1)
    have hlim := budget_natMul (budget_natAdd hwMax (budget_const 1)) hP
    have hwv := budget_natDiv hr hP
    have hsub := budget_natMod hr hP
    have hu := budget_natSub hsub (budget_const 1)
    have hj := budget_natDiv hu (budget_const 2)
    have htag := budget_ite (encB := encNat)
      (budget_natEq (budget_natMod hu (budget_const 2)) (budget_const 0))
      (budget_const 3) (budget_const 4)
    have hscan := budget_ite (budget_natEq hsub (budget_const 0))
      (budget_encDerandMeta (budget_const 2) hwv (budget_const 0))
      (budget_ite (budget_drNatLe hsub h2m)
        (budget_encDerandMeta htag hwv hj)
        (budget_encDerandMeta (budget_const 3) hwv
          (budget_natSub hsub (budget_natAdd h2m (budget_const 1)))))
    have hblk := budget_ite (budget_natLt hr hlim) hscan
      (budget_encDerandMeta (budget_const 2) (budget_const 0) (budget_const 0))
    exact (budget_ite (budget_natEq hidx (budget_const 0))
      (budget_encDerandMeta (budget_const 0) (budget_const 0) (budget_const 0))
      (budget_ite (budget_natEq hidx (budget_const 1))
        (budget_encDerandMeta (budget_const 1) (budget_const 0) (budget_const 0))
        hblk)).of_enc_eq fun p => by
          unfold drR0QMeta; simp only [decide_eq_true_eq]
  exact computableInLogSpace_sliceQueryList (16 * cW) hqC hMeta hOff hLen

theorem drR0_initState_inLogSpace :
    ComputableInLogSpace
      (ctxReadSlice (16 * cW) (4 * cW) 0 (fun _ => 0) (fun _ => 0) (drR0InitOut cW))
      encStateIn encBits := by
  have hs : ComputableInSpace (fun _ : StateCtx => 0) encStateCtx encNat
      fun c => (encStateCtx c).length := budget_const 0
  let encP := encPair encStateCtx encBits
  have hn : ComputableInSpace (fun p : StateCtx × List Bool => p.1.1.1.1) encP encNat
      fun p => (encP p).length := fst' (fst' (fst' (fst encStateCtx encBits)))
  have hout : ComputableInSpace (drR0InitOut cW) encP encBits fun p => (encP p).length :=
    budget_drPack8 (budget_drWBits cW hn) (drWBits_bound_of_size cW drSize_statePair_le)
      (budget_const 0) (budget_const 0) (budget_const 0) (budget_const 0)
      (budget_const 0) (budget_const 0) (budget_const 0) (budget_const 0)
  exact computableInLogSpace_ctxReadSlice (16 * cW) (4 * cW) 0 hs hs hout

private theorem drStatePair_proj :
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

theorem drR0_ansState_inLogSpace :
    ComputableInLogSpace
      (ctxReadSlice (16 * cW) (4 * cW) 0 (fun _ => 0) (fun _ => 0)
        (fun p => drR0StateCore e pN cW p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2))
      encStateIn encBits := by
  have hs : ComputableInSpace (fun _ : StateCtx => 0) encStateCtx encNat
      fun c => (encStateCtx c).length := budget_const 0
  let encP := encPair encStateCtx encBits
  obtain ⟨hn, hu, hidx, hbit⟩ := drStatePair_proj
  have hlog := drLog_of_size drSize_statePair_le
  have hw := budget_drWBits cW hn
  have hwB := drWBits_bound_of_size cW drSize_statePair_le
  have hm := budget_drM e hn hlog
  have hwMax := budget_drWMax e hn hlog
  have h2m := budget_natMul (budget_const 2) hm
  have hP := budget_natAdd (budget_natMul (budget_const 3) hm) (budget_const 1)
  have hlim := budget_natMul (budget_natAdd hwMax (budget_const 1)) hP
  have hs0 := budget_drStride0 e hn hlog
  have hN := budget_polyEval pN hn
  have hmd := budget_getReg 0 hw hu
  have hff := budget_getReg 1 hw hu
  have hwMin := budget_getReg 2 hw hu
  have htf := budget_getReg 3 hw hu
  have htIdx := budget_getReg 4 hw hu
  have hb2 := budget_getReg 5 hw hu
  have hkC := budget_getReg 6 hw hu
  have hans := budget_getReg 7 hw hu
  have hkeep := budget_drPack8 hw hwB hmd hff hwMin htf htIdx hb2 hkC hans
  have hkeep0 := budget_drPack8 hw hwB (budget_const 0) hff hwMin htf htIdx hb2 hkC hans
  have hzero := budget_drPack8 hw hwB (budget_const 0) (budget_const 0) (budget_const 0)
    (budget_const 0) (budget_const 0) (budget_const 0) (budget_const 0) (budget_const 0)
  have hidx' := budget_natSub hidx (budget_const 2)
  have hi := budget_natDiv hidx' hs0
  have hr := budget_natMod hidx' hs0
  have hwv := budget_natDiv hr hP
  have hsub := budget_natMod hr hP
  have hu' := budget_natSub hsub (budget_const 1)
  have hj := budget_natDiv hu' (budget_const 2)
  have hisQ3 := budget_natMod hu' (budget_const 2)
  have hbitN : ComputableInSpace
      (fun p : StateCtx × List Bool => if p.1.1.2.2 = true then 1 else 0)
      encP encNat (fun p => (encP p).length) := budget_ite hbit (budget_const 1) (budget_const 0)
  have hbr0 := budget_ite hbit
    (budget_drPack8 hw hwB (budget_const 3) (budget_const 0) (budget_const 0) (budget_const 0)
      (budget_const 0) (budget_const 0) (budget_const 0) (budget_const 1))
    hzero
  have hbr1 := budget_ite (budget_drBoolNot (budget_natEq hmd (budget_const 0))) hkeep
    (budget_ite hbit
      (budget_drPack8 hw hwB (budget_const 3) (budget_const 0) (budget_const 0) (budget_const 0)
        (budget_const 0) (budget_const 0) (budget_const 0) (budget_const 0))
      hzero)
  have hsub0 := budget_ite (budget_drBoolAnd (budget_natEq hff (budget_const 0)) hbit)
    (budget_drPack8 hw hwB (budget_const 0) (budget_const 1) hwv (budget_const 0)
      (budget_const 0) (budget_const 0) hkC hans)
    hkeep0
  have hsub2m := budget_ite
    (budget_drBoolAnd (budget_natEq hff (budget_const 1)) (budget_natEq hwv hwMin))
    (budget_ite (budget_natEq hisQ3 (budget_const 0))
      (budget_drPack8 hw hwB (budget_const 0) (budget_const 1) hwMin htf htIdx hbitN hkC hans)
      (budget_ite
        (budget_drBoolAnd (budget_drBoolAnd (budget_natEq htf (budget_const 0))
          (budget_natEq hb2 (budget_const 1))) hbit)
        (budget_drPack8 hw hwB (budget_const 0) (budget_const 1) hwMin (budget_const 1) hj hb2 hkC
          hans)
        (budget_drPack8 hw hwB (budget_const 0) (budget_const 1) hwMin htf htIdx hb2 hkC hans)))
    hkeep0
  have hscan := budget_ite (budget_natEq hsub (budget_const 0)) hsub0
    (budget_ite (budget_drNatLe hsub h2m) hsub2m hkeep0)
  have htrig := budget_ite (budget_natEq hff (budget_const 0))
    (budget_drPack8 hw hwB (budget_const 1) (budget_const 0) (budget_const 0) (budget_const 0)
      (budget_const 0) (budget_const 0) hi (budget_const 0))
    (budget_drPack8 hw hwB (budget_const 0) (budget_const 1) hwMin htf htIdx hb2 hkC hans)
  have hreset := budget_drPack8 hw hwB (budget_const 0) (budget_const 0) (budget_const 0)
    (budget_const 0) (budget_const 0) (budget_const 0) hkC hans
  have hblk := budget_ite (budget_natLt hr hlim) hscan
    (budget_ite (budget_natEq hr (budget_natSub hs0 (budget_const 2))) htrig hreset)
  have hnext := budget_ite (budget_natEq hidx (budget_const 0)) hbr0
    (budget_ite (budget_natEq hidx (budget_const 1)) hbr1
      (budget_ite (budget_drBoolNot (budget_natEq hmd (budget_const 0))) hkeep hblk))
  have hmd' := budget_getReg 0 hw hnext
  have hkC' := budget_getReg 6 hw hnext
  have hans' := budget_getReg 7 hw hnext
  have hhand := budget_ite (budget_natEq hmd' (budget_const 0)) (budget_const [true])
    (budget_bitsCons (budget_const false)
      (budget_drPack8 hw hwB hmd' hkC' hans' (budget_const 0)
        (budget_const 0) (budget_const 0) (budget_const 0) (budget_const 0)))
  have htot := budget_natAdd (budget_const 2) (budget_natMul hN hs0)
  have hout : ComputableInSpace
      (fun p : StateCtx × List Bool =>
        drR0StateCore e pN cW p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2)
      encP encBits fun p => (encP p).length :=
    (budget_ite (budget_natEq (budget_natSucc hidx) htot) hhand hnext).of_enc_eq fun p => by
      unfold drR0StateCore
      simp only [Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq,
        decide_eq_false_iff_not, and_assoc]
  exact computableInLogSpace_ctxReadSlice (16 * cW) (4 * cW) 0 hs hs hout

theorem drR0_ansTape_oneWay :
    OneWayInPlaceFLWithAux (fun p => oneWayBlockOpFn (auxReadFn (16 * cW) (4 * cW)
      (drR0Cmd e pN pCat cW) p.1, p.2)) := by
  refine oneWayBlockOp_of_auxFn (16 * cW) (4 * cW) ?_
  have hc := budget_id (enc := encAuxCtx) (.refl _)
  have hn : ComputableInSpace (fun c : AuxCtx => c.1.1) encAuxCtx encNat
      fun c => (encAuxCtx c).length := fst' (fst' hc)
  have hu : ComputableInSpace (fun c : AuxCtx => c.1.2) encAuxCtx encBits
      fun c => (encAuxCtx c).length := snd' (fst' hc)
  have hidx : ComputableInSpace (fun c : AuxCtx => c.2.1) encAuxCtx encNat
      fun c => (encAuxCtx c).length := fst' (snd' hc)
  have hbit : ComputableInSpace (fun c : AuxCtx => c.2.2) encAuxCtx encBool
      fun c => (encAuxCtx c).length := snd' (snd' hc)
  have hlog := drLog_of_size drSize_auxCtx_le
  have hw := budget_drWBits cW hn
  have hm := budget_drM e hn hlog
  have hhLen := budget_drHLen e hn hlog
  have hhLenB := drHLen_bound_of_size e drSize_auxCtx_le
  have hB := budget_drBW e hn hlog
  have hBB := drBW_bound_of_size e drSize_auxCtx_le
  have hLT := budget_drLT e hn hlog
  have hLW := budget_drLW e hn hlog
  have hL := budget_drL e hn hlog
  have hL' := budget_drL' e hn hlog
  have hwMax := budget_drWMax e hn hlog
  have h2m := budget_natMul (budget_const 2) hm
  have hP := budget_natAdd (budget_natMul (budget_const 3) hm) (budget_const 1)
  have hlim := budget_natMul (budget_natAdd hwMax (budget_const 1)) hP
  have hs0 := budget_drStride0 e hn hlog
  have hN := budget_polyEval pN hn
  have hbase := budget_drBaseOff e pN pCat hn hlog
  have hidx' := budget_natSub hidx (budget_const 2)
  have hi := budget_natDiv hidx' hs0
  have hr := budget_natMod hidx' hs0
  have hwv := budget_natDiv hr hP
  have hsub := budget_natMod hr hP
  have hmd := budget_getReg 0 hw hu
  have hff := budget_getReg 1 hw hu
  have hwMin := budget_getReg 2 hw hu
  have htf := budget_getReg 3 hw hu
  have htIdx := budget_getReg 4 hw hu
  have hpref := budget_natAdd hbase (budget_natMul hi hL')
  have hsuf := budget_natMul (budget_natSub (budget_natSub hN (budget_const 1)) hi) hL
  have hwr := budget_encBlockCmd_delWindow
    (budget_natAdd hpref (budget_natSub hsub (budget_natAdd h2m (budget_const 1))))
    (budget_const 0) (budget_bitsCons hbit (budget_const []))
  have hwrCond := budget_drBoolAnd
    (budget_drBoolAnd (budget_natLt h2m hsub) (budget_natEq hwv hwMin))
    (budget_natEq htf (budget_const 0))
  have hA1 := budget_encBlockCmd_delWindow
    (budget_natAdd hpref (budget_natAdd hLT (budget_natMul htIdx hB)))
    (budget_natAdd (budget_natSub hLW (budget_natMul (budget_natSucc htIdx) hB)) hsuf)
    (budget_bitsReplicateFalse hB hBB)
  have hA2 := budget_encBlockCmd_insWindow hpref
    (budget_natAdd (budget_natSub hL hB) hsuf)
    (budget_bitsCons (budget_const true) (budget_encFixed hhLen htIdx hhLenB))
  have hB1 := budget_encBlockCmd_delWindow
    (budget_natAdd hpref hm)
    (budget_natAdd (budget_natSub hL (budget_natAdd hm (budget_const 2))) hsuf)
    (budget_const [false, false])
  have hB2 := budget_encBlockCmd_insWindow hpref
    (budget_natAdd (budget_natSub hL (budget_const 2)) hsuf)
    (budget_const [false])
  have hA := budget_ite (budget_natEq hr (budget_natSub hs0 (budget_const 2))) hA1
    (budget_ite (budget_natEq hr (budget_natSub hs0 (budget_const 1))) hA2 (budget_const [false]))
  have hBbr := budget_ite (budget_natEq hr (budget_natSub hs0 (budget_const 2))) hB1
    (budget_ite (budget_natEq hr (budget_natSub hs0 (budget_const 1))) hB2 (budget_const [false]))
  have hactive := budget_ite (budget_natLt hr hlim)
    (budget_ite hwrCond hwr (budget_const [false]))
    (budget_ite (budget_natEq htf (budget_const 1)) hA hBbr)
  exact (budget_ite (budget_natLt hidx (budget_const 2)) (budget_const [false])
    (budget_ite (budget_drBoolAnd (budget_natEq hmd (budget_const 0))
      (budget_natEq hff (budget_const 1))) hactive (budget_const [false]))).of_enc_eq fun c => by
      unfold drR0Cmd; simp only [compressSliceCmd1_eq, compressSliceCmd2_eq, encBlockCmd_nop,
        encBlockCmd_delWindow, encBlockCmd_insWindow]
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc, List.replicate]

/-- Complete Round 0 `NonAdaptiveRound` for catalytic derandomization. -/
@[simps -isSimp, expose] def derandRound0 : NonAdaptiveRound where
  qGen := sliceQueryList (16 * cW) (drR0QCount e pN) (drR0QMeta e)
    (drR0QOff e pN pCat) (drR0QLen e)
  qGen_inLogSpace := drR0_qGen_inLogSpace e pN pCat cW
  initStep :=
    { tapeFn := fun p => p.2
      tape_oneWay := oneWayInPlaceFLWithAux_id
      stateFn := ctxReadSlice (16 * cW) (4 * cW) 0 (fun _ => 0) (fun _ => 0) (drR0InitOut cW)
      state_inLogSpace := drR0_initState_inLogSpace cW }
  ansStep :=
    { tapeFn := fun p => oneWayBlockOpFn (auxReadFn (16 * cW) (4 * cW)
        (drR0Cmd e pN pCat cW) p.1, p.2)
      tape_oneWay := drR0_ansTape_oneWay e pN pCat cW
      stateFn := ctxReadSlice (16 * cW) (4 * cW) 0 (fun _ => 0) (fun _ => 0)
        (fun p => drR0StateCore e pN cW p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2)
      state_inLogSpace := drR0_ansState_inLogSpace e pN cW }

end DerandRound0

/-! ### 3. Round 1 (`derandRound1`): Hard-TT Evaluation and Case-A / Case-B Restoration -/

section DerandRound1

variable (e : ℕ) (pN pCat : Polynomial ℕ) (cW : ℕ)

/-- Decode Round 1 entry mode: `0` if `u.length ≤ 1` (Stage 1 PSPACE), else `getReg 0`. -/
@[expose] def drR1EntryMode (n : ℕ) (u : List Bool) : ℕ :=
  if u.length ≤ 1 then 0 else getReg (drWBits cW n) u 0

theorem drR1EntryMode_eq (n : ℕ) (u : List Bool) :
    drR1EntryMode cW n u =
      (if u.length ≤ 1 then 0 else getReg (drWBits cW n) u 0) := rfl

/-- Decode number of compressed blocks `kComp` to restore in Round 1. -/
@[expose] def drR1EntryKComp (n : ℕ) (u : List Bool) : ℕ :=
  let md := drR1EntryMode cW n u
  if md = 0 then pN.eval n
  else if md = 1 then getReg (drWBits cW n) u 1
  else 0

theorem drR1EntryKComp_eq (n : ℕ) (u : List Bool) :
    drR1EntryKComp pN cW n u =
      (let md := drR1EntryMode cW n u
      if md = 0 then pN.eval n
      else if md = 1 then getReg (drWBits cW n) u 1
      else 0) := rfl

/-- Decode carried decision bit `ans ∈ {0, 1}` from Round 1 entry state `u`. -/
@[expose] def drR1EntryAns (n : ℕ) (u : List Bool) : ℕ :=
  if u.length ≤ 1 then (if u.getD 0 false then 1 else 0)
  else getReg (drWBits cW n) u 2

theorem drR1EntryAns_eq (n : ℕ) (u : List Bool) :
    drR1EntryAns cW n u =
      (if u.length ≤ 1 then (if u.getD 0 false then 1 else 0)
      else getReg (drWBits cW n) u 2) := rfl

/-- Number of Round 1 queries: `(if md = 1 then 1 else 0) + kComp * drStride1 e n`. -/
@[expose] def drR1QCount (ctx : QueryCtx) : ℕ :=
  let n := ctx.1.1
  let u := ctx.1.2
  let md := drR1EntryMode cW n u
  let kComp := drR1EntryKComp pN cW n u
  let pref := if md = 1 then 1 else 0
  pref + kComp * drStride1 e n

theorem drR1QCount_eq (ctx : QueryCtx) :
    drR1QCount e pN cW ctx =
      (let n := ctx.1.1
      let u := ctx.1.2; let md := drR1EntryMode cW n u
      let kComp := drR1EntryKComp pN cW n u; let pref := if md = 1 then 1 else 0
      pref + kComp * drStride1 e n) := rfl

/-- Catalytic slice offset for Round 1 query `p.2`. -/
@[expose] def drR1QOff (p : QueryCtx × ℕ) : ℕ :=
  let n := p.1.1.1
  let u := p.1.1.2
  let idx := p.2
  let md := drR1EntryMode cW n u
  let kComp := drR1EntryKComp pN cW n u
  let pref := if md = 1 then 1 else 0
  let base := drBaseOff e pN pCat n
  let L' := drL' e n
  if idx < pref then base + kComp * L'
  else
    let s := (idx - pref) / drStride1 e n
    let i := kComp - 1 - s
    base + i * L'

theorem drR1QOff_eq (p : QueryCtx × ℕ) :
    drR1QOff e pN pCat cW p =
      (let n := p.1.1.1
      let u := p.1.1.2; let idx := p.2
      let md := drR1EntryMode cW n u; let kComp := drR1EntryKComp pN cW n u
      let pref := if md = 1 then 1 else 0; let base := drBaseOff e pN pCat n
      let L' := drL' e n
      if idx < pref then base + kComp * L'
      else
        let s := (idx - pref) / drStride1 e n; let i := kComp - 1 - s
        base + i * L') := rfl

/-- Catalytic slice length for Round 1 query `p.2` (`drLT e n` on `qHard`, else `drL' e n`). -/
@[expose] def drR1QLen (p : QueryCtx × ℕ) : ℕ :=
  let n := p.1.1.1
  let u := p.1.1.2
  let pref := if drR1EntryMode cW n u = 1 then 1 else 0
  if p.2 < pref then drLT e n else drL' e n

theorem drR1QLen_eq (p : QueryCtx × ℕ) :
    drR1QLen e cW p =
      (let n := p.1.1.1
      let u := p.1.1.2; let pref := if drR1EntryMode cW n u = 1 then 1 else 0
      if p.2 < pref then drLT e n else drL' e n) := rfl

/-- Metadata encoding for Round 1 query `p.2` (`qHard`, `q4`, `q5`, `qEval`). -/
@[expose] def drR1QMeta (p : QueryCtx × ℕ) : List Bool :=
  let n := p.1.1.1
  let u := p.1.1.2
  let idx := p.2
  let pref := if drR1EntryMode cW n u = 1 then 1 else 0
  if idx < pref then encDerandMeta (8, 0, 0)
  else
    let wMax := drWMax e n
    let m := drM e n
    let r := (idx - pref) % drStride1 e n
    if r < wMax + 1 then encDerandMeta (5, r, 0)
    else if r < 2 * (wMax + 1) then encDerandMeta (6, r - (wMax + 1), 0)
    else if r < 2 * (wMax + 1) + (m + 2) then
      encDerandMeta (7, r - 2 * (wMax + 1), 0)
    else encDerandMeta (5, 0, 0)

theorem drR1QMeta_eq (p : QueryCtx × ℕ) :
    drR1QMeta e cW p =
      (let n := p.1.1.1
      let u := p.1.1.2; let idx := p.2
      let pref := if drR1EntryMode cW n u = 1 then 1 else 0
      if idx < pref then encDerandMeta (8, 0, 0)
      else
        let wMax := drWMax e n; let m := drM e n
        let r := (idx - pref) % drStride1 e n
        if r < wMax + 1 then encDerandMeta (5, r, 0)
        else if r < 2 * (wMax + 1) then encDerandMeta (6, r - (wMax + 1), 0)
        else if r < 2 * (wMax + 1) + (m + 2) then
          encDerandMeta (7, r - 2 * (wMax + 1), 0)
        else encDerandMeta (5, 0, 0)) := rfl

/-- Round 1 `initStep` state output: `[md, kComp, ans, 0, 0, 0, 0, 0]`. -/
@[expose] def drR1InitOut (p : StateCtx × List Bool) : List Bool :=
  let n := p.1.1.1.1
  let u := p.1.1.1.2
  drPack8 (drWBits cW n) (drR1EntryMode cW n u) (drR1EntryKComp pN cW n u)
    (drR1EntryAns cW n u) 0 0 0 0 0

/-- Round 1 `ansStep` header slice offset (`base + i * L'`). -/
@[expose] def drR1HdrOff (ctx : StateCtx) : ℕ :=
  let n := ctx.1.1.1
  let u := ctx.1.1.2
  let idx := ctx.1.2.1
  let w := drWBits cW n
  let md := getReg w u 0
  let kComp := getReg w u 1
  let pref := if md = 1 then 1 else 0
  let s := (idx - pref) / drStride1 e n
  let i := kComp - 1 - s
  drBaseOff e pN pCat n + i * drL' e n

theorem drR1HdrOff_eq (ctx : StateCtx) :
    drR1HdrOff e pN pCat cW ctx =
      (let n := ctx.1.1.1
      let u := ctx.1.1.2; let idx := ctx.1.2.1
      let w := drWBits cW n; let md := getReg w u 0
      let kComp := getReg w u 1; let pref := if md = 1 then 1 else 0
      let s := (idx - pref) / drStride1 e n; let i := kComp - 1 - s
      drBaseOff e pN pCat n + i * drL' e n) := rfl

/-- Round 1 `ansStep` header slice length (`1 + drHLen e n`). -/
@[expose] def drR1HdrLen (ctx : StateCtx) : ℕ :=
  1 + drHLen e ctx.1.1.1

theorem drR1HdrLen_eq (ctx : StateCtx) :
    drR1HdrLen e ctx =
      (1 + drHLen e ctx.1.1.1) := rfl

/-- Round 1 `ansStep` pure state update on `StateCtx × List Bool`. -/
@[expose] def drR1StateCore (p : StateCtx × List Bool) : List Bool :=
  let n := p.1.1.1.1
  let u := p.1.1.1.2
  let idx := p.1.1.2.1
  let bit := p.1.1.2.2
  let sl := p.2
  let w := drWBits cW n
  let wMax := drWMax e n
  let m := drM e n
  let s1 := drStride1 e n
  let md := getReg w u 0
  let kComp := getReg w u 1
  let ans := getReg w u 2
  let isA := getReg w u 3
  let r4 := getReg w u 4
  let r5 := getReg w u 5
  let hdrJ := getReg w u 6
  let pref := if md = 1 then 1 else 0
  if idx < pref then
    drPack8 w md kComp (if bit then 1 else 0) 0 0 0 0 0
  else
    let r := (idx - pref) % s1
    if r = 0 then
      let isA' := if sl.getD 0 false then 1 else 0
      let j' := decFixed (sl.drop 1)
      let w0P := if isA' = 1 ∧ bit = true then 1 else 0
      drPack8 w md kComp ans isA' w0P 0 j' 0
    else if r < wMax + 1 then
      if isA = 1 ∧ r4 = 0 ∧ bit = true then
        drPack8 w md kComp ans 1 (r + 1) r5 hdrJ 0
      else drPack8 w md kComp ans isA r4 r5 hdrJ 0
    else if r < 2 * (wMax + 1) then
      if isA = 1 ∧ r5 = 0 ∧ bit = true then
        drPack8 w md kComp ans 1 r4 ((r - (wMax + 1)) + 1) hdrJ 0
      else drPack8 w md kComp ans isA r4 r5 hdrJ 0
    else if r < 2 * (wMax + 1) + (m + 2) then
      let k := r - 2 * (wMax + 1)
      if isA = 0 ∧ k = m then
        drPack8 w md kComp ans 0 (if bit then 1 else 0) r5 hdrJ 0
      else if isA = 0 ∧ k = m + 1 then
        drPack8 w md kComp ans 0 r4 (if bit then 1 else 0) hdrJ 0
      else drPack8 w md kComp ans isA r4 r5 hdrJ 0
    else if r = s1 - 2 then
      drPack8 w md kComp ans isA r4 r5 hdrJ 0
    else drPack8 w md kComp ans 0 0 0 0 0

theorem drR1StateCore_eq (p : StateCtx × List Bool) :
    drR1StateCore e cW p =
      (let n := p.1.1.1.1
      let u := p.1.1.1.2; let idx := p.1.1.2.1
      let bit := p.1.1.2.2; let sl := p.2
      let w := drWBits cW n; let wMax := drWMax e n
      let m := drM e n; let s1 := drStride1 e n
      let md := getReg w u 0; let kComp := getReg w u 1
      let ans := getReg w u 2; let isA := getReg w u 3
      let r4 := getReg w u 4; let r5 := getReg w u 5
      let hdrJ := getReg w u 6; let pref := if md = 1 then 1 else 0
      if idx < pref then
        drPack8 w md kComp (if bit then 1 else 0) 0 0 0 0 0
      else
        let r := (idx - pref) % s1
        if r = 0 then
          let isA' := if sl.getD 0 false then 1 else 0; let j' := decFixed (sl.drop 1)
          let w0P := if isA' = 1 ∧ bit = true then 1 else 0
          drPack8 w md kComp ans isA' w0P 0 j' 0
        else if r < wMax + 1 then
          if isA = 1 ∧ r4 = 0 ∧ bit = true then
            drPack8 w md kComp ans 1 (r + 1) r5 hdrJ 0
          else drPack8 w md kComp ans isA r4 r5 hdrJ 0
        else if r < 2 * (wMax + 1) then
          if isA = 1 ∧ r5 = 0 ∧ bit = true then
            drPack8 w md kComp ans 1 r4 ((r - (wMax + 1)) + 1) hdrJ 0
          else drPack8 w md kComp ans isA r4 r5 hdrJ 0
        else if r < 2 * (wMax + 1) + (m + 2) then
          let k := r - 2 * (wMax + 1)
          if isA = 0 ∧ k = m then
            drPack8 w md kComp ans 0 (if bit then 1 else 0) r5 hdrJ 0
          else if isA = 0 ∧ k = m + 1 then
            drPack8 w md kComp ans 0 r4 (if bit then 1 else 0) hdrJ 0
          else drPack8 w md kComp ans isA r4 r5 hdrJ 0
        else if r = s1 - 2 then
          drPack8 w md kComp ans isA r4 r5 hdrJ 0
        else drPack8 w md kComp ans 0 0 0 0 0) := rfl

/-- Round 1 `ansStep` tape command on `AuxCtx`. -/
@[expose] def drR1Cmd (c : AuxCtx) : List Bool :=
  let n := c.1.1
  let u := c.1.2
  let idx := c.2.1
  let bit := c.2.2
  let w := drWBits cW n
  let md := getReg w u 0
  let kComp := getReg w u 1
  let isA := getReg w u 3
  let r4 := getReg w u 4
  let r5 := getReg w u 5
  let hdrJ := getReg w u 6
  let pref := if md = 1 then 1 else 0
  if idx < pref then encBlockCmd .nop
  else
    let m := drM e n
    let hLen := drHLen e n
    let B := drBW e n
    let LT := drLT e n
    let LW := drLW e n
    let L := drL e n
    let L' := drL' e n
    let wMax := drWMax e n
    let s1 := drStride1 e n
    let N := pN.eval n
    let base := drBaseOff e pN pCat n
    let rel := idx - pref
    let s := rel / s1
    let r := rel % s1
    let i := kComp - 1 - s
    let prefOff := base + i * L'
    let suf := (N - 1 - i) * L
    if 2 * (wMax + 1) ≤ r ∧ r < 2 * (wMax + 1) + m ∧ isA = 0 then
      let k := r - 2 * (wMax + 1)
      encBlockCmd (.delWindow (prefOff + 1 + k) 0 [bit])
    else if r = s1 - 2 then
      if isA = 1 then
        encBlockCmd (restoreSliceCmd1 prefOff ((L - B) + suf) (1 + hLen))
      else
        encBlockCmd (restoreSliceCmd1 prefOff ((L - 2) + suf) 1)
    else if r = s1 - 1 then
      if isA = 1 then
        encBlockCmd (restoreSliceCmd2 prefOff (LT + hdrJ * B)
          ((LW - (hdrJ + 1) * B) + suf) (encFixed B (r5 - r4)))
      else
        encBlockCmd (restoreSliceCmd2 prefOff m ((L - (m + 2)) + suf)
          [decide (r4 = 1), decide (r5 = 1)])
    else encBlockCmd .nop

theorem drR1Cmd_eq (c : AuxCtx) :
    drR1Cmd e pN pCat cW c =
      (let n := c.1.1
      let u := c.1.2; let idx := c.2.1
      let bit := c.2.2; let w := drWBits cW n
      let md := getReg w u 0; let kComp := getReg w u 1
      let isA := getReg w u 3; let r4 := getReg w u 4
      let r5 := getReg w u 5; let hdrJ := getReg w u 6
      let pref := if md = 1 then 1 else 0
      if idx < pref then encBlockCmd .nop
      else
        let m := drM e n; let hLen := drHLen e n
        let B := drBW e n; let LT := drLT e n
        let LW := drLW e n; let L := drL e n
        let L' := drL' e n; let wMax := drWMax e n
        let s1 := drStride1 e n; let N := pN.eval n
        let base := drBaseOff e pN pCat n; let rel := idx - pref
        let s := rel / s1; let r := rel % s1
        let i := kComp - 1 - s; let prefOff := base + i * L'
        let suf := (N - 1 - i) * L
        if 2 * (wMax + 1) ≤ r ∧ r < 2 * (wMax + 1) + m ∧ isA = 0 then
          let k := r - 2 * (wMax + 1)
          encBlockCmd (.delWindow (prefOff + 1 + k) 0 [bit])
        else if r = s1 - 2 then
          if isA = 1 then
            encBlockCmd (restoreSliceCmd1 prefOff ((L - B) + suf) (1 + hLen))
          else
            encBlockCmd (restoreSliceCmd1 prefOff ((L - 2) + suf) 1)
        else if r = s1 - 1 then
          if isA = 1 then
            encBlockCmd (restoreSliceCmd2 prefOff (LT + hdrJ * B)
              ((LW - (hdrJ + 1) * B) + suf) (encFixed B (r5 - r4)))
          else
            encBlockCmd (restoreSliceCmd2 prefOff m ((L - (m + 2)) + suf)
              [decide (r4 = 1), decide (r5 = 1)])
        else encBlockCmd .nop) := rfl

private theorem budget_drR1Entry {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {n : α → ℕ} {u : α → List Bool}
    (hn : ComputableInSpace n encIn encNat Bs) (hu : ComputableInSpace u encIn encBits Bs) :
    ComputableInSpace (fun a => drR1EntryMode cW (n a) (u a)) encIn encNat Bs ∧
    ComputableInSpace (fun a => drR1EntryKComp pN cW (n a) (u a)) encIn encNat Bs ∧
    ComputableInSpace (fun a => drR1EntryAns cW (n a) (u a)) encIn encNat Bs := by
  have hw := budget_drWBits cW hn
  have hle1 := budget_natLt (budget_bitsLength hu) (budget_const 2)
  have hmd : ComputableInSpace (fun a => drR1EntryMode cW (n a) (u a)) encIn encNat Bs :=
    (budget_ite hle1 (budget_const 0) (budget_getReg 0 hw hu)).of_enc_eq fun a => by
      unfold drR1EntryMode; congr 1
      by_cases h : (u a).length ≤ 1 <;>
        simp [h, show ((u a).length < 2) ↔ (u a).length ≤ 1 by omega]
  have hk : ComputableInSpace (fun a => drR1EntryKComp pN cW (n a) (u a)) encIn encNat Bs :=
    (budget_ite (budget_natEq hmd (budget_const 0)) (budget_polyEval pN hn)
      (budget_ite (budget_natEq hmd (budget_const 1)) (budget_getReg 1 hw hu)
        (budget_const 0))).of_enc_eq fun a => by
          unfold drR1EntryKComp; simp only [decide_eq_true_eq]
  have hu0 : ComputableInSpace (fun a => (u a).getD 0 false) encIn encBool Bs :=
    budget_bitsGetD false hu (budget_const 0)
  have hans : ComputableInSpace (fun a => drR1EntryAns cW (n a) (u a)) encIn encNat Bs :=
    (budget_ite hle1 (budget_ite (encB := encNat) hu0 (budget_const 1) (budget_const 0))
      (budget_getReg 2 hw hu)).of_enc_eq fun a => by
        unfold drR1EntryAns; congr 1
        by_cases h : (u a).length ≤ 1 <;>
          simp [h, show ((u a).length < 2) ↔ (u a).length ≤ 1 by omega]
  exact ⟨hmd, hk, hans⟩

theorem drR1_qGen_inLogSpace :
    ComputableInLogSpace
      (sliceQueryList (16 * cW) (drR1QCount e pN cW) (drR1QMeta e cW)
        (drR1QOff e pN pCat cW) (drR1QLen e cW))
      (encPair (encPair encBits encBits) encBits) (encList encBits) := by
  have hqC : ComputableInSpace (drR1QCount e pN cW) encQueryCtx encNat
      fun c => (encQueryCtx c).length := by
    have hc := budget_id (enc := encQueryCtx) (.refl _)
    have hn : ComputableInSpace (fun c : QueryCtx => c.1.1) encQueryCtx encNat
        fun c => (encQueryCtx c).length := fst' (fst' hc)
    have hu : ComputableInSpace (fun c : QueryCtx => c.1.2) encQueryCtx encBits
        fun c => (encQueryCtx c).length := snd' (fst' hc)
    have hlog := drLog_of_size drSize_queryCtx_le
    obtain ⟨hmd, hk, _⟩ := budget_drR1Entry pN cW hn hu
    have hpref := budget_ite (encB := encNat) (budget_natEq hmd (budget_const 1))
      (budget_const 1) (budget_const 0)
    exact (budget_natAdd hpref
        (budget_natMul hk (budget_drStride1 e hn hlog))).of_enc_eq fun c => by
      unfold drR1QCount; simp only [decide_eq_true_eq]
  let encQI := encPair encQueryCtx encNat
  have hctx := fst encQueryCtx encNat
  have hn : ComputableInSpace (fun p : QueryCtx × ℕ => p.1.1.1) encQI encNat
      fun p => (encQI p).length := fst' (fst' hctx)
  have hu : ComputableInSpace (fun p : QueryCtx × ℕ => p.1.1.2) encQI encBits
      fun p => (encQI p).length := snd' (fst' hctx)
  have hidx := snd encQueryCtx encNat
  have hlog := drLog_of_size drSize_queryCtxIdx_le
  obtain ⟨hmd, hk, _⟩ := budget_drR1Entry pN cW hn hu
  have hpref := budget_ite (encB := encNat) (budget_natEq hmd (budget_const 1))
    (budget_const 1) (budget_const 0)
  have hs1 := budget_drStride1 e hn hlog
  have hrel := budget_natSub hidx hpref
  have hs := budget_natDiv hrel hs1
  have hr := budget_natMod hrel hs1
  have hi := budget_natSub (budget_natSub hk (budget_const 1)) hs
  have hbase := budget_drBaseOff e pN pCat hn hlog
  have hL' := budget_drL' e hn hlog
  have hOff : ComputableInSpace (drR1QOff e pN pCat cW) encQI encNat
      fun p => (encQI p).length :=
    (budget_ite (budget_natLt hidx hpref)
      (budget_natAdd hbase (budget_natMul hk hL'))
      (budget_natAdd hbase (budget_natMul hi hL'))).of_enc_eq fun p => by
        unfold drR1QOff; simp only [decide_eq_true_eq]
  have hLen : ComputableInSpace (drR1QLen e cW) encQI encNat fun p => (encQI p).length :=
    (budget_ite (budget_natLt hidx hpref) (budget_drLT e hn hlog) hL').of_enc_eq fun p => by
      unfold drR1QLen; simp only [decide_eq_true_eq]
  have hMeta : ComputableInSpace (drR1QMeta e cW) encQI encBits fun p => (encQI p).length := by
    have hw1 := budget_natSucc (budget_drWMax e hn hlog)
    have h2w1 := budget_natMul (budget_const 2) hw1
    have hm := budget_drM e hn hlog
    have hlimB := budget_natAdd h2w1 (budget_natAdd hm (budget_const 2))
    have hrest := budget_ite (budget_natLt hr hw1)
      (budget_encDerandMeta (budget_const 5) hr (budget_const 0))
      (budget_ite (budget_natLt hr h2w1)
        (budget_encDerandMeta (budget_const 6) (budget_natSub hr hw1) (budget_const 0))
        (budget_ite (budget_natLt hr hlimB)
          (budget_encDerandMeta (budget_const 7) (budget_natSub hr h2w1) (budget_const 0))
          (budget_encDerandMeta (budget_const 5) (budget_const 0) (budget_const 0))))
    exact (budget_ite (budget_natLt hidx hpref)
      (budget_encDerandMeta (budget_const 8) (budget_const 0) (budget_const 0))
      hrest).of_enc_eq fun p => by unfold drR1QMeta; simp only [decide_eq_true_eq]
  exact computableInLogSpace_sliceQueryList (16 * cW) hqC hMeta hOff hLen

theorem drR1_initState_inLogSpace :
    ComputableInLogSpace
      (ctxReadSlice (16 * cW) (4 * cW) 0 (fun _ => 0) (fun _ => 0) (drR1InitOut pN cW))
      encStateIn encBits := by
  have hs : ComputableInSpace (fun _ : StateCtx => 0) encStateCtx encNat
      fun c => (encStateCtx c).length := budget_const 0
  let encP := encPair encStateCtx encBits
  obtain ⟨hn, hu, _, _⟩ := drStatePair_proj
  obtain ⟨hmd, hk, hans⟩ := budget_drR1Entry pN cW hn hu
  have hout := budget_drPack8 (budget_drWBits cW hn) (drWBits_bound_of_size cW drSize_statePair_le)
    hmd hk hans (budget_const 0) (budget_const 0) (budget_const 0) (budget_const 0) (budget_const 0)
  exact computableInLogSpace_ctxReadSlice (16 * cW) (4 * cW) 0 hs hs hout

theorem drR1_ansState_inLogSpace :
    ComputableInLogSpace
      (ctxReadSlice (16 * cW) (4 * cW) (drHdrCap e) (drR1HdrOff e pN pCat cW) (drR1HdrLen e)
        (drR1StateCore e cW))
      encStateIn encBits := by
  have hc := budget_id (enc := encStateCtx) (.refl _)
  have hnC : ComputableInSpace (fun c : StateCtx => c.1.1.1) encStateCtx encNat
      fun c => (encStateCtx c).length := fst' (fst' (fst' hc))
  have huC : ComputableInSpace (fun c : StateCtx => c.1.1.2) encStateCtx encBits
      fun c => (encStateCtx c).length := snd' (fst' (fst' hc))
  have hidxC : ComputableInSpace (fun c : StateCtx => c.1.2.1) encStateCtx encNat
      fun c => (encStateCtx c).length := fst' (snd' (fst' hc))
  have hlogC := drLog_of_size drSize_stateCtx_le
  have hwC := budget_drWBits cW hnC
  have hmdC := budget_getReg 0 hwC huC
  have hkC := budget_getReg 1 hwC huC
  have hprefC := budget_ite (encB := encNat) (budget_natEq hmdC (budget_const 1))
    (budget_const 1) (budget_const 0)
  have hsC := budget_natDiv (budget_natSub hidxC hprefC) (budget_drStride1 e hnC hlogC)
  have hiC := budget_natSub (budget_natSub hkC (budget_const 1)) hsC
  have hOff : ComputableInSpace (drR1HdrOff e pN pCat cW) encStateCtx encNat
      fun c => (encStateCtx c).length :=
    (budget_natAdd (budget_drBaseOff e pN pCat hnC hlogC)
      (budget_natMul hiC (budget_drL' e hnC hlogC))).of_enc_eq fun c => by
        unfold drR1HdrOff; simp only [decide_eq_true_eq]
  have hLen : ComputableInSpace (drR1HdrLen e) encStateCtx encNat
      fun c => (encStateCtx c).length :=
    budget_natAdd (budget_const 1) (budget_drHLen e hnC hlogC)
  let encP := encPair encStateCtx encBits
  obtain ⟨hn, hu, hidx, hbit⟩ := drStatePair_proj
  have hsl : ComputableInSpace (fun p : StateCtx × List Bool => p.2) encP encBits
      fun p => (encP p).length := snd encStateCtx encBits
  have hlog := drLog_of_size drSize_statePair_le
  have hw := budget_drWBits cW hn
  have hwB := drWBits_bound_of_size cW drSize_statePair_le
  have hw1 := budget_natSucc (budget_drWMax e hn hlog)
  have h2w1 := budget_natMul (budget_const 2) hw1
  have hm := budget_drM e hn hlog
  have hlimB := budget_natAdd h2w1 (budget_natAdd hm (budget_const 2))
  have hs1 := budget_drStride1 e hn hlog
  have hmd := budget_getReg 0 hw hu
  have hk := budget_getReg 1 hw hu
  have hans := budget_getReg 2 hw hu
  have hisA := budget_getReg 3 hw hu
  have hr4 := budget_getReg 4 hw hu
  have hr5 := budget_getReg 5 hw hu
  have hhdrJ := budget_getReg 6 hw hu
  have hpref := budget_ite (encB := encNat) (budget_natEq hmd (budget_const 1))
    (budget_const 1) (budget_const 0)
  have hr := budget_natMod (budget_natSub hidx hpref) hs1
  have hbitN : ComputableInSpace
      (fun p : StateCtx × List Bool => if p.1.1.2.2 = true then 1 else 0)
      encP encNat (fun p => (encP p).length) := budget_ite hbit (budget_const 1) (budget_const 0)
  have hkeep := budget_drPack8 hw hwB hmd hk hans hisA hr4 hr5 hhdrJ (budget_const 0)
  have hhard := budget_drPack8 hw hwB hmd hk hbitN (budget_const 0) (budget_const 0)
    (budget_const 0) (budget_const 0) (budget_const 0)
  have hisA' := budget_ite (encB := encNat) (budget_bitsGetD false hsl (budget_const 0))
    (budget_const 1) (budget_const 0)
  have hj' := budget_decFixed (budget_bitsDrop hsl (budget_const 1))
  have hw0P := budget_ite (encB := encNat)
    (budget_drBoolAnd (budget_natEq hisA' (budget_const 1)) hbit)
    (budget_const 1) (budget_const 0)
  have hr0Br := budget_drPack8 hw hwB hmd hk hans hisA' hw0P (budget_const 0) hj' (budget_const 0)
  have hr1Br := budget_ite
    (budget_drBoolAnd (budget_drBoolAnd (budget_natEq hisA (budget_const 1))
      (budget_natEq hr4 (budget_const 0))) hbit)
    (budget_drPack8 hw hwB hmd hk hans (budget_const 1) (budget_natSucc hr) hr5 hhdrJ
      (budget_const 0))
    hkeep
  have hr2Br := budget_ite
    (budget_drBoolAnd (budget_drBoolAnd (budget_natEq hisA (budget_const 1))
      (budget_natEq hr5 (budget_const 0))) hbit)
    (budget_drPack8 hw hwB hmd hk hans (budget_const 1) hr4
      (budget_natSucc (budget_natSub hr hw1)) hhdrJ (budget_const 0))
    hkeep
  have hkEv := budget_natSub hr h2w1
  have hr3Br := budget_ite
    (budget_drBoolAnd (budget_natEq hisA (budget_const 0)) (budget_natEq hkEv hm))
    (budget_drPack8 hw hwB hmd hk hans (budget_const 0) hbitN hr5 hhdrJ (budget_const 0))
    (budget_ite
      (budget_drBoolAnd (budget_natEq hisA (budget_const 0))
        (budget_natEq hkEv (budget_natSucc hm)))
      (budget_drPack8 hw hwB hmd hk hans (budget_const 0) hr4 hbitN hhdrJ (budget_const 0))
      hkeep)
  have hreset := budget_drPack8 hw hwB hmd hk hans (budget_const 0) (budget_const 0)
    (budget_const 0) (budget_const 0) (budget_const 0)
  have hrest := budget_ite (budget_natEq hr (budget_const 0)) hr0Br
    (budget_ite (budget_natLt hr hw1) hr1Br
    (budget_ite (budget_natLt hr h2w1) hr2Br
    (budget_ite (budget_natLt hr hlimB) hr3Br
    (budget_ite (budget_natEq hr (budget_natSub hs1 (budget_const 2))) hkeep hreset))))
  have hout : ComputableInSpace (drR1StateCore e cW) encP encBits fun p => (encP p).length :=
    (budget_ite (budget_natLt hidx hpref) hhard hrest).of_enc_eq fun p => by
      unfold drR1StateCore
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  exact computableInLogSpace_ctxReadSlice (16 * cW) (4 * cW) (drHdrCap e) hOff hLen hout

theorem drR1_ansTape_oneWay :
    OneWayInPlaceFLWithAux (fun p => oneWayBlockOpFn (auxReadFn (16 * cW) (4 * cW)
      (drR1Cmd e pN pCat cW) p.1, p.2)) := by
  refine oneWayBlockOp_of_auxFn (16 * cW) (4 * cW) ?_
  have hc := budget_id (enc := encAuxCtx) (.refl _)
  have hn : ComputableInSpace (fun c : AuxCtx => c.1.1) encAuxCtx encNat
      fun c => (encAuxCtx c).length := fst' (fst' hc)
  have hu : ComputableInSpace (fun c : AuxCtx => c.1.2) encAuxCtx encBits
      fun c => (encAuxCtx c).length := snd' (fst' hc)
  have hidx : ComputableInSpace (fun c : AuxCtx => c.2.1) encAuxCtx encNat
      fun c => (encAuxCtx c).length := fst' (snd' hc)
  have hbit : ComputableInSpace (fun c : AuxCtx => c.2.2) encAuxCtx encBool
      fun c => (encAuxCtx c).length := snd' (snd' hc)
  have hlog := drLog_of_size drSize_auxCtx_le
  have hw := budget_drWBits cW hn
  have hm := budget_drM e hn hlog
  have hhLen := budget_drHLen e hn hlog
  have h1h := budget_natAdd (budget_const 1) hhLen
  have h1hB : (fun c : AuxCtx => 1 + drHLen e c.1.1) ≼ fun c => (encAuxCtx c).length :=
    ⟨drHdrCap e, fun c => by
      have h1 := one_add_drHLen_le_cap e c.1.1
      have h2 := drSize_auxCtx_le c
      nlinarith⟩
  have hB := budget_drBW e hn hlog
  have hBB := drBW_bound_of_size e drSize_auxCtx_le
  have hLT := budget_drLT e hn hlog
  have hLW := budget_drLW e hn hlog
  have hL := budget_drL e hn hlog
  have hL' := budget_drL' e hn hlog
  have hw1 := budget_natSucc (budget_drWMax e hn hlog)
  have h2w1 := budget_natMul (budget_const 2) hw1
  have hs1 := budget_drStride1 e hn hlog
  have hN := budget_polyEval pN hn
  have hbase := budget_drBaseOff e pN pCat hn hlog
  have hmd := budget_getReg 0 hw hu
  have hk := budget_getReg 1 hw hu
  have hisA := budget_getReg 3 hw hu
  have hr4 := budget_getReg 4 hw hu
  have hr5 := budget_getReg 5 hw hu
  have hhdrJ := budget_getReg 6 hw hu
  have hpref := budget_ite (encB := encNat) (budget_natEq hmd (budget_const 1))
    (budget_const 1) (budget_const 0)
  have hrel := budget_natSub hidx hpref
  have hs := budget_natDiv hrel hs1
  have hr := budget_natMod hrel hs1
  have hi := budget_natSub (budget_natSub hk (budget_const 1)) hs
  have hprefOff := budget_natAdd hbase (budget_natMul hi hL')
  have hsuf := budget_natMul (budget_natSub (budget_natSub hN (budget_const 1)) hi) hL
  have hwrCond := budget_drBoolAnd
    (budget_drBoolAnd (budget_drNatLe h2w1 hr) (budget_natLt hr (budget_natAdd h2w1 hm)))
    (budget_natEq hisA (budget_const 0))
  have hwr := budget_encBlockCmd_delWindow
    (budget_natAdd (budget_natAdd hprefOff (budget_const 1)) (budget_natSub hr h2w1))
    (budget_const 0) (budget_bitsCons hbit (budget_const []))
  have hA1 := budget_encBlockCmd_delWindow hprefOff
    (budget_natAdd (budget_natSub hL hB) hsuf) (budget_bitsReplicateFalse h1h h1hB)
  have hB1 := budget_encBlockCmd_delWindow hprefOff
    (budget_natAdd (budget_natSub hL (budget_const 2)) hsuf) (budget_const [false])
  have hA2 := budget_encBlockCmd_insWindow
    (budget_natAdd hprefOff (budget_natAdd hLT (budget_natMul hhdrJ hB)))
    (budget_natAdd (budget_natSub hLW (budget_natMul (budget_natSucc hhdrJ) hB)) hsuf)
    (budget_encFixed hB (budget_natSub hr5 hr4) hBB)
  have hB2 := budget_encBlockCmd_insWindow
    (budget_natAdd hprefOff hm)
    (budget_natAdd (budget_natSub hL (budget_natAdd hm (budget_const 2))) hsuf)
    (budget_bitsCons (budget_natEq hr4 (budget_const 1))
      (budget_bitsCons (budget_natEq hr5 (budget_const 1)) (budget_const [])))
  have hbr1 := budget_ite (budget_natEq hisA (budget_const 1)) hA1 hB1
  have hbr2 := budget_ite (budget_natEq hisA (budget_const 1)) hA2 hB2
  exact (budget_ite (budget_natLt hidx hpref) (budget_const [false])
    (budget_ite hwrCond hwr
      (budget_ite (budget_natEq hr (budget_natSub hs1 (budget_const 2))) hbr1
        (budget_ite (budget_natEq hr (budget_natSub hs1 (budget_const 1))) hbr2
          (budget_const [false]))))).of_enc_eq fun c => by
      unfold drR1Cmd; simp only [restoreSliceCmd1_eq, restoreSliceCmd2_eq, encBlockCmd_nop,
        encBlockCmd_delWindow, encBlockCmd_insWindow]
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc, List.replicate]

/-- Complete Round 1 `NonAdaptiveRound` for catalytic derandomization. -/
@[simps -isSimp, expose] def derandRound1 : NonAdaptiveRound where
  qGen := sliceQueryList (16 * cW) (drR1QCount e pN cW) (drR1QMeta e cW)
    (drR1QOff e pN pCat cW) (drR1QLen e cW)
  qGen_inLogSpace := drR1_qGen_inLogSpace e pN pCat cW
  initStep :=
    { tapeFn := fun p => p.2
      tape_oneWay := oneWayInPlaceFLWithAux_id
      stateFn := ctxReadSlice (16 * cW) (4 * cW) 0 (fun _ => 0) (fun _ => 0) (drR1InitOut pN cW)
      state_inLogSpace := drR1_initState_inLogSpace pN cW }
  ansStep :=
    { tapeFn := fun p => oneWayBlockOpFn (auxReadFn (16 * cW) (4 * cW)
        (drR1Cmd e pN pCat cW) p.1, p.2)
      tape_oneWay := drR1_ansTape_oneWay e pN pCat cW
      stateFn := ctxReadSlice (16 * cW) (4 * cW) (drHdrCap e) (drR1HdrOff e pN pCat cW)
        (drR1HdrLen e) (drR1StateCore e cW)
      state_inLogSpace := drR1_ansState_inLogSpace e pN pCat cW }

end DerandRound1

/-! ### 4. Stage 2 Logspace Final Decision Extractor (`derandStage2Out`) -/

section DerandStage2

/-- Stage 2 output function extracting register 2 (`ans`) of `u` as a 1-bit `encBool`. -/
@[expose] def derandStage2Out (cW : ℕ) (p : List Bool × List Bool) : List Bool :=
  let n := p.1.length
  let uCap := p.2.take (16 * cW * (Nat.size n + 1))
  [decide (getReg (drWBits cW n) uCap 2 = 1)]

theorem derandStage2Out_eq (cW : ℕ) (p : List Bool × List Bool) :
    derandStage2Out cW p =
      (let n := p.1.length
      let uCap := p.2.take (16 * cW * (Nat.size n + 1))
      [decide (getReg (drWBits cW n) uCap 2 = 1)]) := rfl

theorem derandStage2Out_inLogSpace (cW : ℕ) :
    ComputableInLogSpace (derandStage2Out cW) (encPair encBits encBits) encBits := by
  have hs : ComputableInSpace (fun _ : StateCtx => 0) encStateCtx encNat
      fun c => (encStateCtx c).length := budget_const 0
  let encP := encPair encStateCtx encBits
  obtain ⟨hn, hu, _, _⟩ := drStatePair_proj
  have hout := budget_bitsCons
    (budget_natEq (budget_getReg 2 (budget_drWBits cW hn) hu) (budget_const 1)) (budget_const [])
  have hctx := computableInLogSpace_ctxReadSlice (16 * cW) (4 * cW) 0 hs hs hout
  have hwrap : ComputableInLogSpace
      (fun p : List Bool × List Bool => ((p, (0, false)), ([] : List Bool)))
      (encPair encBits encBits) encStateIn :=
    ComputableInLogSpace.pair
      (ComputableInLogSpace.pair (ComputableInLogSpace.id (encIn := encPair encBits encBits))
        (ComputableInLogSpace.const (0, false)))
      (ComputableInLogSpace.const [])
  exact (hctx.comp hwrap).congr_fun fun p => by
    simp [derandStage2Out, ctxReadSlice_eq]

end DerandStage2

end Papers.arxiv_2512_09374
