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

public import Papers.arxiv_2512_09374.CatalyticHashCompressParams
import Mathlib.Tactic.Linarith

/-!
# Hash-Compression Implicit-Query Machine Definition and `ComputableInSpace` Proofs

Defines the `CatalyticImplicitOracleMachine` (`hashCompMachine c ℓFn ΔFn`) implementing `Alg. 1–3`
(`log2.tex:83-219`) with a 1-step read-only query-bit reader `hcQMachine`, and proves
`ComputableInSpace` for all 8 machine callbacks (`hashCompMachine_parts_inSpace`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

/-! ### 1. State Space and `hashCompMachine` Definition -/

section HashCompMachineDef

/-- Cached input-length parameters `(n, b, s, Δ, q, t)` computed once in Phase 0. -/
abbrev HCParams := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Working scalar registers `(phase, k, mGood, bit, val, pow2, cand, cnt)`. -/
abbrev HCRegs := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Outer state of `hashCompMachine`: `(params, regs, mask, ansBit, useFree)` where `mask` stores
`0` (`none`), `1` (`some false` = bad), `2` (`some true` = good). -/
abbrev HCState := HCParams × HCRegs × List ℕ × Bool × Bool

/-- 1-step read-only query-reader state `(done, outBit, nextOp)`. -/
abbrev HCQState := Bool × Option Bool × Option CatOp

/-- Canonical binary encoding of `HCParams`. -/
@[expose] def encHCParams : HCParams ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))))

/-- Canonical binary encoding of `HCRegs`. -/
@[expose] def encHCRegs : HCRegs ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat (encPair encNat
    (encPair encNat (encPair encNat (encPair encNat encNat))))))

/-- Canonical binary encoding of `HCState`. -/
@[expose] def encHCState : HCState ↪ List Bool :=
  encPair encHCParams (encPair encHCRegs (encPair (encList encNat) (encPair encBool encBool)))

/-- Canonical binary encoding of `HCQState`. -/
@[expose] def encHCQState : HCQState ↪ List Bool :=
  encPair encBool (encPair (encOption encBool) (encOption encCatOp))

/-- Decode an encoded 3-valued `List ℕ` mask (`0 ↦ none`, `1 ↦ some false`, `2 ↦ some true`) into
`List (Option Bool)`. -/
@[expose] def decodeMask (mask : List ℕ) : List (Option Bool) :=
  mask.map fun v => if v = 1 then some false else if v = 2 then some true else none

/-- One step of the linear scan finding the `idx`-th position where `mask[j] = target`. -/
@[expose] def nthValStep (target : ℕ) (st : (List ℕ × ℕ) × (ℕ × ℕ × ℕ)) :
    (List ℕ × ℕ) × (ℕ × ℕ × ℕ) :=
  let mask := st.1.1; let idx := st.1.2
  let j := st.2.1; let seen := st.2.2.1; let ans := st.2.2.2
  if mask.getD j 0 = target then
    ((mask, idx), (j + 1, seen + 1, if seen = idx then j else ans))
  else
    ((mask, idx), (j + 1, seen, ans))

/-- Index of the `idx`-th occurrence of `target` in `mask` (or `mask.length` if absent). -/
@[expose] def nthValIdx (target : ℕ) (mask : List ℕ) (idx : ℕ) : ℕ :=
  ((nthValStep target)^[mask.length] ((mask, idx), (0, 0, mask.length))).2.2.2

/-- One step counting entries equal to `2` (good) in `mask` strictly before index `k`. -/
@[expose] def countGoodStep (st : (List ℕ × ℕ) × (ℕ × ℕ)) : (List ℕ × ℕ) × (ℕ × ℕ) :=
  let mask := st.1.1; let k := st.1.2; let j := st.2.1; let acc := st.2.2
  if j < k then
    ((mask, k), (j + 1, if mask.getD j 0 = 2 then acc + 1 else acc))
  else
    ((mask, k), (j + 1, acc))

/-- Number of good entries (`= 2`) in `mask` at indices `< k`. -/
@[expose] def countGoodBefore (mask : List ℕ) (k : ℕ) : ℕ :=
  (countGoodStep^[mask.length] ((mask, k), (0, 0))).2.2

/-- Physical catalytic bit index of free-pool bit `j` under `List ℕ` mask encoding. -/
@[expose] def hcFreeBitPos (mask : List ℕ) (b s j : ℕ) : ℕ :=
  nthValIdx 1 mask (j / s) * b + (b - s) + j % s

/-- Query metadata `(isEval, useFree, m, cand)` active in outer state `st`. -/
@[expose] def hcQueryMeta (st : HCState) : Bool × Bool × ℕ × ℕ :=
  let (_, _, _, _, q, _) := st.1
  let (phase, k, mGood, _, _, _, cand, _) := st.2.1
  let mask := st.2.2.1
  let useFree := st.2.2.2.2
  if phase = 2 then (false, false, mGood, st.2.1.2.2.2.2.1)
  else if phase = 3 then (false, false, mGood, cand)
  else if phase = 5 then (false, true, k, cand)
  else if phase = 7 then (true, useFree, q, 0)
  else (false, false, countGoodBefore mask k, cand)

/-- Initial query-reader state computing bit `pos` of `hashCompQuery` in at most 1 step. -/
@[expose] def hcQInit (p : HCState × ℕ) : HCQState :=
  let st := p.1; let pos := p.2
  let (n, b, s, Δ, _, _) := st.1
  let mask := st.2.2.1
  let (isEval, useFree, m, cand) := hcQueryMeta st
  let fhdr := frame (encHCHdr (isEval, n, Δ, b, m, cand))
  let hlen := fhdr.length
  if pos < hlen then
    (true, some (((List.tail)^[pos] fhdr).headD false), none)
  else if pos < hlen + n then
    (false, none, some (.readInput (pos - hlen)))
  else if pos < hlen + n + m * b then
    let j := pos - (hlen + n)
    let catIdx :=
      if useFree then hcFreeBitPos mask b s j
      else nthValIdx 2 mask (j / b) * b + j % b
    (false, none, some (.readCat catIdx))
  else
    (true, none, none)

/-- 1-step read-only `CatalyticOracleQueryMachine` for `hashCompMachine`. -/
@[expose] def hcQMachine : CatalyticOracleQueryMachine HCQState where
  init := (true, none, none)
  action r := r.2.2.getD .nop
  next p := (true, p.2, none)
  halted r := r.1

/-- Output step function of `hashCompMachine`. -/
@[expose] def hcStepOp (st : HCState) : Option CatOp :=
  let (_, b, s, _, q, t) := st.1
  let (phase, k, mGood, bit, _, _, _, _) := st.2.1
  let mask := st.2.2.1
  let ansBit := st.2.2.2.1
  if phase = 0 then some (.readInput st.1.1)
  else if phase = 1 then
    if k < t then
      if mGood < q then
        if bit < b then some (.readCat (k * b + bit)) else some .nop
      else some .nop
    else some .nop
  else if phase = 2 then none
  else if phase = 3 then
    if st.2.1.2.2.2.2.2.2.1 < st.2.1.2.2.2.2.1 then none else some .nop
  else if phase = 4 then
    if bit < b - s then some (.writeCat (k * b + bit) (decide (st.2.1.2.2.2.2.2.2.2 % 2 = 1)))
    else some .nop
  else if phase = 5 then
    if k < q then none else some .nop
  else if phase = 6 then
    if bit < b then
      some (.writeCat (hcFreeBitPos mask b s (k * b + bit))
        (decide (st.2.1.2.2.2.2.1 % 2 = 1)))
    else some .nop
  else if phase = 7 then none
  else if phase = 8 then some .nop
  else if phase = 9 then
    if bit < b - s then some (.readCat (k * b + bit)) else some .nop
  else if phase = 10 then none
  else if phase = 11 then
    if bit < b then
      some (.writeCat (k * b + bit) (decide (st.2.1.2.2.2.2.2.2.1 % 2 = 1)))
    else some .nop
  else if phase = 12 then some (.emitBit ansBit)
  else some .nop

/-- Outer state transition of `hashCompMachine` parameterized by `c`, `ℓFn`, `ΔFn`. -/
@[expose] def hcNext (c : ℕ) (ℓFn ΔFn : ℕ → ℕ) (p : HCState × Option Bool) : HCState :=
  let st := p.1; let rep := p.2
  let (n, b, s, _, q, t) := st.1
  let (phase, k, mGood, bit, val, pow2, cand, cnt) := st.2.1
  let mask := st.2.2.1
  let ansBit := st.2.2.2.1
  let useFree := st.2.2.2.2
  if phase = 0 then
    if rep.isSome then
      ((n + 1, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 1, 0, 0), [], false, false)
    else
      let L := Nat.log2 n + 1
      let b' := c * L
      let s' := L
      let ℓ := ℓFn n
      let d0 := ΔFn n
      let Δ' := if ℓ < d0 then ℓ else d0
      let q' := (ℓ + Δ' - 1) / Δ'
      let t' := (c + 1) * q'
      ((n, b', s', Δ', q', t'), (1, 0, 0, 0, 0, 1, 0, 0), [], false, false)
  else if phase = 1 then
    if k < t then
      if mGood < q then
        if bit < b then
          let val' := if rep.getD false then val + pow2 else val
          if bit + 1 < b then
            (st.1, (1, k, mGood, bit + 1, val', pow2 + pow2, 0, 0), mask, ansBit, useFree)
          else
            (st.1, (2, k, mGood, 0, val', 1, 0, 0), mask, ansBit, useFree)
        else
          (st.1, (2, k, mGood, 0, val, 1, 0, 0), mask, ansBit, useFree)
      else
        (st.1, (1, k + 1, mGood, 0, 0, 1, 0, 0), mask ++ [0], ansBit, useFree)
    else if mGood = q then
      (st.1, (7, 0, mGood, 0, 0, 1, 0, 0), mask, ansBit, false)
    else
      (st.1, (5, 0, mGood, 0, 0, 1, 0, 0), mask, ansBit, true)
  else if phase = 2 then
    if rep.getD false then
      (st.1, (1, k + 1, mGood + 1, 0, 0, 1, 0, 0), mask ++ [2], ansBit, useFree)
    else
      (st.1, (3, k, mGood, 0, val, 1, 0, 0), mask, ansBit, useFree)
  else if phase = 3 then
    if cand < val then
      let cnt' := if rep.getD false then cnt else cnt + 1
      (st.1, (3, k, mGood, 0, val, 1, cand + 1, cnt'), mask, ansBit, useFree)
    else
      (st.1, (4, k, mGood, 0, val, 1, 0, cnt), mask, ansBit, useFree)
  else if phase = 4 then
    if bit < b - s then
      (st.1, (4, k, mGood, bit + 1, val, 1, 0, cnt / 2), mask, ansBit, useFree)
    else
      (st.1, (1, k + 1, mGood, 0, 0, 1, 0, 0), mask ++ [1], ansBit, useFree)
  else if phase = 5 then
    if k < q then
      if rep.getD false then
        (st.1, (6, k, mGood, 0, cand, 1, 0, 0), mask, ansBit, useFree)
      else
        (st.1, (5, k, mGood, 0, 0, 1, cand + 1, 0), mask, ansBit, useFree)
    else
      (st.1, (7, 0, mGood, 0, 0, 1, 0, 0), mask, ansBit, useFree)
  else if phase = 6 then
    if bit < b then
      (st.1, (6, k, mGood, bit + 1, val / 2, 1, 0, 0), mask, ansBit, useFree)
    else
      (st.1, (5, k + 1, mGood, 0, 0, 1, 0, 0), mask, ansBit, useFree)
  else if phase = 7 then
    (st.1, (8, t, mGood, 0, 0, 1, 0, 0), mask, rep.getD false, useFree)
  else if phase = 8 then
    if 0 < k then
      let k' := k - 1
      if mask.getD k' 0 = 1 then
        (st.1, (9, k', mGood, 0, 0, 1, 0, 0), mask, ansBit, useFree)
      else
        (st.1, (8, k', mGood, 0, 0, 1, 0, 0), mask, ansBit, useFree)
    else
      (st.1, (12, 0, mGood, 0, 0, 1, 0, 0), mask, ansBit, useFree)
  else if phase = 9 then
    if bit < b - s then
      let val' := if rep.getD false then val + pow2 else val
      (st.1, (9, k, mGood, bit + 1, val', pow2 + pow2, 0, 0), mask, ansBit, useFree)
    else
      (st.1, (10, k, mGood, 0, val, 1, 0, 0), mask, ansBit, useFree)
  else if phase = 10 then
    if rep.getD false then
      (st.1, (10, k, mGood, 0, val, 1, cand + 1, cnt), mask, ansBit, useFree)
    else if cnt = val then
      (st.1, (11, k, mGood, 0, val, 1, cand, cnt), mask, ansBit, useFree)
    else
      (st.1, (10, k, mGood, 0, val, 1, cand + 1, cnt + 1), mask, ansBit, useFree)
  else if phase = 11 then
    if bit < b then
      (st.1, (11, k, mGood, bit + 1, val, 1, cand / 2, cnt), mask, ansBit, useFree)
    else
      (st.1, (8, k, mGood, 0, 0, 1, 0, 0), mask, ansBit, useFree)
  else if phase = 12 then
    (st.1, (13, 0, mGood, 0, 0, 1, 0, 0), mask, ansBit, useFree)
  else st

/-- High-level implicit-query catalytic machine implementing `Alg. 1–3` (`log2.tex:83-219`). -/
@[expose] def hashCompMachine (c : ℕ) (ℓFn ΔFn : ℕ → ℕ) :
    CatalyticImplicitOracleMachine HCState HCQState where
  init := ((0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 1, 0, 0), [], false, false)
  stepOp := hcStepOp
  next := hcNext c ℓFn ΔFn
  halted st := decide (st.2.1.1 = 13)
  qInit := hcQInit
  qMachine := hcQMachine
  qOut r := r.2.1

/-! ### 2. `ComputableInSpace` Proofs for All 8 Callbacks of `hashCompMachine` -/

open Turing.MultiTapeTM.ComputableInSpace

private theorem natSize_le_self_q (n : ℕ) : n.size ≤ n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

private theorem encList_encNat_length_ge (l : List ℕ) : l.length ≤ (encList encNat l).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [encList_cons, List.length_append, List.length_cons]
    have hfr : (frame (encNat a)).length = 2 * (encNat a).length + 1 := by simp
    omega

private theorem budget_nthValIdx {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} (target : ℕ)
    {mask : α → List ℕ} {idx : α → ℕ}
    (hmask : ComputableInSpace mask encIn (encList encNat) Bs)
    (hidx : ComputableInSpace idx encIn encNat Bs) :
    ComputableInSpace (fun x => nthValIdx target (mask x) (idx x)) encIn encNat Bs := by
  let encSt := encPair (encPair (encList encNat) encNat) (encPair encNat (encPair encNat encNat))
  have hstep : ComputableInSpace (nthValStep target) encSt encSt (fun st => (encSt st).length) := by
    have h1 := ComputableInSpace.fst (encPair (encList encNat) encNat)
      (encPair encNat (encPair encNat encNat))
    have h2 := ComputableInSpace.snd (encPair (encList encNat) encNat)
      (encPair encNat (encPair encNat encNat))
    have hm := ComputableInSpace.fst' h1
    have hi := ComputableInSpace.snd' h1
    have hj := ComputableInSpace.fst' h2
    have h22 := ComputableInSpace.snd' h2
    have hseen := ComputableInSpace.fst' h22
    have hans := ComputableInSpace.snd' h22
    have hget := budget_getD hm hj
    have heqT := budget_natEq hget (budget_const target)
    have hseenEq := budget_natEq hseen hi
    have hans' := budget_ite hseenEq hj hans
    have hbr1 := budget_prod h1 (budget_prod (budget_natSucc hj)
      (budget_prod (budget_natSucc hseen) hans'))
    have hbr2 := budget_prod h1 (budget_prod (budget_natSucc hj) (budget_prod hseen hans))
    exact (budget_ite heqT hbr1 hbr2).of_enc_eq fun st => by
      rcases st with ⟨⟨m, ix⟩, ⟨j, sn, an⟩⟩
      refine congrArg encSt ?_
      unfold nthValStep
      simp only [decide_eq_true_eq]
  have hinv : ∀ (m : List ℕ) (ix k : ℕ), k ≤ m.length →
      let r := (nthValStep target)^[k] ((m, ix), (0, 0, m.length))
      r.1 = (m, ix) ∧ r.2.1 ≤ k ∧ r.2.2.1 ≤ k ∧ r.2.2.2 ≤ m.length := by
    intro m ix k hk
    induction k with
    | zero => exact ⟨rfl, le_rfl, le_rfl, le_rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      generalize hr : (nthValStep target)^[k] ((m, ix), (0, 0, m.length)) = r at ih ⊢
      obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
      rcases r with ⟨⟨m', ix'⟩, ⟨j, sn, an⟩⟩
      dsimp only at h1 h2 h3 h4
      simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      unfold nthValStep
      dsimp only
      split_ifs <;> exact ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  have hB : (fun x => 20 * (encList encNat (mask x)).length + 8 * (encNat (idx x)).length + 40) ≼
      Bs := by
    obtain ⟨_, cM, _, hcM⟩ := hmask
    obtain ⟨_, cI, _, hcI⟩ := hidx
    exact ⟨20 * cM + 8 * cI + 40, fun x => by
      have := hcM x; have := hcI x; dsimp only; nlinarith⟩
  have hiter := budget_iterate (budget_length hmask)
    (budget_prod (budget_prod hmask hidx)
      (budget_prod (budget_const 0) (budget_prod (budget_const 0) (budget_length hmask))))
    hstep (fun x k hk => by
      have hv := hinv (mask x) (idx x) k hk
      have hml := encList_encNat_length_ge (mask x)
      have hle_ml : ∀ a ≤ (mask x).length, (encNat a).length ≤ (encList encNat (mask x)).length :=
        fun a ha => by
          rw [encNat_apply, Nat.size_eq_bits_len]
          exact (natSize_le_self_q a).trans (ha.trans hml)
      simp only [length_encPair, hv.1]
      have h1 := hle_ml _ (hv.2.1.trans hk)
      have h2 := hle_ml _ (hv.2.2.1.trans hk)
      have h3 := hle_ml _ hv.2.2.2
      omega) hB
  exact (ComputableInSpace.snd' (ComputableInSpace.snd' (ComputableInSpace.snd' hiter))).of_enc_eq
    fun _ => rfl

private theorem budget_countGoodBefore {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {mask : α → List ℕ} {k : α → ℕ}
    (hmask : ComputableInSpace mask encIn (encList encNat) Bs)
    (hk : ComputableInSpace k encIn encNat Bs) :
    ComputableInSpace (fun x => countGoodBefore (mask x) (k x)) encIn encNat Bs := by
  let encSt := encPair (encPair (encList encNat) encNat) (encPair encNat encNat)
  have hstep : ComputableInSpace countGoodStep encSt encSt (fun st => (encSt st).length) := by
    have h1 := ComputableInSpace.fst (encPair (encList encNat) encNat) (encPair encNat encNat)
    have h2 := ComputableInSpace.snd (encPair (encList encNat) encNat) (encPair encNat encNat)
    have hm := ComputableInSpace.fst' h1
    have hkv := ComputableInSpace.snd' h1
    have hj := ComputableInSpace.fst' h2
    have hacc := ComputableInSpace.snd' h2
    have hlt := budget_natLt hj hkv
    have his2 := budget_natEq (budget_getD hm hj) (budget_const 2)
    have hacc' := budget_ite his2 (budget_natSucc hacc) hacc
    exact (budget_ite hlt
      (budget_prod h1 (budget_prod (budget_natSucc hj) hacc'))
      (budget_prod h1 (budget_prod (budget_natSucc hj) hacc))).of_enc_eq fun st => by
      rcases st with ⟨⟨m, kv⟩, ⟨j, acc⟩⟩
      refine congrArg encSt ?_
      unfold countGoodStep
      simp only [decide_eq_true_eq]
  have hinv : ∀ (m : List ℕ) (kv t : ℕ),
      let r := countGoodStep^[t] ((m, kv), (0, 0))
      r.1 = (m, kv) ∧ r.2.1 ≤ t ∧ r.2.2 ≤ t := by
    intro m kv t
    induction t with
    | zero => exact ⟨rfl, le_rfl, le_rfl⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      generalize hr : countGoodStep^[t] ((m, kv), (0, 0)) = r at ih ⊢
      obtain ⟨h1, h2, h3⟩ := ih
      rcases r with ⟨⟨m', kv'⟩, ⟨j, acc⟩⟩
      dsimp only at h1 h2 h3
      simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      unfold countGoodStep
      dsimp only
      split_ifs <;> exact ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
  have hB : (fun x => 20 * (encList encNat (mask x)).length + 8 * (encNat (k x)).length + 40) ≼
      Bs := by
    obtain ⟨_, cM, _, hcM⟩ := hmask
    obtain ⟨_, cK, _, hcK⟩ := hk
    exact ⟨20 * cM + 8 * cK + 40, fun x => by
      have := hcM x; have := hcK x; dsimp only; nlinarith⟩
  have hiter := budget_iterate (budget_length hmask)
    (budget_prod (budget_prod hmask hk) (budget_prod (budget_const 0) (budget_const 0)))
    hstep (fun x t ht => by
      have hv := hinv (mask x) (k x) t
      have hml := encList_encNat_length_ge (mask x)
      have hle_ml : ∀ a ≤ (mask x).length, (encNat a).length ≤ (encList encNat (mask x)).length :=
        fun a ha => by
          rw [encNat_apply, Nat.size_eq_bits_len]
          exact (natSize_le_self_q a).trans (ha.trans hml)
      simp only [length_encPair, hv.1]
      have h1 := hle_ml _ (hv.2.1.trans ht)
      have h2 := hle_ml _ (hv.2.2.trans ht)
      omega) hB
  exact (ComputableInSpace.snd' (ComputableInSpace.snd' hiter)).of_enc_eq fun _ => rfl

private theorem budget_hcFreeBitPos {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {mask : α → List ℕ} {b s j : α → ℕ}
    (hmask : ComputableInSpace mask encIn (encList encNat) Bs)
    (hb : ComputableInSpace b encIn encNat Bs)
    (hs : ComputableInSpace s encIn encNat Bs)
    (hj : ComputableInSpace j encIn encNat Bs) :
    ComputableInSpace (fun x => hcFreeBitPos (mask x) (b x) (s x) (j x)) encIn encNat Bs :=
  budget_natAdd
    (budget_natAdd
      (budget_natMul (budget_nthValIdx 1 hmask (budget_natDiv hj hs)) hb)
      (budget_natSub hb hs))
    (budget_natMod hj hs)

private theorem budget_frame {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {Bs : α → ℕ} {f : α → β} (hf : ComputableInSpace f encIn encB Bs) :
    ComputableInSpace (fun x => frame (encB (f x))) encIn encBits Bs :=
  (budget_prod hf (budget_const (encB := encBits) [])).of_enc_eq fun x => by
    simp [encPair_apply]

private theorem budget_listTailIter {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {l : α → List Bool} {k : α → ℕ}
    (hl : ComputableInSpace l encIn encBits Bs)
    (hk : ComputableInSpace k encIn encNat Bs) :
    ComputableInSpace (fun x => (List.tail)^[k x] (l x)) encIn encBits Bs := by
  have hstep : ComputableInSpace (List.tail : List Bool → List Bool) encBits encBits
      (fun w => (encBits w).length) :=
    ComputableInSpace.of_inO (.of_linear (ListEncoding.tail (enc₁ := encBool)))
  have hlen : ∀ (w : List Bool) (j : ℕ), ((List.tail)^[j] w).length ≤ w.length := fun w j => by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have ht : ((List.tail)^[j] w).tail.length ≤ ((List.tail)^[j] w).length := by
        cases (List.tail)^[j] w <;> simp
      exact ht.trans ih
  have hB : (fun x => (l x).length + 4) ≼ Bs := by
    obtain ⟨_, cL, _, hcL⟩ := hl
    exact ⟨cL + 4, fun x => by
      have := hcL x; simp only [encBits_apply] at this; dsimp only; nlinarith⟩
  exact budget_iterate hk hl hstep (fun x j _ => by
    simp only [encBits_apply]; exact (hlen (l x) j).trans (by omega)) hB

private theorem budget_boolHeadD {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    (d : Bool) {l : α → List Bool} (hl : ComputableInSpace l encIn encBits Bs) :
    ComputableInSpace (fun x => (l x).headD d) encIn encBool Bs :=
  budget_comp_linear
    (ComputableInSpace.of_inO (.of_linear (ListEncoding.headD (enc := encBits) d))) hl

private theorem budget_bitsLength {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {l : α → List Bool} (hl : ComputableInSpace l encIn encBits Bs) :
    ComputableInSpace (fun x => (l x).length) encIn encNat Bs := by
  have hO : ComputableInO (List.length : List Bool → ℕ) encBits encNat
      (fun w => (w.length + 1) ^ 3) (fun w => w.length + 1) := by
    have hst : ComputableInO (fun p : ℕ × Bool => p.1 + 1) (encPair encNat encBool) encNat
        (fun p => ((encPair encNat encBool p).length + 1) ^ 2)
        (fun p => (encPair encNat encBool p).length + 1) := by
      have h1 := ComputableInO.natAdd.comp
        ((ComputableInO.fst encNat encBool).prod (ComputableInO.const (encMid := encNat) 1))
      refine h1.mono 16 (fun p => ?_) (fun p => ?_)
      · have h1c : (encNat 1).length = 1 := by decide
        set K := (encPair encNat encBool p).length + 1
        have hKdef : K = 2 * (encNat p.1).length + 3 := by
          dsimp only [K]; simp only [length_encPair, encBool_apply, List.length_singleton]
        have hlin : K ≤ K ^ 2 := Nat.le_self_pow two_ne_zero K
        have hsq : (2 * (encNat p.1).length + 1 + 1 + 1) ^ 2 ≤ K ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        simp only [length_encPair, encBool_apply, List.length_singleton, h1c]
        omega
      · simp only [length_encPair, encBool_apply, List.length_singleton,
          show (encNat 1).length = 1 by decide]
        omega
    have hfold_eq : ∀ (w : List Bool) (acc : ℕ),
        w.foldl (fun a _ => a + 1) acc = acc + w.length := by
      intro w; induction w with
      | nil => intro acc; simp
      | cons _ xs ih => intro acc; simp [ih]; omega
    have hfold := ComputableInO.foldl (encIn := encBits) (encA := encBool) (encL := encBits)
      (encB := encNat) (list := id) (init := fun _ => 0) (step := fun a _ => a + 1)
      (ComputableInO.of_eq (f := id) (encIn := encBits) (encMid := encBits) fun _ => rfl)
      (ComputableInO.const 0) hst
      (R := fun w => 16 * (w.length + 1) ^ 2)
      (Q := fun w => 4 * (w.length + 1))
      (B := fun w => w.length + 1)
      (fun w i hi => by
        rw [hfold_eq, zero_add, List.length_take_of_le hi.le, length_encPair, encBool_apply,
          List.length_singleton]
        dsimp only
        have hlen : (encNat i).length ≤ i := by
          rw [encNat_apply, Nat.size_eq_bits_len]; exact natSize_le_self_q i
        have h1 : 2 * (encNat i).length + 1 + 1 + 1 ≤ 4 * (w.length + 1) := by
          simp only [id_eq] at hi; omega
        calc _ ≤ (4 * (w.length + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
          _ = 16 * (w.length + 1) ^ 2 := by rw [mul_pow]; norm_num)
      (fun w i hi => by
        rw [hfold_eq, zero_add, List.length_take_of_le hi.le, length_encPair, encBool_apply,
          List.length_singleton]
        dsimp only
        have hlen : (encNat i).length ≤ i := by
          rw [encNat_apply, Nat.size_eq_bits_len]; exact natSize_le_self_q i
        simp only [id_eq] at hi; omega)
      (fun w i hi => by
        rw [hfold_eq, zero_add, List.length_take_of_le hi]
        have hlen : (encNat i).length ≤ i := by
          rw [encNat_apply, Nat.size_eq_bits_len]; exact natSize_le_self_q i
        simp only [id_eq] at hi; omega)
    refine (hfold.mono 64 (fun w => ?_) (fun w => ?_)).of_enc_eq fun w => ?_
    · set L := w.length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hL2 : L ≤ L ^ 2 := Nat.le_self_pow two_ne_zero L
      have hL3 : L ^ 2 ≤ L ^ 3 := Nat.pow_le_pow_right hL1 (by omega)
      simp only [id_eq, encBits_apply]
      have hmul : L * (16 * L ^ 2 + L + w.length) ≤ 18 * L ^ 3 := by
        calc L * (16 * L ^ 2 + L + w.length)
            ≤ L * (16 * L ^ 2 + L ^ 2 + L ^ 2) := Nat.mul_le_mul_left L (by omega)
          _ = 18 * L ^ 3 := by ring
      change w.length + w.length + L * (16 * L ^ 2 + L + w.length) ≤ 64 * (L ^ 3 + 1)
      omega
    · simp only [id_eq, encBits_apply]; omega
    · simp only [id_eq, hfold_eq, zero_add]
  have ⟨_, cL, _, hcL⟩ := hl
  exact budget_comp (ComputableInSpace.of_inO hO) hl
    ⟨cL + 1, fun x => by have := hcL x; simp only [encBits_apply] at this; dsimp only; nlinarith⟩

private theorem budget_hcParams_projs {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {p : α → HCParams} (hp : ComputableInSpace p encIn encHCParams Bs) :
    ComputableInSpace (fun x => (p x).1) encIn encNat Bs ∧
    ComputableInSpace (fun x => (p x).2.1) encIn encNat Bs ∧
    ComputableInSpace (fun x => (p x).2.2.1) encIn encNat Bs ∧
    ComputableInSpace (fun x => (p x).2.2.2.1) encIn encNat Bs ∧
    ComputableInSpace (fun x => (p x).2.2.2.2.1) encIn encNat Bs ∧
    ComputableInSpace (fun x => (p x).2.2.2.2.2) encIn encNat Bs :=
  ⟨ComputableInSpace.fst' hp,
   ComputableInSpace.fst' (ComputableInSpace.snd' hp),
   ComputableInSpace.fst' (ComputableInSpace.snd' (ComputableInSpace.snd' hp)),
   ComputableInSpace.fst' (ComputableInSpace.snd' (ComputableInSpace.snd'
     (ComputableInSpace.snd' hp))),
   ComputableInSpace.fst' (ComputableInSpace.snd' (ComputableInSpace.snd'
     (ComputableInSpace.snd' (ComputableInSpace.snd' hp)))),
   ComputableInSpace.snd' (ComputableInSpace.snd' (ComputableInSpace.snd'
     (ComputableInSpace.snd' (ComputableInSpace.snd' hp))))⟩

private theorem budget_hcRegs_projs {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {r : α → HCRegs} (hr : ComputableInSpace r encIn encHCRegs Bs) :
    ComputableInSpace (fun x => (r x).1) encIn encNat Bs ∧
    ComputableInSpace (fun x => (r x).2.1) encIn encNat Bs ∧
    ComputableInSpace (fun x => (r x).2.2.1) encIn encNat Bs ∧
    ComputableInSpace (fun x => (r x).2.2.2.1) encIn encNat Bs ∧
    ComputableInSpace (fun x => (r x).2.2.2.2.1) encIn encNat Bs ∧
    ComputableInSpace (fun x => (r x).2.2.2.2.2.1) encIn encNat Bs ∧
    ComputableInSpace (fun x => (r x).2.2.2.2.2.2.1) encIn encNat Bs ∧
    ComputableInSpace (fun x => (r x).2.2.2.2.2.2.2) encIn encNat Bs :=
  ⟨ComputableInSpace.fst' hr,
   ComputableInSpace.fst' (ComputableInSpace.snd' hr),
   ComputableInSpace.fst' (ComputableInSpace.snd' (ComputableInSpace.snd' hr)),
   ComputableInSpace.fst' (ComputableInSpace.snd' (ComputableInSpace.snd'
     (ComputableInSpace.snd' hr))),
   ComputableInSpace.fst' (ComputableInSpace.snd' (ComputableInSpace.snd'
     (ComputableInSpace.snd' (ComputableInSpace.snd' hr)))),
   ComputableInSpace.fst' (ComputableInSpace.snd' (ComputableInSpace.snd'
     (ComputableInSpace.snd' (ComputableInSpace.snd' (ComputableInSpace.snd' hr))))),
   ComputableInSpace.fst' (ComputableInSpace.snd' (ComputableInSpace.snd'
     (ComputableInSpace.snd' (ComputableInSpace.snd' (ComputableInSpace.snd'
       (ComputableInSpace.snd' hr)))))),
   ComputableInSpace.snd' (ComputableInSpace.snd' (ComputableInSpace.snd'
     (ComputableInSpace.snd' (ComputableInSpace.snd' (ComputableInSpace.snd'
       (ComputableInSpace.snd' hr))))))⟩

/-- All 8 callbacks of `hashCompMachine c ℓFn ΔFn` are `ComputableInSpace` whenever `ℓFn` and
`ΔFn` are `ComputableInSpace` in `O((encNat n).length + 1)`. -/
theorem hashCompMachine_parts_inSpace (c : ℕ) {ℓFn ΔFn : ℕ → ℕ}
    (hℓS : ComputableInSpace ℓFn encNat encNat (fun n => (encNat n).length + 1))
    (hΔS : ComputableInSpace ΔFn encNat encNat (fun n => (encNat n).length + 1)) :
    let M := hashCompMachine c ℓFn ΔFn
    ComputableInSpace M.stepOp encHCState (encOption encCatOp)
      (fun s => (encHCState s).length) ∧
    ComputableInSpace M.next (encPair encHCState (encOption encBool)) encHCState
      (fun p => (encPair encHCState (encOption encBool) p).length) ∧
    ComputableInSpace M.halted encHCState encBool (fun s => (encHCState s).length) ∧
    ComputableInSpace M.qInit (encPair encHCState encNat) encHCQState
      (fun p => (encPair encHCState encNat p).length) ∧
    ComputableInSpace M.qMachine.action encHCQState encCatOp
      (fun r => (encHCQState r).length) ∧
    ComputableInSpace M.qMachine.next (encPair encHCQState (encOption encBool)) encHCQState
      (fun p => (encPair encHCQState (encOption encBool) p).length) ∧
    ComputableInSpace M.qMachine.halted encHCQState encBool
      (fun r => (encHCQState r).length) ∧
    ComputableInSpace M.qOut encHCQState (encOption encBool)
      (fun r => (encHCQState r).length) := by
  -- 1. `stepOp`
  have hstepOp : ComputableInSpace hcStepOp encHCState (encOption encCatOp)
      (fun s => (encHCState s).length) := by
    have hid : ComputableInSpace (id : HCState → HCState) encHCState encHCState
        (fun s => (encHCState s).length) :=
      ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl)
    have hP := ComputableInSpace.fst' hid
    have hRest := ComputableInSpace.snd' hid
    have hR := ComputableInSpace.fst' hRest
    have hR2 := ComputableInSpace.snd' hRest
    have hmask := ComputableInSpace.fst' hR2
    have hBools := ComputableInSpace.snd' hR2
    have hans := ComputableInSpace.fst' hBools
    obtain ⟨hn, hb, hs, _, hq, ht⟩ := budget_hcParams_projs hP
    obtain ⟨hph, hk, hmG, hbit, hval, _, hcand, hcnt⟩ := budget_hcRegs_projs hR
    have hnone := budget_const (encIn := encHCState) (encB := encOption encCatOp)
      (Bs := fun s => (encHCState s).length) (none : Option CatOp)
    have hnop := budget_optionSome (ComputableInSpace.budget_catOp_nop (encIn := encHCState)
      (Bs := fun s => (encHCState s).length))
    have hkb := budget_natAdd (budget_natMul hk hb) hbit
    have hbs := budget_natSub hb hs
    have hph0 := budget_optionSome (ComputableInSpace.budget_catOp_readInput hn)
    have hph1 := budget_ite (budget_natLt hk ht)
      (budget_ite (budget_natLt hmG hq)
        (budget_ite (budget_natLt hbit hb)
          (budget_optionSome (ComputableInSpace.budget_catOp_readCat hkb)) hnop)
        hnop)
      hnop
    have hph3 := budget_ite (budget_natLt hcand hval) hnone hnop
    have hph4 := budget_ite (budget_natLt hbit hbs)
      (budget_optionSome (ComputableInSpace.budget_catOp_writeCat hkb
        (budget_natEq (budget_natMod hcnt (budget_const 2)) (budget_const 1))))
      hnop
    have hph5 := budget_ite (budget_natLt hk hq) hnone hnop
    have hph6 := budget_ite (budget_natLt hbit hb)
      (budget_optionSome (ComputableInSpace.budget_catOp_writeCat
        (budget_hcFreeBitPos hmask hb hs hkb)
        (budget_natEq (budget_natMod hval (budget_const 2)) (budget_const 1))))
      hnop
    have hph9 := budget_ite (budget_natLt hbit hbs)
      (budget_optionSome (ComputableInSpace.budget_catOp_readCat hkb)) hnop
    have hph11 := budget_ite (budget_natLt hbit hb)
      (budget_optionSome (ComputableInSpace.budget_catOp_writeCat hkb
        (budget_natEq (budget_natMod hcand (budget_const 2)) (budget_const 1))))
      hnop
    have hph12 := budget_optionSome (ComputableInSpace.budget_catOp_emitBit hans)
    have hall :=
      budget_ite (budget_natEq hph (budget_const 0)) hph0
      (budget_ite (budget_natEq hph (budget_const 1)) hph1
      (budget_ite (budget_natEq hph (budget_const 2)) hnone
      (budget_ite (budget_natEq hph (budget_const 3)) hph3
      (budget_ite (budget_natEq hph (budget_const 4)) hph4
      (budget_ite (budget_natEq hph (budget_const 5)) hph5
      (budget_ite (budget_natEq hph (budget_const 6)) hph6
      (budget_ite (budget_natEq hph (budget_const 7)) hnone
      (budget_ite (budget_natEq hph (budget_const 8)) hnop
      (budget_ite (budget_natEq hph (budget_const 9)) hph9
      (budget_ite (budget_natEq hph (budget_const 10)) hnone
      (budget_ite (budget_natEq hph (budget_const 11)) hph11
      (budget_ite (budget_natEq hph (budget_const 12)) hph12 hnop))))))))))))
    exact hall.of_enc_eq fun st => by
      rcases st with ⟨⟨n, b, s, Δ, q, t⟩, ⟨ph, k, mG, bit, val, p2, cand, cnt⟩, m, ans, uf⟩
      refine congrArg (encOption encCatOp) ?_
      unfold hcStepOp
      simp only [id_eq, decide_eq_true_eq]
  -- 2. `next`
  have hnext : ComputableInSpace (hcNext c ℓFn ΔFn) (encPair encHCState (encOption encBool))
      encHCState (fun p => (encPair encHCState (encOption encBool) p).length) := by
    have hst := ComputableInSpace.fst encHCState (encOption encBool)
    have hrep := ComputableInSpace.snd encHCState (encOption encBool)
    have hP := ComputableInSpace.fst' hst
    have hRest := ComputableInSpace.snd' hst
    have hR := ComputableInSpace.fst' hRest
    have hR2 := ComputableInSpace.snd' hRest
    have hmask := ComputableInSpace.fst' hR2
    have hBools := ComputableInSpace.snd' hR2
    have hans := ComputableInSpace.fst' hBools
    have huf := ComputableInSpace.snd' hBools
    obtain ⟨hn, hb, hs, _, hq, ht⟩ := budget_hcParams_projs hP
    obtain ⟨hph, hk, hmG, hbit, hval, hp2, hcand, hcnt⟩ := budget_hcRegs_projs hR
    have hrepIsSome := budget_optionIsSome hrep
    have hrepVal := budget_optionGetD false hrep
    have h0 := budget_const (encIn := encPair encHCState (encOption encBool)) (encB := encNat)
      (Bs := fun p => (encPair encHCState (encOption encBool) p).length) 0
    have h1 := budget_const (encIn := encPair encHCState (encOption encBool)) (encB := encNat)
      (Bs := fun p => (encPair encHCState (encOption encBool) p).length) 1
    have h2 := budget_const (encIn := encPair encHCState (encOption encBool)) (encB := encNat)
      (Bs := fun p => (encPair encHCState (encOption encBool) p).length) 2
    have hF := budget_const (encIn := encPair encHCState (encOption encBool)) (encB := encBool)
      (Bs := fun p => (encPair encHCState (encOption encBool) p).length) false
    have hT := budget_const (encIn := encPair encHCState (encOption encBool)) (encB := encBool)
      (Bs := fun p => (encPair encHCState (encOption encBool) p).length) true
    have hnil := budget_const (encIn := encPair encHCState (encOption encBool))
      (encB := encList encNat) (Bs := fun p => (encPair encHCState (encOption encBool) p).length) []
    have mkR := fun (a1 a2 a3 a4 a5 a6 a7 a8 :
        HCState × Option Bool → ℕ)
        (h1' : ComputableInSpace a1 (encPair encHCState (encOption encBool)) encNat
          (fun p => (encPair encHCState (encOption encBool) p).length))
        (h2' : ComputableInSpace a2 (encPair encHCState (encOption encBool)) encNat
          (fun p => (encPair encHCState (encOption encBool) p).length))
        (h3' : ComputableInSpace a3 (encPair encHCState (encOption encBool)) encNat
          (fun p => (encPair encHCState (encOption encBool) p).length))
        (h4' : ComputableInSpace a4 (encPair encHCState (encOption encBool)) encNat
          (fun p => (encPair encHCState (encOption encBool) p).length))
        (h5' : ComputableInSpace a5 (encPair encHCState (encOption encBool)) encNat
          (fun p => (encPair encHCState (encOption encBool) p).length))
        (h6' : ComputableInSpace a6 (encPair encHCState (encOption encBool)) encNat
          (fun p => (encPair encHCState (encOption encBool) p).length))
        (h7' : ComputableInSpace a7 (encPair encHCState (encOption encBool)) encNat
          (fun p => (encPair encHCState (encOption encBool) p).length))
        (h8' : ComputableInSpace a8 (encPair encHCState (encOption encBool)) encNat
          (fun p => (encPair encHCState (encOption encBool) p).length)) =>
      budget_prod h1' (budget_prod h2' (budget_prod h3' (budget_prod h4'
        (budget_prod h5' (budget_prod h6' (budget_prod h7' h8'))))))
    have hL := budget_natSucc (ComputableInSpace.budget_natLog2 hn)
    have hb' := budget_natMul (budget_const c) hL
    have hℓ_app : ComputableInSpace (fun p : HCState × Option Bool => ℓFn p.1.1.1)
        (encPair encHCState (encOption encBool)) encNat
        (fun p => (encPair encHCState (encOption encBool) p).length) := by
      refine budget_comp hℓS hn ⟨4, fun p => ?_⟩
      simp only [encHCState, encHCParams, length_encPair]; omega
    have hΔ_app : ComputableInSpace (fun p : HCState × Option Bool => ΔFn p.1.1.1)
        (encPair encHCState (encOption encBool)) encNat
        (fun p => (encPair encHCState (encOption encBool) p).length) := by
      refine budget_comp hΔS hn ⟨4, fun p => ?_⟩
      simp only [encHCState, encHCParams, length_encPair]; omega
    have hΔ' := budget_ite (budget_natLt hℓ_app hΔ_app) hℓ_app hΔ_app
    have hq' := budget_natDiv (budget_natSub (budget_natAdd hℓ_app hΔ') h1) hΔ'
    have ht' := budget_natMul (budget_const (c + 1)) hq'
    have hP0_1 := budget_prod (budget_natSucc hn)
      (budget_prod h0 (budget_prod h0 (budget_prod h0 (budget_prod h0 h0))))
    have hP0_2 := budget_prod hn (budget_prod hb' (budget_prod hL (budget_prod hΔ'
      (budget_prod hq' ht'))))
    have hph0 := budget_ite hrepIsSome
      (budget_prod hP0_1 (budget_prod (mkR _ _ _ _ _ _ _ _ h0 h0 h0 h0 h0 h1 h0 h0)
        (budget_prod hnil (budget_prod hF hF))))
      (budget_prod hP0_2 (budget_prod (mkR _ _ _ _ _ _ _ _ h1 h0 h0 h0 h0 h1 h0 h0)
        (budget_prod hnil (budget_prod hF hF))))
    have hval' := budget_ite hrepVal (budget_natAdd hval hp2) hval
    have hp2_2 := budget_natAdd hp2 hp2
    have hph1 := budget_ite (budget_natLt hk ht)
      (budget_ite (budget_natLt hmG hq)
        (budget_ite (budget_natLt hbit hb)
          (budget_ite (budget_natLt (budget_natSucc hbit) hb)
            (budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ h1 hk hmG (budget_natSucc hbit)
              hval' hp2_2 h0 h0) (budget_prod hmask hBools)))
            (budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ h2 hk hmG h0 hval' h1 h0 h0)
              (budget_prod hmask hBools))))
          (budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ h2 hk hmG h0 hval h1 h0 h0)
            (budget_prod hmask hBools))))
        (budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ h1 (budget_natSucc hk) hmG h0 h0 h1 h0 h0)
          (budget_prod (budget_snoc hmask h0) hBools))))
      (budget_ite (budget_natEq hmG hq)
        (budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ (budget_const 7) h0 hmG h0 h0 h1 h0 h0)
          (budget_prod hmask (budget_prod hans hF))))
        (budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ (budget_const 5) h0 hmG h0 h0 h1 h0 h0)
          (budget_prod hmask (budget_prod hans hT)))))
    have hph2 := budget_ite hrepVal
      (budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ h1 (budget_natSucc hk) (budget_natSucc hmG)
        h0 h0 h1 h0 h0) (budget_prod (budget_snoc hmask h2) hBools)))
      (budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ (budget_const 3) hk hmG h0 hval h1 h0 h0)
        (budget_prod hmask hBools)))
    have hcnt' := budget_ite hrepVal hcnt (budget_natSucc hcnt)
    have hph3 := budget_ite (budget_natLt hcand hval)
      (budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ (budget_const 3) hk hmG h0 hval h1
        (budget_natSucc hcand) hcnt') (budget_prod hmask hBools)))
      (budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ (budget_const 4) hk hmG h0 hval h1 h0 hcnt)
        (budget_prod hmask hBools)))
    have hbs := budget_natSub hb hs
    have hph4 := budget_ite (budget_natLt hbit hbs)
      (budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ (budget_const 4) hk hmG
        (budget_natSucc hbit) hval h1 h0 (budget_natDiv hcnt h2)) (budget_prod hmask hBools)))
      (budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ h1 (budget_natSucc hk) hmG h0 h0 h1 h0 h0)
        (budget_prod (budget_snoc hmask h1) hBools)))
    have hph5 := budget_ite (budget_natLt hk hq)
      (budget_ite hrepVal
        (budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ (budget_const 6) hk hmG h0 hcand h1 h0 h0)
          (budget_prod hmask hBools)))
        (budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ (budget_const 5) hk hmG h0 h0 h1
          (budget_natSucc hcand) h0) (budget_prod hmask hBools))))
      (budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ (budget_const 7) h0 hmG h0 h0 h1 h0 h0)
        (budget_prod hmask hBools)))
    have hph6 := budget_ite (budget_natLt hbit hb)
      (budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ (budget_const 6) hk hmG
        (budget_natSucc hbit) (budget_natDiv hval h2) h1 h0 h0) (budget_prod hmask hBools)))
      (budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ (budget_const 5) (budget_natSucc hk) hmG
        h0 h0 h1 h0 h0) (budget_prod hmask hBools)))
    have hph7 := budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ (budget_const 8) ht hmG h0 h0 h1
      h0 h0) (budget_prod hmask (budget_prod hrepVal huf)))
    have hk' := budget_natPred hk
    have hph8 := budget_ite (budget_natLt h0 hk)
      (budget_ite (budget_natEq (budget_getD hmask hk') h1)
        (budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ (budget_const 9) hk' hmG h0 h0 h1 h0 h0)
          (budget_prod hmask hBools)))
        (budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ (budget_const 8) hk' hmG h0 h0 h1 h0 h0)
          (budget_prod hmask hBools))))
      (budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ (budget_const 12) h0 hmG h0 h0 h1 h0 h0)
        (budget_prod hmask hBools)))
    have hph9 := budget_ite (budget_natLt hbit hbs)
      (budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ (budget_const 9) hk hmG
        (budget_natSucc hbit) hval' hp2_2 h0 h0) (budget_prod hmask hBools)))
      (budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ (budget_const 10) hk hmG h0 hval h1 h0 h0)
        (budget_prod hmask hBools)))
    have hph10 := budget_ite hrepVal
      (budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ (budget_const 10) hk hmG h0 hval h1
        (budget_natSucc hcand) hcnt) (budget_prod hmask hBools)))
      (budget_ite (budget_natEq hcnt hval)
        (budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ (budget_const 11) hk hmG h0 hval h1
          hcand hcnt) (budget_prod hmask hBools)))
        (budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ (budget_const 10) hk hmG h0 hval h1
          (budget_natSucc hcand) (budget_natSucc hcnt)) (budget_prod hmask hBools))))
    have hph11 := budget_ite (budget_natLt hbit hb)
      (budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ (budget_const 11) hk hmG
        (budget_natSucc hbit) hval h1 (budget_natDiv hcand h2) hcnt) (budget_prod hmask hBools)))
      (budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ (budget_const 8) hk hmG h0 h0 h1 h0 h0)
        (budget_prod hmask hBools)))
    have hph12 := budget_prod hP (budget_prod (mkR _ _ _ _ _ _ _ _ (budget_const 13) h0 hmG
      h0 h0 h1 h0 h0) (budget_prod hmask hBools))
    have hall :=
      budget_ite (budget_natEq hph h0) hph0
      (budget_ite (budget_natEq hph h1) hph1
      (budget_ite (budget_natEq hph h2) hph2
      (budget_ite (budget_natEq hph (budget_const 3)) hph3
      (budget_ite (budget_natEq hph (budget_const 4)) hph4
      (budget_ite (budget_natEq hph (budget_const 5)) hph5
      (budget_ite (budget_natEq hph (budget_const 6)) hph6
      (budget_ite (budget_natEq hph (budget_const 7)) hph7
      (budget_ite (budget_natEq hph (budget_const 8)) hph8
      (budget_ite (budget_natEq hph (budget_const 9)) hph9
      (budget_ite (budget_natEq hph (budget_const 10)) hph10
      (budget_ite (budget_natEq hph (budget_const 11)) hph11
      (budget_ite (budget_natEq hph (budget_const 12)) hph12 hst))))))))))))
    exact hall.of_enc_eq fun p => by
      rcases p with ⟨⟨⟨n, b, s, Δ, q, t⟩, ⟨ph, k, mG, bit, val, p2, cand, cnt⟩, m, ans, uf⟩, rep⟩
      refine congrArg encHCState ?_
      unfold hcNext
      simp only [decide_eq_true_eq]
  -- 3. `halted`
  have hhalted : ComputableInSpace (fun st : HCState => decide (st.2.1.1 = 13)) encHCState encBool
      (fun s => (encHCState s).length) := by
    have hid : ComputableInSpace (id : HCState → HCState) encHCState encHCState
        (fun s => (encHCState s).length) :=
      ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl)
    exact budget_natEq (ComputableInSpace.fst' (ComputableInSpace.fst'
      (ComputableInSpace.snd' hid))) (budget_const 13)
  -- 4. `qInit`
  have hqInit : ComputableInSpace hcQInit (encPair encHCState encNat) encHCQState
      (fun p => (encPair encHCState encNat p).length) := by
    have hst := ComputableInSpace.fst encHCState encNat
    have hpos := ComputableInSpace.snd encHCState encNat
    have hP := ComputableInSpace.fst' hst
    have hRest := ComputableInSpace.snd' hst
    have hR := ComputableInSpace.fst' hRest
    have hR2 := ComputableInSpace.snd' hRest
    have hmask := ComputableInSpace.fst' hR2
    have huf := ComputableInSpace.snd' (ComputableInSpace.snd' hR2)
    obtain ⟨hn, hb, hs, hΔ, hq, _⟩ := budget_hcParams_projs hP
    obtain ⟨hph, hk, hmG, _, hval, _, hcand, _⟩ := budget_hcRegs_projs hR
    have hF := budget_const (encIn := encPair encHCState encNat) (encB := encBool)
      (Bs := fun p => (encPair encHCState encNat p).length) false
    have hT := budget_const (encIn := encPair encHCState encNat) (encB := encBool)
      (Bs := fun p => (encPair encHCState encNat p).length) true
    have h0 := budget_const (encIn := encPair encHCState encNat) (encB := encNat)
      (Bs := fun p => (encPair encHCState encNat p).length) 0
    have hmeta : ComputableInSpace (fun p : HCState × ℕ => hcQueryMeta p.1)
        (encPair encHCState encNat)
        (encPair encBool (encPair encBool (encPair encNat encNat)))
        (fun p => (encPair encHCState encNat p).length) := by
      have hm2 := budget_prod hF (budget_prod hF (budget_prod hmG hval))
      have hm3 := budget_prod hF (budget_prod hF (budget_prod hmG hcand))
      have hm5 := budget_prod hF (budget_prod hT (budget_prod hk hcand))
      have hm7 := budget_prod hT (budget_prod huf (budget_prod hq h0))
      have hm10 := budget_prod hF (budget_prod hF (budget_prod (budget_countGoodBefore hmask hk)
        hcand))
      exact (budget_ite (budget_natEq hph (budget_const 2)) hm2
        (budget_ite (budget_natEq hph (budget_const 3)) hm3
        (budget_ite (budget_natEq hph (budget_const 5)) hm5
        (budget_ite (budget_natEq hph (budget_const 7)) hm7 hm10)))).of_enc_eq fun p => by
        rcases p with ⟨⟨⟨n, b, s, Δ, q, t⟩, ⟨ph, k, mG, bit, val, p2, cand, cnt⟩, m, ans, uf⟩, pos⟩
        refine congrArg (encPair encBool (encPair encBool (encPair encNat encNat))) ?_
        unfold hcQueryMeta; simp only [decide_eq_true_eq]
    have hisEval := ComputableInSpace.fst' hmeta
    have huseF := ComputableInSpace.fst' (ComputableInSpace.snd' hmeta)
    have hm := ComputableInSpace.fst' (ComputableInSpace.snd' (ComputableInSpace.snd' hmeta))
    have hqCand := ComputableInSpace.snd' (ComputableInSpace.snd' (ComputableInSpace.snd' hmeta))
    have hhdr := budget_prod hisEval (budget_prod hn (budget_prod hΔ
      (budget_prod hb (budget_prod hm hqCand))))
    have hfhdr := budget_frame hhdr
    have hhlen := budget_bitsLength hfhdr
    have hnoneB := budget_const (encIn := encPair encHCState encNat) (encB := encOption encBool)
      (Bs := fun p => (encPair encHCState encNat p).length) (none : Option Bool)
    have hnoneO := budget_const (encIn := encPair encHCState encNat) (encB := encOption encCatOp)
      (Bs := fun p => (encPair encHCState encNat p).length) (none : Option CatOp)
    have hbr1 := budget_prod hT (budget_prod
      (budget_optionSome (budget_boolHeadD false (budget_listTailIter hfhdr hpos))) hnoneO)
    have hbr2 := budget_prod hF (budget_prod hnoneB
      (budget_optionSome (ComputableInSpace.budget_catOp_readInput (budget_natSub hpos hhlen))))
    have hj := budget_natSub hpos (budget_natAdd hhlen hn)
    have hcatIdx := budget_ite huseF
      (budget_hcFreeBitPos hmask hb hs hj)
      (budget_natAdd (budget_natMul (budget_nthValIdx 2 hmask (budget_natDiv hj hb)) hb)
        (budget_natMod hj hb))
    have hbr3 := budget_prod hF (budget_prod hnoneB
      (budget_optionSome (ComputableInSpace.budget_catOp_readCat hcatIdx)))
    have hbr4 := budget_prod hT (budget_prod hnoneB hnoneO)
    have hall := budget_ite (budget_natLt hpos hhlen) hbr1
      (budget_ite (budget_natLt hpos (budget_natAdd hhlen hn)) hbr2
      (budget_ite (budget_natLt hpos (budget_natAdd (budget_natAdd hhlen hn)
        (budget_natMul hm hb))) hbr3 hbr4))
    exact hall.of_enc_eq fun p => by
      rcases p with ⟨st, pos⟩
      refine congrArg encHCQState ?_
      unfold hcQInit; dsimp only [encHCHdr_eq]
      simp only [decide_eq_true_eq]
  -- 5-8. `qMachine` callbacks & `qOut`
  have hqAct : ComputableInSpace hcQMachine.action encHCQState encCatOp
      (fun r => (encHCQState r).length) := by
    have hid : ComputableInSpace (id : HCQState → HCQState) encHCQState encHCQState
        (fun r => (encHCQState r).length) :=
      ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl)
    exact budget_optionGetD CatOp.nop (ComputableInSpace.snd' (ComputableInSpace.snd' hid))
  have hqNext : ComputableInSpace hcQMachine.next (encPair encHCQState (encOption encBool))
      encHCQState (fun p => (encPair encHCQState (encOption encBool) p).length) :=
    budget_prod (budget_const true)
      (budget_prod (ComputableInSpace.snd encHCQState (encOption encBool))
        (budget_const (none : Option CatOp)))
  have hqHalt : ComputableInSpace hcQMachine.halted encHCQState encBool
      (fun r => (encHCQState r).length) :=
    ComputableInSpace.fst encBool (encPair (encOption encBool) (encOption encCatOp))
  have hqOut : ComputableInSpace (fun r : HCQState => r.2.1) encHCQState (encOption encBool)
      (fun r => (encHCQState r).length) :=
    ComputableInSpace.fst' (ComputableInSpace.snd encBool
      (encPair (encOption encBool) (encOption encCatOp)))
  exact ⟨hstepOp, hnext, hhalted, hqInit, hqAct, hqNext, hqHalt, hqOut⟩

end HashCompMachineDef

/-! ### Semantic API Lemmas -/

theorem encHCParams_eq :
    encHCParams =
      encPair encNat (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat)))) :=
  rfl

theorem encHCRegs_eq :
    encHCRegs =
      encPair encNat (encPair encNat (encPair encNat (encPair encNat
        (encPair encNat (encPair encNat (encPair encNat encNat)))))) := rfl

theorem encHCState_eq :
    encHCState =
      encPair encHCParams
        (encPair encHCRegs (encPair (encList encNat) (encPair encBool encBool))) := rfl

theorem encHCQState_eq :
    encHCQState = encPair encBool (encPair (encOption encBool) (encOption encCatOp)) := rfl

theorem decodeMask_eq (mask : List ℕ) :
    decodeMask mask =
      mask.map fun v => if v = 1 then some false else if v = 2 then some true else none := rfl

theorem nthValStep_eq (target : ℕ) (st : (List ℕ × ℕ) × (ℕ × ℕ × ℕ)) :
    nthValStep target st =
      let mask := st.1.1; let idx := st.1.2
      let j := st.2.1; let seen := st.2.2.1; let ans := st.2.2.2
      if mask.getD j 0 = target then ((mask, idx), (j + 1, seen + 1, if seen = idx then j else ans))
      else ((mask, idx), (j + 1, seen, ans)) := rfl

theorem nthValIdx_eq (target : ℕ) (mask : List ℕ) (idx : ℕ) :
    nthValIdx target mask idx =
      ((nthValStep target)^[mask.length] ((mask, idx), (0, 0, mask.length))).2.2.2 := rfl

theorem countGoodStep_eq (st : (List ℕ × ℕ) × (ℕ × ℕ)) :
    countGoodStep st =
      let mask := st.1.1; let k := st.1.2; let j := st.2.1; let acc := st.2.2
      if j < k then ((mask, k), (j + 1, if mask.getD j 0 = 2 then acc + 1 else acc))
      else ((mask, k), (j + 1, acc)) := rfl

theorem countGoodBefore_iter_eq (mask : List ℕ) (k : ℕ) :
    countGoodBefore mask k = (countGoodStep^[mask.length] ((mask, k), (0, 0))).2.2 := rfl

theorem hcFreeBitPos_eq (mask : List ℕ) (b s j : ℕ) :
    hcFreeBitPos mask b s j = nthValIdx 1 mask (j / s) * b + (b - s) + j % s := rfl

theorem hcQueryMeta_eq (st : HCState) :
    hcQueryMeta st =
      let (_, _, _, _, q, _) := st.1
      let (phase, k, mGood, _, _, _, cand, _) := st.2.1
      let mask := st.2.2.1; let useFree := st.2.2.2.2
      if phase = 2 then (false, false, mGood, st.2.1.2.2.2.2.1)
      else if phase = 3 then (false, false, mGood, cand)
      else if phase = 5 then (false, true, k, cand)
      else if phase = 7 then (true, useFree, q, 0)
      else (false, false, countGoodBefore mask k, cand) := rfl

theorem hcQInit_eq (p : HCState × ℕ) :
    hcQInit p =
      let st := p.1; let pos := p.2; let (n, b, s, Δ, _, _) := st.1; let mask := st.2.2.1
      let (isEval, useFree, m, cand) := hcQueryMeta st
      let fhdr := frame (encHCHdr (isEval, n, Δ, b, m, cand)); let hlen := fhdr.length
      if pos < hlen then (true, some (((List.tail)^[pos] fhdr).headD false), none)
      else if pos < hlen + n then (false, none, some (.readInput (pos - hlen)))
      else if pos < hlen + n + m * b then
        let j := pos - (hlen + n)
        let catIdx :=
          if useFree then hcFreeBitPos mask b s j
          else nthValIdx 2 mask (j / b) * b + j % b
        (false, none, some (.readCat catIdx))
      else (true, none, none) := rfl

theorem hcQMachine_eq :
    hcQMachine =
      { init := (true, none, none), action := fun r => r.2.2.getD .nop,
        next := fun p => (true, p.2, none), halted := fun r => r.1 } := rfl

theorem hcStepOp_eq (st : HCState) :
    hcStepOp st =
      let (_, b, s, _, q, t) := st.1
      let (phase, k, mGood, bit, _, _, _, _) := st.2.1
      let mask := st.2.2.1; let ansBit := st.2.2.2.1
      if phase = 0 then some (.readInput st.1.1)
      else if phase = 1 then
        if k < t then if mGood < q then
          if bit < b then some (.readCat (k * b + bit)) else some .nop
        else some .nop else some .nop
      else if phase = 2 then none
      else if phase = 3 then
        if st.2.1.2.2.2.2.2.2.1 < st.2.1.2.2.2.2.1 then none else some .nop
      else if phase = 4 then
        if bit < b - s then
          some (.writeCat (k * b + bit) (decide (st.2.1.2.2.2.2.2.2.2 % 2 = 1)))
        else some .nop
      else if phase = 5 then if k < q then none else some .nop
      else if phase = 6 then
        if bit < b then
          some (.writeCat (hcFreeBitPos mask b s (k * b + bit))
            (decide (st.2.1.2.2.2.2.1 % 2 = 1)))
        else some .nop
      else if phase = 7 then none
      else if phase = 8 then some .nop
      else if phase = 9 then if bit < b - s then some (.readCat (k * b + bit)) else some .nop
      else if phase = 10 then none
      else if phase = 11 then
        if bit < b then
          some (.writeCat (k * b + bit) (decide (st.2.1.2.2.2.2.2.2.1 % 2 = 1)))
        else some .nop
      else if phase = 12 then some (.emitBit ansBit)
      else some .nop := rfl

theorem hcNext_eq (c : ℕ) (ℓFn ΔFn : ℕ → ℕ) (p : HCState × Option Bool) :
    hcNext c ℓFn ΔFn p =
      let st := p.1; let rep := p.2; let (n, b, s, _, q, t) := st.1
      let (phase, k, mGood, bit, val, pow2, cand, cnt) := st.2.1
      let mask := st.2.2.1; let ansBit := st.2.2.2.1; let useFree := st.2.2.2.2
      if phase = 0 then
        if rep.isSome then ((n + 1, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 1, 0, 0), [], false, false)
        else
          let L := Nat.log2 n + 1; let b' := c * L; let s' := L; let ℓ := ℓFn n; let d0 := ΔFn n
          let Δ' := if ℓ < d0 then ℓ else d0; let q' := (ℓ + Δ' - 1) / Δ'; let t' := (c + 1) * q'
          ((n, b', s', Δ', q', t'), (1, 0, 0, 0, 0, 1, 0, 0), [], false, false)
      else if phase = 1 then
        if k < t then
          if mGood < q then
            if bit < b then
              let val' := if rep.getD false then val + pow2 else val
              if bit + 1 < b then
                (st.1, (1, k, mGood, bit + 1, val', pow2 + pow2, 0, 0), mask, ansBit, useFree)
              else (st.1, (2, k, mGood, 0, val', 1, 0, 0), mask, ansBit, useFree)
            else (st.1, (2, k, mGood, 0, val, 1, 0, 0), mask, ansBit, useFree)
          else (st.1, (1, k + 1, mGood, 0, 0, 1, 0, 0), mask ++ [0], ansBit, useFree)
        else if mGood = q then (st.1, (7, 0, mGood, 0, 0, 1, 0, 0), mask, ansBit, false)
        else (st.1, (5, 0, mGood, 0, 0, 1, 0, 0), mask, ansBit, true)
      else if phase = 2 then
        if rep.getD false then
          (st.1, (1, k + 1, mGood + 1, 0, 0, 1, 0, 0), mask ++ [2], ansBit, useFree)
        else (st.1, (3, k, mGood, 0, val, 1, 0, 0), mask, ansBit, useFree)
      else if phase = 3 then
        if cand < val then
          let cnt' := if rep.getD false then cnt else cnt + 1
          (st.1, (3, k, mGood, 0, val, 1, cand + 1, cnt'), mask, ansBit, useFree)
        else (st.1, (4, k, mGood, 0, val, 1, 0, cnt), mask, ansBit, useFree)
      else if phase = 4 then
        if bit < b - s then
          (st.1, (4, k, mGood, bit + 1, val, 1, 0, cnt / 2), mask, ansBit, useFree)
        else (st.1, (1, k + 1, mGood, 0, 0, 1, 0, 0), mask ++ [1], ansBit, useFree)
      else if phase = 5 then
        if k < q then
          if rep.getD false then (st.1, (6, k, mGood, 0, cand, 1, 0, 0), mask, ansBit, useFree)
          else (st.1, (5, k, mGood, 0, 0, 1, cand + 1, 0), mask, ansBit, useFree)
        else (st.1, (7, 0, mGood, 0, 0, 1, 0, 0), mask, ansBit, useFree)
      else if phase = 6 then
        if bit < b then (st.1, (6, k, mGood, bit + 1, val / 2, 1, 0, 0), mask, ansBit, useFree)
        else (st.1, (5, k + 1, mGood, 0, 0, 1, 0, 0), mask, ansBit, useFree)
      else if phase = 7 then
        (st.1, (8, t, mGood, 0, 0, 1, 0, 0), mask, rep.getD false, useFree)
      else if phase = 8 then
        if 0 < k then
          let k' := k - 1
          if mask.getD k' 0 = 1 then (st.1, (9, k', mGood, 0, 0, 1, 0, 0), mask, ansBit, useFree)
          else (st.1, (8, k', mGood, 0, 0, 1, 0, 0), mask, ansBit, useFree)
        else (st.1, (12, 0, mGood, 0, 0, 1, 0, 0), mask, ansBit, useFree)
      else if phase = 9 then
        if bit < b - s then
          let val' := if rep.getD false then val + pow2 else val
          (st.1, (9, k, mGood, bit + 1, val', pow2 + pow2, 0, 0), mask, ansBit, useFree)
        else (st.1, (10, k, mGood, 0, val, 1, 0, 0), mask, ansBit, useFree)
      else if phase = 10 then
        if rep.getD false then
          (st.1, (10, k, mGood, 0, val, 1, cand + 1, cnt), mask, ansBit, useFree)
        else if cnt = val then (st.1, (11, k, mGood, 0, val, 1, cand, cnt), mask, ansBit, useFree)
        else (st.1, (10, k, mGood, 0, val, 1, cand + 1, cnt + 1), mask, ansBit, useFree)
      else if phase = 11 then
        if bit < b then
          (st.1, (11, k, mGood, bit + 1, val, 1, cand / 2, cnt), mask, ansBit, useFree)
        else (st.1, (8, k, mGood, 0, 0, 1, 0, 0), mask, ansBit, useFree)
      else if phase = 12 then (st.1, (13, 0, mGood, 0, 0, 1, 0, 0), mask, ansBit, useFree)
      else st := rfl

theorem hashCompMachine_eq (c : ℕ) (ℓFn ΔFn : ℕ → ℕ) :
    hashCompMachine c ℓFn ΔFn =
      { init := ((0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 1, 0, 0), [], false, false)
        stepOp := hcStepOp
        next := hcNext c ℓFn ΔFn
        halted := fun st => decide (st.2.1.1 = 13)
        qInit := hcQInit
        qMachine := hcQMachine
        qOut := fun r => r.2.1 } := rfl

end Papers.arxiv_2512_09374
