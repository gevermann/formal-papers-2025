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

public import Papers.arxiv_2512_09374.OneWayInPlace
public import Papers.arxiv_2512_09374.OracleCatalyticDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reusable `1way-inplaceFL` Gadgets and Auxiliary-Input Composition

This module builds a reusable library of `1way-inplaceFL` (`OneWayInPlaceFLWithAux`) transducers
used across the non-adaptive oracle catalytic logspace algorithms in `oracle.tex`:

* `oneWayInPlaceFLWithAux_id`: the identity (no-op) `1way-inplaceFL` transducer.
* `OneWayInPlaceLinearAux` and `OneWayInPlaceLinearAux.comp_logSpace`: composing any
  `ComputableInLogSpace` command extractor `h : List Bool → List Bool` whose output has length
  `O(log |aux|)` with any `OneWayInPlaceTM` whose workspace is linear in `|h aux|` yields a genuine
  `OneWayInPlaceFLWithAux` transform.
* `BlockOpCmd`, `encBlockCmd`, `applyBlockCmd`, `oneWayBlockOp`, and
  `oneWayInPlaceLinearAux_oneWayBlockOp`: a single 3-work-tape `OneWayInPlaceTM` executing
  no-op, window deletion/left-shift (`delWindow`, covering single-bit and chunk overwrites as well
  as Round-1 weight deletion), and exact inverse window insertion/right-shift (`insWindow`,
  covering Round-2 weight restoration).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

/-! ### 1. Identity `1way-inplaceFL` Machine -/

section OneWayId

/-- 0-work-tape `OneWayInPlaceTM` copying its shared tape unchanged left-to-right. -/
private def oneWayIdTM : OneWayInPlaceTM 0 Bool where
  q₀ := false
  tr q _ readSym _ :=
    if !q then
      { auxMove := 0, workTapes := fun i => i.elim0, state := some true,
        readMove := 1, ioWrite := none }
    else
      match readSym with
      | none =>
        { auxMove := 0, workTapes := fun i => i.elim0, state := none,
          readMove := 0, ioWrite := none }
      | some b =>
        { auxMove := 0, workTapes := fun i => i.elim0, state := some true,
          readMove := 1, ioWrite := some b }

/-- The identity transform `(aux, z) ↦ z` lies in `1way-inplaceFL`. -/
theorem oneWayInPlaceFLWithAux_id : OneWayInPlaceFLWithAux (fun p => p.2) := by
  refine ⟨fun _ => rfl, 0, Bool, inferInstance, oneWayIdTM, 0, fun p => p.2.length + 2, fun p => ?_⟩
  set orig : Fin p.2.length → Bool := fun i => p.2[i]
  have h0 : oneWayIdTM.run p.1 orig 1 =
      { state := some true, auxPos := 0, ioTape := orig, writePos := 0,
        readPos := ⟨1, by omega⟩, workTapes := fun i => i.elim0,
        workTapePos := fun i => i.elim0 } := by
    change oneWayIdTM.step (OneWayInPlaceCfg.init false p.1 orig) = _
    unfold oneWayIdTM; dsimp only [OneWayInPlaceTM.step_eq, OneWayInPlaceAction.apply_eq,
      OneWayInPlaceCfg.init_eq]
    ext
    · rfl
    · simp
    · rfl
    · rfl
    · simp [OneWayInPlaceCfg.clampReadPos_val]
    · rename_i i _ _; exact i.elim0
    · rename_i i; exact i.elim0
  have hloop : ∀ j (hj : j ≤ p.2.length), oneWayIdTM.run p.1 orig (j + 1) =
      { state := some true, auxPos := 0, ioTape := orig, writePos := ⟨j, by omega⟩,
        readPos := ⟨j + 1, by omega⟩, workTapes := fun i => i.elim0,
        workTapePos := fun i => i.elim0 } := by
    intro j hj
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      have hsucc : oneWayIdTM.run p.1 orig (j + 2) =
          oneWayIdTM.step (oneWayIdTM.run p.1 orig (j + 1)) :=
        Function.iterate_succ_apply' _ _ _
      rw [hsucc, ih (by omega)]
      unfold oneWayIdTM; dsimp only [OneWayInPlaceTM.step_eq]
      have hrs : ({
          state := some true, auxPos := 0, ioTape := orig,
          writePos := (⟨j, by omega⟩ : Fin (p.2.length + 1)),
          readPos := (⟨j + 1, by omega⟩ : Fin (p.2.length + 2)),
          workTapes := fun i : Fin 0 => i.elim0,
          workTapePos := fun i : Fin 0 => i.elim0 } :
          OneWayInPlaceCfg 0 Bool p.1 p.2.length).readSymbol = some (orig ⟨j, by omega⟩) := by
        dsimp only [OneWayInPlaceCfg.readSymbol_eq]
        have h1 : ¬ j + 1 ≤ j := by omega
        have h2 : j ≠ p.2.length := by omega
        simp [h1, h2]
      rw [hrs]
      dsimp only [OneWayInPlaceAction.apply_eq]
      have hlt : j < p.2.length := by omega
      ext
      · rfl
      · simp
      · rename_i idx
        simp only [hlt, ↓reduceDIte]
        by_cases he : idx = ⟨j, hlt⟩
        · subst he; simp
        · simp [Function.update_of_ne he]
      · simp [hlt]
      · simp [OneWayInPlaceCfg.clampReadPos_val, hlt]
      · rename_i i _ _; exact i.elim0
      · rename_i i; exact i.elim0
  have hfin : oneWayIdTM.run p.1 orig (p.2.length + 2) =
      { state := none, auxPos := 0, ioTape := orig, writePos := ⟨p.2.length, by omega⟩,
        readPos := ⟨p.2.length + 1, by omega⟩, workTapes := fun i => i.elim0,
        workTapePos := fun i => i.elim0 } := by
    have hsucc : oneWayIdTM.run p.1 orig (p.2.length + 2) =
        oneWayIdTM.step (oneWayIdTM.run p.1 orig (p.2.length + 1)) :=
      Function.iterate_succ_apply' _ _ _
    rw [hsucc, hloop p.2.length le_rfl]
    unfold oneWayIdTM; dsimp only [OneWayInPlaceTM.step_eq]
    have hrs : ({
        state := some true, auxPos := 0, ioTape := orig,
        writePos := (⟨p.2.length, by omega⟩ : Fin (p.2.length + 1)),
        readPos := (⟨p.2.length + 1, by omega⟩ : Fin (p.2.length + 2)),
        workTapes := fun i : Fin 0 => i.elim0,
        workTapePos := fun i : Fin 0 => i.elim0 } :
        OneWayInPlaceCfg 0 Bool p.1 p.2.length).readSymbol = none := by
      dsimp only [OneWayInPlaceCfg.readSymbol_eq]; simp
    rw [hrs]
    dsimp only [OneWayInPlaceAction.apply_eq]
    ext
    · rfl
    · simp
    · rfl
    · rfl
    · simp [OneWayInPlaceCfg.clampReadPos_val]
    · rename_i i _ _; exact i.elim0
    · rename_i i; exact i.elim0
  refine ⟨by rw [hfin], by rw [hfin], ?_, by simp [OneWayInPlaceTM.workSpace_eq]⟩
  rw [hfin]
  refine List.ext_getElem (by simp) fun i h1 h2 => by simp [orig]

/-- Convenience constructor for a `OneWayInPlaceRoundStep` that leaves the catalytic tape
unchanged and updates the work state via an `FL` function `stateFn`. -/
def mkNoOpRoundStep (stateFn : ((List Bool × List Bool) × (ℕ × Bool)) × List Bool → List Bool)
    (hstate : ComputableInLogSpace stateFn
      (encPair (encPair (encPair encBits encBits) (encPair encNat encBool)) encBits) encBits) :
    OneWayInPlaceRoundStep where
  tapeFn := fun p => p.2
  tape_oneWay := oneWayInPlaceFLWithAux_id
  stateFn := stateFn
  state_inLogSpace := hstate

end OneWayId

/-! ### 2. Auxiliary-Input Composition with `FL` Command Extractors -/

section LinearAuxComp

/-- A `1way-inplaceFL` transform whose workspace is bounded linearly in the auxiliary command length
`|aux| + 1`. Composing any such machine with an `FL` extractor producing an `O(log n)`-bit command
yields a standard `OneWayInPlaceFLWithAux` transform. -/
@[expose] def OneWayInPlaceLinearAux (g : List Bool × List Bool → List Bool) : Prop :=
  (∀ p, (g p).length = p.2.length) ∧
  ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : OneWayInPlaceTM k State)
    (c : ℕ) (t : List Bool × List Bool → ℕ),
    ∀ p : List Bool × List Bool,
      let orig : Fin p.2.length → Bool := fun i => p.2[i]
      let final := M.run p.1 orig (t p)
      final.state = none ∧
      final.writePos.val = p.2.length ∧
      List.ofFn final.ioTape = g p ∧
      M.workSpace (OneWayInPlaceCfg.init M.q₀ p.1 orig) (t p) ≤ c * (p.1.length + 1)

private inductive CompOWState (StateH StateG : Type*)
  | init
  | simH (q : StateH)
  | rewindStart
  | rewindBuf
  | simG (q : StateG) (atRight : Bool)

private instance {StateH StateG : Type*} [Finite StateH] [Finite StateG] :
    Finite (CompOWState StateH StateG) := by
  let f : CompOWState StateH StateG → Option (Option (Option (StateH ⊕ (StateG × Bool)))) :=
    fun s => match s with
      | .init => none
      | .rewindStart => some none
      | .rewindBuf => some (some none)
      | .simH q => some (some (some (Sum.inl q)))
      | .simG q r => some (some (some (Sum.inr (q, r))))
  have hfin : Function.Injective f := by
    intro a b hab
    cases a <;> cases b <;> simp only [f, Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, reduceCtorEq] at hab ⊢
    · exact congrArg _ hab
    · rcases hab with ⟨rfl, rfl⟩; rfl
  exact Finite.of_injective f hfin

private def compBufStep (bufSym : Option Bool) (atRight : Bool) (mv : SignType) :
    SignType × Bool :=
  match bufSym with
  | some _ =>
    match mv with
    | 0 => (0, atRight)
    | -1 => (-1, false)
    | 1 => (1, true)
  | none =>
    if atRight then
      match mv with
      | -1 => (-1, false)
      | _ => (0, true)
    else
      match mv with
      | 1 => (1, true)
      | _ => (0, false)

private noncomputable def compOWTM {kH kG : ℕ} {StateH StateG : Type*}
    (Mh : MultiTapeTM kH Bool StateH) (Mg : OneWayInPlaceTM kG StateG) :
    OneWayInPlaceTM (kH + 1 + kG) (CompOWState StateH StateG) where
  q₀ := .init
  tr st auxSym readSym wSyms :=
    match st with
    | .init =>
      { auxMove := 1
        workTapes := fun i => if i.val = kH then (none, 1) else (none, 0)
        state := some (.simH Mh.q₀)
        readMove := 0
        ioWrite := none }
    | .simH q =>
      let actH := Mh.tr q auxSym (fun i : Fin kH => wSyms ⟨i.val, by omega⟩)
      { auxMove := actH.inputTape
        workTapes := fun i =>
          if hi : i.val < kH then actH.workTapes ⟨i.val, hi⟩
          else if i.val = kH then
            match actH.output with
            | none => (none, 0)
            | some b => (some (some b), 1)
          else (none, 0)
        state := some (match actH.state with | none => .rewindStart | some q' => .simH q')
        readMove := 0
        ioWrite := none }
    | .rewindStart =>
      { auxMove := 0
        workTapes := fun i => if i.val = kH then (none, -1) else (none, 0)
        state := some .rewindBuf
        readMove := 0
        ioWrite := none }
    | .rewindBuf =>
      match wSyms ⟨kH, by omega⟩ with
      | some _ =>
        { auxMove := 0
          workTapes := fun i => if i.val = kH then (none, -1) else (none, 0)
          state := some .rewindBuf
          readMove := 0
          ioWrite := none }
      | none =>
        { auxMove := 0
          workTapes := fun _ => (none, 0)
          state := some (.simG Mg.q₀ false)
          readMove := 0
          ioWrite := none }
    | .simG q atRight =>
      let bufSym := wSyms ⟨kH, by omega⟩
      let wSymsG : Fin kG → Option Bool := fun j => wSyms ⟨kH + 1 + j.val, by omega⟩
      let actG := Mg.tr q bufSym readSym wSymsG
      let bm := compBufStep bufSym atRight actG.auxMove
      { auxMove := 0
        workTapes := fun i =>
          if _hi : i.val < kH then (none, 0)
          else if _he : i.val = kH then (none, bm.1)
          else actG.workTapes ⟨i.val - (kH + 1), by omega⟩
        state := actG.state.map (fun q' => .simG q' bm.2)
        readMove := actG.readMove
        ioWrite := actG.ioWrite }

private theorem auxSymbol_eq_inputSymbol {k kH p : ℕ} {StateH State : Type*} {aux : List Bool}
    (cfg : OneWayInPlaceCfg k State aux p) (cfgH : Turing.Cfg kH Bool StateH aux)
    (hpos : cfg.auxPos = cfgH.inputPos) :
    cfg.auxSymbol = cfgH.inputSymbol := by
  unfold Cfg.inputSymbol; dsimp only [OneWayInPlaceCfg.auxSymbol_eq]
  have hval : cfg.auxPos.val = cfgH.inputPos.val := congrArg Fin.val hpos
  have h0_iff : cfg.auxPos.val = 0 ↔ cfgH.inputPos = 0 := by
    rw [hval]; exact ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
  by_cases h0 : cfgH.inputPos = 0
  · simp [h0, h0_iff.mpr h0]
  · have h0' : cfg.auxPos.val ≠ 0 := mt h0_iff.mp h0
    by_cases hhi : cfgH.inputPos.val = aux.length + 1
    · simp [h0, hhi, hval]
    · have hhi' : cfg.auxPos.val ≠ aux.length + 1 := by omega
      have hidx : cfg.auxPos.val - 1 = cfgH.inputPos.val - 1 := by omega
      simp only [h0, h0', hhi, hhi', ↓reduceDIte, hidx]

private theorem compBufStep_spec {L : ℕ} (pos : Fin (L + 2)) (atRight : Bool) (mv : SignType)
    (h0 : pos.val = 0 → atRight = false) (hhi : pos.val = L + 1 → atRight = true)
    (bufSym : Option Bool)
    (hsym : bufSym = none ↔ pos.val = 0 ∨ pos.val = L + 1) :
    let bm := compBufStep bufSym atRight mv
    ((pos.val : ℤ) + (bm.1.cast : ℤ) = ((Turing.moveInputPos pos mv).val : ℤ)) ∧
    ((Turing.moveInputPos pos mv).val = 0 → bm.2 = false) ∧
    ((Turing.moveInputPos pos mv).val = L + 1 → bm.2 = true) := by
  have hlt := pos.isLt
  have hcz : (SignType.zero.cast : ℤ) = 0 := rfl
  have hcn : (SignType.neg.cast : ℤ) = -1 := rfl
  have hcp : (SignType.pos.cast : ℤ) = 1 := rfl
  unfold compBufStep Turing.moveInputPos
  cases hbs : bufSym with
  | some b =>
    have hne : ¬ (pos.val = 0 ∨ pos.val = L + 1) := by
      intro h; have := hsym.mpr h; rw [hbs] at this; exact absurd this (by simp)
    cases mv with
    | zero =>
      simp only [hcz, add_zero, Int.toNat_natCast, hlt, ↓reduceDIte]
      exact ⟨rfl, fun h => absurd (Or.inl h) hne, fun h => absurd (Or.inr h) hne⟩
    | neg =>
      have h1 : ((pos.val : ℤ) + -1).toNat = pos.val - 1 := by omega
      have h2 : pos.val - 1 < L + 2 := by omega
      simp only [show ((-1 : SignType).cast : ℤ) = -1 from rfl, hcn, h1, h2, ↓reduceDIte]
      exact ⟨by omega, fun _ => by simp, fun h => by omega⟩
    | pos =>
      have h1 : ((pos.val : ℤ) + 1).toNat = pos.val + 1 := by omega
      have h2 : pos.val + 1 < L + 2 := by omega
      simp only [show ((1 : SignType).cast : ℤ) = 1 from rfl, hcp, h1, h2, ↓reduceDIte]
      exact ⟨by omega, fun h => by omega, fun _ => by simp⟩
  | none =>
    have hbd : pos.val = 0 ∨ pos.val = L + 1 := hsym.mp hbs
    rcases hbd with hpos0 | hposhi
    · have har : atRight = false := h0 hpos0
      simp only [har, Bool.false_eq_true, ↓reduceIte]
      cases mv with
      | zero =>
        simp only [show ((0 : SignType).cast : ℤ) = 0 from rfl, hcz, hpos0, Nat.cast_zero,
          add_zero, Int.toNat_zero, Nat.zero_lt_succ, ↓reduceDIte]
        exact ⟨by simp, fun _ => by simp, fun h => by omega⟩
      | neg =>
        have h1 : (-1 : ℤ).toNat = 0 := rfl
        simp only [show ((0 : SignType).cast : ℤ) = 0 from rfl, hcn, hpos0, Nat.cast_zero,
          add_zero, zero_add, h1, Nat.zero_lt_succ, ↓reduceDIte]
        exact ⟨by simp, fun _ => by simp, fun h => by omega⟩
      | pos =>
        have h1 : (1 : ℤ).toNat = 1 := rfl
        have h2 : 1 < L + 2 := by omega
        simp only [show ((1 : SignType).cast : ℤ) = 1 from rfl, hcp, hpos0, Nat.cast_zero,
          zero_add, h1, h2, ↓reduceDIte]
        exact ⟨by simp, fun h => by omega, fun _ => by simp⟩
    · have har : atRight = true := hhi hposhi
      simp only [har, ↓reduceIte]
      cases mv with
      | zero =>
        simp only [show ((0 : SignType).cast : ℤ) = 0 from rfl, hcz, hposhi, add_zero,
          Int.toNat_natCast, Nat.lt_succ_self, ↓reduceDIte]
        exact ⟨by simp, fun h => by omega, fun _ => by simp⟩
      | pos =>
        have h1 : (((L + 1 : ℕ) : ℤ) + 1).toNat = L + 2 := by omega
        simp only [show ((0 : SignType).cast : ℤ) = 0 from rfl, hcp, hposhi, add_zero, h1,
          Nat.lt_irrefl, ↓reduceDIte]
        exact ⟨by simp, fun h => by omega, fun _ => by simp⟩
      | neg =>
        have h1 : (((L + 1 : ℕ) : ℤ) + -1).toNat = L := by omega
        have h2 : L < L + 2 := by omega
        simp only [show ((-1 : SignType).cast : ℤ) = -1 from rfl, hcn, hposhi, h1, h2, ↓reduceDIte]
        exact ⟨by omega, fun _ => by simp, fun h => by omega⟩

/-- Composing a logspace command extractor `h` with output length `O(log |aux|)` and a linear-aux
`OneWayInPlaceTM` yields a `1way-inplaceFL` transform (`OneWayInPlaceFLWithAux`). -/
theorem OneWayInPlaceLinearAux.comp_logSpace {h : List Bool → List Bool}
    {g : List Bool × List Bool → List Bool} {ch : ℕ}
    (hh : ComputableInLogSpace h encBits encBits)
    (hlen : ∀ aux, (h aux).length ≤ ch * (Nat.log2 aux.length + 1))
    (hg : OneWayInPlaceLinearAux g) :
    OneWayInPlaceFLWithAux (fun p => g (h p.1, p.2)) := by
  classical
  obtain ⟨tH, cH, kH, StateH, _, Mh, hMh⟩ := hh
  obtain ⟨hgLen, kG, StateG, _, Mg, cG, tG, hMg⟩ := hg
  let M := compOWTM Mh Mg
  have hEx : ∀ aux : List Bool, ∃ u, (Mh.runFrom (Mh.initCfg aux) u).state = none :=
    fun aux => ⟨tH aux, runsInTime_iff_halted.mp (hMh aux).2.1⟩
  let uH_of (aux : List Bool) : ℕ := Nat.find (hEx aux)
  let tTot (p : List Bool × List Bool) : ℕ :=
    1 + uH_of p.1 + 1 + ((h p.1).length + 1) + tG (h p.1, p.2)
  refine ⟨fun p => hgLen (h p.1, p.2), kH + 1 + kG, CompOWState StateH StateG, inferInstance,
    M, cH + (cG + 1) * ch + cG + 3, tTot, fun p => ?_⟩
  set aux := p.1
  set z := p.2
  set orig : Fin z.length → Bool := fun i => z[i]
  set uH := uH_of aux
  have huH_halt : (Mh.runFrom (Mh.initCfg aux) uH).state = none := Nat.find_spec (hEx aux)
  have huH_min : ∀ r < uH, (Mh.runFrom (Mh.initCfg aux) r).state ≠ none := fun r hr =>
    Nat.find_min (hEx aux) hr
  have huH_out : (Mh.runFrom (Mh.initCfg aux) uH).output = h aux := by
    obtain ⟨t', ht'halt, ht'out⟩ := (hMh aux).1
    have hstay : ∀ d, Mh.runFrom (Mh.initCfg aux) (uH + d) = Mh.runFrom (Mh.initCfg aux) uH := by
      intro d; induction d with
      | zero => rfl
      | succ d ih =>
        rw [← Nat.add_assoc, MultiTapeTM.runFrom_succ, ih]
        exact MultiTapeTM.step_of_halt huH_halt
    have hle : uH ≤ t' := Nat.find_min' (hEx aux) ht'halt
    have heq : Mh.runFrom (Mh.initCfg aux) t' = Mh.runFrom (Mh.initCfg aux) uH := by
      rw [← Nat.add_sub_of_le hle]; exact hstay _
    rw [← heq]
    exact ht'out
  let bufContent (l : List Bool) (pos : ℤ) : Option Bool :=
    if h1 : 1 ≤ pos ∧ pos ≤ l.length then some (l[(pos - 1).toNat]'(by omega)) else none
  -- Step 1: `.init` → `.simH Mh.q₀`.
  have hinit1 : M.run aux orig 1 =
      { state := some (.simH Mh.q₀)
        auxPos := ⟨1, by omega⟩
        ioTape := orig
        writePos := 0
        readPos := 0
        workTapes := fun _ _ => none
        workTapePos := fun i => if i.val = kH then 1 else 0 } := by
    change M.step (OneWayInPlaceCfg.init .init aux orig) = _
    unfold M compOWTM; dsimp only [OneWayInPlaceTM.step_eq, OneWayInPlaceAction.apply_eq,
      OneWayInPlaceCfg.init_eq]
    ext
    · rfl
    · simp [Turing.moveInputPos]
    · rfl
    · rfl
    · simp [OneWayInPlaceCfg.clampReadPos_val]
    · rename_i i x b; by_cases hi : i.val = kH <;> simp [hi]
    · rename_i i; by_cases hi : i.val = kH <;> simp [hi]
  -- Phase 1: lockstep simulation of `Mh` for `r = 0 .. uH`.
  have hsimH : ∀ r ≤ uH,
      let cfgH := Mh.runFrom (Mh.initCfg aux) r
      let cfgM := M.run aux orig (1 + r)
      cfgM.state = some (match cfgH.state with | none => .rewindStart | some q => .simH q) ∧
      cfgM.auxPos = cfgH.inputPos ∧
      cfgM.ioTape = orig ∧
      cfgM.writePos = 0 ∧
      cfgM.readPos = 0 ∧
      (∀ i : Fin kH, cfgM.workTapes ⟨i.val, by omega⟩ = cfgH.workTapes i ∧
        cfgM.workTapePos ⟨i.val, by omega⟩ = cfgH.workTapePos i) ∧
      cfgM.workTapes ⟨kH, by omega⟩ = bufContent cfgH.output ∧
      cfgM.workTapePos ⟨kH, by omega⟩ = (cfgH.output.length : ℤ) + 1 ∧
      (∀ j : Fin kG, cfgM.workTapes ⟨kH + 1 + j.val, by omega⟩ = (fun _ => none) ∧
        cfgM.workTapePos ⟨kH + 1 + j.val, by omega⟩ = 0) := by
    intro r hr
    induction r with
    | zero =>
      dsimp only
      rw [show M.run aux orig (1 + 0) = M.run aux orig 1 from rfl, hinit1]
      refine ⟨rfl, by simp [MultiTapeTM.runFrom, MultiTapeNTM.initCfg, Cfg.init], rfl, rfl, rfl,
        fun i => ?_, ?_, ?_, fun j => ?_⟩
      · exact ⟨by simp [MultiTapeTM.runFrom, MultiTapeNTM.initCfg, Cfg.init],
          by simp [show i.val ≠ kH by omega, MultiTapeTM.runFrom, MultiTapeNTM.initCfg, Cfg.init]⟩
      · funext pos
        unfold bufContent
        have hlen0 : (Mh.runFrom (Mh.initCfg aux) 0).output.length = 0 := by
          simp [MultiTapeTM.runFrom, MultiTapeNTM.initCfg, Cfg.init]
        split_ifs with h1
        · rw [hlen0] at h1; omega
        · rfl
      · simp [MultiTapeTM.runFrom, MultiTapeNTM.initCfg, Cfg.init]
      · exact ⟨rfl, by simp [show kH + 1 + j.val ≠ kH by omega]⟩
    | succ r ih =>
      obtain ⟨hst, haux, hio, hwp, hrp, hwH, hbufT, hbufP, hwG⟩ := ih (by omega)
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (huH_min r (by omega))
      have hsuccM : M.run aux orig (1 + (r + 1)) = M.step (M.run aux orig (1 + r)) :=
        Function.iterate_succ_apply' _ _ _
      have hsuccH : Mh.runFrom (Mh.initCfg aux) (r + 1) =
          Mh.step (Mh.runFrom (Mh.initCfg aux) r) :=
        MultiTapeTM.runFrom_succ _ _
      rw [hsuccM, hsuccH, MultiTapeTM.step_of_state hq]
      rw [hq] at hst
      set cfgM := M.run aux orig (1 + r)
      have hauxS : cfgM.auxSymbol = (Mh.runFrom (Mh.initCfg aux) r).inputSymbol :=
        auxSymbol_eq_inputSymbol _ _ haux
      have hwS : (fun i : Fin kH => cfgM.workTapes ⟨i.val, by omega⟩
            (cfgM.workTapePos ⟨i.val, by omega⟩)) =
          (Mh.runFrom (Mh.initCfg aux) r).workTapeSymbols := by
        funext i; rw [(hwH i).1, (hwH i).2]; rfl
      dsimp only [OneWayInPlaceTM.step_eq]
      rw [hst, hauxS]
      dsimp only [M, compOWTM]
      rw [hwS]
      set actH := Mh.tr q (Mh.runFrom (Mh.initCfg aux) r).inputSymbol
        (Mh.runFrom (Mh.initCfg aux) r).workTapeSymbols
      unfold Action.apply; dsimp only [OneWayInPlaceAction.apply_eq]
      refine ⟨rfl, by rw [haux], hio, hwp, ?_, fun i => ?_, ?_, ?_, fun j => ?_⟩
      · rw [hwp, hrp]; ext; simp [OneWayInPlaceCfg.clampReadPos_val]
      · have hilt : i.val < kH := i.isLt
        have hfeq : (⟨i.val, hilt⟩ : Fin kH) = i := Fin.ext rfl
        simp only [hilt, ↓reduceDIte, hfeq, (hwH i).1, (hwH i).2]
        exact ⟨by cases (actH.workTapes i).1 <;> rfl, trivial⟩
      · funext pos
        have hnk : ¬ kH < kH := Nat.lt_irrefl kH
        simp only [hnk, ↓reduceDIte, ↓reduceIte, hbufT, hbufP]
        cases actH.output with
        | none => simp only [Option.toList_none, List.append_nil]
        | some b =>
          dsimp only
          simp only [Option.toList_some]
          by_cases heq : pos = ((Mh.runFrom (Mh.initCfg aux) r).output.length : ℤ) + 1
          · subst heq
            rw [Function.update_self]
            unfold bufContent
            have h1 : 1 ≤ ((Mh.runFrom (Mh.initCfg aux) r).output.length : ℤ) + 1 ∧
                ((Mh.runFrom (Mh.initCfg aux) r).output.length : ℤ) + 1 ≤
                  ((Mh.runFrom (Mh.initCfg aux) r).output ++ [b]).length := by
              simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
              omega
            rw [dite_eq_left h1]
            congr 1
            have hidx : (((Mh.runFrom (Mh.initCfg aux) r).output.length : ℤ) + 1 - 1).toNat =
                (Mh.runFrom (Mh.initCfg aux) r).output.length := by omega
            simp only [hidx, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
          · rw [Function.update_of_ne heq]
            unfold bufContent
            by_cases h1 : 1 ≤ pos ∧ pos ≤ (Mh.runFrom (Mh.initCfg aux) r).output.length
            · have h2 : 1 ≤ pos ∧
                  pos ≤ ((Mh.runFrom (Mh.initCfg aux) r).output ++ [b]).length := by
                simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
                omega
              rw [dite_eq_left h1, dite_eq_left h2]
              congr 1
              rw [List.getElem_append_left (by omega)]
            · have h2 : ¬ (1 ≤ pos ∧
                  pos ≤ ((Mh.runFrom (Mh.initCfg aux) r).output ++ [b]).length) := by
                simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
                omega
              rw [dite_eq_right h1, dite_eq_right h2]
      · have hnk : ¬ kH < kH := Nat.lt_irrefl kH
        simp only [hnk, ↓reduceDIte, ↓reduceIte, hbufP]
        cases actH.output with
        | none => simp only [Option.toList_none, List.append_nil]; exact add_zero _
        | some b =>
          simp only [Option.toList_some, List.length_append, List.length_singleton, Nat.cast_add,
            Nat.cast_one]
          have h1 : ((1 : SignType).cast : ℤ) = 1 := rfl
          rw [h1]
      · have hnk1 : ¬ kH + 1 + j.val < kH := by omega
        have hnk2 : kH + 1 + j.val ≠ kH := by omega
        simp only [hnk1, ↓reduceDIte, hnk2, ↓reduceIte, (hwG j).1, (hwG j).2]
        exact ⟨trivial, add_zero _⟩
  -- Phase 2: rewind `buf` tape from `(h aux).length + 1` down to `0`.
  set t1 := 1 + uH
  have ht1_spec := hsimH uH le_rfl
  dsimp only at ht1_spec
  rw [huH_halt, huH_out] at ht1_spec
  dsimp only at ht1_spec
  set L := (h aux).length
  have hrew : ∀ d ≤ L + 1,
      let cfgM := M.run aux orig (t1 + 1 + d)
      cfgM.state = some (if d = L + 1 then .simG Mg.q₀ false else .rewindBuf) ∧
      cfgM.ioTape = orig ∧
      cfgM.writePos = 0 ∧
      cfgM.readPos = 0 ∧
      (∀ i : Fin kH, cfgM.workTapePos ⟨i.val, by omega⟩ =
        (Mh.runFrom (Mh.initCfg aux) uH).workTapePos i) ∧
      cfgM.workTapes ⟨kH, by omega⟩ = bufContent (h aux) ∧
      cfgM.workTapePos ⟨kH, by omega⟩ = (if d = L + 1 then 0 else ((L - d : ℕ) : ℤ)) ∧
      (∀ j : Fin kG, cfgM.workTapes ⟨kH + 1 + j.val, by omega⟩ = (fun _ => none) ∧
        cfgM.workTapePos ⟨kH + 1 + j.val, by omega⟩ = 0) := by
    intro d hd
    induction d with
    | zero =>
      have hsucc : M.run aux orig (t1 + 1 + 0) = M.step (M.run aux orig t1) :=
        Function.iterate_succ_apply' _ _ _
      rw [hsucc]
      set cfg1 := M.run aux orig t1
      dsimp only [OneWayInPlaceTM.step_eq]
      rw [ht1_spec.1]
      dsimp only [M, compOWTM]
      dsimp only [OneWayInPlaceAction.apply_eq]
      refine ⟨by simp, ht1_spec.2.2.1, ht1_spec.2.2.2.1, ?_, fun i => ?_, ?_, ?_, fun j => ?_⟩
      · rw [ht1_spec.2.2.2.1, ht1_spec.2.2.2.2.1]
        ext; simp [OneWayInPlaceCfg.clampReadPos_val]
      · simp [show i.val ≠ kH by omega, (ht1_spec.2.2.2.2.2.1 i).2]
      · simp [ht1_spec.2.2.2.2.2.2.1]
      · have hbufP1 : cfg1.workTapePos ⟨kH, by omega⟩ = (L : ℤ) + 1 := ht1_spec.2.2.2.2.2.2.2.1
        rw [ite_eq_left rfl, hbufP1]
        have h0ne : (0 : ℕ) ≠ L + 1 := by omega
        have hcn : ((-1 : SignType).cast : ℤ) = -1 := rfl
        simp only [h0ne, ↓reduceIte, Nat.sub_zero]
        rw [hcn]; omega
      · simp [show kH + 1 + j.val ≠ kH by omega,
          (ht1_spec.2.2.2.2.2.2.2.2 j).1, (ht1_spec.2.2.2.2.2.2.2.2 j).2]
    | succ d ih =>
      obtain ⟨hst, hio, hwp, hrp, hwH, hbufT, hbufP, hwG⟩ := ih (by omega)
      have hdne : d ≠ L + 1 := by omega
      simp only [hdne, ↓reduceIte] at hst hbufP
      have hsucc : M.run aux orig (t1 + 1 + (d + 1)) = M.step (M.run aux orig (t1 + 1 + d)) :=
        Function.iterate_succ_apply' _ _ _
      rw [hsucc]
      set cfgD := M.run aux orig (t1 + 1 + d)
      dsimp only [OneWayInPlaceTM.step_eq]
      rw [hst]
      dsimp only [M, compOWTM]
      rw [hbufT, hbufP]
      by_cases hdL : d = L
      · subst hdL
        have hbuf0 : bufContent (h aux) ((L - L : ℕ) : ℤ) = none := by
          unfold bufContent; simp
        rw [hbuf0]
        dsimp only [OneWayInPlaceAction.apply_eq]
        refine ⟨by simp, hio, hwp, ?_, fun i => ?_, ?_, ?_, fun j => ?_⟩
        · rw [hwp, hrp]; ext; simp [OneWayInPlaceCfg.clampReadPos_val]
        · simp [hwH i]
        · simp [hbufT]
        · simp [hbufP]
        · simp [(hwG j).1, (hwG j).2]
      · have hpos1 : 1 ≤ ((L - d : ℕ) : ℤ) ∧ ((L - d : ℕ) : ℤ) ≤ (h aux).length := by
          dsimp only [L]; omega
        have hbufSome : bufContent (h aux) ((L - d : ℕ) : ℤ) =
            some ((h aux)[(((L - d : ℕ) : ℤ) - 1).toNat]'(by
              dsimp only [L] at hpos1 ⊢; omega)) := by
          unfold bufContent; rw [dite_eq_left hpos1]
        rw [hbufSome]
        dsimp only [OneWayInPlaceAction.apply_eq]
        refine ⟨by simp only [show d + 1 ≠ L + 1 by omega, ↓reduceIte], hio, hwp, ?_, fun i => ?_,
          ?_, ?_, fun j => ?_⟩
        · rw [hwp, hrp]; ext; simp [OneWayInPlaceCfg.clampReadPos_val]
        · simp [show i.val ≠ kH by omega, hwH i]
        · simp [hbufT]
        · simp only [↓reduceIte, hbufP, show d + 1 ≠ L + 1 by omega]
          have hcn : ((-1 : SignType).cast : ℤ) = -1 := rfl
          rw [hcn]; omega
        · simp [show kH + 1 + j.val ≠ kH by omega, (hwG j).1, (hwG j).2]
  -- Phase 3: lockstep simulation of `Mg` for `s = 0 .. tG (h aux, z)`.
  set t2 := t1 + 1 + (L + 1)
  have ht2_spec := hrew (L + 1) le_rfl
  simp only [↓reduceIte] at ht2_spec
  have hsimG : ∀ s : ℕ,
      let cfgG := Mg.run (h aux) orig s
      let cfgM := M.run aux orig (t2 + s)
      (∃ atRight : Bool,
        cfgM.state = cfgG.state.map (fun q => .simG q atRight) ∧
        (cfgG.auxPos.val = 0 → atRight = false) ∧
        (cfgG.auxPos.val = L + 1 → atRight = true)) ∧
      cfgM.ioTape = cfgG.ioTape ∧
      cfgM.writePos = cfgG.writePos ∧
      cfgM.readPos = cfgG.readPos ∧
      (∀ i : Fin kH, cfgM.workTapePos ⟨i.val, by omega⟩ =
        (Mh.runFrom (Mh.initCfg aux) uH).workTapePos i) ∧
      cfgM.workTapes ⟨kH, by omega⟩ = bufContent (h aux) ∧
      cfgM.workTapePos ⟨kH, by omega⟩ = (cfgG.auxPos.val : ℤ) ∧
      (∀ j : Fin kG, cfgM.workTapes ⟨kH + 1 + j.val, by omega⟩ = cfgG.workTapes j ∧
        cfgM.workTapePos ⟨kH + 1 + j.val, by omega⟩ = cfgG.workTapePos j) := by
    intro s
    induction s with
    | zero =>
      dsimp only
      rw [show M.run aux orig (t2 + 0) = M.run aux orig t2 from rfl]
      exact ⟨⟨false, ht2_spec.1, fun _ => rfl, fun h => by
          simp [OneWayInPlaceTM.run_eq, OneWayInPlaceTM.runFrom_eq, OneWayInPlaceCfg.init_eq] at h⟩,
        ht2_spec.2.1, ht2_spec.2.2.1, ht2_spec.2.2.2.1, ht2_spec.2.2.2.2.1,
        ht2_spec.2.2.2.2.2.1, ht2_spec.2.2.2.2.2.2.1, ht2_spec.2.2.2.2.2.2.2⟩
    | succ s ih =>
      obtain ⟨⟨atRight, hst, h0, hhi⟩, hio, hwp, hrp, hwH, hbufT, hbufP, hwG⟩ := ih
      have hsuccM : M.run aux orig (t2 + (s + 1)) = M.step (M.run aux orig (t2 + s)) :=
        Function.iterate_succ_apply' _ _ _
      have hsuccG : Mg.run (h aux) orig (s + 1) = Mg.step (Mg.run (h aux) orig s) :=
        Function.iterate_succ_apply' _ _ _
      rw [hsuccM, hsuccG]
      cases hqG : (Mg.run (h aux) orig s).state with
      | none =>
        rw [hqG] at hst
        simp only [Option.map_none] at hst
        rw [OneWayInPlaceTM.step_of_halted M hst, OneWayInPlaceTM.step_of_halted Mg hqG]
        exact ⟨⟨atRight, by simp [hst, hqG], h0, hhi⟩, hio, hwp, hrp, hwH, hbufT, hbufP, hwG⟩
      | some qG =>
        rw [hqG] at hst
        simp only [Option.map_some] at hst
        set cfgM := M.run aux orig (t2 + s)
        have hbufSym : cfgM.workTapes ⟨kH, by omega⟩ (cfgM.workTapePos ⟨kH, by omega⟩) =
            (Mg.run (h aux) orig s).auxSymbol := by
          rw [hbufT, hbufP]
          unfold bufContent; dsimp only [OneWayInPlaceCfg.auxSymbol_eq]
          have hlt := (Mg.run (h aux) orig s).auxPos.isLt
          by_cases hz : (Mg.run (h aux) orig s).auxPos.val = 0
          · simp [hz]
          · by_cases htop : (Mg.run (h aux) orig s).auxPos.val = L + 1
            · simp [htop, L]
            · have h1 : 1 ≤ ((Mg.run (h aux) orig s).auxPos.val : ℤ) ∧
                  ((Mg.run (h aux) orig s).auxPos.val : ℤ) ≤ (h aux).length := by
                dsimp only [L] at htop; omega
              have htop' : (Mg.run (h aux) orig s).auxPos.val ≠ (h aux).length + 1 := htop
              have hidx_eq : (((Mg.run (h aux) orig s).auxPos.val : ℤ) - 1).toNat =
                  (Mg.run (h aux) orig s).auxPos.val - 1 := by omega
              rw [dite_eq_left h1, dite_eq_right hz, dite_eq_right htop']
              simp only [hidx_eq]
        have hreadS : cfgM.readSymbol = (Mg.run (h aux) orig s).readSymbol := by
          simp only [OneWayInPlaceCfg.readSymbol_eq, hio, hwp, hrp]
        have hwSG : (fun j : Fin kG => cfgM.workTapes ⟨kH + 1 + j.val, by omega⟩
              (cfgM.workTapePos ⟨kH + 1 + j.val, by omega⟩)) =
            (fun j : Fin kG => (Mg.run (h aux) orig s).workTapes j
              ((Mg.run (h aux) orig s).workTapePos j)) := by
          funext j; rw [(hwG j).1, (hwG j).2]
        dsimp only [OneWayInPlaceTM.step_eq]
        rw [hst, hqG]
        dsimp only [M, compOWTM]
        rw [hbufSym, hreadS, hwSG]
        set actG := Mg.tr qG (Mg.run (h aux) orig s).auxSymbol (Mg.run (h aux) orig s).readSymbol
          (fun j => (Mg.run (h aux) orig s).workTapes j ((Mg.run (h aux) orig s).workTapePos j))
        have hsym_iff : (Mg.run (h aux) orig s).auxSymbol = none ↔
            (Mg.run (h aux) orig s).auxPos.val = 0 ∨
            (Mg.run (h aux) orig s).auxPos.val = L + 1 := by
          dsimp only [OneWayInPlaceCfg.auxSymbol_eq]
          by_cases hz : (Mg.run (h aux) orig s).auxPos.val = 0
          · simp [hz]
          · by_cases htop : (Mg.run (h aux) orig s).auxPos.val = L + 1
            · simp [htop, L]
            · simp [hz, htop, L]
        have hbm := compBufStep_spec (Mg.run (h aux) orig s).auxPos atRight actG.auxMove
          h0 hhi (Mg.run (h aux) orig s).auxSymbol hsym_iff
        dsimp only [OneWayInPlaceAction.apply_eq]
        refine ⟨⟨(compBufStep (Mg.run (h aux) orig s).auxSymbol atRight actG.auxMove).2,
            rfl, hbm.2.1, hbm.2.2⟩,
          by simp only [hio, hwp], by simp only [hwp], by simp only [hwp, hrp],
          fun i => ?_, ?_, ?_, fun j => ?_⟩
        · simp [i.isLt, hwH i]
        · simp [hbufT]
        · have hnk : ¬ kH < kH := Nat.lt_irrefl kH
          simp only [hnk, ↓reduceDIte, hbufP]
          exact hbm.1
        · have hnk1 : ¬ kH + 1 + j.val < kH := by omega
          have hnk2 : kH + 1 + j.val ≠ kH := by omega
          have hsub : kH + 1 + j.val - (kH + 1) = j.val := by omega
          simp only [hnk1, ↓reduceDIte, hnk2]
          have hfin : (⟨kH + 1 + j.val - (kH + 1), by omega⟩ : Fin kG) = j := Fin.ext hsub
          rw [hfin, (hwG j).1, (hwG j).2]
          exact ⟨rfl, rfl⟩
  -- Combine halting, output, and total workspace bound.
  have hGfin := hMg (h aux, z)
  have hMfin := hsimG (tG (h aux, z))
  have htTot_eq : tTot p = t2 + tG (h aux, z) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [htTot_eq]
    obtain ⟨_, hst, -, -⟩ := hMfin.1
    rw [hst, hGfin.1]; rfl
  · rw [htTot_eq, hMfin.2.2.1]; exact hGfin.2.1
  · rw [htTot_eq, hMfin.2.1]; exact hGfin.2.2.1
  · -- Workspace bound: sum over `kH` tapes + buffer tape + `kG` tapes.
    rw [htTot_eq]
    have hsplit : M.workSpace (OneWayInPlaceCfg.init M.q₀ aux orig) (t2 + tG (h aux, z)) =
        (∑ i : Fin kH, (M.visitedByTape (OneWayInPlaceCfg.init M.q₀ aux orig)
          (t2 + tG (h aux, z)) ⟨i.val, by omega⟩).card) +
        (M.visitedByTape (OneWayInPlaceCfg.init M.q₀ aux orig)
          (t2 + tG (h aux, z)) ⟨kH, by omega⟩).card +
        (∑ j : Fin kG, (M.visitedByTape (OneWayInPlaceCfg.init M.q₀ aux orig)
          (t2 + tG (h aux, z)) ⟨kH + 1 + j.val, by omega⟩).card) := by
      dsimp only [OneWayInPlaceTM.workSpace_eq]
      rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one]
      congr 1
    rw [hsplit]
    have hH_sp : (∑ i : Fin kH, (M.visitedByTape (OneWayInPlaceCfg.init M.q₀ aux orig)
        (t2 + tG (h aux, z)) ⟨i.val, by omega⟩).card) ≤ cH * (Nat.log2 aux.length + 1) := by
      let path : Mh.ComputationPath aux := MultiTapeNTM.ComputationPath.ofDeterministic Mh aux uH
      have hpath_le : path.space ≤ cH * (Nat.log2 aux.length + 1) := (hMh aux).2.2 path
      refine (Finset.sum_le_sum fun i _ => ?_).trans hpath_le
      refine Finset.card_le_card fun pos hpos => ?_
      simp only [OneWayInPlaceTM.visitedByTape_eq, Finset.mem_image, Finset.mem_range] at hpos
      obtain ⟨step, hstep, rfl⟩ := hpos
      rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead]
      have hmem_run : ∀ r (hr : r ≤ uH), Mh.runFrom (Mh.initCfg aux) r ∈ path.toRunPath := by
        intro r hr
        refine ⟨⟨r, Nat.lt_succ_of_le hr⟩, rfl⟩
      by_cases h0s : step = 0
      · subst h0s
        exact ⟨Mh.runFrom (Mh.initCfg aux) 0, hmem_run 0 (Nat.zero_le _),
          by simp [OneWayInPlaceTM.runFrom_eq, OneWayInPlaceCfg.init_eq, MultiTapeTM.runFrom,
            MultiTapeNTM.initCfg, Cfg.init]⟩
      · by_cases h1s : step ≤ t1
        · refine ⟨Mh.runFrom (Mh.initCfg aux) (step - 1), hmem_run (step - 1) (by omega), ?_⟩
          have heq := ((hsimH (step - 1) (by omega)).2.2.2.2.2.1 i).2
          have hst_eq : 1 + (step - 1) = step := by omega
          rw [hst_eq] at heq
          exact heq.symm
        · by_cases h2s : step ≤ t2
          · refine ⟨Mh.runFrom (Mh.initCfg aux) uH, hmem_run uH le_rfl, ?_⟩
            have heq := (hrew (step - (t1 + 1)) (by omega)).2.2.2.2.1 i
            have hst_eq : t1 + 1 + (step - (t1 + 1)) = step := by omega
            rw [hst_eq] at heq
            exact heq.symm
          · refine ⟨Mh.runFrom (Mh.initCfg aux) uH, hmem_run uH le_rfl, ?_⟩
            have heq := (hsimG (step - t2)).2.2.2.2.1 i
            have hst_eq : t2 + (step - t2) = step := by omega
            rw [hst_eq] at heq
            exact heq.symm
    have hbuf_sp : (M.visitedByTape (OneWayInPlaceCfg.init M.q₀ aux orig)
        (t2 + tG (h aux, z)) ⟨kH, by omega⟩).card ≤ L + 2 := by
      have hsub : M.visitedByTape (OneWayInPlaceCfg.init M.q₀ aux orig)
          (t2 + tG (h aux, z)) ⟨kH, by omega⟩ ⊆ Finset.Icc (0 : ℤ) (L + 1) := by
        intro pos hpos
        simp only [OneWayInPlaceTM.visitedByTape_eq, Finset.mem_image, Finset.mem_range] at hpos
        obtain ⟨step, hstep, rfl⟩ := hpos
        simp only [Finset.mem_Icc]
        by_cases h0s : step = 0
        · subst h0s; simp [OneWayInPlaceTM.runFrom_eq, OneWayInPlaceCfg.init_eq]; omega
        · by_cases h1s : step ≤ t1
          · have heq := (hsimH (step - 1) (by omega)).2.2.2.2.2.2.2.1
            have hst_eq : 1 + (step - 1) = step := by omega
            rw [hst_eq] at heq
            have hout_le : (Mh.runFrom (Mh.initCfg aux) (step - 1)).output.length ≤ L := by
              have hmono : ∀ a b, a ≤ b →
                  (Mh.runFrom (Mh.initCfg aux) a).output.length ≤
                    (Mh.runFrom (Mh.initCfg aux) b).output.length := by
                intro a b hab
                obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
                induction d with
                | zero => simp
                | succ d ih =>
                  refine (ih (Nat.le_add_right a d)).trans ?_
                  rw [← Nat.add_assoc, MultiTapeTM.runFrom_succ]
                  cases hq : (Mh.runFrom (Mh.initCfg aux) (a + d)).state with
                  | none => rw [MultiTapeTM.step_of_halt hq]
                  | some q =>
                    rw [MultiTapeTM.step_of_state hq]
                    unfold Action.apply
                    simp
              dsimp only [L]; rw [← huH_out]; exact hmono (step - 1) uH (by omega)
            change 0 ≤ (M.run aux orig step).workTapePos ⟨kH, by omega⟩ ∧
              (M.run aux orig step).workTapePos ⟨kH, by omega⟩ ≤ L + 1
            rw [heq]; omega
          · by_cases h2s : step ≤ t2
            · have heq := (hrew (step - (t1 + 1)) (by omega)).2.2.2.2.2.2.1
              have hst_eq : t1 + 1 + (step - (t1 + 1)) = step := by omega
              rw [hst_eq] at heq
              change 0 ≤ (M.run aux orig step).workTapePos ⟨kH, by omega⟩ ∧
                (M.run aux orig step).workTapePos ⟨kH, by omega⟩ ≤ L + 1
              rw [heq]; split_ifs <;> omega
            · have heq := (hsimG (step - t2)).2.2.2.2.2.2.1
              have hst_eq : t2 + (step - t2) = step := by omega
              rw [hst_eq] at heq
              change 0 ≤ (M.run aux orig step).workTapePos ⟨kH, by omega⟩ ∧
                (M.run aux orig step).workTapePos ⟨kH, by omega⟩ ≤ L + 1
              rw [heq]
              have hlt := (Mg.run (h aux) orig (step - t2)).auxPos.isLt
              omega
      have hc := Finset.card_le_card hsub
      rw [Int.card_Icc] at hc
      have heq : ((L + 1 : ℤ) + 1 - 0).toNat = L + 2 := by omega
      rwa [heq] at hc
    have hG_sp : (∑ j : Fin kG, (M.visitedByTape (OneWayInPlaceCfg.init M.q₀ aux orig)
        (t2 + tG (h aux, z)) ⟨kH + 1 + j.val, by omega⟩).card) ≤ cG * (L + 1) := by
      refine (Finset.sum_le_sum fun j _ => ?_).trans hGfin.2.2.2
      refine Finset.card_le_card fun pos hpos => ?_
      simp only [OneWayInPlaceTM.visitedByTape_eq, Finset.mem_image, Finset.mem_range] at hpos ⊢
      obtain ⟨step, hstep, rfl⟩ := hpos
      by_cases h0s : step = 0
      · subst h0s
        exact ⟨0, Nat.zero_lt_succ _, by simp [OneWayInPlaceTM.runFrom_eq,
          OneWayInPlaceCfg.init_eq]⟩
      · by_cases h1s : step ≤ t1
        · refine ⟨0, Nat.zero_lt_succ _, ?_⟩
          have heq := ((hsimH (step - 1) (by omega)).2.2.2.2.2.2.2.2 j).2
          have hst_eq : 1 + (step - 1) = step := by omega
          rw [hst_eq] at heq
          simpa [OneWayInPlaceTM.run_eq, OneWayInPlaceTM.runFrom_eq,
            OneWayInPlaceCfg.init_eq] using heq.symm
        · by_cases h2s : step ≤ t2
          · refine ⟨0, Nat.zero_lt_succ _, ?_⟩
            have heq := ((hrew (step - (t1 + 1)) (by omega)).2.2.2.2.2.2.2 j).2
            have hst_eq : t1 + 1 + (step - (t1 + 1)) = step := by omega
            rw [hst_eq] at heq
            simpa [OneWayInPlaceTM.run_eq, OneWayInPlaceTM.runFrom_eq,
              OneWayInPlaceCfg.init_eq] using
              heq.symm
          · refine ⟨step - t2, by omega, ?_⟩
            have heq := ((hsimG (step - t2)).2.2.2.2.2.2.2 j).2
            have hst_eq : t2 + (step - t2) = step := by omega
            rw [hst_eq] at heq
            exact heq.symm
    have hL_le : L ≤ ch * (Nat.log2 aux.length + 1) := hlen aux
    have hlog_mono : Nat.log2 aux.length ≤ Nat.log2 (aux.length + z.length) := by
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      exact Nat.log_mono_right (Nat.le_add_right _ _)
    set lg := Nat.log2 (aux.length + z.length) + 1
    have hlg1 : 1 ≤ lg := Nat.succ_pos _
    have hL_le' : L ≤ ch * lg := hL_le.trans (Nat.mul_le_mul_left ch (by omega))
    have hH_le' : cH * (Nat.log2 aux.length + 1) ≤ cH * lg := Nat.mul_le_mul_left cH (by omega)
    nlinarith

end LinearAuxComp


end Papers.arxiv_2512_09374
