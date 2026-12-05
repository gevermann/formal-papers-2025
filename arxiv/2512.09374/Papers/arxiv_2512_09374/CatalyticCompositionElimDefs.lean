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

public import Papers.arxiv_2512_09374.CatalyticImplicitOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Black-Box Oracle Elimination Machine for Implicit-Query Catalytic Machines

Constructs and verifies `toElimQM`, an oracle-free `CatalyticOracleQueryMachine` that simulates
any black-box native `CatalyticTM` deciding oracle `A` on a disjoint catalytic tape segment `τ₂`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

namespace CatalyticImplicitOracleMachine

/-! ### Compilation 2: Oracle Elimination via Black-Box Native `CatalyticTM` -/

/-- State for simulating `M` without oracle calls using a black-box native `CatalyticTM` `M_in`
on a disjoint catalytic tape segment `τ₂` starting at `c1Off = c1Fn input.length`. -/
structure SimElimSt (σ ρ : Type*) (nSt : ℕ) where
  /-- Mode: `0` = measure `inLen`, `1` = outer step, `2` = measure `qLen`,
  `3` = inner step dispatch, `4` = read virtual input bit, `5` = read/apply inner cat & step. -/
  phase : Fin 6
  /-- Sub-step toggle within the active phase. -/ sub : Bool
  /-- Measured length of the outer input word. -/ inLen : ℕ
  /-- Catalytic offset of the inner segment. -/ c1Off : ℕ
  /-- Current outer oracle-machine state. -/ outer : σ
  /-- Measured length of the active query. -/ qLen : ℕ
  /-- Required inner catalytic tape length. -/ c2Req : ℕ
  /-- Current query-generator state. -/ qSt : ρ
  /-- Current inner catalytic machine state. -/ qIn : Option (Fin nSt)
  /-- Inner machine virtual input head. -/ inPos : ℕ
  /-- Inner machine catalytic head position. -/ catPos : ℕ
  /-- Cached input symbol for inner step. -/ savedIn : Option Bool
  /-- Cached catalytic symbol for inner step. -/ savedCat : Option Bool
  /-- Captured output bit from inner machine. -/ outBit : Option Bool
  /-- Zipper representation of inner work tapes. -/ tps : List ZipTape

private abbrev SimElimTup (σ ρ : Type*) (nSt : ℕ) :=
  Fin 6 × Bool × ℕ × ℕ × σ × ℕ × ℕ × ρ × Option (Fin nSt) × ℕ × ℕ ×
    Option Bool × Option Bool × Option Bool × List ZipTape

private def simElimToTup {σ ρ : Type*} {nSt : ℕ} (s : SimElimSt σ ρ nSt) : SimElimTup σ ρ nSt :=
  (s.phase, s.sub, s.inLen, s.c1Off, s.outer, s.qLen, s.c2Req, s.qSt, s.qIn, s.inPos, s.catPos,
    s.savedIn, s.savedCat, s.outBit, s.tps)

private def encSimElimTup {σ ρ : Type} (encS : σ ↪ List Bool) (encR : ρ ↪ List Bool) (nSt : ℕ) :
    SimElimTup σ ρ nSt ↪ List Bool :=
  encPair (encFinNat (n := 6)) (encPair encBool (encPair encNat (encPair encNat
    (encPair encS (encPair encNat (encPair encNat (encPair encR
      (encPair (encOption (encFinNat (n := nSt))) (encPair encNat (encPair encNat
        (encPair (encOption encBool) (encPair (encOption encBool)
          (encPair (encOption encBool) encZipTapes)))))))))))))

/-- Prefix-free binary encoding of `SimElimSt`. -/
def encSimElimSt {σ ρ : Type} (encS : σ ↪ List Bool) (encR : ρ ↪ List Bool) (nSt : ℕ) :
    SimElimSt σ ρ nSt ↪ List Bool :=
  ⟨fun s => encSimElimTup encS encR nSt (simElimToTup s), fun a b h => by
    have ht := (encSimElimTup encS encR nSt).injective h
    rcases a with ⟨⟩; rcases b with ⟨⟩
    simp only [simElimToTup, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := ht
    rfl⟩

theorem length_encSimElimSt_eq {σ ρ : Type} (encS : σ ↪ List Bool) (encR : ρ ↪ List Bool)
    (nSt : ℕ) (st : SimElimSt σ ρ nSt) :
    (encSimElimSt encS encR nSt st).length =
      2 * (encFinNat st.phase).length + 2 * (encBool st.sub).length +
      2 * (encNat st.inLen).length + 2 * (encNat st.c1Off).length +
      2 * (encS st.outer).length + 2 * (encNat st.qLen).length +
      2 * (encNat st.c2Req).length + 2 * (encR st.qSt).length +
      2 * (encOption (encFinNat (n := nSt)) st.qIn).length +
      2 * (encNat st.inPos).length + 2 * (encNat st.catPos).length +
      2 * (encOption encBool st.savedIn).length + 2 * (encOption encBool st.savedCat).length +
      2 * (encOption encBool st.outBit).length + (encZipTapes st.tps).length + 14 := by
  simp only [encSimElimSt, Function.Embedding.coeFn_mk, encSimElimTup, simElimToTup,
    length_encPair]; omega

/-- Oracle-free `CatalyticOracleQueryMachine` eliminating oracle `A` from `M` by simulating
black-box native `CatalyticTM` `M_in` on catalytic suffix `[c1Fn |x|, c1Fn |x| + cIn |q|)`. -/
@[expose] def toElimQM {σ ρ : Type*} {kIn nSt : ℕ} {StateIn : Type}
    (M : CatalyticImplicitOracleMachine σ ρ) (M_in : CatalyticTM kIn StateIn)
    (eIn : StateIn ≃ Fin nSt) (c1Fn cIn : ℕ → ℕ) :
    CatalyticOracleQueryMachine (SimElimSt σ ρ nSt) where
  init := ⟨0, false, 0, 0, M.init, 0, 0, M.qInit (M.init, 0), none, 0, 0, none, none, none, []⟩
  action st :=
    if st.phase = 0 then .readInput st.inLen
    else if st.phase = 1 then
      match M.stepOp st.outer with
      | some op => op
      | none => .nop
    else if st.phase = 2 then
      if M.qMachine.halted st.qSt then .nop else M.qMachine.action st.qSt
    else if st.phase = 3 then .nop
    else if st.phase = 4 then
      if M.qMachine.halted st.qSt then .nop else M.qMachine.action st.qSt
    else
      if !st.sub then
        if 1 ≤ st.catPos ∧ st.catPos ≤ st.c2Req then .readCat (st.c1Off + (st.catPos - 1))
        else .nop
      else
        match st.qIn with
        | none => .nop
        | some q =>
          let act := M_in.tr (eIn.symm q) st.savedIn
            (fun i => zipRead (st.tps.getD i.val ([], []))) st.savedCat
          match act.catWrite with
          | none => .nop
          | some b =>
            if 1 ≤ st.catPos ∧ st.catPos ≤ st.c2Req then .writeCat (st.c1Off + (st.catPos - 1)) b
            else .nop
  next p :=
    let (st, rep) := p
    if st.phase = 0 then
      if rep.isSome then { st with inLen := st.inLen + 1 }
      else { st with phase := 1, c1Off := c1Fn st.inLen }
    else if st.phase = 1 then
      match M.stepOp st.outer with
      | some _ => { st with outer := M.next (st.outer, rep) }
      | none => { st with phase := 2, qLen := 0, qSt := M.qInit (st.outer, 0) }
    else if st.phase = 2 then
      if M.qMachine.halted st.qSt then
        if (M.qOut st.qSt).isSome then
          { st with qLen := st.qLen + 1, qSt := M.qInit (st.outer, st.qLen + 1) }
        else
          { st with
            phase := 3, sub := false, c2Req := cIn st.qLen, qIn := some (eIn M_in.q₀),
            inPos := 1, catPos := 0, savedIn := none, savedCat := none, outBit := none,
            tps := List.replicate kIn ([], []) }
      else { st with qSt := M.qMachine.next (st.qSt, rep) }
    else if st.phase = 3 then
      match st.qIn with
      | none =>
        { st with
          phase := 1, outer := M.next (st.outer, st.outBit), tps := [], qLen := 0, c2Req := 0,
          inPos := 0, catPos := 0, savedIn := none, savedCat := none, outBit := none,
          qSt := M.qInit (M.next (st.outer, st.outBit), 0) }
      | some _ =>
        if 1 ≤ st.inPos ∧ st.inPos ≤ st.qLen then
          { st with phase := 4, qSt := M.qInit (st.outer, st.inPos - 1) }
        else
          { st with phase := 5, sub := false, savedIn := none }
    else if st.phase = 4 then
      if M.qMachine.halted st.qSt then
        { st with phase := 5, sub := false, savedIn := M.qOut st.qSt }
      else { st with qSt := M.qMachine.next (st.qSt, rep) }
    else
      if !st.sub then
        let cSym := if 1 ≤ st.catPos ∧ st.catPos ≤ st.c2Req then rep else none
        { st with sub := true, savedCat := cSym }
      else
        match st.qIn with
        | none => { st with phase := 3, sub := false }
        | some q =>
          let act := M_in.tr (eIn.symm q) st.savedIn
            (fun i => zipRead (st.tps.getD i.val ([], []))) st.savedCat
          let inPos' := stepPos st.qLen st.inPos act.base.inputTape
          let catPos' := stepPos st.c2Req st.catPos act.catMove
          let tps' := List.ofFn fun i : Fin kIn =>
            zipApply (st.tps.getD i.val ([], [])) (act.base.workTapes i)
          { st with
            phase := 3, sub := false, qIn := act.base.state.map eIn, inPos := inPos',
            catPos := catPos', savedIn := none, savedCat := none,
            outBit := st.outBit.or act.base.output, tps := tps' }
  halted st := decide (st.phase = 1) && M.halted st.outer

theorem toElimQM_parts_inSpace {σ ρ : Type} {encS : σ ↪ List Bool} {encR : ρ ↪ List Bool}
    {kIn nSt : ℕ} {StateIn : Type}
    (M : CatalyticImplicitOracleMachine σ ρ) (M_in : CatalyticTM kIn StateIn)
    (eIn : StateIn ≃ Fin nSt) (c1Fn cIn : ℕ → ℕ)
    (hstepOp : ComputableInSpace M.stepOp encS (encOption encCatOp) fun s => (encS s).length)
    (hnext : ComputableInSpace M.next (encPair encS (encOption encBool)) encS
      fun p => (encPair encS (encOption encBool) p).length)
    (hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length)
    (hqInit : ComputableInSpace M.qInit (encPair encS encNat) encR
      fun p => (encPair encS encNat p).length)
    (hqAct : ComputableInSpace M.qMachine.action encR encCatOp fun r => (encR r).length)
    (hqNext : ComputableInSpace M.qMachine.next (encPair encR (encOption encBool)) encR
      fun p => (encPair encR (encOption encBool) p).length)
    (hqHalt : ComputableInSpace M.qMachine.halted encR encBool fun r => (encR r).length)
    (hqOut : ComputableInSpace M.qOut encR (encOption encBool) fun r => (encR r).length)
    (hc1 : ComputableInSpace c1Fn encNat encNat fun n => (encNat n).length)
    (hcIn : ComputableInSpace cIn encNat encNat fun n => (encNat n).length) :
    let encSt := encSimElimSt encS encR nSt
    let E := M.toElimQM M_in eIn c1Fn cIn
    ComputableInSpace E.action encSt encCatOp (fun st => (encSt st).length) ∧
    ComputableInSpace E.next (encPair encSt (encOption encBool)) encSt
      (fun p => (encPair encSt (encOption encBool) p).length) ∧
    ComputableInSpace E.halted encSt encBool (fun st => (encSt st).length) := by
  classical
  let encSt := encSimElimSt encS encR nSt
  let E := M.toElimQM M_in eIn c1Fn cIn
  let encSig : SignType ↪ List Bool := (Fintype.equivFin SignType).toEmbedding.trans encFinNat
  let encPh : Fin 6 ↪ List Bool := encFinNat
  let encQIn : Option (Fin nSt) ↪ List Bool := encOption encFinNat
  let encVec : (Fin kIn → Option Bool) ↪ List Bool :=
    ⟨fun v => encList (encOption encBool) (List.ofFn v), fun a b hab => by
      have hl := (encList (encOption encBool)).injective hab
      funext i; have := congrArg (fun l => l[i.val]?) hl
      simpa [List.getElem?_ofFn, i.isLt] using this⟩
  let _ : Finite StateIn := Finite.of_equiv _ eIn.symm
  let _ : Finite (CatalyticAction kIn StateIn) := Finite.of_injective
    (fun a : CatalyticAction kIn StateIn =>
      (a.base.inputTape, a.base.workTapes, a.base.output, a.base.state, a.catWrite, a.catMove))
    fun a b h => by
      simp only [Prod.mk.injEq] at h; rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
      rcases a with ⟨⟨_, _, _, _⟩, _, _⟩; rcases b with ⟨⟨_, _, _, _⟩, _, _⟩; simp_all
  let encAct : CatalyticAction kIn StateIn ↪ List Bool :=
    ⟨fun a => encPair encBits (encPair encBits (encPair encBits (encPair encBits
        (encPair encBits encBits))))
      (encSig a.base.inputTape,
        encList (encPair (encOption (encOption encBool)) encSig) (List.ofFn a.base.workTapes),
        encOption encBool a.base.output, encQIn (a.base.state.map eIn),
        encOption encBool a.catWrite, encSig a.catMove),
    fun a b hab => by
      have h := (encPair encBits (encPair encBits (encPair encBits (encPair encBits
        (encPair encBits encBits))))).injective hab
      simp only [Prod.mk.injEq] at h; rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
      have hst : a.base.state = b.base.state := by
        have hm := encQIn.injective h4
        cases ha : a.base.state <;> cases hb : b.base.state <;>
          simp only [ha, hb, Option.map_none, Option.map_some, Option.some.injEq,
            reduceCtorEq] at hm ⊢
        exact eIn.injective hm
      have hwt : a.base.workTapes = b.base.workTapes := by
        have hl := (encList (encPair (encOption (encOption encBool)) encSig)).injective h2
        funext i; have := congrArg (fun l => l[i.val]?) hl
        simpa [List.getElem?_ofFn, i.isLt] using this
      have hi := encSig.injective h1; have ho := (encOption encBool).injective h3
      have hcw := (encOption encBool).injective h5; have hcm := encSig.injective h6
      rcases a with ⟨⟨_, _, _, _⟩, _, _⟩; rcases b with ⟨⟨_, _, _, _⟩, _, _⟩; simp_all⟩
  let View := Option (Fin nSt) × Option Bool × (Fin kIn → Option Bool) × Option Bool
  let _ : Finite View := inferInstance
  let encView : View ↪ List Bool :=
    encPair encQIn (encPair (encOption encBool) (encPair encVec (encOption encBool)))
  let actFromView (v : View) : Option (CatalyticAction kIn StateIn) :=
    v.1.map fun q => M_in.tr (eIn.symm q) v.2.1 v.2.2.1 v.2.2.2
  -- Helper: check `1 ≤ x ∧ x ≤ y` in `ComputableInSpace`
  let inRange {α : Type} {encA : α ↪ List Bool} {Bs : α → ℕ} {x y : α → ℕ}
      (hx : ComputableInSpace x encA encNat Bs) (hy : ComputableInSpace y encA encNat Bs) :
      ComputableInSpace (fun a => decide (1 ≤ x a ∧ x a ≤ y a)) encA encBool Bs :=
    (ComputableInSpace.budget_ite (ComputableInSpace.budget_natIsZero hx)
      (ComputableInSpace.budget_const false)
      (ComputableInSpace.budget_finite (encC := encBool) Bool.not
        (ComputableInSpace.budget_natLt hy hx))).of_enc_eq fun a => by
      congr 1; by_cases h0 : x a = 0 <;> by_cases hlt : y a < x a <;>
        simp [h0, hlt]; omega
  -- Helper: construct `SimElimSt` from 15 `ComputableInSpace` fields
  let mkSt {α : Type} {encA : α ↪ List Bool} {Bs : α → ℕ}
      {f0 : α → Fin 6} {f1 : α → Bool} {f2 f3 : α → ℕ} {f4 : α → σ} {f5 f6 : α → ℕ}
      {f7 : α → ρ} {f8 : α → Option (Fin nSt)} {f9 f10 : α → ℕ}
      {f11 f12 f13 : α → Option Bool} {f14 : α → List ZipTape}
      (h0 : ComputableInSpace f0 encA encPh Bs) (h1 : ComputableInSpace f1 encA encBool Bs)
      (h2 : ComputableInSpace f2 encA encNat Bs) (h3 : ComputableInSpace f3 encA encNat Bs)
      (h4 : ComputableInSpace f4 encA encS Bs) (h5 : ComputableInSpace f5 encA encNat Bs)
      (h6 : ComputableInSpace f6 encA encNat Bs) (h7 : ComputableInSpace f7 encA encR Bs)
      (h8 : ComputableInSpace f8 encA encQIn Bs) (h9 : ComputableInSpace f9 encA encNat Bs)
      (h10 : ComputableInSpace f10 encA encNat Bs)
      (h11 : ComputableInSpace f11 encA (encOption encBool) Bs)
      (h12 : ComputableInSpace f12 encA (encOption encBool) Bs)
      (h13 : ComputableInSpace f13 encA (encOption encBool) Bs)
      (h14 : ComputableInSpace f14 encA encZipTapes Bs) :
      ComputableInSpace (fun a => (⟨f0 a, f1 a, f2 a, f3 a, f4 a, f5 a, f6 a, f7 a, f8 a,
        f9 a, f10 a, f11 a, f12 a, f13 a, f14 a⟩ : SimElimSt σ ρ nSt)) encA encSt Bs :=
    (ComputableInSpace.budget_prod h0 (ComputableInSpace.budget_prod h1
      (ComputableInSpace.budget_prod h2 (ComputableInSpace.budget_prod h3
        (ComputableInSpace.budget_prod h4 (ComputableInSpace.budget_prod h5
          (ComputableInSpace.budget_prod h6 (ComputableInSpace.budget_prod h7
            (ComputableInSpace.budget_prod h8 (ComputableInSpace.budget_prod h9
              (ComputableInSpace.budget_prod h10 (ComputableInSpace.budget_prod h11
                (ComputableInSpace.budget_prod h12
                  (ComputableInSpace.budget_prod h13 h14)))))))))))))).of_enc_eq fun _ => rfl
  -- Part 1: `action` and `halted`
  let Bs1 : SimElimSt σ ρ nSt → ℕ := fun st => (encSt st).length
  have ht1 : ComputableInSpace (fun st : SimElimSt σ ρ nSt => simElimToTup st) encSt
      (encSimElimTup encS encR nSt) Bs1 :=
    (ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl)).of_enc_eq fun _ => rfl
  have hp1 := ComputableInSpace.fst' ht1; have r1 := ComputableInSpace.snd' ht1
  have hsub1 := ComputableInSpace.fst' r1; have r2 := ComputableInSpace.snd' r1
  have hinL1 := ComputableInSpace.fst' r2; have r3 := ComputableInSpace.snd' r2
  have hc1O1 := ComputableInSpace.fst' r3; have r4 := ComputableInSpace.snd' r3
  have hout1 := ComputableInSpace.fst' r4; have r5 := ComputableInSpace.snd' r4
  have r6 := ComputableInSpace.snd' r5
  have hc2R1 := ComputableInSpace.fst' r6; have r7 := ComputableInSpace.snd' r6
  have hqSt1 := ComputableInSpace.fst' r7; have r8 := ComputableInSpace.snd' r7
  have hqIn1 := ComputableInSpace.fst' r8; have r9 := ComputableInSpace.snd' r8
  have r10 := ComputableInSpace.snd' r9
  have hcP1 := ComputableInSpace.fst' r10; have r11 := ComputableInSpace.snd' r10
  have hsI1 := ComputableInSpace.fst' r11; have r12 := ComputableInSpace.snd' r11
  have hsC1 := ComputableInSpace.fst' r12; have r13 := ComputableInSpace.snd' r12
  have htps1 := ComputableInSpace.snd' r13
  have hreads1 : ComputableInSpace (fun st : SimElimSt σ ρ nSt =>
      fun i : Fin kIn => zipRead (st.tps.getD i.val ([], []))) encSt encVec Bs1 :=
    (ComputableInSpace.budget_listOfFn (fun i : Fin kIn => fun st : SimElimSt σ ρ nSt =>
      zipRead (st.tps.getD i.val ([], []))) fun i =>
      ComputableInSpace.budget_headD none
        (ComputableInSpace.snd' (ComputableInSpace.budget_getD_const ([],
          []) i.val htps1))).of_enc_eq
      fun _ => rfl
  have hactV1 := ComputableInSpace.budget_finite (encC := encOption encAct) actFromView
    (ComputableInSpace.budget_prod hqIn1
      (ComputableInSpace.budget_prod hsI1 (ComputableInSpace.budget_prod hreads1 hsC1)))
  have hcatIdx1 := ComputableInSpace.budget_natAdd hc1O1 (ComputableInSpace.budget_natPred hcP1)
  have hcatInR1 := inRange hcP1 hc2R1
  have hcatW1 := ComputableInSpace.budget_finite (encC := encOption encBool)
    (fun o : Option (CatalyticAction kIn StateIn) => o.bind (·.catWrite)) hactV1
  have hphEq1 (k : Fin 6) := ComputableInSpace.budget_finite (encC := encBool)
    (fun p : Fin 6 => decide (p = k)) hp1
  have hact : ComputableInSpace E.action encSt encCatOp Bs1 := by
    have hb0 := ComputableInSpace.budget_catOp_readInput hinL1
    have hb1 := (ComputableInSpace.budget_optionGetD CatOp.nop
      (ComputableInSpace.budget_comp_linear hstepOp hout1)).of_enc_eq
      (g := fun st : SimElimSt σ ρ nSt =>
        match M.stepOp st.outer with | some op => op | none => .nop)
      fun st => by dsimp only [simElimToTup]; cases M.stepOp st.outer <;> rfl
    have hb24 := ComputableInSpace.budget_ite
      (ComputableInSpace.budget_comp_linear hqHalt hqSt1)
      ComputableInSpace.budget_catOp_nop
      (ComputableInSpace.budget_comp_linear hqAct hqSt1)
    have hb5a := ComputableInSpace.budget_ite hcatInR1
      (ComputableInSpace.budget_catOp_readCat hcatIdx1) ComputableInSpace.budget_catOp_nop
    have hb5b := ComputableInSpace.budget_ite
      (ComputableInSpace.budget_optionIsSome hcatW1)
      (ComputableInSpace.budget_ite hcatInR1
        (ComputableInSpace.budget_catOp_writeCat hcatIdx1
          (ComputableInSpace.budget_optionGetD false hcatW1))
        ComputableInSpace.budget_catOp_nop)
      ComputableInSpace.budget_catOp_nop
    have hb5 := ComputableInSpace.budget_ite
      (ComputableInSpace.budget_finite (encC := encBool) Bool.not hsub1) hb5a hb5b
    refine (ComputableInSpace.budget_ite (hphEq1 0) hb0
      (ComputableInSpace.budget_ite (hphEq1 1) hb1
        (ComputableInSpace.budget_ite (hphEq1 2) hb24
          (ComputableInSpace.budget_ite (hphEq1 3) ComputableInSpace.budget_catOp_nop
            (ComputableInSpace.budget_ite (hphEq1 4) hb24 hb5))))).of_enc_eq fun st => ?_
    dsimp only [E, toElimQM, simElimToTup, actFromView]
    rcases st with ⟨ph, sub, inL, c1O, out, qL, c2R, qS, qI, iP, cP, sI, sC, oB, tps⟩
    fin_cases ph <;> try rfl
    cases sub
    · by_cases hr : 1 ≤ cP ∧ cP ≤ c2R <;> simp [hr]
    · cases qI with
      | none => rfl
      | some q =>
        dsimp only [Option.map_some, Option.bind_some]
        have hcw : ∀ o : Option Bool,
            (match o with
              | none => CatOp.nop
              | some b => if 1 ≤ cP ∧ cP ≤ c2R then CatOp.writeCat (c1O + (cP - 1)) b else .nop) =
            (if o.isSome = true then
              if decide (1 ≤ cP ∧ cP ≤ c2R) = true then
                CatOp.writeCat (c1O + (cP - 1)) (o.getD false) else .nop
            else .nop) := fun o => by cases o <;> by_cases hr : 1 ≤ cP ∧ cP ≤ c2R <;> simp [hr]
        exact congrArg encCatOp (hcw _)
  have hhalt : ComputableInSpace E.halted encSt encBool Bs1 :=
    (ComputableInSpace.budget_ite (hphEq1 1)
      (ComputableInSpace.budget_comp_linear hhalted hout1)
      (ComputableInSpace.budget_const false)).of_enc_eq fun st => by
      dsimp only [E, toElimQM, simElimToTup]
      rcases st with ⟨ph, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
      fin_cases ph <;> rfl
  -- Part 2: `next`
  let Bs2 : SimElimSt σ ρ nSt × Option Bool → ℕ :=
    fun p => (encPair encSt (encOption encBool) p).length
  have hst2 := ComputableInSpace.fst encSt (encOption encBool)
  have hrep2 := ComputableInSpace.snd encSt (encOption encBool)
  have ht2 : ComputableInSpace (fun p : SimElimSt σ ρ nSt × Option Bool => simElimToTup p.1)
      (encPair encSt (encOption encBool)) (encSimElimTup encS encR nSt) Bs2 :=
    hst2.of_enc_eq fun _ => rfl
  have hp := ComputableInSpace.fst' ht2; have u1 := ComputableInSpace.snd' ht2
  have hsub := ComputableInSpace.fst' u1; have u2 := ComputableInSpace.snd' u1
  have hinL := ComputableInSpace.fst' u2; have u3 := ComputableInSpace.snd' u2
  have hc1O := ComputableInSpace.fst' u3; have u4 := ComputableInSpace.snd' u3
  have hout := ComputableInSpace.fst' u4; have u5 := ComputableInSpace.snd' u4
  have hqL := ComputableInSpace.fst' u5; have u6 := ComputableInSpace.snd' u5
  have hc2R := ComputableInSpace.fst' u6; have u7 := ComputableInSpace.snd' u6
  have hqSt := ComputableInSpace.fst' u7; have u8 := ComputableInSpace.snd' u7
  have hqIn := ComputableInSpace.fst' u8; have u9 := ComputableInSpace.snd' u8
  have hiP := ComputableInSpace.fst' u9; have u10 := ComputableInSpace.snd' u9
  have hcP := ComputableInSpace.fst' u10; have u11 := ComputableInSpace.snd' u10
  have hsI := ComputableInSpace.fst' u11; have u12 := ComputableInSpace.snd' u11
  have hsC := ComputableInSpace.fst' u12; have u13 := ComputableInSpace.snd' u12
  have hoB := ComputableInSpace.fst' u13; have htps := ComputableInSpace.snd' u13
  have hphEq (k : Fin 6) := ComputableInSpace.budget_finite (encC := encBool)
    (fun p : Fin 6 => decide (p = k)) hp
  have hqH := ComputableInSpace.budget_comp_linear hqHalt hqSt
  have hqO := ComputableInSpace.budget_comp_linear hqOut hqSt
  have hqStep := ComputableInSpace.budget_comp_linear hqNext
    (ComputableInSpace.budget_prod hqSt hrep2)
  have hreads : ComputableInSpace (fun p : SimElimSt σ ρ nSt × Option Bool =>
      fun i : Fin kIn => zipRead (p.1.tps.getD i.val ([], [])))
      (encPair encSt (encOption encBool)) encVec Bs2 :=
    (ComputableInSpace.budget_listOfFn (fun i : Fin kIn =>
      fun p : SimElimSt σ ρ nSt × Option Bool =>
      zipRead (p.1.tps.getD i.val ([], []))) fun i =>
      ComputableInSpace.budget_headD none
        (ComputableInSpace.snd' (ComputableInSpace.budget_getD_const ([],
          []) i.val htps))).of_enc_eq
      fun _ => rfl
  have hactV := ComputableInSpace.budget_finite (encC := encOption encAct) actFromView
    (ComputableInSpace.budget_prod hqIn
      (ComputableInSpace.budget_prod hsI (ComputableInSpace.budget_prod hreads hsC)))
  -- Each branch of `next`:
  have hb0 := ComputableInSpace.budget_ite (ComputableInSpace.budget_optionIsSome hrep2)
    (mkSt hp hsub (ComputableInSpace.budget_natSucc hinL) hc1O hout hqL hc2R hqSt hqIn hiP hcP
      hsI hsC hoB htps)
    (mkSt (ComputableInSpace.budget_const (1 : Fin 6)) hsub hinL
      (ComputableInSpace.budget_comp_linear hc1 hinL) hout hqL hc2R hqSt hqIn hiP hcP
      hsI hsC hoB htps)
  have hb1 := ComputableInSpace.budget_ite
    (ComputableInSpace.budget_optionIsSome (ComputableInSpace.budget_comp_linear hstepOp hout))
    (mkSt hp hsub hinL hc1O
      (ComputableInSpace.budget_comp_linear hnext (ComputableInSpace.budget_prod hout hrep2))
      hqL hc2R hqSt hqIn hiP hcP hsI hsC hoB htps)
    (mkSt (ComputableInSpace.budget_const (2 : Fin 6)) hsub hinL hc1O hout
      (ComputableInSpace.budget_const 0) hc2R
      (ComputableInSpace.budget_comp_linear hqInit
        (ComputableInSpace.budget_prod hout (ComputableInSpace.budget_const 0)))
      hqIn hiP hcP hsI hsC hoB htps)
  have hqL1 := ComputableInSpace.budget_natSucc hqL
  have hb2 := ComputableInSpace.budget_ite hqH
    (ComputableInSpace.budget_ite (ComputableInSpace.budget_optionIsSome hqO)
      (mkSt hp hsub hinL hc1O hout hqL1 hc2R
        (ComputableInSpace.budget_comp_linear hqInit (ComputableInSpace.budget_prod hout hqL1))
        hqIn hiP hcP hsI hsC hoB htps)
      (mkSt (ComputableInSpace.budget_const (3 : Fin 6)) (ComputableInSpace.budget_const false)
        hinL hc1O hout hqL (ComputableInSpace.budget_comp_linear hcIn hqL) hqSt
        (ComputableInSpace.budget_const (encB := encQIn) (some (eIn M_in.q₀)))
        (ComputableInSpace.budget_const 1) (ComputableInSpace.budget_const 0)
        (ComputableInSpace.budget_const none) (ComputableInSpace.budget_const none)
        (ComputableInSpace.budget_const none)
        (ComputableInSpace.budget_const (encB := encZipTapes) (List.replicate kIn ([], [])))))
    (mkSt hp hsub hinL hc1O hout hqL hc2R hqStep hqIn hiP hcP hsI hsC hoB htps)
  have houtRet :=
    ComputableInSpace.budget_comp_linear hnext (ComputableInSpace.budget_prod hout hoB)
  have hb3 := ComputableInSpace.budget_ite (ComputableInSpace.budget_optionIsSome hqIn)
    (ComputableInSpace.budget_ite (inRange hiP hqL)
      (mkSt (ComputableInSpace.budget_const (4 : Fin 6)) hsub hinL hc1O hout hqL hc2R
        (ComputableInSpace.budget_comp_linear hqInit
          (ComputableInSpace.budget_prod hout (ComputableInSpace.budget_natPred hiP)))
        hqIn hiP hcP hsI hsC hoB htps)
      (mkSt (ComputableInSpace.budget_const (5 : Fin 6)) (ComputableInSpace.budget_const false)
        hinL hc1O hout hqL hc2R hqSt hqIn hiP hcP (ComputableInSpace.budget_const none)
        hsC hoB htps))
    (mkSt (ComputableInSpace.budget_const (1 : Fin 6)) hsub hinL hc1O houtRet
      (ComputableInSpace.budget_const 0) (ComputableInSpace.budget_const 0)
      (ComputableInSpace.budget_comp_linear hqInit
        (ComputableInSpace.budget_prod houtRet (ComputableInSpace.budget_const 0)))
      hqIn (ComputableInSpace.budget_const 0) (ComputableInSpace.budget_const 0)
      (ComputableInSpace.budget_const none) (ComputableInSpace.budget_const none)
      (ComputableInSpace.budget_const none)
      (ComputableInSpace.budget_const (encB := encZipTapes) []))
  have hb4 := ComputableInSpace.budget_ite hqH
    (mkSt (ComputableInSpace.budget_const (5 : Fin 6)) (ComputableInSpace.budget_const false)
      hinL hc1O hout hqL hc2R hqSt hqIn hiP hcP hqO hsC hoB htps)
    (mkSt hp hsub hinL hc1O hout hqL hc2R hqStep hqIn hiP hcP hsI hsC hoB htps)
  have hb5a := mkSt hp (ComputableInSpace.budget_const true) hinL hc1O hout hqL hc2R hqSt hqIn hiP
    hcP hsI (ComputableInSpace.budget_ite (inRange hcP hc2R) hrep2
      (ComputableInSpace.budget_const none)) hoB htps
  have hactQ := ComputableInSpace.budget_finite (encC := encQIn)
    (fun o : Option (CatalyticAction kIn StateIn) => (o.bind (·.base.state)).map eIn) hactV
  have hactIM := ComputableInSpace.budget_finite (encC := encSig)
    (fun o : Option (CatalyticAction kIn StateIn) =>
      match o with | none => (0 : SignType) | some a => a.base.inputTape) hactV
  have hactCM := ComputableInSpace.budget_finite (encC := encSig)
    (fun o : Option (CatalyticAction kIn StateIn) =>
      match o with | none => (0 : SignType) | some a => a.catMove) hactV
  have hactOW := ComputableInSpace.budget_finite (encC := encOption encBool)
    (fun o : Option (CatalyticAction kIn StateIn) => o.bind (·.base.output)) hactV
  have hoB' : ComputableInSpace
      (fun p : SimElimSt σ ρ nSt × Option Bool => p.1.outBit.or
        ((actFromView (p.1.qIn, p.1.savedIn,
          (fun i => zipRead (p.1.tps.getD i.val ([], []))), p.1.savedCat)).bind (·.base.output)))
      (encPair encSt (encOption encBool)) (encOption encBool) Bs2 :=
    (ComputableInSpace.budget_ite (ComputableInSpace.budget_optionIsSome hoB)
      hoB hactOW).of_enc_eq fun p => by
      dsimp only [simElimToTup]
      have h : ∀ o1 o2 : Option Bool, o1.or o2 = if o1.isSome = true then o1 else o2 :=
        fun o1 o2 => by cases o1 <;> rfl
      exact congrArg (encOption encBool) (h _ _)
  have htps' : ComputableInSpace (fun p : SimElimSt σ ρ nSt × Option Bool =>
      List.ofFn fun i : Fin kIn =>
        zipApply (p.1.tps.getD i.val ([], []))
          (match actFromView (p.1.qIn, p.1.savedIn,
              (fun j => zipRead (p.1.tps.getD j.val ([], []))), p.1.savedCat) with
            | none => (none, 0) | some a => a.base.workTapes i))
      (encPair encSt (encOption encBool)) encZipTapes Bs2 :=
    ComputableInSpace.budget_listOfFn _ fun i =>
      budget_zipApply (ComputableInSpace.budget_getD_const ([], []) i.val htps)
        (ComputableInSpace.budget_finite (encC := encPair (encOption (encOption encBool)) encSig)
          (fun o : Option (CatalyticAction kIn StateIn) =>
            match o with | none => (none, 0) | some a => a.base.workTapes i) hactV)
  have hb5b := ComputableInSpace.budget_ite (ComputableInSpace.budget_optionIsSome hqIn)
    (mkSt (ComputableInSpace.budget_const (3 : Fin 6)) (ComputableInSpace.budget_const false)
      hinL hc1O hout hqL hc2R hqSt hactQ (budget_stepPos hqL hiP hactIM)
      (budget_stepPos hc2R hcP hactCM) (ComputableInSpace.budget_const none)
      (ComputableInSpace.budget_const none) hoB' htps')
    (mkSt (ComputableInSpace.budget_const (3 : Fin 6)) (ComputableInSpace.budget_const false)
      hinL hc1O hout hqL hc2R hqSt hqIn hiP hcP hsI hsC hoB htps)
  have hb5 := ComputableInSpace.budget_ite
    (ComputableInSpace.budget_finite (encC := encBool) Bool.not hsub) hb5a hb5b
  have hnext2 : ComputableInSpace E.next (encPair encSt (encOption encBool)) encSt Bs2 :=
    (ComputableInSpace.budget_ite (hphEq 0) hb0
      (ComputableInSpace.budget_ite (hphEq 1) hb1
        (ComputableInSpace.budget_ite (hphEq 2) hb2
          (ComputableInSpace.budget_ite (hphEq 3) hb3
            (ComputableInSpace.budget_ite (hphEq 4) hb4 hb5))))).of_enc_eq fun ⟨st, rep⟩ => by
      dsimp only [E, toElimQM, simElimToTup, actFromView]
      congr 1
      rcases st with ⟨ph, sub, inL, c1O, out, qL, c2R, qS, qI, iP, cP, sI, sC, oB, tps⟩
      dsimp only
      match ph with
      | ⟨0, h⟩ => rw [show (⟨0, h⟩ : Fin 6) = 0 from rfl]; simp only [decide_eq_true_eq, ↓reduceIte]
      | ⟨1, h⟩ =>
        rw [show (⟨1, h⟩ : Fin 6) = 1 from rfl]
        simp only [decide_eq_true_eq, show (1 : Fin 6) ≠ 0 by decide, ↓reduceIte]
        rcases Option.eq_none_or_eq_some (M.stepOp out) with hx | ⟨_, hx⟩ <;> simp [hx]
      | ⟨2, h⟩ =>
        rw [show (⟨2, h⟩ : Fin 6) = 2 from rfl]
        simp only [decide_eq_true_eq, show (2 : Fin 6) ≠ 0 by decide,
          show (2 : Fin 6) ≠ 1 by decide, ↓reduceIte]
        by_cases h1 : M.qMachine.halted qS = true <;> by_cases h2 : (M.qOut qS).isSome = true <;>
          simp [h1, h2]
      | ⟨3, h⟩ =>
        rw [show (⟨3, h⟩ : Fin 6) = 3 from rfl]
        simp only [decide_eq_true_eq, show (3 : Fin 6) ≠ 0 by decide,
          show (3 : Fin 6) ≠ 1 by decide, show (3 : Fin 6) ≠ 2 by decide, ↓reduceIte]
        cases qI <;> [rfl; (by_cases hr : 1 ≤ iP ∧ iP ≤ qL <;> simp [hr])]
      | ⟨4, h⟩ =>
        rw [show (⟨4, h⟩ : Fin 6) = 4 from rfl]
        simp only [decide_eq_true_eq, show (4 : Fin 6) ≠ 0 by decide,
          show (4 : Fin 6) ≠ 1 by decide, show (4 : Fin 6) ≠ 2 by decide,
          show (4 : Fin 6) ≠ 3 by decide, ↓reduceIte]
        rcases Bool.eq_false_or_eq_true (M.qMachine.halted qS) with hx | hx <;> simp [hx]
      | ⟨5, h⟩ =>
        rw [show (⟨5, h⟩ : Fin 6) = 5 from rfl]
        simp only [decide_eq_true_eq, show (5 : Fin 6) ≠ 0 by decide,
          show (5 : Fin 6) ≠ 1 by decide, show (5 : Fin 6) ≠ 2 by decide,
          show (5 : Fin 6) ≠ 3 by decide, show (5 : Fin 6) ≠ 4 by decide, ↓reduceIte]
        cases sub <;> [(by_cases hr : 1 ≤ cP ∧ cP ≤ c2R <;> simp [hr]); cases qI <;> rfl]
  exact ⟨hact, hnext2, hhalt⟩

theorem toElimQM_isOracleFree {σ ρ : Type*} {kIn nSt : ℕ} {StateIn : Type}
    (M : CatalyticImplicitOracleMachine σ ρ) (M_in : CatalyticTM kIn StateIn)
    (eIn : StateIn ≃ Fin nSt) (c1Fn cIn : ℕ → ℕ) (st : SimElimSt σ ρ nSt)
    (hop : ∀ op, M.stepOp st.outer = some op → op.IsOracleFree)
    (hqop : M.qMachine.halted st.qSt = false → (M.qMachine.action st.qSt).IsOracleFree) :
    ((M.toElimQM M_in eIn c1Fn cIn).action st).IsOracleFree := by
  dsimp only [toElimQM]
  by_cases h0 : st.phase = 0; · simp [h0, CatOp.IsOracleFree_eq]
  by_cases h1 : st.phase = 1
  · simp only [h1, ↓reduceIte]
    cases h : M.stepOp st.outer with | none => trivial | some op => exact hop op h
  by_cases h2 : st.phase = 2
  · simp only [h2, ↓reduceIte]
    cases hq : M.qMachine.halted st.qSt with | true => trivial | false => exact hqop hq
  by_cases h3 : st.phase = 3; · simp [h3, CatOp.IsOracleFree_eq]
  by_cases h4 : st.phase = 4
  · simp only [h4, ↓reduceIte]
    cases hq : M.qMachine.halted st.qSt with | true => trivial | false => exact hqop hq
  simp only [h0, h1, h2, h3, h4, ↓reduceIte]
  cases st.sub with
  | false => by_cases hr : 1 ≤ st.catPos ∧ st.catPos ≤ st.c2Req <;> simp [hr, CatOp.IsOracleFree_eq]
  | true =>
    cases st.qIn with
    | none => trivial
    | some q =>
      dsimp only
      cases (M_in.tr (eIn.symm q) st.savedIn
        (fun i => zipRead (st.tps.getD i.val ([], []))) st.savedCat).catWrite with
      | none => trivial
      | some b =>
        by_cases hr : 1 ≤ st.catPos ∧ st.catPos ≤ st.c2Req <;> simp [hr, CatOp.IsOracleFree_eq]


/-! ### Semantic API Lemmas -/

theorem toElimQM_eq {σ ρ : Type*} {kIn nSt : ℕ} {StateIn : Type}
    (M : CatalyticImplicitOracleMachine σ ρ) (M_in : CatalyticTM kIn StateIn)
    (eIn : StateIn ≃ Fin nSt) (c1Fn cIn : ℕ → ℕ) :
    M.toElimQM M_in eIn c1Fn cIn =
      { init := ⟨0, false, 0, 0, M.init, 0, 0, M.qInit (M.init, 0),
          none, 0, 0, none, none, none, []⟩
        action := fun st =>
          if st.phase = 0 then .readInput st.inLen
          else if st.phase = 1 then
            match M.stepOp st.outer with | some op => op | none => .nop
          else if st.phase = 2 then
            if M.qMachine.halted st.qSt then .nop else M.qMachine.action st.qSt
          else if st.phase = 3 then .nop
          else if st.phase = 4 then
            if M.qMachine.halted st.qSt then .nop else M.qMachine.action st.qSt
          else if !st.sub then
            if 1 ≤ st.catPos ∧ st.catPos ≤ st.c2Req then
              .readCat (st.c1Off + (st.catPos - 1))
            else .nop
          else match st.qIn with
            | none => .nop
            | some q =>
              let act := M_in.tr (eIn.symm q) st.savedIn
                (fun i => zipRead (st.tps.getD i.val ([], []))) st.savedCat
              match act.catWrite with
              | none => .nop
              | some b =>
                if 1 ≤ st.catPos ∧ st.catPos ≤ st.c2Req then
                  .writeCat (st.c1Off + (st.catPos - 1)) b
                else .nop
        next := fun p =>
          let (st, rep) := p
          if st.phase = 0 then
            if rep.isSome then { st with inLen := st.inLen + 1 }
            else { st with phase := 1, c1Off := c1Fn st.inLen }
          else if st.phase = 1 then
            match M.stepOp st.outer with
            | some _ => { st with outer := M.next (st.outer, rep) }
            | none => { st with phase := 2, qLen := 0, qSt := M.qInit (st.outer, 0) }
          else if st.phase = 2 then
            if M.qMachine.halted st.qSt then
              if (M.qOut st.qSt).isSome then
                { st with qLen := st.qLen + 1, qSt := M.qInit (st.outer, st.qLen + 1) }
              else
                { st with
                  phase := 3, sub := false, c2Req := cIn st.qLen, qIn := some (eIn M_in.q₀),
                  inPos := 1, catPos := 0, savedIn := none, savedCat := none, outBit := none,
                  tps := List.replicate kIn ([], []) }
            else { st with qSt := M.qMachine.next (st.qSt, rep) }
          else if st.phase = 3 then
            match st.qIn with
            | none =>
              { st with
                phase := 1, outer := M.next (st.outer, st.outBit), tps := [], qLen := 0,
                c2Req := 0, inPos := 0, catPos := 0, savedIn := none, savedCat := none,
                outBit := none, qSt := M.qInit (M.next (st.outer, st.outBit), 0) }
            | some _ =>
              if 1 ≤ st.inPos ∧ st.inPos ≤ st.qLen then
                { st with phase := 4, qSt := M.qInit (st.outer, st.inPos - 1) }
              else { st with phase := 5, sub := false, savedIn := none }
          else if st.phase = 4 then
            if M.qMachine.halted st.qSt then
              { st with phase := 5, sub := false, savedIn := M.qOut st.qSt }
            else { st with qSt := M.qMachine.next (st.qSt, rep) }
          else if !st.sub then
            let cSym := if 1 ≤ st.catPos ∧ st.catPos ≤ st.c2Req then rep else none
            { st with sub := true, savedCat := cSym }
          else match st.qIn with
            | none => { st with phase := 3, sub := false }
            | some q =>
              let act := M_in.tr (eIn.symm q) st.savedIn
                (fun i => zipRead (st.tps.getD i.val ([], []))) st.savedCat
              let inPos' := stepPos st.qLen st.inPos act.base.inputTape
              let catPos' := stepPos st.c2Req st.catPos act.catMove
              let tps' := List.ofFn fun i : Fin kIn =>
                zipApply (st.tps.getD i.val ([], [])) (act.base.workTapes i)
              { st with
                phase := 3, sub := false, qIn := act.base.state.map eIn, inPos := inPos',
                catPos := catPos', savedIn := none, savedCat := none,
                outBit := st.outBit.or act.base.output, tps := tps' }
        halted := fun st => decide (st.phase = 1) && M.halted st.outer } := rfl

end CatalyticImplicitOracleMachine

end Papers.arxiv_2512_09374
