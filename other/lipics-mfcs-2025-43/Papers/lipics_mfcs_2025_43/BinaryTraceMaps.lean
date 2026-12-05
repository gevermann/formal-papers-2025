module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Egidy, Christian Glaßer, and Fynn
   Godau, "The Complexity of Computing Second Solutions", lipics-mfcs-2025-43, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2025.43. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Checker
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Composition
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Guess
public import Papers.lipics_mfcs_2025_43.Defs

import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.SharpP.Machine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Accepting-Path Search Problems and Polynomial-Time Trace Translation

This module formalizes **Definition 2.10** of Fabian Egidy, Christian Glaßer, and Fynn Godau,
*"The Complexity of Computing Second Solutions"* (MFCS 2025, DOI `10.4230/LIPIcs.MFCS.2025.43`),
together with polynomial-time translation maps between fixed-width binary path certificates and
extracted binary branch choices for fanout-`≤ 2` counting Turing machines (`MultiTapeCTM`):

* **Definition 2.10 (`machinePathSearch`)**: Search relation `f_M = {(x, r) | r is an accepting
  computation path of M(x)}`, with `f_M ∈ FNP` and exact correspondence with `M.acceptCount`.
* **Trace extraction (`extractBinaryBits`)**: Extracts in polynomial time the underlying binary
  decision bits at branching steps from a full fixed-width accepting path certificate `r`.
* **Certificate filling (`fillBinaryCert`)**: Reconstructs in polynomial time the full fixed-width
  width-`1` path certificate from an initial sequence of branching choices by simulating `M` on `x`.
* **Transition-fanout bounds**: Action-list length bounds through `ofDeterministic`, `guessMachine`,
  `extendTapes`, `outputToTape`, `inputFromTape`, `seq`, and `comp`.
-/

public section

namespace Papers.lipics_mfcs_2025_43

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapeMachine

section Definition210

/-- **Definition 2.10**: Search relation `f_M` mapping input `x` to valid fixed-width binary
accepting paths `r` of a polynomial-time counting machine `M` at clock `clock` and block width
`width`. -/
@[expose] def machinePathSearch {k : ℕ} {State : Type} (M : MultiTapeCTM k Bool State)
    (clock : Polynomial ℕ) (width : ℕ) : SearchRel :=
  fun x r => r.length = clock.eval x.length * width ∧
    MultiTapeCTM.Checker.checkBinary M width true (x, r) = true

/-- For every finite-state `MultiTapeCTM`, polynomial `clock`, and block `width`, `f_M ∈ FNP`
(inline proposition in Definition 2.10). -/
theorem machinePathSearch_mem_FNP {k : ℕ} {State : Type} [Finite State]
    (M : MultiTapeCTM k Bool State) (clock : Polynomial ℕ) (width : ℕ) :
    machinePathSearch M clock width ∈ FNPClass := by
  let checkPair (x r : List Bool) : Bool :=
    decide (r.length = clock.eval x.length * width) &&
      MultiTapeCTM.Checker.checkBinary M width true (x, r)
  have hcheck : ComputableInPolyTime (fun q : List Bool × List Bool => checkPair q.1 q.2)
      (encPair encBits encBits) encBool := by
    have h1 := ComputableInPolyTime.fst encBits encBits
    have h2 := ComputableInPolyTime.snd encBits encBits
    have hlen_x := ComputableInPolyTime.length_bits.comp h1
    have hlen_r := ComputableInPolyTime.length_bits.comp h2
    have heval := (ComputableInPolyTime.unary_eval clock).comp hlen_x
    have hmul := ComputableInPolyTime.unary_mul.comp (heval.prod (ComputableInPolyTime.const width))
    have hlen_eq := hlen_r.decide_eq' hmul
    exact hlen_eq.bool_and' (MultiTapeCTM.Checker.computableInPolyTime_checkBinary M width true)
  refine mem_FNP.mpr ⟨⟨clock * Polynomial.C width, fun x r h => ?_⟩,
    fun q => checkPair q.1 q.2, hcheck, fun x r => ?_⟩
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, h.1]
    exact le_rfl
  · simp [machinePathSearch, checkPair]

/-- Exact cardinality correspondence between `M.acceptCount` and `machinePathSearch M clock width`
when `0 < width` and `2 ^ width` bounds every transition-list length of `M`. -/
theorem acceptCount_eq_card_machinePathSearch {k : ℕ} {State : Type}
    (M : MultiTapeCTM k Bool State) (clock : Polynomial ℕ) {width : ℕ} (hwidth : 0 < width)
    (hbound : ∀ x (cfg : Cfg k Bool State x), (M.actions cfg).length ≤ 2 ^ width) (x : List Bool) :
    M.acceptCount (clock.eval x.length) (Cfg.init M.initial x) =
      Nat.card {r : BitString (clock.eval x.length * width) //
        machinePathSearch M clock width x (List.ofFn r)} := by
  classical
  have hcb := MultiTapeCTM.Checker.acceptCount_checkBinary M hwidth x (hbound x)
    (clock.eval x.length) true
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change M.branchCount (fun out => (out == [true]) == true) (clock.eval x.length)
      (Cfg.init M.initial x) = _
  rw [← hcb]
  unfold Complexity.acceptCount machinePathSearch
  congr 1
  ext r
  simp [List.length_ofFn]

/-- `x ∈ dom (f_M)` iff `M` has at least one accepting computation path on `x`. -/
theorem mem_dom_machinePathSearch_iff_acceptCount_pos {k : ℕ} {State : Type}
    (M : MultiTapeCTM k Bool State) (clock : Polynomial ℕ) {width : ℕ} (hwidth : 0 < width)
    (hbound : ∀ x (cfg : Cfg k Bool State x), (M.actions cfg).length ≤ 2 ^ width) (x : List Bool) :
    x ∈ dom (machinePathSearch M clock width) ↔
      0 < M.acceptCount (clock.eval x.length) (Cfg.init M.initial x) := by
  classical
  rw [acceptCount_eq_card_machinePathSearch M clock hwidth hbound x, Nat.card_pos_iff]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨⟨BitString.ofList (clock.eval x.length * width) r, ?_⟩, Finite.of_fintype _⟩
    rwa [BitString.ofFn_ofList hr.1]
  · rintro ⟨⟨r, hr⟩, _⟩
    exact ⟨List.ofFn r, hr⟩

/-- `M` has at least two accepting paths on `x` iff `f_M(x)` has two distinct solutions. -/
theorem two_le_acceptCount_iff_exists_two_paths {k : ℕ} {State : Type}
    (M : MultiTapeCTM k Bool State) (clock : Polynomial ℕ) {width : ℕ} (hwidth : 0 < width)
    (hbound : ∀ x (cfg : Cfg k Bool State x), (M.actions cfg).length ≤ 2 ^ width) (x : List Bool) :
    2 ≤ M.acceptCount (clock.eval x.length) (Cfg.init M.initial x) ↔
      ∃ r₁ r₂, r₁ ≠ r₂ ∧
        machinePathSearch M clock width x r₁ ∧ machinePathSearch M clock width x r₂ := by
  classical
  rw [acceptCount_eq_card_machinePathSearch M clock hwidth hbound x, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  have hlt : 2 ≤ (Finset.univ.filter fun r : BitString (clock.eval x.length * width) =>
        decide (machinePathSearch M clock width x (List.ofFn r))).card ↔
      1 < (Finset.univ.filter fun r : BitString (clock.eval x.length * width) =>
        decide (machinePathSearch M clock width x (List.ofFn r))).card := by omega
  change 2 ≤ (Finset.univ.filter fun r : BitString (clock.eval x.length * width) =>
    decide (machinePathSearch M clock width x (List.ofFn r))).card ↔ _
  rw [hlt, Finset.one_lt_card]
  constructor
  · rintro ⟨r₁, hr₁, r₂, hr₂, hne⟩
    exact ⟨List.ofFn r₁, List.ofFn r₂, fun h => hne (List.ofFn_injective h),
      by simpa using (Finset.mem_filter.mp hr₁).2,
      by simpa using (Finset.mem_filter.mp hr₂).2⟩
  · rintro ⟨r₁, r₂, hne, hr₁, hr₂⟩
    refine ⟨BitString.ofList _ r₁,
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, decide_eq_true (by simpa [BitString.ofFn_ofList hr₁.1] using hr₁)⟩,
      BitString.ofList _ r₂,
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, decide_eq_true (by simpa [BitString.ofFn_ofList hr₂.1] using hr₂)⟩,
      ?_⟩
    intro h
    apply hne
    have := congrArg List.ofFn h
    rwa [BitString.ofFn_ofList hr₁.1, BitString.ofFn_ofList hr₂.1] at this

end Definition210

section BinaryTraceMaps

/-- Extract the Boolean decisions made at binary branching steps `(actions cfg).length = 2`
while replaying `choices` from `cfg`. -/
@[expose] def extractBitsCfg {k : ℕ} {Symbol State : Type} {input : List Symbol}
    (M : MultiTapeCTM k Symbol State) : Cfg k Symbol State input → List ℕ → List Bool
  | _, [] => []
  | cfg, idx :: rest =>
    match cfg.state with
    | none => []
    | some _ =>
      match M.step? cfg idx with
      | none => []
      | some next =>
        if (M.actions cfg).length = 2 then
          (idx == 1) :: extractBitsCfg M next rest
        else
          extractBitsCfg M next rest

@[simp] theorem extractBitsCfg_nil {k : ℕ} {Symbol State : Type} {input : List Symbol}
    (M : MultiTapeCTM k Symbol State) (cfg : Cfg k Symbol State input) :
    extractBitsCfg M cfg [] = [] := rfl

@[simp] theorem extractBitsCfg_halted {k : ℕ} {Symbol State : Type} {input : List Symbol}
    (M : MultiTapeCTM k Symbol State) {cfg : Cfg k Symbol State input} (h : cfg.state = none)
    (choices : List ℕ) :
    extractBitsCfg M cfg choices = [] := by
  cases choices <;> simp [extractBitsCfg, h]

theorem extractBitsCfg_cons_of_state {k : ℕ} {Symbol State : Type} {input : List Symbol}
    (M : MultiTapeCTM k Symbol State) {cfg : Cfg k Symbol State input} {s : State}
    (hs : cfg.state = some s) (idx : ℕ) (rest : List ℕ) :
    extractBitsCfg M cfg (idx :: rest) =
      match M.step? cfg idx with
      | none => []
      | some next =>
        if (M.actions cfg).length = 2 then
          (idx == 1) :: extractBitsCfg M next rest
        else
          extractBitsCfg M next rest := by
  simp [extractBitsCfg, hs]

theorem extractBitsCfg_append_replicate {k : ℕ} {Symbol State : Type}
    {input : List Symbol} (M : MultiTapeCTM k Symbol State)
    {cfg final : Cfg k Symbol State input} {choices : List ℕ}
    (hrun : M.runBranch cfg choices = some final) (hhalt : final.Halted) (pad : ℕ) :
    extractBitsCfg M cfg (choices ++ List.replicate pad 0) = extractBitsCfg M cfg choices := by
  induction choices generalizing cfg with
  | nil =>
    obtain rfl := Option.some.inj hrun
    cases pad with
    | zero => simp [extractBitsCfg]
    | succ pad =>
      simp only [List.nil_append, List.replicate_succ]
      simp [extractBitsCfg, hhalt]
  | cons idx rest ih =>
    obtain ⟨next, hstep, hrest⟩ := Option.bind_eq_some_iff.mp hrun
    cases hs : cfg.state with
    | none => simp [M.step?_of_halted hs] at hstep
    | some state =>
      simp only [List.cons_append, extractBitsCfg, hs, hstep]
      split_ifs <;> simp [ih hrest]

/-- Fill out a full `fuel`-length choice sequence for a fanout-`≤ 2` machine by taking each
bit from `bits` at branching steps and `0` at deterministic or halted steps. -/
@[expose] def fillCfg {k : ℕ} {Symbol State : Type} {input : List Symbol}
    (M : MultiTapeCTM k Symbol State) : ℕ → Cfg k Symbol State input → List Bool → List ℕ
  | 0, _, _ => []
  | fuel + 1, cfg, bits =>
    match cfg.state with
    | none => 0 :: fillCfg M fuel cfg bits
    | some _ =>
      if (M.actions cfg).length = 2 then
        let b := bits.headD false
        match M.step? cfg b.toNat with
        | some next => b.toNat :: fillCfg M fuel next bits.tail
        | none => b.toNat :: fillCfg M fuel cfg bits.tail
      else
        match M.step? cfg 0 with
        | some next => 0 :: fillCfg M fuel next bits
        | none => 0 :: fillCfg M fuel cfg bits

theorem fillCfg_of_halted {k : ℕ} {Symbol State : Type} {input : List Symbol}
    (M : MultiTapeCTM k Symbol State) {cfg : Cfg k Symbol State input} (hhalt : cfg.Halted)
    (fuel : ℕ) (bits : List Bool) :
    fillCfg M fuel cfg bits = List.replicate fuel 0 := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    simp [fillCfg, hhalt, ih, List.replicate_succ]

theorem fillCfg_extractBitsCfg_eq_padCertificate {k : ℕ} {Symbol State : Type}
    {input : List Symbol} (M : MultiTapeCTM k Symbol State)
    (hbound : ∀ cfg : Cfg k Symbol State input, (M.actions cfg).length ≤ 2)
    {cfg final : Cfg k Symbol State input} {choices : List ℕ} {fuel : ℕ}
    (hrun : M.runBranch cfg choices = some final) (hhalt : final.Halted)
    (hlen : choices.length ≤ fuel) (extra : List Bool) :
    fillCfg M fuel cfg (extractBitsCfg M cfg choices ++ extra) =
      MultiTapeCTM.padCertificate fuel choices := by
  induction choices generalizing fuel cfg with
  | nil =>
    obtain rfl := Option.some.inj hrun
    simp only [extractBitsCfg, List.nil_append, MultiTapeCTM.padCertificate, List.length_nil,
      Nat.sub_zero]
    exact fillCfg_of_halted M hhalt fuel extra
  | cons idx rest ih =>
    cases fuel with
    | zero => simp at hlen
    | succ fuel =>
      obtain ⟨next, hstep, hrest⟩ := Option.bind_eq_some_iff.mp hrun
      obtain ⟨hlt, _⟩ := (M.step?_eq_some_iff cfg next idx).mp hstep
      have hne : cfg.state ≠ none := by
        intro h0
        simp [M.actions_of_halted h0] at hlt
      obtain ⟨state, hs⟩ := Option.ne_none_iff_exists'.mp hne
      have hle2 := hbound cfg
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hlen
      simp only [fillCfg, extractBitsCfg, hs, hstep]
      by_cases h2 : (M.actions cfg).length = 2
      · have hidx_lt : idx < 2 := hlt.trans_eq h2
        have hbool : (idx == 1).toNat = idx := by
          rcases (by omega : idx = 0 ∨ idx = 1) with rfl | rfl <;> rfl
        simp only [h2, ↓reduceIte, List.cons_append, List.headD_cons, hbool, hstep, List.tail_cons,
          ih hrest hlen, MultiTapeCTM.padCertificate, List.length_cons, Nat.succ_sub_succ_eq_sub,
          List.cons_append]
      · have h1 : (M.actions cfg).length = 1 := by omega
        have hidx0 : idx = 0 := by omega
        subst hidx0
        simp only [h2, ↓reduceIte, hstep, ih hrest hlen, MultiTapeCTM.padCertificate,
          List.length_cons, Nat.succ_sub_succ_eq_sub, List.cons_append]

private abbrev ExtractState (k : ℕ) (State : Type) :=
  List Bool × Option (MultiTapeCTM.Checker.Storage k State) × List Bool

private def extractStep {k : ℕ} {State : Type} (machine : MultiTapeCTM k Bool State)
    (st : ExtractState k State) : ExtractState k State :=
  let b := st.1.headD false
  let rem := st.1.tail
  (rem,
    st.2.1.bind (fun finite => MultiTapeCTM.Checker.indexStep machine finite b.toNat),
    st.2.1.elim st.2.2 fun finite =>
      match finite.tapes.state with
      | none => st.2.2
      | some state =>
        if (MultiTapeCTM.Checker.localActions machine
            (state, finite.tapes.inputSymbol, finite.tapes.workTapeSymbols)).length = 2
        then b :: st.2.2
        else st.2.2)

private theorem computableInPolyTime_extractStep {k : ℕ} {State : Type} [Finite State]
    (machine : MultiTapeCTM k Bool State) :
    ComputableInPolyTime (extractStep machine)
      (encPair encBits (encPair (encOption encFiniteConfig) encBits))
      (encPair encBits (encPair (encOption encFiniteConfig) encBits)) := by
  classical
  let encSt := encPair encBits
    (encPair (encOption (encFiniteConfig (k := k) (State := State) (Oracle := Empty))) encBits)
  have hrem : ComputableInPolyTime (fun st : ExtractState k State => st.1.tail) encSt encBits :=
    ComputableInPolyTime.bitsTail.comp (ComputableInPolyTime.fst _ _)
  have hb : ComputableInPolyTime (fun st : ExtractState k State => st.1.headD false)
      encSt encBool :=
    (ComputableInPolyTime.headD false).comp (ComputableInPolyTime.fst _ _)
  have hopt : ComputableInPolyTime
      (fun st : ExtractState k State => st.2.1) encSt (encOption encFiniteConfig) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hacc : ComputableInPolyTime (fun st : ExtractState k State => st.2.2) encSt encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hnext : ComputableInPolyTime
      (fun st : ExtractState k State =>
        st.2.1.bind fun finite =>
          MultiTapeCTM.Checker.indexStep machine finite (st.1.headD false).toNat)
      encSt (encOption encFiniteConfig) := by
    have hidx : ComputableInPolyTime (fun b : Bool => b.toNat) encBool encUnary := by
      have h0 := ComputableInPolyTime.const (encIn := encBool) (encOut := encUnary) 0
      have h1 := ComputableInPolyTime.const (encIn := encBool) (encOut := encUnary) 1
      exact (ComputableInPolyTime.id'.ite' h1 h0).of_enc_eq fun b => by cases b <;> rfl
    have hsp : ComputableInPolyTime
        (fun p : MultiTapeCTM.Checker.Storage k State × Bool =>
          MultiTapeCTM.Checker.indexStep machine p.1 p.2.toNat)
        (encPair encFiniteConfig encBool) (encOption encFiniteConfig) :=
      (MultiTapeCTM.Checker.computableInPolyTime_indexStep machine).comp
        ((ComputableInPolyTime.fst _ _).prod (hidx.comp (ComputableInPolyTime.snd _ _)))
    have hopt' : ComputableInPolyTime
        (fun st : ExtractState k State =>
          Option.elim st.2.1 none fun finite =>
            MultiTapeCTM.Checker.indexStep machine finite (st.1.headD false).toNat)
        encSt (encOption encFiniteConfig) :=
      hopt.optionElimWithInput (ComputableInPolyTime.const none)
        (hsp.comp ((ComputableInPolyTime.snd encSt encFiniteConfig).prod
          (hb.comp (ComputableInPolyTime.fst encSt encFiniteConfig))))
    exact hopt'.of_enc_eq fun st => by cases st.2.1 <;> rfl
  have hnewAcc : ComputableInPolyTime
      (fun st : ExtractState k State =>
        st.2.1.elim st.2.2 fun finite =>
          match finite.tapes.state with
          | none => st.2.2
          | some state =>
            if (MultiTapeCTM.Checker.localActions machine
                (state, finite.tapes.inputSymbol, finite.tapes.workTapeSymbols)).length = 2
            then st.1.headD false :: st.2.2
            else st.2.2)
      encSt encBits := by
    refine hopt.optionElimWithInput hacc ?_
    have hfin := ComputableInPolyTime.snd encSt
      (encFiniteConfig (k := k) (State := State) (Oracle := Empty))
    have hfst := ComputableInPolyTime.fst encSt
      (encFiniteConfig (k := k) (State := State) (Oracle := Empty))
    have hstate := ComputableInPolyTime.finiteCfg_state.comp
      (ComputableInPolyTime.finiteConfig_tapes.comp hfin)
    refine ComputableInPolyTime.finite_cases
      (branch := fun state p => match state with
        | none => p.1.2.2
        | some state =>
          if (MultiTapeCTM.Checker.localActions machine
              (state, p.2.tapes.inputSymbol, p.2.tapes.workTapeSymbols)).length = 2
          then p.1.1.headD false :: p.1.2.2
          else p.1.2.2)
      hstate fun state => ?_
    cases state with
    | none => exact hacc.comp hfst
    | some state =>
      have hview : ComputableInPolyTime
          (fun p : ExtractState k State × MultiTapeCTM.Checker.Storage k State =>
            (state, p.2.tapes.inputSymbol, p.2.tapes.workTapeSymbols))
          (encPair encSt encFiniteConfig)
          (encPair (encFinite State)
            (encPair (encFinEnum (Option Bool)) (encFinEnum (Fin k → Option Bool)))) := by
        fun_prop
      have hlen2 : ComputableInPolyTime
          (fun p : ExtractState k State × MultiTapeCTM.Checker.Storage k State =>
            decide ((MultiTapeCTM.Checker.localActions machine
              (state, p.2.tapes.inputSymbol, p.2.tapes.workTapeSymbols)).length = 2))
          (encPair encSt encFiniteConfig) encBool :=
        (ComputableInPolyTime.of_finite
          (fun view => decide ((MultiTapeCTM.Checker.localActions machine view).length = 2))).comp
            hview
      exact ComputableInPolyTime.ite_decide hlen2
        (ComputableInPolyTime.bitsCons (hb.comp hfst) (hacc.comp hfst))
        (hacc.comp hfst)
  exact hrem.prod (hnext.prod hnewAcc)

/-- Polynomial-time trace bit extractor from a width-`1` binary path certificate. -/
def extractBinaryBits {k : ℕ} {State : Type} (machine : MultiTapeCTM k Bool State)
    (p : List Bool × List Bool) : List Bool :=
  ((extractStep machine)^[p.2.length]
    (p.2, some (FiniteConfig.init machine.initial p.1), [])).2.2.reverse

@[fun_prop]
theorem computableInPolyTime_extractBinaryBits {k : ℕ} {State : Type} [Finite State]
    (machine : MultiTapeCTM k Bool State) :
    ComputableInPolyTime (extractBinaryBits machine) (encPair encBits encBits) encBits := by
  classical
  obtain ⟨c, hstorage⟩ := length_encFiniteConfig_le (k := k) (State := State) (Oracle := Empty)
  let encSt := encPair encBits
    (encPair (encOption (encFiniteConfig (k := k) (State := State) (Oracle := Empty))) encBits)
  have hcount : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.length)
      (encPair encBits encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encBits encBits)
  have hinit : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        ((p.2, some (FiniteConfig.init machine.initial p.1), []) : ExtractState k State))
      (encPair encBits encBits) encSt := by
    have hcfg : ComputableInPolyTime
        (fun p : List Bool × List Bool => FiniteConfig.init machine.initial p.1)
        (encPair encBits encBits) (encFiniteConfig (k := k) (State := State) (Oracle := Empty)) :=
      ComputableInPolyTime.finiteConfig_init
        (ComputableInPolyTime.fst encBits encBits) machine.initial
    exact (ComputableInPolyTime.snd encBits encBits).prod
      (((ComputableInPolyTime.optionSome _).comp hcfg).prod (ComputableInPolyTime.const []))
  have hloop := (ComputableInPolyTime.iterate_spec hcount hinit
    (computableInPolyTime_extractStep machine)
    (fun p i st => st.1.length ≤ p.2.length ∧ st.2.2.length ≤ i ∧
      ∀ finite, st.2.1 = some finite → FiniteConfig.SpaceBound p.1.length i 0 finite)
    (fun p => ⟨le_rfl, le_rfl, fun finite hf => by
      obtain rfl := Option.some.inj hf
      exact FiniteConfig.spaceBound_init machine.initial p.1 0⟩)
    (fun p i st hi hinv => by
      refine ⟨?_, ?_, ?_⟩
      · simpa only [extractStep, List.length_tail] using (Nat.sub_le st.1.length 1).trans hinv.1
      · cases hs : st.2.1 with
        | none => simpa [extractStep, hs] using hinv.2.1.trans (Nat.le_succ _)
        | some finite =>
          dsimp only [extractStep]
          simp only [hs, Option.elim_some]
          cases hts : finite.tapes.state with
          | none => exact hinv.2.1.trans (Nat.le_succ _)
          | some state =>
            dsimp only
            split_ifs
            · exact Nat.succ_le_succ hinv.2.1
            · exact hinv.2.1.trans (Nat.le_succ _)
      · intro next hnext
        cases hs : st.2.1 with
        | none => simp [extractStep, hs] at hnext
        | some finite =>
          dsimp only [extractStep] at hnext
          simp only [hs, Option.bind_some] at hnext
          exact MultiTapeCTM.Checker.indexStep_spaceBound machine (hinv.2.2 finite hs) hnext)
    (size := fun p => (2 * c + 5) * ((encPair encBits encBits p).length + 1))
    ((PolyBounded.const _).mul (PolyBounded.self.add (PolyBounded.const 1)))
    (fun p i st hi hinv => by
      have hi' : i ≤ p.2.length := hi
      have hinput := length_le_encPair_left encBits encBits p
      have hword := length_le_encPair_right encBits encBits p
      simp only [encBits_apply] at hinput hword
      have hst1 := hinv.1
      have hst2 := hinv.2.1.trans hi'
      cases hs : st.2.1 with
      | none =>
        simp only [encSt, length_encPair, encBits_apply, hs, encOption_none, List.length_nil]
        nlinarith
      | some finite =>
        have hfinite := hstorage p.1.length i 0 finite (hinv.2.2 finite hs)
        simp only [encSt, length_encPair, encBits_apply, hs, encOption_some, List.length_cons]
        nlinarith)).1
  exact ComputableInPolyTime.bitsReverse.comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hloop))

private theorem extractStep_iterate_spec {k : ℕ} {State : Type}
    (machine : MultiTapeCTM k Bool State) {count : ℕ} {word acc : List Bool}
    (hlen : word.length = count) {finite : MultiTapeCTM.Checker.Storage k State}
    {cfg : Cfg k Bool State finite.tapes.input} (hrep : finite.tapes.Represents cfg) :
    ((extractStep machine)^[count] (word, some finite, acc)).2.2.reverse =
      acc.reverse ++ extractBitsCfg machine cfg (MultiTapeCTM.binaryIndices count 1 word) := by
  induction count generalizing word acc finite cfg with
  | zero =>
    obtain rfl : word = [] := List.length_eq_zero_iff.mp hlen
    simp [MultiTapeCTM.binaryIndices, Cslib.BitString.listRows]
  | succ count ih =>
    cases word with
    | nil => simp at hlen
    | cons b rest =>
      have hrest : rest.length = count := by simpa using hlen
      have hrows := Cslib.BitString.listRows_succ_append count 1 (show ([b]).length = 1 by rfl)
        rest
      simp only [List.singleton_append] at hrows
      have hbin : MultiTapeCTM.binaryIndices (count + 1) 1 (b :: rest) =
          b.toNat :: MultiTapeCTM.binaryIndices count 1 rest := by
        simp only [MultiTapeCTM.binaryIndices, hrows, List.map_cons]
        cases b <;> rfl
      rw [Function.iterate_succ_apply, hbin]
      dsimp only [extractStep]
      cases hst : finite.tapes.state with
      | none =>
        have hcfg : cfg.Halted := hrep.state.symm.trans hst
        simp only [hst, List.headD_cons, List.tail_cons, Option.bind_some, Option.elim_some,
          extractBitsCfg, hcfg]
        have hind : MultiTapeCTM.Checker.indexStep machine finite b.toNat =
            if b.toNat = 0 then some finite else none := by
          simp [MultiTapeCTM.Checker.indexStep, hst]
        rw [hind]
        have hnone : ∀ n (rem a : List Bool),
            ((extractStep machine)^[n]
              (rem, (none : Option (MultiTapeCTM.Checker.Storage k State)), a)).2.2 = a := by
          intro n
          induction n with
          | zero => intros; rfl
          | succ n ihn =>
            intro rem a
            rw [Function.iterate_succ_apply]
            exact ihn _ _
        have hextr : ∀ c, extractBitsCfg machine cfg (MultiTapeCTM.binaryIndices count 1 c) = [] :=
          fun c => by
            cases count with
            | zero => rfl
            | succ m =>
              simp only [MultiTapeCTM.binaryIndices, Cslib.BitString.listRows,
                List.range_succ_eq_map,
                List.map_cons, extractBitsCfg, hcfg]
        by_cases hb0 : b.toNat = 0
        · simp only [hb0, ↓reduceIte]
          simpa [hextr rest] using ih hrest (acc := acc) hrep
        · simp only [hb0, ↓reduceIte, hnone, List.append_nil]
      | some state =>
        have ha := MultiTapeCTM.Checker.localActions_eq_actions machine hrep hst
        have hstep_eq : MultiTapeCTM.Checker.indexStep machine finite b.toNat =
            ((machine.actions cfg)[b.toNat]?).map
              (fun action => finite.step action Empty.elim Empty.elim) := by
          simp [MultiTapeCTM.Checker.indexStep, hst, ha]
        simp only [List.headD_cons, List.tail_cons, hst, ha, Option.bind_some, Option.elim_some]
        cases hget : (machine.actions cfg)[b.toNat]? with
        | none =>
          have hstep_none : machine.step? cfg b.toNat = none := by
            simp [MultiTapeCTM.step?, hget]
          simp only [hstep_eq, hget, Option.map_none, extractBitsCfg, ← hrep.state, hst,
            hstep_none]
          have hnone : ∀ n (rem a : List Bool),
              ((extractStep machine)^[n]
                (rem, (none : Option (MultiTapeCTM.Checker.Storage k State)), a)).2.2 = a := by
            intro n
            induction n with
            | zero => intros; rfl
            | succ n ihn =>
              intro rem a
              rw [Function.iterate_succ_apply]
              exact ihn _ _
          split_ifs
          · have hlt : b.toNat < (machine.actions cfg).length := by
              rename_i h2; rw [h2]; cases b <;> decide
            have hge := List.getElem?_eq_none_iff.mp hget
            omega
          · simp [hnone]
        | some action =>
          have hstep_some : machine.step? cfg b.toNat = some (action.apply cfg) := by
            simp [MultiTapeCTM.step?, hget]
          simp only [hstep_eq, hget, Option.map_some, extractBitsCfg, ← hrep.state, hst,
            hstep_some]
          have hrep' : (finite.step action Empty.elim Empty.elim).tapes.Represents
              (action.apply cfg) := by
            simpa [FiniteConfig.step] using FiniteCfg.Represents.step hrep action
          split_ifs with h2
          · have hb_eq : (b.toNat == 1) = b := by cases b <;> rfl
            have ih' := ih hrest (acc := b :: acc) hrep'
            simp only [List.reverse_cons, List.append_assoc, List.singleton_append, hb_eq] at ih' ⊢
            exact ih'
          · exact ih hrest (acc := acc) hrep'

theorem extractBinaryBits_eq {k : ℕ} {State : Type} (machine : MultiTapeCTM k Bool State)
    (input word : List Bool) :
    extractBinaryBits machine (input, word) =
      extractBitsCfg machine (Cfg.init machine.initial input)
        (MultiTapeCTM.binaryIndices word.length 1 word) := by
  have h := extractStep_iterate_spec machine (count := word.length) (acc := []) rfl
    (FiniteConfig.represents_init (Oracle := Empty) machine.initial input).tapes
  exact h

private abbrev FillState (k : ℕ) (State : Type) :=
  List Bool × MultiTapeCTM.Checker.Storage k State × List Bool

private def fillStep {k : ℕ} {State : Type} (machine : MultiTapeCTM k Bool State)
    (st : FillState k State) : FillState k State :=
  match st.2.1.tapes.state with
  | none => (st.1, st.2.1, false :: st.2.2)
  | some state =>
    let acts := MultiTapeCTM.Checker.localActions machine
      (state, st.2.1.tapes.inputSymbol, st.2.1.tapes.workTapeSymbols)
    if acts.length = 2 then
      let b := st.1.headD false
      let nextFinite := match acts[b.toNat]? with
        | some action => st.2.1.step action Empty.elim Empty.elim
        | none => st.2.1
      (st.1.tail, nextFinite, b :: st.2.2)
    else
      let nextFinite := match acts[0]? with
        | some action => st.2.1.step action Empty.elim Empty.elim
        | none => st.2.1
      (st.1, nextFinite, false :: st.2.2)

private theorem computableInPolyTime_fillStep {k : ℕ} {State : Type} [Finite State]
    (machine : MultiTapeCTM k Bool State) :
    ComputableInPolyTime (fillStep machine)
      (encPair encBits (encPair encFiniteConfig encBits))
      (encPair encBits (encPair encFiniteConfig encBits)) := by
  classical
  let encSt := encPair encBits
    (encPair (encFiniteConfig (k := k) (State := State) (Oracle := Empty)) encBits)
  have hbits : ComputableInPolyTime (fun st : FillState k State => st.1) encSt encBits :=
    ComputableInPolyTime.fst _ _
  have hfin : ComputableInPolyTime (fun st : FillState k State => st.2.1) encSt encFiniteConfig :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hacc : ComputableInPolyTime (fun st : FillState k State => st.2.2) encSt encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hstate := ComputableInPolyTime.finiteCfg_state.comp
    (ComputableInPolyTime.finiteConfig_tapes.comp hfin)
  refine ComputableInPolyTime.finite_cases
    (branch := fun state (st : FillState k State) => match state with
      | none => (st.1, st.2.1, false :: st.2.2)
      | some state =>
        let acts := MultiTapeCTM.Checker.localActions machine
          (state, st.2.1.tapes.inputSymbol, st.2.1.tapes.workTapeSymbols)
        if acts.length = 2 then
          let b := st.1.headD false
          let nextFinite := match acts[b.toNat]? with
            | some action => st.2.1.step action Empty.elim Empty.elim
            | none => st.2.1
          (st.1.tail, nextFinite, b :: st.2.2)
        else
          let nextFinite := match acts[0]? with
            | some action => st.2.1.step action Empty.elim Empty.elim
            | none => st.2.1
          (st.1, nextFinite, false :: st.2.2))
    hstate fun state => ?_
  cases state with
  | none =>
    exact hbits.prod
      (hfin.prod (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false) hacc))
  | some state =>
    have hview : ComputableInPolyTime
        (fun st : FillState k State =>
          (state, st.2.1.tapes.inputSymbol, st.2.1.tapes.workTapeSymbols))
        encSt
        (encPair (encFinite State)
          (encPair (encFinEnum (Option Bool)) (encFinEnum (Fin k → Option Bool)))) := by
      fun_prop
    have hacts : ComputableInPolyTime
        (fun st : FillState k State =>
          MultiTapeCTM.Checker.localActions machine
            (state, st.2.1.tapes.inputSymbol, st.2.1.tapes.workTapeSymbols))
        encSt (encList (encFinite (Turing.Action k Bool State))) :=
      (ComputableInPolyTime.of_finite (MultiTapeCTM.Checker.localActions machine)).comp hview
    have hlen2 : ComputableInPolyTime
        (fun st : FillState k State =>
          decide ((MultiTapeCTM.Checker.localActions machine
            (state, st.2.1.tapes.inputSymbol, st.2.1.tapes.workTapeSymbols)).length = 2))
        encSt encBool :=
      (ComputableInPolyTime.of_finite
        (fun view => decide ((MultiTapeCTM.Checker.localActions machine view).length = 2))).comp
          hview
    have hb : ComputableInPolyTime (fun st : FillState k State => st.1.headD false) encSt encBool :=
      (ComputableInPolyTime.headD false).comp hbits
    have hidx : ComputableInPolyTime (fun st : FillState k State => (st.1.headD false).toNat)
        encSt encUnary :=
      (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encUnary)
        (fun b : Bool => b.toNat)).comp hb
    have hsel2 := (hacts.getElem? (encA :=
      encFinite (Turing.Action k Bool State)) hidx).finite_cases
      (branch := fun sel (st : FillState k State) =>
        match sel with
        | some action => st.2.1.step action Empty.elim Empty.elim
        | none => st.2.1)
      fun sel => by
        cases sel with
        | none => exact hfin
        | some action =>
          exact (ComputableInPolyTime.finiteConfig_step action Empty.elim Empty.elim).comp hfin
    have hsel1 := (hacts.getElem? (encA := encFinite (Turing.Action k Bool State))
        (ComputableInPolyTime.const 0)).finite_cases
      (branch := fun sel (st : FillState k State) =>
        match sel with
        | some action => st.2.1.step action Empty.elim Empty.elim
        | none => st.2.1)
      fun sel => by
        cases sel with
        | none => exact hfin
        | some action =>
          exact (ComputableInPolyTime.finiteConfig_step action Empty.elim Empty.elim).comp hfin
    have hthen := (ComputableInPolyTime.bitsTail.comp hbits).prod
      (hsel2.prod (ComputableInPolyTime.bitsCons hb hacc))
    have helse := hbits.prod
      (hsel1.prod (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false) hacc))
    exact ComputableInPolyTime.ite_decide hlen2 hthen helse

/-- Polynomial-time path certificate reconstructor from extracted binary branching choices. -/
def fillBinaryCert {k : ℕ} {State : Type} (machine : MultiTapeCTM k Bool State)
    (clock : Polynomial ℕ) (p : List Bool × List Bool) : List Bool :=
  ((fillStep machine)^[clock.eval p.1.length]
    (p.2, FiniteConfig.init machine.initial p.1, [])).2.2.reverse

@[fun_prop]
theorem computableInPolyTime_fillBinaryCert {k : ℕ} {State : Type} [Finite State]
    (machine : MultiTapeCTM k Bool State) (clock : Polynomial ℕ) :
    ComputableInPolyTime (fillBinaryCert machine clock) (encPair encBits encBits) encBits := by
  classical
  obtain ⟨c, hstorage⟩ := length_encFiniteConfig_le (k := k) (State := State) (Oracle := Empty)
  let encSt := encPair encBits
    (encPair (encFiniteConfig (k := k) (State := State) (Oracle := Empty)) encBits)
  have hcount : ComputableInPolyTime (fun p : List Bool × List Bool => clock.eval p.1.length)
      (encPair encBits encBits) encUnary :=
    (ComputableInPolyTime.unary_eval clock).comp
      (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encBits))
  obtain ⟨cp, dp, hcp⟩ := (show PolyBounded (fun p => (encPair encBits encBits p).length)
      (fun p => clock.eval p.1.length) by
    simpa only [encUnary_apply, List.length_replicate] using hcount.polyBounded_length).exists_le
  have hinit : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        ((p.2, FiniteConfig.init (Oracle := Empty) machine.initial p.1, []) : FillState k State))
      (encPair encBits encBits) encSt := by
    have hcfg : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          FiniteConfig.init (Oracle := Empty) machine.initial p.1)
        (encPair encBits encBits) (encFiniteConfig (k := k) (State := State) (Oracle := Empty)) :=
      ComputableInPolyTime.finiteConfig_init
        (ComputableInPolyTime.fst encBits encBits) machine.initial
    exact (ComputableInPolyTime.snd encBits encBits).prod
      (hcfg.prod (ComputableInPolyTime.const []))
  have hinv_step : ∀ (p : List Bool × List Bool) i st, i < clock.eval p.1.length →
      (st.1.length ≤ p.2.length ∧ st.2.2.length ≤ i ∧
        FiniteConfig.SpaceBound p.1.length i 0 st.2.1) →
      ((fillStep machine st).1.length ≤ p.2.length ∧
        (fillStep machine st).2.2.length ≤ i + 1 ∧
        FiniteConfig.SpaceBound p.1.length (i + 1) 0 (fillStep machine st).2.1) := by
    intro p i st _ hinv
    dsimp only [fillStep]
    cases hts : st.2.1.tapes.state with
    | none =>
      refine ⟨hinv.1, Nat.succ_le_succ hinv.2.1, hinv.2.2.mono le_rfl (Nat.le_succ _) le_rfl⟩
    | some state =>
      dsimp only
      split_ifs
      · refine ⟨(by simp only [List.length_tail]; exact (Nat.sub_le _ 1).trans hinv.1),
          Nat.succ_le_succ hinv.2.1, ?_⟩
        cases _ : (MultiTapeCTM.Checker.localActions machine
            (state, st.2.1.tapes.inputSymbol,
              st.2.1.tapes.workTapeSymbols))[(st.1.headD false).toNat]? with
        | none => exact hinv.2.2.mono le_rfl (Nat.le_succ _) le_rfl
        | some action => exact hinv.2.2.step action Empty.elim Empty.elim
      · refine ⟨hinv.1, Nat.succ_le_succ hinv.2.1, ?_⟩
        cases _ : (MultiTapeCTM.Checker.localActions machine
            (state, st.2.1.tapes.inputSymbol, st.2.1.tapes.workTapeSymbols))[0]? with
        | none => exact hinv.2.2.mono le_rfl (Nat.le_succ _) le_rfl
        | some action => exact hinv.2.2.step action Empty.elim Empty.elim
  let sizeFn : List Bool × List Bool → ℕ := fun p =>
    2 * ((encPair encBits encBits p).length + 1) +
      2 * (cp * ((encPair encBits encBits p).length + 1) ^ dp) +
      2 * (c * ((encPair encBits encBits p).length +
        cp * ((encPair encBits encBits p).length + 1) ^ dp + 1)) + 8
  have hSize : PolyBounded (fun p : List Bool × List Bool => (encPair encBits encBits p).length)
      sizeFn := by
    have h1 := PolyBounded.self
      (size := fun p : List Bool × List Bool => (encPair encBits encBits p).length)
    have h2 : PolyBounded (fun p => (encPair encBits encBits p).length)
        (fun p => cp * ((encPair encBits encBits p).length + 1) ^ dp) :=
      (PolyBounded.const cp).mul ((h1.add (PolyBounded.const 1)).pow dp)
    have h3 : PolyBounded (fun p => (encPair encBits encBits p).length)
        (fun p => c * ((encPair encBits encBits p).length +
          cp * ((encPair encBits encBits p).length + 1) ^ dp + 1)) :=
      (PolyBounded.const c).mul ((h1.add h2).add (PolyBounded.const 1))
    exact (((PolyBounded.const 2).mul (h1.add (PolyBounded.const 1))).add
      ((PolyBounded.const 2).mul h2)).add (((PolyBounded.const 2).mul h3).add (PolyBounded.const 8))
  have hloop := (ComputableInPolyTime.iterate_spec hcount hinit
    (computableInPolyTime_fillStep machine)
    (fun p i st => st.1.length ≤ p.2.length ∧ st.2.2.length ≤ i ∧
      FiniteConfig.SpaceBound p.1.length i 0 st.2.1)
    (fun p => ⟨le_rfl, le_rfl, FiniteConfig.spaceBound_init machine.initial p.1 0⟩)
    hinv_step
    (size := sizeFn) hSize
    (fun p i st hi hinv => by
      have hinput := length_le_encPair_left encBits encBits p
      have hword := length_le_encPair_right encBits encBits p
      simp only [encBits_apply] at hinput hword
      have hi_le : i ≤ cp * ((encPair encBits encBits p).length + 1) ^ dp :=
        Nat.le_trans hi (hcp p)
      have hfinite := hstorage p.1.length i 0 st.2.1 hinv.2.2
      have hfine_le : (encFiniteConfig st.2.1).length ≤
          c * ((encPair encBits encBits p).length +
            cp * ((encPair encBits encBits p).length + 1) ^ dp + 1) :=
        hfinite.trans (Nat.mul_le_mul_left c (by omega))
      have hst1 : st.1.length ≤ (encPair encBits encBits p).length := hinv.1.trans hword
      have hst2 : st.2.2.length ≤ cp * ((encPair encBits encBits p).length + 1) ^ dp :=
        hinv.2.1.trans hi_le
      have hlen : (encSt st).length ≤ sizeFn p := by
        simp only [encSt, length_encPair, encBits_apply]
        dsimp only [sizeFn]
        linarith
      exact hlen)).1
  exact ComputableInPolyTime.bitsReverse.comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hloop))

private theorem binaryWord_one_zero : Cslib.BitString.binaryWord 1 0 = [false] := by
  apply Cslib.BitString.binaryValue_injective_of_length_eq
  · rw [Cslib.BitString.length_binaryWord (w := 1) (a := 0) (by decide)]; rfl
  · rw [Cslib.BitString.binaryValue_binaryWord 1 0]; rfl

private theorem binaryWord_one_bool (b : Bool) : Cslib.BitString.binaryWord 1 b.toNat = [b] := by
  apply Cslib.BitString.binaryValue_injective_of_length_eq
  · rw [Cslib.BitString.length_binaryWord (w := 1) (a := b.toNat) (by cases b <;> decide)]; rfl
  · rw [Cslib.BitString.binaryValue_binaryWord 1 b.toNat]
    cases b <;> rfl

private theorem fillStep_iterate_spec {k : ℕ} {State : Type}
    (machine : MultiTapeCTM k Bool State) (fuel : ℕ) (bits acc : List Bool)
    {finite : MultiTapeCTM.Checker.Storage k State}
    {cfg : Cfg k Bool State finite.tapes.input} (hrep : finite.tapes.Represents cfg) :
    ((fillStep machine)^[fuel] (bits, finite, acc)).2.2.reverse =
      acc.reverse ++ MultiTapeCTM.binaryCertificate 1 (fillCfg machine fuel cfg bits) := by
  induction fuel generalizing bits acc finite cfg with
  | zero => simp [fillCfg, MultiTapeCTM.binaryCertificate]
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    dsimp only [fillStep]
    cases hst : finite.tapes.state with
    | none =>
      have hcfg : cfg.Halted := hrep.state.symm.trans hst
      simp only [fillCfg, hcfg, MultiTapeCTM.binaryCertificate, List.flatMap_cons,
        binaryWord_one_zero]
      have ih' := ih bits (false :: acc) hrep
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at ih' ⊢
      exact ih'
    | some state =>
      have ha := MultiTapeCTM.Checker.localActions_eq_actions machine hrep hst
      have hcfg_st : cfg.state = some state := hrep.state.symm.trans hst
      simp only [ha]
      rw [fillCfg, hcfg_st]
      dsimp only
      by_cases h2 : (machine.actions cfg).length = 2
      · simp only [h2, ↓reduceIte]
        have hlt : (bits.headD false).toNat < (machine.actions cfg).length := by
          rw [h2]; cases bits.headD false <;> decide
        cases hget : (machine.actions cfg)[(bits.headD false).toNat]? with
        | none => exact (Nat.not_lt_of_ge (List.getElem?_eq_none_iff.mp hget) hlt).elim
        | some action =>
          have hstep : machine.step? cfg (bits.headD false).toNat = some (action.apply cfg) := by
            rw [MultiTapeCTM.step?, hget]; rfl
          have hrep' : (finite.step action Empty.elim Empty.elim).tapes.Represents
              (action.apply cfg) := by
            simpa [FiniteConfig.step] using FiniteCfg.Represents.step hrep action
          rw [hstep]
          dsimp only
          simp only [MultiTapeCTM.binaryCertificate, List.flatMap_cons, binaryWord_one_bool]
          have ih' := ih bits.tail (bits.headD false :: acc) hrep'
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append,
            MultiTapeCTM.binaryCertificate] at ih'
          exact ih'
      · simp only [h2, ↓reduceIte]
        cases h0 : (machine.actions cfg)[0]? with
        | none =>
          simp only [MultiTapeCTM.step?, h0, Option.map_none, MultiTapeCTM.binaryCertificate,
            List.flatMap_cons, binaryWord_one_zero]
          have ih' := ih bits (false :: acc) hrep
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at ih' ⊢
          exact ih'
        | some action =>
          have hstep : machine.step? cfg 0 = some (action.apply cfg) := by
            rw [MultiTapeCTM.step?, h0]; rfl
          have hrep' : (finite.step action Empty.elim Empty.elim).tapes.Represents
              (action.apply cfg) := by
            simpa [FiniteConfig.step] using FiniteCfg.Represents.step hrep action
          rw [hstep]
          dsimp only
          simp only [MultiTapeCTM.binaryCertificate, List.flatMap_cons, binaryWord_one_zero]
          have ih' := ih bits (false :: acc) hrep'
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append,
            MultiTapeCTM.binaryCertificate] at ih'
          exact ih'

theorem fillBinaryCert_eq {k : ℕ} {State : Type} (machine : MultiTapeCTM k Bool State)
    (clock : Polynomial ℕ) (input bits : List Bool) :
    fillBinaryCert machine clock (input, bits) =
      MultiTapeCTM.binaryCertificate 1
        (fillCfg machine (clock.eval input.length) (Cfg.init machine.initial input) bits) := by
  have h := fillStep_iterate_spec machine (clock.eval input.length) bits []
    (FiniteConfig.represents_init (Oracle := Empty) machine.initial input).tapes
  exact h

end BinaryTraceMaps

section ActionBounds

private theorem length_fmap_list {α β : Type} (f : α → β) (l : List α) :
    (f <$> l).length = l.length :=
  List.length_map _

theorem actions_ofDeterministic_le_one {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) (input : List Bool) (cfg : Cfg k Bool State input) :
    ((MultiTapeCTM.ofDeterministic tm).actions cfg).length ≤ 1 := by
  cases hs : cfg.state with
  | none => exact (MultiTapeCTM.actions_of_halted _ hs).symm ▸ Nat.zero_le _
  | some s => simp [MultiTapeCTM.actions_ofDeterministic tm cfg s hs]

theorem actions_guessMachine_le_two (input : List Bool) (cfg : Cfg 0 Bool Unit input) :
    (MultiTapeCTM.guessMachine.actions cfg).length ≤ 2 := by
  cases hs : cfg.state with
  | none => exact (MultiTapeCTM.actions_of_halted _ hs).symm ▸ Nat.zero_le _
  | some s =>
    simp only [MultiTapeCTM.actions, hs, MultiTapeCTM.guessMachine]
    cases Cfg.inputSymbol cfg <;> simp

theorem actions_extendTapes_le {k k' : ℕ} {State : Type}
    (M : MultiTapeCTM k Bool State) (e : Fin k ↪ Fin k') {B : ℕ}
    (hM : ∀ x (cfg : Cfg k Bool State x), (M.actions cfg).length ≤ B)
    (x : List Bool) (cfg : Cfg k' Bool State x) :
    (MultiTapeCTM.actions (M.extendTapes e) cfg).length ≤ B := by
  cases hs : cfg.state with
  | none => exact (MultiTapeCTM.actions_of_halted (M.extendTapes e) hs).symm ▸ Nat.zero_le _
  | some s =>
    let cfg0 : Cfg k Bool State x :=
      { state := some s
        inputPos := cfg.inputPos
        workTapes := fun i => cfg.workTapes (e i)
        workTapePos := fun i => cfg.workTapePos (e i)
        output := cfg.output }
    have hcfg0_st : cfg0.state = some s := rfl
    have hact : (MultiTapeCTM.actions (M.extendTapes e) cfg).length = (M.actions cfg0).length := by
      simp only [MultiTapeCTM.actions, hs, hcfg0_st, MultiTapeMachine.extendTapes_tr,
        List.length_map, length_fmap_list]
      rfl
    rw [hact]
    exact hM x cfg0

theorem actions_outputToTape_le {k : ℕ} {State : Type}
    (M : MultiTapeCTM k Bool State) {B : ℕ}
    (hM : ∀ x (cfg : Cfg k Bool State x), (M.actions cfg).length ≤ B)
    (x : List Bool) (cfg : Cfg (k + 1) Bool State x) :
    (MultiTapeCTM.actions M.outputToTape cfg).length ≤ B := by
  cases hs : cfg.state with
  | none => exact (MultiTapeCTM.actions_of_halted M.outputToTape hs).symm ▸ Nat.zero_le _
  | some s =>
    let cfg0 : Cfg k Bool State x :=
      { state := some s
        inputPos := cfg.inputPos
        workTapes := fun i => cfg.workTapes i.castSucc
        workTapePos := fun i => cfg.workTapePos i.castSucc
        output := cfg.output }
    have hcfg0_st : cfg0.state = some s := rfl
    have hact : (MultiTapeCTM.actions M.outputToTape cfg).length = (M.actions cfg0).length := by
      simp only [MultiTapeCTM.actions, hs, hcfg0_st, MultiTapeMachine.outputToTape_tr,
        List.length_map, length_fmap_list]
      rfl
    rw [hact]
    exact hM x cfg0

theorem actions_inputFromTape_le {k : ℕ} {State : Type}
    (M : MultiTapeCTM k Bool State) {B : ℕ}
    (hM : ∀ x (cfg : Cfg k Bool State x), (M.actions cfg).length ≤ B)
    (x : List Bool) (cfg : Cfg (k + 2) Bool State x) :
    (MultiTapeCTM.actions M.inputFromTape cfg).length ≤ B := by
  cases hs : cfg.state with
  | none => exact (MultiTapeCTM.actions_of_halted M.inputFromTape hs).symm ▸ Nat.zero_le _
  | some s =>
    cases hb : Cfg.workTapeSymbols cfg (Fin.natAdd k 0) with
    | none =>
      let cfg0 : Cfg k Bool State [] :=
        { state := some s
          inputPos := ⟨0, by decide⟩
          workTapes := fun i t => cfg.workTapes (i.castAdd 2) t
          workTapePos := fun i => cfg.workTapePos (i.castAdd 2)
          output := [] }
      have hcfg0_st : cfg0.state = some s := rfl
      have hsym : Cfg.inputSymbol cfg0 = none := by simp [cfg0, Cfg.inputSymbol]
      have hwork : Cfg.workTapeSymbols cfg0 = fun i => Cfg.workTapeSymbols cfg (i.castAdd 2) :=
        rfl
      have hact : (MultiTapeCTM.actions M.inputFromTape cfg).length =
          (M.actions cfg0).length := by
        simp only [MultiTapeCTM.actions, hs, hcfg0_st, MultiTapeMachine.inputFromTape_tr,
          List.length_map, length_fmap_list, hb, hsym, hwork]
      rw [hact]
      exact hM [] cfg0
    | some v =>
      let cfg0 : Cfg k Bool State [v] :=
        { state := some s
          inputPos := ⟨1, by simp⟩
          workTapes := fun i t => cfg.workTapes (i.castAdd 2) t
          workTapePos := fun i => cfg.workTapePos (i.castAdd 2)
          output := [] }
      have hcfg0_st : cfg0.state = some s := rfl
      have hsym : Cfg.inputSymbol cfg0 = some v := by simp [cfg0, Cfg.inputSymbol]
      have hwork : Cfg.workTapeSymbols cfg0 = fun i => Cfg.workTapeSymbols cfg (i.castAdd 2) :=
        rfl
      have hact : (MultiTapeCTM.actions M.inputFromTape cfg).length =
          (M.actions cfg0).length := by
        simp only [MultiTapeCTM.actions, hs, hcfg0_st, MultiTapeMachine.inputFromTape_tr,
          List.length_map, length_fmap_list, hb, hsym, hwork]
      rw [hact]
      exact hM [v] cfg0

theorem actions_seq_le {k : ℕ} {State₀ State₁ : Type}
    (M₀ : MultiTapeCTM k Bool State₀) (M₁ : MultiTapeCTM k Bool State₁) {B : ℕ}
    (hM₀ : ∀ x (cfg : Cfg k Bool State₀ x), (M₀.actions cfg).length ≤ B)
    (hM₁ : ∀ x (cfg : Cfg k Bool State₁ x), (M₁.actions cfg).length ≤ B)
    (x : List Bool) (cfg : Cfg k Bool (State₀ ⊕ State₁) x) :
    (MultiTapeCTM.actions (M₀.seq M₁) cfg).length ≤ B := by
  cases hs : cfg.state with
  | none => exact (MultiTapeCTM.actions_of_halted (M₀.seq M₁) hs).symm ▸ Nat.zero_le _
  | some s =>
    rcases s with s₀ | s₁
    · let cfg0 : Cfg k Bool State₀ x := { cfg with state := some s₀ }
      have hcfg0_st : cfg0.state = some s₀ := rfl
      have hact : (MultiTapeCTM.actions (M₀.seq M₁) cfg).length = (M₀.actions cfg0).length := by
        simp only [MultiTapeCTM.actions, hs, hcfg0_st, MultiTapeMachine.seq, List.length_map,
          length_fmap_list]
        rfl
      rw [hact]; exact hM₀ x cfg0
    · let cfg1 : Cfg k Bool State₁ x := { cfg with state := some s₁ }
      have hcfg1_st : cfg1.state = some s₁ := rfl
      have hact : (MultiTapeCTM.actions (M₀.seq M₁) cfg).length = (M₁.actions cfg1).length := by
        simp only [MultiTapeCTM.actions, hs, hcfg1_st, MultiTapeMachine.seq, List.length_map,
          length_fmap_list]
        rfl
      rw [hact]; exact hM₁ x cfg1

theorem actions_comp_le {k₀ k₁ : ℕ} {State₀ State₁ : Type}
    (M₁ : MultiTapeCTM k₁ Bool State₁) (M₀ : MultiTapeCTM k₀ Bool State₀)
    (mark : Bool) {B : ℕ} (hB : 1 ≤ B)
    (hM₀ : ∀ x (cfg : Cfg k₀ Bool State₀ x), (M₀.actions cfg).length ≤ B)
    (hM₁ : ∀ x (cfg : Cfg k₁ Bool State₁ x), (M₁.actions cfg).length ≤ B)
    (x : List Bool)
    (cfg : Cfg (k₁ + k₀ + 2) Bool
      (State₀ ⊕ ((MultiTapeTM.MarkWorkState ⊕ MultiTapeTM.RewindWorkState) ⊕ State₁)) x) :
    (MultiTapeCTM.actions (M₁.comp M₀ mark) cfg).length ≤ B := by
  refine actions_seq_le _ _ ?_ ?_ x cfg
  · exact actions_extendTapes_le _ _ (actions_outputToTape_le _ (actions_extendTapes_le _ _ hM₀))
  · refine actions_seq_le _ _ ?_ (actions_inputFromTape_le _ (actions_extendTapes_le _ _ hM₁))
    intro x' cfg'
    exact (actions_ofDeterministic_le_one _ x' cfg').trans hB

end ActionBounds

end Papers.lipics_mfcs_2025_43
