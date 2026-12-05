module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavio T. Principato, Javier Esparza,
   Philipp Czerner, "Undecidability of the Emptiness Problem for Weak Models of Distributed
   Computing", arXiv:2504.07339, https://arxiv.org/abs/2504.07339. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07339.Defs
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.Halting
public import Mathlib.Computability.TuringMachine.PostTuringMachine
public import CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Universal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card

/-!
# Universal TM0 Bridge and Primitive-Recursive Distributed Machine Encoding

This module bridges Mathlib/CslibFrontier's universal two-way single-tape Turing machine
`Turing.TM0.Universal.M₀'` to the right-infinite blank-tape `TuringMachine` model of
`Papers.arxiv_2504_07339.Defs`, and defines the canonical `Primcodable` table representation
`EncodedMachine` of finite distributed machines together with machine isomorphisms and
primitive-recursive construction helpers.

## Main definitions

- `Papers.arxiv_2504_07339.FoldedSym`, `FoldedState`, `foldedTM`: folded right-infinite
  blank-tape TM simulating any finite `Turing.TM0.Machine` on an input word `w`.
- `Papers.arxiv_2504_07339.tmOfCode`: blank-tape TM halting iff `c.eval 0` terminates.
- `Papers.arxiv_2504_07339.DistributedMachine.Iso`: label/state isomorphism of distributed
  machines.
- `Papers.arxiv_2504_07339.EncodedMachine`: explicit finite table representation of a
  distributed machine (`Primcodable`).
- `Papers.arxiv_2504_07339.IsValidAutomaton`, `LanguageEmpty`: decision problem predicates for
  each equivalence class.

## Main results

- `Papers.arxiv_2504_07339.foldedTM_haltsOnBlankTape_iff`: halting equivalence for `foldedTM`.
- `Papers.arxiv_2504_07339.tmOfCode_haltsOnBlankTape_iff`: reduction from `Nat.Partrec.Code`
  halting at `0`.
- `Papers.arxiv_2504_07339.EncodedMachine.ofMachine_iso`: every finite machine over `Fin nΛ`,
  `Fin nQ` has an isomorphic `WellFormed` encoding.
- `Papers.arxiv_2504_07339.EncodedMachine.primrec_mkFromFn`: primitive-recursive table builder.
-/

namespace Papers.arxiv_2504_07339

public section

universe u v w₁ w₂

/-! ### Part 1: Folded Right-Infinite Blank-Tape Simulation of `Turing.TM0` -/

/-- Two-track folded tape symbol with dedicated blank and left-end sentinel. -/
inductive FoldedSym (Γ : Type) : Type
  | blank : FoldedSym Γ
  | leftEnd : FoldedSym Γ
  | cell : Γ → Γ → FoldedSym Γ
  deriving DecidableEq

/-- Positive-track (`≥ 0`) symbol stored in a `FoldedSym`. -/
@[expose] def FoldedSym.pos {Γ : Type} [Inhabited Γ] : FoldedSym Γ → Γ
  | .cell p _ => p
  | _ => default

/-- Negative-track (`< 0`) symbol stored in a `FoldedSym`. -/
@[expose] def FoldedSym.neg {Γ : Type} [Inhabited Γ] : FoldedSym Γ → Γ
  | .cell _ n => n
  | _ => default

/-- Positive track of `FoldedSym.cell p n`. -/
theorem FoldedSym.pos_cell {Γ : Type} [Inhabited Γ] (p n : Γ) :
    (FoldedSym.cell p n).pos = p := by rfl

/-- Negative track of `FoldedSym.cell p n`. -/
theorem FoldedSym.neg_cell {Γ : Type} [Inhabited Γ] (p n : Γ) :
    (FoldedSym.cell p n).neg = n := by rfl

instance FoldedSym.instFinite {Γ : Type} [Finite Γ] : Finite (FoldedSym Γ) := by
  refine Finite.of_injective (β := Unit ⊕ Unit ⊕ (Γ × Γ))
    (fun s ↦ match s with
      | .blank => Sum.inl ()
      | .leftEnd => Sum.inr (Sum.inl ())
      | .cell p n => Sum.inr (Sum.inr (p, n))) ?_
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

/-- Control states of `foldedTM M w` (input initialization + two-track TM0 simulation). -/
inductive FoldedState (Λ : Type) (L : ℕ) : Type
  | start : FoldedState Λ L
  | writeInput : Fin L → FoldedState Λ L
  | rewind : FoldedState Λ L
  | sim : Bool → Λ → FoldedState Λ L
  | returnLeft : Bool → Λ → FoldedState Λ L
  | stepLeft : Bool → Λ → FoldedState Λ L
  deriving DecidableEq

instance FoldedState.instFinite {Λ : Type} {L : ℕ} [Finite Λ] : Finite (FoldedState Λ L) := by
  refine Finite.of_injective
    (β := Unit ⊕ Fin L ⊕ Unit ⊕ (Bool × Λ) ⊕ (Bool × Λ) ⊕ (Bool × Λ))
    (fun s ↦ match s with
      | .start => Sum.inl ()
      | .writeInput i => Sum.inr (Sum.inl i)
      | .rewind => Sum.inr (Sum.inr (Sum.inl ()))
      | .sim b q => Sum.inr (Sum.inr (Sum.inr (Sum.inl (b, q))))
      | .returnLeft b q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (b, q)))))
      | .stepLeft b q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, q)))))) ?_
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

/-- Right-infinite blank-tape `TuringMachine` simulating `M : Turing.TM0.Machine Γ Λ` on input
word `w : List Γ` by folding the two-way tape around cell `0` (`leftEnd`). -/
@[expose] def foldedTM {Γ Λ : Type} [Finite Γ] [Finite Λ] [Inhabited Γ] [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) (w : List Γ) : TuringMachine.{0, 0} where
  Q := FoldedState Λ w.length
  finiteQ := inferInstance
  q0 := .start
  acceptStates := ∅
  Γ := FoldedSym Γ
  finiteΓ := inferInstance
  inputAlphabet := ∅
  blank := .blank
  blank_not_mem := False.elim
  delta q s :=
    match q with
    | .start =>
      if h : 0 < w.length then
        some (.writeInput ⟨0, h⟩, .leftEnd, .right)
      else
        some (.sim false default, .leftEnd, .right)
    | .writeInput i =>
      if h : i.val + 1 < w.length then
        some (.writeInput ⟨i.val + 1, h⟩, .cell (w.get i) default, .right)
      else
        some (.rewind, .cell (w.get i) default, .left)
    | .rewind =>
      match s with
      | .leftEnd => some (.sim false default, .leftEnd, .right)
      | _ => some (.rewind, s, .left)
    | .returnLeft side q' =>
      some (.sim side q', s, .left)
    | .stepLeft side q' =>
      match s with
      | .leftEnd => some (.sim (!side) q', .leftEnd, .right)
      | _ => some (.returnLeft side q', s, .right)
    | .sim side q0 =>
      let a := if side then s.neg else s.pos
      match M q0 a with
      | none => none
      | some (q', .write b) =>
        some (.returnLeft side q', if side then .cell s.pos b else .cell b s.neg, .right)
      | some (q', .move .right) =>
        if side then some (.stepLeft true q', s, .left)
        else some (.sim false q', s, .right)
      | some (q', .move .left) =>
        if side then some (.sim true q', s, .right)
        else some (.stepLeft false q', s, .left)
  delta_accept _ h := h.elim

/-- State space of `foldedTM M w`. -/
theorem foldedTM_Q {Γ Λ : Type} [Finite Γ] [Finite Λ] [Inhabited Γ] [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) (w : List Γ) :
    (foldedTM M w).Q = FoldedState Λ w.length := by rfl

/-- Tape alphabet of `foldedTM M w`. -/
theorem foldedTM_Γ {Γ Λ : Type} [Finite Γ] [Finite Λ] [Inhabited Γ] [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) (w : List Γ) :
    (foldedTM M w).Γ = FoldedSym Γ := by rfl

/-- Transition of `foldedTM M w` on `.start`. -/
theorem foldedTM_delta_start {Γ Λ : Type} [Finite Γ] [Finite Λ] [Inhabited Γ] [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) (w : List Γ) (s : FoldedSym Γ) :
    (foldedTM M w).delta .start s =
      if h : 0 < w.length then some (.writeInput ⟨0, h⟩, .leftEnd, .right)
      else some (.sim false default, .leftEnd, .right) := by rfl

/-- Transition of `foldedTM M w` on `.writeInput i`. -/
theorem foldedTM_delta_writeInput {Γ Λ : Type} [Finite Γ] [Finite Λ] [Inhabited Γ] [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) (w : List Γ) (i : Fin w.length) (s : FoldedSym Γ) :
    (foldedTM M w).delta (.writeInput i) s =
      if h : i.val + 1 < w.length then
        some (.writeInput ⟨i.val + 1, h⟩, .cell (w.get i) default, .right)
      else some (.rewind, .cell (w.get i) default, .left) := by rfl

/-- Transition of `foldedTM M w` on `.rewind`. -/
theorem foldedTM_delta_rewind {Γ Λ : Type} [Finite Γ] [Finite Λ] [Inhabited Γ] [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) (w : List Γ) (s : FoldedSym Γ) :
    (foldedTM M w).delta .rewind s =
      match s with
      | .leftEnd => some (.sim false default, .leftEnd, .right)
      | _ => some (.rewind, s, .left) := by rfl

/-- Transition of `foldedTM M w` on `.returnLeft side q'`. -/
theorem foldedTM_delta_returnLeft {Γ Λ : Type} [Finite Γ] [Finite Λ] [Inhabited Γ] [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) (w : List Γ) (side : Bool) (q' : Λ) (s : FoldedSym Γ) :
    (foldedTM M w).delta (.returnLeft side q') s = some (.sim side q', s, .left) := by rfl

/-- Transition of `foldedTM M w` on `.stepLeft side q'`. -/
theorem foldedTM_delta_stepLeft {Γ Λ : Type} [Finite Γ] [Finite Λ] [Inhabited Γ] [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) (w : List Γ) (side : Bool) (q' : Λ) (s : FoldedSym Γ) :
    (foldedTM M w).delta (.stepLeft side q') s =
      match s with
      | .leftEnd => some (.sim (!side) q', .leftEnd, .right)
      | _ => some (.returnLeft side q', s, .right) := by rfl

/-- Transition of `foldedTM M w` on `.sim side q0`. -/
theorem foldedTM_delta_sim {Γ Λ : Type} [Finite Γ] [Finite Λ] [Inhabited Γ] [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) (w : List Γ) (side : Bool) (q0 : Λ) (s : FoldedSym Γ) :
    (foldedTM M w).delta (.sim side q0) s =
      let a := if side then s.neg else s.pos
      match M q0 a with
      | none => none
      | some (q', .write b) =>
        some (.returnLeft side q', if side then .cell s.pos b else .cell b s.neg, .right)
      | some (q', .move .right) =>
        if side then some (.stepLeft true q', s, .left) else some (.sim false q', s, .right)
      | some (q', .move .left) =>
        if side then some (.sim true q', s, .right) else some (.stepLeft false q', s, .left) := by
  rfl

private theorem run_eq_some_iff_reaches (T : TuringMachine.{0, 0}) (c : TMCfg T) :
    (∃ n, T.run n = some c) ↔ StateTransition.Reaches T.step T.initCfg c := by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing c with
    | zero =>
      rw [TuringMachine.run_zero, Option.some.injEq] at hn
      rw [← hn]; exact Relation.ReflTransGen.refl
    | succ n ih =>
      rw [TuringMachine.run_succ] at hn
      cases hr : T.run n with
      | none => rw [hr] at hn; cases hn
      | some c₀ =>
        rw [hr, Option.bind_some] at hn
        exact (ih c₀ hr).tail hn
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, by rw [TuringMachine.run_succ, hn, Option.bind_some]; exact hstep⟩

private theorem haltsOnBlankTape_iff_eval_dom (T : TuringMachine.{0, 0}) :
    T.HaltsOnBlankTape ↔ (StateTransition.eval T.step T.initCfg).Dom := by
  rw [T.haltsOnBlankTape_iff]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨c, hrun, hstep⟩ := (T.haltsAt_iff n).mp hn
    have hmem : c ∈ StateTransition.eval T.step T.initCfg :=
      StateTransition.mem_eval.mpr ⟨(run_eq_some_iff_reaches T c).mp ⟨n, hrun⟩, hstep⟩
    exact Part.dom_iff_mem.mpr ⟨c, hmem⟩
  · intro hdom
    obtain ⟨c, hmem⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨hreach, hstep⟩ := StateTransition.mem_eval.mp hmem
    obtain ⟨n, hrun⟩ := (run_eq_some_iff_reaches T c).mpr hreach
    exact ⟨n, (T.haltsAt_iff n).mpr ⟨c, hrun, hstep⟩⟩

/-- Simulation relation between a `TM0.Cfg Γ Λ` and a `TMCfg (foldedTM M w)`. -/
private def FoldedRel {Γ Λ : Type} [Finite Γ] [Finite Λ] [Inhabited Γ] [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) (w : List Γ)
    (cfg : Turing.TM0.Cfg Γ Λ) (c : TMCfg (foldedTM M w)) : Prop :=
  ∃ pos : ℤ,
    c.tape 0 = .leftEnd ∧
    (∀ k : ℕ, c.tape (k + 1) ≠ .leftEnd) ∧
    (∀ k : ℕ, (c.tape (k + 1)).pos = cfg.Tape.nth ((k : ℤ) - pos)) ∧
    (∀ k : ℕ, (c.tape (k + 1)).neg = cfg.Tape.nth (-(k + 1 : ℤ) - pos)) ∧
    (if 0 ≤ pos then c.state = .sim false cfg.q ∧ c.head = pos.toNat + 1
     else c.state = .sim true cfg.q ∧ c.head = (-1 - pos).toNat + 1)

private theorem foldedTM_respects {Γ Λ : Type} [Finite Γ] [Finite Λ] [Inhabited Γ] [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) (w : List Γ) :
    StateTransition.Respects (Turing.TM0.step M) (foldedTM M w).step (FoldedRel M w) := by
  intro cfg c hrel
  rcases hrel with ⟨pos, h0, hne, hpos, hneg, hst⟩
  by_cases hp : 0 ≤ pos
  · simp only [hp, ↓reduceIte] at hst
    rcases hst with ⟨hstate, hhead⟩
    have hread : (c.tape c.head).pos = cfg.Tape.head := by
      rw [hhead, hpos pos.toNat, Int.toNat_of_nonneg hp, sub_self, Turing.Tape.nth_zero]
    dsimp only [Turing.TM0.step]
    cases hM : M cfg.q cfg.Tape.head with
    | none =>
      simp only [Option.map_none]
      rw [TuringMachine.step_eq]
      dsimp only [foldedTM]
      rw [hstate]
      simp only [Bool.false_eq_true, ↓reduceIte, hread, hM]
    | some act =>
      rcases act with ⟨q', stmt⟩
      simp only [Option.map_some]
      cases stmt with
      | write b =>
        let t : ℕ → FoldedSym Γ := c.tape
        let c1 : TMCfg (foldedTM M w) :=
          ⟨.returnLeft false q',
            Function.update t c.head (.cell b (t c.head).neg), c.head + 1⟩
        let c2 : TMCfg (foldedTM M w) :=
          ⟨.sim false q',
            Function.update t c.head (.cell b (t c.head).neg), c.head⟩
        have hs1 : (foldedTM M w).step c = some c1 := by
          rw [TuringMachine.step_eq]; dsimp only [foldedTM]
          rw [hstate]
          simp only [Bool.false_eq_true, ↓reduceIte, hread, hM]; rfl
        have hs2 : (foldedTM M w).step c1 = some c2 := by
          rw [TuringMachine.step_eq]; dsimp only [foldedTM, c1, c2]
          congr 1; apply TMCfg.ext
          · rfl
          · exact Function.update_eq_self _ _
          · dsimp only []; omega
        refine ⟨c2, ⟨pos, ?_, ?_, ?_, ?_, ?_⟩,
          Relation.TransGen.head hs1 (Relation.TransGen.single hs2)⟩
        · change Function.update t c.head (.cell b (t c.head).neg) 0 = .leftEnd
          rw [Function.update_of_ne (by omega)]; exact h0
        · intro k
          change Function.update t c.head (.cell b (t c.head).neg) (k + 1) ≠ .leftEnd
          by_cases hk : k + 1 = c.head
          · rw [hk, Function.update_self]; intro hc; cases hc
          · rw [Function.update_of_ne hk]; exact hne k
        · intro k
          change (Function.update t c.head (.cell b (t c.head).neg) (k + 1)).pos = _
          rw [Turing.Tape.write_nth]
          by_cases hk : k + 1 = c.head
          · have hkz : (k : ℤ) - pos = 0 := by omega
            rw [hk, Function.update_self]; simp only [FoldedSym.pos, hkz, ↓reduceIte]
          · have hkz : (k : ℤ) - pos ≠ 0 := by omega
            rw [Function.update_of_ne hk]; simp only [hkz, ↓reduceIte]; exact hpos k
        · intro k
          change (Function.update t c.head (.cell b (t c.head).neg) (k + 1)).neg = _
          rw [Turing.Tape.write_nth]
          have hkz : -(k + 1 : ℤ) - pos ≠ 0 := by omega
          simp only [hkz, ↓reduceIte]
          by_cases hk : k + 1 = c.head
          · rw [hk, Function.update_self]; dsimp only [FoldedSym.neg]; rw [← hk]; exact hneg k
          · rw [Function.update_of_ne hk]; exact hneg k
        · simp only [hp, ↓reduceIte]; exact ⟨rfl, hhead⟩
      | move d =>
        cases d with
        | right =>
          let c1 : TMCfg (foldedTM M w) := ⟨.sim false q', c.tape, c.head + 1⟩
          have hs1 : (foldedTM M w).step c = some c1 := by
            rw [TuringMachine.step_eq]; dsimp only [foldedTM]
            rw [hstate]
            simp only [Bool.false_eq_true, ↓reduceIte, hread, hM]
            congr 1; apply TMCfg.ext
            · rfl
            · exact Function.update_eq_self _ _
            · rfl
          refine ⟨c1, ⟨pos + 1, h0, hne, ?_, ?_, ?_⟩, Relation.TransGen.single hs1⟩
          · intro k; rw [Turing.Tape.move_right_nth, show (k : ℤ) - (pos + 1) + 1 = (k : ℤ) - pos by
              omega]
            exact hpos k
          · intro k
            rw [Turing.Tape.move_right_nth,
              show -(k + 1 : ℤ) - (pos + 1) + 1 = -(k + 1 : ℤ) - pos by omega]
            exact hneg k
          · have hp1 : 0 ≤ pos + 1 := by omega
            simp only [hp1, ↓reduceIte]; exact ⟨rfl, by dsimp only [c1]; omega⟩
        | left =>
          let c1 : TMCfg (foldedTM M w) := ⟨.stepLeft false q', c.tape, c.head - 1⟩
          have hs1 : (foldedTM M w).step c = some c1 := by
            rw [TuringMachine.step_eq]; dsimp only [foldedTM]
            rw [hstate]
            simp only [Bool.false_eq_true, ↓reduceIte, hread, hM]
            congr 1; apply TMCfg.ext
            · rfl
            · exact Function.update_eq_self _ _
            · rfl
          by_cases hpos0 : pos = 0
          · let c2 : TMCfg (foldedTM M w) := ⟨.sim true q', c.tape, 1⟩
            have hs2 : (foldedTM M w).step c1 = some c2 := by
              rw [TuringMachine.step_eq]; dsimp only [foldedTM, c1, c2]
              rw [show c.head - 1 = 0 by omega, h0]
              dsimp only []
              congr 1; apply TMCfg.ext
              · rfl
              · exact Function.update_eq_self_iff.mpr h0.symm
              · rfl
            refine ⟨c2, ⟨pos - 1, h0, hne, ?_, ?_, ?_⟩,
              Relation.TransGen.head hs1 (Relation.TransGen.single hs2)⟩
            · intro k
              rw [Turing.Tape.move_left_nth,
                show (k : ℤ) - (pos - 1) - 1 = (k : ℤ) - pos by omega]
              exact hpos k
            · intro k
              rw [Turing.Tape.move_left_nth,
                show -(k + 1 : ℤ) - (pos - 1) - 1 = -(k + 1 : ℤ) - pos by omega]
              exact hneg k
            · have hp1 : ¬ 0 ≤ pos - 1 := by omega
              simp only [hp1, ↓reduceIte]; exact ⟨rfl, by dsimp only [c2]; omega⟩
          · let c2 : TMCfg (foldedTM M w) := ⟨.returnLeft false q', c.tape, c.head⟩
            let c3 : TMCfg (foldedTM M w) := ⟨.sim false q', c.tape, c.head - 1⟩
            have hne1 : c.tape (c.head - 1) ≠ .leftEnd := by
              have hgt : 0 < pos.toNat := by omega
              rw [show c.head - 1 = (pos.toNat - 1) + 1 by omega]
              exact hne (pos.toNat - 1)
            have hs2 : (foldedTM M w).step c1 = some c2 := by
              rw [TuringMachine.step_eq]; dsimp only [foldedTM, c1, c2]
              cases ht : c.tape (c.head - 1) with
              | leftEnd => exact (hne1 ht).elim
              | blank | cell _ _ =>
                dsimp only []
                congr 1; apply TMCfg.ext
                · rfl
                · exact Function.update_eq_self_iff.mpr ht.symm
                · dsimp only []; omega
            have hs3 : (foldedTM M w).step c2 = some c3 := by
              rw [TuringMachine.step_eq]; dsimp only [foldedTM, c2, c3]
              congr 1; apply TMCfg.ext
              · rfl
              · exact Function.update_eq_self _ _
              · rfl
            refine ⟨c3, ⟨pos - 1, h0, hne, ?_, ?_, ?_⟩,
              Relation.TransGen.head hs1
                (Relation.TransGen.head hs2 (Relation.TransGen.single hs3))⟩
            · intro k
              rw [Turing.Tape.move_left_nth,
                show (k : ℤ) - (pos - 1) - 1 = (k : ℤ) - pos by omega]
              exact hpos k
            · intro k
              rw [Turing.Tape.move_left_nth,
                show -(k + 1 : ℤ) - (pos - 1) - 1 = -(k + 1 : ℤ) - pos by omega]
              exact hneg k
            · have hp1 : 0 ≤ pos - 1 := by omega
              simp only [hp1, ↓reduceIte]; exact ⟨rfl, by dsimp only [c3]; omega⟩
  · simp only [hp, ↓reduceIte] at hst
    rcases hst with ⟨hstate, hhead⟩
    have hread : (c.tape c.head).neg = cfg.Tape.head := by
      rw [hhead, hneg (-1 - pos).toNat]
      have hidx : -(((-1 - pos).toNat : ℤ) + 1) - pos = 0 := by omega
      rw [hidx, Turing.Tape.nth_zero]
    dsimp only [Turing.TM0.step]
    cases hM : M cfg.q cfg.Tape.head with
    | none =>
      simp only [Option.map_none]
      rw [TuringMachine.step_eq]
      dsimp only [foldedTM]
      rw [hstate]
      simp only [↓reduceIte, hread, hM]
    | some act =>
      rcases act with ⟨q', stmt⟩
      simp only [Option.map_some]
      cases stmt with
      | write b =>
        let t : ℕ → FoldedSym Γ := c.tape
        let c1 : TMCfg (foldedTM M w) :=
          ⟨.returnLeft true q',
            Function.update t c.head (.cell (t c.head).pos b), c.head + 1⟩
        let c2 : TMCfg (foldedTM M w) :=
          ⟨.sim true q',
            Function.update t c.head (.cell (t c.head).pos b), c.head⟩
        have hs1 : (foldedTM M w).step c = some c1 := by
          rw [TuringMachine.step_eq]; dsimp only [foldedTM]
          rw [hstate]
          simp only [↓reduceIte, hread, hM]; rfl
        have hs2 : (foldedTM M w).step c1 = some c2 := by
          rw [TuringMachine.step_eq]; dsimp only [foldedTM, c1, c2]
          congr 1; apply TMCfg.ext
          · rfl
          · exact Function.update_eq_self _ _
          · dsimp only []; omega
        refine ⟨c2, ⟨pos, ?_, ?_, ?_, ?_, ?_⟩,
          Relation.TransGen.head hs1 (Relation.TransGen.single hs2)⟩
        · change Function.update t c.head (.cell (t c.head).pos b) 0 = .leftEnd
          rw [Function.update_of_ne (by omega)]; exact h0
        · intro k
          change Function.update t c.head (.cell (t c.head).pos b) (k + 1) ≠ .leftEnd
          by_cases hk : k + 1 = c.head
          · rw [hk, Function.update_self]; intro hc; cases hc
          · rw [Function.update_of_ne hk]; exact hne k
        · intro k
          change (Function.update t c.head (.cell (t c.head).pos b) (k + 1)).pos = _
          rw [Turing.Tape.write_nth]
          have hkz : (k : ℤ) - pos ≠ 0 := by omega
          simp only [hkz, ↓reduceIte]
          by_cases hk : k + 1 = c.head
          · rw [hk, Function.update_self]; dsimp only [FoldedSym.pos]; rw [← hk]; exact hpos k
          · rw [Function.update_of_ne hk]; exact hpos k
        · intro k
          change (Function.update t c.head (.cell (t c.head).pos b) (k + 1)).neg = _
          rw [Turing.Tape.write_nth]
          by_cases hk : k + 1 = c.head
          · have hkz : -(k + 1 : ℤ) - pos = 0 := by omega
            rw [hk, Function.update_self]; simp only [FoldedSym.neg, hkz, ↓reduceIte]
          · have hkz : -(k + 1 : ℤ) - pos ≠ 0 := by omega
            rw [Function.update_of_ne hk]; simp only [hkz, ↓reduceIte]; exact hneg k
        · simp only [hp, ↓reduceIte]; exact ⟨rfl, hhead⟩
      | move d =>
        cases d with
        | left =>
          let c1 : TMCfg (foldedTM M w) := ⟨.sim true q', c.tape, c.head + 1⟩
          have hs1 : (foldedTM M w).step c = some c1 := by
            rw [TuringMachine.step_eq]; dsimp only [foldedTM]
            rw [hstate]
            simp only [↓reduceIte, hread, hM]
            congr 1; apply TMCfg.ext
            · rfl
            · exact Function.update_eq_self _ _
            · rfl
          refine ⟨c1, ⟨pos - 1, h0, hne, ?_, ?_, ?_⟩, Relation.TransGen.single hs1⟩
          · intro k
            rw [Turing.Tape.move_left_nth,
              show (k : ℤ) - (pos - 1) - 1 = (k : ℤ) - pos by omega]
            exact hpos k
          · intro k
            rw [Turing.Tape.move_left_nth,
              show -(k + 1 : ℤ) - (pos - 1) - 1 = -(k + 1 : ℤ) - pos by omega]
            exact hneg k
          · have hp1 : ¬ 0 ≤ pos - 1 := by omega
            simp only [hp1, ↓reduceIte]; exact ⟨rfl, by dsimp only [c1]; omega⟩
        | right =>
          let c1 : TMCfg (foldedTM M w) := ⟨.stepLeft true q', c.tape, c.head - 1⟩
          have hs1 : (foldedTM M w).step c = some c1 := by
            rw [TuringMachine.step_eq]; dsimp only [foldedTM]
            rw [hstate]
            simp only [↓reduceIte, hread, hM]
            congr 1; apply TMCfg.ext
            · rfl
            · exact Function.update_eq_self _ _
            · rfl
          by_cases hposm1 : pos = -1
          · let c2 : TMCfg (foldedTM M w) := ⟨.sim false q', c.tape, 1⟩
            have hs2 : (foldedTM M w).step c1 = some c2 := by
              rw [TuringMachine.step_eq]; dsimp only [foldedTM, c1, c2]
              rw [show c.head - 1 = 0 by omega, h0]
              dsimp only []
              congr 1; apply TMCfg.ext
              · rfl
              · exact Function.update_eq_self_iff.mpr h0.symm
              · rfl
            refine ⟨c2, ⟨pos + 1, h0, hne, ?_, ?_, ?_⟩,
              Relation.TransGen.head hs1 (Relation.TransGen.single hs2)⟩
            · intro k
              rw [Turing.Tape.move_right_nth,
                show (k : ℤ) - (pos + 1) + 1 = (k : ℤ) - pos by omega]
              exact hpos k
            · intro k
              rw [Turing.Tape.move_right_nth,
                show -(k + 1 : ℤ) - (pos + 1) + 1 = -(k + 1 : ℤ) - pos by omega]
              exact hneg k
            · have hp1 : 0 ≤ pos + 1 := by omega
              simp only [hp1, ↓reduceIte]; exact ⟨rfl, by dsimp only [c2]; omega⟩
          · let c2 : TMCfg (foldedTM M w) := ⟨.returnLeft true q', c.tape, c.head⟩
            let c3 : TMCfg (foldedTM M w) := ⟨.sim true q', c.tape, c.head - 1⟩
            have hne1 : c.tape (c.head - 1) ≠ .leftEnd := by
              rw [show c.head - 1 = ((-1 - pos).toNat - 1) + 1 by omega]
              exact hne ((-1 - pos).toNat - 1)
            have hs2 : (foldedTM M w).step c1 = some c2 := by
              rw [TuringMachine.step_eq]; dsimp only [foldedTM, c1, c2]
              cases ht : c.tape (c.head - 1) with
              | leftEnd => exact (hne1 ht).elim
              | blank | cell _ _ =>
                dsimp only []
                congr 1; apply TMCfg.ext
                · rfl
                · exact Function.update_eq_self_iff.mpr ht.symm
                · dsimp only []; omega
            have hs3 : (foldedTM M w).step c2 = some c3 := by
              rw [TuringMachine.step_eq]; dsimp only [foldedTM, c2, c3]
              congr 1; apply TMCfg.ext
              · rfl
              · exact Function.update_eq_self _ _
              · rfl
            refine ⟨c3, ⟨pos + 1, h0, hne, ?_, ?_, ?_⟩,
              Relation.TransGen.head hs1
                (Relation.TransGen.head hs2 (Relation.TransGen.single hs3))⟩
            · intro k
              rw [Turing.Tape.move_right_nth,
                show (k : ℤ) - (pos + 1) + 1 = (k : ℤ) - pos by omega]
              exact hpos k
            · intro k
              rw [Turing.Tape.move_right_nth,
                show -(k + 1 : ℤ) - (pos + 1) + 1 = -(k + 1 : ℤ) - pos by omega]
              exact hneg k
            · have hp1 : ¬ 0 ≤ pos + 1 := by omega
              simp only [hp1, ↓reduceIte]; exact ⟨rfl, by dsimp only [c3]; omega⟩

private theorem mk1_nth_nat {Γ : Type} [Inhabited Γ] (w : List Γ) (k : ℕ) :
    (Turing.Tape.mk₁ w).nth (k : ℤ) = w.getD k default := by
  dsimp only [Turing.Tape.mk₁, Turing.Tape.mk₂]
  rw [Turing.Tape.mk'_nth_nat]
  simp only [Turing.ListBlank.nth_mk, List.getI_eq_getElem?_getD, List.getD_eq_getElem?_getD]

private theorem mk1_nth_neg {Γ : Type} [Inhabited Γ] (w : List Γ) (k : ℕ) :
    (Turing.Tape.mk₁ w).nth (-(k + 1 : ℤ)) = default := by
  dsimp only [Turing.Tape.mk₁, Turing.Tape.mk₂]
  change (Turing.Tape.mk' (Turing.ListBlank.mk []) (Turing.ListBlank.mk w)).nth
    (Int.negSucc k) = default
  dsimp only [Turing.Tape.nth, Turing.Tape.mk'_left]
  simp [Turing.ListBlank.nth_mk]

private theorem foldedTM_reaches_init {Γ Λ : Type} [Finite Γ] [Finite Λ]
    [Inhabited Γ] [Inhabited Λ] (M : Turing.TM0.Machine Γ Λ) (w : List Γ) :
    ∃ c_init : TMCfg (foldedTM M w),
      StateTransition.Reaches (foldedTM M w).step (foldedTM M w).initCfg c_init ∧
      FoldedRel M w (Turing.TM0.init w) c_init := by
  let initTape (j : ℕ) : FoldedSym Γ :=
    if j = 0 then .leftEnd
    else if h : j - 1 < w.length then .cell (w[j - 1]'h) default
    else .blank
  let c_init : TMCfg (foldedTM M w) := ⟨.sim false default, initTape, 1⟩
  have hrel : FoldedRel M w (Turing.TM0.init w) c_init := by
    refine ⟨0, rfl, ?_, ?_, ?_, ?_⟩
    · intro k; dsimp only [c_init, initTape]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      split_ifs <;> intro h <;> cases h
    · intro k; dsimp only [c_init, initTape, Turing.TM0.init]
      rw [sub_zero, mk1_nth_nat, List.getD_eq_getElem?_getD]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hk : k < w.length
      · simp only [hk, ↓reduceDIte, FoldedSym.pos, List.getElem?_eq_getElem, Option.getD_some]
      · simp only [hk, ↓reduceDIte, FoldedSym.pos,
          List.getElem?_eq_none (l := w) (Nat.le_of_not_lt hk), Option.getD_none]
    · intro k; dsimp only [c_init, initTape, Turing.TM0.init]
      rw [sub_zero, mk1_nth_neg]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hk : k < w.length <;> simp only [hk, ↓reduceDIte, FoldedSym.neg]
    · simp only [le_refl, ↓reduceIte]; exact ⟨rfl, rfl⟩
  refine ⟨c_init, ?_, hrel⟩
  by_cases hw : 0 < w.length
  · let prefTape (r : ℕ) (j : ℕ) : FoldedSym Γ :=
      if j = 0 then .leftEnd
      else if h : j - 1 < r ∧ j - 1 < w.length then .cell (w[j - 1]'h.2) default
      else .blank
    have hwrite : ∀ r (hr : r < w.length),
        StateTransition.Reaches (foldedTM M w).step (foldedTM M w).initCfg
          ⟨.writeInput ⟨r, hr⟩, prefTape r, r + 1⟩ := by
      intro r; induction r with
      | zero =>
        intro hr
        refine Relation.ReflTransGen.single ?_
        rw [TuringMachine.step_eq, TuringMachine.initCfg_eq]; dsimp only [foldedTM]
        simp only [hr, ↓reduceDIte]
        congr 1; apply TMCfg.ext
        · rfl
        · funext j; dsimp only [prefTape]
          by_cases hj : j = 0
          · subst hj; simp only [Function.update_self, ↓reduceIte]
          · simp only [Function.update_of_ne hj, hj, ↓reduceIte, Nat.not_lt_zero, false_and,
              ↓reduceDIte]
        · rfl
      | succ r ih =>
        intro hr
        refine (ih (by omega)).tail ?_
        rw [TuringMachine.step_eq]; dsimp only [foldedTM]
        simp only [hr, ↓reduceDIte]
        congr 1; apply TMCfg.ext
        · rfl
        · funext j; dsimp only [prefTape]
          by_cases hj : j = r + 1
          · subst hj
            simp only [Function.update_self, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
              Nat.lt_succ_self, show r < w.length by omega, and_self, ↓reduceDIte,
              List.get_eq_getElem]
          · rw [Function.update_of_ne hj]
            by_cases hj0 : j = 0
            · simp only [hj0, ↓reduceIte]
            · simp only [hj0, ↓reduceIte]
              split_ifs <;> first | rfl | omega
        · rfl
    have hrew_start : StateTransition.Reaches (foldedTM M w).step (foldedTM M w).initCfg
        ⟨.rewind, initTape, w.length - 1⟩ := by
      refine (hwrite (w.length - 1) (by omega)).tail ?_
      rw [TuringMachine.step_eq]; dsimp only [foldedTM]
      have hnot : ¬ (w.length - 1 + 1 < w.length) := by omega
      simp only [hnot, ↓reduceDIte]
      change some _ = some _
      congr 1; apply TMCfg.ext
      · rfl
      · funext j; dsimp only [initTape, prefTape]
        by_cases hj : j = w.length - 1 + 1
        · subst hj
          simp only [Function.update_self, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            show w.length - 1 < w.length by omega, ↓reduceDIte, List.get_eq_getElem]
        · rw [Function.update_of_ne hj]
          by_cases hj0 : j = 0
          · simp only [hj0, ↓reduceIte]
          · simp only [hj0, ↓reduceIte]
            split_ifs <;> first | rfl | omega
      · dsimp only []; omega
    have hrew : ∀ d (hd : d ≤ w.length - 1),
        StateTransition.Reaches (foldedTM M w).step (foldedTM M w).initCfg
          ⟨.rewind, initTape, w.length - 1 - d⟩ := by
      intro d; induction d with
      | zero => intro _; simpa only [Nat.sub_zero] using hrew_start
      | succ d ih =>
        intro hd
        refine (ih (by omega)).tail ?_
        rw [TuringMachine.step_eq]; dsimp only [foldedTM]
        have hpos : w.length - 1 - d ≠ 0 := by omega
        have hne_l : initTape (w.length - 1 - d) ≠ .leftEnd := by
          dsimp only [initTape]; simp only [hpos, ↓reduceIte]
          split_ifs <;> intro h <;> cases h
        cases ht : initTape (w.length - 1 - d) with
        | leftEnd => exact (hne_l ht).elim
        | blank | cell _ _ =>
          dsimp only []
          change some _ = some _
          congr 1; apply TMCfg.ext
          · rfl
          · exact Function.update_eq_self_iff.mpr ht.symm
          · dsimp only []; omega
    refine (hrew (w.length - 1) (le_refl _)).tail ?_
    rw [TuringMachine.step_eq]; dsimp only [foldedTM, c_init]
    rw [Nat.sub_self]
    have h0 : initTape 0 = .leftEnd := rfl
    rw [h0]; dsimp only []
    change some _ = some _
    congr 1; apply TMCfg.ext
    · rfl
    · exact Function.update_eq_self_iff.mpr h0.symm
    · rfl
  · refine Relation.ReflTransGen.single ?_
    rw [TuringMachine.step_eq, TuringMachine.initCfg_eq]; dsimp only [foldedTM, c_init]
    simp only [hw, ↓reduceDIte]
    congr 1; apply TMCfg.ext
    · rfl
    · funext j; dsimp only [initTape]
      by_cases hj : j = 0
      · subst hj; simp only [Function.update_self, ↓reduceIte]
      · simp only [Function.update_of_ne hj, hj, ↓reduceIte,
          show ¬ (j - 1 < w.length) by omega, ↓reduceDIte]
    · rfl

/-- `foldedTM M w` halts on the blank tape iff the two-way `TM0.Machine` `M` halts on input `w`. -/
theorem foldedTM_haltsOnBlankTape_iff {Γ Λ : Type} [Finite Γ] [Finite Λ]
    [Inhabited Γ] [Inhabited Λ] (M : Turing.TM0.Machine Γ Λ) (w : List Γ) :
    (foldedTM M w).HaltsOnBlankTape ↔ (Turing.TM0.eval M w).Dom := by
  rw [haltsOnBlankTape_iff_eval_dom]
  obtain ⟨c_init, hreach, hrel⟩ := foldedTM_reaches_init M w
  rw [StateTransition.reaches_eval hreach,
    StateTransition.tr_eval_dom (foldedTM_respects M w) hrel, Turing.TM0.eval, Part.map_Dom]

/-- Universal tape alphabet of `Turing.TM0.Universal.M₀'`. -/
abbrev UnivΓ : Type :=
  Turing.TM2to1.Γ' Turing.PartrecToTM2.K' (fun _ ↦ Turing.PartrecToTM2.Γ')

/-- Universal finite state set of `Turing.TM0.Universal.M₀'`. -/
abbrev UnivΛ : Type :=
  (Turing.TM0.Universal.S₀ : Set (Turing.TM1to0.Λ' Turing.TM0.Universal.M₁))

/-- Blank-tape right-infinite Turing machine simulating the universal machine `M₀'` on the
encoding of partial recursive code `c`. -/
noncomputable def tmOfCode (c : Nat.Partrec.Code) : TuringMachine.{0, 0} :=
  foldedTM Turing.TM0.Universal.M₀' (Turing.TM0.Universal.input (Encodable.encode c))

/-- `tmOfCode c` halts on the blank tape iff partial recursive code `c` halts on input `0`. -/
theorem tmOfCode_haltsOnBlankTape_iff (c : Nat.Partrec.Code) :
    (tmOfCode c).HaltsOnBlankTape ↔ (c.eval 0).Dom := by
  rw [tmOfCode, foldedTM_haltsOnBlankTape_iff, Turing.TM0.Universal.eval_dom_iff,
    Denumerable.ofNat_encode]

/-! ### Part 2: Distributed Machine Isomorphisms -/

/-- Label-and-state isomorphism between two distributed machines. -/
structure DistributedMachine.Iso {Λ₁ Λ₂ Q₁ Q₂ : Type*}
    (M₁ : DistributedMachine Λ₁ Q₁) (M₂ : DistributedMachine Λ₂ Q₂) where
  /-- Bijection on graph-labelling alphabets. -/
  eΛ : Λ₁ ≃ Λ₂
  /-- Bijection on machine state spaces. -/
  eQ : Q₁ ≃ Q₂
  /-- Equal counting bounds. -/
  map_beta : M₁.beta = M₂.beta
  /-- Commutation with initial state map. -/
  map_init : ∀ l : Λ₁, eQ (M₁.init l) = M₂.init (eΛ l)
  /-- Commutation with transition function. -/
  map_delta : ∀ (q : Q₁) (N₁ : Q₁ → Fin (M₁.beta + 1)) (N₂ : Q₂ → Fin (M₂.beta + 1)),
    (∀ q' : Q₁, (N₁ q').val = (N₂ (eQ q')).val) →
    eQ (M₁.delta q N₁) = M₂.delta (eQ q) N₂
  /-- Preservation of accepting states. -/
  map_accept : ∀ q : Q₁, q ∈ M₁.accept ↔ eQ q ∈ M₂.accept
  /-- Preservation of rejecting states. -/
  map_reject : ∀ q : Q₁, q ∈ M₁.reject ↔ eQ q ∈ M₂.reject

/-- Symmetry of `DistributedMachine.Iso`. -/
def DistributedMachine.Iso.symm {Λ₁ Λ₂ Q₁ Q₂ : Type*}
    {M₁ : DistributedMachine Λ₁ Q₁} {M₂ : DistributedMachine Λ₂ Q₂}
    (e : M₁.Iso M₂) : M₂.Iso M₁ where
  eΛ := e.eΛ.symm
  eQ := e.eQ.symm
  map_beta := e.map_beta.symm
  map_init l := by
    apply e.eQ.injective
    rw [Equiv.apply_symm_apply, e.map_init, Equiv.apply_symm_apply]
  map_delta q N₂ N₁ hN := by
    apply e.eQ.injective
    rw [Equiv.apply_symm_apply]
    have h1 := e.map_delta (e.eQ.symm q) N₁ N₂ (fun q' ↦ by
      have := hN (e.eQ q'); rw [Equiv.symm_apply_apply] at this; exact this.symm)
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm
  map_accept q := by
    simpa only [Equiv.apply_symm_apply] using (e.map_accept (e.eQ.symm q)).symm
  map_reject q := by
    simpa only [Equiv.apply_symm_apply] using (e.map_reject (e.eQ.symm q)).symm

/-- Transitivity of `DistributedMachine.Iso`. -/
def DistributedMachine.Iso.trans {Λ₁ Λ₂ Λ₃ Q₁ Q₂ Q₃ : Type*}
    {M₁ : DistributedMachine Λ₁ Q₁} {M₂ : DistributedMachine Λ₂ Q₂}
    {M₃ : DistributedMachine Λ₃ Q₃}
    (e₁ : M₁.Iso M₂) (e₂ : M₂.Iso M₃) : M₁.Iso M₃ where
  eΛ := e₁.eΛ.trans e₂.eΛ
  eQ := e₁.eQ.trans e₂.eQ
  map_beta := e₁.map_beta.trans e₂.map_beta
  map_init l := by dsimp only [Equiv.trans_apply]; rw [e₁.map_init, e₂.map_init]
  map_delta q N₁ N₃ hN := by
    dsimp only [Equiv.trans_apply]
    let N₂ : Q₂ → Fin (M₂.beta + 1) := fun q₂ ↦
      ⟨(N₃ (e₂.eQ q₂)).val, by rw [e₂.map_beta]; exact (N₃ (e₂.eQ q₂)).isLt⟩
    rw [e₁.map_delta q N₁ N₂ (fun q' ↦ hN q'), e₂.map_delta (e₁.eQ q) N₂ N₃ (fun _ ↦ rfl)]
  map_accept q := (e₁.map_accept q).trans (e₂.map_accept (e₁.eQ q))
  map_reject q := (e₁.map_reject q).trans (e₂.map_reject (e₁.eQ q))

/-- Transport of induced runs across a `DistributedMachine.Iso`. -/
theorem DistributedMachine.Iso.inducedRun {Λ₁ Λ₂ Q₁ Q₂ : Type*}
    {M₁ : DistributedMachine Λ₁ Q₁} {M₂ : DistributedMachine Λ₂ Q₂}
    (e : M₁.Iso M₂) (G : LabelledGraph.{u} Λ₁) (σ : ℕ → Set G.V) (t : ℕ) (v : G.V) :
    e.eQ (Papers.arxiv_2504_07339.inducedRun M₁ G σ t v) =
      Papers.arxiv_2504_07339.inducedRun M₂ (G.mapLabel e.eΛ) σ t v := by
  induction t generalizing v with
  | zero =>
    rw [inducedRun_zero]
    have h0 : Papers.arxiv_2504_07339.inducedRun M₂ (G.mapLabel e.eΛ) σ 0 v =
        M₂.init ((G.mapLabel e.eΛ).label v) := inducedRun_zero M₂ (G.mapLabel e.eΛ) σ v
    rw [h0]; exact e.map_init (G.label v)
  | succ t ih =>
    have hs1 := congrFun (inducedRun_succ M₁ G σ t) v
    have hs2 := congrFun (inducedRun_succ M₂ (G.mapLabel e.eΛ) σ t) v
    rw [hs1, hs2]
    by_cases hv : v ∈ σ t
    · rw [stepConfig_of_mem M₁ G hv, stepConfig_of_mem M₂ (G.mapLabel e.eΛ) hv]
      rw [← ih v]
      refine e.map_delta _ _ _ fun q' ↦ ?_
      have hnb2 := nbhdCount_val M₂ (G.mapLabel e.eΛ)
        (Papers.arxiv_2504_07339.inducedRun M₂ (G.mapLabel e.eΛ) σ t) v (e.eQ q')
      refine (nbhdCount_val M₁ G _ v q').trans (Eq.trans ?_ hnb2.symm)
      rw [e.map_beta]
      congr 1
      refine Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ ?_)
      rw [← ih w, e.eQ.apply_eq_iff_eq]; rfl
    · rw [stepConfig_of_not_mem M₁ G hv, stepConfig_of_not_mem M₂ (G.mapLabel e.eΛ) hv]
      exact ih v

/-- Machine isomorphism preserves `MachineMatchesClass`. -/
theorem DistributedMachine.Iso.matchesClass_iff {Λ₁ Λ₂ Q₁ Q₂ : Type*}
    {M₁ : DistributedMachine Λ₁ Q₁} {M₂ : DistributedMachine Λ₂ Q₂}
    (e : M₁.Iso M₂) (det : Detection) (acc : Acceptance) :
    MachineMatchesClass M₁ det acc ↔ MachineMatchesClass M₂ det acc := by
  have hβ := e.map_beta
  rw [machineMatchesClass_iff, machineMatchesClass_iff]
  constructor <;> rintro ⟨hd, ha⟩ <;> refine ⟨?_, ?_⟩
  · cases det with
    | exist => rw [machineMatchesDet_exist_iff] at hd ⊢; omega
    | count => rw [machineMatchesDet_count_iff] at hd ⊢; omega
  · cases acc with
    | stable => exact machineMatchesAcc_stable M₂
    | halt =>
      rw [machineMatchesAcc_halt_iff] at ha ⊢
      intro q hq N
      have hq1 : e.eQ.symm q ∈ M₁.accept ∪ M₁.reject := by
        rcases hq with h | h
        · exact Or.inl ((e.map_accept _).mpr (by simpa only [Equiv.apply_symm_apply] using h))
        · exact Or.inr ((e.map_reject _).mpr (by simpa only [Equiv.apply_symm_apply] using h))
      let N₁ : Q₁ → Fin (M₁.beta + 1) := fun q₁ ↦
        ⟨(N (e.eQ q₁)).val, by rw [e.map_beta]; exact (N (e.eQ q₁)).isLt⟩
      have h1 := e.map_delta (e.eQ.symm q) N₁ N (fun _ ↦ rfl)
      rw [ha _ hq1 N₁, Equiv.apply_symm_apply] at h1
      exact h1.symm
  · cases det with
    | exist => rw [machineMatchesDet_exist_iff] at hd ⊢; omega
    | count => rw [machineMatchesDet_count_iff] at hd ⊢; omega
  · cases acc with
    | stable => exact machineMatchesAcc_stable M₁
    | halt =>
      rw [machineMatchesAcc_halt_iff] at ha ⊢
      intro q hq N
      have hq2 : e.eQ q ∈ M₂.accept ∪ M₂.reject := by
        rcases hq with h | h
        · exact Or.inl ((e.map_accept _).mp h)
        · exact Or.inr ((e.map_reject _).mp h)
      let N₂ : Q₂ → Fin (M₂.beta + 1) := fun q₂ ↦
        ⟨(N (e.eQ.symm q₂)).val, by rw [← e.map_beta]; exact (N (e.eQ.symm q₂)).isLt⟩
      have h1 := e.map_delta q N N₂ (fun q' ↦ by simp only [N₂, Equiv.symm_apply_apply])
      rw [ha _ hq2 N₂] at h1
      exact e.eQ.injective h1

/-- Transport of accepting runs across a `DistributedMachine.Iso`. -/
theorem DistributedMachine.Iso.isAcceptingRun_iff {Λ₁ Λ₂ Q₁ Q₂ : Type*}
    {M₁ : DistributedMachine Λ₁ Q₁} {M₂ : DistributedMachine Λ₂ Q₂}
    (e : M₁.Iso M₂) (G : LabelledGraph.{u} Λ₁) (σ : ℕ → Set G.V) :
    IsAcceptingRun M₁ (Papers.arxiv_2504_07339.inducedRun M₁ G σ) ↔
      IsAcceptingRun M₂ (Papers.arxiv_2504_07339.inducedRun M₂ (G.mapLabel e.eΛ) σ) := by
  rw [Papers.arxiv_2504_07339.isAcceptingRun_iff, Papers.arxiv_2504_07339.isAcceptingRun_iff]
  constructor <;> rintro ⟨I, hI⟩ <;> refine ⟨I, fun i hi v ↦ ?_⟩
  · rw [← e.inducedRun G σ i v]; exact (e.map_accept _).mp (hI i hi v)
  · have h := hI i hi v; rw [← e.inducedRun G σ i v] at h; exact (e.map_accept _).mpr h

/-- Transport of rejecting runs across a `DistributedMachine.Iso`. -/
theorem DistributedMachine.Iso.isRejectingRun_iff {Λ₁ Λ₂ Q₁ Q₂ : Type*}
    {M₁ : DistributedMachine Λ₁ Q₁} {M₂ : DistributedMachine Λ₂ Q₂}
    (e : M₁.Iso M₂) (G : LabelledGraph.{u} Λ₁) (σ : ℕ → Set G.V) :
    IsRejectingRun M₁ (Papers.arxiv_2504_07339.inducedRun M₁ G σ) ↔
      IsRejectingRun M₂ (Papers.arxiv_2504_07339.inducedRun M₂ (G.mapLabel e.eΛ) σ) := by
  rw [Papers.arxiv_2504_07339.isRejectingRun_iff, Papers.arxiv_2504_07339.isRejectingRun_iff]
  constructor <;> rintro ⟨I, hI⟩ <;> refine ⟨I, fun i hi v ↦ ?_⟩
  · rw [← e.inducedRun G σ i v]; exact (e.map_reject _).mp (hI i hi v)
  · have h := hI i hi v; rw [← e.inducedRun G σ i v] at h; exact (e.map_reject _).mpr h

private theorem fair_mapLabel_iff {Λ₁ Λ₂ : Type*} (f : Λ₁ → Λ₂) (sel : Selection) (fair : Fairness)
    (G : LabelledGraph.{u} Λ₁) (σ : ℕ → Set G.V) :
    (σ : ℕ → Set (G.mapLabel f).V) ∈ (stdScheduler.{u} sel fair).fair (G.mapLabel f) ↔
      σ ∈ (stdScheduler.{u} sel fair).fair G := by
  let σ' : ℕ → Set (G.mapLabel f).V := σ
  have hperm : ∀ S : Set G.V, (S : Set (G.mapLabel f).V) ∈ permittedSet sel (G.mapLabel f) ↔
      S ∈ permittedSet sel G := by
    intro S; cases sel with
    | sync => rw [permittedSet_sync, permittedSet_sync]; exact Iff.rfl
    | liberal => rw [permittedSet_liberal, permittedSet_liberal]; exact Iff.rfl
    | exclusive => rw [permittedSet_exclusive, permittedSet_exclusive]; exact Iff.rfl
  cases fair with
  | weak =>
    refine (stdScheduler_fair_weak_iff sel (G.mapLabel f) σ').trans
      (Iff.trans ?_ (stdScheduler_fair_weak_iff sel G σ).symm)
    rw [isSchedule_iff, isSchedule_iff]
    exact and_congr (forall_congr' fun i ↦ hperm (σ i)) Iff.rfl
  | strong =>
    refine (stdScheduler_fair_strong_iff sel (G.mapLabel f) σ').trans
      (Iff.trans ?_ (stdScheduler_fair_strong_iff sel G σ).symm)
    rw [isStronglyFair_iff, isStronglyFair_iff]
    exact and_congr (forall_congr' fun i ↦ hperm (σ i))
      (forall_congr' fun w ↦ imp_congr (forall_congr' fun S ↦ imp_congr_right fun _ ↦ hperm S)
        Iff.rfl)

private theorem isConsistentOn_of_iso {Λ₁ Λ₂ Q₁ Q₂ : Type*}
    {M₁ : DistributedMachine Λ₁ Q₁} {M₂ : DistributedMachine Λ₂ Q₂}
    (e : M₁.Iso M₂) (sel : Selection) (fair : Fairness)
    (h₂ : IsConsistentOn M₂ (stdScheduler.{u} sel fair) Set.univ) :
    IsConsistentOn M₁ (stdScheduler.{u} sel fair) Set.univ := by
  rw [Papers.arxiv_2504_07339.isConsistentOn_iff] at h₂ ⊢
  intro G _
  rcases h₂ (G.mapLabel e.eΛ) (Set.mem_univ _) with hacc | hrej
  · left; intro σ hσ
    exact (e.isAcceptingRun_iff G σ).mpr
      (hacc σ ((fair_mapLabel_iff e.eΛ sel fair G σ).mpr hσ))
  · right; intro σ hσ
    exact (e.isRejectingRun_iff G σ).mpr
      (hrej σ ((fair_mapLabel_iff e.eΛ sel fair G σ).mpr hσ))

/-- Machine isomorphism preserves consistency on `Set.univ` under any standard scheduler. -/
theorem DistributedMachine.Iso.isConsistentOn_iff {Λ₁ Λ₂ Q₁ Q₂ : Type*}
    {M₁ : DistributedMachine Λ₁ Q₁} {M₂ : DistributedMachine Λ₂ Q₂}
    (e : M₁.Iso M₂) (sel : Selection) (fair : Fairness) :
    IsConsistentOn M₁ (stdScheduler.{u} sel fair) Set.univ ↔
      IsConsistentOn M₂ (stdScheduler.{u} sel fair) Set.univ :=
  ⟨isConsistentOn_of_iso e.symm sel fair, isConsistentOn_of_iso e sel fair⟩

private theorem exists_accepted_of_iso {Λ₁ Λ₂ Q₁ Q₂ : Type*}
    {M₁ : DistributedMachine Λ₁ Q₁} {M₂ : DistributedMachine Λ₂ Q₂}
    (e : M₁.Iso M₂) (sel : Selection) (fair : Fairness)
    (h₁ : ∃ G : LabelledGraph.{u} Λ₁, ∀ σ ∈ (stdScheduler.{u} sel fair).fair G,
      IsAcceptingRun M₁ (Papers.arxiv_2504_07339.inducedRun M₁ G σ)) :
    ∃ G : LabelledGraph.{u} Λ₂, ∀ σ ∈ (stdScheduler.{u} sel fair).fair G,
      IsAcceptingRun M₂ (Papers.arxiv_2504_07339.inducedRun M₂ G σ) := by
  rcases h₁ with ⟨G, hG⟩
  refine ⟨G.mapLabel e.eΛ, fun σ hσ ↦ ?_⟩
  exact (e.isAcceptingRun_iff G σ).mp (hG σ ((fair_mapLabel_iff e.eΛ sel fair G σ).mp hσ))

/-- Machine isomorphism preserves existence of an accepted graph under any standard scheduler. -/
theorem DistributedMachine.Iso.exists_accepted_iff {Λ₁ Λ₂ Q₁ Q₂ : Type*}
    {M₁ : DistributedMachine Λ₁ Q₁} {M₂ : DistributedMachine Λ₂ Q₂}
    (e : M₁.Iso M₂) (sel : Selection) (fair : Fairness) :
    (∃ G : LabelledGraph.{u} Λ₁, ∀ σ ∈ (stdScheduler.{u} sel fair).fair G,
      IsAcceptingRun M₁ (Papers.arxiv_2504_07339.inducedRun M₁ G σ)) ↔
    (∃ G : LabelledGraph.{u} Λ₂, ∀ σ ∈ (stdScheduler.{u} sel fair).fair G,
      IsAcceptingRun M₂ (Papers.arxiv_2504_07339.inducedRun M₂ G σ)) :=
  ⟨exists_accepted_of_iso e sel fair, exists_accepted_of_iso e.symm sel fair⟩

/-! ### Part 3: Canonical `Primcodable` Table Encoding of Finite Distributed Machines -/

/-- Base-`(β + 1)` encoding of a truncated neighbourhood vector `N : Fin n → Fin (β + 1)`. -/
@[expose] def encodeNbhd (β : ℕ) {n : ℕ} (N : Fin n → Fin (β + 1)) : ℕ :=
  ∑ r : Fin n, (N r).val * (β + 1) ^ r.val

/-- Sum-formula characterization of `encodeNbhd`. -/
theorem encodeNbhd_eq (β : ℕ) {n : ℕ} (N : Fin n → Fin (β + 1)) :
    encodeNbhd β N = ∑ r : Fin n, (N r).val * (β + 1) ^ r.val := by rfl

/-- Extract digit `r` of a base-`(β + 1)`-encoded neighbourhood code. -/
@[expose] def nbhdDigit (β ncode r : ℕ) : ℕ :=
  (ncode / (β + 1) ^ r) % (β + 1)

/-- Decode a natural number `ncode` back into a neighbourhood vector `Fin n → Fin (β + 1)`. -/
def decodeNbhd (β n ncode : ℕ) : Fin n → Fin (β + 1) :=
  fun r ↦ ⟨nbhdDigit β ncode r.val, Nat.mod_lt _ (Nat.succ_pos β)⟩

private theorem sum_digits_lt_pow_aux (b m : ℕ) (hb : 1 ≤ b) (f : Fin m → ℕ)
    (hf : ∀ i : Fin m, f i < b) :
    ∑ i : Fin m, f i * b ^ i.val < b ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Nat.pow_succ]
    have h1 := ih (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc)
    have h2 : f (Fin.last k) * b ^ k ≤ (b - 1) * b ^ k :=
      Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hf (Fin.last k)))
    have h3 : (b - 1) * b ^ k + b ^ k = b ^ k * b := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hb, Nat.mul_comm]
    simp only [Fin.val_castSucc, Fin.val_last] at h2 ⊢; omega

/-- Every encoded neighbourhood vector satisfies `encodeNbhd β N < (β + 1) ^ n`. -/
theorem encodeNbhd_lt (β : ℕ) {n : ℕ} (N : Fin n → Fin (β + 1)) :
    encodeNbhd β N < (β + 1) ^ n :=
  sum_digits_lt_pow_aux (β + 1) n (Nat.succ_pos β) (fun r ↦ (N r).val) (fun r ↦ (N r).isLt)

/-- Extracting digit `r` from `encodeNbhd β N` recovers `(N r).val` exactly. -/
theorem nbhdDigit_encodeNbhd (β : ℕ) {n : ℕ} (N : Fin n → Fin (β + 1)) (r : Fin n) :
    nbhdDigit β (encodeNbhd β N) r.val = (N r).val := by
  induction n with
  | zero => exact r.elim0
  | succ k ih =>
    rw [encodeNbhd, Fin.sum_univ_succ]
    have htail : ∑ i : Fin k, (N i.succ).val * (β + 1) ^ i.succ.val =
        (β + 1) * encodeNbhd β (fun i : Fin k ↦ N i.succ) := by
      rw [encodeNbhd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_succ, pow_succ', ← Nat.mul_assoc, Nat.mul_comm _ (β + 1), Nat.mul_assoc]
    rw [htail, Fin.val_zero, pow_zero, Nat.mul_one]
    refine Fin.cases ?_ ?_ r
    · dsimp only [nbhdDigit]
      rw [Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (N 0).isLt]
    · intro j
      dsimp only [nbhdDigit]
      rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (Nat.succ_pos β), Nat.div_eq_of_lt (N 0).isLt, Nat.zero_add]
      exact ih (fun i ↦ N i.succ) j

/-- `decodeNbhd` is a left inverse to `encodeNbhd`. -/
theorem decodeNbhd_encodeNbhd (β : ℕ) {n : ℕ} (N : Fin n → Fin (β + 1)) :
    decodeNbhd β n (encodeNbhd β N) = N := by
  funext r; apply Fin.ext; exact nbhdDigit_encodeNbhd β N r

/-- Explicit finite truth-table representation of a distributed machine over `Fin numΛ` with state
space `Fin numQ` and counting bound `beta`. -/
@[ext] structure EncodedMachine : Type where
  /-- Number of states `|Q|`. -/
  numQ : ℕ
  /-- Number of graph labels `|Λ|`. -/
  numΛ : ℕ
  /-- Counting bound `β`. -/
  beta : ℕ
  /-- Initial state table `initTable[l] = δ₀(l)` of length `numΛ`. -/
  initTable : List ℕ
  /-- Accepting state indicator table of length `numQ`. -/
  acceptTable : List Bool
  /-- Rejecting state indicator table of length `numQ`. -/
  rejectTable : List Bool
  /-- Transition table `deltaTable[q][encodeNbhd beta N] = δ(q, N)`. -/
  deltaTable : List (List ℕ)
  deriving DecidableEq

/-- Tuple equivalence backing `Primcodable EncodedMachine`. -/
def EncodedMachine.toTupleEquiv :
    EncodedMachine ≃ ℕ × ℕ × ℕ × List ℕ × List Bool × List Bool × List (List ℕ) where
  toFun e := (e.numQ, e.numΛ, e.beta, e.initTable, e.acceptTable, e.rejectTable, e.deltaTable)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance EncodedMachine.instPrimcodable : Primcodable EncodedMachine :=
  Primcodable.ofEquiv _ EncodedMachine.toTupleEquiv

/-- Well-formedness predicate for an `EncodedMachine`: positive `numQ` and `beta`, exact table
lengths, in-range state indices, and disjoint accepting/rejecting sets. -/
structure EncodedMachine.WellFormed (e : EncodedMachine) : Prop where
  /-- State space is nonempty. -/
  numQ_pos : 0 < e.numQ
  /-- Counting bound is positive. -/
  beta_pos : 0 < e.beta
  /-- Initial-state table has length `numΛ`. -/
  initTable_length : e.initTable.length = e.numΛ
  /-- All entries of `initTable` are valid state indices `< numQ`. -/
  initTable_lt : ∀ x ∈ e.initTable, x < e.numQ
  /-- Accepting-state table has length `numQ`. -/
  acceptTable_length : e.acceptTable.length = e.numQ
  /-- Rejecting-state table has length `numQ`. -/
  rejectTable_length : e.rejectTable.length = e.numQ
  /-- Accepting and rejecting state sets are disjoint. -/
  disjoint_accept_reject : ∀ q : Fin e.numQ,
    ¬ (e.acceptTable.getD q.val false = true ∧ e.rejectTable.getD q.val false = true)
  /-- Transition table has `numQ` rows. -/
  deltaTable_length : e.deltaTable.length = e.numQ
  /-- Each row has `(beta + 1) ^ numQ` entries, all valid state indices `< numQ`. -/
  deltaTable_spec : ∀ row ∈ e.deltaTable,
    row.length = (e.beta + 1) ^ e.numQ ∧ ∀ x ∈ row, x < e.numQ

/-- Interpret a well-formed `EncodedMachine` as a genuine `DistributedMachine`. -/
@[expose] def EncodedMachine.toMachine (e : EncodedMachine) (h : e.WellFormed) :
    DistributedMachine (Fin e.numΛ) (Fin e.numQ) where
  beta := e.beta
  beta_pos := h.beta_pos
  finiteQ := inferInstance
  init l := ⟨e.initTable[l.val]'(by rw [h.initTable_length]; exact l.isLt),
    h.initTable_lt _ (List.getElem_mem _)⟩
  delta q N :=
    have hq : q.val < e.deltaTable.length := by rw [h.deltaTable_length]; exact q.isLt
    have hrow := h.deltaTable_spec _ (List.getElem_mem hq)
    have hnc : encodeNbhd e.beta N < (e.deltaTable[q.val]'hq).length := by
      rw [hrow.1]; exact encodeNbhd_lt e.beta N
    ⟨(e.deltaTable[q.val]'hq)[encodeNbhd e.beta N]'hnc, hrow.2 _ (List.getElem_mem hnc)⟩
  accept := { q : Fin e.numQ | e.acceptTable.getD q.val false = true }
  reject := { q : Fin e.numQ | e.rejectTable.getD q.val false = true }
  disjoint_accept_reject := by
    rw [Set.disjoint_left]
    intro q ha hr
    exact h.disjoint_accept_reject q ⟨ha, hr⟩

/-- Initial-state value of `EncodedMachine.toMachine`. -/
theorem EncodedMachine.toMachine_init_val {e : EncodedMachine} (h : e.WellFormed)
    (l : Fin e.numΛ) :
    ((e.toMachine h).init l).val =
      e.initTable[l.val]'(by rw [h.initTable_length]; exact l.isLt) := by rfl

/-- Transition value of `EncodedMachine.toMachine`. -/
theorem EncodedMachine.toMachine_delta_val {e : EncodedMachine} (h : e.WellFormed)
    (q : Fin e.numQ) (N : Fin e.numQ → Fin (e.beta + 1)) :
    ((e.toMachine h).delta q N).val =
      (e.deltaTable[q.val]'(by rw [h.deltaTable_length]; exact q.isLt))[encodeNbhd e.beta N]'(by
        have hq : q.val < e.deltaTable.length := by rw [h.deltaTable_length]; exact q.isLt
        have hrow := h.deltaTable_spec _ (List.getElem_mem hq)
        rw [hrow.1]; exact encodeNbhd_lt e.beta N) := by rfl

/-- An `EncodedMachine` is a valid distributed automaton for equivalence class `cls` iff it is
well-formed, matches `cls`'s detection and acceptance parameters, and is consistent on all
labelled graphs under `stdScheduler .liberal cls.fair`. -/
def IsValidAutomaton (cls : EquivClass) (e : EncodedMachine) : Prop :=
  ∃ h : e.WellFormed,
    MachineMatchesClass (e.toMachine h) cls.det cls.acc ∧
    IsConsistentOn (e.toMachine h) (stdScheduler.{0} .liberal cls.fair) Set.univ

/-- The emptiness predicate for `EncodedMachine` in equivalence class `cls`: no
`Fin e.numΛ`-labelled graph is accepted on all fair liberal runs. -/
def LanguageEmpty (cls : EquivClass) (e : EncodedMachine) : Prop :=
  ∀ (h : e.WellFormed) (G : LabelledGraph.{0} (Fin e.numΛ)),
    ¬ ∀ σ ∈ (stdScheduler.{0} .liberal cls.fair).fair G,
      IsAcceptingRun (e.toMachine h) (inducedRun (e.toMachine h) G σ)

/-- Well-formedness and validity of an `EncodedMachine` transported from an isomorphic machine. -/
theorem isValidAutomaton_of_iso {cls : EquivClass} {Λ Q : Type*}
    {M : DistributedMachine Λ Q} {e : EncodedMachine} (hwf : e.WellFormed)
    (hiso : M.Iso (e.toMachine hwf))
    (hcls : MachineMatchesClass M cls.det cls.acc)
    (hcons : IsConsistentOn M (stdScheduler.{0} .liberal cls.fair) Set.univ) :
    IsValidAutomaton cls e :=
  ⟨hwf, (hiso.matchesClass_iff cls.det cls.acc).mp hcls,
    (hiso.isConsistentOn_iff .liberal cls.fair).mp hcons⟩

/-- Language nonemptiness of a well-formed `EncodedMachine` transported from an isomorphic
machine. -/
theorem not_languageEmpty_iff_of_iso {cls : EquivClass} {Λ Q : Type*}
    {M : DistributedMachine Λ Q} {e : EncodedMachine} (hwf : e.WellFormed)
    (hiso : M.Iso (e.toMachine hwf)) :
    ¬ LanguageEmpty cls e ↔
      ∃ G : LabelledGraph.{0} Λ, ∀ σ ∈ (stdScheduler.{0} .liberal cls.fair).fair G,
        IsAcceptingRun M (inducedRun M G σ) := by
  rw [LanguageEmpty]
  push Not
  constructor
  · rintro ⟨_, G, hG⟩
    exact (hiso.exists_accepted_iff .liberal cls.fair).mpr ⟨G, hG⟩
  · intro h
    obtain ⟨G, hG⟩ := (hiso.exists_accepted_iff .liberal cls.fair).mp h
    exact ⟨hwf, G, hG⟩

/-! ### Part 4: Encoding Arbitrary Concrete Finite Machines and `Primrec` Helpers -/

/-- Canonical `EncodedMachine` of any concrete finite `DistributedMachine (Fin nΛ) (Fin nQ)`. -/
noncomputable def EncodedMachine.ofMachine {nΛ nQ : ℕ}
    (M : DistributedMachine (Fin nΛ) (Fin nQ)) : EncodedMachine where
  numQ := nQ
  numΛ := nΛ
  beta := M.beta
  initTable := List.ofFn fun l : Fin nΛ ↦ (M.init l).val
  acceptTable := List.ofFn fun q : Fin nQ ↦ @decide (q ∈ M.accept) (Classical.propDecidable _)
  rejectTable := List.ofFn fun q : Fin nQ ↦ @decide (q ∈ M.reject) (Classical.propDecidable _)
  deltaTable := List.ofFn fun q : Fin nQ ↦
    List.ofFn fun nc : Fin ((M.beta + 1) ^ nQ) ↦ (M.delta q (decodeNbhd M.beta nQ nc.val)).val

/-- `EncodedMachine.ofMachine M` is well-formed whenever `0 < nQ`. -/
theorem EncodedMachine.ofMachine_wellFormed {nΛ nQ : ℕ} (hq : 0 < nQ)
    (M : DistributedMachine (Fin nΛ) (Fin nQ)) :
    (EncodedMachine.ofMachine M).WellFormed where
  numQ_pos := hq
  beta_pos := M.beta_pos
  initTable_length := List.length_ofFn
  initTable_lt x hx := by
    rw [ofMachine] at hx
    rcases List.mem_ofFn.mp hx with ⟨l, rfl⟩
    exact (M.init l).isLt
  acceptTable_length := List.length_ofFn
  rejectTable_length := List.length_ofFn
  disjoint_accept_reject q := by
    let q' : Fin nQ := q
    change ¬ ((List.ofFn fun x : Fin nQ ↦ @decide (x ∈ M.accept) (Classical.propDecidable _)).getD
        q'.val false = true ∧
      (List.ofFn fun x : Fin nQ ↦ @decide (x ∈ M.reject) (Classical.propDecidable _)).getD
        q'.val false = true)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, List.getElem?_ofFn]
    simp only [q'.isLt, ↓reduceDIte, Option.getD_some, decide_eq_true_eq]
    rintro ⟨ha, hr⟩
    exact Set.disjoint_left.mp M.disjoint_accept_reject ha hr
  deltaTable_length := List.length_ofFn
  deltaTable_spec row hrow := by
    rw [ofMachine] at hrow
    rcases List.mem_ofFn.mp hrow with ⟨q, rfl⟩
    refine ⟨List.length_ofFn, fun x hx ↦ ?_⟩
    rcases List.mem_ofFn.mp hx with ⟨nc, rfl⟩
    exact (M.delta q _).isLt

/-- `EncodedMachine.ofMachine M` encodes `M` up to exact identity isomorphism. -/
noncomputable def EncodedMachine.ofMachine_iso {nΛ nQ : ℕ} (hq : 0 < nQ)
    (M : DistributedMachine (Fin nΛ) (Fin nQ)) :
    M.Iso ((EncodedMachine.ofMachine M).toMachine (ofMachine_wellFormed hq M)) where
  eΛ := Equiv.refl _
  eQ := Equiv.refl _
  map_beta := rfl
  map_init l := by
    apply Fin.ext
    simp only [toMachine, ofMachine, List.getElem_ofFn, Fin.eta]; rfl
  map_delta q N₁ N₂ hN := by
    have hNeq : N₁ = N₂ := funext fun r ↦ Fin.ext (hN r)
    subst hNeq
    apply Fin.ext
    simp only [toMachine, ofMachine, List.getElem_ofFn, Fin.eta, decodeNbhd_encodeNbhd]; rfl
  map_accept q := by
    change q ∈ M.accept ↔
      (List.ofFn fun q' : Fin nQ ↦ @decide (q' ∈ M.accept) (Classical.propDecidable _)).getD
        q.val false = true
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [q.isLt, ↓reduceDIte, Option.getD_some, Fin.eta, decide_eq_true_eq]
  map_reject q := by
    change q ∈ M.reject ↔
      (List.ofFn fun q' : Fin nQ ↦ @decide (q' ∈ M.reject) (Classical.propDecidable _)).getD
        q.val false = true
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [q.isLt, ↓reduceDIte, Option.getD_some, Fin.eta, decide_eq_true_eq]

/-- Natural number exponentiation `a ^ b` is primitive recursive. -/
theorem primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

/-- Extracting a base-`(β + 1)` digit is primitive recursive in `((β, nc), r)`. -/
theorem primrec_nbhdDigit : Primrec (fun x : (ℕ × ℕ) × ℕ ↦ nbhdDigit x.1.1 x.1.2 x.2) := by
  dsimp only [nbhdDigit]
  have hb1 : Primrec fun x : (ℕ × ℕ) × ℕ ↦ x.1.1 + 1 :=
    Primrec.succ.comp (Primrec.fst.comp Primrec.fst)
  have hpow : Primrec fun x : (ℕ × ℕ) × ℕ ↦ (x.1.1 + 1) ^ x.2 :=
    primrec_nat_pow.comp hb1 Primrec.snd
  have hdiv : Primrec fun x : (ℕ × ℕ) × ℕ ↦ x.1.2 / (x.1.1 + 1) ^ x.2 :=
    Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst) hpow
  exact Primrec.nat_mod.comp hdiv hb1

/-- Build an `EncodedMachine` directly from primitive-recursive table-entry functions. -/
@[expose] def EncodedMachine.mkFromFn {α : Type*} (nQ nΛ β : α → ℕ)
    (initFn : α → ℕ → ℕ) (accFn rejFn : α → ℕ → Bool)
    (deltaFn : α → ℕ × ℕ → ℕ) (a : α) : EncodedMachine where
  numQ := nQ a
  numΛ := nΛ a
  beta := β a
  initTable := (List.range (nΛ a)).map (initFn a)
  acceptTable := (List.range (nQ a)).map (accFn a)
  rejectTable := (List.range (nQ a)).map (rejFn a)
  deltaTable := (List.range (nQ a)).map fun q ↦
    (List.range ((β a + 1) ^ nQ a)).map fun nc ↦ deltaFn a (q, nc)

/-- `numQ` field of `EncodedMachine.mkFromFn`. -/
theorem EncodedMachine.mkFromFn_numQ {α : Type*} (nQ nΛ β : α → ℕ)
    (initFn : α → ℕ → ℕ) (accFn rejFn : α → ℕ → Bool)
    (deltaFn : α → ℕ × ℕ → ℕ) (a : α) :
    (EncodedMachine.mkFromFn nQ nΛ β initFn accFn rejFn deltaFn a).numQ = nQ a := by rfl

/-- `numΛ` field of `EncodedMachine.mkFromFn`. -/
theorem EncodedMachine.mkFromFn_numΛ {α : Type*} (nQ nΛ β : α → ℕ)
    (initFn : α → ℕ → ℕ) (accFn rejFn : α → ℕ → Bool)
    (deltaFn : α → ℕ × ℕ → ℕ) (a : α) :
    (EncodedMachine.mkFromFn nQ nΛ β initFn accFn rejFn deltaFn a).numΛ = nΛ a := by rfl

/-- `beta` field of `EncodedMachine.mkFromFn`. -/
theorem EncodedMachine.mkFromFn_beta {α : Type*} (nQ nΛ β : α → ℕ)
    (initFn : α → ℕ → ℕ) (accFn rejFn : α → ℕ → Bool)
    (deltaFn : α → ℕ × ℕ → ℕ) (a : α) :
    (EncodedMachine.mkFromFn nQ nΛ β initFn accFn rejFn deltaFn a).beta = β a := by rfl

/-- `initTable` field of `EncodedMachine.mkFromFn`. -/
theorem EncodedMachine.mkFromFn_initTable {α : Type*} (nQ nΛ β : α → ℕ)
    (initFn : α → ℕ → ℕ) (accFn rejFn : α → ℕ → Bool)
    (deltaFn : α → ℕ × ℕ → ℕ) (a : α) :
    (EncodedMachine.mkFromFn nQ nΛ β initFn accFn rejFn deltaFn a).initTable =
      (List.range (nΛ a)).map (initFn a) := by rfl

/-- `acceptTable` field of `EncodedMachine.mkFromFn`. -/
theorem EncodedMachine.mkFromFn_acceptTable {α : Type*} (nQ nΛ β : α → ℕ)
    (initFn : α → ℕ → ℕ) (accFn rejFn : α → ℕ → Bool)
    (deltaFn : α → ℕ × ℕ → ℕ) (a : α) :
    (EncodedMachine.mkFromFn nQ nΛ β initFn accFn rejFn deltaFn a).acceptTable =
      (List.range (nQ a)).map (accFn a) := by rfl

/-- `rejectTable` field of `EncodedMachine.mkFromFn`. -/
theorem EncodedMachine.mkFromFn_rejectTable {α : Type*} (nQ nΛ β : α → ℕ)
    (initFn : α → ℕ → ℕ) (accFn rejFn : α → ℕ → Bool)
    (deltaFn : α → ℕ × ℕ → ℕ) (a : α) :
    (EncodedMachine.mkFromFn nQ nΛ β initFn accFn rejFn deltaFn a).rejectTable =
      (List.range (nQ a)).map (rejFn a) := by rfl

/-- `deltaTable` field of `EncodedMachine.mkFromFn`. -/
theorem EncodedMachine.mkFromFn_deltaTable {α : Type*} (nQ nΛ β : α → ℕ)
    (initFn : α → ℕ → ℕ) (accFn rejFn : α → ℕ → Bool)
    (deltaFn : α → ℕ × ℕ → ℕ) (a : α) :
    (EncodedMachine.mkFromFn nQ nΛ β initFn accFn rejFn deltaFn a).deltaTable =
      (List.range (nQ a)).map fun q ↦
        (List.range ((β a + 1) ^ nQ a)).map fun nc ↦ deltaFn a (q, nc) := by rfl

/-- `EncodedMachine.mkFromFn` is primitive recursive whenever all component functions are. -/
theorem EncodedMachine.primrec_mkFromFn {α : Type*} [Primcodable α]
    {nQ nΛ β : α → ℕ} {initFn : α → ℕ → ℕ} {accFn rejFn : α → ℕ → Bool}
    {deltaFn : α → ℕ × ℕ → ℕ}
    (hnQ : Primrec nQ) (hnΛ : Primrec nΛ) (hβ : Primrec β)
    (hinit : Primrec₂ initFn) (hacc : Primrec₂ accFn) (hrej : Primrec₂ rejFn)
    (hdelta : Primrec₂ deltaFn) :
    Primrec (EncodedMachine.mkFromFn nQ nΛ β initFn accFn rejFn deltaFn) := by
  rw [← Primrec.of_equiv_iff EncodedMachine.toTupleEquiv]
  dsimp only [EncodedMachine.toTupleEquiv, EncodedMachine.mkFromFn]
  have hinitT : Primrec fun a ↦ (List.range (nΛ a)).map (initFn a) :=
    Primrec.list_map (Primrec.list_range.comp hnΛ) hinit
  have haccT : Primrec fun a ↦ (List.range (nQ a)).map (accFn a) :=
    Primrec.list_map (Primrec.list_range.comp hnQ) hacc
  have hrejT : Primrec fun a ↦ (List.range (nQ a)).map (rejFn a) :=
    Primrec.list_map (Primrec.list_range.comp hnQ) hrej
  have hrow : Primrec₂ fun a q ↦
      (List.range ((β a + 1) ^ nQ a)).map fun nc ↦ deltaFn a (q, nc) := by
    refine Primrec.list_map
      (Primrec.list_range.comp (primrec_nat_pow.comp
        (Primrec.succ.comp (hβ.comp Primrec.fst)) (hnQ.comp Primrec.fst))) ?_
    exact (hdelta.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂
  have hdeltaT : Primrec fun a ↦
      (List.range (nQ a)).map fun q ↦
        (List.range ((β a + 1) ^ nQ a)).map fun nc ↦ deltaFn a (q, nc) :=
    Primrec.list_map (Primrec.list_range.comp hnQ) hrow
  exact Primrec.pair hnQ (Primrec.pair hnΛ (Primrec.pair hβ
    (Primrec.pair hinitT (Primrec.pair haccT (Primrec.pair hrejT hdeltaT)))))

/-- Projections of `EncodedMachine` are primitive recursive. -/
theorem EncodedMachine.primrec_numQ : Primrec EncodedMachine.numQ :=
  Primrec.fst.comp (Primrec.of_equiv_iff EncodedMachine.toTupleEquiv |>.mpr Primrec.id)

/-- Projection `numΛ` is primitive recursive. -/
theorem EncodedMachine.primrec_numΛ : Primrec EncodedMachine.numΛ :=
  (Primrec.fst.comp Primrec.snd).comp
    (Primrec.of_equiv_iff EncodedMachine.toTupleEquiv |>.mpr Primrec.id)

/-- Projection `beta` is primitive recursive. -/
theorem EncodedMachine.primrec_beta : Primrec EncodedMachine.beta :=
  (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp
    (Primrec.of_equiv_iff EncodedMachine.toTupleEquiv |>.mpr Primrec.id)

/-- Projection `initTable` is primitive recursive. -/
theorem EncodedMachine.primrec_initTable : Primrec EncodedMachine.initTable :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp
    (Primrec.of_equiv_iff EncodedMachine.toTupleEquiv |>.mpr Primrec.id)

/-- Projection `acceptTable` is primitive recursive. -/
theorem EncodedMachine.primrec_acceptTable : Primrec EncodedMachine.acceptTable :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).comp
    (Primrec.of_equiv_iff EncodedMachine.toTupleEquiv |>.mpr Primrec.id)

/-- Projection `rejectTable` is primitive recursive. -/
theorem EncodedMachine.primrec_rejectTable : Primrec EncodedMachine.rejectTable :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).comp
    (Primrec.of_equiv_iff EncodedMachine.toTupleEquiv |>.mpr Primrec.id)

/-- Projection `deltaTable` is primitive recursive. -/
theorem EncodedMachine.primrec_deltaTable : Primrec EncodedMachine.deltaTable :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).comp
    (Primrec.of_equiv_iff EncodedMachine.toTupleEquiv |>.mpr Primrec.id)

/-- Evaluating an `EncodedMachine`'s transition table at `(q, nc)` (defaulting to `0`). -/
@[expose] def EncodedMachine.evalDelta (e : EncodedMachine) (q nc : ℕ) : ℕ :=
  (e.deltaTable.getD q []).getD nc 0

/-- Expansion lemma for `EncodedMachine.evalDelta`. -/
theorem EncodedMachine.evalDelta_eq (e : EncodedMachine) (q nc : ℕ) :
    e.evalDelta q nc = (e.deltaTable.getD q []).getD nc 0 := by rfl

/-- `EncodedMachine.evalDelta` is primitive recursive. -/
theorem EncodedMachine.primrec_evalDelta :
    Primrec fun x : EncodedMachine × ℕ × ℕ ↦ x.1.evalDelta x.2.1 x.2.2 := by
  dsimp only [evalDelta]
  exact (Primrec.list_getD 0).comp
    ((Primrec.list_getD ([] : List ℕ)).comp
      (primrec_deltaTable.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)

/-- On well-formed machines, `evalDelta` agrees with `(e.toMachine h).delta`. -/
theorem EncodedMachine.evalDelta_eq_toMachine {e : EncodedMachine} (h : e.WellFormed)
    (q : Fin e.numQ) (N : Fin e.numQ → Fin (e.beta + 1)) :
    e.evalDelta q.val (encodeNbhd e.beta N) = ((e.toMachine h).delta q N).val := by
  dsimp only [evalDelta, toMachine]
  have hq : q.val < e.deltaTable.length := by rw [h.deltaTable_length]; exact q.isLt
  have hrow := h.deltaTable_spec _ (List.getElem_mem hq)
  have hnc : encodeNbhd e.beta N < (e.deltaTable[q.val]'hq).length := by
    rw [hrow.1]; exact encodeNbhd_lt e.beta N
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some,
    List.getElem?_eq_getElem hnc]

end

end Papers.arxiv_2504_07339
