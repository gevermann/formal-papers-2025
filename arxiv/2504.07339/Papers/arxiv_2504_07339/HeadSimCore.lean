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

public import Papers.arxiv_2504_07339.GraphFamilies
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Head Simulator Core: Machine, Pipelined Counter, and Layer-Bisimulation

This module defines the `da$f` Turing machine head simulator `headMachine T` (`main.tex:283, 309`),
shrinks arbitrary finite Turing machines to `Type 0` (`TuringMachine.toFin`), proves the counter
step bound `|Q| · m · |Γ|^m + m < (headBase T)^m`, establishes the NQLG layer-bisimulation theorem,
and provides the weighted counter invariants and single-cell TM step lemma used by `HeadSim.lean`.

## Main definitions

- `Papers.arxiv_2504_07339.TuringMachine.toFin`: universe-`0` finite-index copy of a TM.
- `Papers.arxiv_2504_07339.headBase`, `HeadState`, `headMachine`: `da$f` head-simulation
  machine.
- `Papers.arxiv_2504_07339.headPathGraph`: canonical `m`-vertex path on `Fin m`.

## Main results

- `Papers.arxiv_2504_07339.haltsWithinCells_add_lt_headBase_pow`: halting + wave time bound.
- `Papers.arxiv_2504_07339.headMachine_nqlg_bisim`: NQLG layer-bisimulation onto `headPathGraph`.
- `Papers.arxiv_2504_07339.headPath_tm_cell_step`: shared single-cell TM + counter transition
  lemma on prefixes of `headPathGraph`.
-/

namespace Papers.arxiv_2504_07339

public section

universe u uQ uΓ

/-! ### Shrinking Any Finite Turing Machine to `Type 0` -/

/-- Equivalence between `T.Q` and `Fin (Nat.card T.Q)`. -/
noncomputable def TuringMachine.equivFinQ (T : TuringMachine.{uQ, uΓ}) :
    T.Q ≃ Fin (Nat.card T.Q) := by
  have : Finite T.Q := T.finiteQ
  let _ : Fintype T.Q := Fintype.ofFinite T.Q
  exact (Fintype.equivFin T.Q).trans (finCongr Nat.card_eq_fintype_card.symm)

/-- Equivalence between `T.Γ` and `Fin (Nat.card T.Γ)`. -/
noncomputable def TuringMachine.equivFinΓ (T : TuringMachine.{uQ, uΓ}) :
    T.Γ ≃ Fin (Nat.card T.Γ) := by
  have : Finite T.Γ := T.finiteΓ
  let _ : Fintype T.Γ := Fintype.ofFinite T.Γ
  exact (Fintype.equivFin T.Γ).trans (finCongr Nat.card_eq_fintype_card.symm)

/-- Isomorphic copy of `T` with states `Fin (Nat.card T.Q)` and tape alphabet
`Fin (Nat.card T.Γ)` in `Type 0`. -/
@[expose] noncomputable def TuringMachine.toFin (T : TuringMachine.{uQ, uΓ}) :
    TuringMachine.{0, 0} where
  Q := Fin (Nat.card T.Q)
  finiteQ := inferInstance
  q0 := T.equivFinQ T.q0
  acceptStates := T.equivFinQ '' T.acceptStates
  Γ := Fin (Nat.card T.Γ)
  finiteΓ := inferInstance
  inputAlphabet := T.equivFinΓ '' T.inputAlphabet
  blank := T.equivFinΓ T.blank
  blank_not_mem := by
    rintro ⟨γ, hγ, heq⟩
    exact T.blank_not_mem (T.equivFinΓ.injective heq ▸ hγ)
  delta q γ := (T.delta (T.equivFinQ.symm q) (T.equivFinΓ.symm γ)).map
    fun ⟨q', γ', d⟩ ↦ (T.equivFinQ q', T.equivFinΓ γ', d)
  delta_accept := by
    rintro f ⟨f₀, hf₀, rfl⟩ γ
    simp only [Equiv.symm_apply_apply, T.delta_accept f₀ hf₀, Option.map_none]

private noncomputable def mapCfgToFin (T : TuringMachine.{uQ, uΓ}) (c : TMCfg T) : TMCfg T.toFin :=
  ⟨T.equivFinQ c.state, fun i ↦ T.equivFinΓ (c.tape i), c.head⟩

private theorem toFin_step_map (T : TuringMachine.{uQ, uΓ}) (c : TMCfg T) :
    T.toFin.step (mapCfgToFin T c) = (T.step c).map (mapCfgToFin T) := by
  rw [TuringMachine.step_eq, TuringMachine.step_eq]
  dsimp only [TuringMachine.toFin, mapCfgToFin]
  simp only [Equiv.symm_apply_apply]
  cases hd : T.delta c.state (c.tape c.head) with
  | none => rfl
  | some res =>
    rcases res with ⟨q', γ', d⟩
    simp only [Option.map_some]
    congr 1
    apply TMCfg.ext
    · rfl
    · funext i
      dsimp only [mapCfgToFin]
      by_cases hi : i = c.head
      · subst hi; simp only [Function.update_self]
      · simp only [Function.update_of_ne hi]
    · rfl

private theorem toFin_run_eq (T : TuringMachine.{uQ, uΓ}) (k : ℕ) :
    T.toFin.run k = (T.run k).map (mapCfgToFin T) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [TuringMachine.run_succ, TuringMachine.run_succ, ih]
    cases hr : T.run k with
    | none => rfl
    | some c =>
      simp only [Option.map_some, Option.bind_some]
      exact toFin_step_map T c

/-- `T.toFin` halts at step `n` iff `T` halts at step `n`. -/
theorem TuringMachine.toFin_haltsAt_iff (T : TuringMachine.{uQ, uΓ}) (n : ℕ) :
    T.toFin.HaltsAt n ↔ T.HaltsAt n := by
  rw [TuringMachine.haltsAt_iff, TuringMachine.haltsAt_iff, toFin_run_eq]
  constructor
  · rintro ⟨c', hc', hst⟩
    cases hr : T.run n with
    | none => rw [hr] at hc'; cases hc'
    | some c =>
      rw [hr, Option.map_some, Option.some.injEq] at hc'
      subst hc'; rw [toFin_step_map] at hst
      refine ⟨c, rfl, ?_⟩
      cases hs : T.step c with
      | none => rfl
      | some _ => rw [hs] at hst; cases hst
  · rintro ⟨c, hrc, hst⟩
    refine ⟨mapCfgToFin T c, by rw [hrc]; rfl, by rw [toFin_step_map, hst]; rfl⟩

/-- `T.toFin` halts within `m` cells iff `T` halts within `m` cells. -/
theorem TuringMachine.toFin_haltsWithinCells_iff (T : TuringMachine.{uQ, uΓ}) (m : ℕ) :
    T.toFin.HaltsWithinCells m ↔ T.HaltsWithinCells m := by
  rw [TuringMachine.haltsWithinCells_iff, TuringMachine.haltsWithinCells_iff]
  constructor
  · rintro ⟨n, hn, hb⟩
    refine ⟨n, (T.toFin_haltsAt_iff n).mp hn, fun k hk c hrc ↦ ?_⟩
    exact hb k hk (mapCfgToFin T c) (by rw [toFin_run_eq, hrc]; rfl)
  · rintro ⟨n, hn, hb⟩
    refine ⟨n, (T.toFin_haltsAt_iff n).mpr hn, fun k hk c' hrc' ↦ ?_⟩
    rw [toFin_run_eq] at hrc'
    cases hr : T.run k with
    | none => rw [hr] at hrc'; cases hrc'
    | some c =>
      rw [hr, Option.map_some, Option.some.injEq] at hrc'
      subst hrc'; exact hb k hk c hr

/-- `T.toFin` halts on blank tape iff `T` halts on blank tape. -/
theorem TuringMachine.toFin_haltsOnBlankTape_iff (T : TuringMachine.{uQ, uΓ}) :
    T.toFin.HaltsOnBlankTape ↔ T.HaltsOnBlankTape := by
  rw [TuringMachine.haltsOnBlankTape_iff, TuringMachine.haltsOnBlankTape_iff]
  exact exists_congr fun n ↦ T.toFin_haltsAt_iff n

/-! ### Counter Base and Step Bound -/

/-- Base `b = (|Q| + 2)(|Γ| + 1)` of the pipelined ripple-carry step counter. -/
noncomputable def headBase (T : TuringMachine.{uQ, uΓ}) : ℕ :=
  (Nat.card T.Q + 2) * (Nat.card T.Γ + 1)

/-- Formula for `headBase T`. -/
theorem headBase_eq (T : TuringMachine.{uQ, uΓ}) :
    headBase T = (Nat.card T.Q + 2) * (Nat.card T.Γ + 1) := by rfl

/-- The counter base is always at least `6`. -/
theorem headBase_ge_six (T : TuringMachine.{uQ, uΓ}) : 6 ≤ headBase T := by
  have : Finite T.Q := T.finiteQ
  have : Finite T.Γ := T.finiteΓ
  have : Nonempty T.Q := ⟨T.q0⟩
  have : Nonempty T.Γ := ⟨T.blank⟩
  have hQ : 1 ≤ Nat.card T.Q := Nat.card_pos
  have hΓ : 1 ≤ Nat.card T.Γ := Nat.card_pos
  dsimp only [headBase]
  calc 6 = 3 * 2 := by norm_num
    _ ≤ (Nat.card T.Q + 2) * (Nat.card T.Γ + 1) := Nat.mul_le_mul (by omega) (by omega)

/-- Any `m`-cell halting run plus its `m`-step acceptance wave completes strictly before
`(headBase T) ^ m` steps. -/
theorem haltsWithinCells_add_lt_headBase_pow (T : TuringMachine.{uQ, uΓ}) {m : ℕ} (hm : 1 ≤ m) :
    Nat.card T.Q * m * (Nat.card T.Γ) ^ m + m < (headBase T) ^ m := by
  set q := Nat.card T.Q
  set g := Nat.card T.Γ
  set b := headBase T
  have hb6 : 6 ≤ b := headBase_ge_six T
  have hbg : 2 * g ≤ b := Nat.mul_le_mul (by omega : 2 ≤ q + 2) (by omega)
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Nat.mul_one, pow_one]
    have hmul : b = q * g + q + 2 * g + 2 := by dsimp only [b, headBase, q, g]; ring
    omega
  | succ k hk ih =>
    have hpow : b ^ (k + 1) = b * b ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hterm1 : q * (k + 1) * g ^ (k + 1) ≤ b * (q * k * g ^ k) := by
      calc q * (k + 1) * g ^ (k + 1)
          = (q * (k + 1)) * (g ^ k * g) := by rw [Nat.pow_succ]
        _ ≤ (q * (2 * k)) * (g ^ k * g) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left q (by omega))
        _ = (2 * g) * (q * k * g ^ k) := by ring
        _ ≤ b * (q * k * g ^ k) := Nat.mul_le_mul_right _ hbg
    have hterm2 : k + 1 < b * k := by
      have : 6 * k ≤ b * k := Nat.mul_le_mul_right k hb6
      omega
    rw [hpow]
    calc q * (k + 1) * g ^ (k + 1) + (k + 1)
        < b * (q * k * g ^ k) + b * k := by omega
      _ = b * (q * k * g ^ k + k) := by rw [Nat.mul_add]
      _ ≤ b * b ^ k := Nat.mul_le_mul_left b (Nat.le_of_lt ih)

/-! ### Head Simulator States and Machine (`headMachine`) -/

/-- States of the Turing machine head simulator `headMachine T`. -/
inductive HeadState (T : TuringMachine.{uQ, uΓ}) : Type (max uQ uΓ)
  | init (n : ZMod 3)
  | tape (n : ZMod 3) (sym : T.Γ) (head : Option T.Q) (digit : Fin (headBase T)) (carry : Bool)
  | accept
  | reject

/-- `HeadState T` is finite for any finite Turing machine `T`. -/
theorem headState_finite (T : TuringMachine.{uQ, uΓ}) : Finite (HeadState T) := by
  have : Finite T.Q := T.finiteQ
  have : Finite T.Γ := T.finiteΓ
  let e : HeadState T ≃
      ZMod 3 ⊕ (ZMod 3 × T.Γ × Option T.Q × Fin (headBase T) × Bool) ⊕ Bool :=
    { toFun := fun
        | .init n => Sum.inl n
        | .tape n s h d c => Sum.inr (Sum.inl (n, s, h, d, c))
        | .accept => Sum.inr (Sum.inr true)
        | .reject => Sum.inr (Sum.inr false)
      invFun := fun
        | Sum.inl n => .init n
        | Sum.inr (Sum.inl (n, s, h, d, c)) => .tape n s h d c
        | Sum.inr (Sum.inr true) => .accept
        | Sum.inr (Sum.inr false) => .reject
      left_inv := fun q ↦ by cases q <;> rfl
      right_inv := fun x ↦ by
        rcases x with n | (⟨n, s, h, d, c⟩ | b)
        · rfl
        · rfl
        · cases b <;> rfl }
  exact Finite.of_equiv _ e.symm

/-- Increment a base-`(headBase T)` digit by `inc : Bool`, returning `(newDigit, carryOut)`. -/
noncomputable def headTickDigit (T : TuringMachine.{uQ, uΓ}) (digit : Fin (headBase T))
    (inc : Bool) : Fin (headBase T) × Bool :=
  if inc then
    if h : digit.val + 1 < headBase T then (⟨digit.val + 1, h⟩, false)
    else (⟨0, by have := headBase_ge_six T; omega⟩, true)
  else (digit, false)

/-- Exact base-`b` ripple-carry identity for `headTickDigit`. -/
theorem headTickDigit_val (T : TuringMachine.{uQ, uΓ}) (d : Fin (headBase T)) (inc : Bool) :
    (headTickDigit T d inc).1.val + headBase T * (headTickDigit T d inc).2.toNat =
      d.val + inc.toNat := by
  cases inc with
  | false => simp only [headTickDigit, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false,
      Nat.mul_zero, Nat.add_zero]
  | true =>
    dsimp only [headTickDigit]
    simp only [↓reduceIte]
    split_ifs with h
    · simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero, Bool.toNat_true]
    · have := d.isLt; simp only [Bool.toNat_true, Nat.mul_one, Nat.zero_add]; omega

/-- Unfolding formula for `headTickDigit`. -/
theorem headTickDigit_eq (T : TuringMachine.{uQ, uΓ}) (digit : Fin (headBase T)) (inc : Bool) :
    headTickDigit T digit inc =
      if inc then
        if h : digit.val + 1 < headBase T then (⟨digit.val + 1, h⟩, false)
        else (⟨0, by have := headBase_ge_six T; omega⟩, true)
      else (digit, false) := by rfl

/-- Existence of a `.tape` neighbour with modulo-3 label `n - 1`. -/
def headHasPrevTape (T : TuringMachine.{uQ, uΓ}) {β : ℕ}
    (N : HeadState T → Fin (β + 1)) (n : ZMod 3) : Prop :=
  ∃ sym' head' d' c', 0 < (N (.tape (n - 1) sym' head' d' c')).val

/-- Characterization of `headHasPrevTape`. -/
theorem headHasPrevTape_iff (T : TuringMachine.{uQ, uΓ}) {β : ℕ}
    (N : HeadState T → Fin (β + 1)) (n : ZMod 3) :
    headHasPrevTape T N n ↔ ∃ sym' head' d' c', 0 < (N (.tape (n - 1) sym' head' d' c')).val := by
  rfl

/-- Existence of a `.tape` neighbour with modulo-3 label `n + 1`. -/
def headHasNextTape (T : TuringMachine.{uQ, uΓ}) {β : ℕ}
    (N : HeadState T → Fin (β + 1)) (n : ZMod 3) : Prop :=
  ∃ sym' head' d' c', 0 < (N (.tape (n + 1) sym' head' d' c')).val

/-- Characterization of `headHasNextTape`. -/
theorem headHasNextTape_iff (T : TuringMachine.{uQ, uΓ}) {β : ℕ}
    (N : HeadState T → Fin (β + 1)) (n : ZMod 3) :
    headHasNextTape T N n ↔ ∃ sym' head' d' c', 0 < (N (.tape (n + 1) sym' head' d' c')).val := by
  rfl

/-- Existence of a `.tape` neighbour with modulo-3 label `n - 1` asserting `carry = true`. -/
def headPrevCarry (T : TuringMachine.{uQ, uΓ}) {β : ℕ}
    (N : HeadState T → Fin (β + 1)) (n : ZMod 3) : Prop :=
  ∃ sym' head' d', 0 < (N (.tape (n - 1) sym' head' d' true)).val

/-- Characterization of `headPrevCarry`. -/
theorem headPrevCarry_iff (T : TuringMachine.{uQ, uΓ}) {β : ℕ}
    (N : HeadState T → Fin (β + 1)) (n : ZMod 3) :
    headPrevCarry T N n ↔ ∃ sym' head' d', 0 < (N (.tape (n - 1) sym' head' d' true)).val := by
  rfl

/-- A left (`n - 1`) neighbour holds the TM head and transitions right into state `q'`. -/
def headIncomingLeft (T : TuringMachine.{uQ, uΓ}) {β : ℕ}
    (N : HeadState T → Fin (β + 1)) (n : ZMod 3) (q' : T.Q) : Prop :=
  ∃ sym' q d' c' γ', 0 < (N (.tape (n - 1) sym' (some q) d' c')).val ∧
    T.delta q sym' = some (q', γ', .right)

/-- Characterization of `headIncomingLeft`. -/
theorem headIncomingLeft_iff (T : TuringMachine.{uQ, uΓ}) {β : ℕ}
    (N : HeadState T → Fin (β + 1)) (n : ZMod 3) (q' : T.Q) :
    headIncomingLeft T N n q' ↔
      ∃ sym' q d' c' γ', 0 < (N (.tape (n - 1) sym' (some q) d' c')).val ∧
        T.delta q sym' = some (q', γ', .right) := by rfl

/-- A right (`n + 1`) neighbour holds the TM head and transitions left into state `q'`. -/
def headIncomingRight (T : TuringMachine.{uQ, uΓ}) {β : ℕ}
    (N : HeadState T → Fin (β + 1)) (n : ZMod 3) (q' : T.Q) : Prop :=
  ∃ sym' q d' c' γ', 0 < (N (.tape (n + 1) sym' (some q) d' c')).val ∧
    T.delta q sym' = some (q', γ', .left)

/-- Characterization of `headIncomingRight`. -/
theorem headIncomingRight_iff (T : TuringMachine.{uQ, uΓ}) {β : ℕ}
    (N : HeadState T → Fin (β + 1)) (n : ZMod 3) (q' : T.Q) :
    headIncomingRight T N n q' ↔
      ∃ sym' q d' c' γ', 0 < (N (.tape (n + 1) sym' (some q) d' c')).val ∧
        T.delta q sym' = some (q', γ', .left) := by rfl

/-- Transition function of `headMachine T` (`β = 1`, halting acceptance `a`). -/
noncomputable def headDelta (T : TuringMachine.{uQ, uΓ})
    (q : HeadState T) (N : HeadState T → Fin 2) : HeadState T :=
  match q with
  | .accept => .accept
  | .reject => .reject
  | .init n =>
    if n = 0 ∧ ¬ 0 < (N (.init 2)).val then
      .tape 0 T.blank (some T.q0) ⟨0, by have := headBase_ge_six T; omega⟩ false
    else
      .tape n T.blank none ⟨0, by have := headBase_ge_six T; omega⟩ false
  | .tape n sym head digit carry =>
    let _ := Classical.propDecidable (headHasPrevTape T N n)
    let _ := Classical.propDecidable (headHasNextTape T N n)
    let _ := Classical.propDecidable (headPrevCarry T N n)
    let _ := Classical.propDecidable (∃ q', headIncomingLeft T N n q')
    let _ := Classical.propDecidable (∃ q', headIncomingRight T N n q')
    if 0 < (N .accept).val then .accept
    else if 0 < (N .reject).val then .reject
    else if carry = true ∧ ¬ headHasNextTape T N n then .reject
    else
      let inc : Bool := decide (¬ headHasPrevTape T N n ∨ headPrevCarry T N n)
      let dc := headTickDigit T digit inc
      match head with
      | some st =>
        match T.delta st sym with
        | none => .accept
        | some (_, γ', .right) =>
          if ¬ headHasNextTape T N n then .reject
          else .tape n γ' none dc.1 dc.2
        | some (q', γ', .left) =>
          if ¬ headHasPrevTape T N n then .tape n γ' (some q') dc.1 dc.2
          else .tape n γ' none dc.1 dc.2
      | none =>
        if hL : ∃ q', headIncomingLeft T N n q' then
          .tape n sym (some hL.choose) dc.1 dc.2
        else if hR : ∃ q', headIncomingRight T N n q' then
          .tape n sym (some hR.choose) dc.1 dc.2
        else
          .tape n sym none dc.1 dc.2

/-- The `da$f` Turing machine head-simulation machine `headMachine T`. -/
noncomputable def headMachine (T : TuringMachine.{uQ, uΓ}) :
    DistributedMachine (ZMod 3) (HeadState T) where
  beta := 1
  beta_pos := by omega
  finiteQ := headState_finite T
  init l := .init l
  delta := headDelta T
  accept := {.accept}
  reject := {.reject}
  disjoint_accept_reject := by
    rw [Set.disjoint_left]
    rintro q rfl h; cases h

/-- `headMachine T` uses existential detection (`β = 1`) and halting acceptance (`a`). -/
theorem headMachine_matchesClass (T : TuringMachine.{uQ, uΓ}) :
    MachineMatchesClass (headMachine T) .exist .halt := by
  rw [machineMatchesClass_iff, machineMatchesDet_exist_iff, machineMatchesAcc_halt_iff]
  refine ⟨rfl, ?_⟩
  rintro q (rfl | rfl) N <;> rfl

/-- Initial state of `headMachine T`. -/
theorem headMachine_init (T : TuringMachine.{uQ, uΓ}) (l : ZMod 3) :
    (headMachine T).init l = .init l := by rfl

/-- Accepting set membership for `headMachine T`. -/
theorem headMachine_mem_accept_iff (T : TuringMachine.{uQ, uΓ}) (q : HeadState T) :
    q ∈ (headMachine T).accept ↔ q = .accept := by rfl

/-- Rejecting set membership for `headMachine T`. -/
theorem headMachine_mem_reject_iff (T : TuringMachine.{uQ, uΓ}) (q : HeadState T) :
    q ∈ (headMachine T).reject ↔ q = .reject := by rfl

/-- Transition equation on `.accept`. -/
theorem headMachine_delta_accept (T : TuringMachine.{uQ, uΓ}) (N) :
    (headMachine T).delta .accept N = .accept := by rfl

/-- Transition equation on `.reject`. -/
theorem headMachine_delta_reject (T : TuringMachine.{uQ, uΓ}) (N) :
    (headMachine T).delta .reject N = .reject := by rfl

/-- Transition equation on `.init n`. -/
theorem headMachine_delta_init (T : TuringMachine.{uQ, uΓ}) (n : ZMod 3) (N) :
    (headMachine T).delta (.init n) N =
      if n = 0 ∧ ¬ 0 < (N (.init 2)).val then
        .tape 0 T.blank (some T.q0) ⟨0, by have := headBase_ge_six T; omega⟩ false
      else
        .tape n T.blank none ⟨0, by have := headBase_ge_six T; omega⟩ false := by
  rfl

/-- Transition equation on `.tape n sym head digit carry`. -/
theorem headMachine_delta_tape (T : TuringMachine.{uQ, uΓ}) (n : ZMod 3) (sym : T.Γ)
    (head : Option T.Q) (digit : Fin (headBase T)) (carry : Bool) (N) :
    (headMachine T).delta (.tape n sym head digit carry) N =
      let _ := Classical.propDecidable (headHasPrevTape T N n)
      let _ := Classical.propDecidable (headHasNextTape T N n)
      let _ := Classical.propDecidable (headPrevCarry T N n)
      let _ := Classical.propDecidable (∃ q', headIncomingLeft T N n q')
      let _ := Classical.propDecidable (∃ q', headIncomingRight T N n q')
      if 0 < (N .accept).val then .accept
      else if 0 < (N .reject).val then .reject
      else if carry = true ∧ ¬ headHasNextTape T N n then .reject
      else
        let inc : Bool := decide (¬ headHasPrevTape T N n ∨ headPrevCarry T N n)
        let dc := headTickDigit T digit inc
        match head with
        | some st =>
          match T.delta st sym with
          | none => .accept
          | some (_, γ', .right) =>
            if ¬ headHasNextTape T N n then .reject
            else .tape n γ' none dc.1 dc.2
          | some (q', γ', .left) =>
            if ¬ headHasPrevTape T N n then .tape n γ' (some q') dc.1 dc.2
            else .tape n γ' none dc.1 dc.2
        | none =>
          if hL : ∃ q', headIncomingLeft T N n q' then
            .tape n sym (some hL.choose) dc.1 dc.2
          else if hR : ∃ q', headIncomingRight T N n q' then
            .tape n sym (some hR.choose) dc.1 dc.2
          else
            .tape n sym none dc.1 dc.2 := by
  rfl

/-- Once a vertex reaches `.accept`, it stays `.accept` forever. -/
theorem headMachine_accept_stay (T : TuringMachine.{uQ, uΓ}) (G : LabelledGraph.{u} (ZMod 3))
    {t : ℕ} {v : G.V} (h : syncRun (headMachine T) G t v = .accept) :
    ∀ t' ≥ t, syncRun (headMachine T) G t' v = .accept := by
  intro t' ht'
  induction t', ht' using Nat.le_induction with
  | base => exact h
  | succ k _ ih => rw [syncRun_succ, ih, headMachine_delta_accept]

/-- Once a vertex reaches `.reject`, it stays `.reject` forever. -/
theorem headMachine_reject_stay (T : TuringMachine.{uQ, uΓ}) (G : LabelledGraph.{u} (ZMod 3))
    {t : ℕ} {v : G.V} (h : syncRun (headMachine T) G t v = .reject) :
    ∀ t' ≥ t, syncRun (headMachine T) G t' v = .reject := by
  intro t' ht'
  induction t', ht' using Nat.le_induction with
  | base => exact h
  | succ k _ ih => rw [syncRun_succ, ih, headMachine_delta_reject]

/-! ### 1D Path Graph and NQLG Layer-Bisimulation -/

/-- Canonical `m`-vertex path graph on `Fin m` for 1D simulation analysis. -/
@[expose] def headPathGraph (m : ℕ) (hm : 1 ≤ m) : LabelledGraph.{0} (ZMod 3) where
  V := Fin m
  finiteV := inferInstance
  graph :=
    { Adj := fun i j ↦ i.val + 1 = j.val ∨ j.val + 1 = i.val
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by omega⟩ }
  connected := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    have h0 : ∀ k (hk : k < m),
        SimpleGraph.Reachable
          { Adj := fun i j : Fin m ↦ i.val + 1 = j.val ∨ j.val + 1 = i.val
            symm := ⟨fun _ _ h ↦ h.symm⟩
            loopless := ⟨fun _ h ↦ by omega⟩ }
          ⟨0, hm⟩ ⟨k, hk⟩ := by
      intro k; induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ k ih => intro hk; exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (Or.inl rfl))
    exact (h0 a.val a.isLt).symm.trans (h0 b.val b.isLt)
  label i := (i.val : ZMod 3)

/-- Vertex constructor for `headPathGraph m hm`. -/
@[expose] def headPathV {m : ℕ} (hm : 1 ≤ m) (i : Fin m) : (headPathGraph m hm).V := i

/-- On any `IsNQLG` graph, the layering map `layer : G.V → Fin m` is surjective. -/
theorem isNQLG_layer_surjective {G : LabelledGraph.{u} (ZMod 3)} {m : ℕ} (_hm : 1 ≤ m)
    (layer : G.V → Fin m)
    (hpred : ∀ v : G.V, 0 < (layer v).val →
      ∃ u : G.V, G.graph.Adj v u ∧ (layer u).val + 1 = (layer v).val)
    (hsucc : ∀ v : G.V, (layer v).val + 1 < m →
      ∃ w : G.V, G.graph.Adj v w ∧ (layer v).val + 1 = (layer w).val) :
    Function.Surjective layer := by
  obtain ⟨v_start⟩ := G.connected.nonempty
  have hex0 : ∃ v₀ : G.V, (layer v₀).val = 0 := by
    have hdown : ∀ k, ∀ v : G.V, (layer v).val = k → ∃ v₀ : G.V, (layer v₀).val = 0 := by
      intro k; induction k with
      | zero => intro v hv; exact ⟨v, hv⟩
      | succ k ih => intro v hv; obtain ⟨u, _, hu⟩ := hpred v (by omega); exact ih u (by omega)
    exact hdown (layer v_start).val v_start rfl
  obtain ⟨v₀, hv₀⟩ := hex0
  have hup : ∀ k (hk : k < m), ∃ v : G.V, layer v = ⟨k, hk⟩ := by
    intro k; induction k with
    | zero => intro hk; exact ⟨v₀, Fin.ext hv₀⟩
    | succ k ih =>
      intro hk; obtain ⟨v, hv⟩ := ih (by omega)
      obtain ⟨w, _, hw⟩ := hsucc v (by rw [hv]; dsimp only []; omega)
      exact ⟨w, Fin.ext (by rw [hv] at hw; dsimp only [] at hw ⊢; omega)⟩
  intro j; exact hup j.val j.isLt

/-- NQLG layer-bisimulation: on any `m`-layer NQLG `G`, `headMachine T` evolves identically to
the 1D path `headPathGraph m hm` projected along `layer`. -/
theorem headMachine_nqlg_bisim (T : TuringMachine.{uQ, uΓ})
    {G : LabelledGraph.{u} (ZMod 3)} {m : ℕ} (hm : 1 ≤ m) (layer : G.V → Fin m)
    (hlab : ∀ v : G.V, G.label v = ((layer v).val : ZMod 3))
    (hedge : ∀ u w : G.V, G.graph.Adj u w →
      (layer u).val + 1 = (layer w).val ∨ (layer w).val + 1 = (layer u).val)
    (hpred : ∀ v : G.V, 0 < (layer v).val →
      ∃ u : G.V, G.graph.Adj v u ∧ (layer u).val + 1 = (layer v).val)
    (hsucc : ∀ v : G.V, (layer v).val + 1 < m →
      ∃ w : G.V, G.graph.Adj v w ∧ (layer v).val + 1 = (layer w).val)
    (t : ℕ) (v : G.V) :
    syncRun (headMachine T) G t v =
      syncRun (headMachine T) (headPathGraph m hm) t (headPathV hm (layer v)) := by
  induction t generalizing v with
  | zero =>
    rw [syncRun_zero, syncRun_zero, headMachine_init, headMachine_init, hlab v]; rfl
  | succ t ih =>
    rw [syncRun_succ, syncRun_succ, ih v]
    congr 1; funext q; apply Fin.ext
    have hpos_iff :
        0 < (nbhdCount (headMachine T) G (syncRun (headMachine T) G t) v q).val ↔
        0 < (nbhdCount (headMachine T) (headPathGraph m hm)
          (syncRun (headMachine T) (headPathGraph m hm) t) (headPathV hm (layer v)) q).val := by
      rw [nbhdCount_pos_iff, nbhdCount_pos_iff]
      constructor
      · rintro ⟨w, ha, hw⟩; exact ⟨headPathV hm (layer w), hedge v w ha, by rw [← ih w, hw]⟩
      · rintro ⟨j, ha, hj⟩
        dsimp only [headPathV] at ha
        rcases ha with h1 | h1
        · obtain ⟨w, haw, hlw⟩ := hsucc v (by omega)
          exact ⟨w, haw, by
            rw [ih w]
            have hjeq : headPathV hm (layer w) = j := Fin.ext (by dsimp only [headPathV]; omega)
            rw [hjeq, hj]⟩
        · obtain ⟨u, hau, hlu⟩ := hpred v (by omega)
          exact ⟨u, hau, by
            rw [ih u]
            have hjeq : headPathV hm (layer u) = j := Fin.ext (by dsimp only [headPathV]; omega)
            rw [hjeq, hj]⟩
    have hlt1 := (nbhdCount (headMachine T) G (syncRun (headMachine T) G t) v q).isLt
    have hlt2 := (nbhdCount (headMachine T) (headPathGraph m hm)
      (syncRun (headMachine T) (headPathGraph m hm) t) (headPathV hm (layer v)) q).isLt
    change _ < 1 + 1 at hlt1 hlt2
    omega

/-! ### Weighted Counter Sum and Local Neighbourhood Lemmas -/

/-- Counter contribution `digit + b · carry` of a single state (`0` for non-`.tape`). -/
noncomputable def headContrib (T : TuringMachine.{uQ, uΓ}) : HeadState T → ℕ
  | .tape _ _ _ d c => d.val + headBase T * c.toNat
  | _ => 0

/-- `headContrib` on `.tape`. -/
theorem headContrib_tape (T : TuringMachine.{uQ, uΓ}) (n sym h d c) :
    headContrib T (.tape n sym h d c) = d.val + headBase T * c.toNat := by rfl

/-- `headContrib` on `.init`. -/
theorem headContrib_init (T : TuringMachine.{uQ, uΓ}) (n) :
    headContrib T (.init n) = 0 := by rfl

/-- `headContrib` on `.accept`. -/
theorem headContrib_accept (T : TuringMachine.{uQ, uΓ}) :
    headContrib T .accept = 0 := by rfl

/-- `headContrib` on `.reject`. -/
theorem headContrib_reject (T : TuringMachine.{uQ, uΓ}) :
    headContrib T .reject = 0 := by rfl

/-- Weighted counter sum `∑_{i < m} headContrib(C i) · b^i` on a length-`m` configuration. -/
noncomputable def headWeight (T : TuringMachine.{uQ, uΓ}) {m : ℕ}
    (C : Fin m → HeadState T) : ℕ :=
  ∑ i : Fin m, headContrib T (C i) * (headBase T) ^ i.val

/-- Unfolding lemma for `headWeight`. -/
theorem headWeight_eq (T : TuringMachine.{uQ, uΓ}) {m : ℕ} (C : Fin m → HeadState T) :
    headWeight T C = ∑ i : Fin m, headContrib T (C i) * (headBase T) ^ i.val := by rfl

private theorem sum_digits_lt_pow (b : ℕ) (hb : 1 ≤ b) (m : ℕ) (f : Fin m → ℕ)
    (hf : ∀ i : Fin m, f i < b) :
    ∑ i : Fin m, f i * b ^ i.val < b ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Nat.pow_succ]
    have h1 := ih (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc)
    have h3 : f (Fin.last k) * b ^ k ≤ (b - 1) * b ^ k :=
      Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hf (Fin.last k)))
    have h4 : (b - 1) * b ^ k + b ^ k = b ^ k * b := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * b ^ k + b ^ k = (b - 1 + 1) * b ^ k := by ring
        _ = b * b ^ k := by rw [this]
        _ = b ^ k * b := Nat.mul_comm _ _
    simp only [Fin.val_castSucc, Fin.val_last] at h3 ⊢; omega

/-- Whenever cell `m - 1` has `carry = false`, the weighted counter sum is `< 2 * b ^ m`. -/
theorem headWeight_lt_two_mul_pow (T : TuringMachine.{uQ, uΓ}) {m : ℕ} (hm : 1 ≤ m)
    (C : Fin m → HeadState T)
    (hlast : ∀ n s h d c, C ⟨m - 1, by omega⟩ = .tape n s h d c → c = false) :
    headWeight T C < 2 * (headBase T) ^ m := by
  set b := headBase T
  have hb6 : 6 ≤ b := headBase_ge_six T
  let dig (i : Fin m) : ℕ := match C i with | .tape _ _ _ d _ => d.val | _ => 0
  let car (i : Fin m) : ℕ := match C i with | .tape _ _ _ _ c => c.toNat | _ => 0
  have hsplit : headWeight T C =
      (∑ i : Fin m, dig i * b ^ i.val) + (∑ i : Fin m, b * car i * b ^ i.val) := by
    rw [headWeight, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases hi : C i with
    | init _ => simp [headContrib, dig, car, hi]
    | tape _ _ _ d c =>
      have hb_eq : headBase T = b := rfl
      simp [headContrib, dig, car, hi, Nat.add_mul, hb_eq]
    | accept => simp [headContrib, dig, car, hi]
    | reject => simp [headContrib, dig, car, hi]
  have hd_lt : ∑ i : Fin m, dig i * b ^ i.val < b ^ m := by
    refine sum_digits_lt_pow b (by omega) m dig fun i ↦ ?_
    dsimp only [dig]
    cases hi : C i with
    | init _ => dsimp only []; omega
    | tape _ _ _ d _ => exact d.isLt
    | accept => dsimp only []; omega
    | reject => dsimp only []; omega
  have hc_lt : ∑ i : Fin m, b * car i * b ^ i.val < b ^ m := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Fin.sum_univ_castSucc]
    have hcar_last : car (Fin.last k) = 0 := by
      dsimp only [car]
      cases hcl : C (Fin.last k) with
      | init _ | accept | reject => rfl
      | tape n s h d c =>
        have hfl : Fin.last k = ⟨k + 1 - 1, by omega⟩ := Fin.ext (by simp)
        rw [hfl] at hcl; rw [hlast n s h d c hcl]; rfl
    rw [hcar_last, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    have hsum : ∑ i : Fin k, b * car i.castSucc * b ^ i.castSucc.val =
        b * ∑ i : Fin k, car i.castSucc * b ^ i.val := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_castSucc, Nat.mul_assoc]
    rw [hsum, Nat.pow_succ, Nat.mul_comm (b ^ k) b]
    refine Nat.mul_lt_mul_of_pos_left ?_ (by omega)
    refine sum_digits_lt_pow b (by omega) k (fun i ↦ car i.castSucc) fun i ↦ ?_
    dsimp only [car]
    cases hi : C i.castSucc with
    | init _ => dsimp only []; omega
    | tape _ _ _ _ c => cases c <;> simp <;> omega
    | accept => dsimp only []; omega
    | reject => dsimp only []; omega
  omega

/-- If cell `m - 1` has `carry = true`, then `b ^ m ≤ headWeight T C`. -/
theorem headBase_pow_le_of_last_carry (T : TuringMachine.{uQ, uΓ}) {m : ℕ} (hm : 1 ≤ m)
    (C : Fin m → HeadState T) {n sym head d}
    (h : C ⟨m - 1, by omega⟩ = .tape n sym head d true) :
    (headBase T) ^ m ≤ headWeight T C := by
  have hsingle : headContrib T (C ⟨m - 1, by omega⟩) * (headBase T) ^ (m - 1) ≤ headWeight T C :=
    Finset.single_le_sum (f := fun i : Fin m ↦ headContrib T (C i) * (headBase T) ^ i.val)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m))
  rw [h, headContrib, Bool.toNat_true, Nat.mul_one] at hsingle
  have hpow : (headBase T) ^ m = headBase T * (headBase T) ^ (m - 1) := by
    have hm' : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm', Nat.pow_succ, Nat.mul_comm]
  have hle : headBase T * (headBase T) ^ (m - 1) ≤ (d.val + headBase T) * (headBase T) ^ (m - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- Telescoping shift identity for the carry vector when `carry (m - 1) = 0`. -/
theorem sum_carry_shift (b : ℕ) {m : ℕ} (hm : 1 ≤ m) (car : Fin m → ℕ)
    (hlast : car ⟨m - 1, by omega⟩ = 0) :
    ∑ i : Fin m, (if h : i.val = 0 then 1 else car ⟨i.val - 1, by omega⟩) * b ^ i.val =
      1 + ∑ i : Fin m, b * car i * b ^ i.val := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hcar_last : car (Fin.last k) = 0 := by
    have : Fin.last k = ⟨k + 1 - 1, by omega⟩ := Fin.ext (by simp)
    rwa [this]
  simp only [hcar_last, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Fin.val_zero, ↓reduceDIte,
    pow_zero, Nat.mul_one]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : (i.succ).val ≠ 0 := Nat.succ_ne_zero i.val
  simp only [hne, ↓reduceDIte]
  simp only [Fin.val_succ, Nat.add_sub_cancel, Fin.val_castSucc]
  have heq : (⟨i.val, by omega⟩ : Fin (k + 1)) = i.castSucc := Fin.ext rfl
  rw [heq, Nat.pow_succ]; ring

private theorem zmod3_sub_one_cast {n : ℕ} (hn : 0 < n) :
    ((n - 1 : ℕ) : ZMod 3) = (n : ZMod 3) - 1 := by
  have h1 : ((n - 1 : ℕ) : ZMod 3) + 1 = (n : ZMod 3) := by
    have := congrArg (Nat.cast : ℕ → ZMod 3) (show n - 1 + 1 = n by omega)
    simpa only [Nat.cast_add, Nat.cast_one] using this
  rw [← h1, add_sub_cancel_right]

/-- Underlying index of `headPathV hm i`. -/
theorem headPathV_val {m : ℕ} (hm : 1 ≤ m) (i : Fin m) : (headPathV hm i).val = i.val := by rfl

/-- Adjacency characterization on `headPathGraph m hm`. -/
theorem headPathGraph_adj_iff {m : ℕ} (hm : 1 ≤ m) (i j : Fin m) :
    (headPathGraph m hm).graph.Adj (headPathV hm i) (headPathV hm j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := by rfl

/-- Characterization of `headHasPrevTape` on `headPathGraph m hm`. -/
theorem headPath_hasPrev_iff (T : TuringMachine.{uQ, uΓ}) {m : ℕ} (hm : 1 ≤ m)
    (C : (headPathGraph m hm).V → HeadState T)
    (hnum : ∀ j : Fin m, ∀ n s h d c, C j = .tape n s h d c → n = (j.val : ZMod 3))
    (i : Fin m) :
    headHasPrevTape T (nbhdCount (headMachine T) (headPathGraph m hm) C i) (i.val : ZMod 3) ↔
      ∃ hi : 0 < i.val, ∃ s h d c,
        C ⟨i.val - 1, by omega⟩ = .tape (((i.val - 1 : ℕ) : ZMod 3)) s h d c := by
  rw [headHasPrevTape]; constructor
  · rintro ⟨s, h, d, c, hpos⟩
    obtain ⟨w, ha, hw⟩ := (nbhdCount_pos_iff _ _ _ _ _).mp hpos
    have hn := hnum w _ s h d c hw
    rcases ha with h1 | h1
    · exfalso
      have hc : (w.val : ZMod 3) = (i.val : ZMod 3) + 1 := by rw [← h1, Nat.cast_add, Nat.cast_one]
      exact zmod3_add_one_ne_sub_one (i.val : ZMod 3) (hc.symm.trans hn.symm)
    · have hi : 0 < i.val := by omega
      have hweq : w = ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp only []; omega)
      rw [hweq] at hw hn; exact ⟨hi, s, h, d, c, by rw [hw, hn]⟩
  · rintro ⟨hi, s, h, d, c, hw⟩
    refine ⟨s, h, d, c, (nbhdCount_pos_iff _ _ _ _ _).mpr
      ⟨⟨i.val - 1, by omega⟩, Or.inr (by dsimp only []; omega), ?_⟩⟩
    rwa [zmod3_sub_one_cast hi] at hw

/-- Characterization of `headHasNextTape` on `headPathGraph m hm`. -/
theorem headPath_hasNext_iff (T : TuringMachine.{uQ, uΓ}) {m : ℕ} (hm : 1 ≤ m)
    (C : (headPathGraph m hm).V → HeadState T)
    (hnum : ∀ j : Fin m, ∀ n s h d c, C j = .tape n s h d c → n = (j.val : ZMod 3))
    (i : Fin m) :
    headHasNextTape T (nbhdCount (headMachine T) (headPathGraph m hm) C i) (i.val : ZMod 3) ↔
      ∃ hi : i.val + 1 < m, ∃ s h d c,
        C ⟨i.val + 1, hi⟩ = .tape (((i.val + 1 : ℕ) : ZMod 3)) s h d c := by
  rw [headHasNextTape]; constructor
  · rintro ⟨s, h, d, c, hpos⟩
    obtain ⟨w, ha, hw⟩ := (nbhdCount_pos_iff _ _ _ _ _).mp hpos
    have hn := hnum w _ s h d c hw
    rcases ha with h1 | h1
    · have hi : i.val + 1 < m := by have := w.isLt; omega
      have hweq : w = ⟨i.val + 1, hi⟩ := Fin.ext h1.symm
      rw [hweq] at hw hn; exact ⟨hi, s, h, d, c, by rw [hw, hn]⟩
    · exfalso
      have hc : (i.val : ZMod 3) = (w.val : ZMod 3) + 1 := by rw [← h1, Nat.cast_add, Nat.cast_one]
      have hwsub : (w.val : ZMod 3) = (i.val : ZMod 3) - 1 := by rw [hc, add_sub_cancel_right]
      exact zmod3_add_one_ne_sub_one (i.val : ZMod 3) (hn.trans hwsub)
  · rintro ⟨hi, s, h, d, c, hw⟩
    refine ⟨s, h, d, c, (nbhdCount_pos_iff _ _ _ _ _).mpr ⟨⟨i.val + 1, hi⟩, Or.inl rfl, ?_⟩⟩
    have hc : ((i.val + 1 : ℕ) : ZMod 3) = (i.val : ZMod 3) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
    rwa [hc] at hw

/-- Characterization of `headPrevCarry` on `headPathGraph m hm`. -/
theorem headPath_prevCarry_iff (T : TuringMachine.{uQ, uΓ}) {m : ℕ} (hm : 1 ≤ m)
    (C : (headPathGraph m hm).V → HeadState T)
    (hnum : ∀ j : Fin m, ∀ n s h d c, C j = .tape n s h d c → n = (j.val : ZMod 3))
    (i : Fin m) :
    headPrevCarry T (nbhdCount (headMachine T) (headPathGraph m hm) C i) (i.val : ZMod 3) ↔
      ∃ hi : 0 < i.val, ∃ s h d,
        C ⟨i.val - 1, by omega⟩ = .tape (((i.val - 1 : ℕ) : ZMod 3)) s h d true := by
  rw [headPrevCarry]; constructor
  · rintro ⟨s, h, d, hpos⟩
    obtain ⟨w, ha, hw⟩ := (nbhdCount_pos_iff _ _ _ _ _).mp hpos
    have hn := hnum w _ s h d true hw
    rcases ha with h1 | h1
    · exfalso
      have hc : (w.val : ZMod 3) = (i.val : ZMod 3) + 1 := by rw [← h1, Nat.cast_add, Nat.cast_one]
      exact zmod3_add_one_ne_sub_one (i.val : ZMod 3) (hc.symm.trans hn.symm)
    · have hi : 0 < i.val := by omega
      have hweq : w = ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp only []; omega)
      rw [hweq] at hw hn; exact ⟨hi, s, h, d, by rw [hw, hn]⟩
  · rintro ⟨hi, s, h, d, hw⟩
    refine ⟨s, h, d, (nbhdCount_pos_iff _ _ _ _ _).mpr
      ⟨⟨i.val - 1, by omega⟩, Or.inr (by dsimp only []; omega), ?_⟩⟩
    rwa [zmod3_sub_one_cast hi] at hw

/-- Characterization of `headIncomingLeft` on `headPathGraph m hm`. -/
theorem headPath_incomingLeft_iff (T : TuringMachine.{uQ, uΓ}) {m : ℕ} (hm : 1 ≤ m)
    (C : (headPathGraph m hm).V → HeadState T)
    (hnum : ∀ j : Fin m, ∀ n s h d c, C j = .tape n s h d c → n = (j.val : ZMod 3))
    (i : Fin m) (q' : T.Q) :
    headIncomingLeft T (nbhdCount (headMachine T) (headPathGraph m hm) C i) (i.val : ZMod 3) q' ↔
      ∃ hi : 0 < i.val, ∃ s q d c γ',
        C ⟨i.val - 1, by omega⟩ = .tape (((i.val - 1 : ℕ) : ZMod 3)) s (some q) d c ∧
        T.delta q s = some (q', γ', .right) := by
  rw [headIncomingLeft]; constructor
  · rintro ⟨s, q, d, c, γ', hpos, hdel⟩
    obtain ⟨w, ha, hw⟩ := (nbhdCount_pos_iff _ _ _ _ _).mp hpos
    have hn := hnum w _ s (some q) d c hw
    rcases ha with h1 | h1
    · exfalso
      have hc : (w.val : ZMod 3) = (i.val : ZMod 3) + 1 := by rw [← h1, Nat.cast_add, Nat.cast_one]
      exact zmod3_add_one_ne_sub_one (i.val : ZMod 3) (hc.symm.trans hn.symm)
    · have hi : 0 < i.val := by omega
      have hweq : w = ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp only []; omega)
      rw [hweq] at hw hn; exact ⟨hi, s, q, d, c, γ', by rw [hw, hn], hdel⟩
  · rintro ⟨hi, s, q, d, c, γ', hw, hdel⟩
    refine ⟨s, q, d, c, γ', (nbhdCount_pos_iff _ _ _ _ _).mpr
      ⟨⟨i.val - 1, by omega⟩, Or.inr (by dsimp only []; omega), ?_⟩, hdel⟩
    rwa [zmod3_sub_one_cast hi] at hw

/-- Characterization of `headIncomingRight` on `headPathGraph m hm`. -/
theorem headPath_incomingRight_iff (T : TuringMachine.{uQ, uΓ}) {m : ℕ} (hm : 1 ≤ m)
    (C : (headPathGraph m hm).V → HeadState T)
    (hnum : ∀ j : Fin m, ∀ n s h d c, C j = .tape n s h d c → n = (j.val : ZMod 3))
    (i : Fin m) (q' : T.Q) :
    headIncomingRight T (nbhdCount (headMachine T) (headPathGraph m hm) C i) (i.val : ZMod 3) q' ↔
      ∃ hi : i.val + 1 < m, ∃ s q d c γ',
        C ⟨i.val + 1, hi⟩ = .tape (((i.val + 1 : ℕ) : ZMod 3)) s (some q) d c ∧
        T.delta q s = some (q', γ', .left) := by
  rw [headIncomingRight]; constructor
  · rintro ⟨s, q, d, c, γ', hpos, hdel⟩
    obtain ⟨w, ha, hw⟩ := (nbhdCount_pos_iff _ _ _ _ _).mp hpos
    have hn := hnum w _ s (some q) d c hw
    rcases ha with h1 | h1
    · have hi : i.val + 1 < m := by have := w.isLt; omega
      have hweq : w = ⟨i.val + 1, hi⟩ := Fin.ext h1.symm
      rw [hweq] at hw hn; exact ⟨hi, s, q, d, c, γ', by rw [hw, hn], hdel⟩
    · exfalso
      have hc : (i.val : ZMod 3) = (w.val : ZMod 3) + 1 := by rw [← h1, Nat.cast_add, Nat.cast_one]
      have hwsub : (w.val : ZMod 3) = (i.val : ZMod 3) - 1 := by rw [hc, add_sub_cancel_right]
      exact zmod3_add_one_ne_sub_one (i.val : ZMod 3) (hn.trans hwsub)
  · rintro ⟨hi, s, q, d, c, γ', hw, hdel⟩
    refine ⟨s, q, d, c, γ', (nbhdCount_pos_iff _ _ _ _ _).mpr ⟨⟨i.val + 1, hi⟩, Or.inl rfl, ?_⟩,
      hdel⟩
    have hc : ((i.val + 1 : ℕ) : ZMod 3) = (i.val : ZMod 3) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
    rwa [hc] at hw

/-- Step `0 → 1` on `headPathGraph m hm`: initializes the blank tape, head `T.q0` at cell `0`,
and counter weight `0`. -/
theorem headPath_step1 (T : TuringMachine.{uQ, uΓ}) {m : ℕ} (hm : 1 ≤ m) (i : Fin m) :
    syncRun (headMachine T) (headPathGraph m hm) 1 (headPathV hm i) =
      .tape (i.val : ZMod 3) T.blank (if i.val = 0 then some T.q0 else none)
        ⟨0, by have := headBase_ge_six T; omega⟩ false := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, syncRun_succ, syncRun_zero, headMachine_init,
    headMachine_delta_init]
  change (if (i.val : ZMod 3) = 0 ∧ ¬ 0 < (nbhdCount (headMachine T) (headPathGraph m hm)
      (syncRun (headMachine T) (headPathGraph m hm) 0) (headPathV hm i) (.init 2)).val
      then _ else _) = _
  by_cases hi0 : i.val = 0
  · have hno2 : ¬ 0 < (nbhdCount (headMachine T) (headPathGraph m hm)
        (syncRun (headMachine T) (headPathGraph m hm) 0) (headPathV hm i) (.init 2)).val := by
      intro h; obtain ⟨w, ha, hw⟩ := (nbhdCount_pos_iff _ _ _ _ _).mp h
      rw [syncRun_zero, headMachine_init] at hw
      dsimp only [headPathV] at ha
      have hw1 : w.val = 1 := by rcases ha with h1 | h1 <;> omega
      have hnum : (w.val : ZMod 3) = 2 := HeadState.init.inj hw
      rw [hw1] at hnum; exact absurd hnum (by decide)
    simp only [hi0, Nat.cast_zero, hno2, not_false_eq_true, and_self, ↓reduceIte]
  · have hnot : ¬ ((i.val : ZMod 3) = 0 ∧ ¬ 0 < (nbhdCount (headMachine T) (headPathGraph m hm)
        (syncRun (headMachine T) (headPathGraph m hm) 0) (headPathV hm i) (.init 2)).val) := by
      rintro ⟨h0, hno2⟩; apply hno2
      refine (nbhdCount_pos_iff _ _ _ _ _).mpr ⟨headPathV hm ⟨i.val - 1, by omega⟩,
        Or.inr (by dsimp only [headPathV]; omega), ?_⟩
      rw [syncRun_zero, headMachine_init]
      change HeadState.init ((i.val - 1 : ℕ) : ZMod 3) = .init 2
      congr 1
      have h1 : ((i.val - 1 : ℕ) : ZMod 3) + 1 = 0 := by
        have := congrArg (Nat.cast : ℕ → ZMod 3) (show i.val - 1 + 1 = i.val by omega)
        simpa only [Nat.cast_add, Nat.cast_one, h0] using this
      have := congrArg (fun x : ZMod 3 ↦ x - 1) h1
      rw [add_sub_cancel_right] at this; exact this.trans (by decide)
    simp only [hnot, hi0, ↓reduceIte]; rfl

/-- Shared single-cell TM + counter step on any prefix `< B` of `headPathGraph m hm` whose cells
faithfully hold `c` (with `T.step c = some c'` and `c.head < B`). -/
theorem headPath_tm_cell_step (T : TuringMachine.{uQ, uΓ}) {m B : ℕ} (hm : 1 ≤ m) (hBm : B ≤ m)
    (C : (headPathGraph m hm).V → HeadState T) (c c' : TMCfg T)
    (hstep : T.step c = some c') (hcB : c.head < B)
    (hnum : ∀ j : Fin m, ∀ nu s h d car, C j = .tape nu s h d car → nu = (j.val : ZMod 3))
    (dig : Fin m → Fin (headBase T)) (car : Fin m → Bool)
    (hprefix : ∀ j : Fin m, j.val < B →
      C j = .tape (j.val : ZMod 3) (c.tape j.val)
        (if j.val = c.head then some c.state else none) (dig j) (car j))
    (i : Fin m) (hiB : i.val < B)
    (hna : ¬ 0 < (nbhdCount (headMachine T) (headPathGraph m hm) C i .accept).val)
    (hnr : ¬ 0 < (nbhdCount (headMachine T) (headPathGraph m hm) C i .reject).val)
    (hright_ok : i.val + 1 < B ∨ (B = m ∧ i.val = m - 1 ∧ c'.head < m ∧ car i = false)) :
    (headMachine T).delta (C i) (nbhdCount (headMachine T) (headPathGraph m hm) C i) =
      let inc : Bool := if _h : i.val = 0 then true else car ⟨i.val - 1, by omega⟩
      let dc := headTickDigit T (dig i) inc
      .tape (i.val : ZMod 3) (c'.tape i.val)
        (if i.val = c'.head then some c'.state else none) dc.1 dc.2 := by
  classical
  rw [TuringMachine.step_eq] at hstep
  cases hdel : T.delta c.state (c.tape c.head) with
  | none => rw [hdel] at hstep; cases hstep
  | some res =>
    rcases res with ⟨q', γ', dir⟩
    rw [hdel, Option.some.injEq] at hstep
    rw [hprefix i hiB, headMachine_delta_tape]
    have hprev_iff : headHasPrevTape T (nbhdCount (headMachine T) (headPathGraph m hm) C i)
        (i.val : ZMod 3) ↔ 0 < i.val := by
      rw [headPath_hasPrev_iff T hm C hnum i]
      exact ⟨fun ⟨hi, _⟩ ↦ hi, fun hi ↦
        ⟨hi, _, _, _, _, hprefix ⟨i.val - 1, by omega⟩ (by dsimp only []; omega)⟩⟩
    have hnext_t : i.val + 1 < B →
        headHasNextTape T (nbhdCount (headMachine T) (headPathGraph m hm) C i)
          (i.val : ZMod 3) := by
      intro hilt; rw [headPath_hasNext_iff T hm C hnum i]
      exact ⟨by omega, _, _, _, _, hprefix ⟨i.val + 1, by omega⟩ hilt⟩
    have hnot_ov : ¬ (car i = true ∧ ¬ headHasNextTape T
        (nbhdCount (headMachine T) (headPathGraph m hm) C i) (i.val : ZMod 3)) := by
      rintro ⟨hc, hnn⟩
      rcases hright_ok with h1 | ⟨_, _, _, hcf⟩
      · exact hnn (hnext_t h1)
      · rw [hcf] at hc; cases hc
    have hinc_eq :
        decide (¬ headHasPrevTape T (nbhdCount (headMachine T) (headPathGraph m hm) C i)
          (i.val : ZMod 3) ∨
          headPrevCarry T (nbhdCount (headMachine T) (headPathGraph m hm) C i) (i.val : ZMod 3)) =
        (if h : i.val = 0 then true else car ⟨i.val - 1, by omega⟩) := by
      have hpcar : headPrevCarry T (nbhdCount (headMachine T) (headPathGraph m hm) C i)
          (i.val : ZMod 3) ↔ ∃ hi : 0 < i.val, car ⟨i.val - 1, by omega⟩ = true := by
        rw [headPath_prevCarry_iff T hm C hnum i]; constructor
        · rintro ⟨hi, s, h, d, hw⟩
          rw [hprefix ⟨i.val - 1, by omega⟩ (by dsimp only []; omega)] at hw
          exact ⟨hi, (HeadState.tape.inj hw).2.2.2.2⟩
        · rintro ⟨hi, hc⟩
          exact ⟨hi, _, _, _, by rw [hprefix ⟨i.val - 1, by omega⟩ (by dsimp only []; omega), hc]⟩
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceDIte]
        rw [decide_eq_true_iff]; exact Or.inl (by rw [← hi0, hprev_iff, hi0]; omega)
      · have hipos : 0 < i.val := by omega
        simp only [hi0, ↓reduceDIte]
        cases hc : car ⟨i.val - 1, by omega⟩ with
        | true =>
          rw [decide_eq_true_iff]; exact Or.inr (hpcar.mpr ⟨hipos, hc⟩)
        | false =>
          rw [decide_eq_false_iff_not]
          rintro (hnp | hpc)
          · exact hnp (hprev_iff.mpr hipos)
          · obtain ⟨_, hct⟩ := hpcar.mp hpc; rw [hc] at hct; cases hct
    simp only [hna, hnr, hnot_ov, hinc_eq, ↓reduceIte]
    by_cases hih : i.val = c.head
    · simp only [hih, ↓reduceIte, hdel]
      cases dir with
      | right =>
        have hnn : ¬ ¬ headHasNextTape T (nbhdCount (headMachine T) (headPathGraph m hm) C i)
            (c.head : ZMod 3) := by
          rw [not_not, ← hih]
          rcases hright_ok with h1 | ⟨_, hi_last, hhd', _⟩
          · exact hnext_t h1
          · rw [← hstep] at hhd'; dsimp only [] at hhd'; omega
        simp only [hnn, ↓reduceIte]; rw [← hstep]
        simp only [Function.update_self, show c.head ≠ c.head + 1 by omega, ↓reduceIte]
      | left =>
        by_cases h0 : c.head = 0
        · have hnp : ¬ headHasPrevTape T (nbhdCount (headMachine T) (headPathGraph m hm) C i)
              (c.head : ZMod 3) := by rw [← hih, hprev_iff, hih, h0]; omega
          simp only [eq_true hnp, ↓reduceIte]; rw [← hstep]
          simp only [h0, Function.update_self, Nat.zero_sub, ↓reduceIte]
        · have hnp : ¬ ¬ headHasPrevTape T (nbhdCount (headMachine T) (headPathGraph m hm) C i)
              (c.head : ZMod 3) := by rw [← hih, hprev_iff, not_not, hih]; omega
          simp only [hnp, ↓reduceIte]; rw [← hstep]
          simp only [Function.update_self, show c.head ≠ c.head - 1 by omega, ↓reduceIte]
    · simp only [hih, ↓reduceIte]
      have hsym : c'.tape i.val = c.tape i.val := by
        rw [← hstep]; exact Function.update_of_ne hih _ _
      have hincL : ∀ q0, headIncomingLeft T (nbhdCount (headMachine T) (headPathGraph m hm) C i)
          (i.val : ZMod 3) q0 ↔ 0 < i.val ∧ i.val - 1 = c.head ∧ dir = .right ∧ q0 = q' := by
        intro q0; rw [headPath_incomingLeft_iff T hm C hnum i q0]; constructor
        · rintro ⟨hip, s, q, d, car0, γ0, hw, hd0⟩
          rw [hprefix ⟨i.val - 1, by omega⟩ (by dsimp only []; omega)] at hw
          obtain ⟨_, hs, hq, _, _⟩ := HeadState.tape.inj hw
          by_cases he : i.val - 1 = c.head
          · simp only [he, ↓reduceIte, Option.some.injEq] at hq
            subst hs; subst hq; dsimp only [] at hd0; rw [he, hdel] at hd0
            have := Option.some.inj hd0
            exact ⟨hip, he, (Prod.ext_iff.mp (Prod.ext_iff.mp this).2).2,
              (Prod.ext_iff.mp this).1.symm⟩
          · simp only [he, ↓reduceIte] at hq; cases hq
        · rintro ⟨hip, he, rfl, rfl⟩
          refine ⟨hip, c.tape (i.val - 1), c.state, dig ⟨i.val - 1, by omega⟩,
            car ⟨i.val - 1, by omega⟩, γ', ?_, by rw [he]; exact hdel⟩
          simpa only [he, ↓reduceIte] using hprefix ⟨i.val - 1, by omega⟩ (by dsimp only []; omega)
      have hincR : ∀ q0, headIncomingRight T (nbhdCount (headMachine T) (headPathGraph m hm) C i)
          (i.val : ZMod 3) q0 ↔ i.val + 1 < B ∧ i.val + 1 = c.head ∧ dir = .left ∧ q0 = q' := by
        intro q0; rw [headPath_incomingRight_iff T hm C hnum i q0]; constructor
        · rintro ⟨hin, s, q, d, car0, γ0, hw, hd0⟩
          have hi1B : i.val + 1 < B := by
            rcases hright_ok with h1 | ⟨_, hi_last, _, _⟩
            · exact h1
            · omega
          rw [hprefix ⟨i.val + 1, hin⟩ hi1B] at hw
          obtain ⟨_, hs, hq, _, _⟩ := HeadState.tape.inj hw
          by_cases he : i.val + 1 = c.head
          · simp only [he, ↓reduceIte, Option.some.injEq] at hq
            subst hs; subst hq; dsimp only [] at hd0; rw [he, hdel] at hd0
            have := Option.some.inj hd0
            exact ⟨hi1B, he, (Prod.ext_iff.mp (Prod.ext_iff.mp this).2).2,
              (Prod.ext_iff.mp this).1.symm⟩
          · simp only [he, ↓reduceIte] at hq; cases hq
        · rintro ⟨hi1B, he, rfl, rfl⟩
          refine ⟨by omega, c.tape (i.val + 1), c.state, dig ⟨i.val + 1, by omega⟩,
            car ⟨i.val + 1, by omega⟩, γ', ?_, by rw [he]; exact hdel⟩
          simpa only [he, ↓reduceIte] using hprefix ⟨i.val + 1, by omega⟩ hi1B
      by_cases hL : ∃ q0, headIncomingLeft T (nbhdCount (headMachine T) (headPathGraph m hm) C i)
          (i.val : ZMod 3) q0
      · simp only [hL, ↓reduceDIte]
        obtain ⟨hip, he, hdir, hq0⟩ := (hincL hL.choose).mp hL.choose_spec
        rw [hsym, hq0, ← hstep]
        simp only [hdir, show i.val = c.head + 1 by omega, ↓reduceIte]
      · by_cases hR : ∃ q0, headIncomingRight T (nbhdCount (headMachine T) (headPathGraph m hm) C i)
            (i.val : ZMod 3) q0
        · simp only [hL, hR, ↓reduceDIte]
          obtain ⟨hi1B, he, hdir, hq0⟩ := (hincR hR.choose).mp hR.choose_spec
          rw [hsym, hq0, ← hstep]
          simp only [hdir, show i.val = c.head - 1 by omega, ↓reduceIte]
        · simp only [hL, hR, ↓reduceDIte]
          have hne' : i.val ≠ c'.head := by
            rw [← hstep]; cases dir with
            | right =>
              intro heq; dsimp only [] at heq; apply hL
              refine ⟨q', (hincL q').mpr ⟨by omega, by omega, rfl, rfl⟩⟩
            | left =>
              intro heq; dsimp only [] at heq; apply hR
              refine ⟨q', (hincR q').mpr ⟨by omega, by omega, rfl, rfl⟩⟩
          rw [hsym]; simp only [hne', ↓reduceIte]

end

end Papers.arxiv_2504_07339
