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

public import Papers.arxiv_2504_07339.HeadSim
public import Papers.arxiv_2504_07339.EncodedSync
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic

/-!
# Deterministic Minimum-Index Head Simulator (`detHeadMachine`)

This module constructs `detHeadMachine T eQ`, a deterministic variant of `headMachine T` that
selects the minimum-index incoming TM state along an explicit state bijection `eQ : T.Q ≃ Fin nQ`,
proves that it tracks `headMachine T.toFin` in lockstep on every `IsNQLG` graph, and packages it
into the restricted head-simulation automata `detHeadAutNQLG`, `detHeadAutNLG`, and
`detHeadAutSFNLG` backed by `detHeadMachine`, `DistributedMachine.raiseBeta2`, and
`DistributedMachine.liftSF`.

## Main definitions

* `detFindMin`: minimum-index selector along `eQ : Q ≃ Fin nQ`.
* `detHeadDelta`, `detHeadMachine`: deterministic `da$f` TM head simulator.
* `detHeadAutNQLG`, `detHeadAutNLG`, `detHeadAutSFNLG`: restricted head-simulation automata.

## Main results

* `detHeadMachine_matchesClass`: `detHeadMachine T eQ` belongs to `da$f`.
* `detHeadAutNQLG_spec`, `detHeadAutNLG_spec`, `detHeadAutSFNLG_spec`: class membership and exact
  language agreement with `headAutNQLG`, `headAutNLG`, and `headAutSFNLG`.
-/

namespace Papers.arxiv_2504_07339

public section

universe u

/-! ### Minimum-Index Selector and `detHeadMachine` -/

/-- Minimum `q : Q` (with respect to `(eQ q).val`) satisfying `P q`, if one exists. -/
noncomputable def detFindMin {Q : Type} {nQ : ℕ} (eQ : Q ≃ Fin nQ) (P : Q → Prop) : Option Q :=
  let _ : ∀ j (hj : j < nQ), Decidable (P (eQ.symm ⟨j, hj⟩)) := fun _ _ ↦ Classical.propDecidable _
  let _ := Classical.propDecidable (∃ j, ∃ hj : j < nQ, P (eQ.symm ⟨j, hj⟩))
  if h : ∃ j, ∃ hj : j < nQ, P (eQ.symm ⟨j, hj⟩) then
    some (eQ.symm ⟨Nat.find h, (Nat.find_spec h).1⟩)
  else none

/-- `detFindMin eQ P = none` iff no element satisfies `P`. -/
theorem detFindMin_eq_none_iff {Q : Type} {nQ : ℕ} (eQ : Q ≃ Fin nQ) (P : Q → Prop) :
    detFindMin eQ P = none ↔ ∀ q, ¬ P q := by
  classical
  dsimp only [detFindMin]
  split_ifs with h
  · constructor
    · intro hc; cases hc
    · intro hall; rcases h with ⟨j, hj, hp⟩; exact (hall _ hp).elim
  · constructor
    · intro _ q hq; exact h ⟨(eQ q).val, (eQ q).isLt,
      by simpa only [Fin.eta, Equiv.symm_apply_apply] using hq⟩
    · intro _; rfl

/-- `detFindMin eQ P = some q` iff `q` is the minimum-index element satisfying `P`. -/
theorem detFindMin_eq_some_iff {Q : Type} {nQ : ℕ} (eQ : Q ≃ Fin nQ) (P : Q → Prop) (q : Q) :
    detFindMin eQ P = some q ↔ P q ∧ ∀ q', (eQ q').val < (eQ q).val → ¬ P q' := by
  classical
  dsimp only [detFindMin]
  split_ifs with h
  · rw [Option.some.injEq]
    constructor
    · rintro rfl
      refine ⟨(Nat.find_spec h).2, fun q' hlt hq' ↦ ?_⟩
      rw [Equiv.apply_symm_apply] at hlt
      exact Nat.find_min h hlt ⟨(eQ q').isLt,
        by simpa only [Fin.eta, Equiv.symm_apply_apply] using hq'⟩
    · rintro ⟨hq, hmin⟩
      apply eQ.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext; dsimp only []
      have hle : Nat.find h ≤ (eQ q).val :=
        Nat.find_min' h ⟨(eQ q).isLt, by simpa only [Fin.eta, Equiv.symm_apply_apply] using hq⟩
      by_contra hne
      have hlt : Nat.find h < (eQ q).val := lt_of_le_of_ne hle hne
      exact hmin (eQ.symm ⟨Nat.find h, (Nat.find_spec h).1⟩)
        (by rw [Equiv.apply_symm_apply]; exact hlt) (Nat.find_spec h).2
  · constructor
    · intro hc; cases hc
    · rintro ⟨hq, _⟩
      exact (h ⟨(eQ q).val, (eQ q).isLt,
        by simpa only [Fin.eta, Equiv.symm_apply_apply] using hq⟩).elim

/-- Deterministic transition function of `detHeadMachine T eQ`. -/
noncomputable def detHeadDelta (T : TuringMachine.{0, 0}) {nQ : ℕ} (eQ : T.Q ≃ Fin nQ)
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
        match detFindMin eQ (headIncomingLeft T N n) with
        | some q' => .tape n sym (some q') dc.1 dc.2
        | none =>
          match detFindMin eQ (headIncomingRight T N n) with
          | some q' => .tape n sym (some q') dc.1 dc.2
          | none => .tape n sym none dc.1 dc.2

/-- `detHeadDelta` fixes `HeadState.accept`. -/
theorem detHeadDelta_accept (T : TuringMachine.{0, 0}) {nQ : ℕ} (eQ : T.Q ≃ Fin nQ)
    (N : HeadState T → Fin 2) : detHeadDelta T eQ .accept N = .accept := by rfl

/-- `detHeadDelta` fixes `HeadState.reject`. -/
theorem detHeadDelta_reject (T : TuringMachine.{0, 0}) {nQ : ℕ} (eQ : T.Q ≃ Fin nQ)
    (N : HeadState T → Fin 2) : detHeadDelta T eQ .reject N = .reject := by rfl

/-- Unfolding lemma for `detHeadDelta` on `HeadState.init n`. -/
theorem detHeadDelta_init (T : TuringMachine.{0, 0}) {nQ : ℕ} (eQ : T.Q ≃ Fin nQ)
    (n : ZMod 3) (N : HeadState T → Fin 2) :
    detHeadDelta T eQ (.init n) N =
      if n = 0 ∧ ¬ 0 < (N (.init 2)).val then
        .tape 0 T.blank (some T.q0) ⟨0, by have := headBase_ge_six T; omega⟩ false
      else
        .tape n T.blank none ⟨0, by have := headBase_ge_six T; omega⟩ false := by
  rfl

/-- Unfolding lemma for `detHeadDelta` on `HeadState.tape n sym head digit carry`. -/
theorem detHeadDelta_tape (T : TuringMachine.{0, 0}) {nQ : ℕ} (eQ : T.Q ≃ Fin nQ)
    (n : ZMod 3) (sym : T.Γ) (head : Option T.Q) (digit : Fin (headBase T)) (carry : Bool)
    (N : HeadState T → Fin 2) :
    detHeadDelta T eQ (.tape n sym head digit carry) N =
      let _ := Classical.propDecidable (headHasPrevTape T N n)
      let _ := Classical.propDecidable (headHasNextTape T N n)
      let _ := Classical.propDecidable (headPrevCarry T N n)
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
          match detFindMin eQ (headIncomingLeft T N n) with
          | some q' => .tape n sym (some q') dc.1 dc.2
          | none =>
            match detFindMin eQ (headIncomingRight T N n) with
            | some q' => .tape n sym (some q') dc.1 dc.2
            | none => .tape n sym none dc.1 dc.2 := by
  rfl

/-- Deterministic `da$f` Turing machine head simulator using minimum-index incoming selection. -/
noncomputable def detHeadMachine (T : TuringMachine.{0, 0}) {nQ : ℕ} (eQ : T.Q ≃ Fin nQ) :
    DistributedMachine (ZMod 3) (HeadState T) where
  beta := 1
  beta_pos := by omega
  finiteQ := headState_finite T
  init l := .init l
  delta := detHeadDelta T eQ
  accept := {.accept}
  reject := {.reject}
  disjoint_accept_reject := by rw [Set.disjoint_left]; rintro q rfl h; cases h

/-- Counting bound of `detHeadMachine T eQ` is `1`. -/
theorem detHeadMachine_beta (T : TuringMachine.{0, 0}) {nQ : ℕ} (eQ : T.Q ≃ Fin nQ) :
    (detHeadMachine T eQ).beta = 1 := by rfl

/-- Initial state map of `detHeadMachine T eQ`. -/
theorem detHeadMachine_init (T : TuringMachine.{0, 0}) {nQ : ℕ} (eQ : T.Q ≃ Fin nQ) (l : ZMod 3) :
    (detHeadMachine T eQ).init l = .init l := by rfl

/-- Transition function of `detHeadMachine T eQ`. -/
theorem detHeadMachine_delta (T : TuringMachine.{0, 0}) {nQ : ℕ} (eQ : T.Q ≃ Fin nQ)
    (q : HeadState T) (N : HeadState T → Fin ((detHeadMachine T eQ).beta + 1))
    (N' : HeadState T → Fin 2) (hN : ∀ s, (N s).val = (N' s).val) :
    (detHeadMachine T eQ).delta q N = detHeadDelta T eQ q N' := by
  change detHeadDelta T eQ q N = detHeadDelta T eQ q N'
  congr 1; funext s; exact Fin.ext (hN s)

/-- Accepting set membership for `detHeadMachine T eQ`. -/
theorem detHeadMachine_mem_accept_iff (T : TuringMachine.{0, 0}) {nQ : ℕ} (eQ : T.Q ≃ Fin nQ)
    (q : HeadState T) : q ∈ (detHeadMachine T eQ).accept ↔ q = .accept := by rfl

/-- Rejecting set membership for `detHeadMachine T eQ`. -/
theorem detHeadMachine_mem_reject_iff (T : TuringMachine.{0, 0}) {nQ : ℕ} (eQ : T.Q ≃ Fin nQ)
    (q : HeadState T) : q ∈ (detHeadMachine T eQ).reject ↔ q = .reject := by rfl

/-- `detHeadMachine T eQ` uses existential detection (`β = 1`) and halting acceptance (`a`). -/
theorem detHeadMachine_matchesClass (T : TuringMachine.{0, 0}) {nQ : ℕ} (eQ : T.Q ≃ Fin nQ) :
    MachineMatchesClass (detHeadMachine T eQ) .exist .halt := by
  rw [machineMatchesClass_iff, machineMatchesDet_exist_iff, machineMatchesAcc_halt_iff]
  refine ⟨rfl, ?_⟩
  rintro q (rfl | rfl) N <;> rfl

/-! ### Exact Lockstep Tracking with `headMachine T.toFin` on `IsNQLG` -/

private theorem headBase_toFin (T : TuringMachine.{0, 0}) : headBase T.toFin = headBase T := by
  rw [headBase_eq, headBase_eq]
  change (Nat.card (Fin (Nat.card T.Q)) + 2) * (Nat.card (Fin (Nat.card T.Γ)) + 1) = _
  rw [Nat.card_fin, Nat.card_fin]

private noncomputable def equivToFinQ (T : TuringMachine.{0, 0}) : T.Q ≃ T.toFin.Q := T.equivFinQ

private noncomputable def equivToFinΓ (T : TuringMachine.{0, 0}) : T.Γ ≃ T.toFin.Γ := T.equivFinΓ

private theorem toFin_delta_eq (T : TuringMachine.{0, 0}) (q : T.toFin.Q) (s : T.toFin.Γ) :
    T.toFin.delta q s =
      (T.delta ((equivToFinQ T).symm q) ((equivToFinΓ T).symm s)).map
        fun ⟨q', γ', d⟩ ↦ (equivToFinQ T q', equivToFinΓ T γ', d) := rfl

private noncomputable def headStateEquivToFin (T : TuringMachine.{0, 0}) :
    HeadState T ≃ HeadState T.toFin where
  toFun
    | .init n => .init n
    | .tape n s h d c =>
      .tape n (equivToFinΓ T s) (h.map (equivToFinQ T))
        ⟨d.val, Nat.lt_of_lt_of_eq d.isLt (headBase_toFin T).symm⟩ c
    | .accept => .accept
    | .reject => .reject
  invFun
    | .init n => .init n
    | .tape n s h d c =>
      .tape n ((equivToFinΓ T).symm s) (h.map (equivToFinQ T).symm)
        ⟨d.val, Nat.lt_of_lt_of_eq d.isLt (headBase_toFin T)⟩ c
    | .accept => .accept
    | .reject => .reject
  left_inv q := by
    cases q with
    | init _ | accept | reject => rfl
    | tape n s h d c =>
      dsimp only []
      congr 1
      · exact (equivToFinΓ T).symm_apply_apply s
      · cases h with
        | none => rfl
        | some x => exact congrArg some ((equivToFinQ T).symm_apply_apply x)
  right_inv q := by
    cases q with
    | init _ | accept | reject => rfl
    | tape n s h d c =>
      dsimp only []
      congr 1
      · exact (equivToFinΓ T).apply_symm_apply s
      · cases h with
        | none => rfl
        | some x => exact congrArg some ((equivToFinQ T).apply_symm_apply x)

private theorem headMachine_delta_tape_not_init (T : TuringMachine.{0, 0})
    (n : ZMod 3) (s : T.Γ) (h : Option T.Q) (d : Fin (headBase T)) (c : Bool) (N) (n' : ZMod 3) :
    (headMachine T).delta (.tape n s h d c) N ≠ .init n' := by
  rw [headMachine_delta_tape]
  by_cases ha : 0 < (N .accept).val
  · simp only [ha, ↓reduceIte]; intro hc; cases hc
  · simp only [ha, ↓reduceIte]
    by_cases hr : 0 < (N .reject).val
    · simp only [hr, ↓reduceIte]; intro hc; cases hc
    · simp only [hr, ↓reduceIte]
      by_cases hov : c = true ∧ ¬ headHasNextTape T N n
      · simp only [hov]; intro hc; cases hc
      · simp only [hov, ↓reduceIte]
        cases h with
        | none =>
          dsimp only []
          by_cases hL : ∃ q', headIncomingLeft T N n q'
          · simp only [hL, ↓reduceDIte]; intro hc; cases hc
          · simp only [hL, ↓reduceDIte]
            by_cases hR : ∃ q', headIncomingRight T N n q' <;>
              simp only [hR, ↓reduceDIte] <;> intro hc <;> cases hc
        | some st =>
          dsimp only []
          cases hdel : T.delta st s with
          | none => intro hc; cases hc
          | some res =>
            rcases res with ⟨_, _, dir⟩
            cases dir with
            | left =>
              by_cases hnp : ¬ headHasPrevTape T N n <;>
                simp only [hnp, ↓reduceIte] <;> intro hc <;> cases hc
            | right =>
              by_cases hnn : ¬ headHasNextTape T N n <;>
                simp only [hnn, ↓reduceIte] <;> intro hc <;> cases hc

private theorem headMachine_delta_tape_label (T : TuringMachine.{0, 0})
    (n0 : ZMod 3) (s0 : T.Γ) (h0 : Option T.Q) (d0 : Fin (headBase T)) (c0 : Bool) (N)
    {n s h d c} (heq : (headMachine T).delta (.tape n0 s0 h0 d0 c0) N = .tape n s h d c) :
    n = n0 := by
  rw [headMachine_delta_tape] at heq
  by_cases ha : 0 < (N .accept).val
  · simp only [ha, ↓reduceIte] at heq; cases heq
  · simp only [ha, ↓reduceIte] at heq
    by_cases hr : 0 < (N .reject).val
    · simp only [hr, ↓reduceIte] at heq; cases heq
    · simp only [hr, ↓reduceIte] at heq
      by_cases hov : c0 = true ∧ ¬ headHasNextTape T N n0
      · simp only [hov] at heq; cases heq
      · simp only [hov, ↓reduceIte] at heq
        cases h0 with
        | none =>
          dsimp only [] at heq
          by_cases hL : ∃ q', headIncomingLeft T N n0 q'
          · simp only [hL, ↓reduceDIte] at heq; exact (HeadState.tape.inj heq).1.symm
          · simp only [hL, ↓reduceDIte] at heq
            by_cases hR : ∃ q', headIncomingRight T N n0 q' <;>
              simp only [hR, ↓reduceDIte] at heq <;> exact (HeadState.tape.inj heq).1.symm
        | some st =>
          dsimp only [] at heq
          cases hdel : T.delta st s0 with
          | none => rw [hdel] at heq; cases heq
          | some res =>
            rcases res with ⟨_, _, dir⟩
            rw [hdel] at heq
            cases dir <;> dsimp only [] at heq
            · by_cases hnp : ¬ headHasPrevTape T N n0 <;>
                simp only [hnp, ↓reduceIte] at heq <;> exact (HeadState.tape.inj heq).1.symm
            · by_cases hnn : ¬ headHasNextTape T N n0 <;>
                simp only [hnn, ↓reduceIte] at heq
              · cases heq
              · exact (HeadState.tape.inj heq).1.symm

private theorem headPath_label_inv (T : TuringMachine.{0, 0}) {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    ∀ j : Fin m, ∀ n s h d c,
      syncRun (headMachine T) (headPathGraph m hm) t (headPathV hm j) = .tape n s h d c →
        n = (j.val : ZMod 3) := by
  induction t with
  | zero =>
    intro j n s h d c hj
    rw [syncRun_zero, headMachine_init] at hj; cases hj
  | succ t ih =>
    intro j n s h d c hj
    rw [syncRun_succ] at hj
    cases hp : syncRun (headMachine T) (headPathGraph m hm) t (headPathV hm j) with
    | accept => rw [hp, headMachine_delta_accept] at hj; cases hj
    | reject => rw [hp, headMachine_delta_reject] at hj; cases hj
    | init n0 =>
      have hn0 : n0 = (j.val : ZMod 3) := by
        cases t with
        | zero => rw [syncRun_zero, headMachine_init] at hp; exact (HeadState.init.inj hp).symm
        | succ k =>
          rw [syncRun_succ] at hp
          cases hpp : syncRun (headMachine T) (headPathGraph m hm) k (headPathV hm j) with
          | accept => rw [hpp, headMachine_delta_accept] at hp; cases hp
          | reject => rw [hpp, headMachine_delta_reject] at hp; cases hp
          | init _ => rw [hpp, headMachine_delta_init] at hp; split_ifs at hp
          | tape nu su hu du cu =>
            rw [hpp] at hp
            exact (headMachine_delta_tape_not_init T nu su hu du cu _ n0 hp).elim
      rw [hp, headMachine_delta_init] at hj
      split_ifs at hj with h0
      · have hne := (HeadState.tape.inj hj).1; rw [← hne, ← hn0, h0.1]
      · exact ((HeadState.tape.inj hj).1.symm).trans hn0
    | tape n0 s0 h0 d0 c0 =>
      have hn0 := ih j n0 s0 h0 d0 c0 hp
      rw [hp] at hj
      exact (headMachine_delta_tape_label T n0 s0 h0 d0 c0 _ hj).trans hn0

private theorem detHeadMachine_path_eq_toFin (T : TuringMachine.{0, 0}) {nQ : ℕ}
    (eQ : T.Q ≃ Fin nQ) {m : ℕ} (hm : 1 ≤ m) (t : ℕ) (i : Fin m) :
    headStateEquivToFin T (syncRun (detHeadMachine T eQ) (headPathGraph m hm) t (headPathV hm i)) =
      syncRun (headMachine T.toFin) (headPathGraph m hm) t (headPathV hm i) := by
  induction t generalizing i with
  | zero =>
    rw [syncRun_zero, syncRun_zero, detHeadMachine_init, headMachine_init]; rfl
  | succ t ih =>
    rw [syncRun_succ, syncRun_succ]
    set C₁ := syncRun (detHeadMachine T eQ) (headPathGraph m hm) t
    set C₂ := syncRun (headMachine T.toFin) (headPathGraph m hm) t
    set N₁ : HeadState T → Fin 2 := fun q ↦
      ⟨(nbhdCount (detHeadMachine T eQ) (headPathGraph m hm) C₁ (headPathV hm i) q).val,
        Nat.lt_of_lt_of_eq
          (nbhdCount (detHeadMachine T eQ) (headPathGraph m hm) C₁ (headPathV hm i) q).isLt
          (by rw [detHeadMachine_beta])⟩
    set N₂ := nbhdCount (headMachine T.toFin) (headPathGraph m hm) C₂ (headPathV hm i)
    have hN : ∀ q : HeadState T, (N₁ q).val = (N₂ (headStateEquivToFin T q)).val := by
      intro q
      change (nbhdCount (detHeadMachine T eQ) (headPathGraph m hm) C₁ (headPathV hm i) q).val = _
      rw [nbhdCount_val, nbhdCount_val, detHeadMachine_beta]
      have hβ : (headMachine T.toFin).beta = 1 :=
        (machineMatchesDet_exist_iff _).mp
          ((machineMatchesClass_iff _ _ _).mp (headMachine_matchesClass T.toFin)).1
      rw [hβ]
      congr 1
      refine Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ ?_)
      have hw := ih w
      change headStateEquivToFin T (C₁ w) = C₂ w at hw
      rw [← hw, (headStateEquivToFin T).apply_eq_iff_eq]
    have hN_pos : ∀ q : HeadState T, 0 < (N₁ q).val ↔ 0 < (N₂ (headStateEquivToFin T q)).val :=
      fun q ↦ by rw [hN q]
    have hprev : ∀ n : ZMod 3, headHasPrevTape T N₁ n ↔ headHasPrevTape T.toFin N₂ n := by
      intro n; rw [headHasPrevTape_iff, headHasPrevTape_iff]; constructor
      · rintro ⟨s, h, d, c, hp⟩
        exact ⟨equivToFinΓ T s, h.map (equivToFinQ T),
          ⟨d.val, Nat.lt_of_lt_of_eq d.isLt (headBase_toFin T).symm⟩, c, (hN_pos _).mp hp⟩
      · rintro ⟨s, h, d, c, hp⟩
        refine ⟨(equivToFinΓ T).symm s, h.map (equivToFinQ T).symm,
          ⟨d.val, Nat.lt_of_lt_of_eq d.isLt (headBase_toFin T)⟩, c, (hN_pos _).mpr ?_⟩
        have heq : headStateEquivToFin T (.tape (n - 1) ((equivToFinΓ T).symm s)
            (h.map (equivToFinQ T).symm)
            ⟨d.val, Nat.lt_of_lt_of_eq d.isLt (headBase_toFin T)⟩ c) =
            .tape (n - 1) s h d c :=
          (headStateEquivToFin T).apply_symm_apply (.tape (n - 1) s h d c)
        rwa [heq]
    have hnext : ∀ n : ZMod 3, headHasNextTape T N₁ n ↔ headHasNextTape T.toFin N₂ n := by
      intro n; rw [headHasNextTape_iff, headHasNextTape_iff]; constructor
      · rintro ⟨s, h, d, c, hp⟩
        exact ⟨equivToFinΓ T s, h.map (equivToFinQ T),
          ⟨d.val, Nat.lt_of_lt_of_eq d.isLt (headBase_toFin T).symm⟩, c, (hN_pos _).mp hp⟩
      · rintro ⟨s, h, d, c, hp⟩
        refine ⟨(equivToFinΓ T).symm s, h.map (equivToFinQ T).symm,
          ⟨d.val, Nat.lt_of_lt_of_eq d.isLt (headBase_toFin T)⟩, c, (hN_pos _).mpr ?_⟩
        have heq : headStateEquivToFin T (.tape (n + 1) ((equivToFinΓ T).symm s)
            (h.map (equivToFinQ T).symm)
            ⟨d.val, Nat.lt_of_lt_of_eq d.isLt (headBase_toFin T)⟩ c) =
            .tape (n + 1) s h d c :=
          (headStateEquivToFin T).apply_symm_apply (.tape (n + 1) s h d c)
        rwa [heq]
    have hpcar : ∀ n : ZMod 3, headPrevCarry T N₁ n ↔ headPrevCarry T.toFin N₂ n := by
      intro n; rw [headPrevCarry_iff, headPrevCarry_iff]; constructor
      · rintro ⟨s, h, d, hp⟩
        exact ⟨equivToFinΓ T s, h.map (equivToFinQ T),
          ⟨d.val, Nat.lt_of_lt_of_eq d.isLt (headBase_toFin T).symm⟩, (hN_pos _).mp hp⟩
      · rintro ⟨s, h, d, hp⟩
        refine ⟨(equivToFinΓ T).symm s, h.map (equivToFinQ T).symm,
          ⟨d.val, Nat.lt_of_lt_of_eq d.isLt (headBase_toFin T)⟩, (hN_pos _).mpr ?_⟩
        have heq : headStateEquivToFin T (.tape (n - 1) ((equivToFinΓ T).symm s)
            (h.map (equivToFinQ T).symm)
            ⟨d.val, Nat.lt_of_lt_of_eq d.isLt (headBase_toFin T)⟩ true) =
            .tape (n - 1) s h d true :=
          (headStateEquivToFin T).apply_symm_apply (.tape (n - 1) s h d true)
        rwa [heq]
    have hincL : ∀ n q', headIncomingLeft T N₁ n q' ↔
        headIncomingLeft T.toFin N₂ n (equivToFinQ T q') := by
      intro n q'
      rw [headIncomingLeft_iff, headIncomingLeft_iff]
      constructor
      · rintro ⟨s, q, d, c, γ', hp, hd⟩
        refine ⟨equivToFinΓ T s, equivToFinQ T q,
          ⟨d.val, Nat.lt_of_lt_of_eq d.isLt (headBase_toFin T).symm⟩, c,
          equivToFinΓ T γ', (hN_pos _).mp hp, ?_⟩
        rw [toFin_delta_eq]
        simp only [Equiv.symm_apply_apply, hd, Option.map_some]
      · rintro ⟨s, q, d, c, γ', hp, hd⟩
        rw [toFin_delta_eq] at hd
        cases hdt : T.delta ((equivToFinQ T).symm q) ((equivToFinΓ T).symm s) with
        | none => rw [hdt] at hd; cases hd
        | some res =>
          rcases res with ⟨q1, γ1, dir1⟩
          rw [hdt, Option.map_some, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨hq1, _, rfl⟩
          have hqeq : q1 = q' := (equivToFinQ T).injective hq1
          subst hqeq
          refine ⟨(equivToFinΓ T).symm s, (equivToFinQ T).symm q,
            ⟨d.val, Nat.lt_of_lt_of_eq d.isLt (headBase_toFin T)⟩, c, γ1, (hN_pos _).mpr ?_, hdt⟩
          have heq : headStateEquivToFin T (.tape (n - 1) ((equivToFinΓ T).symm s)
              (some ((equivToFinQ T).symm q))
              ⟨d.val, Nat.lt_of_lt_of_eq d.isLt (headBase_toFin T)⟩ c) =
              .tape (n - 1) s (some q) d c :=
            (headStateEquivToFin T).apply_symm_apply (.tape (n - 1) s (some q) d c)
          rwa [heq]
    have hincR : ∀ n q', headIncomingRight T N₁ n q' ↔
        headIncomingRight T.toFin N₂ n (equivToFinQ T q') := by
      intro n q'
      rw [headIncomingRight_iff, headIncomingRight_iff]
      constructor
      · rintro ⟨s, q, d, c, γ', hp, hd⟩
        refine ⟨equivToFinΓ T s, equivToFinQ T q,
          ⟨d.val, Nat.lt_of_lt_of_eq d.isLt (headBase_toFin T).symm⟩, c,
          equivToFinΓ T γ', (hN_pos _).mp hp, ?_⟩
        rw [toFin_delta_eq]
        simp only [Equiv.symm_apply_apply, hd, Option.map_some]
      · rintro ⟨s, q, d, c, γ', hp, hd⟩
        rw [toFin_delta_eq] at hd
        cases hdt : T.delta ((equivToFinQ T).symm q) ((equivToFinΓ T).symm s) with
        | none => rw [hdt] at hd; cases hd
        | some res =>
          rcases res with ⟨q1, γ1, dir1⟩
          rw [hdt, Option.map_some, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨hq1, _, rfl⟩
          have hqeq : q1 = q' := (equivToFinQ T).injective hq1
          subst hqeq
          refine ⟨(equivToFinΓ T).symm s, (equivToFinQ T).symm q,
            ⟨d.val, Nat.lt_of_lt_of_eq d.isLt (headBase_toFin T)⟩, c, γ1, (hN_pos _).mpr ?_, hdt⟩
          have heq : headStateEquivToFin T (.tape (n + 1) ((equivToFinΓ T).symm s)
              (some ((equivToFinQ T).symm q))
              ⟨d.val, Nat.lt_of_lt_of_eq d.isLt (headBase_toFin T)⟩ c) =
              .tape (n + 1) s (some q) d c :=
            (headStateEquivToFin T).apply_symm_apply (.tape (n + 1) s (some q) d c)
          rwa [heq]
    rw [← ih i]
    cases hst : C₁ (headPathV hm i) with
    | accept =>
      rw [detHeadMachine_delta T eQ _ (nbhdCount _ _ _ _) N₁ (fun _ ↦ rfl)]
      dsimp only [headStateEquivToFin, Equiv.coe_fn_mk, detHeadDelta]
      rw [headMachine_delta_accept]
    | reject =>
      rw [detHeadMachine_delta T eQ _ (nbhdCount _ _ _ _) N₁ (fun _ ↦ rfl)]
      dsimp only [headStateEquivToFin, Equiv.coe_fn_mk, detHeadDelta]
      rw [headMachine_delta_reject]
    | init n =>
      rw [detHeadMachine_delta T eQ _ (nbhdCount _ _ _ _) N₁ (fun _ ↦ rfl)]
      dsimp only [headStateEquivToFin, Equiv.coe_fn_mk, detHeadDelta]
      rw [headMachine_delta_init]
      have h2 : 0 < (N₁ (.init 2)).val ↔ 0 < (N₂ (.init 2)).val := hN_pos (.init 2)
      by_cases hc : n = 0 ∧ ¬ 0 < (N₁ (.init 2)).val
      · have hc2 : n = 0 ∧ ¬ 0 < (N₂ (.init 2)).val := ⟨hc.1, mt h2.mpr hc.2⟩
        simp only [hc, hc2]; rfl
      · have hc2 : ¬ (n = 0 ∧ ¬ 0 < (N₂ (.init 2)).val) := fun h ↦ hc ⟨h.1, mt h2.mp h.2⟩
        simp only [hc, hc2, ↓reduceIte]; rfl
    | tape n sym head digit carry =>
      have hn_eq : n = (i.val : ZMod 3) := by
        have hC2 := ih i
        rw [hst] at hC2
        exact headPath_label_inv T.toFin hm t i _ _ _ _ _ hC2.symm
      rw [detHeadMachine_delta T eQ _ (nbhdCount _ _ _ _) N₁ (fun _ ↦ rfl)]
      dsimp only [headStateEquivToFin, Equiv.coe_fn_mk, detHeadDelta]
      rw [headMachine_delta_tape]
      have ha_iff : 0 < (N₁ .accept).val ↔ 0 < (N₂ .accept).val := hN_pos .accept
      have hr_iff : 0 < (N₁ .reject).val ↔ 0 < (N₂ .reject).val := hN_pos .reject
      by_cases ha : 0 < (N₁ .accept).val
      · simp only [ha, ha_iff.mp ha, ↓reduceIte]
      · simp only [ha, mt ha_iff.mpr ha, ↓reduceIte]
        by_cases hr : 0 < (N₁ .reject).val
        · simp only [hr, hr_iff.mp hr, ↓reduceIte]
        · simp only [hr, mt hr_iff.mpr hr, ↓reduceIte]
          by_cases hov : carry = true ∧ ¬ headHasNextTape T N₁ n
          · have hov2 : carry = true ∧ ¬ headHasNextTape T.toFin N₂ n :=
              ⟨hov.1, mt (hnext n).mpr hov.2⟩
            rw [ite_eq_left hov, ite_eq_left hov2]
          · have hov2 : ¬ (carry = true ∧ ¬ headHasNextTape T.toFin N₂ n) :=
              fun h ↦ hov ⟨h.1, mt (hnext n).mp h.2⟩
            rw [ite_eq_right hov, ite_eq_right hov2]
            classical
            have hinc_eq : decide (¬ headHasPrevTape T N₁ n ∨ headPrevCarry T N₁ n) =
                decide (¬ headHasPrevTape T.toFin N₂ n ∨ headPrevCarry T.toFin N₂ n) := by
              rw [decide_eq_decide, hprev n, hpcar n]
            set inc := decide (¬ headHasPrevTape T N₁ n ∨ headPrevCarry T N₁ n)
            rw [← hinc_eq]
            have hdc : (headTickDigit T.toFin ⟨digit.val, by rw [headBase_toFin]; exact digit.isLt⟩
                inc).1.val = (headTickDigit T digit inc).1.val ∧
                (headTickDigit T.toFin ⟨digit.val, by rw [headBase_toFin]; exact digit.isLt⟩
                  inc).2 = (headTickDigit T digit inc).2 := by
              rw [headTickDigit_eq, headTickDigit_eq]
              cases inc with
              | false => exact ⟨rfl, rfl⟩
              | true =>
                simp only [↓reduceIte, headBase_toFin]
                split_ifs <;> exact ⟨rfl, rfl⟩
            cases head with
            | some st =>
              simp only [Option.map_some]
              have hdel_toFin : T.toFin.delta (equivToFinQ T st) (equivToFinΓ T sym) =
                  (T.delta st sym).map fun ⟨q', γ', d⟩ ↦
                    (equivToFinQ T q', equivToFinΓ T γ', d) := by
                rw [toFin_delta_eq]; simp only [Equiv.symm_apply_apply]
              rw [hdel_toFin]
              cases T.delta st sym with
              | none => rfl
              | some res =>
                rcases res with ⟨q', γ', dir⟩
                simp only [Option.map_some]
                cases dir with
                | right =>
                  dsimp only []
                  by_cases hnn : ¬ headHasNextTape T N₁ n
                  · have hnn2 : ¬ headHasNextTape T.toFin N₂ n := mt (hnext n).mpr hnn
                    rw [ite_eq_left hnn, ite_eq_left hnn2]
                  · have hnn2 : ¬ ¬ headHasNextTape T.toFin N₂ n :=
                      fun h ↦ hnn (mt (hnext n).mp h)
                    rw [ite_eq_right hnn, ite_eq_right hnn2]
                    dsimp only [Option.map_none]
                    congr 1
                    · exact Fin.ext hdc.1.symm
                    · exact hdc.2.symm
                | left =>
                  dsimp only []
                  by_cases hnp : ¬ headHasPrevTape T N₁ n
                  · have hnp2 : ¬ headHasPrevTape T.toFin N₂ n := mt (hprev n).mpr hnp
                    rw [ite_eq_left hnp, ite_eq_left hnp2]
                    dsimp only [Option.map_some]
                    congr 1
                    · exact Fin.ext hdc.1.symm
                    · exact hdc.2.symm
                  · have hnp2 : ¬ ¬ headHasPrevTape T.toFin N₂ n :=
                      fun h ↦ hnp (mt (hprev n).mp h)
                    rw [ite_eq_right hnp, ite_eq_right hnp2]
                    dsimp only [Option.map_none]
                    congr 1
                    · exact Fin.ext hdc.1.symm
                    · exact hdc.2.symm
            | none =>
              simp only [Option.map_none]
              have hnum2 := headPath_label_inv T.toFin hm t
              have hL_uniq : ∀ q₁ q₂, headIncomingLeft T.toFin N₂ n q₁ →
                  headIncomingLeft T.toFin N₂ n q₂ → q₁ = q₂ := by
                intro q₁ q₂ h1 h2; subst hn_eq
                obtain ⟨_, s₁, st₁, _, _, _, hw₁, hd₁⟩ :=
                  (headPath_incomingLeft_iff T.toFin hm C₂ hnum2 i q₁).mp h1
                obtain ⟨_, s₂, st₂, _, _, _, hw₂, hd₂⟩ :=
                  (headPath_incomingLeft_iff T.toFin hm C₂ hnum2 i q₂).mp h2
                rw [hw₁] at hw₂
                obtain ⟨_, hs, hst, _, _⟩ := HeadState.tape.inj hw₂
                subst hs; cases Option.some.inj hst
                rw [hd₁] at hd₂; exact (Prod.mk.inj (Option.some.inj hd₂)).1
              have hR_uniq : ∀ q₁ q₂, headIncomingRight T.toFin N₂ n q₁ →
                  headIncomingRight T.toFin N₂ n q₂ → q₁ = q₂ := by
                intro q₁ q₂ h1 h2; subst hn_eq
                obtain ⟨_, s₁, st₁, _, _, _, hw₁, hd₁⟩ :=
                  (headPath_incomingRight_iff T.toFin hm C₂ hnum2 i q₁).mp h1
                obtain ⟨_, s₂, st₂, _, _, _, hw₂, hd₂⟩ :=
                  (headPath_incomingRight_iff T.toFin hm C₂ hnum2 i q₂).mp h2
                rw [hw₁] at hw₂
                obtain ⟨_, hs, hst, _, _⟩ := HeadState.tape.inj hw₂
                subst hs; cases Option.some.inj hst
                rw [hd₁] at hd₂; exact (Prod.mk.inj (Option.some.inj hd₂)).1
              by_cases hL : ∃ q', headIncomingLeft T.toFin N₂ n q'
              · obtain ⟨q₂, hq₂⟩ := hL
                have hfl : detFindMin eQ (headIncomingLeft T N₁ n) =
                    some ((equivToFinQ T).symm q₂) := by
                  rw [detFindMin_eq_some_iff]
                  refine ⟨(hincL n _).mpr (by rwa [Equiv.apply_symm_apply]), fun q' hlt hq' ↦ ?_⟩
                  have heq := hL_uniq _ _ ((hincL n q').mp hq') hq₂
                  have hqq : q' = (equivToFinQ T).symm q₂ := (equivToFinQ T).injective (by
                    rw [Equiv.apply_symm_apply]; exact heq)
                  subst hqq; omega
                rw [hfl]
                simp only [show ∃ q', headIncomingLeft T.toFin N₂ n q' from ⟨q₂, hq₂⟩, ↓reduceDIte,
                  Option.map_some, Equiv.apply_symm_apply]
                congr 1
                · exact congrArg some (hL_uniq q₂ _ hq₂ (Exists.choose_spec ⟨q₂, hq₂⟩))
                · exact Fin.ext hdc.1.symm
                · exact hdc.2.symm
              · have hfl : detFindMin eQ (headIncomingLeft T N₁ n) = none :=
                  (detFindMin_eq_none_iff _ _).mpr fun q hq ↦
                    hL ⟨equivToFinQ T q, (hincL n q).mp hq⟩
                rw [hfl]
                simp only [hL, ↓reduceDIte]
                by_cases hR : ∃ q', headIncomingRight T.toFin N₂ n q'
                · obtain ⟨q₂, hq₂⟩ := hR
                  have hfr : detFindMin eQ (headIncomingRight T N₁ n) =
                      some ((equivToFinQ T).symm q₂) := by
                    rw [detFindMin_eq_some_iff]
                    refine ⟨(hincR n _).mpr (by rwa [Equiv.apply_symm_apply]), fun q' hlt hq' ↦ ?_⟩
                    have heq := hR_uniq _ _ ((hincR n q').mp hq') hq₂
                    have hqq : q' = (equivToFinQ T).symm q₂ := (equivToFinQ T).injective (by
                      rw [Equiv.apply_symm_apply]; exact heq)
                    subst hqq; omega
                  rw [hfr]
                  simp only [show ∃ q', headIncomingRight T.toFin N₂ n q' from ⟨q₂, hq₂⟩,
                    ↓reduceDIte, Option.map_some, Equiv.apply_symm_apply]
                  congr 1
                  · exact congrArg some (hR_uniq q₂ _ hq₂ (Exists.choose_spec ⟨q₂, hq₂⟩))
                  · exact Fin.ext hdc.1.symm
                  · exact hdc.2.symm
                · have hfr : detFindMin eQ (headIncomingRight T N₁ n) = none :=
                    (detFindMin_eq_none_iff _ _).mpr fun q hq ↦
                      hR ⟨equivToFinQ T q, (hincR n q).mp hq⟩
                  rw [hfr]
                  simp only [hR, ↓reduceDIte, Option.map_none]
                  congr 1
                  · exact Fin.ext hdc.1.symm
                  · exact hdc.2.symm

private theorem detHeadMachine_nqlg_bisim (T : TuringMachine.{0, 0}) {nQ : ℕ} (eQ : T.Q ≃ Fin nQ)
    {G : LabelledGraph.{u} (ZMod 3)} {m : ℕ} (hm : 1 ≤ m) (layer : G.V → Fin m)
    (hlab : ∀ v : G.V, G.label v = ((layer v).val : ZMod 3))
    (hedge : ∀ u w : G.V, G.graph.Adj u w →
      (layer u).val + 1 = (layer w).val ∨ (layer w).val + 1 = (layer u).val)
    (hpred : ∀ v : G.V, 0 < (layer v).val →
      ∃ u : G.V, G.graph.Adj v u ∧ (layer u).val + 1 = (layer v).val)
    (hsucc : ∀ v : G.V, (layer v).val + 1 < m →
      ∃ w : G.V, G.graph.Adj v w ∧ (layer v).val + 1 = (layer w).val)
    (t : ℕ) (v : G.V) :
    syncRun (detHeadMachine T eQ) G t v =
      syncRun (detHeadMachine T eQ) (headPathGraph m hm) t (headPathV hm (layer v)) := by
  induction t generalizing v with
  | zero =>
    rw [syncRun_zero, syncRun_zero, detHeadMachine_init, detHeadMachine_init, hlab v]; rfl
  | succ t ih =>
    rw [syncRun_succ, syncRun_succ, ih v]
    congr 1; funext q; apply Fin.ext
    have hpos_iff :
        0 < (nbhdCount (detHeadMachine T eQ) G (syncRun (detHeadMachine T eQ) G t) v q).val ↔
        0 < (nbhdCount (detHeadMachine T eQ) (headPathGraph m hm)
          (syncRun (detHeadMachine T eQ) (headPathGraph m hm) t)
          (headPathV hm (layer v)) q).val := by
      rw [nbhdCount_pos_iff, nbhdCount_pos_iff]
      constructor
      · rintro ⟨w, ha, hw⟩; exact ⟨headPathV hm (layer w), hedge v w ha, by rw [← ih w, hw]⟩
      · rintro ⟨j, ha, hj⟩
        have ha' := (headPathGraph_adj_iff hm (layer v) j).mp ha
        rcases ha' with h1 | h1
        · obtain ⟨w, haw, hlw⟩ := hsucc v (by omega)
          exact ⟨w, haw, by
            rw [ih w]
            have hjeq : headPathV hm (layer w) = j := Fin.ext (by rw [headPathV_val]; omega)
            rw [hjeq, hj]⟩
        · obtain ⟨u, hau, hlu⟩ := hpred v (by omega)
          exact ⟨u, hau, by
            rw [ih u]
            have hjeq : headPathV hm (layer u) = j := Fin.ext (by rw [headPathV_val]; omega)
            rw [hjeq, hj]⟩
    have hlt1 : (nbhdCount (detHeadMachine T eQ) G (syncRun (detHeadMachine T eQ) G t) v q).val <
        1 + 1 := Nat.lt_of_lt_of_eq
      (nbhdCount (detHeadMachine T eQ) G (syncRun (detHeadMachine T eQ) G t) v q).isLt
      (by rw [detHeadMachine_beta])
    have hlt2 : (nbhdCount (detHeadMachine T eQ) (headPathGraph m hm)
      (syncRun (detHeadMachine T eQ) (headPathGraph m hm) t) (headPathV hm (layer v)) q).val <
        1 + 1 := Nat.lt_of_lt_of_eq
      (nbhdCount (detHeadMachine T eQ) (headPathGraph m hm)
        (syncRun (detHeadMachine T eQ) (headPathGraph m hm) t) (headPathV hm (layer v)) q).isLt
      (by rw [detHeadMachine_beta])
    omega

private theorem detHeadMachine_nqlg_eq_toFin (T : TuringMachine.{0, 0}) {nQ : ℕ}
    (eQ : T.Q ≃ Fin nQ) {G : LabelledGraph.{u} (ZMod 3)} (hG : IsNQLG G) (t : ℕ) (v : G.V) :
    headStateEquivToFin T (syncRun (detHeadMachine T eQ) G t v) =
      syncRun (headMachine T.toFin) G t v := by
  rcases (isNQLG_iff G).mp hG with ⟨m, hm, layer, hlab, hedge, hpred, hsucc⟩
  rw [detHeadMachine_nqlg_bisim T eQ hm layer hlab hedge hpred hsucc t v,
    headMachine_nqlg_bisim T.toFin hm layer hlab hedge hpred hsucc t v]
  exact detHeadMachine_path_eq_toFin T eQ hm t (layer v)

/-- Accepting-run equivalence between `detHeadMachine T eQ` and `headMachine T.toFin` on NQLGs. -/
theorem detHeadMachine_nqlg_accept_iff (T : TuringMachine.{0, 0}) {nQ : ℕ} (eQ : T.Q ≃ Fin nQ)
    {G : LabelledGraph.{u} (ZMod 3)} (hG : IsNQLG G) :
    IsAcceptingRun (detHeadMachine T eQ) (syncRun (detHeadMachine T eQ) G) ↔
      IsAcceptingRun (headMachine T.toFin) (syncRun (headMachine T.toFin) G) := by
  rw [isAcceptingRun_iff, isAcceptingRun_iff]
  refine exists_congr fun I ↦ forall₂_congr fun t _ ↦ forall_congr' fun v ↦ ?_
  rw [detHeadMachine_mem_accept_iff, headMachine_mem_accept_iff,
    ← detHeadMachine_nqlg_eq_toFin T eQ hG t v]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact (headStateEquivToFin T).injective h

/-- Rejecting-run equivalence between `detHeadMachine T eQ` and `headMachine T.toFin` on NQLGs. -/
theorem detHeadMachine_nqlg_reject_iff (T : TuringMachine.{0, 0}) {nQ : ℕ} (eQ : T.Q ≃ Fin nQ)
    {G : LabelledGraph.{u} (ZMod 3)} (hG : IsNQLG G) :
    IsRejectingRun (detHeadMachine T eQ) (syncRun (detHeadMachine T eQ) G) ↔
      IsRejectingRun (headMachine T.toFin) (syncRun (headMachine T.toFin) G) := by
  rw [isRejectingRun_iff, isRejectingRun_iff]
  refine exists_congr fun I ↦ forall₂_congr fun t _ ↦ forall_congr' fun v ↦ ?_
  rw [detHeadMachine_mem_reject_iff, headMachine_mem_reject_iff,
    ← detHeadMachine_nqlg_eq_toFin T eQ hG t v]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact (headStateEquivToFin T).injective h

/-! ### Restricted Automata Backed Directly by `detHeadMachine` -/

private theorem headMachine_nqlg_consistent (T : TuringMachine.{0, 0})
    (G : LabelledGraph.{0} (ZMod 3)) (hG : IsNQLG G) :
    IsAcceptingRun (headMachine T.toFin) (syncRun (headMachine T.toFin) G) ∨
      IsRejectingRun (headMachine T.toFin) (syncRun (headMachine T.toFin) G) := by
  rcases (isNQLG_iff G).mp hG with ⟨m, hm, layer, hlab, hedge, hpred, hsucc⟩
  have hbisim := headMachine_nqlg_bisim T.toFin hm layer hlab hedge hpred hsucc
  by_cases hh : T.toFin.HaltsWithinCells m
  · left
    rcases (isAcceptingRun_iff _ _).mp ((headMachine_path_spec T.toFin hm).1 hh) with ⟨I, hI⟩
    exact (isAcceptingRun_iff _ _).mpr
      ⟨I, fun t ht v ↦ by rw [hbisim t v]; exact hI t ht (headPathV hm (layer v))⟩
  · right
    rcases (isRejectingRun_iff _ _).mp ((headMachine_path_spec T.toFin hm).2 hh) with ⟨I, hI⟩
    exact (isRejectingRun_iff _ _).mpr
      ⟨I, fun t ht v ↦ by rw [hbisim t v]; exact hI t ht (headPathV hm (layer v))⟩

/-- `da$f` restricted automaton backed directly by `detHeadMachine T eQ` on `NQLG`. -/
noncomputable def detHeadAutNQLG (T : TuringMachine.{0, 0}) {nQ : ℕ} (eQ : T.Q ≃ Fin nQ) :
    RestrictedAutomaton.{0} (ZMod 3) { G | IsNQLG G } where
  Q := HeadState T
  machine := detHeadMachine T eQ
  scheduler := stdScheduler .sync .weak
  consistent := by
    rw [isConsistentOn_sync_iff]
    intro G hG
    rw [detHeadMachine_nqlg_accept_iff T eQ hG, detHeadMachine_nqlg_reject_iff T eQ hG]
    exact headMachine_nqlg_consistent T G hG

/-- `detHeadAutNQLG T eQ` belongs to `da$f` and has the exact same language as `headAutNQLG T`. -/
theorem detHeadAutNQLG_spec (T : TuringMachine.{0, 0}) {nQ : ℕ} (eQ : T.Q ≃ Fin nQ) :
    (detHeadAutNQLG T eQ).InClass ⟨.exist, .halt, .sync, .weak⟩ ∧
    (detHeadAutNQLG T eQ).language = (headAutNQLG.{0} T).language := by
  refine ⟨(RestrictedAutomaton.inClass_iff _ _).mpr ⟨detHeadMachine_matchesClass T eQ, rfl⟩, ?_⟩
  ext G
  rw [RestrictedAutomaton.mem_language_iff,
    RestrictedAutomaton.accepts_iff_of_sync (fair := .weak) rfl]
  simp only [Set.mem_ofPred_eq]
  by_cases hG : IsNQLG G
  · simp only [hG, true_and]
    rcases (isNQLG_iff G).mp hG with ⟨m, hm, layer, hlab, hedge, hpred, hsucc⟩
    rw [(headAutNQLG_spec.{0} T).2 G m hm layer hlab hedge hpred hsucc,
      ← T.toFin_haltsWithinCells_iff m]
    change IsAcceptingRun (detHeadMachine T eQ) (syncRun (detHeadMachine T eQ) G) ↔ _
    rw [detHeadMachine_nqlg_accept_iff T eQ hG]
    have hbisim := headMachine_nqlg_bisim T.toFin hm layer hlab hedge hpred hsucc
    constructor
    · intro hacc; by_contra hno
      have hrej := (headMachine_path_spec T.toFin hm).2 hno
      rcases (isAcceptingRun_iff _ _).mp hacc with ⟨I₁, hI₁⟩
      rcases (isRejectingRun_iff _ _).mp hrej with ⟨I₂, hI₂⟩
      obtain ⟨v⟩ := G.connected.nonempty
      have h1 := hI₁ (max I₁ I₂) (le_max_left _ _) v
      have h2 := hI₂ (max I₁ I₂) (le_max_right _ _) (headPathV hm (layer v))
      rw [hbisim] at h1
      exact Set.disjoint_left.mp (headMachine T.toFin).disjoint_accept_reject h1 h2
    · intro hh
      rcases (isAcceptingRun_iff _ _).mp ((headMachine_path_spec T.toFin hm).1 hh) with ⟨I, hI⟩
      exact (isAcceptingRun_iff _ _).mpr
        ⟨I, fun t ht v ↦ by rw [hbisim t v]; exact hI t ht (headPathV hm (layer v))⟩
  · simp only [hG, false_and, false_iff]
    intro hmem
    exact hG ((RestrictedAutomaton.accepts_iff _ _).mp
      ((RestrictedAutomaton.mem_language_iff (headAutNQLG.{0} T) G).mp hmem)).1

/-- `DA$f` restricted automaton backed directly by `(detHeadMachine T eQ).raiseBeta2` on `NLG`. -/
noncomputable def detHeadAutNLG (T : TuringMachine.{0, 0}) {nQ : ℕ} (eQ : T.Q ≃ Fin nQ) :
    RestrictedAutomaton.{0} (ZMod 3) { G | IsNLG G } where
  Q := HeadState T
  machine := (detHeadMachine T eQ).raiseBeta2
  scheduler := stdScheduler .sync .weak
  consistent := by
    rw [isConsistentOn_sync_iff]
    intro G hG
    have hrun : syncRun (detHeadMachine T eQ).raiseBeta2 G = syncRun (detHeadMachine T eQ) G := by
      funext t v
      rw [syncRun_eq_inducedRun, syncRun_eq_inducedRun]
      exact (detHeadMachine T eQ).raiseBeta2_inducedRun G _ t v
    have hcon := headMachine_nqlg_consistent T G hG.isNQLG
    rw [← detHeadMachine_nqlg_accept_iff T eQ hG.isNQLG,
      ← detHeadMachine_nqlg_reject_iff T eQ hG.isNQLG] at hcon
    simp only [isAcceptingRun_iff, isRejectingRun_iff, hrun,
      DistributedMachine.raiseBeta2_mem_accept_iff,
      DistributedMachine.raiseBeta2_mem_reject_iff] at hcon ⊢
    exact hcon

/-- `detHeadAutNLG T eQ` belongs to `DA$f` and has the exact same language as `headAutNLG T`. -/
theorem detHeadAutNLG_spec (T : TuringMachine.{0, 0}) {nQ : ℕ} (eQ : T.Q ≃ Fin nQ) :
    (detHeadAutNLG T eQ).InClass ⟨.count, .stable, .sync, .weak⟩ ∧
    (detHeadAutNLG T eQ).language = (headAutNLG.{0} T).language := by
  refine ⟨?_, ?_⟩
  · rw [RestrictedAutomaton.inClass_iff]
    exact ⟨(detHeadMachine T eQ).raiseBeta2_matchesClass (machineMatchesAcc_stable _), rfl⟩
  · ext G
    rw [RestrictedAutomaton.mem_language_iff,
      RestrictedAutomaton.accepts_iff_of_sync (fair := .weak) rfl]
    simp only [Set.mem_ofPred_eq]
    by_cases hG : IsNLG G
    · simp only [hG, true_and]
      rcases (isNLG_iff G).mp hG with ⟨m, hm, e, hadj, hlab⟩
      have hspec1 := (headAutNLG_spec.{0} T).2 G m hm e hadj hlab
      have hspec2 := (headAutNQLG_spec.{0} T).2 G m hm e.symm
        (fun v ↦ by simpa only [Equiv.apply_symm_apply] using hlab (e.symm v))
        (fun u w hwu ↦ (hadj (e.symm u) (e.symm w)).mp
          (by simpa only [Equiv.apply_symm_apply] using hwu))
        (fun v hv ↦ ⟨e ⟨(e.symm v).val - 1, by omega⟩, by
          have h1 := (hadj (e.symm v) ⟨(e.symm v).val - 1, by omega⟩).mpr
            (Or.inr (by dsimp only []; omega))
          simpa only [Equiv.apply_symm_apply] using h1,
          by simp only [Equiv.symm_apply_apply]; omega⟩)
        (fun v hv ↦ ⟨e ⟨(e.symm v).val + 1, hv⟩, by
          have h1 := (hadj (e.symm v) ⟨(e.symm v).val + 1, hv⟩).mpr (Or.inl rfl)
          simpa only [Equiv.apply_symm_apply] using h1,
          by simp only [Equiv.symm_apply_apply]⟩)
      rw [hspec1, ← hspec2, ← (detHeadAutNQLG_spec T eQ).2, RestrictedAutomaton.mem_language_iff,
        RestrictedAutomaton.accepts_iff_of_sync (fair := .weak) rfl]
      simp only [Set.mem_ofPred_eq, hG.isNQLG, true_and]
      have hrun : syncRun (detHeadMachine T eQ).raiseBeta2 G = syncRun (detHeadMachine T eQ) G := by
        funext t v
        rw [syncRun_eq_inducedRun, syncRun_eq_inducedRun]
        exact (detHeadMachine T eQ).raiseBeta2_inducedRun G _ t v
      change IsAcceptingRun (detHeadMachine T eQ).raiseBeta2
          (syncRun (detHeadMachine T eQ).raiseBeta2 G) ↔
        IsAcceptingRun (detHeadMachine T eQ) (syncRun (detHeadMachine T eQ) G)
      simp only [isAcceptingRun_iff, hrun, DistributedMachine.raiseBeta2_mem_accept_iff]
    · simp only [hG, false_and, false_iff]
      intro hmem
      exact hG ((RestrictedAutomaton.accepts_iff _ _).mp
        ((RestrictedAutomaton.mem_language_iff (headAutNLG.{0} T) G).mp hmem)).1

/-- `Da$f` restricted automaton backed directly by `(detHeadMachine T eQ).liftSF` on `SFNLG`. -/
noncomputable def detHeadAutSFNLG (T : TuringMachine.{0, 0}) {nQ : ℕ} (eQ : T.Q ≃ Fin nQ) :
    RestrictedAutomaton.{0} SFLabel { G | IsSFNLG G } where
  Q := HeadState T
  machine := (detHeadMachine T eQ).liftSF
  scheduler := stdScheduler .sync .weak
  consistent := by
    rw [isConsistentOn_sync_iff]
    intro G hG
    have hrun : syncRun (detHeadMachine T eQ).liftSF G =
        syncRun (detHeadMachine T eQ) (G.mapLabel Prod.fst) :=
      funext fun t ↦ funext fun v ↦ (detHeadMachine T eQ).liftSF_syncRun G t v
    have hNQLG : IsNQLG (G.mapLabel Prod.fst) := ((isSFNLG_iff G).mp hG).isNQLG
    have hcon := headMachine_nqlg_consistent T (G.mapLabel Prod.fst) hNQLG
    rw [← detHeadMachine_nqlg_accept_iff T eQ hNQLG,
      ← detHeadMachine_nqlg_reject_iff T eQ hNQLG] at hcon
    rw [isAcceptingRun_iff, isRejectingRun_iff] at hcon ⊢
    simp only [hrun, DistributedMachine.liftSF_mem_accept_iff,
      DistributedMachine.liftSF_mem_reject_iff]
    exact hcon

/-- `detHeadAutSFNLG T eQ` belongs to `Da$f` and has the exact same language as `headAutSFNLG T`. -/
theorem detHeadAutSFNLG_spec (T : TuringMachine.{0, 0}) {nQ : ℕ} (eQ : T.Q ≃ Fin nQ) :
    (detHeadAutSFNLG T eQ).InClass ⟨.count, .halt, .sync, .weak⟩ ∧
    (detHeadAutSFNLG T eQ).language = (headAutSFNLG.{0} T).language := by
  refine ⟨?_, ?_⟩
  · rw [RestrictedAutomaton.inClass_iff]
    exact ⟨(detHeadMachine T eQ).liftSF_matchesClass
      ((machineMatchesClass_iff _ _ _).mp (detHeadMachine_matchesClass T eQ)).2, rfl⟩
  · ext G
    rw [RestrictedAutomaton.mem_language_iff,
      RestrictedAutomaton.accepts_iff_of_sync (fair := .weak) rfl]
    simp only [Set.mem_ofPred_eq]
    by_cases hG : IsSFNLG G
    · simp only [hG, true_and]
      rcases (isNLG_iff _).mp ((isSFNLG_iff G).mp hG) with ⟨m, hm, e, hadj, hlab⟩
      have hspec1 := (headAutSFNLG_spec.{0} T).2 G m hm e hadj hlab
      have hspec2 := (headAutNLG_spec.{0} T).2 (G.mapLabel Prod.fst) m hm e hadj hlab
      rw [hspec1, ← hspec2, ← (detHeadAutNLG_spec T eQ).2, RestrictedAutomaton.mem_language_iff,
        RestrictedAutomaton.accepts_iff_of_sync (fair := .weak) rfl]
      simp only [Set.mem_ofPred_eq, (isSFNLG_iff G).mp hG, true_and]
      have hrun1 : syncRun (detHeadMachine T eQ).liftSF G =
          syncRun (detHeadMachine T eQ) (G.mapLabel Prod.fst) :=
        funext fun t ↦ funext fun v ↦ (detHeadMachine T eQ).liftSF_syncRun G t v
      have hrun2 : syncRun (detHeadMachine T eQ).raiseBeta2 (G.mapLabel Prod.fst) =
          syncRun (detHeadMachine T eQ) (G.mapLabel Prod.fst) := by
        funext t v
        rw [syncRun_eq_inducedRun, syncRun_eq_inducedRun]
        exact (detHeadMachine T eQ).raiseBeta2_inducedRun _ _ t v
      change IsAcceptingRun (detHeadMachine T eQ).liftSF
          (syncRun (detHeadMachine T eQ).liftSF G) ↔
        IsAcceptingRun (detHeadMachine T eQ).raiseBeta2
          (syncRun (detHeadMachine T eQ).raiseBeta2 (G.mapLabel Prod.fst))
      rw [isAcceptingRun_iff, isAcceptingRun_iff]
      simp only [hrun1, hrun2, DistributedMachine.liftSF_mem_accept_iff,
        DistributedMachine.raiseBeta2_mem_accept_iff]
      exact Iff.rfl
    · simp only [hG, false_and, false_iff]
      intro hmem
      exact hG ((RestrictedAutomaton.accepts_iff _ _).mp
        ((RestrictedAutomaton.mem_language_iff (headAutSFNLG.{0} T) G).mp hmem)).1

end

end Papers.arxiv_2504_07339
