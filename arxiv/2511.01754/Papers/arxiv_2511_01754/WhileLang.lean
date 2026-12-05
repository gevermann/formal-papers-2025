module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnold Beckmann, Anton Setzer, "Access
   Hoare Logic", arXiv:2511.01754, https://arxiv.org/abs/2511.01754. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Function.Basic
public import Papers.arxiv_2511_01754.Triples

/-!
# The WHILE Language, Operational Semantics, and Access Hoare Logic Calculus

Formalization of Section 4 of Arnold Beckmann and Anton Setzer,
*Access Hoare Logic* (`arXiv:2511.01754`): the imperative `WHILE` language, its big-step
operational semantics, determinism (yielding a `Cslib.LTS.Deterministic` instance), the
six-rule calculus `aHl`, individual rule soundness proofs, and specializations of
Corollaries 5.5 and 5.6 to `WHILE` programs.

## Main definitions

- `Papers.arxiv_2511_01754.State`: mapping of variables `v : Var` to values `Val v`.
- `Papers.arxiv_2511_01754.Cmd`: commands of the `WHILE` language (`skip`, assignment,
  sequential composition, conditional, while loop).
- `Papers.arxiv_2511_01754.subst`: semantic variable substitution `P[e/v]`.
- `Papers.arxiv_2511_01754.Exec`: big-step operational semantics `s -[c]↦ s'`.
- `Papers.arxiv_2511_01754.whileLTS`: `Cslib.LTS` packaging `Exec`.
- `Papers.arxiv_2511_01754.AccessHoareProvable`: the six-rule inductive calculus `aHl`.

## Main results

- `Papers.arxiv_2511_01754.exec_deterministic` and
  `Papers.arxiv_2511_01754.instDeterministicWhileLTS`: determinism of big-step execution.
- `Papers.arxiv_2511_01754.exec_while_iff_exists_trace`: finite-sequence trace
  characterization of terminating `while` executions (Sections 4.6 and 6).
- `Papers.arxiv_2511_01754.sound_skip`, `sound_assign`, `sound_conseq`, `sound_seq`,
  `sound_ite`, `sound_while`: individual soundness proofs for Sections 4.1–4.6.
- `Papers.arxiv_2511_01754.while_strongestPre_eq_inter_terminates_weakestPre` and
  `Papers.arxiv_2511_01754.while_weakestPre_eq_strongestPre_of_terminating`: Corollaries
  5.5 and 5.6 specialized to `WHILE` programs.
- `Papers.arxiv_2511_01754.diverge_weakestPre_ne_strongestPre`: sharpness witness showing
  that termination is necessary for Corollary 5.6.
-/

public section

namespace Papers.arxiv_2511_01754

universe u v

/-! ## States, Syntax, and Operational Semantics -/

/-- A machine state maps each variable `v : Var` to a value of type `Val v` (Section 3). -/
abbrev State (Var : Type u) (Val : Var → Type v) : Type (max u v) :=
  (v : Var) → Val v

/-- Commands of the imperative `WHILE` language (Section 4). -/
inductive Cmd (Var : Type u) (Val : Var → Type v) : Type (max u v) where
  /-- Empty statement `skip` (Section 4.1). -/
  | skip : Cmd Var Val
  /-- Variable assignment `v := e` where `e` is side-effect free (Section 4.2). -/
  | assign (v : Var) (e : State Var Val → Val v) : Cmd Var Val
  /-- Sequential composition `s; t` (Section 4.4). -/
  | seq (s t : Cmd Var Val) : Cmd Var Val
  /-- Conditional statement `if b then s else t` (Section 4.5). -/
  | ite (b : State Var Val → Prop) (s t : Cmd Var Val) : Cmd Var Val
  /-- While loop `while b do s` (Section 4.6). -/
  | whileDo (b : State Var Val → Prop) (s : Cmd Var Val) : Cmd Var Val

section Semantics

variable {Var : Type u} {Val : Var → Type v} [DecidableEq Var]

/-- Substitution `P[e/v]` of expression `e` for variable `v` in state predicate `P`
(Section 4.2): holds at state `s` iff `P` holds after updating `v` to `e s`. -/
def subst (P : State Var Val → Prop) (v : Var) (e : State Var Val → Val v) :
    State Var Val → Prop :=
  fun s ↦ P (Function.update s v (e s))

/-- Pointwise characterization of `subst`. -/
theorem subst_iff {P : State Var Val → Prop} {v : Var} {e : State Var Val → Val v}
    {s : State Var Val} :
    subst P v e s ↔ P (Function.update s v (e s)) :=
  Iff.rfl

/-- Big-step operational semantics `Exec c s s'` (`s -[c]↦ s'`) for the `WHILE` language
(Sections 3–4). -/
inductive Exec : Cmd Var Val → State Var Val → State Var Val → Prop where
  /-- `skip` leaves the state unchanged. -/
  | skip (s : State Var Val) : Exec .skip s s
  /-- `v := e` updates variable `v` to `e s`. -/
  | assign (v : Var) (e : State Var Val → Val v) (s : State Var Val) :
      Exec (.assign v e) s (Function.update s v (e s))
  /-- Sequential composition `s; t` executes `s` then `t`. -/
  | seq {c₁ c₂ : Cmd Var Val} {s s'' s' : State Var Val} :
      Exec c₁ s s'' → Exec c₂ s'' s' → Exec (.seq c₁ c₂) s s'
  /-- Conditional takes the `then` branch when `b s` holds. -/
  | ite_true {b : State Var Val → Prop} {c₁ c₂ : Cmd Var Val} {s s' : State Var Val} :
      b s → Exec c₁ s s' → Exec (.ite b c₁ c₂) s s'
  /-- Conditional takes the `else` branch when `¬ b s` holds. -/
  | ite_false {b : State Var Val → Prop} {c₁ c₂ : Cmd Var Val} {s s' : State Var Val} :
      ¬ b s → Exec c₂ s s' → Exec (.ite b c₁ c₂) s s'
  /-- While loop terminates immediately when `¬ b s` holds. -/
  | while_false {b : State Var Val → Prop} {c : Cmd Var Val} {s : State Var Val} :
      ¬ b s → Exec (.whileDo b c) s s
  /-- While loop executes one body step and continues when `b s` holds. -/
  | while_true {b : State Var Val → Prop} {c : Cmd Var Val} {s s'' s' : State Var Val} :
      b s → Exec c s s'' → Exec (.whileDo b c) s'' s' → Exec (.whileDo b c) s s'

/-- Inversion lemma for `Exec .skip`. -/
@[simp]
theorem exec_skip_iff {s s' : State Var Val} :
    Exec (.skip : Cmd Var Val) s s' ↔ s' = s := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .skip _

/-- Inversion lemma for `Exec (.assign v e)`. -/
@[simp]
theorem exec_assign_iff {v : Var} {e : State Var Val → Val v} {s s' : State Var Val} :
    Exec (.assign v e) s s' ↔ s' = Function.update s v (e s) := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .assign v e s

/-- Inversion lemma for `Exec (.seq c₁ c₂)`. -/
theorem exec_seq_iff {c₁ c₂ : Cmd Var Val} {s s' : State Var Val} :
    Exec (.seq c₁ c₂) s s' ↔ ∃ s'', Exec c₁ s s'' ∧ Exec c₂ s'' s' := by
  constructor
  · intro h
    cases h with
    | seq h₁ h₂ => exact ⟨_, h₁, h₂⟩
  · rintro ⟨s'', h₁, h₂⟩
    exact .seq h₁ h₂

/-- Inversion lemma for `Exec (.ite b c₁ c₂)`. -/
theorem exec_ite_iff {b : State Var Val → Prop} {c₁ c₂ : Cmd Var Val}
    {s s' : State Var Val} :
    Exec (.ite b c₁ c₂) s s' ↔ (b s ∧ Exec c₁ s s') ∨ (¬ b s ∧ Exec c₂ s s') := by
  constructor
  · intro h
    cases h with
    | ite_true hb h₁ => exact Or.inl ⟨hb, h₁⟩
    | ite_false hnb h₂ => exact Or.inr ⟨hnb, h₂⟩
  · rintro (⟨hb, h₁⟩ | ⟨hnb, h₂⟩)
    · exact .ite_true hb h₁
    · exact .ite_false hnb h₂

/-- Finite-trace characterization of `Exec (.whileDo b c) s s'`, matching the sequence
`s = s₀, …, sₖ = s'` in Section 4.6 and the proof of Proposition 6.3. -/
theorem exec_while_iff_exists_trace {b : State Var Val → Prop} {c : Cmd Var Val}
    {s s' : State Var Val} :
    Exec (.whileDo b c) s s' ↔
      ∃ (k : ℕ) (seq : Fin (k + 1) → State Var Val),
        seq 0 = s ∧ seq (Fin.last k) = s' ∧ ¬ b (seq (Fin.last k)) ∧
        ∀ (i : Fin k), b (seq i.castSucc) ∧ Exec c (seq i.castSucc) (seq i.succ) := by
  constructor
  · intro h
    generalize hcmd : Cmd.whileDo b c = cmd at h
    induction h with
    | skip | assign | seq | ite_true | ite_false => cases hcmd
    | while_false hnb =>
      cases hcmd
      refine ⟨0, fun _ ↦ _, rfl, rfl, hnb, fun i ↦ Fin.elim0 i⟩
    | while_true hb hstep _ _ ih =>
      cases hcmd
      obtain ⟨k, seq, h0, hlast, hnb, hsteps⟩ := ih rfl
      refine ⟨k + 1, Fin.cons _ seq, rfl, ?_, ?_, ?_⟩
      · have hlast_eq : Fin.last (k + 1) = (Fin.last k).succ := rfl
        rw [hlast_eq, Fin.cons_succ]
        exact hlast
      · have hlast_eq : Fin.last (k + 1) = (Fin.last k).succ := rfl
        rw [hlast_eq, Fin.cons_succ]
        exact hnb
      · intro i
        refine Fin.cases ?_ ?_ i
        · simpa [h0] using ⟨hb, hstep⟩
        · intro j
          simpa using hsteps j
  · rintro ⟨k, seq, h0, hlast, hnb, hsteps⟩
    induction k generalizing s with
    | zero =>
      have hss' : s' = s := by rw [← hlast, ← h0]; rfl
      subst hss'
      exact .while_false (h0 ▸ hnb)
    | succ k ih =>
      have hfirst := hsteps 0
      rw [show (0 : Fin (k + 1)).castSucc = 0 from rfl, h0] at hfirst
      have htail : Exec (.whileDo b c) (seq (0 : Fin (k + 1)).succ) s' :=
        ih (fun j ↦ seq j.succ) rfl hlast hnb (fun j ↦ hsteps j.succ)
      exact .while_true hfirst.1 hfirst.2 htail

/-- Determinism of big-step execution for `WHILE` programs. -/
theorem exec_deterministic {c : Cmd Var Val} {s s₁ s₂ : State Var Val}
    (h₁ : Exec c s s₁) (h₂ : Exec c s s₂) : s₁ = s₂ := by
  induction h₁ generalizing s₂ with
  | skip =>
    cases h₂
    rfl
  | assign =>
    cases h₂
    rfl
  | seq _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq h₁' h₂' =>
      cases ih₁ h₁'
      exact ih₂ h₂'
  | ite_true hb _ ih =>
    cases h₂ with
    | ite_true _ h₁' => exact ih h₁'
    | ite_false hnb _ => exact absurd hb hnb
  | ite_false hnb _ ih =>
    cases h₂ with
    | ite_true hb _ => exact absurd hb hnb
    | ite_false _ h₂' => exact ih h₂'
  | while_false hnb =>
    cases h₂ with
    | while_false _ => rfl
    | while_true hb _ _ => exact absurd hb hnb
  | while_true hb _ _ ih₁ ihw =>
    cases h₂ with
    | while_false hnb => exact absurd hb hnb
    | while_true _ h₁' hw' =>
      cases ih₁ h₁'
      exact ihw hw'

end Semantics

/-- The `WHILE` language big-step semantics packaged as a `Cslib.LTS`. -/
def whileLTS (Var : Type u) (Val : Var → Type v) [DecidableEq Var] :
    Cslib.LTS (State Var Val) (Cmd Var Val) where
  Tr s c s' := Exec (Var := Var) (Val := Val) c s s'

section Calculus

variable {Var : Type u} {Val : Var → Type v} [DecidableEq Var]

/-- Transition characterization for `whileLTS`. -/
@[simp]
theorem whileLTS_tr_iff (s s' : State Var Val) (c : Cmd Var Val) :
    (whileLTS Var Val).Tr s c s' ↔ Exec c s s' :=
  Iff.rfl

/-- `whileLTS` is deterministic in the sense of `Cslib.LTS.Deterministic`. -/
instance instDeterministicWhileLTS : (whileLTS Var Val).Deterministic where
  deterministic _ _ _ _ h₁ h₂ := exec_deterministic h₁ h₂

/-! ## Section 4: The Access Hoare Logic Calculus (`aHl`) -/

/-- Derivability `⊢ ⟨P⟩ c ⟨Q⟩` in the access Hoare logic calculus (`aHl`, Section 4). -/
inductive AccessHoareProvable :
    (State Var Val → Prop) → Cmd Var Val → (State Var Val → Prop) → Prop where
  /-- Section 4.1: Axiom for empty statement `⟨P⟩ skip ⟨P⟩`. -/
  | skip (P : State Var Val → Prop) :
      AccessHoareProvable P .skip P
  /-- Section 4.2: Axiom scheme of assignment `⟨P[e/v]⟩ v := e ⟨P⟩`. -/
  | assign (P : State Var Val → Prop) (v : Var) (e : State Var Val → Val v) :
      AccessHoareProvable (subst P v e) (.assign v e) P
  /-- Section 4.3: Consequence rule (weaken precondition `P₂ → P₁`, strengthen postcondition
  `Q₁ → Q₂`). -/
  | conseq {P₁ P₂ Q₁ Q₂ : State Var Val → Prop} {c : Cmd Var Val} :
      Entails P₂ P₁ →
      AccessHoareProvable P₂ c Q₂ →
      Entails Q₁ Q₂ →
      AccessHoareProvable P₁ c Q₁
  /-- Section 4.4: Rule of composition. -/
  | seq {P R Q : State Var Val → Prop} {c₁ c₂ : Cmd Var Val} :
      AccessHoareProvable P c₁ R →
      AccessHoareProvable R c₂ Q →
      AccessHoareProvable P (.seq c₁ c₂) Q
  /-- Section 4.5: Conditional rule. -/
  | ite {b P Q : State Var Val → Prop} {c₁ c₂ : Cmd Var Val} :
      AccessHoareProvable (fun s ↦ b s → P s) c₁ Q →
      AccessHoareProvable (fun s ↦ ¬ b s → P s) c₂ Q →
      AccessHoareProvable P (.ite b c₁ c₂) Q
  /-- Section 4.6: While rule. -/
  | whileDo {b P : State Var Val → Prop} {c : Cmd Var Val} :
      AccessHoareProvable (fun s ↦ b s → P s) c P →
      AccessHoareProvable P (.whileDo b c) (fun s ↦ ¬ b s → P s)

/-! ### Individual Rule Soundness (Sections 4.1–4.6) -/

/-- Section 4.1: Soundness of the empty-statement axiom. -/
theorem sound_skip (P : State Var Val → Prop) :
    AccessHoareTriple (whileLTS Var Val) P .skip P := by
  refine accessHoareTriple_iff.mpr ?_
  rintro s s' ⟨htr, hp⟩
  cases (whileLTS_tr_iff s s' .skip).mp htr
  exact hp

/-- Section 4.2: Soundness of the assignment axiom scheme. -/
theorem sound_assign (P : State Var Val → Prop) (v : Var) (e : State Var Val → Val v) :
    AccessHoareTriple (whileLTS Var Val) (subst P v e) (.assign v e) P := by
  refine accessHoareTriple_iff.mpr ?_
  rintro s s' ⟨htr, hp⟩
  cases (whileLTS_tr_iff s s' (.assign v e)).mp htr
  exact subst_iff.mpr hp

/-- Section 4.3: Soundness of the consequence rule. -/
theorem sound_conseq {P₁ P₂ Q₁ Q₂ : State Var Val → Prop} {c : Cmd Var Val}
    (hp : Entails P₂ P₁) (hc : AccessHoareTriple (whileLTS Var Val) P₂ c Q₂)
    (hq : Entails Q₁ Q₂) :
    AccessHoareTriple (whileLTS Var Val) P₁ c Q₁ :=
  accessHoareTriple_conseq hp hc hq

/-- Section 4.4: Soundness of the composition rule. -/
theorem sound_seq {P R Q : State Var Val → Prop} {c₁ c₂ : Cmd Var Val}
    (h₁ : AccessHoareTriple (whileLTS Var Val) P c₁ R)
    (h₂ : AccessHoareTriple (whileLTS Var Val) R c₂ Q) :
    AccessHoareTriple (whileLTS Var Val) P (.seq c₁ c₂) Q := by
  refine accessHoareTriple_iff.mpr ?_
  rintro s s' ⟨htr, hq⟩
  cases (whileLTS_tr_iff s s' (.seq c₁ c₂)).mp htr with
  | seq hs₁ hs₂ =>
    exact accessHoareTriple_iff.mp h₁ _ _
      ⟨(whileLTS_tr_iff _ _ c₁).mpr hs₁,
        accessHoareTriple_iff.mp h₂ _ _ ⟨(whileLTS_tr_iff _ _ c₂).mpr hs₂, hq⟩⟩

/-- Section 4.5: Soundness of the conditional rule. -/
theorem sound_ite {b P Q : State Var Val → Prop} {c₁ c₂ : Cmd Var Val}
    (h₁ : AccessHoareTriple (whileLTS Var Val) (fun s ↦ b s → P s) c₁ Q)
    (h₂ : AccessHoareTriple (whileLTS Var Val) (fun s ↦ ¬ b s → P s) c₂ Q) :
    AccessHoareTriple (whileLTS Var Val) P (.ite b c₁ c₂) Q := by
  refine accessHoareTriple_iff.mpr ?_
  rintro s s' ⟨htr, hq⟩
  cases (whileLTS_tr_iff s s' (.ite b c₁ c₂)).mp htr with
  | ite_true hb hs =>
    exact accessHoareTriple_iff.mp h₁ s s' ⟨(whileLTS_tr_iff s s' c₁).mpr hs, hq⟩ hb
  | ite_false hnb hs =>
    exact accessHoareTriple_iff.mp h₂ s s' ⟨(whileLTS_tr_iff s s' c₂).mpr hs, hq⟩ hnb

/-- Section 4.6: Soundness of the while rule. -/
theorem sound_while {b P : State Var Val → Prop} {c : Cmd Var Val}
    (h : AccessHoareTriple (whileLTS Var Val) (fun s ↦ b s → P s) c P) :
    AccessHoareTriple (whileLTS Var Val) P (.whileDo b c) (fun s ↦ ¬ b s → P s) := by
  refine accessHoareTriple_iff.mpr ?_
  rintro s s' ⟨htr, hq⟩
  have hexec : Exec (.whileDo b c) s s' := (whileLTS_tr_iff s s' (.whileDo b c)).mp htr
  clear htr
  generalize hcmd : Cmd.whileDo b c = cmd at hexec
  induction hexec with
  | skip | assign | seq | ite_true | ite_false => cases hcmd
  | while_false hnb =>
    cases hcmd
    exact hq hnb
  | while_true hb hstep _ _ ih =>
    cases hcmd
    exact accessHoareTriple_iff.mp h _ _
      ⟨(whileLTS_tr_iff _ _ c).mpr hstep, ih hq rfl⟩ hb

/-! ### Corollaries 5.5 and 5.6 Specialized to `WHILE` Programs -/

/-- Corollary 5.5 for `WHILE` programs, discharging
determinism automatically via `instDeterministicWhileLTS`. -/
theorem while_strongestPre_eq_inter_terminates_weakestPre {c : Cmd Var Val}
    {Q Pw Ps : State Var Val → Prop}
    (hw : IsWeakestPrecondition (whileLTS Var Val) c Q Pw)
    (hs : IsStrongestPrecondition (whileLTS Var Val) c Q Ps) :
    {s | Ps s} =
      {s | Pw s} ∩ Relation.dom (Cslib.LTS.Tr.toRelation (whileLTS Var Val) c) :=
  strongestPre_eq_inter_terminates_weakestPre
    (fun s ↦ (instDeterministicWhileLTS (Var := Var) (Val := Val)).deterministic s c) hw hs

/-- Corollary 5.6 for terminating `WHILE`
programs, discharging determinism automatically via `instDeterministicWhileLTS`. -/
theorem while_weakestPre_eq_strongestPre_of_terminating {c : Cmd Var Val}
    {Q Pw Ps : State Var Val → Prop}
    (hterm : ∀ s, Terminates (whileLTS Var Val) c s)
    (hw : IsWeakestPrecondition (whileLTS Var Val) c Q Pw)
    (hs : IsStrongestPrecondition (whileLTS Var Val) c Q Ps) :
    Pw = Ps :=
  weakestPre_eq_strongestPre_of_terminating
    (fun s ↦ (instDeterministicWhileLTS (Var := Var) (Val := Val)).deterministic s c)
    hterm hw hs

/-- The non-terminating loop `while True do skip`. -/
def divergeCmd : Cmd Var Val :=
  .whileDo (fun _ ↦ True) .skip

/-- `divergeCmd` never terminates from any state. -/
theorem not_exec_divergeCmd (s s' : State Var Val) :
    ¬ Exec (divergeCmd (Var := Var) (Val := Val)) s s' := by
  intro h
  generalize hcmd : (divergeCmd (Var := Var) (Val := Val)) = cmd at h
  induction h with
  | skip | assign | seq | ite_true | ite_false => cases hcmd
  | while_false hnb =>
    cases hcmd
    exact hnb trivial
  | while_true _ _ _ _ ih =>
    cases hcmd
    exact ih rfl

/-- Sharpness witness for Corollary 5.6 on `WHILE` programs: termination cannot be omitted.
For `divergeCmd = while True do skip` and postcondition `False`, `weakestPre` is everywhere
`True` whereas `strongestPre` is everywhere `False`, so `weakestPre ≠ strongestPre` whenever
the state space is nonempty. -/
theorem diverge_weakestPre_ne_strongestPre [Nonempty (State Var Val)] :
    weakestPre (whileLTS Var Val) divergeCmd (fun _ ↦ False) ≠
      strongestPre (whileLTS Var Val) divergeCmd (fun _ ↦ False) := by
  intro heq
  obtain ⟨s⟩ := ‹Nonempty (State Var Val)›
  have hw : weakestPre (whileLTS Var Val) divergeCmd (fun _ ↦ False) s :=
    weakestPre_iff.mpr fun s' htr ↦
      (not_exec_divergeCmd s s' ((whileLTS_tr_iff s s' divergeCmd).mp htr)).elim
  rw [heq] at hw
  obtain ⟨_, _, hfalse⟩ := strongestPre_iff.mp hw
  exact hfalse

end Calculus

end Papers.arxiv_2511_01754
