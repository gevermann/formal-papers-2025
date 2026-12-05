module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximiliano Cristiá, Alfredo Capozucca,
   Gianfranco Rossi, "{log}: From a Constraint Logic Programming Language to a Formal
   Verification Tool", arXiv:2505.17350, https://arxiv.org/abs/2505.17350. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17350.SetLog
public import Papers.arxiv_2505_17350.StateMachine

/-!
# The Birthday Book State Machine in `{log}`

This module formalizes Spivey's Birthday Book running example from Sections 3–5 and Appendix A of
Cristiá, Capozucca, and Rossi (`arXiv:2505.17350`, `main.tex:480-559`, `587-809`, `1056-1070`).

## Main definitions

* `Papers.arxiv_2505_17350.BBState`: state variables `(known, birthday)` (`main.tex:489`).
* `Papers.arxiv_2505_17350.domBirthday`, `birthdayFun`, `bbInit`: state invariants and initial
  state (`main.tex:495-513`).
* `Papers.arxiv_2505_17350.addBirthdayOk`, `nameAlreadyExists`, `addBirthday`, `remind`,
  `findBirthdayOk`, `notAFriend`, `findBirthday`: all Birthday Book operations (`main.tex:525-555`,
  `1059-1070`).
* `Papers.arxiv_2505_17350.birthdayBookMachine`: packaged `SetlogMachine` instance.

## Main results

* `bb_next_trace_example`, `bb_next_underspecified_nonunique`: `Next` execution trace verification
  and underspecified-input non-uniqueness (`main.tex:616-643`).
* `remind_symbolic_two_same_date`, `remind_symbolic_const_range_eq`,
  `remind_symbolic_const_range_ne`: symbolic execution theorems for `remind` (`main.tex:652-700`).
* `addBirthday_pi_domBirthday_weak`: weak invariance of `domBirthday` holds unconditionally.
* `not_addBirthday_pi_birthdayFun_weak`, `domBirthday_contradicts_vcgce`: exact `vcgce`
  counterexample refuting weak invariance of `birthdayFun` and showing `domBirthday` contradicts it
  (`main.tex:734-740`, `794-801`).
* `addBirthday_pi_birthdayFun_of_domBirthday`: strengthened invariance of `birthdayFun` with
  `domBirthday` as hypothesis (`main.tex:801`).
* `birthdayBook_reachable_invariants`: end-to-end inductive invariance of the Birthday Book state
  machine.
-/

public section

namespace Papers.arxiv_2505_17350

universe u

section BirthdayBookSpec

variable {Name Date : Type u}

/-- State of the Birthday Book state machine (`variables([Known, Birthday])`, `main.tex:489`). -/
@[ext]
structure BBState (Name Date : Type u) where
  /-- Set of names with recorded birthdays (`Known`). -/
  known : Set Name
  /-- Binary relation associating names with birth dates (`Birthday`). -/
  birthday : SetRel Name Date

/-- Invariant `domBirthday(Known, Birthday) :- dom(Birthday, Known)` (`main.tex:495-496`). -/
def domBirthday (s : BBState Name Date) : Prop :=
  s.birthday.dom = s.known

/-- Invariant `birthdayFun(Birthday) :- pfun(Birthday)` (`main.tex:499-500`). -/
def birthdayFun (s : BBState Name Date) : Prop :=
  IsPfun s.birthday

/-- Initial state `bbInit(Known, Birthday) :- Known = {} & Birthday = {}` (`main.tex:511-512`). -/
def bbInit (s : BBState Name Date) : Prop :=
  s.known = ∅ ∧ s.birthday = ∅

/-- Successful branch `addBirthdayOk` (`main.tex:525-528`). -/
def addBirthdayOk (s : BBState Name Date) (name : Name) (date : Date)
    (s' : BBState Name Date) : Prop :=
  name ∉ s.known ∧
  s'.known = s.known ∪ {name} ∧
  s'.birthday = s.birthday ∪ {(name, date)}

/-- Semantic characterization of `addBirthdayOk`. -/
theorem addBirthdayOk_iff (s : BBState Name Date) (name : Name) (date : Date)
    (s' : BBState Name Date) :
    addBirthdayOk s name date s' ↔
      name ∉ s.known ∧ s'.known = s.known ∪ {name} ∧
      s'.birthday = s.birthday ∪ {(name, date)} :=
  Iff.rfl

/-- Already-present branch `nameAlreadyExists` (`main.tex:535-536`). -/
def nameAlreadyExists (s : BBState Name Date) (name : Name)
    (s' : BBState Name Date) : Prop :=
  name ∈ s.known ∧ s'.known = s.known ∧ s'.birthday = s.birthday

/-- Semantic characterization of `nameAlreadyExists`. -/
theorem nameAlreadyExists_iff (s : BBState Name Date) (name : Name)
    (s' : BBState Name Date) :
    nameAlreadyExists s name s' ↔
      name ∈ s.known ∧ s'.known = s.known ∧ s'.birthday = s.birthday :=
  Iff.rfl

/-- Operation `addBirthday` (`main.tex:540-544`). -/
def addBirthday (s : BBState Name Date) (name : Name) (date : Date)
    (s' : BBState Name Date) : Prop :=
  addBirthdayOk s name date s' ∨ nameAlreadyExists s name s'

/-- Operation `remind(Birthday, Today, Names) :- rres(Birthday, {Today}, M) & dom(M, Names)`
(`main.tex:550-553`). -/
def remind (s : BBState Name Date) (today : Date) (names : Set Name) : Prop :=
  ∃ M : SetRel Name Date, M = rres s.birthday {today} ∧ M.dom = names

/-- Successful branch `findBirthdayOk` (Appendix A, `main.tex:1060-1061`). -/
def findBirthdayOk (s : BBState Name Date) (name : Name) (date : Date) : Prop :=
  name ∈ s.known ∧ applyTo s.birthday name date

/-- Missing-name branch `notAFriend` (Appendix A, `main.tex:1064`). -/
def notAFriend (s : BBState Name Date) (name : Name) : Prop :=
  name ∉ s.known

/-- Operation `findBirthday` (Appendix A, `main.tex:1067-1069`). -/
def findBirthday (s : BBState Name Date) (name : Name) (date : Date) : Prop :=
  findBirthdayOk s name date ∨ notAFriend s name

/-- Operation identifiers of the Birthday Book state machine. -/
inductive BBOpId where
  /-- `addBirthday`. -/
  | addBirthday
  /-- `remind`. -/
  | remind
  /-- `findBirthday`. -/
  | findBirthday
  deriving DecidableEq

/-- Invariant identifiers of the Birthday Book state machine. -/
inductive BBInvId where
  /-- `domBirthday`. -/
  | domBirthday
  /-- `birthdayFun`. -/
  | birthdayFun
  deriving DecidableEq

/-- Input types of the Birthday Book operations. -/
abbrev BBIn (Name Date : Type u) : BBOpId → Type u
  | .addBirthday => Name × Date
  | .remind => Date
  | .findBirthday => Name

/-- Output types of the Birthday Book operations. -/
abbrev BBOut (Name Date : Type u) : BBOpId → Type u
  | .addBirthday => PUnit
  | .remind => Set Name
  | .findBirthday => Date

/-- The Birthday Book packaged as a `{log}` state machine (`main.tex:480-556`, `1056-1070`). -/
def birthdayBookMachine (Name Date : Type u) :
    SetlogMachine (BBState Name Date) BBOpId (BBIn Name Date) (BBOut Name Date) BBInvId where
  init := bbInit
  inv
    | .domBirthday => domBirthday
    | .birthdayFun => birthdayFun
  op
    | .addBirthday, s, (n, d), _, s' => addBirthday s n d s'
    | .remind, s, today, names, s' => remind s today names ∧ s' = s
    | .findBirthday, s, n, d, s' => findBirthday s n d ∧ s' = s

/-- Semantic characterization of `remind`: `names` is the set of people whose birthday is
`today`. -/
theorem remind_iff (s : BBState Name Date) (today : Date) (names : Set Name) :
    remind s today names ↔ names = {n : Name | (n, today) ∈ s.birthday} := by
  unfold remind
  constructor
  · rintro ⟨_, rfl, rfl⟩
    ext n
    simp only [mem_dom_rres, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hy, h⟩ ↦ hy ▸ h, fun h ↦ ⟨today, rfl, h⟩⟩
  · rintro rfl
    refine ⟨rres s.birthday {today}, rfl, ?_⟩
    ext n
    simp only [mem_dom_rres, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hy, h⟩ ↦ hy ▸ h, fun h ↦ ⟨today, rfl, h⟩⟩

/-- `addBirthday` is deterministic: given `(s, name, date)`, the after-state is unique. -/
theorem addBirthday_deterministic {s s₁ s₂ : BBState Name Date} {n : Name} {d : Date}
    (h₁ : addBirthday s n d s₁) (h₂ : addBirthday s n d s₂) : s₁ = s₂ := by
  rcases h₁ with ⟨hnot, hk₁, hb₁⟩ | ⟨hmem, hk₁, hb₁⟩ <;>
    rcases h₂ with ⟨hnot', hk₂, hb₂⟩ | ⟨hmem', hk₂, hb₂⟩
  · exact BBState.ext (hk₁.trans hk₂.symm) (hb₁.trans hb₂.symm)
  · exact False.elim (hnot hmem')
  · exact False.elim (hnot' hmem)
  · exact BBState.ext (hk₁.trans hk₂.symm) (hb₁.trans hb₂.symm)

/-- `remind` is deterministic: given `(s, today)`, the output set `names` is unique. -/
theorem remind_deterministic {s : BBState Name Date} {today : Date} {names₁ names₂ : Set Name}
    (h₁ : remind s today names₁) (h₂ : remind s today names₂) : names₁ = names₂ := by
  rw [remind_iff] at h₁ h₂
  exact h₁.trans h₂.symm

/-- `findBirthdayOk` is deterministic (unconditionally, by `applyTo_iff`). -/
theorem findBirthdayOk_deterministic {s : BBState Name Date} {n : Name} {d₁ d₂ : Date}
    (h₁ : findBirthdayOk s n d₁) (h₂ : findBirthdayOk s n d₂) : d₁ = d₂ := by
  have h₁' := (applyTo_iff s.birthday n d₁).mp h₁.2
  have h₂' := (applyTo_iff s.birthday n d₂).mp h₂.2
  exact (h₁'.2 d₂ h₂'.1).symm

/-- Deterministic core sub-machine of the Birthday Book (`addBirthday` and `remind`,
`main.tex:540-555`, `589`): both operations are `Next`-deterministic, so its `Cslib.LTS` is
deterministic. -/
def birthdayBookCoreMachine (Name Date : Type u) :
    SetlogMachine (BBState Name Date) Bool
      (fun b ↦ if b then Name × Date else Date)
      (fun b ↦ if b then PUnit else Set Name)
      BBInvId where
  init := bbInit
  inv
    | .domBirthday => domBirthday
    | .birthdayFun => birthdayFun
  op
    | true, s, (n, d), _, s' => addBirthday s n d s'
    | false, s, today, names, s' => remind s today names ∧ s' = s

/-- Non-vacuity of `SetlogMachine.NextDeterministic` on the Birthday Book core operations
(`addBirthday` and `remind`): `birthdayBookCoreMachine` is `Next`-deterministic and hence induces
a deterministic `Cslib.LTS`. -/
theorem birthdayBookCoreMachine_nextDeterministic :
    (birthdayBookCoreMachine Name Date).NextDeterministic ∧
    (birthdayBookCoreMachine Name Date).toLTS.Deterministic := by
  have hdet : (birthdayBookCoreMachine Name Date).NextDeterministic := by
    rw [SetlogMachine.nextDeterministic_iff]
    intro o s i out₁ s₁ out₂ s₂ h₁ h₂
    cases o with
    | false =>
      exact ⟨remind_deterministic h₁.1 h₂.1, h₁.2.trans h₂.2.symm⟩
    | true =>
      exact ⟨rfl, addBirthday_deterministic h₁ h₂⟩
  exact ⟨hdet, (birthdayBookCoreMachine Name Date).toLTS_deterministic_of_nextDeterministic hdet⟩

end BirthdayBookSpec

section NextAndSymbolicExecution

variable {Name Date : Type u}

/-- Concrete `Next` execution scenario (`main.tex:616-634`):
`[initial] >> addBirthday(alice, may24) >> addBirthday(bob, nov05) >> remind(may24, Cards)`
produces the exact trace reaching `known = {alice, bob}`,
`birthday = {(alice, may24), (bob, nov05)}`, outputs `Cards = {alice}`, leaves the state
unchanged on `remind`, and satisfies both invariants at every step. -/
theorem bb_next_trace_example {alice bob : Name} {may24 nov05 : Date}
    (hname : alice ≠ bob) (hdate : may24 ≠ nov05) :
    bbInit (⟨∅, ∅⟩ : BBState Name Date) ∧
    (birthdayBookMachine Name Date).TraceSatisfies Set.univ
      ⟨∅, ∅⟩
      [ ⟨.addBirthday, ((alice, may24), PUnit.unit)⟩,
        ⟨.addBirthday, ((bob, nov05), PUnit.unit)⟩,
        ⟨.remind, (may24, {alice})⟩ ]
      ⟨{alice, bob}, {(alice, may24), (bob, nov05)}⟩ := by
  let M := birthdayBookMachine Name Date
  let s₀ : BBState Name Date := ⟨∅, ∅⟩
  let s₁ : BBState Name Date := ⟨{alice}, {(alice, may24)}⟩
  let s₂ : BBState Name Date := ⟨{alice, bob}, {(alice, may24), (bob, nov05)}⟩
  have hinit : bbInit s₀ := ⟨rfl, rfl⟩
  have hinv₀ : ∀ k ∈ (Set.univ : Set BBInvId), M.inv k s₀ := by
    rintro (_ | _) _
    · exact SetRel.dom_empty
    · exact isPfun_empty
  have hstep₁ : M.toLTS.Tr s₀ ⟨.addBirthday, ((alice, may24), PUnit.unit)⟩ s₁ := by
    rw [M.toLTS_tr]
    exact Or.inl ⟨by simp [s₀], by simp [s₀, s₁], by simp [s₀, s₁]⟩
  have hinv₁ : ∀ k ∈ (Set.univ : Set BBInvId), M.inv k s₁ := by
    rintro (_ | _) _
    · ext x
      simp [s₁, SetRel.mem_dom]
    · exact isPfun_singleton alice may24
  have hstep₂ : M.toLTS.Tr s₁ ⟨.addBirthday, ((bob, nov05), PUnit.unit)⟩ s₂ := by
    rw [M.toLTS_tr]
    refine Or.inl ⟨?_, ?_, ?_⟩
    · simp [s₁, hname.symm]
    · ext x
      simp [s₁, s₂, or_comm]
    · ext ⟨x, y⟩
      simp [s₁, s₂, or_comm]
  have hinv₂ : ∀ k ∈ (Set.univ : Set BBInvId), M.inv k s₂ := by
    rintro (_ | _) _
    · ext x
      simp only [s₂, SetRel.mem_dom, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨may24, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨nov05, Or.inr ⟨rfl, rfl⟩⟩
    · change IsPfun s₂.birthday
      rw [isPfun_iff]
      intro x y₁ y₂ hy₁ hy₂
      simp only [s₂, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hy₁ hy₂
      rcases hy₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy₂ with ⟨h1, rfl⟩ | ⟨h2, rfl⟩
      · rfl
      · exact False.elim (hname h2)
      · exact False.elim (hname h1.symm)
      · rfl
  have hstep₃ : M.toLTS.Tr s₂ ⟨.remind, (may24, {alice})⟩ s₂ := by
    rw [M.toLTS_tr]
    refine ⟨(remind_iff s₂ may24 {alice}).mpr ?_, rfl⟩
    ext n
    simp only [s₂, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Prod.mk.injEq]
    constructor
    · rintro rfl
      exact Or.inl ⟨rfl, trivial⟩
    · rintro (⟨rfl, _⟩ | ⟨_, hne⟩)
      · rfl
      · exact False.elim (hdate hne)
  exact ⟨hinit, .step hinv₀ hstep₁ (.step hinv₁ hstep₂ (.step hinv₂ hstep₃ (.refl hinv₂)))⟩

/-- Underspecified `Next` input non-uniqueness (`main.tex:636-643`): when `Name` is left unbound
in `initial >> addBirthday(Name, may24)`, any nontrivial `Name` type yields two distinct valid
after-states. -/
theorem bb_next_underspecified_nonunique [Nontrivial Name] (may24 : Date) :
    ∃ (n₁ n₂ : Name) (s₁ s₂ : BBState Name Date),
      addBirthday ⟨∅, ∅⟩ n₁ may24 s₁ ∧ addBirthday ⟨∅, ∅⟩ n₂ may24 s₂ ∧ s₁ ≠ s₂ := by
  obtain ⟨n₁, n₂, hne⟩ := exists_pair_ne Name
  refine ⟨n₁, n₂, ⟨{n₁}, {(n₁, may24)}⟩, ⟨{n₂}, {(n₂, may24)}⟩, ?_, ?_, ?_⟩
  · exact Or.inl ⟨Set.notMem_empty n₁, by simp, by simp⟩
  · exact Or.inl ⟨Set.notMem_empty n₂, by simp, by simp⟩
  · intro heq
    have hk : ({n₁} : Set Name) = {n₂} := congrArg BBState.known heq
    have hmem : n₁ ∈ ({n₂} : Set Name) := hk ▸ Set.mem_singleton n₁
    exact hne (Set.mem_singleton_iff.mp hmem)

/-- Symbolic execution 1 (`main.tex:652-661`): when `Birthday = {(x, y), (z, y)} ∪ B`,
`remind` for date `y` returns `names = {x, z} ∪ N₁`, where `B` partitions into `N₅ = rres B {y}`
(with `dom(N₅) = N₁`, `ran(N₅) ⊆ {y}`) and `N₄ = B \ N₅` (with `y ∉ ran(N₄)`). -/
theorem remind_symbolic_two_same_date {K : Set Name} {B : SetRel Name Date}
    {x z : Name} {y : Date} {names : Set Name}
    (hrem : remind ⟨K, {(x, y), (z, y)} ∪ B⟩ y names) :
    ∃ (N₁ : Set Name) (N₄ N₅ : SetRel Name Date),
      names = {x, z} ∪ N₁ ∧
      N₁ = N₅.dom ∧
      N₄ ∪ N₅ = B ∧
      Disjoint N₄ N₅ ∧
      N₅.cod ⊆ {y} ∧
      y ∉ N₄.cod := by
  let N₅ : SetRel Name Date := rres B {y}
  let N₄ : SetRel Name Date := B \ N₅
  refine ⟨N₅.dom, N₄, N₅, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · rw [remind_iff] at hrem
    rw [hrem]
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq, N₅, mem_dom_rres]
    constructor
    · rintro ((⟨rfl, _⟩ | ⟨rfl, _⟩) | hB)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨y, rfl, hB⟩
    · rintro ((rfl | rfl) | ⟨d, rfl, hB⟩)
      · exact Or.inl (Or.inl ⟨rfl, trivial⟩)
      · exact Or.inl (Or.inr ⟨rfl, trivial⟩)
      · exact Or.inr hB
  · ext p
    simp only [Set.mem_union, Set.mem_sdiff, N₄, N₅, mem_rres, Set.mem_singleton_iff]
    by_cases hp : p.2 = y
    · exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ Or.inr ⟨h, hp⟩⟩
    · exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ Or.inl ⟨h, fun h' ↦ hp h'.2⟩⟩
  · exact Set.disjoint_sdiff_left
  · rintro d ⟨a, hmem⟩
    exact (mem_rres.mp hmem).2
  · rintro ⟨a, haB, hanot⟩
    exact hanot (mem_rres.mpr ⟨haB, rfl⟩)

/-- Clarification of `main.tex:658`: `IsPfun ({(x, y), (z, y)} ∪ B)` alone does not force `x ≠ z`
(when `x = z` and `B = ∅`, the set collapses to the singleton `{(x, y)}`, which is a partial
function); distinctness `x ≠ z` holds precisely on the branch where the two pairs `(x, y)` and
`(z, y)` are distinct. -/
theorem isPfun_two_same_date_clarification (x : Name) (y : Date) :
    IsPfun ({(x, y), (x, y)} : SetRel Name Date) ∧
    ∀ z : Name, (x, y) ≠ (z, y) → x ≠ z := by
  refine ⟨?_, fun z hne hxz ↦ hne (congrArg (·, y) hxz)⟩
  rw [isPfun_iff]
  intro a b₁ b₂ h₁ h₂
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, or_self] at h₁ h₂
  exact h₁.2.trans h₂.2.symm

/-- Symbolic execution 2, branch (i) (`main.tex:673-688`): if `Birthday = {(x, y), (z, y)} ∪ B`
has constant range `B.cod ⊆ {y}`, then querying `remind` on date `y` returns `{x, z} ∪ B.dom`,
which contains both `x` and `z`. -/
theorem remind_symbolic_const_range_eq {K : Set Name} {B : SetRel Name Date}
    {x z : Name} {y : Date} {names : Set Name}
    (hcod : B.cod ⊆ {y})
    (hrem : remind ⟨K, {(x, y), (z, y)} ∪ B⟩ y names) :
    names = {x, z} ∪ B.dom ∧ x ∈ names ∧ z ∈ names := by
  have heq : names = {x, z} ∪ B.dom := by
    rw [remind_iff] at hrem
    rw [hrem]
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq, SetRel.mem_dom]
    constructor
    · rintro ((⟨rfl, _⟩ | ⟨rfl, _⟩) | hB)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨y, hB⟩
    · rintro ((rfl | rfl) | ⟨d, hnd⟩)
      · exact Or.inl (Or.inl ⟨rfl, trivial⟩)
      · exact Or.inl (Or.inr ⟨rfl, trivial⟩)
      · have hdy : d = y := Set.mem_singleton_iff.mp (hcod ⟨n, hnd⟩)
        exact Or.inr (hdy ▸ hnd)
  refine ⟨heq, ?_, ?_⟩ <;> simp [heq]

/-- Symbolic execution 2, branch (ii) (`main.tex:690-700`): if `Birthday = {(x, y), (z, y)} ∪ B`
has constant range `B.cod ⊆ {y}` and `w ≠ y`, then `remind` on date `w` returns `∅`. -/
theorem remind_symbolic_const_range_ne {K : Set Name} {B : SetRel Name Date}
    {x z : Name} {y w : Date} {names : Set Name}
    (hcod : B.cod ⊆ {y}) (hne : w ≠ y)
    (hrem : remind ⟨K, {(x, y), (z, y)} ∪ B⟩ w names) :
    names = ∅ := by
  rw [remind_iff] at hrem
  rw [hrem]
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq, Set.mem_empty_iff_false, iff_false]
  rintro ((⟨_, hwy⟩ | ⟨_, hwy⟩) | hB)
  · exact hne hwy
  · exact hne hwy
  · exact hne (Set.mem_singleton_iff.mp (hcod ⟨n, hB⟩))

end NextAndSymbolicExecution

section BirthdayBookVCs

variable {Name Date : Type u}

/-- The Birthday Book has a unique initial state `⟨∅, ∅⟩` (`main.tex:509-513`). -/
theorem bbInit_existsUnique : ∃! s : BBState Name Date, bbInit s := by
  refine ⟨⟨∅, ∅⟩, ⟨rfl, rfl⟩, fun s ⟨hk, hb⟩ ↦ BBState.ext hk hb⟩

/-- VCG Class 1 (`bbInit_sat_domBirthday` and validity, `main.tex:718-719`): the initial state
satisfies `domBirthday`. -/
theorem bbInit_vcInit_domBirthday :
    (birthdayBookMachine Name Date).vcInitSat .domBirthday ∧
    (birthdayBookMachine Name Date).vcInitValid .domBirthday := by
  have hvalid : (birthdayBookMachine Name Date).vcInitValid .domBirthday := by
    rw [SetlogMachine.vcInitValid_iff]
    rintro s ⟨hk, hb⟩
    change s.birthday.dom = s.known
    rw [hk, hb, SetRel.dom_empty]
  exact ⟨((birthdayBookMachine Name Date).vcInitSat_iff_vcInitValid_of_existsUnique
    bbInit_existsUnique .domBirthday).mpr hvalid, hvalid⟩

/-- VCG Class 1 (`bbInit_sat_birthdayFun` and validity): the initial state satisfies
`birthdayFun`. -/
theorem bbInit_vcInit_birthdayFun :
    (birthdayBookMachine Name Date).vcInitSat .birthdayFun ∧
    (birthdayBookMachine Name Date).vcInitValid .birthdayFun := by
  have hvalid : (birthdayBookMachine Name Date).vcInitValid .birthdayFun := by
    rw [SetlogMachine.vcInitValid_iff]
    rintro s ⟨_, hb⟩
    change IsPfun s.birthday
    rw [hb]
    exact isPfun_empty
  exact ⟨((birthdayBookMachine Name Date).vcInitSat_iff_vcInitValid_of_existsUnique
    bbInit_existsUnique .birthdayFun).mpr hvalid, hvalid⟩

/-- VCG Class 2 (`addBirthday_is_sat`, `main.tex:725-728`): `addBirthday` is satisfiable and can
change the state whenever `Name` and `Date` are nonempty. -/
theorem addBirthday_vcOpChanges [Nonempty Name] [Nonempty Date] :
    (birthdayBookMachine Name Date).vcOpChanges .addBirthday := by
  rw [SetlogMachine.vcOpChanges_iff]
  obtain ⟨n⟩ := ‹Nonempty Name›
  obtain ⟨d⟩ := ‹Nonempty Date›
  refine ⟨⟨∅, ∅⟩, (n, d), PUnit.unit, ⟨{n}, {(n, d)}⟩, ?_, ?_⟩
  · exact Or.inl ⟨Set.notMem_empty n, by simp, by simp⟩
  · intro heq
    have hk : (∅ : Set Name) = {n} := congrArg BBState.known heq
    have hn : n ∈ (∅ : Set Name) := hk.symm ▸ Set.mem_singleton n
    exact hn

/-- VCG Class 2: query operations `remind` and `findBirthday` are satisfiable. -/
theorem query_ops_vcOpSat [Nonempty Name] [Nonempty Date] :
    (birthdayBookMachine Name Date).vcOpSat .remind ∧
    (birthdayBookMachine Name Date).vcOpSat .findBirthday := by
  obtain ⟨n⟩ := ‹Nonempty Name›
  obtain ⟨d⟩ := ‹Nonempty Date›
  rw [SetlogMachine.vcOpSat_iff, SetlogMachine.vcOpSat_iff]
  refine ⟨⟨⟨∅, ∅⟩, d, ∅, ⟨∅, ∅⟩, ?_, rfl⟩, ⟨⟨∅, ∅⟩, n, d, ⟨∅, ∅⟩, ?_, rfl⟩⟩
  · exact (remind_iff ⟨∅, ∅⟩ d ∅).mpr (by ext x; simp)
  · exact Or.inr (Set.notMem_empty n)

/-- VCG Class 3: the weak invariance lemma for `addBirthday` and `domBirthday` holds
unconditionally (no additional invariant hypothesis is needed). -/
theorem addBirthday_pi_domBirthday_weak :
    (birthdayBookMachine Name Date).vcWeakInv .addBirthday .domBirthday := by
  rw [SetlogMachine.vcWeakInv_iff]
  rintro s ⟨n, d⟩ _ s' hdom (⟨_, hk', hb'⟩ | ⟨_, hk', hb'⟩)
  · change s'.birthday.dom = s'.known
    rw [hk', hb']
    ext x
    simp only [SetRel.mem_dom, Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨y, hxy | ⟨rfl, rfl⟩⟩
      · exact Or.inl (hdom ▸ ⟨y, hxy⟩)
      · exact Or.inr rfl
    · rintro (hx | rfl)
      · have hx' : x ∈ s.birthday.dom := hdom.symm ▸ hx
        obtain ⟨y, hxy⟩ := hx'
        exact ⟨y, Or.inl hxy⟩
      · exact ⟨d, Or.inr ⟨rfl, rfl⟩⟩
  · change s'.birthday.dom = s'.known
    rw [hk', hb']
    exact hdom

/-- Exact ground counterexample `vcgce(addBirthday_pi_birthdayFun)` (`main.tex:796-801`):
`Birthday = {(n2, n1)}`, `Known = ∅`, `Name = n2`, `Date = n0`, `Known' = {n2}`,
`Birthday' = {(n2, n0), (n2, n1)}` (with `n0 ≠ n1`) refutes weak invariance of `birthdayFun`. -/
def addBirthdayBirthdayFunVcgce (n2 : Name) {n0 n1 : Date} (hne : n0 ≠ n1) :
    (birthdayBookMachine Name Date).InvarianceCounterexample ∅ .addBirthday .birthdayFun where
  before := ⟨∅, {(n2, n1)}⟩
  input := (n2, n0)
  output := PUnit.unit
  after := ⟨{n2}, {(n2, n1)} ∪ {(n2, n0)}⟩
  hyp_holds := fun _ hk ↦ False.elim hk
  inv_before := isPfun_singleton n2 n1
  op_holds := Or.inl ⟨Set.notMem_empty n2, by simp, rfl⟩
  inv_after_fails := by
    intro hfun
    have h10 : n1 = n0 := (isPfun_iff _).mp hfun (x := n2) (y₁ := n1) (y₂ := n0)
      (Or.inl (Set.mem_singleton (n2, n1))) (Or.inr (Set.mem_singleton (n2, n0)))
    exact hne h10.symm

/-- Failure of the weak invariance VC `addBirthday_pi_birthdayFun` (`main.tex:734-740`, `794-801`)
for any nonempty `Name` and nontrivial `Date`. -/
theorem not_addBirthday_pi_birthdayFun_weak [Nonempty Name] [Nontrivial Date] :
    ¬ (birthdayBookMachine Name Date).vcWeakInv .addBirthday .birthdayFun := by
  obtain ⟨n2⟩ := ‹Nonempty Name›
  obtain ⟨n0, n1, hne⟩ := exists_pair_ne Date
  rw [(birthdayBookMachine Name Date).vcWeakInv_iff_vcSubsetInv_empty,
    (birthdayBookMachine Name Date).not_vcSubsetInv_iff_nonempty_counterexample]
  exact ⟨addBirthdayBirthdayFunVcgce n2 hne⟩

/-- `findh` diagnosis (`main.tex:800-805`): invariant `domBirthday` contradicts the `vcgce`
counterexample `addBirthdayBirthdayFunVcgce`, identifying `domBirthday` as the missing
hypothesis. -/
theorem domBirthday_contradicts_vcgce (n2 : Name) {n0 n1 : Date} (hne : n0 ≠ n1) :
    ¬ domBirthday (addBirthdayBirthdayFunVcgce n2 hne).before := by
  intro hdom
  have hmem : n2 ∈ (addBirthdayBirthdayFunVcgce n2 hne).before.known := by
    rw [← hdom]
    exact ⟨n1, Set.mem_singleton (n2, n1)⟩
  exact hmem

/-- Strengthened invariance lemma `addBirthday_pi_birthdayFun` with `domBirthday` added as an
hypothesis (`main.tex:801`): `domBirthday ∧ birthdayFun ∧ addBirthday → birthdayFun'`. -/
theorem addBirthday_pi_birthdayFun_of_domBirthday :
    (birthdayBookMachine Name Date).vcSubsetInv {.domBirthday} .addBirthday .birthdayFun := by
  rw [SetlogMachine.vcSubsetInv_iff]
  rintro s ⟨n, d⟩ _ s' hH hfun (⟨hnot, _, hb'⟩ | ⟨_, _, hb'⟩)
  · have hdom : s.birthday.dom = s.known :=
      hH .domBirthday (Set.mem_singleton BBInvId.domBirthday)
    change IsPfun s'.birthday
    rw [hb']
    exact isPfun_union_singleton_of_not_mem_dom hfun (hdom.symm ▸ hnot)
  · change IsPfun s'.birthday
    rw [hb']
    exact hfun

/-- Complete VCG discharge for all Birthday Book operations and invariants. -/
theorem birthdayBook_vcg_invariance_discharged :
    ∀ (o : BBOpId) (k : BBInvId),
      ∃ H : Set BBInvId, (birthdayBookMachine Name Date).vcSubsetInv H o k := by
  rintro (_ | _ | _) (_ | _)
  · exact ⟨∅, ((birthdayBookMachine Name Date).vcWeakInv_iff_vcSubsetInv_empty _ _).mp
      addBirthday_pi_domBirthday_weak⟩
  · exact ⟨{.domBirthday}, addBirthday_pi_birthdayFun_of_domBirthday⟩
  · exact ⟨∅, (SetlogMachine.vcSubsetInv_iff ..).mpr fun _ _ _ _ _ hinv ⟨_, rfl⟩ ↦ hinv⟩
  · exact ⟨∅, (SetlogMachine.vcSubsetInv_iff ..).mpr fun _ _ _ _ _ hinv ⟨_, rfl⟩ ↦ hinv⟩
  · exact ⟨∅, (SetlogMachine.vcSubsetInv_iff ..).mpr fun _ _ _ _ _ hinv ⟨_, rfl⟩ ↦ hinv⟩
  · exact ⟨∅, (SetlogMachine.vcSubsetInv_iff ..).mpr fun _ _ _ _ _ hinv ⟨_, rfl⟩ ↦ hinv⟩

/-- End-to-end inductive invariance of the Birthday Book state machine: every reachable state
satisfies both `domBirthday` and `birthdayFun`, and every `Next` trace from `bbInit` passes
stepwise invariant checking. -/
theorem birthdayBook_reachable_invariants :
    (∀ s : BBState Name Date,
      (birthdayBookMachine Name Date).Reachable s → domBirthday s ∧ birthdayFun s) ∧
    (∀ (s₀ sₙ : BBState Name Date) (trace : List (StepLabel (BBIn Name Date) (BBOut Name Date))),
      bbInit s₀ →
      (birthdayBookMachine Name Date).toLTS.MTr s₀ trace sₙ →
      (birthdayBookMachine Name Date).TraceSatisfies Set.univ s₀ trace sₙ) := by
  have hinit : ∀ k : BBInvId, (birthdayBookMachine Name Date).vcInitValid k := by
    rintro (_ | _)
    · exact bbInit_vcInit_domBirthday.2
    · exact bbInit_vcInit_birthdayFun.2
  refine ⟨fun s hreach ↦ ?_, fun s₀ sₙ trace hs₀ hmtr ↦ ?_⟩
  · have hfull := (SetlogMachine.fullInv_iff ..).mp
      ((birthdayBookMachine Name Date).reachable_fullInv_of_vcg
        hinit birthdayBook_vcg_invariance_discharged hreach)
    exact ⟨hfull .domBirthday, hfull .birthdayFun⟩
  · exact (birthdayBookMachine Name Date).traceSatisfies_of_vcg
      hinit birthdayBook_vcg_invariance_discharged Set.univ hs₀ hmtr

end BirthdayBookVCs

end Papers.arxiv_2505_17350
