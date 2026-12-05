module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Palazzo, Luca Roversi, "Towards a
   Characterization of Two-way Bijections in a Reversible Computational Model",
   arXiv:2506.03382, https://arxiv.org/abs/2506.03382. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03382.TuringDefs

/-!
# Composable Multi-Track Semi-Infinite Turing Submachines

This module constructs the composable multi-track semi-infinite single-tape Turing machine
primitives used in the proof of Theorem 3 (`fornoCorrect_possibileNuovaVersione.tex:7-9`) of
Matteo Palazzo and Luca Roversi (`arXiv:2506.03382`):

- `SubTM` with zero-overhead `bind` and `whileLoop` combinators and `toTM` packaging into
  `TuringMachine Sym`;
- `tracksTape` multi-track cell layout (stack top at cell `0`) and the additive polynomial-time
  contract `BoundedTrackRun`;
- `SubTM.noop`, `rawPush`, `rawPop`, `returnVal`, `peekTrack`, `initEncode`, and `finalDecode`.

## Main definitions

- `Papers.arxiv_2506_03382.SimSym`, `TapeData`, `SubTM`, `BoundedTrackRun`, `TracksWF`:
  multi-track tape alphabet, submachine abstraction, and bounded-step invariant.
- `Papers.arxiv_2506_03382.rawPush`, `rawPop`, `peekTrack`, `initEncode`, `finalDecode`:
  elementary multi-track stack and input/output formatting submachines.

## Main results

- `Papers.arxiv_2506_03382.BoundedTrackRun.bind`: additive composition of primitive budgets.
- `Papers.arxiv_2506_03382.rawPush_bounded`, `rawPop_bounded`, `peekTrack_bounded`,
  `initEncode_yields_tracks`, `finalDecode_yields_tracks`: correctness and linear step bounds.
-/

public section

open Function

namespace Papers.arxiv_2506_03382

/-! ## 1. Multi-Track Tape Alphabet and Composable Submachines `SubTM` -/

/-- Multi-track tape cell storing an origin marker (`idx == 0`) and `NTrk` bounded-alphabet track
entries. -/
abbrev TrackCell (NTrk B : ℕ) : Type :=
  Bool × (Fin NTrk → Option (Fin B))

/-- Tape alphabet of the simulating Turing machine: `none` is the blank symbol, `some (inl i)` is
an encoded input/output symbol in `Fin Ns`, and `some (inr cell)` is an active multi-track cell. -/
abbrev SimSym (Ns NTrk B : ℕ) : Type :=
  Option (Fin Ns ⊕ TrackCell NTrk B)

/-- Construct a multi-track tape symbol `some (inr (orig, trks))`. -/
@[expose]
def mkCell (Ns : ℕ) {NTrk B : ℕ} (orig : Bool) (trks : Fin NTrk → Option (Fin B)) :
    SimSym Ns NTrk B :=
  some (Sum.inr (orig, trks))

@[simp]
private theorem mkCell_ne_none (Ns : ℕ) {NTrk B : ℕ} (orig : Bool)
    (trks : Fin NTrk → Option (Fin B)) :
    mkCell Ns orig trks ≠ none :=
  Option.some_ne_none _

/-- Tape halves `(u, v)` over `SimSym Ns NTrk B` with `v` never ending in `none`. -/
@[ext]
structure TapeData (Ns NTrk B : ℕ) where
  /-- Left tape portion (head-adjacent cell first). -/
  u : List (SimSym Ns NTrk B)
  /-- Meaningful right tape portion starting at the head cell. -/
  v : List (SimSym Ns NTrk B)
  /-- Non-trailing-blank invariant. -/
  no_trailing_blank : v.getLast? ≠ some none

theorem TapeData.tail_getLast?_ne_blank {Ns NTrk B : ℕ} (td : TapeData Ns NTrk B) :
    td.v.tail.getLast? ≠ some none := by
  rcases td with ⟨u, _ | ⟨a, tl⟩, hnb⟩
  · simp
  · cases tl with
    | nil => simp
    | cons _ _ => simpa using hnb

/-- Symbol scanned under the head of `td`. -/
@[expose]
def TapeData.scanned {Ns NTrk B : ℕ} (td : TapeData Ns NTrk B) : SimSym Ns NTrk B :=
  td.v.headD none

/-- Single tape update writing `g'` and moving in direction `d` (clamping at `u = []`). -/
@[expose]
def tapeStep {Ns NTrk B : ℕ} (g' : SimSym Ns NTrk B) (d : Turing.Dir)
    (td : TapeData Ns NTrk B) : TapeData Ns NTrk B :=
  match d with
  | .right =>
      { u := g' :: td.u
        v := td.v.tail
        no_trailing_blank := td.tail_getLast?_ne_blank }
  | .left =>
      match td.u with
      | [] =>
          { u := []
            v := trimBlank none (g' :: td.v.tail)
            no_trailing_blank := trimBlank_getLast?_ne_blank none _ }
      | b :: u' =>
          { u := u'
            v := trimBlank none (b :: g' :: td.v.tail)
            no_trailing_blank := trimBlank_getLast?_ne_blank none _ }

private theorem tapeStep_right {Ns NTrk B : ℕ} (g' : SimSym Ns NTrk B)
    (td : TapeData Ns NTrk B) :
    tapeStep g' .right td =
      { u := g' :: td.u
        v := td.v.tail
        no_trailing_blank := td.tail_getLast?_ne_blank } :=
  rfl

private theorem tapeStep_left_of_u_nil {Ns NTrk B : ℕ} (g' : SimSym Ns NTrk B)
    {td : TapeData Ns NTrk B} (hu : td.u = []) :
    tapeStep g' .left td =
      { u := []
        v := trimBlank none (g' :: td.v.tail)
        no_trailing_blank := trimBlank_getLast?_ne_blank none _ } := by
  rcases td with ⟨u, v, hnb⟩
  dsimp only at hu
  subst hu
  rfl

private theorem tapeStep_left_of_u_cons {Ns NTrk B : ℕ} (g' b : SimSym Ns NTrk B)
    (u' : List (SimSym Ns NTrk B)) {td : TapeData Ns NTrk B} (hu : td.u = b :: u') :
    tapeStep g' .left td =
      { u := u'
        v := trimBlank none (b :: g' :: td.v.tail)
        no_trailing_blank := trimBlank_getLast?_ne_blank none _ } := by
  rcases td with ⟨u, v, hnb⟩
  dsimp only at hu
  subst hu
  rfl

/-- Composable finite-state Turing submachine over `SimSym Ns NTrk B` with exit value `Out`. -/
structure SubTM (Ns NTrk B : ℕ) (Out : Type) where
  /-- Control state type. -/
  State : Type
  /-- Finiteness of `State`. -/
  [stateFintype : Fintype State]
  /-- Decidable equality on `State`. -/
  [stateDecEq : DecidableEq State]
  /-- Entry control state. -/
  entry : State
  /-- Local transition function returning `inl s'` (continue) or `inr o` (exit with `o`). -/
  step : State → SimSym Ns NTrk B → (State ⊕ Out) × SimSym Ns NTrk B × Turing.Dir

attribute [local instance] SubTM.stateFintype SubTM.stateDecEq

/-- Single-step relation of a `SubTM`. -/
inductive SubTM.Step {Ns NTrk B : ℕ} {Out : Type} (m : SubTM Ns NTrk B Out) :
    (m.State ⊕ Out) × TapeData Ns NTrk B → (m.State ⊕ Out) × TapeData Ns NTrk B → Prop
  | mk (s : m.State) (td : TapeData Ns NTrk B) :
      m.Step (Sum.inl s, td) ((m.step s td.scanned).1,
        tapeStep (m.step s td.scanned).2.1 (m.step s td.scanned).2.2 td)

private theorem SubTM.Step.of_eq {Ns NTrk B : ℕ} {Out : Type}
    (m : SubTM Ns NTrk B Out) (s : m.State) (td td' : TapeData Ns NTrk B)
    (q' : m.State ⊕ Out) (g' : SimSym Ns NTrk B) (d : Turing.Dir)
    (hstep : m.step s td.scanned = (q', g', d))
    (htd : tapeStep g' d td = td') :
    m.Step (Sum.inl s, td) (q', td') := by
  have h := SubTM.Step.mk (m := m) s td
  rw [hstep, htd] at h
  exact h

private theorem SubTM.step_inl_eq {Ns NTrk B : ℕ} {Out : Type}
    (m : SubTM Ns NTrk B Out) {s : m.State} {td : TapeData Ns NTrk B}
    {c : (m.State ⊕ Out) × TapeData Ns NTrk B}
    (h : m.Step (Sum.inl s, td) c) :
    c = ((m.step s td.scanned).1,
      tapeStep (m.step s td.scanned).2.1 (m.step s td.scanned).2.2 td) := by
  cases h
  rfl

/-- Multi-step execution of a `SubTM`. -/
@[expose]
def SubTM.Yields {Ns NTrk B : ℕ} {Out : Type} (m : SubTM Ns NTrk B Out) (n : ℕ)
    (c₁ c₂ : (m.State ⊕ Out) × TapeData Ns NTrk B) : Prop :=
  Relation.RelatesInSteps m.Step c₁ c₂ n

private theorem SubTM.not_step_inr {Ns NTrk B : ℕ} {Out : Type} (m : SubTM Ns NTrk B Out)
    (o : Out) (td : TapeData Ns NTrk B) (c' : (m.State ⊕ Out) × TapeData Ns NTrk B) :
    ¬ m.Step (Sum.inr o, td) c' := by
  intro h
  cases h

private theorem SubTM.yields_inr_iff {Ns NTrk B : ℕ} {Out : Type} (m : SubTM Ns NTrk B Out)
    {n : ℕ} {o : Out} {td : TapeData Ns NTrk B} {c' : (m.State ⊕ Out) × TapeData Ns NTrk B}
    (h : m.Yields n (Sum.inr o, td) c') :
    n = 0 ∧ c' = (Sum.inr o, td) := by
  cases n with
  | zero => exact ⟨rfl, h.zero.symm⟩
  | succ k =>
    rcases h.succ' with ⟨_, hstep, _⟩
    exact False.elim (m.not_step_inr o td _ hstep)

/-- Transitivity of `SubTM.Yields`. -/
theorem SubTM.Yields.trans {Ns NTrk B : ℕ} {Out : Type} {m : SubTM Ns NTrk B Out}
    {n₁ n₂ : ℕ} {c₁ c₂ c₃ : (m.State ⊕ Out) × TapeData Ns NTrk B}
    (h₁ : m.Yields n₁ c₁ c₂) (h₂ : m.Yields n₂ c₂ c₃) :
    m.Yields (n₁ + n₂) c₁ c₃ :=
  Relation.RelatesInSteps.trans h₁ h₂

/-- Sequential composition `m₁ >>= m₂` of `SubTM`s with zero transition-step overhead. -/
@[expose]
def SubTM.bind {Ns NTrk B : ℕ} {Out₁ Out₂ : Type} [Fintype Out₁] [DecidableEq Out₁]
    (m₁ : SubTM Ns NTrk B Out₁) (m₂ : Out₁ → SubTM Ns NTrk B Out₂) : SubTM Ns NTrk B Out₂ where
  State := m₁.State ⊕ Σ o : Out₁, (m₂ o).State
  entry := Sum.inl m₁.entry
  step st g :=
    match st with
    | Sum.inl s₁ =>
        let r := m₁.step s₁ g
        match r.1 with
        | Sum.inl s₁' => (Sum.inl (Sum.inl s₁'), r.2.1, r.2.2)
        | Sum.inr o => (Sum.inl (Sum.inr ⟨o, (m₂ o).entry⟩), r.2.1, r.2.2)
    | Sum.inr ⟨o, s₂⟩ =>
        let r := (m₂ o).step s₂ g
        match r.1 with
        | Sum.inl s₂' => (Sum.inl (Sum.inr ⟨o, s₂'⟩), r.2.1, r.2.2)
        | Sum.inr o₂ => (Sum.inr o₂, r.2.1, r.2.2)

private theorem SubTM.bind_yields_left {Ns NTrk B : ℕ} {Out₁ Out₂ : Type}
    [Fintype Out₁] [DecidableEq Out₁]
    (m₁ : SubTM Ns NTrk B Out₁) (m₂ : Out₁ → SubTM Ns NTrk B Out₂)
    {n : ℕ} {s₁ : m₁.State} {td₀ td₁ : TapeData Ns NTrk B} {o₁ : Out₁}
    (h : m₁.Yields n (Sum.inl s₁, td₀) (Sum.inr o₁, td₁)) :
    (m₁.bind m₂).Yields n (Sum.inl (Sum.inl s₁), td₀)
      (Sum.inl (Sum.inr ⟨o₁, (m₂ o₁).entry⟩), td₁) := by
  induction n generalizing s₁ td₀ with
  | zero => cases h.zero
  | succ k ih =>
    rcases h.succ' with ⟨c, hstep, hrest⟩
    rw [m₁.step_inl_eq hstep] at hrest
    rcases hr : m₁.step s₁ td₀.scanned with ⟨q₁, g', d⟩
    rw [hr] at hrest
    cases q₁ with
    | inl s₁' =>
      have hstep' : (m₁.bind m₂).Step (Sum.inl (Sum.inl s₁), td₀)
          (Sum.inl (Sum.inl s₁'), tapeStep g' d td₀) :=
        SubTM.Step.of_eq (m₁.bind m₂) (Sum.inl s₁) td₀ _ _ g' d
          (by simp [SubTM.bind, hr]) rfl
      exact (ih hrest).head _ _ _ k hstep'
    | inr o' =>
      rcases m₁.yields_inr_iff hrest with ⟨rfl, hEq⟩
      injection hEq with hSum htd
      injection hSum with ho
      subst ho
      have hstep' : (m₁.bind m₂).Step (Sum.inl (Sum.inl s₁), td₀)
          (Sum.inl (Sum.inr ⟨o₁, (m₂ o₁).entry⟩), td₁) :=
        SubTM.Step.of_eq (m₁.bind m₂) (Sum.inl s₁) td₀ _ _ g' d
          (by simp [SubTM.bind, hr]) htd.symm
      exact Relation.RelatesInSteps.single hstep'

private theorem SubTM.bind_yields_right {Ns NTrk B : ℕ} {Out₁ Out₂ : Type}
    [Fintype Out₁] [DecidableEq Out₁]
    (m₁ : SubTM Ns NTrk B Out₁) (m₂ : Out₁ → SubTM Ns NTrk B Out₂) (o₁ : Out₁)
    {n : ℕ} {c₁ c₂ : ((m₂ o₁).State ⊕ Out₂) × TapeData Ns NTrk B}
    (h : (m₂ o₁).Yields n c₁ c₂) :
    let lift : ((m₂ o₁).State ⊕ Out₂) × TapeData Ns NTrk B →
        ((m₁.bind m₂).State ⊕ Out₂) × TapeData Ns NTrk B :=
      fun ⟨q, td⟩ ↦ (match q with | Sum.inl s => Sum.inl (Sum.inr ⟨o₁, s⟩) | Sum.inr o => Sum.inr o,
        td)
    (m₁.bind m₂).Yields n (lift c₁) (lift c₂) := by
  intro lift
  refine Relation.RelatesInSteps.map lift (fun a b hab ↦ ?_) h
  cases hab with
  | mk s₂ td =>
    rcases hr : (m₂ o₁).step s₂ td.scanned with ⟨q₂, g', d⟩
    dsimp only [lift]
    cases q₂ <;>
      exact SubTM.Step.of_eq (m₁.bind m₂) (Sum.inr ⟨o₁, s₂⟩) td _ _ g' d
        (by simp [SubTM.bind, hr]) rfl

/-- Composition rule for `SubTM.Yields` across `SubTM.bind`. -/
theorem SubTM.Yields.bind {Ns NTrk B : ℕ} {Out₁ Out₂ : Type}
    [Fintype Out₁] [DecidableEq Out₁]
    {m₁ : SubTM Ns NTrk B Out₁} {m₂ : Out₁ → SubTM Ns NTrk B Out₂}
    {n₁ n₂ : ℕ} {td₀ td₁ td₂ : TapeData Ns NTrk B} {o₁ : Out₁} {o₂ : Out₂}
    (h₁ : m₁.Yields n₁ (Sum.inl m₁.entry, td₀) (Sum.inr o₁, td₁))
    (h₂ : (m₂ o₁).Yields n₂ (Sum.inl (m₂ o₁).entry, td₁) (Sum.inr o₂, td₂)) :
    (m₁.bind m₂).Yields (n₁ + n₂) (Sum.inl (m₁.bind m₂).entry, td₀) (Sum.inr o₂, td₂) :=
  Relation.RelatesInSteps.trans (SubTM.bind_yields_left m₁ m₂ h₁)
    (SubTM.bind_yields_right m₁ m₂ o₁ h₂)

/-- `whileLoop body` repeats `body` while it exits with `true` and terminates when it exits with
`false`. -/
@[expose]
def SubTM.whileLoop {Ns NTrk B : ℕ} (body : SubTM Ns NTrk B Bool) : SubTM Ns NTrk B Unit where
  State := body.State
  entry := body.entry
  step s g :=
    let r := body.step s g
    match r.1 with
    | Sum.inl s' => (Sum.inl s', r.2.1, r.2.2)
    | Sum.inr true => (Sum.inl body.entry, r.2.1, r.2.2)
    | Sum.inr false => (Sum.inr (), r.2.1, r.2.2)

/-- One continuing iteration (`true`) of `SubTM.whileLoop`. -/
theorem SubTM.whileLoop_continue {Ns NTrk B : ℕ} {body : SubTM Ns NTrk B Bool}
    {n : ℕ} {s : body.State} {td₀ td₁ : TapeData Ns NTrk B}
    (h : body.Yields n (Sum.inl s, td₀) (Sum.inr true, td₁)) :
    (SubTM.whileLoop body).Yields n (Sum.inl s, td₀) (Sum.inl body.entry, td₁) := by
  induction n generalizing s td₀ with
  | zero => cases h.zero
  | succ k ih =>
    rcases h.succ' with ⟨c, hstep, hrest⟩
    rw [body.step_inl_eq hstep] at hrest
    rcases hr : body.step s td₀.scanned with ⟨q, g', d⟩
    rw [hr] at hrest
    rcases q with s' | (_ | _)
    · have hstep' : (SubTM.whileLoop body).Step (Sum.inl s, td₀)
          (Sum.inl s', tapeStep g' d td₀) :=
        SubTM.Step.of_eq (SubTM.whileLoop body) s td₀ _ _ g' d
          (by simp [SubTM.whileLoop, hr]) rfl
      exact (ih hrest).head _ _ _ k hstep'
    · rcases body.yields_inr_iff hrest with ⟨_, hEq⟩
      cases hEq
    · rcases body.yields_inr_iff hrest with ⟨rfl, hEq⟩
      injection hEq with _ htd
      have hstep' : (SubTM.whileLoop body).Step (Sum.inl s, td₀)
          (Sum.inl body.entry, td₁) :=
        SubTM.Step.of_eq (SubTM.whileLoop body) s td₀ _ _ g' d
          (by simp [SubTM.whileLoop, hr]) htd.symm
      exact Relation.RelatesInSteps.single hstep'

/-- Exiting iteration (`false`) of `SubTM.whileLoop`. -/
theorem SubTM.whileLoop_exit {Ns NTrk B : ℕ} {body : SubTM Ns NTrk B Bool}
    {n : ℕ} {s : body.State} {td₀ td₁ : TapeData Ns NTrk B}
    (h : body.Yields n (Sum.inl s, td₀) (Sum.inr false, td₁)) :
    (SubTM.whileLoop body).Yields n (Sum.inl s, td₀) (Sum.inr (), td₁) := by
  induction n generalizing s td₀ with
  | zero => cases h.zero
  | succ k ih =>
    rcases h.succ' with ⟨c, hstep, hrest⟩
    rw [body.step_inl_eq hstep] at hrest
    rcases hr : body.step s td₀.scanned with ⟨q, g', d⟩
    rw [hr] at hrest
    rcases q with s' | (_ | _)
    · have hstep' : (SubTM.whileLoop body).Step (Sum.inl s, td₀)
          (Sum.inl s', tapeStep g' d td₀) :=
        SubTM.Step.of_eq (SubTM.whileLoop body) s td₀ _ _ g' d
          (by simp [SubTM.whileLoop, hr]) rfl
      exact (ih hrest).head _ _ _ k hstep'
    · rcases body.yields_inr_iff hrest with ⟨rfl, hEq⟩
      injection hEq with _ htd
      have hstep' : (SubTM.whileLoop body).Step (Sum.inl s, td₀)
          (Sum.inr (), td₁) :=
        SubTM.Step.of_eq (SubTM.whileLoop body) s td₀ _ _ g' d
          (by simp [SubTM.whileLoop, hr]) htd.symm
      exact Relation.RelatesInSteps.single hstep'
    · rcases body.yields_inr_iff hrest with ⟨_, hEq⟩
      cases hEq

/-- Input/output `TapeData` corresponding to a word `w : List Sym` under `enc`. -/
@[expose]
def wordTapeData {Sym : Type*} [Fintype Sym] (enc : Encoding Sym) (NTrk B : ℕ)
    (w : List Sym) : TapeData (Fintype.card Sym) NTrk B where
  u := []
  v := w.map (fun a ↦ some (Sum.inl (enc a)))
  no_trailing_blank := by
    induction w with
    | nil => simp
    | cons a tl ih =>
      cases tl with
      | nil => simp
      | cons _ _ => simpa using ih

/-- Wrap a top-level `SubTM (Fintype.card Sym) NTrk B Unit` into a concrete `TuringMachine Sym`. -/
@[expose]
def SubTM.toTM {Sym : Type*} [Fintype Sym] (enc : Encoding Sym) {NTrk B : ℕ}
    (topM : SubTM (Fintype.card Sym) NTrk B Unit) : TuringMachine Sym where
  Q := topM.State ⊕ Unit
  q0 := Sum.inl topM.entry
  qHalt := Sum.inr ()
  Γ := SimSym (Fintype.card Sym) NTrk B
  blank := none
  embedSigma :=
    { toFun := fun a ↦ some (Sum.inl (enc a))
      inj' := fun _ _ h ↦ enc.injective (Sum.inl.inj (Option.some.inj h)) }
  embedSigma_ne_blank := fun _ ↦ Option.some_ne_none _
  δ := fun ⟨q, hq⟩ g ↦
    match q, hq with
    | Sum.inl s, _ => topM.step s g
    | Sum.inr (), h => False.elim (h rfl)

/-- Lift a `SubTM.Yields` execution from `wordTapeData enc NTrk B w` to `wordTapeData enc NTrk B y`
directly into `TuringMachine.YieldsIn` from `startCfg w` to `haltOutputCfg y`. -/
theorem SubTM.toTM_yieldsIn_word {Sym : Type*} [Fintype Sym] (enc : Encoding Sym) {NTrk B : ℕ}
    (topM : SubTM (Fintype.card Sym) NTrk B Unit) {n : ℕ} {w y : List Sym}
    (h : topM.Yields n (Sum.inl topM.entry, wordTapeData enc NTrk B w)
      (Sum.inr (), wordTapeData enc NTrk B y)) :
    (topM.toTM enc).YieldsIn n ((topM.toTM enc).startCfg w)
      ((topM.toTM enc).haltOutputCfg y) := by
  let M := topM.toTM enc
  let toCfg : (topM.State ⊕ Unit) × TapeData (Fintype.card Sym) NTrk B → TMCfg M :=
    fun ⟨q, td⟩ ↦ { u := td.u, q := q, v := td.v, no_trailing_blank := td.no_trailing_blank }
  have hmap : M.YieldsIn n (toCfg (Sum.inl topM.entry, wordTapeData enc NTrk B w))
      (toCfg (Sum.inr (), wordTapeData enc NTrk B y)) := by
    refine Relation.RelatesInSteps.map toCfg (fun a b hab ↦ ?_) h
    cases hab with
    | mk s td =>
      have hq : (toCfg (Sum.inl s, td)).q ≠ M.qHalt := by intro h0; cases h0
      have hδ : M.δ ⟨(toCfg (Sum.inl s, td)).q, hq⟩ (toCfg (Sum.inl s, td)).scanned =
          topM.step s td.scanned := rfl
      cases hd : (topM.step s td.scanned).2.2 with
      | right =>
        have hδ' : M.δ ⟨(toCfg (Sum.inl s, td)).q, hq⟩ (toCfg (Sum.inl s, td)).scanned =
            ((topM.step s td.scanned).1, (topM.step s td.scanned).2.1, .right) := by
          rw [hδ, ← hd]
        refine Eq.mp ?_ (TuringMachine.Step.mk_right M hq hδ')
        congr 1
      | left =>
        have hδ' : M.δ ⟨(toCfg (Sum.inl s, td)).q, hq⟩ (toCfg (Sum.inl s, td)).scanned =
            ((topM.step s td.scanned).1, (topM.step s td.scanned).2.1, .left) := by
          rw [hδ, ← hd]
        cases hu : td.u with
        | nil =>
          refine Eq.mp ?_ (TuringMachine.Step.mk_left_nil M hq hu hδ')
          congr 1; apply TMCfg.ext
          · dsimp only [M, SubTM.toTM, toCfg]; rw [tapeStep_left_of_u_nil _ hu]
          · rfl
          · dsimp only [M, SubTM.toTM, toCfg]; rw [tapeStep_left_of_u_nil _ hu]; rfl
        | cons b u' =>
          refine Eq.mp ?_ (TuringMachine.Step.mk_left_cons M hq hu hδ')
          congr 1; apply TMCfg.ext
          · dsimp only [M, SubTM.toTM, toCfg]; rw [tapeStep_left_of_u_cons _ b u' hu]
          · rfl
          · dsimp only [M, SubTM.toTM, toCfg]; rw [tapeStep_left_of_u_cons _ b u' hu]; rfl
  have hstart : toCfg (Sum.inl topM.entry, wordTapeData enc NTrk B w) = M.startCfg w := by
    apply TMCfg.ext <;> rfl
  have hhalt : toCfg (Sum.inr (), wordTapeData enc NTrk B y) = M.haltOutputCfg y := by
    apply TMCfg.ext <;> rfl
  rw [hstart, hhalt] at hmap
  exact hmap

/-! ## 2. Multi-Track Tape Invariant and Bounded Primitive Operations -/

/-- Cell at index `idx` of a multi-track tape representing track stacks `S` (top at `idx = 0`). -/
@[expose]
def cellAt (Ns : ℕ) {NTrk B : ℕ} (S : Fin NTrk → List (Fin B)) (idx : ℕ) : SimSym Ns NTrk B :=
  mkCell Ns (idx == 0) (fun t ↦ (S t)[idx]?)

/-- Contiguous slice `[cellAt S start, ..., cellAt S (start + len - 1)]` of multi-track cells. -/
@[expose]
def tapeRange (Ns : ℕ) {NTrk B : ℕ} (S : Fin NTrk → List (Fin B)) (start : ℕ) :
    ℕ → List (SimSym Ns NTrk B)
  | 0 => []
  | len + 1 => cellAt Ns S start :: tapeRange Ns S (start + 1) len

private theorem tapeRange_append (Ns : ℕ) {NTrk B : ℕ} (S : Fin NTrk → List (Fin B))
    (start m n : ℕ) :
    tapeRange Ns S start (m + n) = tapeRange Ns S start m ++ tapeRange Ns S (start + m) n := by
  induction m generalizing start with
  | zero => simp [tapeRange]
  | succ m ih =>
    rw [Nat.succ_add, tapeRange, tapeRange, List.cons_append, ih (start + 1)]
    have h : start + 1 + m = start + (m + 1) := by omega
    rw [h]

private theorem reverse_tapeRange_succ (Ns : ℕ) {NTrk B : ℕ}
    (S : Fin NTrk → List (Fin B)) (k : ℕ) :
    (tapeRange Ns S 0 (k + 1)).reverse =
      cellAt Ns S k :: (tapeRange Ns S 0 k).reverse := by
  rw [tapeRange_append Ns S 0 k 1, zero_add, List.reverse_append]
  rfl

private theorem tapeRange_ne_none (Ns : ℕ) {NTrk B : ℕ} (S : Fin NTrk → List (Fin B))
    (start len : ℕ) :
    ∀ g ∈ tapeRange Ns S start len, g ≠ none := by
  induction len generalizing start with
  | zero => intro _ h; cases h
  | succ len ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | htl
    · exact mkCell_ne_none _ _ _
    · exact ih (start + 1) g htl

theorem tapeRange_getLast?_ne_none (Ns : ℕ) {NTrk B : ℕ} (S : Fin NTrk → List (Fin B))
    (start len : ℕ) :
    (tapeRange Ns S start len).getLast? ≠ some none := by
  cases h : (tapeRange Ns S start len).getLast? with
  | none => simp
  | some g =>
    simp only [ne_eq, Option.some.injEq]
    exact tapeRange_ne_none Ns S start len g (List.mem_of_getLast? h)

private theorem cons_getLast?_ne_none {Ns NTrk B : ℕ} {g : SimSym Ns NTrk B} (hg : g ≠ none)
    {l : List (SimSym Ns NTrk B)} (hl : l.getLast? ≠ some none) :
    (g :: l).getLast? ≠ some none := by
  cases l with
  | nil => simpa using hg
  | cons _ _ => simpa using hl

private theorem yields_readonly_right {Ns NTrk B : ℕ} {Out : Type}
    (m : SubTM Ns NTrk B Out) (s : m.State) (S : Fin NTrk → List (Fin B))
    (hstep : ∀ k : ℕ, m.step s (cellAt Ns S k) = (Sum.inl s, cellAt Ns S k, .right))
    (len k : ℕ) :
    m.Yields len
      (Sum.inl s,
        { u := (tapeRange Ns S 0 k).reverse
          v := tapeRange Ns S k len
          no_trailing_blank := tapeRange_getLast?_ne_none Ns S k len })
      (Sum.inl s,
        { u := (tapeRange Ns S 0 (k + len)).reverse
          v := []
          no_trailing_blank := by simp }) := by
  induction len generalizing k with
  | zero =>
    have hEq :
        ({ u := (tapeRange Ns S 0 k).reverse
           v := tapeRange Ns S k 0
           no_trailing_blank := tapeRange_getLast?_ne_none Ns S k 0 } : TapeData Ns NTrk B) =
        { u := (tapeRange Ns S 0 (k + 0)).reverse, v := [], no_trailing_blank := by simp } := by
      apply TapeData.ext <;> simp [tapeRange]
    rw [hEq]
    exact Relation.RelatesInSteps.refl _
  | succ len ih =>
    let td : TapeData Ns NTrk B :=
      { u := (tapeRange Ns S 0 k).reverse
        v := tapeRange Ns S k (len + 1)
        no_trailing_blank := tapeRange_getLast?_ne_none Ns S k (len + 1) }
    let td' : TapeData Ns NTrk B :=
      { u := (tapeRange Ns S 0 (k + 1)).reverse
        v := tapeRange Ns S (k + 1) len
        no_trailing_blank := tapeRange_getLast?_ne_none Ns S (k + 1) len }
    have hsc : td.scanned = cellAt Ns S k := rfl
    have htd : tapeStep (cellAt Ns S k) .right td = td' := by
      rw [tapeStep_right]
      refine TapeData.ext ?_ rfl
      simp [td, td', reverse_tapeRange_succ]
    have hs1 := SubTM.Step.of_eq m s td td' (Sum.inl s) (cellAt Ns S k) .right (hsc ▸ hstep k) htd
    have hih := ih (k + 1)
    have hk : k + 1 + len = k + (len + 1) := by omega
    rw [hk] at hih
    exact hih.head _ _ _ len hs1

private theorem tapeStep_none_left_at_end (Ns : ℕ) {NTrk B : ℕ}
    (S : Fin NTrk → List (Fin B)) (Lpred : ℕ) :
    tapeStep none .left
      { u := (tapeRange Ns S 0 (Lpred + 1)).reverse
        v := []
        no_trailing_blank := by simp } =
      { u := (tapeRange Ns S 0 Lpred).reverse
        v := [cellAt Ns S Lpred]
        no_trailing_blank := by simp [cellAt] } := by
  rw [tapeStep_left_of_u_cons _ _ _ (reverse_tapeRange_succ Ns S Lpred)]
  apply TapeData.ext
  · rfl
  · dsimp only [List.tail_nil]
    rw [trimBlank_cons_of_ne (by simp [cellAt]),
      show ([none] : List (SimSym Ns NTrk B)) = List.replicate 1 none from rfl,
      trimBlank_replicate]

private theorem trimBlank_tapeRange (Ns : ℕ) {NTrk B : ℕ} (S : Fin NTrk → List (Fin B))
    (start len : ℕ) :
    trimBlank (none : SimSym Ns NTrk B) (tapeRange Ns S start len) = tapeRange Ns S start len :=
  trimBlank_eq_self_of_forall_ne (tapeRange_ne_none Ns S start len)

/-- Canonical `TapeData` at head position `0` representing tracks `S` over `L` allocated cells. -/
@[expose]
def tracksTape (Ns : ℕ) {NTrk B : ℕ} (S : Fin NTrk → List (Fin B)) (L : ℕ) :
    TapeData Ns NTrk B where
  u := []
  v := tapeRange Ns S 0 L
  no_trailing_blank := tapeRange_getLast?_ne_none Ns S 0 L

/-- Well-formedness of `(S, L)`: `1 ≤ L` and every track stack has length `≤ L`. -/
@[expose]
def TracksWF {NTrk B : ℕ} (S : Fin NTrk → List (Fin B)) (L : ℕ) : Prop :=
  1 ≤ L ∧ ∀ t : Fin NTrk, (S t).length ≤ L

/-- Uniform polynomial-time composability contract: starting from `(S₁, L₁)` (`TracksWF S₁ L₁`),
`m` finishes at `(o, S₂, L₂)` (`TracksWF S₂ L₂`) with `L₂ ≤ L₁ + P` within
`P * (2 * (L₁ + P) + 1)` steps. -/
@[expose]
def BoundedTrackRun {Ns NTrk B : ℕ} {Out : Type} (m : SubTM Ns NTrk B Out) (P : ℕ)
    (S₁ : Fin NTrk → List (Fin B)) (L₁ : ℕ) (o : Out) (S₂ : Fin NTrk → List (Fin B)) : Prop :=
  TracksWF S₁ L₁ →
    ∃ (L₂ : ℕ) (steps : ℕ),
      TracksWF S₂ L₂ ∧
      L₂ ≤ L₁ + P ∧
      steps ≤ P * (2 * (L₁ + P) + 1) ∧
      m.Yields steps (Sum.inl m.entry, tracksTape Ns S₁ L₁) (Sum.inr o, tracksTape Ns S₂ L₂)

/-- Monotonicity of `BoundedTrackRun` in the primitive budget `P ≤ P'`. -/
theorem BoundedTrackRun.mono {Ns NTrk B : ℕ} {Out : Type} {m : SubTM Ns NTrk B Out}
    {P P' : ℕ} {S₁ S₂ : Fin NTrk → List (Fin B)} {L₁ : ℕ} {o : Out}
    (h : BoundedTrackRun (Ns := Ns) m P S₁ L₁ o S₂) (hP : P ≤ P') :
    BoundedTrackRun (Ns := Ns) m P' S₁ L₁ o S₂ := by
  intro hwf
  rcases h hwf with ⟨L₂, steps, hwf₂, hL₂, hst, hy⟩
  refine ⟨L₂, steps, hwf₂, by omega, ?_, hy⟩
  have h1 : 2 * (L₁ + P) + 1 ≤ 2 * (L₁ + P') + 1 := by omega
  exact hst.trans (Nat.mul_le_mul hP h1)

/-- Additive composition of `BoundedTrackRun` across `SubTM.bind` (`P = P₁ + P₂`). -/
theorem BoundedTrackRun.bind {Ns NTrk B : ℕ} {Out₁ Out₂ : Type}
    [Fintype Out₁] [DecidableEq Out₁]
    {m₁ : SubTM Ns NTrk B Out₁} {m₂ : Out₁ → SubTM Ns NTrk B Out₂}
    {P₁ P₂ : ℕ} {S₁ S₂ S₃ : Fin NTrk → List (Fin B)} {L₁ : ℕ} {o₁ : Out₁} {o₂ : Out₂}
    (h₁ : BoundedTrackRun (Ns := Ns) m₁ P₁ S₁ L₁ o₁ S₂)
    (h₂ : ∀ L₂, BoundedTrackRun (Ns := Ns) (m₂ o₁) P₂ S₂ L₂ o₂ S₃) :
    BoundedTrackRun (Ns := Ns) (m₁.bind m₂) (P₁ + P₂) S₁ L₁ o₂ S₃ := by
  intro hwf₁
  rcases h₁ hwf₁ with ⟨L₂, st₁, hwf₂, hL₂, hst₁, hy₁⟩
  rcases h₂ L₂ hwf₂ with ⟨L₃, st₂, hwf₃, hL₃, hst₂, hy₂⟩
  refine ⟨L₃, st₁ + st₂, hwf₃, by omega, ?_, hy₁.bind hy₂⟩
  have hb₁ : st₁ ≤ P₁ * (2 * (L₁ + (P₁ + P₂)) + 1) :=
    hst₁.trans (Nat.mul_le_mul_left P₁ (by omega))
  have hb₂ : st₂ ≤ P₂ * (2 * (L₁ + (P₁ + P₂)) + 1) :=
    hst₂.trans (Nat.mul_le_mul_left P₂ (by omega))
  calc st₁ + st₂
      ≤ P₁ * (2 * (L₁ + (P₁ + P₂)) + 1) + P₂ * (2 * (L₁ + (P₁ + P₂)) + 1) :=
        Nat.add_le_add hb₁ hb₂
    _ = (P₁ + P₂) * (2 * (L₁ + (P₁ + P₂)) + 1) := (Nat.add_mul _ _ _).symm

/-- Additive composition of `BoundedTrackRun` with budget slack `P₁ + P₂ ≤ P`. -/
theorem BoundedTrackRun.bind_le {Ns NTrk B : ℕ} {Out₁ Out₂ : Type}
    [Fintype Out₁] [DecidableEq Out₁]
    {m₁ : SubTM Ns NTrk B Out₁} {m₂ : Out₁ → SubTM Ns NTrk B Out₂}
    {P₁ P₂ P : ℕ} {S₁ S₂ S₃ : Fin NTrk → List (Fin B)} {L₁ : ℕ} {o₁ : Out₁} {o₂ : Out₂}
    (h₁ : BoundedTrackRun (Ns := Ns) m₁ P₁ S₁ L₁ o₁ S₂)
    (h₂ : ∀ L₂, BoundedTrackRun (Ns := Ns) (m₂ o₁) P₂ S₂ L₂ o₂ S₃)
    (hP : P₁ + P₂ ≤ P := by omega) :
    BoundedTrackRun (Ns := Ns) (m₁.bind m₂) P S₁ L₁ o₂ S₃ :=
  (h₁.bind h₂).mono hP

/-- 1-step `noop` submachine clamping `.left` at cell `0`. -/
@[expose]
def SubTM.noop (Ns NTrk B : ℕ) : SubTM Ns NTrk B Unit where
  State := Unit
  entry := ()
  step _ g := (Sum.inr (), g, .left)

theorem noop_bounded (Ns : ℕ) {NTrk B : ℕ} (S : Fin NTrk → List (Fin B)) (L : ℕ) :
    BoundedTrackRun (SubTM.noop Ns NTrk B) 1 S L () S := by
  rintro ⟨hL, hlen⟩
  refine ⟨L, 1, ⟨hL, hlen⟩, by omega, by omega, ?_⟩
  rcases Nat.exists_eq_add_of_le' hL with ⟨k, rfl⟩
  have htd : tapeStep ((tracksTape Ns S (k + 1)).scanned) .left (tracksTape Ns S (k + 1)) =
      tracksTape Ns S (k + 1) := by
    rw [tapeStep_left_of_u_nil _ rfl]
    apply TapeData.ext
    · rfl
    · exact trimBlank_tapeRange Ns S 0 (k + 1)
  exact Relation.RelatesInSteps.single
    (SubTM.Step.of_eq (SubTM.noop Ns NTrk B) () (tracksTape Ns S (k + 1)) _ _ _ .left rfl htd)

/-- 1-step `returnVal` submachine returning `o : Out` without modifying tracks. -/
@[expose]
def returnVal (Ns NTrk B : ℕ) {Out : Type} (o : Out) : SubTM Ns NTrk B Out where
  State := Unit
  entry := ()
  step _ g := (Sum.inr o, g, .left)

theorem returnVal_bounded (Ns : ℕ) {NTrk B : ℕ} {Out : Type} (o : Out)
    (S : Fin NTrk → List (Fin B)) (L : ℕ) :
    BoundedTrackRun (returnVal Ns NTrk B o) 1 S L o S := by
  rintro ⟨hL, hlen⟩
  refine ⟨L, 1, ⟨hL, hlen⟩, by omega, by omega, ?_⟩
  rcases Nat.exists_eq_add_of_le' hL with ⟨k, rfl⟩
  have htd : tapeStep ((tracksTape Ns S (k + 1)).scanned) .left (tracksTape Ns S (k + 1)) =
      tracksTape Ns S (k + 1) := by
    rw [tapeStep_left_of_u_nil _ rfl]
    apply TapeData.ext
    · rfl
    · exact trimBlank_tapeRange Ns S 0 (k + 1)
  exact Relation.RelatesInSteps.single
    (SubTM.Step.of_eq (returnVal Ns NTrk B o) () (tracksTape Ns S (k + 1)) _ _ _ .left rfl htd)

/-- Push `val : Fin B` onto track `trk`, shifting `S trk` right by `1` cell and extending `L` to
`L + 1`. -/
@[expose]
def rawPush (Ns : ℕ) {NTrk B : ℕ} (trk : Fin NTrk) (val : Fin B) : SubTM Ns NTrk B Unit where
  State := Option (Fin B) ⊕ Unit
  entry := Sum.inl (some val)
  step st g :=
    match st with
    | Sum.inl prev =>
        match g with
        | some (Sum.inr (orig, trks)) =>
            (Sum.inl (Sum.inl (trks trk)),
              mkCell Ns orig (Function.update trks trk prev), .right)
        | _ =>
            (Sum.inl (Sum.inr ()),
              mkCell Ns false (Function.update (fun _ ↦ none) trk prev), .left)
    | Sum.inr () =>
        match g with
        | some (Sum.inr (false, trks)) =>
            (Sum.inl (Sum.inr ()), mkCell Ns false trks, .left)
        | _ =>
            (Sum.inr (), g, .left)

theorem rawPush_bounded (Ns : ℕ) {NTrk B : ℕ} (trk : Fin NTrk) (val : Fin B)
    (S : Fin NTrk → List (Fin B)) (L : ℕ) :
    BoundedTrackRun (rawPush Ns trk val) 1 S L () (Function.update S trk (val :: S trk)) := by
  rintro ⟨hL, hlen⟩
  let S' := Function.update S trk (val :: S trk)
  have hwf' : TracksWF S' (L + 1) := by
    refine ⟨by omega, fun t ↦ ?_⟩
    by_cases ht : t = trk
    · subst ht; simp only [S', Function.update_self, List.length_cons]; have := hlen t; omega
    · simp only [S', Function.update_of_ne ht]; exact (hlen t).trans (Nat.le_succ L)
  refine ⟨L + 1, 2 * L + 1, hwf', le_rfl, by omega, ?_⟩
  have hcellEq : ∀ k : ℕ,
      Function.update (fun t ↦ (S t)[k]?) trk ((S' trk)[k]?) = fun t ↦ (S' t)[k]? := by
    intro k
    funext t
    by_cases ht : t = trk
    · subst ht; simp
    · simp [S', Function.update_of_ne ht]
  have hnextEq : ∀ k : ℕ, (S trk)[k]? = (S' trk)[k + 1]? := by
    intro k; simp [S']
  have hright : ∀ (m k : ℕ),
      let td : TapeData Ns NTrk B :=
        { u := (tapeRange Ns S' 0 k).reverse
          v := tapeRange Ns S k m
          no_trailing_blank := tapeRange_getLast?_ne_none Ns S k m }
      let tdEnd : TapeData Ns NTrk B :=
        { u := (tapeRange Ns S' 0 (k + m)).reverse
          v := []
          no_trailing_blank := by simp }
      (rawPush Ns trk val).Yields m (Sum.inl (Sum.inl ((S' trk)[k]?)), td)
        (Sum.inl (Sum.inl ((S' trk)[k + m]?)), tdEnd) := by
    intro m
    induction m with
    | zero =>
      intro k td tdEnd
      have hEq : td = tdEnd := by
        apply TapeData.ext
        · simp [td, tdEnd]
        · rfl
      have hk0 : k + 0 = k := Nat.add_zero k
      rw [hEq, hk0]
      exact Relation.RelatesInSteps.refl _
    | succ m ih =>
      intro k td tdEnd
      have hsc : td.scanned = cellAt Ns S k := rfl
      let tdNext : TapeData Ns NTrk B :=
        { u := (tapeRange Ns S' 0 (k + 1)).reverse
          v := tapeRange Ns S (k + 1) m
          no_trailing_blank := tapeRange_getLast?_ne_none Ns S (k + 1) m }
      have htd1 : tapeStep (cellAt Ns S' k) .right td = tdNext := by
        rw [tapeStep_right]
        apply TapeData.ext
        · simp [td, tdNext, reverse_tapeRange_succ]
        · rfl
      have hstep1 : (rawPush Ns trk val).Step (Sum.inl (Sum.inl ((S' trk)[k]?)), td)
          (Sum.inl (Sum.inl ((S' trk)[k + 1]?)), tdNext) :=
        SubTM.Step.of_eq (rawPush Ns trk val) (Sum.inl ((S' trk)[k]?)) td tdNext _
          (cellAt Ns S' k) .right
          (by simp [rawPush, hsc, cellAt, mkCell, hcellEq k, hnextEq k]) htd1
      have hih := ih (k + 1)
      have hk : k + 1 + m = k + (m + 1) := by omega
      rw [hk] at hih
      exact hih.head _ _ _ m hstep1
  rcases Nat.exists_eq_add_of_le' hL with ⟨Lpred, rfl⟩
  have hp1 := hright (Lpred + 1) 0
  have h0add : 0 + (Lpred + 1) = Lpred + 1 := Nat.zero_add _
  rw [h0add] at hp1
  have hS'0 : (S' trk)[0]? = some val := by simp [S']
  rw [hS'0] at hp1
  let tdAtEnd : TapeData Ns NTrk B :=
    { u := (tapeRange Ns S' 0 (Lpred + 1)).reverse, v := [], no_trailing_blank := by simp }
  have huSplit := reverse_tapeRange_succ Ns S' Lpred
  have hcellEnd :
      mkCell Ns false (Function.update (fun _ ↦ none) trk ((S' trk)[Lpred + 1]?)) =
        cellAt Ns S' (Lpred + 1) := by
    have hbeq : ((Lpred + 1) == 0) = false := by simp
    rw [cellAt, hbeq]; congr 1; funext t
    by_cases ht : t = trk
    · subst ht; simp
    · have hlt : (S' t).length ≤ Lpred + 1 := by
        simp only [S', Function.update_of_ne ht]; exact hlen t
      simp [Function.update_of_ne ht, List.getElem?_eq_none hlt]
  let tdRewStart : TapeData Ns NTrk B :=
    { u := (tapeRange Ns S' 0 Lpred).reverse
      v := tapeRange Ns S' Lpred 2
      no_trailing_blank := tapeRange_getLast?_ne_none Ns S' Lpred 2 }
  have hturn : (rawPush Ns trk val).Step
      (Sum.inl (Sum.inl ((S' trk)[Lpred + 1]?)), tdAtEnd)
      (Sum.inl (Sum.inr ()), tdRewStart) := by
    have hsc : tdAtEnd.scanned = none := rfl
    have htd : tapeStep (cellAt Ns S' (Lpred + 1)) .left tdAtEnd = tdRewStart := by
      rw [tapeStep_left_of_u_cons _ _ _ huSplit]
      refine TapeData.ext rfl ?_
      exact trimBlank_tapeRange Ns S' Lpred 2
    exact SubTM.Step.of_eq (rawPush Ns trk val) (Sum.inl ((S' trk)[Lpred + 1]?))
      tdAtEnd tdRewStart _ (cellAt Ns S' (Lpred + 1)) .left
      (by simp [rawPush, hsc, hcellEnd]) htd
  have hrew : ∀ (m : ℕ) (hm : m ≤ Lpred),
      let td : TapeData Ns NTrk B :=
        { u := (tapeRange Ns S' 0 m).reverse
          v := tapeRange Ns S' m (Lpred + 2 - m)
          no_trailing_blank := tapeRange_getLast?_ne_none Ns S' m (Lpred + 2 - m) }
      (rawPush Ns trk val).Yields (m + 1) (Sum.inl (Sum.inr ()), td)
        (Sum.inr (), tracksTape Ns S' (Lpred + 2)) := by
    intro m
    induction m with
    | zero =>
      intro _ td
      have hsc : td.scanned = cellAt Ns S' 0 := by simp [TapeData.scanned, td, tapeRange]
      have htd : tapeStep (cellAt Ns S' 0) .left td = tracksTape Ns S' (Lpred + 2) := by
        rw [tapeStep_left_of_u_nil _ (by simp [td, tapeRange])]
        refine TapeData.ext rfl ?_
        simp only [td, Nat.sub_zero, tapeRange, List.tail_cons, tracksTape]
        exact trimBlank_tapeRange Ns S' 0 (Lpred + 2)
      exact Relation.RelatesInSteps.single
        (SubTM.Step.of_eq (rawPush Ns trk val) (Sum.inr ()) td _ _ (cellAt Ns S' 0) .left
          (by simp [rawPush, hsc, cellAt, mkCell]) htd)
    | succ j ih =>
      intro hj td
      have hv : Lpred + 2 - (j + 1) = (Lpred - j) + 1 := by omega
      have hsc : td.scanned = cellAt Ns S' (j + 1) := by
        simp [TapeData.scanned, td, hv, tapeRange]
      let tdNext : TapeData Ns NTrk B :=
        { u := (tapeRange Ns S' 0 j).reverse
          v := tapeRange Ns S' j (Lpred + 2 - j)
          no_trailing_blank := tapeRange_getLast?_ne_none Ns S' j (Lpred + 2 - j) }
      have htd : tapeStep (cellAt Ns S' (j + 1)) .left td = tdNext := by
        rw [tapeStep_left_of_u_cons _ _ _ (reverse_tapeRange_succ Ns S' j)]
        refine TapeData.ext rfl ?_
        dsimp only [td, tdNext]
        rw [hv, tapeRange, List.tail_cons]
        have hv2 : Lpred + 2 - j = (Lpred - j) + 2 := by omega
        rw [hv2]
        exact trimBlank_tapeRange Ns S' j ((Lpred - j) + 2)
      have hstepJ : (rawPush Ns trk val).Step (Sum.inl (Sum.inr ()), td)
          (Sum.inl (Sum.inr ()), tdNext) :=
        SubTM.Step.of_eq (rawPush Ns trk val) (Sum.inr ()) td tdNext _
          (cellAt Ns S' (j + 1)) .left (by simp [rawPush, hsc, cellAt, mkCell]) htd
      exact (ih (Nat.le_of_succ_le hj)).head _ _ _ (j + 1) hstepJ
  have hp2 := hrew Lpred le_rfl
  have hrewEq :
      ({ u := (tapeRange Ns S' 0 Lpred).reverse
         v := tapeRange Ns S' Lpred (Lpred + 2 - Lpred)
         no_trailing_blank := tapeRange_getLast?_ne_none Ns S' Lpred (Lpred + 2 - Lpred) } :
        TapeData Ns NTrk B) = tdRewStart := by
    refine TapeData.ext rfl ?_; have h12 : Lpred + 2 - Lpred = 2 := by omega
    simp [h12, tdRewStart]
  rw [hrewEq] at hp2
  have hinitEq :
      ({ u := (tapeRange Ns S' 0 0).reverse
         v := tapeRange Ns S 0 (Lpred + 1)
         no_trailing_blank := tapeRange_getLast?_ne_none Ns S 0 (Lpred + 1) } :
        TapeData Ns NTrk B) = tracksTape Ns S (Lpred + 1) := by
    refine TapeData.ext ?_ rfl; simp [tapeRange, tracksTape]
  rw [hinitEq] at hp1
  have hcomb := Relation.RelatesInSteps.trans hp1 (hp2.head _ _ _ (Lpred + 1) hturn)
  have htot : (Lpred + 1) + (Lpred + 1 + 1) = 2 * (Lpred + 1) + 1 := by omega
  rw [htot] at hcomb
  exact hcomb

/-- Pop the top element of track `trk` (`none` if empty, `some v` shifting `tl` left by `1` cell if
`S trk = v :: tl`). -/
@[expose]
def rawPop (Ns : ℕ) {NTrk B : ℕ} (trk : Fin NTrk) : SubTM Ns NTrk B (Option (Fin B)) where
  State := Unit ⊕ (Fin B × (Unit ⊕ Option (Fin B)))
  entry := Sum.inl ()
  step st g :=
    match st with
    | Sum.inl () =>
        match g with
        | some (Sum.inr (orig, trks)) =>
            match trks trk with
            | none => (Sum.inr none, mkCell Ns orig trks, .left)
            | some v => (Sum.inl (Sum.inr (v, Sum.inl ())), mkCell Ns orig trks, .right)
        | _ => (Sum.inr none, g, .left)
    | Sum.inr (v, Sum.inl ()) =>
        match g with
        | some (Sum.inr (orig, trks)) =>
            (Sum.inl (Sum.inr (v, Sum.inl ())), mkCell Ns orig trks, .right)
        | _ =>
            (Sum.inl (Sum.inr (v, Sum.inr none)), none, .left)
    | Sum.inr (v, Sum.inr carry) =>
        match g with
        | some (Sum.inr (false, trks)) =>
            (Sum.inl (Sum.inr (v, Sum.inr (trks trk))),
              mkCell Ns false (Function.update trks trk carry), .left)
        | some (Sum.inr (true, trks)) =>
            (Sum.inr (some v),
              mkCell Ns true (Function.update trks trk carry), .left)
        | _ =>
            (Sum.inr (some v), g, .left)

theorem rawPop_bounded (Ns : ℕ) {NTrk B : ℕ} (trk : Fin NTrk)
    (S : Fin NTrk → List (Fin B)) (L : ℕ) :
    BoundedTrackRun (rawPop Ns trk) 1 S L ((S trk).head?)
      (Function.update S trk (S trk).tail) := by
  rintro ⟨hL, hlen⟩
  rcases Nat.exists_eq_add_of_le' hL with ⟨Lpred, rfl⟩
  rcases htrk : S trk with _ | ⟨v, tl⟩
  · have hUpd : Function.update S trk [].tail = S := by
      funext t
      by_cases ht : t = trk
      · subst ht; simp [htrk]
      · simp [Function.update_of_ne ht]
    rw [hUpd, List.head?_nil]
    refine ⟨Lpred + 1, 1, ⟨hL, hlen⟩, by omega, by omega, ?_⟩
    have hsc : (tracksTape Ns S (Lpred + 1)).scanned = cellAt Ns S 0 := rfl
    have h0 : (S trk)[0]? = none := by simp [htrk]
    have htd : tapeStep (cellAt Ns S 0) .left (tracksTape Ns S (Lpred + 1)) =
        tracksTape Ns S (Lpred + 1) := by
      rw [tapeStep_left_of_u_nil _ rfl]
      apply TapeData.ext
      · rfl
      · exact trimBlank_tapeRange Ns S 0 (Lpred + 1)
    exact Relation.RelatesInSteps.single
      (SubTM.Step.of_eq (rawPop Ns trk) (Sum.inl ()) (tracksTape Ns S (Lpred + 1)) _ _
        (cellAt Ns S 0) .left (by simp [rawPop, hsc, cellAt, mkCell, h0]) htd)
  · dsimp only [List.tail_cons, List.head?_cons]
    let S' := Function.update S trk tl
    have hwf' : TracksWF S' (Lpred + 1) := by
      refine ⟨hL, fun t ↦ ?_⟩
      by_cases ht : t = trk
      · subst ht
        have htl := hlen t; rw [htrk, List.length_cons] at htl
        simp only [S', Function.update_self]; omega
      · simp only [S', Function.update_of_ne ht]; exact hlen t
    refine ⟨Lpred + 1, 2 * (Lpred + 1) + 1, hwf', by omega, by omega, ?_⟩
    have h0 : (S trk)[0]? = some v := by simp [htrk]
    let td1 : TapeData Ns NTrk B :=
      { u := [cellAt Ns S 0]
        v := tapeRange Ns S 1 Lpred
        no_trailing_blank := tapeRange_getLast?_ne_none Ns S 1 Lpred }
    have hstep0 : (rawPop Ns trk).Step
        (Sum.inl (Sum.inl ()), tracksTape Ns S (Lpred + 1))
        (Sum.inl (Sum.inr (v, Sum.inl ())), td1) := by
      have hsc : (tracksTape Ns S (Lpred + 1)).scanned = cellAt Ns S 0 := rfl
      have htd0 : tapeStep (cellAt Ns S 0) .right (tracksTape Ns S (Lpred + 1)) = td1 := by
        rw [tapeStep_right]; apply TapeData.ext <;> simp [tracksTape, tapeRange, td1]
      exact SubTM.Step.of_eq (rawPop Ns trk) (Sum.inl ()) (tracksTape Ns S (Lpred + 1)) td1 _
        (cellAt Ns S 0) .right (by simp [rawPop, hsc, cellAt, mkCell, h0]) htd0
    have hgo1 := yields_readonly_right (rawPop Ns trk) (Sum.inr (v, Sum.inl ())) S
      (fun k ↦ by simp [rawPop, cellAt, mkCell]) Lpred 1
    have htd1Eq :
        ({ u := (tapeRange Ns S 0 1).reverse
           v := tapeRange Ns S 1 Lpred
           no_trailing_blank := tapeRange_getLast?_ne_none Ns S 1 Lpred } :
          TapeData Ns NTrk B) = td1 := by
      apply TapeData.ext <;> simp [tapeRange, td1]
    rw [htd1Eq] at hgo1
    have hp1 := hgo1.head _ _ _ Lpred hstep0
    let tdAtEnd : TapeData Ns NTrk B :=
      { u := (tapeRange Ns S 0 (Lpred + 1)).reverse, v := [], no_trailing_blank := by simp }
    let tdShiftStart : TapeData Ns NTrk B :=
      { u := (tapeRange Ns S 0 Lpred).reverse
        v := [cellAt Ns S Lpred]
        no_trailing_blank := by simp [cellAt] }
    have hturn : (rawPop Ns trk).Step
        (Sum.inl (Sum.inr (v, Sum.inl ())), tdAtEnd)
        (Sum.inl (Sum.inr (v, Sum.inr none)), tdShiftStart) :=
      SubTM.Step.of_eq (rawPop Ns trk) (Sum.inr (v, Sum.inl ())) tdAtEnd tdShiftStart _
        none .left (by simp [rawPop, TapeData.scanned, tdAtEnd])
        (tapeStep_none_left_at_end Ns S Lpred)
    have hS'last : (S' trk)[Lpred]? = none := by
      have htlLen : tl.length ≤ Lpred := by
        have h1 := hlen trk; rw [htrk, List.length_cons] at h1; omega
      simp [S', List.getElem?_eq_none htlLen]
    have hcellShift : ∀ m : ℕ,
        Function.update (fun t ↦ (S t)[m]?) trk ((S' trk)[m]?) = fun t ↦ (S' t)[m]? := by
      intro m; funext t; by_cases ht : t = trk <;> simp [ht, S']
    have hprevShift : ∀ j : ℕ, (S trk)[j + 1]? = (S' trk)[j]? := fun j ↦ by simp [S', htrk]
    have hshift : ∀ (m : ℕ) (hm : m ≤ Lpred),
        let vList := cellAt Ns S m :: tapeRange Ns S' (m + 1) (Lpred - m)
        let td : TapeData Ns NTrk B :=
          { u := (tapeRange Ns S 0 m).reverse
            v := vList
            no_trailing_blank := cons_getLast?_ne_none (by simp [cellAt])
              (tapeRange_getLast?_ne_none Ns S' (m + 1) (Lpred - m)) }
        (rawPop Ns trk).Yields (m + 1) (Sum.inl (Sum.inr (v, Sum.inr ((S' trk)[m]?))), td)
          (Sum.inr (some v), tracksTape Ns S' (Lpred + 1)) := by
      intro m
      induction m with
      | zero =>
        intro _ vList td
        have hsc : td.scanned = cellAt Ns S 0 := rfl
        have htd : tapeStep (cellAt Ns S' 0) .left td = tracksTape Ns S' (Lpred + 1) := by
          rw [tapeStep_left_of_u_nil _ (by simp [td, tapeRange])]
          refine TapeData.ext rfl ?_
          simp only [td, vList, List.tail_cons, Nat.sub_zero, tracksTape]
          exact trimBlank_tapeRange Ns S' 0 (Lpred + 1)
        exact Relation.RelatesInSteps.single
          (SubTM.Step.of_eq (rawPop Ns trk) (Sum.inr (v, Sum.inr ((S' trk)[0]?))) td _ _
            (cellAt Ns S' 0) .left (by simp [rawPop, hsc, cellAt, mkCell, hcellShift 0]) htd)
      | succ j ih =>
        intro hj vList td
        have hsc : td.scanned = cellAt Ns S (j + 1) := rfl
        let vNext := cellAt Ns S j :: tapeRange Ns S' (j + 1) (Lpred - j)
        let tdNext : TapeData Ns NTrk B :=
          { u := (tapeRange Ns S 0 j).reverse
            v := vNext
            no_trailing_blank := cons_getLast?_ne_none (by simp [cellAt])
              (tapeRange_getLast?_ne_none Ns S' (j + 1) (Lpred - j)) }
        have htd : tapeStep (cellAt Ns S' (j + 1)) .left td = tdNext := by
          rw [tapeStep_left_of_u_cons _ _ _ (reverse_tapeRange_succ Ns S j)]
          refine TapeData.ext rfl ?_
          dsimp only [td, vList, List.tail_cons, tdNext, vNext]
          have hsub : Lpred - j = (Lpred - (j + 1)) + 1 := by omega
          have hvEq : cellAt Ns S' (j + 1) :: tapeRange Ns S' (j + 1 + 1) (Lpred - (j + 1)) =
              tapeRange Ns S' (j + 1) (Lpred - j) := by rw [hsub, tapeRange]
          rw [hvEq, trimBlank_cons_of_ne (by simp [cellAt]), trimBlank_tapeRange]
        have hsJ : (rawPop Ns trk).Step
            (Sum.inl (Sum.inr (v, Sum.inr ((S' trk)[j + 1]?))), td)
            (Sum.inl (Sum.inr (v, Sum.inr ((S' trk)[j]?))), tdNext) :=
          SubTM.Step.of_eq (rawPop Ns trk) (Sum.inr (v, Sum.inr ((S' trk)[j + 1]?))) td tdNext _
            (cellAt Ns S' (j + 1)) .left
            (by simp [rawPop, hsc, cellAt, mkCell, hcellShift (j + 1), hprevShift j]) htd
        exact (ih (Nat.le_of_succ_le hj)).head _ _ _ (j + 1) hsJ
    have hp2 := hshift Lpred le_rfl
    dsimp only at hp2
    rw [hS'last] at hp2
    have hshiftEq :
        ({ u := (tapeRange Ns S 0 Lpred).reverse
           v := cellAt Ns S Lpred :: tapeRange Ns S' (Lpred + 1) (Lpred - Lpred)
           no_trailing_blank := cons_getLast?_ne_none (by simp [cellAt])
             (tapeRange_getLast?_ne_none Ns S' (Lpred + 1) (Lpred - Lpred)) } :
          TapeData Ns NTrk B) = tdShiftStart := by
      refine TapeData.ext rfl ?_
      simp [tapeRange, tdShiftStart]
    rw [hshiftEq] at hp2
    have h1 : 1 + Lpred = Lpred + 1 := by omega
    rw [h1] at hp1
    have hcomb := Relation.RelatesInSteps.trans hp1 (hp2.head _ _ _ (Lpred + 1) hturn)
    have htot : (Lpred + 1) + (Lpred + 1 + 1) = 2 * (Lpred + 1) + 1 := by omega
    rw [htot] at hcomb
    exact hcomb

/-- Non-destructively read `(S trk).head?` in `P = 3` primitive units. -/
@[expose]
def peekTrack (Ns : ℕ) {NTrk B : ℕ} (trk : Fin NTrk) : SubTM Ns NTrk B (Option (Fin B)) :=
  (rawPop Ns trk).bind fun vo ↦
    match vo with
    | none => returnVal Ns NTrk B none
    | some v => (rawPush Ns trk v).bind fun _ ↦ returnVal Ns NTrk B (some v)

theorem peekTrack_bounded (Ns : ℕ) {NTrk B : ℕ} (trk : Fin NTrk)
    (S : Fin NTrk → List (Fin B)) (L : ℕ) :
    BoundedTrackRun (peekTrack Ns trk) 3 S L ((S trk).head?) S := by
  unfold peekTrack
  rcases htrk : S trk with _ | ⟨v, tl⟩
  · dsimp only [List.head?_nil]
    have hEq : Function.update S trk [] = S := by
      funext t
      by_cases ht : t = trk
      · subst ht; simp [htrk]
      · simp [Function.update_of_ne ht]
    have h1 : BoundedTrackRun (rawPop Ns trk) 1 S L none S := by
      have hp := rawPop_bounded Ns trk S L
      rw [htrk, List.head?_nil, List.tail_nil, hEq] at hp
      exact hp
    exact BoundedTrackRun.bind_le h1 (fun L₂ ↦ returnVal_bounded Ns none S L₂)
  · dsimp only [List.head?_cons]
    have hEq : Function.update (Function.update S trk tl) trk (v :: tl) = S := by
      funext t
      by_cases ht : t = trk
      · subst ht; simp [htrk]
      · simp [Function.update_of_ne ht]
    have h1 : BoundedTrackRun (rawPop Ns trk) 1 S L (some v) (Function.update S trk tl) := by
      have hp := rawPop_bounded Ns trk S L
      rw [htrk, List.head?_cons, List.tail_cons] at hp
      exact hp
    exact BoundedTrackRun.bind_le (P₂ := 2) h1 fun L₂ ↦
      BoundedTrackRun.bind_le (P := 2)
        (by
          have hp := rawPush_bounded Ns trk v (Function.update S trk tl) L₂
          simp only [Function.update_self] at hp
          rw [hEq] at hp
          exact hp)
        (fun L₃ ↦ returnVal_bounded Ns (some v) S L₃)

/-! ## 3. Input Formatting (`initEncode`) and Output Decoding (`finalDecode`) -/

/-- Format `wordTapeData enc NTrk B w` into `tracksTape` on track `inTrk` in `≤ 2 * w.length + 1`
steps. -/
@[expose]
def initEncode {Ns NTrk B : ℕ} (hSymB : Ns ≤ B) (inTrk : Fin NTrk) :
    SubTM Ns NTrk B Unit where
  State := Bool ⊕ Unit
  entry := Sum.inl true
  step st g :=
    match st with
    | Sum.inl isFirst =>
        match g with
        | some (Sum.inl c) =>
            let cell := mkCell Ns isFirst
              (Function.update (fun _ ↦ none) inTrk (some ⟨c.val, c.isLt.trans_le hSymB⟩))
            (Sum.inl (Sum.inl false), cell, .right)
        | _ =>
            if isFirst then
              (Sum.inr (), mkCell Ns true (fun _ ↦ none), .left)
            else
              (Sum.inl (Sum.inr ()), none, .left)
    | Sum.inr () =>
        match g with
        | some (Sum.inr (false, trks)) =>
            (Sum.inl (Sum.inr ()), mkCell Ns false trks, .left)
        | _ =>
            (Sum.inr (), g, .left)

/-- `initEncode` formats `wordTapeData enc NTrk B w` into `tracksTape` with `inTrk` holding
`w.map (fun a ↦ ⟨(enc a).val, ...⟩)` and all other tracks empty. -/
theorem initEncode_yields_tracks {Sym : Type*} [Fintype Sym] (enc : Encoding Sym)
    {NTrk B : ℕ} (hSymB : Fintype.card Sym ≤ B) (inTrk : Fin NTrk) (w : List Sym) :
    let Ns := Fintype.card Sym
    let S₀ : Fin NTrk → List (Fin B) :=
      Function.update (fun _ ↦ []) inTrk
        (w.map fun a ↦ ⟨(enc a).val, (enc a).isLt.trans_le hSymB⟩)
    let L₀ := max 1 w.length
    ∃ st ≤ 2 * w.length + 1,
      TracksWF S₀ L₀ ∧
      (initEncode hSymB inTrk).Yields st
        (Sum.inl (initEncode hSymB inTrk).entry, wordTapeData enc NTrk B w)
        (Sum.inr (), tracksTape Ns S₀ L₀) := by
  intro Ns S₀ L₀
  have hwf₀ : TracksWF S₀ L₀ := by
    refine ⟨le_max_left _ _, fun t ↦ ?_⟩
    by_cases ht : t = inTrk
    · subst ht; simp [S₀, L₀]
    · simp [S₀, Function.update_of_ne ht]
  have hcellS₀ : ∀ k : ℕ,
      Function.update (fun _ : Fin NTrk ↦ (none : Option (Fin B))) inTrk
        ((w.map (fun a ↦ (⟨(enc a).val, (enc a).isLt.trans_le hSymB⟩ : Fin B)))[k]?) =
      fun t ↦ (S₀ t)[k]? := by
    intro k
    funext t
    by_cases ht : t = inTrk
    · subst ht; simp [S₀]
    · simp [S₀, Function.update_of_ne ht]
  rcases w with _ | ⟨a₀, wtl⟩
  · refine ⟨1, by simp, hwf₀, ?_⟩
    have hcell0 : mkCell Ns true (fun _ ↦ none) = cellAt Ns S₀ 0 := by
      have hc := hcellS₀ 0
      simp only [List.map_nil, List.getElem?_nil] at hc
      have hnone : Function.update (fun _ : Fin NTrk ↦ (none : Option (Fin B)))
          inTrk none = fun _ ↦ none := by funext t; by_cases ht : t = inTrk <;> simp [ht]
      rw [hnone] at hc; simp [cellAt, hc]
    have htd : tapeStep (cellAt Ns S₀ 0) .left (wordTapeData enc NTrk B []) =
        tracksTape Ns S₀ L₀ := by
      rw [tapeStep_left_of_u_nil _ rfl]; refine TapeData.ext rfl ?_
      simp only [wordTapeData, List.map_nil, List.tail_nil, L₀, List.length_nil]
      exact trimBlank_tapeRange Ns S₀ 0 1
    exact Relation.RelatesInSteps.single
      (SubTM.Step.of_eq (initEncode hSymB inTrk) (Sum.inl true) (wordTapeData enc NTrk B []) _ _
        (cellAt Ns S₀ 0) .left
        (by dsimp only [Ns] at hcell0 ⊢; simp [initEncode, TapeData.scanned, wordTapeData, hcell0])
        htd)
  · have hL₀eq : L₀ = wtl.length + 1 := by simp [L₀]
    refine ⟨2 * (wtl.length + 1) + 1, by simp, hwf₀, ?_⟩
    let mapSym : Sym → SimSym Ns NTrk B := fun a ↦ some (Sum.inl (enc a))
    have hnbMap : ∀ l : List Sym, (l.map mapSym).getLast? ≠ some none :=
      fun l ↦ (wordTapeData enc NTrk B l).no_trailing_blank
    have hscan : ∀ (rem : List Sym) (k : ℕ),
        k + rem.length = wtl.length + 1 →
        (∀ (j : ℕ) (hj : j < rem.length),
          ((a₀ :: wtl).map (fun b ↦ (⟨(enc b).val, (enc b).isLt.trans_le hSymB⟩ : Fin B)))[k + j]? =
            some ⟨(enc (rem[j]'hj)).val, (enc (rem[j]'hj)).isLt.trans_le hSymB⟩) →
        let td : TapeData Ns NTrk B :=
          { u := (tapeRange Ns S₀ 0 k).reverse
            v := rem.map mapSym
            no_trailing_blank := hnbMap rem }
        let tdEnd : TapeData Ns NTrk B :=
          { u := (tapeRange Ns S₀ 0 (wtl.length + 1)).reverse
            v := []
            no_trailing_blank := by simp }
        (initEncode hSymB inTrk).Yields rem.length
          (Sum.inl (Sum.inl (k == 0)), td) (Sum.inl (Sum.inl false), tdEnd) := by
      intro rem
      induction rem with
      | nil =>
        intro k hk _ td tdEnd
        have hk' : k = wtl.length + 1 := by simpa using hk
        subst hk'
        have hEq : td = tdEnd := by apply TapeData.ext <;> simp [td, tdEnd]
        have hbeq : ((wtl.length + 1) == 0) = false := by simp
        rw [hEq, hbeq, List.length_nil]
        exact Relation.RelatesInSteps.refl _
      | cons a tl ih =>
        intro k hk hget td tdEnd
        have hsc : td.scanned = some (Sum.inl (enc a)) := rfl
        have hwk : ((a₀ :: wtl).map
            (fun b ↦ (⟨(enc b).val, (enc b).isLt.trans_le hSymB⟩ : Fin B)))[k]? =
              some ⟨(enc a).val, (enc a).isLt.trans_le hSymB⟩ := by
          simpa using hget 0 (Nat.zero_lt_succ _)
        have hcellK : mkCell Ns (k == 0)
            (Function.update (fun _ ↦ none) inTrk
              (some ⟨(enc a).val, (enc a).isLt.trans_le hSymB⟩)) = cellAt Ns S₀ k := by
          rw [← hwk, hcellS₀ k, cellAt]
        let tdNext : TapeData Ns NTrk B :=
          { u := (tapeRange Ns S₀ 0 (k + 1)).reverse
            v := tl.map mapSym
            no_trailing_blank := hnbMap tl }
        have htd : tapeStep (cellAt Ns S₀ k) .right td = tdNext := by
          rw [tapeStep_right]; refine TapeData.ext ?_ rfl
          simp [td, tdNext, reverse_tapeRange_succ]
        have hs1 : (initEncode hSymB inTrk).Step
            (Sum.inl (Sum.inl (k == 0)), td) (Sum.inl (Sum.inl false), tdNext) :=
          SubTM.Step.of_eq (initEncode hSymB inTrk) (Sum.inl (k == 0)) td tdNext _
            (cellAt Ns S₀ k) .right (by dsimp only [Ns] at hcellK ⊢; simp [initEncode, hsc, hcellK])
            htd
        have hih := ih (k + 1) (by simp at hk ⊢; omega)
          (fun j hj ↦ by
            have h1 := hget (j + 1) (Nat.succ_lt_succ hj)
            have hidx : k + (j + 1) = k + 1 + j := by omega
            rw [hidx] at h1; exact h1)
        have hbeq : ((k + 1) == 0) = false := by simp
        rw [hbeq] at hih
        exact hih.head _ _ _ tl.length hs1
    have hp1 := hscan (a₀ :: wtl) 0 (by simp)
      (fun j hj ↦ by
        rw [zero_add, List.getElem?_eq_getElem (by simpa only [List.length_map] using hj),
          List.getElem_map])
    let tdAtEnd : TapeData Ns NTrk B :=
      { u := (tapeRange Ns S₀ 0 (wtl.length + 1)).reverse, v := [], no_trailing_blank := by simp }
    let tdRew : TapeData Ns NTrk B :=
      { u := (tapeRange Ns S₀ 0 wtl.length).reverse
        v := tapeRange Ns S₀ wtl.length 1
        no_trailing_blank := tapeRange_getLast?_ne_none Ns S₀ wtl.length 1 }
    have hturn : (initEncode hSymB inTrk).Step
        (Sum.inl (Sum.inl false), tdAtEnd) (Sum.inl (Sum.inr ()), tdRew) :=
      SubTM.Step.of_eq (initEncode hSymB inTrk) (Sum.inl false) tdAtEnd tdRew _
        none .left (by simp [initEncode, TapeData.scanned, tdAtEnd])
        ((tapeStep_none_left_at_end Ns S₀ wtl.length).trans (by apply TapeData.ext <;> rfl))
    have hrew : ∀ (m : ℕ) (hm : m ≤ wtl.length),
        let td : TapeData Ns NTrk B :=
          { u := (tapeRange Ns S₀ 0 m).reverse
            v := tapeRange Ns S₀ m (wtl.length + 1 - m)
            no_trailing_blank := tapeRange_getLast?_ne_none Ns S₀ m (wtl.length + 1 - m) }
        (initEncode hSymB inTrk).Yields (m + 1)
          (Sum.inl (Sum.inr ()), td) (Sum.inr (), tracksTape Ns S₀ (wtl.length + 1)) := by
      intro m
      induction m with
      | zero =>
        intro _ td
        have hsc : td.scanned = cellAt Ns S₀ 0 := by simp [TapeData.scanned, td, tapeRange]
        have htd : tapeStep (cellAt Ns S₀ 0) .left td = tracksTape Ns S₀ (wtl.length + 1) := by
          rw [tapeStep_left_of_u_nil _ (by simp [td, tapeRange])]; refine TapeData.ext rfl ?_
          simp only [td, Nat.sub_zero, tapeRange, List.tail_cons, tracksTape]
          exact trimBlank_tapeRange Ns S₀ 0 (wtl.length + 1)
        exact Relation.RelatesInSteps.single
          (SubTM.Step.of_eq (initEncode hSymB inTrk) (Sum.inr ()) td _ _
            (cellAt Ns S₀ 0) .left (by simp [initEncode, hsc, cellAt, mkCell]) htd)
      | succ j ih =>
        intro hj td
        have hv : wtl.length + 1 - (j + 1) = (wtl.length - (j + 1)) + 1 := by omega
        have hsc : td.scanned = cellAt Ns S₀ (j + 1) := by
          simp [TapeData.scanned, td, hv, tapeRange]
        let tdNext : TapeData Ns NTrk B :=
          { u := (tapeRange Ns S₀ 0 j).reverse
            v := tapeRange Ns S₀ j (wtl.length + 1 - j)
            no_trailing_blank := tapeRange_getLast?_ne_none Ns S₀ j (wtl.length + 1 - j) }
        have htd : tapeStep (cellAt Ns S₀ (j + 1)) .left td = tdNext := by
          rw [tapeStep_left_of_u_cons _ _ _ (reverse_tapeRange_succ Ns S₀ j)]
          refine TapeData.ext rfl ?_
          dsimp only [td, tdNext]; rw [hv, tapeRange, List.tail_cons]
          have hv2 : wtl.length + 1 - j = (wtl.length - (j + 1)) + 2 := by omega
          rw [hv2]; exact trimBlank_tapeRange Ns S₀ j ((wtl.length - (j + 1)) + 2)
        have hsJ : (initEncode hSymB inTrk).Step
            (Sum.inl (Sum.inr ()), td) (Sum.inl (Sum.inr ()), tdNext) :=
          SubTM.Step.of_eq (initEncode hSymB inTrk) (Sum.inr ()) td tdNext _
            (cellAt Ns S₀ (j + 1)) .left
            (by dsimp only [Ns] at hsc ⊢; simp [initEncode, hsc, cellAt, mkCell]) htd
        exact (ih (Nat.le_of_succ_le hj)).head _ _ _ (j + 1) hsJ
    have hp2 := hrew wtl.length le_rfl
    have hinitEq :
        ({ u := (tapeRange Ns S₀ 0 0).reverse
           v := (a₀ :: wtl).map mapSym
           no_trailing_blank := hnbMap (a₀ :: wtl) } : TapeData Ns NTrk B) =
          wordTapeData enc NTrk B (a₀ :: wtl) := by
      apply TapeData.ext <;> simp [tapeRange, wordTapeData, mapSym]
    have hbeq0 : (0 == 0) = true := rfl
    rw [hinitEq, hbeq0] at hp1
    have hrewEq :
        ({ u := (tapeRange Ns S₀ 0 wtl.length).reverse
           v := tapeRange Ns S₀ wtl.length (wtl.length + 1 - wtl.length)
           no_trailing_blank :=
             tapeRange_getLast?_ne_none Ns S₀ wtl.length (wtl.length + 1 - wtl.length) } :
          TapeData Ns NTrk B) = tdRew := by
      refine TapeData.ext rfl ?_; have hsub : wtl.length + 1 - wtl.length = 1 := by omega
      simp [hsub, tdRew]
    rw [hrewEq] at hp2
    have hcomb := Relation.RelatesInSteps.trans hp1 (hp2.head _ _ _ (wtl.length + 1) hturn)
    have htot : (a₀ :: wtl).length + (wtl.length + 1 + 1) = 2 * (wtl.length + 1) + 1 := by
      simp [List.length_cons]; omega
    rw [htot, ← hL₀eq] at hcomb
    exact hcomb

/-- Decode `outTrk` back into `wordTapeData enc NTrk B y` while erasing all other tracks and
trailing blanks, halting at cell `0` in `2 * L + 1` steps. -/
@[expose]
def finalDecode (Ns : ℕ) {NTrk B : ℕ} (outTrk : Fin NTrk) : SubTM Ns NTrk B Unit where
  State := Bool
  entry := false
  step isSweeping g :=
    if !isSweeping then
      match g with
      | some (Sum.inr (orig, trks)) => (Sum.inl false, mkCell Ns orig trks, .right)
      | _ => (Sum.inl true, none, .left)
    else
      match g with
      | some (Sum.inr (orig, trks)) =>
          let outSym : SimSym Ns NTrk B :=
            match trks outTrk with
            | some code => if h : code.val < Ns then some (Sum.inl ⟨code.val, h⟩) else none
            | none => none
          if orig then (Sum.inr (), outSym, .left) else (Sum.inl true, outSym, .left)
      | _ => (Sum.inr (), none, .left)

/-- `finalDecode` converts `tracksTape Ns S L` into `wordTapeData enc NTrk B y` in `2 * L + 1`
steps whenever `S outTrk = y.map (fun a ↦ ⟨(enc a).val, ...⟩)`. -/
theorem finalDecode_yields_tracks {Sym : Type*} [Fintype Sym] (enc : Encoding Sym)
    {NTrk B : ℕ} (hSymB : Fintype.card Sym ≤ B) (outTrk : Fin NTrk)
    (S : Fin NTrk → List (Fin B)) (L : ℕ) (hwf : TracksWF S L)
    (y : List Sym)
    (hout : S outTrk = y.map fun a ↦ ⟨(enc a).val, (enc a).isLt.trans_le hSymB⟩) :
    (finalDecode (Fintype.card Sym) outTrk).Yields (2 * L + 1)
      (Sum.inl (finalDecode (Fintype.card Sym) outTrk).entry,
        tracksTape (Fintype.card Sym) S L)
      (Sum.inr (), wordTapeData enc NTrk B y) := by
  let Ns := Fintype.card Sym
  rcases hwf with ⟨hL, hlen⟩
  rcases Nat.exists_eq_add_of_le' hL with ⟨Lpred, rfl⟩
  have hp1 := yields_readonly_right (finalDecode Ns outTrk) false S
    (fun k ↦ by simp [finalDecode, cellAt, mkCell]) (Lpred + 1) 0
  have h0add : 0 + (Lpred + 1) = Lpred + 1 := Nat.zero_add _
  rw [h0add] at hp1
  have hinitEq :
      ({ u := (tapeRange Ns S 0 0).reverse
         v := tapeRange Ns S 0 (Lpred + 1)
         no_trailing_blank := tapeRange_getLast?_ne_none Ns S 0 (Lpred + 1) } :
        TapeData Ns NTrk B) = tracksTape Ns S (Lpred + 1) := by
    apply TapeData.ext <;> simp [tapeRange, tracksTape]
  rw [hinitEq] at hp1
  let tdAtEnd : TapeData Ns NTrk B :=
    { u := (tapeRange Ns S 0 (Lpred + 1)).reverse, v := [], no_trailing_blank := by simp }
  let tdSweepStart : TapeData Ns NTrk B :=
    { u := (tapeRange Ns S 0 Lpred).reverse
      v := [cellAt Ns S Lpred]
      no_trailing_blank := by simp [cellAt] }
  have hturn : (finalDecode Ns outTrk).Step (Sum.inl false, tdAtEnd)
      (Sum.inl true, tdSweepStart) :=
    SubTM.Step.of_eq (finalDecode Ns outTrk) false tdAtEnd tdSweepStart _
      none .left (by simp [finalDecode, TapeData.scanned, tdAtEnd])
      (tapeStep_none_left_at_end Ns S Lpred)
  let decAt : ℕ → SimSym Ns NTrk B := fun m ↦
    match (S outTrk)[m]? with
    | some code => if h : code.val < Ns then some (Sum.inl ⟨code.val, h⟩) else none
    | none => none
  let decRange : ℕ → ℕ → List (SimSym Ns NTrk B) := fun start len ↦
    (List.range len).map (fun j ↦ decAt (start + j))
  have hdecRange_succ : ∀ start len,
      decRange start (len + 1) = decAt start :: decRange (start + 1) len := by
    intro start len
    simp only [decRange, List.range_succ_eq_map, List.map_cons, add_zero, List.map_map]
    congr 2; funext j; simp [Function.comp_apply, Nat.add_assoc, Nat.add_comm 1 j]
  have htrimCons : ∀ (g : SimSym Ns NTrk B) (l : List (SimSym Ns NTrk B)),
      trimBlank none (g :: trimBlank none l) = trimBlank none (g :: l) := by
    intro g l
    rcases exists_append_replicate_trimBlank none l with ⟨k, hk⟩
    conv_rhs => rw [hk, ← List.cons_append, trimBlank_append_replicate]
  have hsweep : ∀ (m : ℕ) (hm : m ≤ Lpred),
      let vList := cellAt Ns S m :: trimBlank none (decRange (m + 1) (Lpred - m))
      let td : TapeData Ns NTrk B :=
        { u := (tapeRange Ns S 0 m).reverse
          v := vList
          no_trailing_blank := cons_getLast?_ne_none (by simp [cellAt])
            (trimBlank_getLast?_ne_blank none _) }
      let finalV := trimBlank none (decRange 0 (Lpred + 1))
      (finalDecode Ns outTrk).Yields (m + 1) (Sum.inl true, td)
        (Sum.inr (), ⟨[], finalV, trimBlank_getLast?_ne_blank none _⟩) := by
    intro m
    induction m with
    | zero =>
      intro _ vList td finalV
      have hsc : td.scanned = cellAt Ns S 0 := rfl
      have htd : tapeStep (decAt 0) .left td =
          ⟨[], finalV, trimBlank_getLast?_ne_blank none _⟩ := by
        rw [tapeStep_left_of_u_nil _ (by simp [td, tapeRange])]; refine TapeData.ext rfl ?_
        simp only [td, vList, List.tail_cons, Nat.sub_zero, finalV]
        rw [htrimCons, ← hdecRange_succ 0 Lpred]
      exact Relation.RelatesInSteps.single
        (SubTM.Step.of_eq (finalDecode Ns outTrk) true td _ _ (decAt 0) .left
          (by simp [finalDecode, hsc, cellAt, mkCell, decAt]) htd)
    | succ j ih =>
      intro hj vList td finalV
      have hsc : td.scanned = cellAt Ns S (j + 1) := rfl
      let vNext := cellAt Ns S j :: trimBlank none (decRange (j + 1) (Lpred - j))
      let tdNext : TapeData Ns NTrk B :=
        { u := (tapeRange Ns S 0 j).reverse
          v := vNext
          no_trailing_blank := cons_getLast?_ne_none (by simp [cellAt])
            (trimBlank_getLast?_ne_blank none _) }
      have htd : tapeStep (decAt (j + 1)) .left td = tdNext := by
        rw [tapeStep_left_of_u_cons _ _ _ (reverse_tapeRange_succ Ns S j)]
        refine TapeData.ext rfl ?_
        dsimp only [td, vList, List.tail_cons, tdNext, vNext]
        rw [trimBlank_cons_of_ne (by simp [cellAt]), htrimCons]
        have hsub : Lpred - j = (Lpred - (j + 1)) + 1 := by omega
        rw [hsub, hdecRange_succ (j + 1) (Lpred - (j + 1))]
      have hsJ : (finalDecode Ns outTrk).Step (Sum.inl true, td) (Sum.inl true, tdNext) :=
        SubTM.Step.of_eq (finalDecode Ns outTrk) true td tdNext _ (decAt (j + 1)) .left
          (by simp [finalDecode, hsc, cellAt, mkCell, decAt]) htd
      exact (ih (Nat.le_of_succ_le hj)).head _ _ _ (j + 1) hsJ
  have hp2 := hsweep Lpred le_rfl
  dsimp only at hp2
  have hyLen : y.length ≤ Lpred + 1 := by
    have h1 := hlen outTrk
    rw [hout, List.length_map] at h1
    exact h1
  have hdecEq : decRange 0 (Lpred + 1) =
      y.map (fun a ↦ (some (Sum.inl (enc a)) : SimSym Ns NTrk B)) ++
        List.replicate ((Lpred + 1) - y.length) none := by
    apply List.ext_getElem
    · simp [decRange, hyLen]
    · intro i hi1 hi2
      simp only [decRange, List.getElem_map, List.getElem_range, zero_add]
      by_cases hiy : i < y.length
      · rw [List.getElem_append_left (by simpa using hiy), List.getElem_map]
        have hget : (S outTrk)[i]? =
            some ⟨(enc y[i]).val, (enc y[i]).isLt.trans_le hSymB⟩ := by
          rw [hout, List.getElem?_eq_getElem (by simpa using hiy), List.getElem_map]
        have hltNs : (enc y[i]).val < Ns := (enc y[i]).isLt
        simp [decAt, hget, hltNs]
      · rw [List.getElem_append_right (by simpa using hiy), List.getElem_replicate]
        have hnone : (S outTrk)[i]? = none := by
          apply List.getElem?_eq_none
          rw [hout, List.length_map]
          omega
        simp [decAt, hnone]
  have hfinalV : trimBlank none (decRange 0 (Lpred + 1)) = (wordTapeData enc NTrk B y).v := by
    rw [hdecEq, trimBlank_append_replicate]
    exact trimBlank_eq_self_of_forall_ne fun g hg ↦ by
      rw [List.mem_map] at hg
      rcases hg with ⟨a, _, rfl⟩
      simp
  have hendEq : (⟨[], trimBlank none (decRange 0 (Lpred + 1)),
      trimBlank_getLast?_ne_blank none _⟩ : TapeData Ns NTrk B) = wordTapeData enc NTrk B y := by
    apply TapeData.ext
    · rfl
    · exact hfinalV
  rw [hendEq] at hp2
  have hsweepEq :
      ({ u := (tapeRange Ns S 0 Lpred).reverse
         v := cellAt Ns S Lpred :: trimBlank none (decRange (Lpred + 1) (Lpred - Lpred))
         no_trailing_blank := cons_getLast?_ne_none (by simp [cellAt])
           (trimBlank_getLast?_ne_blank none _) } : TapeData Ns NTrk B) = tdSweepStart := by
    refine TapeData.ext rfl ?_
    simp [decRange, tdSweepStart]
  rw [hsweepEq] at hp2
  have hcomb := Relation.RelatesInSteps.trans hp1 (hp2.head _ _ _ (Lpred + 1) hturn)
  have htot : (Lpred + 1) + (Lpred + 1 + 1) = 2 * (Lpred + 1) + 1 := by omega
  rw [htot] at hcomb
  exact hcomb

end Papers.arxiv_2506_03382
