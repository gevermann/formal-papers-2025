module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Suzuki, Katsuhiko Sano, "Undecidability
   of Linear Logics without Weakening", arXiv:2509.00644, https://arxiv.org/abs/2509.00644.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.StateTransition

/-!
# Two-Counter Machines

This module formalizes Section 4.1 of Suzuki and Sano, *Undecidability of Linear Logics without
Weakening* (`arXiv:2509.00644`), following Lafont (1996) and Minsky (1961):

* `Counter`, `TwoCounterInstr`, and `TwoCounterMachine` (`main.tex:542-546`);
* Instantaneous descriptions `ID`, transition function `TwoCounterMachine.step`,
  step relation `TwoCounterMachine.Step`, bounded acceptance `TwoCounterMachine.AcceptsIn`,
  acceptance `TwoCounterMachine.Accepts`, and explicit accepted sequences `AcceptsSeq`
  with uniqueness (`main.tex:548-566`);
* The zeroing-counter transformation `TwoCounterMachine.toZeroAccept` and its exact halting-to-
  acceptance equivalence from Footnote 2 (`main.tex:568-589`).
-/

public section

namespace Papers.arxiv_2509_00644

universe u v

/-- The two counters $A$ and $B$ of a two-counter machine. -/
inductive Counter : Type where
  /-- The first counter $A$. -/
  | A
  /-- The second counter $B$. -/
  | B
deriving DecidableEq

/-- Program instructions of a two-counter machine over state set `S` (`main.tex:544-546`):
`(+, c, next)` increments counter `c` and jumps to `next`, while `(-, c, pos, zero)` decrements
counter `c` and jumps to `pos` if positive, or jumps to `zero` if zero. -/
inductive TwoCounterInstr (S : Type u) : Type u where
  /-- Increment instruction $(+, c, s_k)$. -/
  | inc (c : Counter) (next : S)
  /-- Decrement-and-branch instruction $(-, c, s_k, s_l)$. -/
  | dec (c : Counter) (pos zero : S)
deriving DecidableEq

/-- A two-counter machine $M = (S, s_t, \tau)$ consisting of a state set `S`, a terminal state
`terminal : S`, and a transition function `tau` on $S \setminus \{s_t\}$
(Section 4.1, `main.tex:542-545`). -/
structure TwoCounterMachine (S : Type u) : Type u where
  /-- Terminal state $s_t \in S$. -/
  terminal : S
  /-- Program function $\tau : S \setminus \{s_t\} \to \mathrm{TwoCounterInstr}(S)$. -/
  tau : {s : S // s ≠ terminal} → TwoCounterInstr S

/-- An instantaneous description (ID) $(s_j, p, q) \in S \times \mathbb{N} \times \mathbb{N}$
recording the current state and the values of counters $A$ and $B$. -/
abbrev ID (S : Type u) : Type u := S × ℕ × ℕ

namespace TwoCounterMachine

variable {S : Type u} [DecidableEq S]

/-- Deterministic single-step transition function `ID S → Option (ID S)` of a two-counter
machine (`main.tex:548-562`), returning `none` at the terminal state $s_t$. -/
@[expose]
def step (M : TwoCounterMachine S) : ID S → Option (ID S)
  | (s, p, q) =>
      if h : s = M.terminal then none
      else match M.tau ⟨s, h⟩ with
        | .inc .A sk => some (sk, p + 1, q)
        | .dec .A sk sl => if p > 0 then some (sk, p - 1, q) else some (sl, 0, q)
        | .inc .B sk => some (sk, p, q + 1)
        | .dec .B sk sl => if q > 0 then some (sk, p, q - 1) else some (sl, p, 0)

/-- Single-step transition relation $(s_j, p, q) \leadsto (s_k, p', q')$. -/
def Step (M : TwoCounterMachine S) (x y : ID S) : Prop :=
  M.step x = some y

/-- Semantic characterization of `Step`. -/
theorem step_iff (M : TwoCounterMachine S) (x y : ID S) :
    M.Step x y ↔ M.step x = some y :=
  Iff.rfl

/-- Step at the terminal state returns `none`. -/
@[simp]
theorem step_terminal (M : TwoCounterMachine S) (p q : ℕ) :
    M.step (M.terminal, p, q) = none := by
  simp [step]

/-- Step at a non-terminal state executes the instruction `M.tau ⟨s, h⟩`. -/
theorem step_of_ne_terminal (M : TwoCounterMachine S) {s : S} (h : s ≠ M.terminal) (p q : ℕ) :
    M.step (s, p, q) = match M.tau ⟨s, h⟩ with
      | .inc .A sk => some (sk, p + 1, q)
      | .dec .A sk sl => if p > 0 then some (sk, p - 1, q) else some (sl, 0, q)
      | .inc .B sk => some (sk, p, q + 1)
      | .dec .B sk sl => if q > 0 then some (sk, p, q - 1) else some (sl, p, 0) := by
  simp [step, h]

/-- `M.step x = none` if and only if `x.1 = M.terminal`. -/
theorem step_eq_none_iff (M : TwoCounterMachine S) (x : ID S) :
    M.step x = none ↔ x.1 = M.terminal := by
  rcases x with ⟨s, p, q⟩
  by_cases h : s = M.terminal
  · simp [step, h]
  · simp only [step, h, ↓reduceDIte, iff_false]
    cases M.tau ⟨s, h⟩ with
    | inc c sk => cases c <;> simp
    | dec c sk sl =>
        cases c with
        | A => by_cases hpos : p > 0 <;> simp [hpos]
        | B => by_cases hpos : q > 0 <;> simp [hpos]

/-- There is no outgoing step from the terminal state. -/
theorem not_step_terminal (M : TwoCounterMachine S) (p q : ℕ) (y : ID S) :
    ¬ M.Step (M.terminal, p, q) y := by
  simp [Step]

/-- Determinism of `Step`. -/
theorem step_deterministic {M : TwoCounterMachine S} {x y z : ID S}
    (h₁ : M.Step x y) (h₂ : M.Step x z) : y = z := by
  exact Option.some.inj (h₁.symm.trans h₂)

/-- `AcceptsIn M n id` holds when `id` reaches the accepting terminal ID `(M.terminal, 0, 0)`
in exactly `n` steps. -/
inductive AcceptsIn (M : TwoCounterMachine S) : ℕ → ID S → Prop where
  | zero : AcceptsIn M 0 (M.terminal, 0, 0)
  | succ {n : ℕ} {x y : ID S} : M.Step x y → AcceptsIn M n y → AcceptsIn M (n + 1) x

/-- An ID `id` is accepted by `M` if there exists a finite accepted sequence from `id` to
`(M.terminal, 0, 0)` (Section 4.1, `main.tex:562-566`). -/
def Accepts (M : TwoCounterMachine S) (id : ID S) : Prop :=
  ∃ n, M.AcceptsIn n id

/-- Semantic characterization of `Accepts` via bounded acceptance `AcceptsIn`. -/
theorem accepts_iff_exists_acceptsIn (M : TwoCounterMachine S) (id : ID S) :
    M.Accepts id ↔ ∃ n, M.AcceptsIn n id :=
  Iff.rfl

/-- The accepting terminal ID `(M.terminal, 0, 0)` is accepted. -/
theorem accepts_terminal_zero (M : TwoCounterMachine S) :
    M.Accepts (M.terminal, 0, 0) :=
  ⟨0, .zero⟩

/-- Backward closure of acceptance along a single transition step. -/
theorem accepts_of_step {M : TwoCounterMachine S} {x y : ID S}
    (hxy : M.Step x y) (hy : M.Accepts y) : M.Accepts x := by
  rcases hy with ⟨n, hn⟩
  exact ⟨n + 1, .succ hxy hn⟩

/-- Explicit finite accepted sequence of length `n` starting at `id` (`main.tex:563-566`). -/
def AcceptsSeq (M : TwoCounterMachine S) (n : ℕ) (id : ID S) (f : Fin (n + 1) → ID S) : Prop :=
  f 0 = id ∧ f (Fin.last n) = (M.terminal, 0, 0) ∧
    ∀ k : Fin n, M.Step (f k.castSucc) (f k.succ)

/-- Equivalence between `AcceptsIn M n id` and existence of an explicit accepted sequence
`AcceptsSeq M n id f`. -/
theorem acceptsIn_iff_exists_seq (M : TwoCounterMachine S) (n : ℕ) (id : ID S) :
    M.AcceptsIn n id ↔ ∃ f : Fin (n + 1) → ID S, M.AcceptsSeq n id f := by
  induction n generalizing id with
  | zero =>
      constructor
      · intro h
        cases h
        exact ⟨fun _ => (M.terminal, 0, 0), rfl, rfl, fun k => Fin.elim0 k⟩
      · rintro ⟨f, h0, hlast, _⟩
        have heq : id = (M.terminal, 0, 0) := by
          rw [← h0, ← hlast]
          rfl
        rw [heq]
        exact .zero
  | succ n ih =>
      constructor
      · intro h
        cases h with
        | succ hxy hy =>
            rcases (ih _).mp hy with ⟨g, hg0, hglast, hgstep⟩
            refine ⟨Fin.cases id g, rfl, ?_, ?_⟩
            · change Fin.cases id g (Fin.last (n + 1)) = (M.terminal, 0, 0)
              rw [show Fin.last (n + 1) = (Fin.last n).succ from rfl, Fin.cases_succ]
              exact hglast
            · intro k
              refine Fin.cases ?_ ?_ k
              · change M.Step id (Fin.cases id g (Fin.succ 0))
                rw [Fin.cases_succ, hg0]
                exact hxy
              · intro j
                simpa using hgstep j
      · rintro ⟨f, h0, hlast, hstep⟩
        have hstep0 : M.Step id (f ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩) := by
          rw [← h0]
          exact hstep 0
        have htail : M.AcceptsIn n (f ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩) := by
          refine (ih _).mpr ⟨fun j => f j.succ, rfl, ?_, fun j => ?_⟩
          · simpa [Fin.succ_last] using hlast
          · exact hstep j.succ
        exact .succ hstep0 htail

/-- Uniqueness of the accepted sequence (`main.tex:566`): because transitions are deterministic
and the terminal state has no outgoing transition, any two accepted sequences for the same ID
have the same length and identical entries. -/
theorem acceptsSeq_unique {M : TwoCounterMachine S} {id : ID S} {n₁ n₂ : ℕ}
    {f₁ : Fin (n₁ + 1) → ID S} {f₂ : Fin (n₂ + 1) → ID S}
    (h₁ : M.AcceptsSeq n₁ id f₁) (h₂ : M.AcceptsSeq n₂ id f₂) :
    ∃ hn : n₁ = n₂, ∀ i : Fin (n₁ + 1), f₁ i = f₂ (i.cast (congrArg (· + 1) hn)) := by
  induction n₁ generalizing n₂ id with
  | zero =>
      have hid : id = (M.terminal, 0, 0) := h₁.1.symm.trans h₁.2.1
      cases n₂ with
      | zero =>
          refine ⟨rfl, fun i => ?_⟩
          have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
          rw [hi, Fin.cast_refl, id_eq, h₁.1, h₂.1]
      | succ m =>
          exfalso
          have hs := h₂.2.2 0
          rw [Fin.castSucc_zero, h₂.1, hid] at hs
          exact M.not_step_terminal 0 0 _ hs
  | succ m₁ ih =>
      cases n₂ with
      | zero =>
          exfalso
          have hid : id = (M.terminal, 0, 0) := h₂.1.symm.trans h₂.2.1
          have hs := h₁.2.2 0
          rw [Fin.castSucc_zero, h₁.1, hid] at hs
          exact M.not_step_terminal 0 0 _ hs
      | succ m₂ =>
          have hs₁ := h₁.2.2 0
          have hs₂ := h₂.2.2 0
          rw [Fin.castSucc_zero, h₁.1] at hs₁
          rw [Fin.castSucc_zero, h₂.1] at hs₂
          have hnext : f₁ (Fin.succ 0) = f₂ (Fin.succ 0) := step_deterministic hs₁ hs₂
          have htail₁ : M.AcceptsSeq m₁ (f₁ (Fin.succ 0)) (fun j => f₁ j.succ) :=
            ⟨rfl, by simpa [Fin.succ_last] using h₁.2.1, fun j => h₁.2.2 j.succ⟩
          have htail₂ : M.AcceptsSeq m₂ (f₁ (Fin.succ 0)) (fun j => f₂ j.succ) :=
            ⟨hnext.symm, by simpa [Fin.succ_last] using h₂.2.1, fun j => h₂.2.2 j.succ⟩
          rcases ih htail₁ htail₂ with ⟨hm, hfun⟩
          subst hm
          refine ⟨rfl, fun i => ?_⟩
          refine Fin.cases ?_ ?_ i
          · exact h₁.1.trans h₂.1.symm
          · intro j
            exact hfun j

/-- Equivalence between `M.Accepts id` and
`StateTransition.Reaches M.step id (M.terminal, 0, 0)`. -/
theorem accepts_iff_reaches (M : TwoCounterMachine S) (id : ID S) :
    M.Accepts id ↔ StateTransition.Reaches M.step id (M.terminal, 0, 0) := by
  constructor
  · rintro ⟨n, hn⟩
    induction hn with
    | zero => exact Relation.ReflTransGen.refl
    | succ hstep _ ih => exact Relation.ReflTransGen.head hstep ih
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, .zero⟩
    | head hstep _ ih =>
        rcases ih with ⟨n, hn⟩
        exact ⟨n + 1, .succ hstep hn⟩

/-- At the terminal state, `(M.terminal, p, q)` is accepted iff both counters are zero. -/
theorem accepts_terminal_iff (M : TwoCounterMachine S) (p q : ℕ) :
    M.Accepts (M.terminal, p, q) ↔ p = 0 ∧ q = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    cases hn with
    | zero => exact ⟨rfl, rfl⟩
    | succ hstep _ => exact (M.not_step_terminal p q _ hstep).elim
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, .zero⟩

/-- An ID `id` halts in `M` (in the unconstrained-final-counter sense of Minsky 1961 and
Footnote 2, `main.tex:568-572`) if it reaches `(M.terminal, r, s)` for some `r, s : ℕ`. -/
def Halts (M : TwoCounterMachine S) (id : ID S) : Prop :=
  ∃ r s, StateTransition.Reaches M.step id (M.terminal, r, s)

/-- `M.Halts id` holds iff `(StateTransition.eval M.step id).Dom`. -/
theorem halts_iff_eval_dom (M : TwoCounterMachine S) (id : ID S) :
    M.Halts id ↔ (StateTransition.eval M.step id).Dom := by
  constructor
  · rintro ⟨r, s, hreach⟩
    have hmem : (M.terminal, r, s) ∈ StateTransition.eval M.step id :=
      StateTransition.mem_eval.mpr ⟨hreach, M.step_terminal r s⟩
    exact hmem.fst
  · intro hdom
    have hmem : (StateTransition.eval M.step id).get hdom ∈ StateTransition.eval M.step id :=
      Part.get_mem hdom
    rcases StateTransition.mem_eval.mp hmem with ⟨hreach, hnone⟩
    rcases hx : (StateTransition.eval M.step id).get hdom with ⟨st, r, s⟩
    rw [hx] at hreach hnone
    have hst : st = M.terminal := (M.step_eq_none_iff (st, r, s)).mp hnone
    subst hst
    exact ⟨r, s, hreach⟩

/-! ## Footnote 2: Reduction from Halting to Zero-Counter Acceptance (`main.tex:568-589`) -/

/-- State redirection used in Footnote 2 (`main.tex:573-582`): maps `M.terminal` to the first
cleanup state `Sum.inr 0` and keeps every non-terminal state as `Sum.inl s`. -/
@[expose]
def redirectState (M : TwoCounterMachine S) (s : S) : S ⊕ Fin 2 :=
  if s = M.terminal then Sum.inr 0 else Sum.inl s

/-- Instruction redirection used in `toZeroAccept` (Footnote 2, `main.tex:573-582`). -/
@[expose]
def redirectInstr (M : TwoCounterMachine S) :
    TwoCounterInstr S → TwoCounterInstr (S ⊕ Fin 2)
  | .inc c sk => .inc c (redirectState M sk)
  | .dec c sk sl => .dec c (redirectState M sk) (redirectState M sl)

/-- The machine $M'$ constructed in Footnote 2 (`main.tex:573-582` of `arXiv:2509.00644`), which
redirects transitions into $s_t$ to two cleanup states $s'_0, s'_1$ that decrement counters $A$
and $B$ to zero before entering the terminal state. -/
@[expose]
def toZeroAccept (M : TwoCounterMachine S) : TwoCounterMachine (S ⊕ Fin 2) where
  terminal := Sum.inl M.terminal
  tau
    | ⟨Sum.inl s, hs⟩ =>
        have hs' : s ≠ M.terminal := fun h => hs (congrArg Sum.inl h)
        redirectInstr M (M.tau ⟨s, hs'⟩)
    | ⟨Sum.inr ⟨0, _⟩, _⟩ => .dec .A (Sum.inr 0) (Sum.inr 1)
    | ⟨Sum.inr ⟨1, _⟩, _⟩ => .dec .B (Sum.inr 1) (Sum.inl M.terminal)

private theorem toZeroAccept_drainB (M : TwoCounterMachine S) (q : ℕ) :
    StateTransition.Reaches M.toZeroAccept.step
      (Sum.inr 1, 0, q) (Sum.inl M.terminal, 0, 0) := by
  induction q with
  | zero =>
      refine Relation.ReflTransGen.single ?_
      change M.toZeroAccept.step (Sum.inr 1, 0, 0) = some (Sum.inl M.terminal, 0, 0)
      simp [step, toZeroAccept]
  | succ q ih =>
      refine Relation.ReflTransGen.head ?_ ih
      change M.toZeroAccept.step (Sum.inr 1, 0, q + 1) = some (Sum.inr 1, 0, q)
      simp [step, toZeroAccept]

private theorem toZeroAccept_drainA (M : TwoCounterMachine S) (p q : ℕ) :
    StateTransition.Reaches M.toZeroAccept.step
      (Sum.inr 0, p, q) (Sum.inl M.terminal, 0, 0) := by
  induction p with
  | zero =>
      refine Relation.ReflTransGen.head ?_ (toZeroAccept_drainB M q)
      change M.toZeroAccept.step (Sum.inr 0, 0, q) = some (Sum.inr 1, 0, q)
      simp [step, toZeroAccept]
  | succ p ih =>
      refine Relation.ReflTransGen.head ?_ ih
      change M.toZeroAccept.step (Sum.inr 0, p + 1, q) = some (Sum.inr 0, p, q)
      simp [step, toZeroAccept]

private theorem toZeroAccept_step_of_step {M : TwoCounterMachine S}
    {s₁ s₂ : S} {p₁ q₁ p₂ q₂ : ℕ}
    (h : M.step (s₁, p₁, q₁) = some (s₂, p₂, q₂)) :
    M.toZeroAccept.step (Sum.inl s₁, p₁, q₁) = some (redirectState M s₂, p₂, q₂) := by
  have hs₁ : s₁ ≠ M.terminal := fun hEq => by simp [hEq] at h
  simp only [step, hs₁, ↓reduceDIte] at h
  simp only [step, toZeroAccept, redirectInstr, Sum.inl.injEq, hs₁, ↓reduceDIte]
  cases htau : M.tau ⟨s₁, hs₁⟩ with
  | inc c sk =>
      rw [htau] at h
      cases c <;> simp only at h ⊢ <;> cases h <;> rfl
  | dec c sk sl =>
      rw [htau] at h
      cases c with
      | A =>
          by_cases hp : p₁ > 0 <;> simp only [hp, ↓reduceIte] at h ⊢ <;> cases h <;> rfl
      | B =>
          by_cases hq : q₁ > 0 <;> simp only [hq, ↓reduceIte] at h ⊢ <;> cases h <;> rfl

/-- **Footnote 2 Equivalence** (`main.tex:570-589` of `arXiv:2509.00644`): for any two-counter
machine $M = (S, s_t, \tau)$ and any ID $(s, p, q)$, $M$ halts from $(s, p, q)$ with arbitrary
final counter values if and only if $(M.\mathrm{redirectState}\; s, p, q)$ is accepted by
`M.toZeroAccept`. -/
theorem halts_iff_toZeroAccept_accepts (M : TwoCounterMachine S) (s : S) (p q : ℕ) :
    M.Halts (s, p, q) ↔ M.toZeroAccept.Accepts (M.redirectState s, p, q) := by
  rw [accepts_iff_reaches]
  change M.Halts (s, p, q) ↔
    StateTransition.Reaches M.toZeroAccept.step (M.redirectState s, p, q) (Sum.inl M.terminal, 0, 0)
  constructor
  · rintro ⟨r, t, hreach⟩
    have hsim : ∀ x y : ID S, StateTransition.Reaches M.step x y → y.1 = M.terminal →
        StateTransition.Reaches M.toZeroAccept.step (M.redirectState x.1, x.2.1, x.2.2)
          (Sum.inl M.terminal, 0, 0) := by
      intro x y hxy hy
      induction hxy using Relation.ReflTransGen.head_induction_on with
      | refl =>
          rcases y with ⟨sy, ry, ty⟩
          simp only at hy
          simp only [redirectState, hy, ↓reduceIte]
          exact toZeroAccept_drainA M ry ty
      | @head a c hstep hrest ih =>
          rcases a with ⟨sx, px, qx⟩
          rcases c with ⟨sm, pm, qm⟩
          have hsx : sx ≠ M.terminal := fun hEq => by simp [hEq] at hstep
          have hred : M.redirectState sx = Sum.inl sx := by simp [redirectState, hsx]
          rw [hred]
          exact Relation.ReflTransGen.head (toZeroAccept_step_of_step hstep) ih
    exact hsim (s, p, q) (M.terminal, r, t) hreach rfl
  · intro hreach
    by_cases hs : s = M.terminal
    · subst hs
      exact ⟨p, q, Relation.ReflTransGen.refl⟩
    · have hred : M.redirectState s = Sum.inl s := by simp [redirectState, hs]
      rw [hred] at hreach
      have haux : ∀ x : ID (S ⊕ Fin 2),
          StateTransition.Reaches M.toZeroAccept.step x (Sum.inl M.terminal, 0, 0) →
          ∀ s₀ p₀ q₀, x = (Sum.inl s₀, p₀, q₀) → M.Halts (s₀, p₀, q₀) := by
        intro x hx
        induction hx using Relation.ReflTransGen.head_induction_on with
        | refl =>
            intro s₀ p₀ q₀ heq
            cases heq
            exact ⟨0, 0, Relation.ReflTransGen.refl⟩
        | head hstep hrest ih =>
            intro s₀ p₀ q₀ heq
            subst heq
            by_cases hs₀ : s₀ = M.terminal
            · subst hs₀
              exact ⟨p₀, q₀, Relation.ReflTransGen.refl⟩
            · cases hnext : M.step (s₀, p₀, q₀) with
              | none => exact ((M.step_eq_none_iff _).mp hnext |> hs₀).elim
              | some nxt =>
                  rcases nxt with ⟨s₁, p₁, q₁⟩
                  have hstep' := toZeroAccept_step_of_step hnext
                  have heqMid : (M.redirectState s₁, p₁, q₁) = _ :=
                    Option.some.inj (hstep'.symm.trans hstep)
                  by_cases hs₁ : s₁ = M.terminal
                  · subst hs₁
                    exact ⟨p₁, q₁, Relation.ReflTransGen.single hnext⟩
                  · have hred₁ : M.redirectState s₁ = Sum.inl s₁ := by simp [redirectState, hs₁]
                    rw [hred₁] at heqMid
                    rcases ih s₁ p₁ q₁ heqMid.symm with ⟨r, t, hr⟩
                    exact ⟨r, t, Relation.ReflTransGen.head hnext hr⟩
      exact haux (Sum.inl s, p, q) hreach s p q rfl

/-- Specialization of Footnote 2 to any non-terminal state `s ≠ M.terminal`. -/
theorem halts_iff_toZeroAccept_accepts_of_ne (M : TwoCounterMachine S) {s : S}
    (hs : s ≠ M.terminal) (p q : ℕ) :
    M.Halts (s, p, q) ↔ M.toZeroAccept.Accepts (Sum.inl s, p, q) := by
  simpa [redirectState, hs] using M.halts_iff_toZeroAccept_accepts s p q

/-! ## Reindexing States Along an Equivalence -/

/-- Transport a two-counter machine along an equivalence of state types `e : S ≃ S'`. -/
def reindex {S' : Type v} (M : TwoCounterMachine S) (e : S ≃ S') : TwoCounterMachine S' where
  terminal := e M.terminal
  tau s :=
    have hne : e.symm s.1 ≠ M.terminal := fun h =>
      s.2 (by simpa [h] using (e.apply_symm_apply s.1).symm)
    match M.tau ⟨e.symm s.1, hne⟩ with
    | .inc c sk => .inc c (e sk)
    | .dec c sk sl => .dec c (e sk) (e sl)

/-- Reindexing commutes with `step`. -/
theorem reindex_step {S' : Type v} [DecidableEq S'] (M : TwoCounterMachine S) (e : S ≃ S')
    (s : S) (p q : ℕ) :
    (M.reindex e).step (e s, p, q) =
      (M.step (s, p, q)).map fun x => (e x.1, x.2.1, x.2.2) := by
  simp only [step, reindex]
  by_cases hs : s = M.terminal
  · subst hs
    simp
  · have hes : e s ≠ e M.terminal := fun h => hs (e.injective h)
    simp only [hs, hes, ↓reduceDIte, Equiv.symm_apply_apply]
    cases M.tau ⟨s, hs⟩ with
    | inc c sk => cases c <;> rfl
    | dec c sk sl => cases c <;> split_ifs <;> rfl

/-- Acceptance is preserved and reflected by `reindex`. -/
theorem reindex_accepts_iff {S' : Type v} [DecidableEq S'] (M : TwoCounterMachine S) (e : S ≃ S')
    (s : S) (p q : ℕ) :
    (M.reindex e).Accepts (e s, p, q) ↔ M.Accepts (s, p, q) := by
  let f : ID S → ID S' := fun x => (e x.1, x.2.1, x.2.2)
  have hf_inj : Function.Injective f := by
    rintro ⟨s₁, p₁, q₁⟩ ⟨s₂, p₂, q₂⟩ h
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (e.injective h.1) (Prod.ext h.2.1 h.2.2)
  have hstep : ∀ x : ID S, (M.reindex e).step (f x) = (M.step x).map f := fun ⟨s₀, p₀, q₀⟩ =>
    M.reindex_step e s₀ p₀ q₀
  have hreaches : ∀ x y : ID S,
      StateTransition.Reaches (M.reindex e).step (f x) (f y) ↔
        StateTransition.Reaches M.step x y := by
    intro x y
    constructor
    · intro h
      have hgen : ∀ a b : ID S', StateTransition.Reaches (M.reindex e).step a b →
          ∀ x₀ y₀ : ID S, a = f x₀ → b = f y₀ → StateTransition.Reaches M.step x₀ y₀ := by
        intro a b hab
        induction hab using Relation.ReflTransGen.head_induction_on with
        | refl =>
            intro x₀ y₀ ha hb
            rw [hf_inj (ha.symm.trans hb)]
            exact Relation.ReflTransGen.refl
        | head hs' _ ih =>
            intro x₀ y₀ ha hb
            subst ha
            rw [hstep] at hs'
            rcases Option.map_eq_some_iff.mp hs' with ⟨z, hz, rfl⟩
            exact Relation.ReflTransGen.head hz (ih z y₀ rfl hb)
      exact hgen (f x) (f y) h x y rfl rfl
    · intro h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | @head a c hs' _ ih =>
          have hs'' : (M.reindex e).step (f a) = some (f c) := by
            rw [hstep, hs']
            rfl
          exact Relation.ReflTransGen.head hs'' ih
  rw [accepts_iff_reaches, accepts_iff_reaches]
  exact hreaches (s, p, q) (M.terminal, 0, 0)

end TwoCounterMachine

end Papers.arxiv_2509_00644
