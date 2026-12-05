module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. I. Farrán, J. C. Rosales, R.
   Tapia-Ramos, A. Vigneron-Tenorio, "On some affine semigroups characterized by a finite-state
   automata", arXiv:2510.13612 (v1), https://arxiv.org/abs/2510.13612. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Papers.arxiv_2510_13612.MonomialInvariants

/-!
# Automata Associated to $\mathcal{C}$-Semigroups

This module formalizes the deterministic finite-state automaton definitions and the automaton
$M(S)$ associated to a $\mathcal{C}$-semigroup $S$ from Section 2 (`\label{Sec2}`, lines 151–227)
of J. I. Farrán, J. C. Rosales, R. Tapia-Ramos, and A. Vigneron-Tenorio, *On some affine
semigroups characterized by a finite-state automata* (`arXiv:2510.13612v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2510_13612.IsDeadState`, `Papers.arxiv_2510_13612.IsReachableState`,
  `Papers.arxiv_2510_13612.IsConnectedDFA`: dead states, reachability, and connectedness for
  Mathlib's `DFA`.
- `Papers.arxiv_2510_13612.smallMsg`, `Papers.arxiv_2510_13612.qPSet`,
  `Papers.arxiv_2510_13612.automatonAlphabet`, `Papers.arxiv_2510_13612.AutomatonState`,
  `Papers.arxiv_2510_13612.SemigroupDFAState`, `Papers.arxiv_2510_13612.semigroupDFA`:
  the automaton $M(S) = (\Sigma, \mathcal{A}, \sigma_0, F, f)$ associated to a
  $\mathcal{C}$-semigroup $S$, with finiteness of $\mathcal{A}$ and $\Sigma$.
- `Papers.arxiv_2510_13612.reachable_of_mem_smallElements`,
  `Papers.arxiv_2510_13612.reducedAlphabet`, `Papers.arxiv_2510_13612.semigroupDFAReduced`:
  reachability of every small element $\mathrm{N}(S)$ in $M(S)$ and the reduced automaton
  omitting $Q_P$ (Remark 5).

## Source correspondence

- Section 2, Definition 3 (`Csemig_and_automata_arXiv.tex`, lines 156–180): `IsDeadState`,
  `IsReachableState`, `IsConnectedDFA`.
- Section 2, Definition 4 (lines 181–223): `smallMsg`, `qPSet`, `automatonAlphabet`,
  `AutomatonState`, `SemigroupDFAState`, `semigroupDFA`, `finite_semigroupDFAState`,
  `finite_coe_automatonAlphabet`.
- Section 2, Remark 5 (lines 225–227): `reachable_of_mem_smallElements`, `reducedAlphabet`,
  `semigroupDFAReduced`.

## Formalization Notes

None in this module (the language characterizations, Theorem 8, and counterexamples appear in
`AutomataLanguage.lean` and `AutomataCounterexamples.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_13612

open scoped MonomialOrder

section DFAPredicates

/-- A state `s` of a `DFA` is a dead state if every transition out of `s` returns to `s`
(`Csemig_and_automata_arXiv.tex`, Section 2, line 177). -/
def IsDeadState {α σ : Type*} (M : DFA α σ) (s : σ) : Prop :=
  ∀ a : α, M.step s a = s

lemma isDeadState_def {α σ : Type*} (M : DFA α σ) (s : σ) :
    IsDeadState M s = ∀ a : α, M.step s a = s := by
  rfl

@[simp]
theorem isDeadState_iff {α σ : Type*} {M : DFA α σ} {s : σ} :
    IsDeadState M s ↔ ∀ a : α, M.step s a = s := by
  rfl

theorem IsDeadState.evalFrom_eq {α σ : Type*} {M : DFA α σ} {s : σ}
    (hs : IsDeadState M s) (w : List α) : M.evalFrom s w = s := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [DFA.evalFrom_cons, hs a, ih]

/-- A state `s` of a `DFA` is reachable if some word `w` drives `M` from `M.start` to `s`
(`Csemig_and_automata_arXiv.tex`, Section 2, line 179). -/
def IsReachableState {α σ : Type*} (M : DFA α σ) (s : σ) : Prop :=
  ∃ w : List α, M.eval w = s

lemma isReachableState_def {α σ : Type*} (M : DFA α σ) (s : σ) :
    IsReachableState M s = ∃ w : List α, M.eval w = s := by
  rfl

@[simp]
theorem isReachableState_iff {α σ : Type*} {M : DFA α σ} {s : σ} :
    IsReachableState M s ↔ ∃ w : List α, M.eval w = s := by
  rfl

theorem isReachableState_start {α σ : Type*} (M : DFA α σ) :
    IsReachableState M M.start :=
  ⟨[], rfl⟩

theorem IsReachableState.step {α σ : Type*} {M : DFA α σ} {s : σ}
    (hs : IsReachableState M s) (a : α) : IsReachableState M (M.step s a) := by
  obtain ⟨w, rfl⟩ := hs
  exact ⟨w ++ [a], M.eval_append_singleton w a⟩

/-- A `DFA` is connected if every state is reachable from `M.start`
(`Csemig_and_automata_arXiv.tex`, Section 2, line 179). -/
def IsConnectedDFA {α σ : Type*} (M : DFA α σ) : Prop :=
  ∀ s : σ, IsReachableState M s

lemma isConnectedDFA_def {α σ : Type*} (M : DFA α σ) :
    IsConnectedDFA M = ∀ s : σ, IsReachableState M s := by
  rfl

@[simp]
theorem isConnectedDFA_iff {α σ : Type*} {M : DFA α σ} :
    IsConnectedDFA M ↔ ∀ s : σ, IsReachableState M s := by
  rfl

private lemma mem_accepts_nil_iff {α σ : Type*} (M : DFA α σ) :
    [] ∈ M.accepts ↔ M.start ∈ M.accept := by
  rw [DFA.mem_accepts, DFA.eval_nil]

end DFAPredicates

section SemigroupAutomaton

/-- The set $G = \mathrm{msg}(S) \cap \mathrm{N}(S)$ of small minimal generators of $S$
(`Csemig_and_automata_arXiv.tex`, Section 2, line 183). -/
def smallMsg {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) : Set (Fin d →₀ ℕ) :=
  msg S ∩ smallElements C m S

lemma smallMsg_def {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) :
    smallMsg C m S = msg S ∩ smallElements C m S := by
  rfl

@[simp, grind =]
theorem mem_smallMsg_iff {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} {x : Fin d →₀ ℕ} :
    x ∈ smallMsg C m S ↔ x ∈ msg S ∧ x ∈ smallElements C m S := by
  rfl

theorem smallMsg_subset_smallElements {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) :
    smallMsg C m S ⊆ smallElements C m S :=
  Set.inter_subset_right

theorem zero_notMem_smallMsg {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) :
    (0 : Fin d →₀ ℕ) ∉ smallMsg C m S :=
  fun hx ↦ zero_notMem_msg S hx.1

theorem HasFiniteInitialSegments.finite_smallMsg {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hfis : HasFiniteInitialSegments C m) (hS : IsCSemigroup C S) :
    (smallMsg C m S).Finite :=
  (hfis.finite_smallElements hS).subset (smallMsg_subset_smallElements C m S)

/-- The set $Q_P = \{s \in \mathrm{N}(S) \setminus \{0\} \mid \forall p \in P,\; s - p \notin S\}$
(`Csemig_and_automata_arXiv.tex`, Section 2, line 183). -/
def qPSet {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ)) : Set (Fin d →₀ ℕ) :=
  {s ∈ smallElements C m S |
    s ≠ 0 ∧ ∀ p ∈ P, natToIntFinsupp d s - natToIntFinsupp d p ∉
      natToIntFinsupp d '' (S : Set (Fin d →₀ ℕ))}

lemma qPSet_def {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ)) :
    qPSet C m S P = {s ∈ smallElements C m S |
      s ≠ 0 ∧ ∀ p ∈ P, natToIntFinsupp d s - natToIntFinsupp d p ∉
        natToIntFinsupp d '' (S : Set (Fin d →₀ ℕ))} := by
  rfl

@[simp, grind =]
theorem mem_qPSet_iff {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} {P : Set (Fin d →₀ ℕ)} {s : Fin d →₀ ℕ} :
    s ∈ qPSet C m S P ↔
      s ∈ smallElements C m S ∧ s ≠ 0 ∧ ∀ p ∈ P, ¬ ∃ t ∈ S, t + p = s := by
  rw [qPSet_def, Set.mem_ofPred_eq]
  simp_rw [sub_mem_range_natToIntFinsupp_iff]
  rfl

theorem qPSet_subset_smallElements {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ)) :
    qPSet C m S P ⊆ smallElements C m S :=
  fun _ hs ↦ hs.1

theorem zero_notMem_qPSet {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ)) :
    (0 : Fin d →₀ ℕ) ∉ qPSet C m S P :=
  fun hs ↦ (mem_qPSet_iff.mp hs).2.1 rfl

theorem HasFiniteInitialSegments.finite_qPSet {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hfis : HasFiniteInitialSegments C m) (hS : IsCSemigroup C S)
    (P : Set (Fin d →₀ ℕ)) : (qPSet C m S P).Finite :=
  (hfis.finite_smallElements hS).subset (qPSet_subset_smallElements C m S P)

/-- The alphabet $\mathcal{A} = P \cup G \cup Q_P$ of the automaton $M(S)$
(`Csemig_and_automata_arXiv.tex`, Section 2, line 189). -/
def automatonAlphabet {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ)) : Set (Fin d →₀ ℕ) :=
  P ∪ smallMsg C m S ∪ qPSet C m S P

lemma automatonAlphabet_def {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ)) :
    automatonAlphabet C m S P = P ∪ smallMsg C m S ∪ qPSet C m S P := by
  rfl

@[simp, grind =]
theorem mem_automatonAlphabet_iff {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} {P : Set (Fin d →₀ ℕ)} {a : Fin d →₀ ℕ} :
    a ∈ automatonAlphabet C m S P ↔
      a ∈ P ∨ a ∈ smallMsg C m S ∨ a ∈ qPSet C m S P := by
  rw [automatonAlphabet_def, Set.mem_union, Set.mem_union, or_assoc]

theorem subset_automatonAlphabet_left {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ)) :
    P ⊆ automatonAlphabet C m S P :=
  fun _ ha ↦ mem_automatonAlphabet_iff.mpr (.inl ha)

theorem smallMsg_subset_automatonAlphabet {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ)) :
    smallMsg C m S ⊆ automatonAlphabet C m S P :=
  fun _ ha ↦ mem_automatonAlphabet_iff.mpr (.inr (.inl ha))

theorem qPSet_subset_automatonAlphabet {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ)) :
    qPSet C m S P ⊆ automatonAlphabet C m S P :=
  fun _ ha ↦ mem_automatonAlphabet_iff.mpr (.inr (.inr ha))

theorem zero_notMem_automatonAlphabet {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} {P : Set (Fin d →₀ ℕ)} (h0 : (0 : Fin d →₀ ℕ) ∉ P) :
    (0 : Fin d →₀ ℕ) ∉ automatonAlphabet C m S P := by
  rw [mem_automatonAlphabet_iff]
  rintro (h | h | h)
  · exact h0 h
  · exact zero_notMem_smallMsg C m S h
  · exact zero_notMem_qPSet C m S P h

theorem finite_automatonAlphabet {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} {P : Set (Fin d →₀ ℕ)} (hP : P.Finite)
    (hfis : HasFiniteInitialSegments C m) (hS : IsCSemigroup C S) :
    (automatonAlphabet C m S P).Finite :=
  (hP.union (hfis.finite_smallMsg hS)).union (hfis.finite_qPSet hS P)

theorem finite_coe_automatonAlphabet {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} {P : Set (Fin d →₀ ℕ)} (hP : P.Finite)
    (hfis : HasFiniteInitialSegments C m) (hS : IsCSemigroup C S) :
    Finite ↥(automatonAlphabet C m S P) :=
  (finite_automatonAlphabet hP hfis hS).to_subtype

/-- Ambient state tag for `M(S)`: lattice elements `elem x`, the tail-accepting state `kappa`,
and the dead state `chi` (`Csemig_and_automata_arXiv.tex`, Section 2, line 188). -/
inductive AutomatonState (d : ℕ) : Type
  | elem (x : Fin d →₀ ℕ)
  | kappa
  | chi
  deriving DecidableEq

theorem insert_zero_smallElements_eq {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hS : IsCSemigroup C S) (hne : S ≠ C) :
    insert 0 (smallElements C m S) = smallElements C m S :=
  Set.insert_eq_of_mem (zero_mem_smallElements hS hne)

/-- State type $\Sigma = (\{0\} \cup \mathrm{N}(S)) \cup \{\kappa, \chi\}$ of `semigroupDFA`;
when $S \neq \mathcal{C}$, $0 \in \mathrm{N}(S)$ so this equals $\mathrm{N}(S) \cup
\{\kappa, \chi\}$, while `insert 0` keeps the initial state $\sigma_0 = 0$ total even when
$S = \mathcal{C}$. -/
def SemigroupDFAState {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) : Type :=
  {σ : AutomatonState d //
    σ = .kappa ∨ σ = .chi ∨ ∃ x ∈ insert 0 (smallElements C m S), σ = .elem x}

namespace SemigroupDFAState

/-- Underlying `AutomatonState d` of a `SemigroupDFAState`. -/
def toState {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)}
    {S : AddSubmonoid (Fin d →₀ ℕ)} (σ : SemigroupDFAState C m S) : AutomatonState d :=
  σ.1

@[ext]
theorem ext {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)}
    {σ₁ σ₂ : SemigroupDFAState C m S} (h : σ₁.toState = σ₂.toState) : σ₁ = σ₂ :=
  Subtype.ext h

theorem toState_injective {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} :
    Function.Injective (toState (C := C) (m := m) (S := S)) :=
  fun _ _ h ↦ ext h

/-- Construct a lattice-element state in `SemigroupDFAState C m S`. -/
def elemState {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)}
    {x : Fin d →₀ ℕ} (hx : x ∈ insert 0 (smallElements C m S)) : SemigroupDFAState C m S :=
  ⟨.elem x, .inr (.inr ⟨x, hx, rfl⟩)⟩

/-- Construct a lattice-element state from membership in `smallElements C m S`. -/
def elemOfSmall {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)}
    {x : Fin d →₀ ℕ} (hx : x ∈ smallElements C m S) : SemigroupDFAState C m S :=
  elemState (Set.mem_insert_of_mem 0 hx)

/-- Initial state $\sigma_0 = 0$. -/
def startState {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) : SemigroupDFAState C m S :=
  elemState (Set.mem_insert 0 _)

/-- Accepting sink-like state $\kappa$ for elements beyond $\mathrm{Fb}(S)$. -/
def kappaState {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) : SemigroupDFAState C m S :=
  ⟨.kappa, .inl rfl⟩

/-- Dead state $\chi$. -/
def chiState {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) : SemigroupDFAState C m S :=
  ⟨.chi, .inr (.inl rfl)⟩

@[simp]
theorem toState_elemState {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} {x : Fin d →₀ ℕ}
    (hx : x ∈ insert 0 (smallElements C m S)) :
    (elemState hx).toState = AutomatonState.elem x := by
  rfl

@[simp]
theorem elemOfSmall_eq_elemState {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} {x : Fin d →₀ ℕ} (hx : x ∈ smallElements C m S) :
    elemOfSmall hx = elemState (Set.mem_insert_of_mem 0 hx) := by
  rfl

theorem toState_elemOfSmall {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} {x : Fin d →₀ ℕ} (hx : x ∈ smallElements C m S) :
    (elemOfSmall hx).toState = AutomatonState.elem x := by
  rfl

@[simp]
theorem toState_startState {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) :
    (startState C m S).toState = AutomatonState.elem 0 := by
  rfl

@[simp]
theorem toState_kappaState {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) :
    (kappaState C m S).toState = AutomatonState.kappa := by
  rfl

@[simp]
theorem toState_chiState {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) :
    (chiState C m S).toState = AutomatonState.chi := by
  rfl

@[simp]
theorem elemState_inj {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)}
    {x y : Fin d →₀ ℕ} (hx : x ∈ insert 0 (smallElements C m S))
    (hy : y ∈ insert 0 (smallElements C m S)) :
    elemState hx = elemState hy ↔ x = y :=
  ⟨fun h ↦ by injection congrArg toState h, fun h ↦ by subst h; rfl⟩

@[simp]
theorem elemState_zero_eq_startState {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hx : (0 : Fin d →₀ ℕ) ∈ insert 0 (smallElements C m S)) :
    elemState hx = startState C m S :=
  ext rfl

@[simp]
theorem startState_ne_kappaState {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) :
    startState C m S ≠ kappaState C m S :=
  fun h ↦ by have h' := congrArg toState h; cases h'

@[simp]
theorem kappaState_ne_startState {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) :
    kappaState C m S ≠ startState C m S :=
  (startState_ne_kappaState C m S).symm

@[simp]
theorem startState_ne_chiState {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) :
    startState C m S ≠ chiState C m S :=
  fun h ↦ by have h' := congrArg toState h; cases h'

@[simp]
theorem chiState_ne_startState {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) :
    chiState C m S ≠ startState C m S :=
  (startState_ne_chiState C m S).symm

@[simp]
theorem kappaState_ne_chiState {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) :
    kappaState C m S ≠ chiState C m S :=
  fun h ↦ by have h' := congrArg toState h; cases h'

@[simp]
theorem chiState_ne_kappaState {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) :
    chiState C m S ≠ kappaState C m S :=
  (kappaState_ne_chiState C m S).symm

@[simp]
theorem elemState_ne_kappaState {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} {x : Fin d →₀ ℕ}
    (hx : x ∈ insert 0 (smallElements C m S)) :
    elemState hx ≠ kappaState C m S :=
  fun h ↦ by have h' := congrArg toState h; cases h'

@[simp]
theorem elemState_ne_chiState {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} {x : Fin d →₀ ℕ}
    (hx : x ∈ insert 0 (smallElements C m S)) :
    elemState hx ≠ chiState C m S :=
  fun h ↦ by have h' := congrArg toState h; cases h'

theorem cases_eq {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)} {m : MonomialOrder (Fin d)}
    (σ : SemigroupDFAState C m S) :
    σ = kappaState C m S ∨ σ = chiState C m S ∨
      ∃ x, ∃ hx : x ∈ insert 0 (smallElements C m S), σ = elemState hx := by
  rcases σ.2 with h | h | ⟨x, hx, h⟩
  · exact .inl (ext h)
  · exact .inr (.inl (ext h))
  · exact .inr (.inr ⟨x, hx, ext h⟩)

end SemigroupDFAState

/-- Decidable equality on the state type `SemigroupDFAState C m S` via underlying `AutomatonState`
comparison. -/
instance instDecidableEqSemigroupDFAState {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) :
    DecidableEq (SemigroupDFAState C m S) :=
  fun a b ↦ decidable_of_iff (a.toState = b.toState)
    ⟨SemigroupDFAState.ext, congrArg SemigroupDFAState.toState⟩

theorem finite_semigroupDFAState {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} (hfis : HasFiniteInitialSegments C m) (hS : IsCSemigroup C S) :
    Finite (SemigroupDFAState C m S) := by
  let U : Set (AutomatonState d) :=
    {.kappa, .chi} ∪ AutomatonState.elem '' insert 0 (smallElements C m S)
  have hU : U.Finite :=
    (Set.toFinite _).union (((hfis.finite_smallElements hS).insert 0).image AutomatonState.elem)
  have hfinU : Finite U := hU.to_subtype
  refine Finite.of_injective
    (fun σ : SemigroupDFAState C m S ↦ (⟨σ.toState, ?_⟩ : U)) (fun σ₁ σ₂ h ↦ ?_)
  · rcases σ.2 with h | h | ⟨x, hx, h⟩
    · exact .inl (Or.inl h)
    · exact .inl (Or.inr h)
    · exact .inr ⟨x, hx, h.symm⟩
  · exact SemigroupDFAState.ext (congrArg (Subtype.val : U → AutomatonState d) h)

private def semigroupDFAStep {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (σ : SemigroupDFAState C m S) (a : ↥(automatonAlphabet C m S P)) :
    SemigroupDFAState C m S := by
  classical
  exact match σ.1 with
  | .elem x =>
    if x = 0 then
      if ha : a.1 ∈ smallElements C m S ∧ a.1 ≠ 0 then
        SemigroupDFAState.elemOfSmall ha.1
      else if a.1 ∈ S then
        SemigroupDFAState.kappaState C m S
      else
        SemigroupDFAState.chiState C m S
    else
      if ha : a.1 ∈ P ∧ x + a.1 ∈ smallElements C m S then
        SemigroupDFAState.elemOfSmall ha.2
      else if a.1 ∈ P ∧ x + a.1 ∈ S then
        SemigroupDFAState.kappaState C m S
      else
        SemigroupDFAState.chiState C m S
  | .kappa =>
    if a.1 ∈ P then
      SemigroupDFAState.kappaState C m S
    else
      SemigroupDFAState.chiState C m S
  | .chi => SemigroupDFAState.chiState C m S

/-- The finite-state automaton $M(S) = (\Sigma, \mathcal{A}, \sigma_0, F, f)$ associated to a
$\mathcal{C}$-semigroup $S$ (`Csemig_and_automata_arXiv.tex`, Section 2, Definition 4, lines
185–223). -/
def semigroupDFA {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ)) :
    DFA ↥(automatonAlphabet C m S P) (SemigroupDFAState C m S) where
  step := semigroupDFAStep C m S P
  start := SemigroupDFAState.startState C m S
  accept := {σ | σ ≠ SemigroupDFAState.startState C m S ∧ σ ≠ SemigroupDFAState.chiState C m S}

@[simp]
theorem semigroupDFA_start {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ)) :
    (semigroupDFA C m S P).start = SemigroupDFAState.startState C m S := by
  rfl

@[simp]
theorem mem_semigroupDFA_accept_iff {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    {σ : SemigroupDFAState C m S} :
    σ ∈ (semigroupDFA C m S P).accept ↔
      σ ≠ SemigroupDFAState.startState C m S ∧ σ ≠ SemigroupDFAState.chiState C m S := by
  rfl

@[simp]
theorem nil_notMem_semigroupDFA_accepts {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ)) :
    [] ∉ (semigroupDFA C m S P).accepts := by
  simp [DFA.mem_accepts]

theorem kappaState_mem_semigroupDFA_accept {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ)) :
    SemigroupDFAState.kappaState C m S ∈ (semigroupDFA C m S P).accept := by
  simp

theorem elemOfSmall_mem_semigroupDFA_accept {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    {x : Fin d →₀ ℕ} (hx : x ∈ smallElements C m S) (hx0 : x ≠ 0) :
    SemigroupDFAState.elemOfSmall hx ∈ (semigroupDFA C m S P).accept := by
  refine ⟨fun h ↦ hx0 ?_, SemigroupDFAState.elemState_ne_chiState _⟩
  injection congrArg SemigroupDFAState.toState h

theorem semigroupDFA_step_start_of_smallElements {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    {a : ↥(automatonAlphabet C m S P)} (ha : a.1 ∈ smallElements C m S) (ha0 : a.1 ≠ 0) :
    (semigroupDFA C m S P).step (SemigroupDFAState.startState C m S) a =
      SemigroupDFAState.elemOfSmall ha := by
  change semigroupDFAStep C m S P (SemigroupDFAState.startState C m S) a = _
  dsimp only [semigroupDFAStep, SemigroupDFAState.startState, SemigroupDFAState.elemState]
  rw [ite_eq_left rfl, dite_eq_left_of_eq_true (eq_true ⟨ha, ha0⟩)]

theorem semigroupDFA_step_start_of_not_smallElements_of_mem {d : ℕ}
    (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    {a : ↥(automatonAlphabet C m S P)}
    (haN : ¬ (a.1 ∈ smallElements C m S ∧ a.1 ≠ 0)) (haS : a.1 ∈ S) :
    (semigroupDFA C m S P).step (SemigroupDFAState.startState C m S) a =
      SemigroupDFAState.kappaState C m S := by
  change semigroupDFAStep C m S P (SemigroupDFAState.startState C m S) a = _
  dsimp only [semigroupDFAStep, SemigroupDFAState.startState, SemigroupDFAState.elemState]
  rw [ite_eq_left rfl, dite_eq_right_of_eq_false (eq_false haN), ite_eq_left haS]

theorem semigroupDFA_step_start_of_not_mem {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    {a : ↥(automatonAlphabet C m S P)} (haS : a.1 ∉ S) :
    (semigroupDFA C m S P).step (SemigroupDFAState.startState C m S) a =
      SemigroupDFAState.chiState C m S := by
  change semigroupDFAStep C m S P (SemigroupDFAState.startState C m S) a = _
  dsimp only [semigroupDFAStep, SemigroupDFAState.startState, SemigroupDFAState.elemState]
  rw [ite_eq_left rfl,
    dite_eq_right_of_eq_false (eq_false (fun h ↦ haS (smallElements_subset C m S h.1))),
    ite_eq_right haS]

theorem semigroupDFA_step_elem_of_smallElements {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    {x : Fin d →₀ ℕ} (hx : x ∈ insert 0 (smallElements C m S)) (hx0 : x ≠ 0)
    {a : ↥(automatonAlphabet C m S P)} (haP : a.1 ∈ P)
    (haN : x + a.1 ∈ smallElements C m S) :
    (semigroupDFA C m S P).step (SemigroupDFAState.elemState hx) a =
      SemigroupDFAState.elemOfSmall haN := by
  change semigroupDFAStep C m S P (SemigroupDFAState.elemState hx) a = _
  dsimp only [semigroupDFAStep, SemigroupDFAState.elemState]
  rw [ite_eq_right hx0, dite_eq_left_of_eq_true (eq_true ⟨haP, haN⟩)]

theorem semigroupDFA_step_elem_of_not_smallElements_of_mem {d : ℕ}
    (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    {x : Fin d →₀ ℕ} (hx : x ∈ insert 0 (smallElements C m S)) (hx0 : x ≠ 0)
    {a : ↥(automatonAlphabet C m S P)} (haP : a.1 ∈ P)
    (haN : x + a.1 ∉ smallElements C m S) (haS : x + a.1 ∈ S) :
    (semigroupDFA C m S P).step (SemigroupDFAState.elemState hx) a =
      SemigroupDFAState.kappaState C m S := by
  change semigroupDFAStep C m S P (SemigroupDFAState.elemState hx) a = _
  dsimp only [semigroupDFAStep, SemigroupDFAState.elemState]
  rw [ite_eq_right hx0, dite_eq_right_of_eq_false (eq_false (fun h ↦ haN h.2)),
    ite_eq_left ⟨haP, haS⟩]

theorem semigroupDFA_step_elem_of_not_mem_P {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    {x : Fin d →₀ ℕ} (hx : x ∈ insert 0 (smallElements C m S)) (hx0 : x ≠ 0)
    {a : ↥(automatonAlphabet C m S P)} (haP : a.1 ∉ P) :
    (semigroupDFA C m S P).step (SemigroupDFAState.elemState hx) a =
      SemigroupDFAState.chiState C m S := by
  change semigroupDFAStep C m S P (SemigroupDFAState.elemState hx) a = _
  dsimp only [semigroupDFAStep, SemigroupDFAState.elemState]
  rw [ite_eq_right hx0, dite_eq_right_of_eq_false (eq_false (fun h ↦ haP h.1)),
    ite_eq_right (fun h ↦ haP h.1)]

theorem semigroupDFA_step_elem_of_not_mem_S {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    {x : Fin d →₀ ℕ} (hx : x ∈ insert 0 (smallElements C m S)) (hx0 : x ≠ 0)
    {a : ↥(automatonAlphabet C m S P)} (haS : x + a.1 ∉ S) :
    (semigroupDFA C m S P).step (SemigroupDFAState.elemState hx) a =
      SemigroupDFAState.chiState C m S := by
  change semigroupDFAStep C m S P (SemigroupDFAState.elemState hx) a = _
  dsimp only [semigroupDFAStep, SemigroupDFAState.elemState]
  rw [ite_eq_right hx0,
    dite_eq_right_of_eq_false (eq_false (fun h ↦ haS (smallElements_subset C m S h.2))),
    ite_eq_right (fun h ↦ haS h.2)]

theorem semigroupDFA_step_kappa_of_mem {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    {a : ↥(automatonAlphabet C m S P)} (haP : a.1 ∈ P) :
    (semigroupDFA C m S P).step (SemigroupDFAState.kappaState C m S) a =
      SemigroupDFAState.kappaState C m S := by
  classical
  change semigroupDFAStep C m S P (SemigroupDFAState.kappaState C m S) a = _
  dsimp only [semigroupDFAStep]
  change (if a.1 ∈ P then SemigroupDFAState.kappaState C m S
    else SemigroupDFAState.chiState C m S) = _
  rw [ite_eq_left haP]

theorem semigroupDFA_step_kappa_of_not_mem {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    {a : ↥(automatonAlphabet C m S P)} (haP : a.1 ∉ P) :
    (semigroupDFA C m S P).step (SemigroupDFAState.kappaState C m S) a =
      SemigroupDFAState.chiState C m S := by
  classical
  change semigroupDFAStep C m S P (SemigroupDFAState.kappaState C m S) a = _
  dsimp only [semigroupDFAStep]
  change (if a.1 ∈ P then SemigroupDFAState.kappaState C m S
    else SemigroupDFAState.chiState C m S) = _
  rw [ite_eq_right haP]

@[simp]
theorem semigroupDFA_step_chi {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (a : ↥(automatonAlphabet C m S P)) :
    (semigroupDFA C m S P).step (SemigroupDFAState.chiState C m S) a =
      SemigroupDFAState.chiState C m S := by
  rfl

theorem isDeadState_chiState {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ)) :
    IsDeadState (semigroupDFA C m S P) (SemigroupDFAState.chiState C m S) :=
  fun a ↦ semigroupDFA_step_chi C m S P a

@[simp]
theorem evalFrom_chiState {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (w : List ↥(automatonAlphabet C m S P)) :
    (semigroupDFA C m S P).evalFrom (SemigroupDFAState.chiState C m S) w =
      SemigroupDFAState.chiState C m S :=
  (isDeadState_chiState C m S P).evalFrom_eq w

theorem evalFrom_kappaState_of_forall_mem {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    {w : List ↥(automatonAlphabet C m S P)} (hw : ∀ a ∈ w, a.1 ∈ P) :
    (semigroupDFA C m S P).evalFrom (SemigroupDFAState.kappaState C m S) w =
      SemigroupDFAState.kappaState C m S := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [DFA.evalFrom_cons, semigroupDFA_step_kappa_of_mem C m S P (hw a List.mem_cons_self)]
    exact ih fun b hb ↦ hw b (List.mem_cons_of_mem a hb)

theorem evalFrom_kappaState_mem_accept_iff {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (w : List ↥(automatonAlphabet C m S P)) :
    (semigroupDFA C m S P).evalFrom (SemigroupDFAState.kappaState C m S) w ∈
        (semigroupDFA C m S P).accept ↔
      ∀ a ∈ w, a.1 ∈ P := by
  by_cases hw : ∀ a ∈ w, a.1 ∈ P
  · rw [evalFrom_kappaState_of_forall_mem C m S P hw]
    exact iff_of_true (kappaState_mem_semigroupDFA_accept C m S P) hw
  · refine ⟨fun hacc ↦ False.elim ?_, fun h ↦ absurd h hw⟩
    induction w with
    | nil => exact hw fun _ hmem ↦ by simp at hmem
    | cons a w ih =>
      rw [DFA.evalFrom_cons] at hacc
      by_cases ha : a.1 ∈ P
      · rw [semigroupDFA_step_kappa_of_mem C m S P ha] at hacc
        exact ih (fun h' ↦ hw fun b hb ↦
          (List.mem_cons.mp hb).elim (fun hba ↦ hba ▸ ha) (h' b)) hacc
      · rw [semigroupDFA_step_kappa_of_not_mem C m S P ha, evalFrom_chiState] at hacc
        simp at hacc

end SemigroupAutomaton

section ReachabilityAndReduced

private lemma add_lt_of_ne_zero {d : ℕ} {m : MonomialOrder (Fin d)} {x s : Fin d →₀ ℕ}
    (hs0 : s ≠ 0) : x ≺[m] x + s := by
  have hs_pos : (0 : m.syn) < m.toSyn s := by
    rw [m.toSyn_lt_iff_ne_zero]
    exact fun h0 ↦ hs0 ((m.toSyn_eq_zero_iff s).mp h0)
  rw [map_add]
  exact lt_add_of_pos_right (m.toSyn x) hs_pos

/-- Under the standing assumption $0 \notin P$, every small element state in $\{0\} \cup
\mathrm{N}(S)$ is reachable from $\sigma_0$ in $M(S)$ (`Csemig_and_automata_arXiv.tex`,
Section 2, lines 225–227 and 392). -/
theorem reachable_of_mem_smallElements {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} {P : Set (Fin d →₀ ℕ)} (h0 : (0 : Fin d →₀ ℕ) ∉ P)
    {s : Fin d →₀ ℕ} (hs : s ∈ insert 0 (smallElements C m S)) :
    IsReachableState (semigroupDFA C m S P) (SemigroupDFAState.elemState hs) := by
  classical
  have hind : ∀ u : m.syn, ∀ s : Fin d →₀ ℕ, m.toSyn s = u →
      ∀ hs : s ∈ insert 0 (smallElements C m S),
        IsReachableState (semigroupDFA C m S P) (SemigroupDFAState.elemState hs) := by
    intro u
    induction u using m.wellFoundedLT_syn.induction with
    | ind u ih =>
      intro s hu hs'
      by_cases hs0 : s = 0
      · subst hs0
        rw [SemigroupDFAState.elemState_zero_eq_startState]
        exact isReachableState_start _
      · have hs_sm : s ∈ smallElements C m S := (Set.mem_insert_iff.mp hs').resolve_left hs0
        by_cases hq : s ∈ qPSet C m S P
        · let a : ↥(automatonAlphabet C m S P) :=
            ⟨s, qPSet_subset_automatonAlphabet C m S P hq⟩
          refine ⟨[a], ?_⟩
          rw [DFA.eval_singleton, semigroupDFA_start,
            semigroupDFA_step_start_of_smallElements C m S P hs_sm hs0]
          rfl
        · rw [mem_qPSet_iff] at hq
          push Not at hq
          obtain ⟨p, hpP, t, htS, htp⟩ := hq hs_sm hs0
          have hp0 : p ≠ 0 := fun hpz ↦ h0 (hpz ▸ hpP)
          by_cases ht0 : t = 0
          · have hps : p = s := by simpa [ht0] using htp
            let a : ↥(automatonAlphabet C m S P) :=
              ⟨s, hps ▸ subset_automatonAlphabet_left C m S P hpP⟩
            refine ⟨[a], ?_⟩
            rw [DFA.eval_singleton, semigroupDFA_start,
              semigroupDFA_step_start_of_smallElements C m S P hs_sm hs0]
            rfl
          · have hts : t ≺[m] s := htp ▸ add_lt_of_ne_zero (m := m) (x := t) hp0
            have ht_sm : t ∈ smallElements C m S := by
              rw [mem_smallElements_iff] at hs_sm ⊢
              exact ⟨htS, lt_trans (WithBot.coe_lt_coe.mpr hts) hs_sm.2⟩
            have htu : m.toSyn t < u := hu ▸ hts
            obtain ⟨w, hw⟩ := ih (m.toSyn t) htu t rfl (Set.mem_insert_of_mem 0 ht_sm)
            let ap : ↥(automatonAlphabet C m S P) :=
              ⟨p, subset_automatonAlphabet_left C m S P hpP⟩
            refine ⟨w ++ [ap], ?_⟩
            rw [DFA.eval_append_singleton, hw,
              semigroupDFA_step_elem_of_smallElements C m S P
                (Set.mem_insert_of_mem 0 ht_sm) ht0 hpP (htp.symm ▸ hs_sm)]
            exact SemigroupDFAState.ext (by simp [ap, htp])
  exact hind (m.toSyn s) s rfl hs

theorem reachable_elemOfSmall {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} {P : Set (Fin d →₀ ℕ)} (h0 : (0 : Fin d →₀ ℕ) ∉ P)
    {s : Fin d →₀ ℕ} (hs : s ∈ smallElements C m S) :
    IsReachableState (semigroupDFA C m S P) (SemigroupDFAState.elemOfSmall hs) :=
  reachable_of_mem_smallElements h0 (Set.mem_insert_of_mem 0 hs)

/-- Reduced alphabet $P \cup G$ omitting $Q_P$ (`Csemig_and_automata_arXiv.tex`, Remark 5,
lines 225–227). -/
def reducedAlphabet {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ)) : Set (Fin d →₀ ℕ) :=
  P ∪ smallMsg C m S

lemma reducedAlphabet_def {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ)) :
    reducedAlphabet C m S P = P ∪ smallMsg C m S := by
  rfl

@[simp, grind =]
theorem mem_reducedAlphabet_iff {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {m : MonomialOrder (Fin d)} {P : Set (Fin d →₀ ℕ)} {a : Fin d →₀ ℕ} :
    a ∈ reducedAlphabet C m S P ↔ a ∈ P ∨ a ∈ smallMsg C m S := by
  rfl

/-- Inclusion of `reducedAlphabet C m S P` into `automatonAlphabet C m S P`. -/
theorem reducedAlphabet_subset_automatonAlphabet {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ)) :
    reducedAlphabet C m S P ⊆ automatonAlphabet C m S P :=
  Set.subset_union_left

/-- Automaton obtained by restricting `semigroupDFA C m S P` to the reduced alphabet $P \cup G$
without $Q_P$ (`Csemig_and_automata_arXiv.tex`, Remark 5, lines 225–227). -/
def semigroupDFAReduced {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (m : MonomialOrder (Fin d))
    (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ)) :
    DFA ↥(reducedAlphabet C m S P) (SemigroupDFAState C m S) :=
  (semigroupDFA C m S P).comap (Set.inclusion (reducedAlphabet_subset_automatonAlphabet C m S P))

theorem semigroupDFAReduced_eval {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (m : MonomialOrder (Fin d)) (S : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (w : List ↥(reducedAlphabet C m S P)) :
    (semigroupDFAReduced C m S P).eval w =
      (semigroupDFA C m S P).eval
        (w.map (Set.inclusion (reducedAlphabet_subset_automatonAlphabet C m S P))) := by
  simp [semigroupDFAReduced, DFA.eval, DFA.evalFrom_comap]

end ReachabilityAndReduced

end Papers.arxiv_2510_13612
