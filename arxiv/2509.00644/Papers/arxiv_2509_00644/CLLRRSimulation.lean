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

public import Mathlib.Data.Fintype.Defs
public import Papers.arxiv_2509_00644.Encoding
public import Papers.arxiv_2509_00644.PhaseSemantics
public import Papers.arxiv_2509_00644.TwoCounterUndecidability

import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Count

/-!
# Simulation of Two-Counter Machines in $\mathbf{CLLRR}$ and $\mathbf{ILLRR}$

This module formalizes Section 4.2, Theorem `\ref{Main Theorem 1}` of Section 3, and the
$\mathbf{ILLRR}$ undecidability theorem of Section 5 of Suzuki and Sano, *Undecidability of
Linear Logics without Weakening* (`arXiv:2509.00644`).

## Main definitions

* `CounterVar` and `natCounterVar`: distinct propositional variables $a, b, a', b'$ and $c_s$
  ($s \in S$) for encoding a two-counter machine $M = (S, s_t, \tau)$.
* `thetaIM` and `thetaM`: the additive conjunction $\theta_M$ encoding the program of $M$
  and the four auxiliary formulas (Definition `\ref{dfn:translation}`, `main.tex:598-608`).
* `gIndicator`, `encodeISequentMinus`, `encodeSequentMinus`, `encodeISequent`, `encodeSequent`:
  the sequent encoding $(\oc\theta_M)^{g(s_i)}, c_i, a^p, b^q \Rightarrow c_t$.
* `MachineMonoid` and `machinePhaseModel`: the Lafont-style phase model $\mathcal{P}_M$
  (`main.tex:774-784`) over finite multisets of propositional variables.

## Main results

* `lemma_main_theorem_2_illrr` and `lemma_main_theorem_2`: Lemma `\ref{Main Theorem 2}`
  (`main.tex:624-626`) — acceptance implies provability in $\mathbf{ILLRR}$ and $\mathbf{CLLRR}$.
* `lemma_main_lemma_2_cll` and `lemma_main_lemma_2`: Lemma `\ref{Main Lemma 2}`
  (`main.tex:788-790`) — provability in $\mathbf{CLL}$ (hence $\mathbf{CLLRR}$, $\mathbf{ILLRR}$,
  $\mathbf{ILL}$) implies acceptance.
* `corollary_main`: Corollary `\ref{Main Corrollary}` (`main.tex:806-808`) — exact equivalence
  between provability in $\mathbf{CLLRR}$ and acceptance by $M$.
* `theorem_undecidable_cllrr` (Theorem `\ref{UndCLLRR}`, `main.tex:811-813`),
  `theorem_undecidable_illrr` (`main.tex:959-961`), `theorem_undecidable_cll`,
  `theorem_undecidable_ill`, and `theorem_undecidable_cllr`
  (Theorem `\ref{Main Theorem 1}`, `main.tex:530-532`).
-/

public section

namespace Papers.arxiv_2509_00644

open Cslib.Logic.CLL
open scoped Pointwise

universe u v

/-! ## Propositional Variables and Machine Translation (Definition `\ref{dfn:translation}`) -/

/-- The propositional variables $a, b, a', b'$ and $c_s$ ($s \in S$) used to encode a
two-counter machine with state space `S` (Section 4.2, `main.tex:597-600`). -/
inductive CounterVar (S : Type u) : Type u where
  /-- Counter variable $a$ for counter $A$. -/
  | a
  /-- Counter variable $b$ for counter $B$. -/
  | b
  /-- Auxiliary variable $a'$ for zero-branching on counter $A$. -/
  | a'
  /-- Auxiliary variable $b'$ for zero-branching on counter $B$. -/
  | b'
  /-- State variable $c_s$ for machine state $s \in S$. -/
  | state (s : S)
deriving DecidableEq

/-- Canonical injection of `CounterVar (Fin N)` into `ℕ`. -/
def natCounterVar (N : ℕ) : CounterVar (Fin N) ↪ ℕ where
  toFun
    | .a => 0
    | .b => 1
    | .a' => 2
    | .b' => 3
    | .state s => 4 + s.val
  inj' := by
    intro x y h
    cases x <;> cases y <;> simp only at h
    all_goals first
      | rfl
      | omega
      | exact congrArg CounterVar.state (Fin.ext (by omega))

/-- Right-nested additive conjunction of a list of $\mathcal{L}_{\mathbf{I}}^-$ formulas
with a nonempty base formula `acc`. -/
def foldAmp {α : Type v} : List (IFormulaMinus α) → IFormulaMinus α → IFormulaMinus α
  | [], acc => acc
  | A :: As, acc => .amp A (foldAmp As acc)

/-- The four auxiliary formulas of item (5) of Definition `\ref{dfn:translation}`
(`main.tex:606`), conjoined with $\with$. -/
def auxAmp {S : Type u} {α : Type v} (M : TwoCounterMachine S) (v : CounterVar S ↪ α) :
    IFormulaMinus α :=
  let a : IFormulaMinus α := .var (v .a)
  let b : IFormulaMinus α := .var (v .b)
  let a' : IFormulaMinus α := .var (v .a')
  let b' : IFormulaMinus α := .var (v .b')
  let ct : IFormulaMinus α := .var (v (.state M.terminal))
  let f1 : IFormulaMinus α := .lolli a' (.amp a' ct)
  let f2 : IFormulaMinus α := .lolli (.tensor (.amp a' ct) b) (.amp a' ct)
  let f3 : IFormulaMinus α := .lolli b' (.amp b' ct)
  let f4 : IFormulaMinus α := .lolli (.tensor (.amp b' ct) a) (.amp b' ct)
  .amp (.amp (.amp f1 f2) f3) f4

/-- The program formula(s) associated to a single state `s : S` in items (1)–(4) of
Definition `\ref{dfn:translation}` (`main.tex:602-605`). -/
def instrFormulas {S : Type u} [DecidableEq S] {α : Type v}
    (M : TwoCounterMachine S) (v : CounterVar S ↪ α) (s : S) : List (IFormulaMinus α) :=
  let a : IFormulaMinus α := .var (v .a)
  let b : IFormulaMinus α := .var (v .b)
  let a' : IFormulaMinus α := .var (v .a')
  let b' : IFormulaMinus α := .var (v .b')
  let cj : IFormulaMinus α := .var (v (.state s))
  let ct : IFormulaMinus α := .var (v (.state M.terminal))
  if h : s = M.terminal then []
  else
    match M.tau ⟨s, h⟩ with
    | .inc .A sk =>
        [.lolli cj (.tensor (.var (v (.state sk))) a)]
    | .dec .A sk sl =>
        [.lolli (.tensor cj a) (.var (v (.state sk))),
         .lolli cj (.oplus (.var (v (.state sl))) (.amp a' ct))]
    | .inc .B sk =>
        [.lolli cj (.tensor (.var (v (.state sk))) b)]
    | .dec .B sk sl =>
        [.lolli (.tensor cj b) (.var (v (.state sk))),
         .lolli cj (.oplus (.var (v (.state sl))) (.amp b' ct))]

/-- All program formulas of `M` collected across `S` (`main.tex:602-605`). -/
noncomputable def progFormulas {S : Type u} [Fintype S] [DecidableEq S] {α : Type v}
    (M : TwoCounterMachine S) (v : CounterVar S ↪ α) : List (IFormulaMinus α) :=
  (Finset.univ : Finset S).toList.flatMap (instrFormulas M v)

/-- **Definition `\ref{dfn:translation}`** (`main.tex:598-608`): the formula $\theta_M$ in
$\mathcal{L}_{\mathbf{I}}^-$ obtained by connecting all program formulas of $M$ and the four
auxiliary formulas with $\with$. -/
noncomputable def thetaIM {S : Type u} [Fintype S] [DecidableEq S] {α : Type v}
    (M : TwoCounterMachine S) (v : CounterVar S ↪ α) : IFormulaMinus α :=
  foldAmp (progFormulas M v) (auxAmp M v)

/-- The formula $\theta_M$ viewed in $\mathcal{L}^-$ (`FormulaMinus α`). -/
noncomputable def thetaM {S : Type u} [Fintype S] [DecidableEq S] {α : Type v}
    (M : TwoCounterMachine S) (v : CounterVar S ↪ α) : FormulaMinus α :=
  (thetaIM M v).toFormulaMinus

/-- Indicator function $g(s_i) = 0$ if $s_i = s_t$ and $1$ otherwise (`main.tex:625-628`). -/
def gIndicator {S : Type u} [DecidableEq S] (M : TwoCounterMachine S) (s : S) : ℕ :=
  if s = M.terminal then 0 else 1

/-- Encoded antecedent $(\oc\theta_M)^{g(s_i)}, c_i, a^p, b^q$ in $\mathcal{L}_{\mathbf{I}}^-$. -/
noncomputable def encodeIAntMinus {S : Type u} [Fintype S] [DecidableEq S] {α : Type v}
    (M : TwoCounterMachine S) (v : CounterVar S ↪ α) (id : ID S) : Multiset (IFormulaMinus α) :=
  Multiset.replicate (gIndicator M id.1) (.bang (thetaIM M v)) +
    ({.var (v (.state id.1))} + Multiset.replicate id.2.1 (.var (v .a)) +
      Multiset.replicate id.2.2 (.var (v .b)))

/-- Encoded sequent $(\oc\theta_M)^{g(s_i)}, c_i, a^p, b^q \Rightarrow c_t$ in
$\mathcal{L}_{\mathbf{I}}^-$. -/
noncomputable def encodeISequentMinus {S : Type u} [Fintype S] [DecidableEq S] {α : Type v}
    (M : TwoCounterMachine S) (v : CounterVar S ↪ α) (id : ID S) : ISequentMinus α :=
  ⟨encodeIAntMinus M v id, .var (v (.state M.terminal))⟩

/-- Encoded antecedent $(\oc\theta_M)^{g(s_i)}, c_i, a^p, b^q$ in $\mathcal{L}^-$. -/
noncomputable def encodeAntMinus {S : Type u} [Fintype S] [DecidableEq S] {α : Type v}
    (M : TwoCounterMachine S) (v : CounterVar S ↪ α) (id : ID S) : Multiset (FormulaMinus α) :=
  Multiset.replicate (gIndicator M id.1) (.bang (thetaM M v)) +
    ({.var (v (.state id.1))} + Multiset.replicate id.2.1 (.var (v .a)) +
      Multiset.replicate id.2.2 (.var (v .b)))

/-- Encoded sequent $(\oc\theta_M)^{g(s_i)}, c_i, a^p, b^q \Rightarrow c_t$ in
$\mathcal{L}^-$ (`main.tex:625`). -/
noncomputable def encodeSequentMinus {S : Type u} [Fintype S] [DecidableEq S] {α : Type v}
    (M : TwoCounterMachine S) (v : CounterVar S ↪ α) (id : ID S) : SequentMinus α :=
  ⟨encodeAntMinus M v id, {.var (v (.state M.terminal))}⟩

/-- Encoded sequent in $\mathcal{L}_{\mathbf{I}}$. -/
noncomputable def encodeISequent {S : Type u} [Fintype S] [DecidableEq S] {α : Type v}
    (M : TwoCounterMachine S) (v : CounterVar S ↪ α) (id : ID S) : ISequent α :=
  ⟨(encodeIAntMinus M v id).map IFormulaMinus.toIFormula, .var (v (.state M.terminal))⟩

/-- Encoded sequent in $\mathcal{L}$. -/
noncomputable def encodeSequent {S : Type u} [Fintype S] [DecidableEq S] {α : Type v}
    (M : TwoCounterMachine S) (v : CounterVar S ↪ α) (id : ID S) : Sequent α :=
  ⟨(encodeAntMinus M v id).map FormulaMinus.toFormula, {.var (v (.state M.terminal))}⟩

private theorem map_encodeIAntMinus_toFormulaMinus {S : Type u} [Fintype S] [DecidableEq S]
    {α : Type v} (M : TwoCounterMachine S) (v : CounterVar S ↪ α) (id : ID S) :
    (encodeIAntMinus M v id).map IFormulaMinus.toFormulaMinus = encodeAntMinus M v id := by
  simp [encodeIAntMinus, encodeAntMinus, thetaM]

/-! ## Forward Simulation: Lemma `\ref{Main Theorem 2}` (`main.tex:624-626`) -/

section ForwardSimulation

variable {S : Type u} [Fintype S] [DecidableEq S] {α : Type v}
variable (M : TwoCounterMachine S) (v : CounterVar S ↪ α)

private theorem foldAmp_withL_mem {As : List (IFormulaMinus α)} {acc A C : IFormulaMinus α}
    {Γ : Multiset (IFormulaMinus α)} (hmem : A ∈ As) (h : ILLRRProvable (A ::ₘ Γ) C) :
    ILLRRProvable (foldAmp As acc ::ₘ Γ) C := by
  induction As with
  | nil => cases hmem
  | cons B Bs ih =>
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hBs
      · exact ILLRRProvable.withL0 _ h
      · exact ILLRRProvable.withL1 _ (ih hBs)

private theorem foldAmp_withL_acc {As : List (IFormulaMinus α)} {acc C : IFormulaMinus α}
    {Γ : Multiset (IFormulaMinus α)} (h : ILLRRProvable (acc ::ₘ Γ) C) :
    ILLRRProvable (foldAmp As acc ::ₘ Γ) C := by
  induction As with
  | nil => exact h
  | cons _ Bs ih => exact ILLRRProvable.withL1 _ ih

private theorem thetaIM_withL_instr {s : S} {A C : IFormulaMinus α}
    {Γ : Multiset (IFormulaMinus α)} (hmem : A ∈ instrFormulas M v s)
    (h : ILLRRProvable (A ::ₘ Γ) C) :
    ILLRRProvable (thetaIM M v ::ₘ Γ) C := by
  refine foldAmp_withL_mem ?_ h
  exact List.mem_flatMap.mpr ⟨s, Finset.mem_toList.mpr (Finset.mem_univ s), hmem⟩

private theorem thetaIM_withL_aux1 {C : IFormulaMinus α} {Γ : Multiset (IFormulaMinus α)}
    (h : ILLRRProvable (.lolli (.var (v .a'))
      (.amp (.var (v .a')) (.var (v (.state M.terminal)))) ::ₘ Γ) C) :
    ILLRRProvable (thetaIM M v ::ₘ Γ) C :=
  foldAmp_withL_acc (ILLRRProvable.withL0 _ (ILLRRProvable.withL0 _ (ILLRRProvable.withL0 _ h)))

private theorem thetaIM_withL_aux2 {C : IFormulaMinus α} {Γ : Multiset (IFormulaMinus α)}
    (h : ILLRRProvable (.lolli (.tensor (.amp (.var (v .a')) (.var (v (.state M.terminal))))
      (.var (v .b))) (.amp (.var (v .a')) (.var (v (.state M.terminal)))) ::ₘ Γ) C) :
    ILLRRProvable (thetaIM M v ::ₘ Γ) C :=
  foldAmp_withL_acc (ILLRRProvable.withL0 _ (ILLRRProvable.withL0 _ (ILLRRProvable.withL1 _ h)))

private theorem thetaIM_withL_aux3 {C : IFormulaMinus α} {Γ : Multiset (IFormulaMinus α)}
    (h : ILLRRProvable (.lolli (.var (v .b'))
      (.amp (.var (v .b')) (.var (v (.state M.terminal)))) ::ₘ Γ) C) :
    ILLRRProvable (thetaIM M v ::ₘ Γ) C :=
  foldAmp_withL_acc (ILLRRProvable.withL0 _ (ILLRRProvable.withL1 _ h))

private theorem thetaIM_withL_aux4 {C : IFormulaMinus α} {Γ : Multiset (IFormulaMinus α)}
    (h : ILLRRProvable (.lolli (.tensor (.amp (.var (v .b')) (.var (v (.state M.terminal))))
      (.var (v .a))) (.amp (.var (v .b')) (.var (v (.state M.terminal)))) ::ₘ Γ) C) :
    ILLRRProvable (thetaIM M v ::ₘ Γ) C :=
  foldAmp_withL_acc (ILLRRProvable.withL1 _ h)

private theorem absorb_bang_theta {s' : S} {Γ : Multiset (IFormulaMinus α)} {C : IFormulaMinus α}
    (h : ILLRRProvable (thetaIM M v ::ₘ
      (Multiset.replicate (gIndicator M s') (.bang (thetaIM M v)) + Γ)) C) :
    ILLRRProvable (.bang (thetaIM M v) ::ₘ Γ) C := by
  by_cases hs' : s' = M.terminal
  · simp only [gIndicator, hs', ↓reduceIte, Multiset.replicate_zero, zero_add] at h
    exact ILLRRProvable.bangL h
  · simp only [gIndicator, hs', ↓reduceIte, Multiset.replicate_one, Multiset.singleton_add] at h
    exact ILLRRProvable.bangC (ILLRRProvable.bangL h)

/-- Auxiliary derivation $\mathcal{E}_q$ (`main.tex:687-744`) for counter $A = 0$ when
$g(s_k) = 1$: $\oc\theta_M, a' \with c_t, b^q \Rightarrow c_t$ is provable in $\mathbf{ILLRR}$. -/
private theorem illrr_aux_a'_bang (q : ℕ) :
    ILLRRProvable
      (.bang (thetaIM M v) ::ₘ
        (.amp (.var (v .a')) (.var (v (.state M.terminal)))) ::ₘ
        Multiset.replicate q (.var (v .b)))
      (.var (v (.state M.terminal))) := by
  let a' : IFormulaMinus α := .var (v .a')
  let b : IFormulaMinus α := .var (v .b)
  let ct : IFormulaMinus α := .var (v (.state M.terminal))
  induction q with
  | zero =>
      simp only [Multiset.replicate_zero]
      have hL : ILLRRProvable {a'.amp ct} a' := ILLRRProvable.withL0 ct (.id a')
      have hR : ILLRRProvable {a'.amp ct} ct := ILLRRProvable.withL1 a' (.id ct)
      have hlolli : ILLRRProvable ((a'.lolli (a'.amp ct)) ::ₘ ({a'.amp ct} + 0)) ct :=
        ILLRRProvable.lolliL hL hR
      simp only [add_zero] at hlolli
      exact ILLRRProvable.bangL (thetaIM_withL_aux1 M v hlolli)
  | succ q ih =>
      have hten : ILLRRProvable ({a'.amp ct} + {b}) (.tensor (a'.amp ct) b) :=
        ILLRRProvable.tensorR (.id (a'.amp ct)) (.id b)
      have hih : ILLRRProvable
          ((a'.amp ct) ::ₘ (.bang (thetaIM M v) ::ₘ Multiset.replicate q b)) ct := by
        simpa [Multiset.cons_swap] using ih
      have hlolli := ILLRRProvable.lolliL hten hih
      have hctx :
          ({a'.amp ct} + {b}) + (.bang (thetaIM M v) ::ₘ Multiset.replicate q b) =
            .bang (thetaIM M v) ::ₘ (a'.amp ct) ::ₘ Multiset.replicate (q + 1) b := by
        simp only [Multiset.replicate_succ, ← Multiset.singleton_add]
        ac_rfl
      rw [hctx] at hlolli
      exact ILLRRProvable.bangC (ILLRRProvable.bangL (thetaIM_withL_aux2 M v hlolli))

/-- Auxiliary derivation for counter $B = 0$ when $g(s_k) = 1$:
$\oc\theta_M, b' \with c_t, a^p \Rightarrow c_t$ is provable in $\mathbf{ILLRR}$. -/
private theorem illrr_aux_b'_bang (p : ℕ) :
    ILLRRProvable
      (.bang (thetaIM M v) ::ₘ
        (.amp (.var (v .b')) (.var (v (.state M.terminal)))) ::ₘ
        Multiset.replicate p (.var (v .a)))
      (.var (v (.state M.terminal))) := by
  let a : IFormulaMinus α := .var (v .a)
  let b' : IFormulaMinus α := .var (v .b')
  let ct : IFormulaMinus α := .var (v (.state M.terminal))
  induction p with
  | zero =>
      simp only [Multiset.replicate_zero]
      have hL : ILLRRProvable {b'.amp ct} b' := ILLRRProvable.withL0 ct (.id b')
      have hR : ILLRRProvable {b'.amp ct} ct := ILLRRProvable.withL1 b' (.id ct)
      have hlolli : ILLRRProvable ((b'.lolli (b'.amp ct)) ::ₘ ({b'.amp ct} + 0)) ct :=
        ILLRRProvable.lolliL hL hR
      simp only [add_zero] at hlolli
      exact ILLRRProvable.bangL (thetaIM_withL_aux3 M v hlolli)
  | succ p ih =>
      have hten : ILLRRProvable ({b'.amp ct} + {a}) (.tensor (b'.amp ct) a) :=
        ILLRRProvable.tensorR (.id (b'.amp ct)) (.id a)
      have hih : ILLRRProvable
          ((b'.amp ct) ::ₘ (.bang (thetaIM M v) ::ₘ Multiset.replicate p a)) ct := by
        simpa [Multiset.cons_swap] using ih
      have hlolli := ILLRRProvable.lolliL hten hih
      have hctx :
          ({b'.amp ct} + {a}) + (.bang (thetaIM M v) ::ₘ Multiset.replicate p a) =
            .bang (thetaIM M v) ::ₘ (b'.amp ct) ::ₘ Multiset.replicate (p + 1) a := by
        simp only [Multiset.replicate_succ, ← Multiset.singleton_add]
        ac_rfl
      rw [hctx] at hlolli
      exact ILLRRProvable.bangC (ILLRRProvable.bangL (thetaIM_withL_aux4 M v hlolli))

private theorem lemma_main_theorem_2_illrr_aux :
    ∀ {n : ℕ} {id : ID S}, M.AcceptsIn n id →
      ILLRRProvable (encodeIAntMinus M v id) (.var (v (.state M.terminal))) := by
  intro n id hacc
  induction hacc with
  | zero =>
      simp only [encodeIAntMinus, gIndicator, ↓reduceIte, Multiset.replicate_zero, zero_add,
        add_zero]
      exact ILLRRProvable.id (.var (v (.state M.terminal)))
  | @succ n x y hstep hy ih =>
      rcases x with ⟨si, p, q⟩
      have hne : si ≠ M.terminal := by
        intro heq
        subst heq
        exact M.not_step_terminal p q y hstep
      have hgi : gIndicator M si = 1 := by simp [gIndicator, hne]
      have hstep' : M.step (si, p, q) = some y := (M.step_iff (si, p, q) y).mp hstep
      rw [M.step_of_ne_terminal hne] at hstep'
      let a : IFormulaMinus α := .var (v .a)
      let b : IFormulaMinus α := .var (v .b)
      let a' : IFormulaMinus α := .var (v .a')
      let b' : IFormulaMinus α := .var (v .b')
      let ci : IFormulaMinus α := .var (v (.state si))
      let ct : IFormulaMinus α := .var (v (.state M.terminal))
      let θ := thetaIM M v
      cases htau : M.tau ⟨si, hne⟩ with
      | inc c sj =>
          cases c with
          | A =>
              rw [htau] at hstep'
              injection hstep' with hy_eq
              subst hy_eq
              let cj : IFormulaMinus α := .var (v (.state sj))
              have hih : ILLRRProvable
                  (cj ::ₘ a ::ₘ (Multiset.replicate (gIndicator M sj) (.bang θ) +
                    (Multiset.replicate p a + Multiset.replicate q b))) ct := by
                have heq : encodeIAntMinus M v (sj, p + 1, q) =
                    cj ::ₘ a ::ₘ (Multiset.replicate (gIndicator M sj) (.bang θ) +
                      (Multiset.replicate p a + Multiset.replicate q b)) := by
                  simp only [encodeIAntMinus, Multiset.replicate_succ, ← Multiset.singleton_add,
                    cj, a, b, θ]
                  ac_rfl
                rwa [heq] at ih
              have htenL : ILLRRProvable
                  ((cj.tensor a) ::ₘ (Multiset.replicate (gIndicator M sj) (.bang θ) +
                    (Multiset.replicate p a + Multiset.replicate q b))) ct :=
                ILLRRProvable.tensorL hih
              have hlolli := ILLRRProvable.lolliL (ILLRRProvable.id ci) htenL
              have hmem : (ci.lolli (cj.tensor a)) ∈ instrFormulas M v si := by
                simp [instrFormulas, hne, htau, ci, cj, a]
              have hctx :
                  {ci} + (Multiset.replicate (gIndicator M sj) (.bang θ) +
                    (Multiset.replicate p a + Multiset.replicate q b)) =
                  Multiset.replicate (gIndicator M sj) (.bang θ) +
                    ({ci} + Multiset.replicate p a + Multiset.replicate q b) := by
                ac_rfl
              rw [hctx] at hlolli
              have hres := absorb_bang_theta M v (thetaIM_withL_instr M v hmem hlolli)
              simpa only [encodeIAntMinus, hgi, Multiset.replicate_one,
                Multiset.singleton_add] using hres
          | B =>
              rw [htau] at hstep'
              injection hstep' with hy_eq
              subst hy_eq
              let cj : IFormulaMinus α := .var (v (.state sj))
              have hih : ILLRRProvable
                  (cj ::ₘ b ::ₘ (Multiset.replicate (gIndicator M sj) (.bang θ) +
                    (Multiset.replicate p a + Multiset.replicate q b))) ct := by
                have heq : encodeIAntMinus M v (sj, p, q + 1) =
                    cj ::ₘ b ::ₘ (Multiset.replicate (gIndicator M sj) (.bang θ) +
                      (Multiset.replicate p a + Multiset.replicate q b)) := by
                  simp only [encodeIAntMinus, Multiset.replicate_succ, ← Multiset.singleton_add,
                    cj, a, b, θ]
                  ac_rfl
                rwa [heq] at ih
              have htenL : ILLRRProvable
                  ((cj.tensor b) ::ₘ (Multiset.replicate (gIndicator M sj) (.bang θ) +
                    (Multiset.replicate p a + Multiset.replicate q b))) ct :=
                ILLRRProvable.tensorL hih
              have hlolli := ILLRRProvable.lolliL (ILLRRProvable.id ci) htenL
              have hmem : (ci.lolli (cj.tensor b)) ∈ instrFormulas M v si := by
                simp [instrFormulas, hne, htau, ci, cj, b]
              have hctx :
                  {ci} + (Multiset.replicate (gIndicator M sj) (.bang θ) +
                    (Multiset.replicate p a + Multiset.replicate q b)) =
                  Multiset.replicate (gIndicator M sj) (.bang θ) +
                    ({ci} + Multiset.replicate p a + Multiset.replicate q b) := by
                ac_rfl
              rw [hctx] at hlolli
              have hres := absorb_bang_theta M v (thetaIM_withL_instr M v hmem hlolli)
              simpa only [encodeIAntMinus, hgi, Multiset.replicate_one,
                Multiset.singleton_add] using hres
      | dec c sj sk =>
          cases c with
          | A =>
              rw [htau] at hstep'
              by_cases hp : p > 0
              · simp only [hp, ↓reduceIte] at hstep'
                injection hstep' with hy_eq
                subst hy_eq
                obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
                let cj : IFormulaMinus α := .var (v (.state sj))
                have htenR : ILLRRProvable ({ci} + {a}) (ci.tensor a) :=
                  ILLRRProvable.tensorR (.id ci) (.id a)
                have hih : ILLRRProvable
                    (cj ::ₘ (Multiset.replicate (gIndicator M sj) (.bang θ) +
                      (Multiset.replicate p' a + Multiset.replicate q b))) ct := by
                  have heq : encodeIAntMinus M v (sj, p' + 1 - 1, q) =
                      cj ::ₘ (Multiset.replicate (gIndicator M sj) (.bang θ) +
                        (Multiset.replicate p' a + Multiset.replicate q b)) := by
                    simp only [Nat.add_sub_cancel, encodeIAntMinus, ← Multiset.singleton_add,
                      cj, a, b, θ]
                    ac_rfl
                  rwa [heq] at ih
                have hlolli := ILLRRProvable.lolliL htenR hih
                have hmem : ((ci.tensor a).lolli cj) ∈ instrFormulas M v si := by
                  simp [instrFormulas, hne, htau, ci, cj, a]
                have hctx :
                    ({ci} + {a}) + (Multiset.replicate (gIndicator M sj) (.bang θ) +
                      (Multiset.replicate p' a + Multiset.replicate q b)) =
                    Multiset.replicate (gIndicator M sj) (.bang θ) +
                      ({ci} + Multiset.replicate (p' + 1) a + Multiset.replicate q b) := by
                  simp only [Multiset.replicate_succ, ← Multiset.singleton_add]
                  ac_rfl
                rw [hctx] at hlolli
                have hres := absorb_bang_theta M v (thetaIM_withL_instr M v hmem hlolli)
                simpa only [encodeIAntMinus, hgi, Multiset.replicate_one,
                  Multiset.singleton_add] using hres
              · simp only [hp, ↓reduceIte] at hstep'
                injection hstep' with hy_eq
                subst hy_eq
                have hp0 : p = 0 := by omega
                subst hp0
                let ck : IFormulaMinus α := .var (v (.state sk))
                have hih : ILLRRProvable
                    (ck ::ₘ (Multiset.replicate (gIndicator M sk) (.bang θ) +
                      Multiset.replicate q b)) ct := by
                  have heq : encodeIAntMinus M v (sk, 0, q) =
                      ck ::ₘ (Multiset.replicate (gIndicator M sk) (.bang θ) +
                        Multiset.replicate q b) := by
                    simp only [encodeIAntMinus, Multiset.replicate_zero, add_zero,
                      ← Multiset.singleton_add, ck, b, θ]
                    ac_rfl
                  rwa [heq] at ih
                have hEq : ILLRRProvable
                    ((a'.amp ct) ::ₘ (Multiset.replicate (gIndicator M sk) (.bang θ) +
                      Multiset.replicate q b)) ct := by
                  by_cases hsk : sk = M.terminal
                  · subst hsk
                    have hacc_t : M.Accepts (M.terminal, 0, q) :=
                      (M.accepts_iff_exists_acceptsIn _).mpr ⟨n, hy⟩
                    have hq0 : q = 0 := ((M.accepts_terminal_iff 0 q).mp hacc_t).2
                    subst hq0
                    simp only [gIndicator, ↓reduceIte, Multiset.replicate_zero, add_zero]
                    exact ILLRRProvable.withL1 a' (.id ct)
                  · simp only [gIndicator, hsk, ↓reduceIte, Multiset.replicate_one,
                      Multiset.singleton_add]
                    simpa [Multiset.cons_swap] using illrr_aux_a'_bang M v q
                have hoplus := ILLRRProvable.oplusL hih hEq
                have hlolli := ILLRRProvable.lolliL (ILLRRProvable.id ci) hoplus
                have hmem : (ci.lolli (ck.oplus (a'.amp ct))) ∈ instrFormulas M v si := by
                  simp [instrFormulas, hne, htau, ci, ck, a', ct]
                have hctx :
                    {ci} + (Multiset.replicate (gIndicator M sk) (.bang θ) +
                      Multiset.replicate q b) =
                    Multiset.replicate (gIndicator M sk) (.bang θ) +
                      ({ci} + Multiset.replicate 0 a + Multiset.replicate q b) := by
                  simp only [Multiset.replicate_zero, add_zero]
                  ac_rfl
                rw [hctx] at hlolli
                have hres := absorb_bang_theta M v (thetaIM_withL_instr M v hmem hlolli)
                simpa only [encodeIAntMinus, hgi, Multiset.replicate_one,
                  Multiset.singleton_add] using hres
          | B =>
              rw [htau] at hstep'
              by_cases hq : q > 0
              · simp only [hq, ↓reduceIte] at hstep'
                injection hstep' with hy_eq
                subst hy_eq
                obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
                let cj : IFormulaMinus α := .var (v (.state sj))
                have htenR : ILLRRProvable ({ci} + {b}) (ci.tensor b) :=
                  ILLRRProvable.tensorR (.id ci) (.id b)
                have hih : ILLRRProvable
                    (cj ::ₘ (Multiset.replicate (gIndicator M sj) (.bang θ) +
                      (Multiset.replicate p a + Multiset.replicate q' b))) ct := by
                  have heq : encodeIAntMinus M v (sj, p, q' + 1 - 1) =
                      cj ::ₘ (Multiset.replicate (gIndicator M sj) (.bang θ) +
                        (Multiset.replicate p a + Multiset.replicate q' b)) := by
                    simp only [Nat.add_sub_cancel, encodeIAntMinus, ← Multiset.singleton_add,
                      cj, a, b, θ]
                    ac_rfl
                  rwa [heq] at ih
                have hlolli := ILLRRProvable.lolliL htenR hih
                have hmem : ((ci.tensor b).lolli cj) ∈ instrFormulas M v si := by
                  simp [instrFormulas, hne, htau, ci, cj, b]
                have hctx :
                    ({ci} + {b}) + (Multiset.replicate (gIndicator M sj) (.bang θ) +
                      (Multiset.replicate p a + Multiset.replicate q' b)) =
                    Multiset.replicate (gIndicator M sj) (.bang θ) +
                      ({ci} + Multiset.replicate p a + Multiset.replicate (q' + 1) b) := by
                  simp only [Multiset.replicate_succ, ← Multiset.singleton_add]
                  ac_rfl
                rw [hctx] at hlolli
                have hres := absorb_bang_theta M v (thetaIM_withL_instr M v hmem hlolli)
                simpa only [encodeIAntMinus, hgi, Multiset.replicate_one,
                  Multiset.singleton_add] using hres
              · simp only [hq, ↓reduceIte] at hstep'
                injection hstep' with hy_eq
                subst hy_eq
                have hq0 : q = 0 := by omega
                subst hq0
                let ck : IFormulaMinus α := .var (v (.state sk))
                have hih : ILLRRProvable
                    (ck ::ₘ (Multiset.replicate (gIndicator M sk) (.bang θ) +
                      Multiset.replicate p a)) ct := by
                  have heq : encodeIAntMinus M v (sk, p, 0) =
                      ck ::ₘ (Multiset.replicate (gIndicator M sk) (.bang θ) +
                        Multiset.replicate p a) := by
                    simp only [encodeIAntMinus, Multiset.replicate_zero, add_zero,
                      ← Multiset.singleton_add, ck, a, θ]
                    ac_rfl
                  rwa [heq] at ih
                have hEp : ILLRRProvable
                    ((b'.amp ct) ::ₘ (Multiset.replicate (gIndicator M sk) (.bang θ) +
                      Multiset.replicate p a)) ct := by
                  by_cases hsk : sk = M.terminal
                  · subst hsk
                    have hacc_t : M.Accepts (M.terminal, p, 0) :=
                      (M.accepts_iff_exists_acceptsIn _).mpr ⟨n, hy⟩
                    have hp0 : p = 0 := ((M.accepts_terminal_iff p 0).mp hacc_t).1
                    subst hp0
                    simp only [gIndicator, ↓reduceIte, Multiset.replicate_zero, add_zero]
                    exact ILLRRProvable.withL1 b' (.id ct)
                  · simp only [gIndicator, hsk, ↓reduceIte, Multiset.replicate_one,
                      Multiset.singleton_add]
                    simpa [Multiset.cons_swap] using illrr_aux_b'_bang M v p
                have hoplus := ILLRRProvable.oplusL hih hEp
                have hlolli := ILLRRProvable.lolliL (ILLRRProvable.id ci) hoplus
                have hmem : (ci.lolli (ck.oplus (b'.amp ct))) ∈ instrFormulas M v si := by
                  simp [instrFormulas, hne, htau, ci, ck, b', ct]
                have hctx :
                    {ci} + (Multiset.replicate (gIndicator M sk) (.bang θ) +
                      Multiset.replicate p a) =
                    Multiset.replicate (gIndicator M sk) (.bang θ) +
                      ({ci} + Multiset.replicate p a + Multiset.replicate 0 b) := by
                  simp only [Multiset.replicate_zero, add_zero]
                  ac_rfl
                rw [hctx] at hlolli
                have hres := absorb_bang_theta M v (thetaIM_withL_instr M v hmem hlolli)
                simpa only [encodeIAntMinus, hgi, Multiset.replicate_one,
                  Multiset.singleton_add] using hres

/-- **Lemma `\ref{Main Theorem 2}` (intuitionistic $\mathbf{ILLRR}$ form)**
(`main.tex:624-626, 957`): if $(s_i, p, q)$ is accepted by $M$, then
$(\oc\theta_M)^{g(s_i)}, c_i, a^p, b^q \Rightarrow c_t$ is provable in $\mathbf{ILLRR}$. -/
theorem lemma_main_theorem_2_illrr (id : ID S) (h : M.Accepts id) :
    ILLRRProvable (encodeISequentMinus M v id).ant (encodeISequentMinus M v id).suc := by
  rcases (M.accepts_iff_exists_acceptsIn id).mp h with ⟨n, hn⟩
  exact lemma_main_theorem_2_illrr_aux M v hn

/-- **Lemma `\ref{Main Theorem 2}`** (`main.tex:624-626`): for any two-counter machine
$M = (S, s_t, \tau)$ and any ID $(s_i, p, q)$, if $(s_i, p, q)$ is accepted by $M$, then
$(\oc\theta_M)^{g(s_i)}, c_i, a^p, b^q \Rightarrow c_t$ is provable in $\mathbf{CLLRR}$. -/
theorem lemma_main_theorem_2 (id : ID S) (h : M.Accepts id) :
    CLLRRProvable (encodeSequentMinus M v id).ant (encodeSequentMinus M v id).suc := by
  have hill := (lemma_main_theorem_2_illrr M v id h).toCLLRR
  simpa only [encodeISequentMinus, encodeSequentMinus, map_encodeIAntMinus_toFormulaMinus,
    IFormulaMinus.toFormulaMinus_var] using hill

end ForwardSimulation

/-! ## Phase Model $\mathcal{P}_M$ and Backward Simulation: Lemma `\ref{Main Lemma 2}` -/

/-- The commutative monoid $|\mathcal{M}|$ of finite multisets of propositional variables
underlying the phase model $\mathcal{P}_M$ (Section 4.2, `main.tex:775-784`). -/
@[ext]
structure MachineMonoid {S : Type u} {α : Type v}
    (M : TwoCounterMachine S) (v : CounterVar S ↪ α) : Type v where
  /-- Underlying finite multiset of propositional variables. -/
  val : Multiset α

/-- The set $\bot$ of the phase model $\mathcal{P}_M$ (`main.tex:778-781`):
$\{c_i a^p b^q \mid (s_i, p, q) \text{ accepted by } M\} \cup \{a' b^q\} \cup \{b' a^p\}$. -/
def machineBot {S : Type u} [DecidableEq S] {α : Type v}
    (M : TwoCounterMachine S) (v : CounterVar S ↪ α) : Set (MachineMonoid M v) :=
  {x | (∃ (s : S) (p q : ℕ), M.Accepts (s, p, q) ∧
          x.val = {v (.state s)} + Multiset.replicate p (v .a) + Multiset.replicate q (v .b)) ∨
       (∃ q : ℕ, x.val = {v .a'} + Multiset.replicate q (v .b)) ∨
       (∃ p : ℕ, x.val = {v .b'} + Multiset.replicate p (v .a))}

instance instCommMonoidMachineMonoid {S : Type u} {α : Type v}
    (M : TwoCounterMachine S) (v : CounterVar S ↪ α) : CommMonoid (MachineMonoid M v) where
  one := ⟨0⟩
  mul x y := ⟨x.val + y.val⟩
  mul_assoc x y z := MachineMonoid.ext (add_assoc x.val y.val z.val)
  one_mul x := MachineMonoid.ext (zero_add x.val)
  mul_one x := MachineMonoid.ext (add_zero x.val)
  mul_comm x y := MachineMonoid.ext (add_comm x.val y.val)

instance instPhaseSpaceMachineMonoid {S : Type u} [DecidableEq S] {α : Type v}
    (M : TwoCounterMachine S) (v : CounterVar S ↪ α) : PhaseSpace (MachineMonoid M v) where
  bot := machineBot M v

/-- The phase model $\mathcal{P}_M = ((\mathcal{M}, \bot), v)$ derived from a two-counter
machine $M$ (`main.tex:774-784`), with $v(p) = {\sim\sim}\{p\}$. -/
def machinePhaseModel {S : Type u} [DecidableEq S] {α : Type v}
    (M : TwoCounterMachine S) (v : CounterVar S ↪ α) :
    PhaseModel (MachineMonoid M v) α where
  val p := PhaseSpace.dualFact (PhaseSpace.orthogonal {⟨{p}⟩})

section MultisetCountHelpers

variable {S : Type u} {α : Type v} (v : CounterVar S ↪ α)

private theorem count_id_state [DecidableEq S] [DecidableEq α] (s s' : S) (p q : ℕ) :
    Multiset.count (v (.state s'))
      ({v (.state s)} + Multiset.replicate p (v .a) + Multiset.replicate q (v .b)) =
      if s = s' then 1 else 0 := by
  have h1 : v .a ≠ v (.state s') := fun h => by cases v.injective h
  have h2 : v .b ≠ v (.state s') := fun h => by cases v.injective h
  simp only [Multiset.count_add, Multiset.count_singleton, Multiset.count_replicate,
    h1, h2, ↓reduceIte, add_zero]
  by_cases hs : s = s'
  · subst hs; simp
  · have hne : v (.state s') ≠ v (.state s) :=
      fun h => hs (CounterVar.state.inj (v.injective h)).symm
    simp [hs, hne]

private theorem count_id_a [DecidableEq α] (s : S) (p q : ℕ) :
    Multiset.count (v .a)
      ({v (.state s)} + Multiset.replicate p (v .a) + Multiset.replicate q (v .b)) = p := by
  have h1 : v .a ≠ v (.state s) := fun h => by cases v.injective h
  have h2 : v .b ≠ v .a := fun h => by cases v.injective h
  simp [Multiset.count_replicate, h1, h2]

private theorem count_id_b [DecidableEq α] (s : S) (p q : ℕ) :
    Multiset.count (v .b)
      ({v (.state s)} + Multiset.replicate p (v .a) + Multiset.replicate q (v .b)) = q := by
  have h1 : v .b ≠ v (.state s) := fun h => by cases v.injective h
  have h2 : v .a ≠ v .b := fun h => by cases v.injective h
  simp [Multiset.count_replicate, h1, h2]

private theorem count_a'_state [DecidableEq α] (s' : S) (q : ℕ) :
    Multiset.count (v (.state s')) ({v .a'} + Multiset.replicate q (v .b)) = 0 := by
  have h1 : v (.state s') ≠ v .a' := fun h => by cases v.injective h
  have h2 : v .b ≠ v (.state s') := fun h => by cases v.injective h
  simp [Multiset.count_replicate, h1, h2]

private theorem count_b'_state [DecidableEq α] (s' : S) (p : ℕ) :
    Multiset.count (v (.state s')) ({v .b'} + Multiset.replicate p (v .a)) = 0 := by
  have h1 : v (.state s') ≠ v .b' := fun h => by cases v.injective h
  have h2 : v .a ≠ v (.state s') := fun h => by cases v.injective h
  simp [Multiset.count_replicate, h1, h2]

private theorem count_id_a' [DecidableEq α] (s : S) (p q : ℕ) :
    Multiset.count (v .a')
      ({v (.state s)} + Multiset.replicate p (v .a) + Multiset.replicate q (v .b)) = 0 := by
  have h1 : v .a' ≠ v (.state s) := fun h => by cases v.injective h
  have h2 : v .a ≠ v .a' := fun h => by cases v.injective h
  have h3 : v .b ≠ v .a' := fun h => by cases v.injective h
  simp [Multiset.count_replicate, h1, h2, h3]

private theorem count_id_b' [DecidableEq α] (s : S) (p q : ℕ) :
    Multiset.count (v .b')
      ({v (.state s)} + Multiset.replicate p (v .a) + Multiset.replicate q (v .b)) = 0 := by
  have h1 : v .b' ≠ v (.state s) := fun h => by cases v.injective h
  have h2 : v .a ≠ v .b' := fun h => by cases v.injective h
  have h3 : v .b ≠ v .b' := fun h => by cases v.injective h
  simp [Multiset.count_replicate, h1, h2, h3]

private theorem count_a'_b' [DecidableEq α] (q : ℕ) :
    Multiset.count (v .b') ({v .a'} + Multiset.replicate q (v .b)) = 0 := by
  have h1 : v .b' ≠ v .a' := fun h => by cases v.injective h
  have h2 : v .b ≠ v .b' := fun h => by cases v.injective h
  simp [Multiset.count_replicate, h1, h2]

private theorem count_b'_a' [DecidableEq α] (p : ℕ) :
    Multiset.count (v .a') ({v .b'} + Multiset.replicate p (v .a)) = 0 := by
  have h1 : v .a' ≠ v .b' := fun h => by cases v.injective h
  have h2 : v .a ≠ v .a' := fun h => by cases v.injective h
  simp [Multiset.count_replicate, h1, h2]

end MultisetCountHelpers

section BackwardSimulation

variable {S : Type u} {α : Type v}
variable (M : TwoCounterMachine S) (v : CounterVar S ↪ α)

private def mkVar (x : α) : MachineMonoid M v := ⟨{x}⟩

private theorem machineMonoid_val_one : ((1 : MachineMonoid M v).val) = 0 := rfl

private theorem machineMonoid_val_mul (x y : MachineMonoid M v) :
    (x * y).val = x.val + y.val := rfl

private theorem list_prod_replicate_mkVar (x : α) (n : ℕ) :
    (List.replicate n (mkVar M v x)).prod = ⟨Multiset.replicate n x⟩ := by
  induction n with
  | zero => exact MachineMonoid.ext rfl
  | succ n ih =>
      rw [List.replicate_succ, List.prod_cons, ih]
      apply MachineMonoid.ext
      simp [machineMonoid_val_mul, mkVar, Multiset.replicate_succ, Multiset.singleton_add]

variable [DecidableEq S]

private theorem mkVar_mem_val (x : α) :
    mkVar M v x ∈ (machinePhaseModel M v).val x :=
  PhaseSpace.orth_extensive {mkVar M v x} (Set.mem_singleton _)

/-- Observation at `main.tex:786`: $\mathcal{I} = \{1\}$ in the phase model $\mathcal{P}_M$. -/
theorem machinePhaseModel_idempotentsOne :
    idempotentsOne (MachineMonoid M v) = {(1 : MachineMonoid M v)} := by
  ext x
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hx
    have hmul : x.val + x.val = x.val := congrArg MachineMonoid.val hx.2
    have hcard : x.val.card + x.val.card = x.val.card := by
      rw [← Multiset.card_add, hmul]
    have h0 : x.val.card = 0 := by omega
    exact MachineMonoid.ext (Multiset.card_eq_zero.mp h0)
  · rintro rfl
    exact one_mem_idempotentsOne (MachineMonoid M v)

private theorem mem_bot_id_iff (s : S) (p q : ℕ) :
    (⟨{v (.state s)} + Multiset.replicate p (v .a) + Multiset.replicate q (v .b)⟩ :
      MachineMonoid M v) ∈ (PhaseSpace.bot : Set (MachineMonoid M v)) ↔ M.Accepts (s, p, q) := by
  classical
  constructor
  · rintro (⟨s', p', q', hacc, heq⟩ | ⟨q', heq⟩ | ⟨p', heq⟩)
    · have hcs := congrArg (Multiset.count (v (.state s))) heq
      rw [count_id_state v s s p q, count_id_state v s' s p' q'] at hcs
      have hs : s' = s := by
        by_contra hne
        simp [hne] at hcs
      subst hs
      have hca := congrArg (Multiset.count (v .a)) heq
      rw [count_id_a v s' p q, count_id_a v s' p' q'] at hca
      have hcb := congrArg (Multiset.count (v .b)) heq
      rw [count_id_b v s' p q, count_id_b v s' p' q'] at hcb
      subst hca; subst hcb
      exact hacc
    · have hcs := congrArg (Multiset.count (v (.state s))) heq
      rw [count_id_state v s s p q, count_a'_state v s q'] at hcs
      simp at hcs
    · have hcs := congrArg (Multiset.count (v (.state s))) heq
      rw [count_id_state v s s p q, count_b'_state v s p'] at hcs
      simp at hcs
  · intro hacc
    exact Or.inl ⟨s, p, q, hacc, rfl⟩

private theorem mem_orth_state_iff (s : S) (x : MachineMonoid M v) :
    x ∈ PhaseSpace.orthogonal ({mkVar M v (v (.state s))} : Set (MachineMonoid M v)) ↔
      ∃ p q : ℕ, M.Accepts (s, p, q) ∧
        x.val = Multiset.replicate p (v .a) + Multiset.replicate q (v .b) := by
  classical
  constructor
  · intro hx
    have hbot : mkVar M v (v (.state s)) * x ∈ (PhaseSpace.bot : Set (MachineMonoid M v)) := by
      rw [mul_comm]
      exact hx _ (Set.mem_singleton _)
    rcases hbot with ⟨s', p', q', hacc, heq⟩ | ⟨q', heq⟩ | ⟨p', heq⟩
    · simp only [machineMonoid_val_mul, mkVar] at heq
      have hcs := congrArg (Multiset.count (v (.state s))) heq
      rw [Multiset.count_add, Multiset.count_singleton_self, count_id_state v s' s p' q'] at hcs
      have hs : s' = s := by
        by_contra hne
        simp [hne] at hcs
      subst hs
      rw [add_assoc] at heq
      exact ⟨p', q', hacc, add_left_cancel heq⟩
    · simp only [machineMonoid_val_mul, mkVar] at heq
      have hcs := congrArg (Multiset.count (v (.state s))) heq
      rw [Multiset.count_add, Multiset.count_singleton_self, count_a'_state v s q'] at hcs
      omega
    · simp only [machineMonoid_val_mul, mkVar] at heq
      have hcs := congrArg (Multiset.count (v (.state s))) heq
      rw [Multiset.count_add, Multiset.count_singleton_self, count_b'_state v s p'] at hcs
      omega
  · rintro ⟨p, q, hacc, hx⟩ y hy
    rw [Set.mem_singleton_iff.mp hy, mul_comm]
    refine Or.inl ⟨s, p, q, hacc, ?_⟩
    simp only [machineMonoid_val_mul, mkVar, hx, add_assoc]

private theorem mem_orth_state_a_iff (s : S) (x : MachineMonoid M v) :
    x ∈ PhaseSpace.orthogonal
        ({mkVar M v (v (.state s)) * mkVar M v (v .a)} : Set (MachineMonoid M v)) ↔
      ∃ p q : ℕ, M.Accepts (s, p + 1, q) ∧
        x.val = Multiset.replicate p (v .a) + Multiset.replicate q (v .b) := by
  classical
  constructor
  · intro hx
    have hbot : (mkVar M v (v (.state s)) * mkVar M v (v .a)) * x ∈
        (PhaseSpace.bot : Set (MachineMonoid M v)) := by
      rw [mul_comm]
      exact hx _ (Set.mem_singleton _)
    have hax : (mkVar M v (v .a) * x) ∈
        PhaseSpace.orthogonal ({mkVar M v (v (.state s))} : Set (MachineMonoid M v)) := by
      intro y hy
      rw [Set.mem_singleton_iff.mp hy, mul_comm, ← mul_assoc]
      exact hbot
    rcases (mem_orth_state_iff M v s _).mp hax with ⟨p', q, hacc, heq⟩
    simp only [machineMonoid_val_mul, mkVar] at heq
    have hca := congrArg (Multiset.count (v .a)) heq
    have hba : v .b ≠ v .a := fun h => by cases v.injective h
    simp only [Multiset.count_add, Multiset.count_singleton_self, Multiset.count_replicate,
      ↓reduceIte, hba, add_zero] at hca
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p' ≠ 0)
    rw [Multiset.replicate_succ, ← Multiset.singleton_add, add_assoc] at heq
    exact ⟨p, q, hacc, add_left_cancel heq⟩
  · rintro ⟨p, q, hacc, hx⟩ y hy
    rw [Set.mem_singleton_iff.mp hy, mul_comm]
    refine Or.inl ⟨s, p + 1, q, hacc, ?_⟩
    simp only [machineMonoid_val_mul, mkVar, hx, Multiset.replicate_succ, ← Multiset.singleton_add]
    ac_rfl

private theorem mem_orth_state_b_iff (s : S) (x : MachineMonoid M v) :
    x ∈ PhaseSpace.orthogonal
        ({mkVar M v (v (.state s)) * mkVar M v (v .b)} : Set (MachineMonoid M v)) ↔
      ∃ p q : ℕ, M.Accepts (s, p, q + 1) ∧
        x.val = Multiset.replicate p (v .a) + Multiset.replicate q (v .b) := by
  classical
  constructor
  · intro hx
    have hbot : (mkVar M v (v (.state s)) * mkVar M v (v .b)) * x ∈
        (PhaseSpace.bot : Set (MachineMonoid M v)) := by
      rw [mul_comm]
      exact hx _ (Set.mem_singleton _)
    have hbx : (mkVar M v (v .b) * x) ∈
        PhaseSpace.orthogonal ({mkVar M v (v (.state s))} : Set (MachineMonoid M v)) := by
      intro y hy
      rw [Set.mem_singleton_iff.mp hy, mul_comm, ← mul_assoc]
      exact hbot
    rcases (mem_orth_state_iff M v s _).mp hbx with ⟨p, q', hacc, heq⟩
    simp only [machineMonoid_val_mul, mkVar] at heq
    have hcb := congrArg (Multiset.count (v .b)) heq
    have hab : v .a ≠ v .b := fun h => by cases v.injective h
    simp only [Multiset.count_add, Multiset.count_singleton_self, Multiset.count_replicate,
      ↓reduceIte, hab, zero_add] at hcb
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q' ≠ 0)
    have hrep : Multiset.replicate p (v .a) + Multiset.replicate (q + 1) (v .b) =
        {v .b} + (Multiset.replicate p (v .a) + Multiset.replicate q (v .b)) := by
      rw [Multiset.replicate_succ, ← Multiset.singleton_add]
      ac_rfl
    rw [hrep] at heq
    exact ⟨p, q, hacc, add_left_cancel heq⟩
  · rintro ⟨p, q, hacc, hx⟩ y hy
    rw [Set.mem_singleton_iff.mp hy, mul_comm]
    refine Or.inl ⟨s, p, q + 1, hacc, ?_⟩
    simp only [machineMonoid_val_mul, mkVar, hx, Multiset.replicate_succ, ← Multiset.singleton_add]
    ac_rfl

private theorem mem_orth_a'_iff (x : MachineMonoid M v) :
    x ∈ PhaseSpace.orthogonal ({mkVar M v (v .a')} : Set (MachineMonoid M v)) ↔
      ∃ q : ℕ, x.val = Multiset.replicate q (v .b) := by
  classical
  constructor
  · intro hx
    have hbot : mkVar M v (v .a') * x ∈ (PhaseSpace.bot : Set (MachineMonoid M v)) := by
      rw [mul_comm]
      exact hx _ (Set.mem_singleton _)
    rcases hbot with ⟨s', p', q', _, heq⟩ | ⟨q', heq⟩ | ⟨p', heq⟩
    · simp only [machineMonoid_val_mul, mkVar] at heq
      have hca := congrArg (Multiset.count (v .a')) heq
      rw [Multiset.count_add, Multiset.count_singleton_self, count_id_a' v s' p' q'] at hca
      omega
    · simp only [machineMonoid_val_mul, mkVar] at heq
      exact ⟨q', add_left_cancel heq⟩
    · simp only [machineMonoid_val_mul, mkVar] at heq
      have hca := congrArg (Multiset.count (v .a')) heq
      rw [Multiset.count_add, Multiset.count_singleton_self, count_b'_a' v p'] at hca
      omega
  · rintro ⟨q, hx⟩ y hy
    rw [Set.mem_singleton_iff.mp hy, mul_comm]
    refine Or.inr (Or.inl ⟨q, ?_⟩)
    simp only [machineMonoid_val_mul, mkVar, hx]

private theorem mem_orth_b'_iff (x : MachineMonoid M v) :
    x ∈ PhaseSpace.orthogonal ({mkVar M v (v .b')} : Set (MachineMonoid M v)) ↔
      ∃ p : ℕ, x.val = Multiset.replicate p (v .a) := by
  classical
  constructor
  · intro hx
    have hbot : mkVar M v (v .b') * x ∈ (PhaseSpace.bot : Set (MachineMonoid M v)) := by
      rw [mul_comm]
      exact hx _ (Set.mem_singleton _)
    rcases hbot with ⟨s', p', q', _, heq⟩ | ⟨q', heq⟩ | ⟨p', heq⟩
    · simp only [machineMonoid_val_mul, mkVar] at heq
      have hcb := congrArg (Multiset.count (v .b')) heq
      rw [Multiset.count_add, Multiset.count_singleton_self, count_id_b' v s' p' q'] at hcb
      omega
    · simp only [machineMonoid_val_mul, mkVar] at heq
      have hcb := congrArg (Multiset.count (v .b')) heq
      rw [Multiset.count_add, Multiset.count_singleton_self, count_a'_b' v q'] at hcb
      omega
    · simp only [machineMonoid_val_mul, mkVar] at heq
      exact ⟨p', add_left_cancel heq⟩
  · rintro ⟨p, hx⟩ y hy
    rw [Set.mem_singleton_iff.mp hy, mul_comm]
    refine Or.inr (Or.inr ⟨p, ?_⟩)
    simp only [machineMonoid_val_mul, mkVar, hx]

/-- Observation at `main.tex:786`: $v(c_t) = \bot$ in the phase model $\mathcal{P}_M$. -/
theorem machinePhaseModel_val_terminal :
    (machinePhaseModel M v).val (v (.state M.terminal)) = ⊥ := by
  have horth :
      PhaseSpace.orthogonal ({mkVar M v (v (.state M.terminal))} : Set (MachineMonoid M v)) =
        {(1 : MachineMonoid M v)} := by
    ext x
    rw [mem_orth_state_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, q, hacc, hx⟩
      rcases (M.accepts_terminal_iff p q).mp hacc with ⟨rfl, rfl⟩
      apply MachineMonoid.ext
      simpa [machineMonoid_val_one] using hx
    · rintro rfl
      exact ⟨0, 0, M.accepts_terminal_zero, by simp [machineMonoid_val_one]⟩
  apply SetLike.coe_injective
  change PhaseSpace.orthogonal
      (PhaseSpace.orthogonal ({mkVar M v (v (.state M.terminal))} : Set (MachineMonoid M v))) =
    (PhaseSpace.bot : Set (MachineMonoid M v))
  rw [horth, PhaseSpace.orth_one_eq_bot]

private theorem val_le_fact_of_mem (x : α) (F : PhaseSpace.Fact (MachineMonoid M v))
    (hx : mkVar M v x ∈ F) :
    (machinePhaseModel M v).val x ≤ F := by
  change PhaseSpace.orthogonal (PhaseSpace.orthogonal {mkVar M v x}) ⊆
    (F : Set (MachineMonoid M v))
  rw [PhaseSpace.dual_dual_subset_Fact_iff]
  exact Set.singleton_subset_iff.mpr hx

private theorem tensor_val_le_fact_of_mem (x y : α) (F : PhaseSpace.Fact (MachineMonoid M v))
    (hxy : mkVar M v x * mkVar M v y ∈ F) :
    PhaseSpace.Fact.tensor ((machinePhaseModel M v).val x) ((machinePhaseModel M v).val y) ≤ F := by
  change PhaseSpace.orthogonal
      (PhaseSpace.orthogonal
        (((machinePhaseModel M v).val x : Set (MachineMonoid M v)) *
          ((machinePhaseModel M v).val y : Set (MachineMonoid M v)))) ⊆
    (F : Set (MachineMonoid M v))
  rw [PhaseSpace.dual_dual_subset_Fact_iff]
  have hprod :
      ((machinePhaseModel M v).val x : Set (MachineMonoid M v)) *
        ((machinePhaseModel M v).val y : Set (MachineMonoid M v)) ⊆
      PhaseSpace.orthogonal (PhaseSpace.orthogonal ({mkVar M v x * mkVar M v y} :
        Set (MachineMonoid M v))) := by
    have h := (proposition_closure ({mkVar M v x} : Set (MachineMonoid M v))
      ({mkVar M v y} : Set (MachineMonoid M v))).2.2.2
    simpa [machinePhaseModel, mkVar, Set.singleton_mul_singleton] using h
  refine hprod.trans ?_
  rw [PhaseSpace.dual_dual_subset_Fact_iff]
  exact Set.singleton_subset_iff.mpr hxy

private theorem isTrue_instrFormulas (s : S) :
    ∀ A ∈ instrFormulas M v s, IsTrue (machinePhaseModel M v) A.toFormulaMinus.toFormula := by
  intro A hA
  let P := machinePhaseModel M v
  by_cases hne : s = M.terminal
  · simp [instrFormulas, hne] at hA
  · simp only [instrFormulas, hne, ↓reduceDIte] at hA
    cases htau : M.tau ⟨s, hne⟩ with
    | inc c sk =>
        cases c with
        | A =>
            rw [htau, List.mem_singleton] at hA
            subst hA
            simp only [IFormulaMinus.toFormulaMinus_lolli, FormulaMinus.toFormula_lolli,
              isTrue_lolli_iff]
            simp only [IFormulaMinus.toFormulaMinus_var, FormulaMinus.toFormula_var,
              IFormulaMinus.toFormulaMinus_tensor, FormulaMinus.toFormula_tensor]
            apply val_le_fact_of_mem
            have hsub :
                PhaseSpace.orthogonal (PhaseSpace.orthogonal
                  ({mkVar M v (v (.state sk)) * mkVar M v (v .a)} : Set (MachineMonoid M v))) ⊆
                (interp P (.tensor (.var (v (.state sk))) (.var (v .a))) :
                  Set (MachineMonoid M v)) := by
              rw [PhaseSpace.dual_dual_subset_Fact_iff, Set.singleton_subset_iff]
              exact PhaseSpace.Fact.mul_subset_tensor
                (Set.mul_mem_mul (mkVar_mem_val M v (v (.state sk))) (mkVar_mem_val M v (v .a)))
            apply hsub
            intro x hx
            rcases (mem_orth_state_a_iff M v sk x).mp hx with ⟨p, q, hacc, hxval⟩
            have hstep : M.Step (s, p, q) (sk, p + 1, q) := by
              rw [M.step_iff, M.step_of_ne_terminal hne, htau]
            refine Or.inl ⟨s, p, q, M.accepts_of_step hstep hacc, ?_⟩
            simp only [machineMonoid_val_mul, mkVar, hxval, add_assoc]
        | B =>
            rw [htau, List.mem_singleton] at hA
            subst hA
            rw [IFormulaMinus.toFormulaMinus_lolli, FormulaMinus.toFormula_lolli, isTrue_lolli_iff]
            apply val_le_fact_of_mem
            have hsub :
                PhaseSpace.orthogonal (PhaseSpace.orthogonal
                  ({mkVar M v (v (.state sk)) * mkVar M v (v .b)} : Set (MachineMonoid M v))) ⊆
                (interp P (.tensor (.var (v (.state sk))) (.var (v .b))) :
                  Set (MachineMonoid M v)) := by
              rw [PhaseSpace.dual_dual_subset_Fact_iff, Set.singleton_subset_iff]
              exact PhaseSpace.Fact.mul_subset_tensor
                (Set.mul_mem_mul (mkVar_mem_val M v (v (.state sk))) (mkVar_mem_val M v (v .b)))
            apply hsub
            intro x hx
            rcases (mem_orth_state_b_iff M v sk x).mp hx with ⟨p, q, hacc, hxval⟩
            have hstep : M.Step (s, p, q) (sk, p, q + 1) := by
              rw [M.step_iff, M.step_of_ne_terminal hne, htau]
            refine Or.inl ⟨s, p, q, M.accepts_of_step hstep hacc, ?_⟩
            simp only [machineMonoid_val_mul, mkVar, hxval, add_assoc]
    | dec c sk sl =>
        cases c with
        | A =>
            rw [htau, List.mem_cons, List.mem_singleton] at hA
            rcases hA with rfl | rfl
            · rw [IFormulaMinus.toFormulaMinus_lolli, FormulaMinus.toFormula_lolli,
                isTrue_lolli_iff]
              apply tensor_val_le_fact_of_mem
              intro x hx
              rcases (mem_orth_state_iff M v sk x).mp hx with ⟨p, q, hacc, hxval⟩
              have hstep : M.Step (s, p + 1, q) (sk, p, q) := by
                rw [M.step_iff, M.step_of_ne_terminal hne, htau]; simp
              refine Or.inl ⟨s, p + 1, q, M.accepts_of_step hstep hacc, ?_⟩
              simp only [machineMonoid_val_mul, mkVar, hxval, Multiset.replicate_succ,
                ← Multiset.singleton_add]
              ac_rfl
            · rw [IFormulaMinus.toFormulaMinus_lolli, FormulaMinus.toFormula_lolli,
                isTrue_lolli_iff]
              apply val_le_fact_of_mem
              intro x hx
              have ha'_mem : mkVar M v (v .a') ∈
                  (interp P (.amp (.var (v .a')) (.var (v (.state M.terminal)))) :
                    Set (MachineMonoid M v)) := by
                refine ⟨mkVar_mem_val M v (v .a'), ?_⟩
                change mkVar M v (v .a') ∈ (machinePhaseModel M v).val (v (.state M.terminal))
                rw [machinePhaseModel_val_terminal]
                exact Or.inr (Or.inl ⟨0, by simp [mkVar]⟩)
              have hx_a' : x ∈ PhaseSpace.orthogonal
                  ({mkVar M v (v .a')} : Set (MachineMonoid M v)) := by
                intro y hy
                rw [Set.mem_singleton_iff.mp hy]
                exact hx _ (Or.inr ha'_mem)
              rcases (mem_orth_a'_iff M v x).mp hx_a' with ⟨q, hxval⟩
              have hbot_l : mkVar M v (v (.state sl)) * x ∈
                  (PhaseSpace.bot : Set (MachineMonoid M v)) := by
                rw [mul_comm]
                exact hx _ (Or.inl (mkVar_mem_val M v (v (.state sl))))
              have hacc_l : M.Accepts (sl, 0, q) := by
                refine (mem_bot_id_iff M v sl 0 q).mp ?_
                convert hbot_l using 1
                apply MachineMonoid.ext
                simp [machineMonoid_val_mul, mkVar, hxval]
              have hstep : M.Step (s, 0, q) (sl, 0, q) := by
                rw [M.step_iff, M.step_of_ne_terminal hne, htau]; simp
              refine Or.inl ⟨s, 0, q, M.accepts_of_step hstep hacc_l, ?_⟩
              simp [machineMonoid_val_mul, mkVar, hxval]
        | B =>
            rw [htau, List.mem_cons, List.mem_singleton] at hA
            rcases hA with rfl | rfl
            · rw [IFormulaMinus.toFormulaMinus_lolli, FormulaMinus.toFormula_lolli,
                isTrue_lolli_iff]
              apply tensor_val_le_fact_of_mem
              intro x hx
              rcases (mem_orth_state_iff M v sk x).mp hx with ⟨p, q, hacc, hxval⟩
              have hstep : M.Step (s, p, q + 1) (sk, p, q) := by
                rw [M.step_iff, M.step_of_ne_terminal hne, htau]; simp
              refine Or.inl ⟨s, p, q + 1, M.accepts_of_step hstep hacc, ?_⟩
              simp only [machineMonoid_val_mul, mkVar, hxval, Multiset.replicate_succ,
                ← Multiset.singleton_add]
              ac_rfl
            · rw [IFormulaMinus.toFormulaMinus_lolli, FormulaMinus.toFormula_lolli,
                isTrue_lolli_iff]
              apply val_le_fact_of_mem
              intro x hx
              have hb'_mem : mkVar M v (v .b') ∈
                  (interp P (.amp (.var (v .b')) (.var (v (.state M.terminal)))) :
                    Set (MachineMonoid M v)) := by
                refine ⟨mkVar_mem_val M v (v .b'), ?_⟩
                change mkVar M v (v .b') ∈ (machinePhaseModel M v).val (v (.state M.terminal))
                rw [machinePhaseModel_val_terminal]
                exact Or.inr (Or.inr ⟨0, by simp [mkVar]⟩)
              have hx_b' : x ∈ PhaseSpace.orthogonal
                  ({mkVar M v (v .b')} : Set (MachineMonoid M v)) := by
                intro y hy
                rw [Set.mem_singleton_iff.mp hy]
                exact hx _ (Or.inr hb'_mem)
              rcases (mem_orth_b'_iff M v x).mp hx_b' with ⟨p, hxval⟩
              have hbot_l : mkVar M v (v (.state sl)) * x ∈
                  (PhaseSpace.bot : Set (MachineMonoid M v)) := by
                rw [mul_comm]
                exact hx _ (Or.inl (mkVar_mem_val M v (v (.state sl))))
              have hacc_l : M.Accepts (sl, p, 0) := by
                refine (mem_bot_id_iff M v sl p 0).mp ?_
                convert hbot_l using 1
                apply MachineMonoid.ext
                simp [machineMonoid_val_mul, mkVar, hxval]
              have hstep : M.Step (s, p, 0) (sl, p, 0) := by
                rw [M.step_iff, M.step_of_ne_terminal hne, htau]; simp
              refine Or.inl ⟨s, p, 0, M.accepts_of_step hstep hacc_l, ?_⟩
              simp [machineMonoid_val_mul, mkVar, hxval]

private theorem isTrue_auxAmp :
    IsTrue (machinePhaseModel M v) (auxAmp M v).toFormulaMinus.toFormula := by
  let P := machinePhaseModel M v
  simp only [auxAmp, IFormulaMinus.toFormulaMinus_amp, FormulaMinus.toFormula_amp,
    IFormulaMinus.toFormulaMinus_lolli, FormulaMinus.toFormula_lolli, isTrue_amp_iff]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [isTrue_lolli_iff]
    apply val_le_fact_of_mem
    refine ⟨mkVar_mem_val M v (v .a'), ?_⟩
    change mkVar M v (v .a') ∈ (machinePhaseModel M v).val (v (.state M.terminal))
    rw [machinePhaseModel_val_terminal]
    exact Or.inr (Or.inl ⟨0, by simp [mkVar]⟩)
  · rw [isTrue_lolli_iff]
    have hstep :
        PhaseSpace.Fact.tensor
          (interp P (.amp (.var (v .a')) (.var (v (.state M.terminal)))))
          (interp P (.var (v .b))) ≤
        PhaseSpace.Fact.tensor (P.val (v .a')) (P.val (v .b)) :=
      PhaseSpace.Fact.tensor_le_tensor Set.inter_subset_left le_rfl
    refine hstep.trans (tensor_val_le_fact_of_mem M v (v .a') (v .b) _ ⟨?_, ?_⟩)
    · intro x hx
      rcases (mem_orth_a'_iff M v x).mp hx with ⟨q, hxval⟩
      refine Or.inr (Or.inl ⟨q + 1, ?_⟩)
      simp only [machineMonoid_val_mul, mkVar, hxval, Multiset.replicate_succ,
        ← Multiset.singleton_add]
      ac_rfl
    · change mkVar M v (v .a') * mkVar M v (v .b) ∈
        (machinePhaseModel M v).val (v (.state M.terminal))
      rw [machinePhaseModel_val_terminal]
      exact Or.inr (Or.inl ⟨1, by simp [machineMonoid_val_mul, mkVar]⟩)
  · rw [isTrue_lolli_iff]
    apply val_le_fact_of_mem
    refine ⟨mkVar_mem_val M v (v .b'), ?_⟩
    change mkVar M v (v .b') ∈ (machinePhaseModel M v).val (v (.state M.terminal))
    rw [machinePhaseModel_val_terminal]
    exact Or.inr (Or.inr ⟨0, by simp [mkVar]⟩)
  · rw [isTrue_lolli_iff]
    have hstep :
        PhaseSpace.Fact.tensor
          (interp P (.amp (.var (v .b')) (.var (v (.state M.terminal)))))
          (interp P (.var (v .a))) ≤
        PhaseSpace.Fact.tensor (P.val (v .b')) (P.val (v .a)) :=
      PhaseSpace.Fact.tensor_le_tensor Set.inter_subset_left le_rfl
    refine hstep.trans (tensor_val_le_fact_of_mem M v (v .b') (v .a) _ ⟨?_, ?_⟩)
    · intro x hx
      rcases (mem_orth_b'_iff M v x).mp hx with ⟨p, hxval⟩
      refine Or.inr (Or.inr ⟨p + 1, ?_⟩)
      simp only [machineMonoid_val_mul, mkVar, hxval, Multiset.replicate_succ,
        ← Multiset.singleton_add]
      ac_rfl
    · change mkVar M v (v .b') * mkVar M v (v .a) ∈
        (machinePhaseModel M v).val (v (.state M.terminal))
      rw [machinePhaseModel_val_terminal]
      exact Or.inr (Or.inr ⟨1, by simp [machineMonoid_val_mul, mkVar]⟩)

private theorem isTrue_foldAmp {As : List (IFormulaMinus α)} {acc : IFormulaMinus α}
    (hAs : ∀ A ∈ As, IsTrue (machinePhaseModel M v) A.toFormulaMinus.toFormula)
    (hacc : IsTrue (machinePhaseModel M v) acc.toFormulaMinus.toFormula) :
    IsTrue (machinePhaseModel M v) (foldAmp As acc).toFormulaMinus.toFormula := by
  induction As with
  | nil => exact hacc
  | cons A As ih =>
      simp only [foldAmp, IFormulaMinus.toFormulaMinus_amp, FormulaMinus.toFormula_amp,
        isTrue_amp_iff]
      exact ⟨hAs A List.mem_cons_self, ih fun B hB => hAs B (List.mem_cons_of_mem A hB)⟩

private theorem isTrue_bang_thetaM [Fintype S] :
    IsTrue (machinePhaseModel M v) (.bang (thetaM M v).toFormula) := by
  have htheta : IsTrue (machinePhaseModel M v) (thetaM M v).toFormula := by
    refine isTrue_foldAmp M v ?_ (isTrue_auxAmp M v)
    intro A hA
    rcases List.mem_flatMap.mp hA with ⟨s, _, hs⟩
    exact isTrue_instrFormulas M v s A hs
  exact isTrue_bang_of_isTrue (machinePhaseModel M v) htheta

/-- **Lemma `\ref{Main Lemma 2}` ($\mathbf{CLL}$ form)** (`main.tex:788-803`): if the encoded
sequent $(\oc\theta_M)^{g(s_i)}, c_i, a^p, b^q \Rightarrow c_t$ is provable in $\mathbf{CLL}$,
then $(s_i, p, q)$ is accepted by $M$. -/
theorem lemma_main_lemma_2_cll [Fintype S] (id : ID S)
    (hprov : CLLProvable (encodeSequent M v id).ant (encodeSequent M v id).suc) :
    M.Accepts id := by
  rcases id with ⟨s, p, q⟩
  let P := machinePhaseModel M v
  let Γ : Multiset (Formula α) :=
    Multiset.replicate (gIndicator M s) (.bang (thetaM M v).toFormula)
  let As : List (Formula α) :=
    [.var (v (.state s))] ++ List.replicate p (.var (v .a)) ++ List.replicate q (.var (v .b))
  let xs : List (MachineMonoid M v) :=
    [mkVar M v (v (.state s))] ++ List.replicate p (mkVar M v (v .a)) ++
      List.replicate q (mkVar M v (v .b))
  have hant : (encodeSequent M v (s, p, q)).ant = Γ + Multiset.ofList As := by
    simp only [encodeSequent, encodeAntMinus, Γ, As, Multiset.map_add, Multiset.map_replicate,
      Multiset.map_singleton, FormulaMinus.toFormula_bang, FormulaMinus.toFormula_var]
    rw [← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_replicate,
      ← Multiset.coe_replicate]
    rfl
  rw [hant] at hprov
  have hΓ : ∀ B ∈ Γ, IsTrue P B := by
    intro B hB
    rw [(Multiset.mem_replicate.mp hB).2]
    exact isTrue_bang_thetaM M v
  have hxs : List.Forall₂ (fun x A => x ∈ interp P A) xs As := by
    have happ : ∀ {l₁ l₂ : List (MachineMonoid M v)} {r₁ r₂ : List (Formula α)},
        List.Forall₂ (fun x A => x ∈ interp P A) l₁ r₁ →
        List.Forall₂ (fun x A => x ∈ interp P A) l₂ r₂ →
        List.Forall₂ (fun x A => x ∈ interp P A) (l₁ ++ l₂) (r₁ ++ r₂) := by
      intro l₁ l₂ r₁ r₂ h₁ h₂
      induction h₁ with
      | nil => exact h₂
      | cons ha _ ih => exact List.Forall₂.cons ha ih
    have hrep : ∀ (n : ℕ) {x : MachineMonoid M v} {A : Formula α},
        x ∈ interp P A →
        List.Forall₂ (fun y B => y ∈ interp P B) (List.replicate n x) (List.replicate n A) := by
      intro n x A h
      induction n with
      | zero => exact List.Forall₂.nil
      | succ n ih => exact List.Forall₂.cons h ih
    have h1 : List.Forall₂ (fun x A => x ∈ interp P A)
        [mkVar M v (v (.state s))] [.var (v (.state s))] :=
      List.Forall₂.cons (mkVar_mem_val M v (v (.state s))) List.Forall₂.nil
    have h2 := hrep p (A := .var (v .a)) (mkVar_mem_val M v (v .a))
    have h3 := hrep q (A := .var (v .b)) (mkVar_mem_val M v (v .b))
    exact happ (happ h1 h2) h3
  have hmem := lemma_inclusion_prod P Γ As (.var (v (.state M.terminal))) hprov hΓ xs hxs
  change xs.prod ∈ (machinePhaseModel M v).val (v (.state M.terminal)) at hmem
  rw [machinePhaseModel_val_terminal] at hmem
  have hprod : xs.prod =
      ⟨{v (.state s)} + Multiset.replicate p (v .a) + Multiset.replicate q (v .b)⟩ := by
    simp only [xs, List.prod_append, List.prod_singleton, list_prod_replicate_mkVar]
    apply MachineMonoid.ext
    simp [machineMonoid_val_mul, mkVar]
  rw [hprod] at hmem
  exact (mem_bot_id_iff M v s p q).mp hmem

/-- **Lemma `\ref{Main Lemma 2}`** (`main.tex:788-790`): for any two-counter machine
$M = (S, s_t, \tau)$ and any ID $(s_i, p, q)$, if
$(\oc\theta_M)^{g(s_i)}, c_i, a^p, b^q \Rightarrow c_t$ is provable in $\mathbf{CLLRR}$, then
$(s_i, p, q)$ is accepted by $M$. -/
theorem lemma_main_lemma_2 [Fintype S] (id : ID S)
    (hprov : CLLRRProvable (encodeSequentMinus M v id).ant (encodeSequentMinus M v id).suc) :
    M.Accepts id :=
  lemma_main_lemma_2_cll M v id (by simpa only [encodeSequent, encodeSequentMinus,
    Multiset.map_singleton, FormulaMinus.toFormula_var] using hprov.toCLL)

/-- **Corollary `\ref{Main Corrollary}`** (`main.tex:806-808`): for any two-counter machine
$M = (S, s_t, \tau)$ and any ID $(s_i, p, q)$, the sequent
$(\oc\theta_M)^{g(s_i)}, c_i, a^p, b^q \Rightarrow c_t$ is provable in $\mathbf{CLLRR}$ if and
only if $(s_i, p, q)$ is accepted by $M$. -/
theorem corollary_main [Fintype S] (id : ID S) :
    CLLRRProvable (encodeSequentMinus M v id).ant (encodeSequentMinus M v id).suc ↔
      M.Accepts id :=
  ⟨lemma_main_lemma_2 M v id, lemma_main_theorem_2 M v id⟩

/-- Equivalence between provability in $\mathbf{ILLRR}$ and acceptance by $M$ (`main.tex:957`). -/
theorem corollary_main_illrr [Fintype S] (id : ID S) :
    ILLRRProvable (encodeISequentMinus M v id).ant (encodeISequentMinus M v id).suc ↔
      M.Accepts id := by
  constructor
  · intro h
    refine lemma_main_lemma_2 M v id ?_
    simpa only [encodeISequentMinus, encodeSequentMinus, map_encodeIAntMinus_toFormulaMinus,
      IFormulaMinus.toFormulaMinus_var] using h.toCLLRR
  · exact lemma_main_theorem_2_illrr M v id

/-- Equivalence between provability in $\mathbf{CLL}$ and acceptance by $M$. -/
theorem corollary_main_cll [Fintype S] (id : ID S) :
    CLLProvable (encodeSequent M v id).ant (encodeSequent M v id).suc ↔ M.Accepts id := by
  constructor
  · exact lemma_main_lemma_2_cll M v id
  · intro h
    have hcllrr := lemma_main_theorem_2 M v id h
    simpa only [encodeSequent, encodeSequentMinus, Multiset.map_singleton,
      FormulaMinus.toFormula_var] using hcllrr.toCLL

/-- Equivalence between provability in $\mathbf{ILL}$ and acceptance by $M$. -/
theorem corollary_main_ill [Fintype S] (id : ID S) :
    ILLProvable (encodeISequent M v id).ant (encodeISequent M v id).suc ↔ M.Accepts id := by
  constructor
  · intro h
    refine lemma_main_lemma_2_cll M v id ?_
    have hcll := h.toCLL
    have hmap :
        ((encodeIAntMinus M v id).map IFormulaMinus.toIFormula).map IFormula.toFormula =
          (encodeAntMinus M v id).map FormulaMinus.toFormula := by
      rw [← map_encodeIAntMinus_toFormulaMinus M v id, Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun A _ => ?_
      exact IFormulaMinus.toIFormula_toFormula A
    simpa only [encodeISequent, encodeSequent, Multiset.map_singleton, IFormula.toFormula_var,
      hmap] using hcll
  · intro h
    exact (lemma_main_theorem_2_illrr M v id h).toILLR.toILL

end BackwardSimulation

/-! ## Computability of the Encodings and Undecidability Theorems -/

section Undecidability

private theorem primrec_encodeISequentMinus {N : ℕ} (M : TwoCounterMachine (Fin N)) :
    Primrec (encodeISequentMinus M (natCounterVar N)) := by
  let v := natCounterVar N
  let headOf : Fin N → List (IFormulaMinus ℕ) := fun s =>
    List.replicate (gIndicator M s) (.bang (thetaIM M v)) ++ [.var (v (.state s))]
  have hhead : Primrec fun id : ID (Fin N) => headOf id.1 :=
    (Primrec.dom_finite headOf).comp Primrec.fst
  have ha : Primrec fun id : ID (Fin N) => List.replicate id.2.1 (IFormulaMinus.var (v .a)) :=
    primrec_list_replicate.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.const (IFormulaMinus.var (v .a)))
  have hb : Primrec fun id : ID (Fin N) => List.replicate id.2.2 (IFormulaMinus.var (v .b)) :=
    primrec_list_replicate.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.const (IFormulaMinus.var (v .b)))
  have hlist : Primrec fun id : ID (Fin N) =>
      headOf id.1 ++ (List.replicate id.2.1 (IFormulaMinus.var (v .a)) ++
        List.replicate id.2.2 (IFormulaMinus.var (v .b))) :=
    Primrec.list_append.comp hhead (Primrec.list_append.comp ha hb)
  have hseq := primrec_isequentMinus_ofList.comp hlist
    (Primrec.const (IFormulaMinus.var (v (.state M.terminal))))
  refine hseq.of_eq fun ⟨s, p, q⟩ => ?_
  simp only [encodeISequentMinus, encodeIAntMinus, headOf]
  congr 1
  simp only [← Multiset.coe_add, ← Multiset.coe_replicate, Multiset.coe_singleton, add_assoc]
  rfl

private theorem primrec_encodeSequentMinus {N : ℕ} (M : TwoCounterMachine (Fin N)) :
    Primrec (encodeSequentMinus M (natCounterVar N)) := by
  let v := natCounterVar N
  let headOf : Fin N → List (FormulaMinus ℕ) := fun s =>
    List.replicate (gIndicator M s) (.bang (thetaM M v)) ++ [.var (v (.state s))]
  have hhead : Primrec fun id : ID (Fin N) => headOf id.1 :=
    (Primrec.dom_finite headOf).comp Primrec.fst
  have ha : Primrec fun id : ID (Fin N) => List.replicate id.2.1 (FormulaMinus.var (v .a)) :=
    primrec_list_replicate.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.const (FormulaMinus.var (v .a)))
  have hb : Primrec fun id : ID (Fin N) => List.replicate id.2.2 (FormulaMinus.var (v .b)) :=
    primrec_list_replicate.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.const (FormulaMinus.var (v .b)))
  have hlist : Primrec fun id : ID (Fin N) =>
      headOf id.1 ++ (List.replicate id.2.1 (FormulaMinus.var (v .a)) ++
        List.replicate id.2.2 (FormulaMinus.var (v .b))) :=
    Primrec.list_append.comp hhead (Primrec.list_append.comp ha hb)
  have hseq := primrec_sequentMinus_ofLists.comp hlist
    (Primrec.const ([FormulaMinus.var (v (.state M.terminal))] : List (FormulaMinus ℕ)))
  refine hseq.of_eq fun ⟨s, p, q⟩ => ?_
  simp only [encodeSequentMinus, encodeAntMinus, headOf]
  congr 1
  simp only [← Multiset.coe_add, ← Multiset.coe_replicate, Multiset.coe_singleton, add_assoc]
  rfl

private theorem primrec_encodeISequent {N : ℕ} (M : TwoCounterMachine (Fin N)) :
    Primrec (encodeISequent M (natCounterVar N)) := by
  let v := natCounterVar N
  let headOf : Fin N → List (IFormula ℕ) := fun s =>
    List.replicate (gIndicator M s) (.bang (thetaIM M v).toIFormula) ++ [.var (v (.state s))]
  have hhead : Primrec fun id : ID (Fin N) => headOf id.1 :=
    (Primrec.dom_finite headOf).comp Primrec.fst
  have ha : Primrec fun id : ID (Fin N) => List.replicate id.2.1 (IFormula.var (v .a)) :=
    primrec_list_replicate.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.const (IFormula.var (v .a)))
  have hb : Primrec fun id : ID (Fin N) => List.replicate id.2.2 (IFormula.var (v .b)) :=
    primrec_list_replicate.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.const (IFormula.var (v .b)))
  have hlist : Primrec fun id : ID (Fin N) =>
      headOf id.1 ++ (List.replicate id.2.1 (IFormula.var (v .a)) ++
        List.replicate id.2.2 (IFormula.var (v .b))) :=
    Primrec.list_append.comp hhead (Primrec.list_append.comp ha hb)
  have hseq := primrec_isequent_ofList.comp hlist
    (Primrec.const (IFormula.var (v (.state M.terminal))))
  refine hseq.of_eq fun ⟨s, p, q⟩ => ?_
  simp only [encodeISequent, encodeIAntMinus, headOf, Multiset.map_add, Multiset.map_replicate,
    Multiset.map_singleton, IFormulaMinus.toIFormula_bang, IFormulaMinus.toIFormula_var]
  congr 1
  simp only [← Multiset.coe_add, ← Multiset.coe_replicate, Multiset.coe_singleton, add_assoc]
  rfl

private theorem primrec_encodeSequent {N : ℕ} (M : TwoCounterMachine (Fin N)) :
    Primrec (encodeSequent M (natCounterVar N)) := by
  let v := natCounterVar N
  let headOf : Fin N → List (Formula ℕ) := fun s =>
    List.replicate (gIndicator M s) (.bang (thetaM M v).toFormula) ++ [.var (v (.state s))]
  have hhead : Primrec fun id : ID (Fin N) => headOf id.1 :=
    (Primrec.dom_finite headOf).comp Primrec.fst
  have ha : Primrec fun id : ID (Fin N) => List.replicate id.2.1 (Formula.var (v .a)) :=
    primrec_list_replicate.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.const (Formula.var (v .a)))
  have hb : Primrec fun id : ID (Fin N) => List.replicate id.2.2 (Formula.var (v .b)) :=
    primrec_list_replicate.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.const (Formula.var (v .b)))
  have hlist : Primrec fun id : ID (Fin N) =>
      headOf id.1 ++ (List.replicate id.2.1 (Formula.var (v .a)) ++
        List.replicate id.2.2 (Formula.var (v .b))) :=
    Primrec.list_append.comp hhead (Primrec.list_append.comp ha hb)
  have hseq := primrec_sequent_ofLists.comp hlist
    (Primrec.const ([Formula.var (v (.state M.terminal))] : List (Formula ℕ)))
  refine hseq.of_eq fun ⟨s, p, q⟩ => ?_
  simp only [encodeSequent, encodeAntMinus, headOf, Multiset.map_add, Multiset.map_replicate,
    Multiset.map_singleton, FormulaMinus.toFormula_bang, FormulaMinus.toFormula_var]
  congr 1
  simp only [← Multiset.coe_add, ← Multiset.coe_replicate, Multiset.coe_singleton, add_assoc]
  rfl

/-- **Theorem `\ref{UndCLLRR}`** (`main.tex:811-813`): the provability problem for
$\mathbf{CLLRR}$ is undecidable. -/
theorem theorem_undecidable_cllrr :
    ¬ ComputablePred (fun s : SequentMinus ℕ => CLLRRProvable s.ant s.suc) := by
  obtain ⟨N, M, hM⟩ := fact_undecidable_twoCounterMachine
  have hred : M.Accepts ≤₀ (fun s : SequentMinus ℕ => CLLRRProvable s.ant s.suc) :=
    ⟨encodeSequentMinus M (natCounterVar N), (primrec_encodeSequentMinus M).to_comp,
      fun id => (corollary_main M (natCounterVar N) id).symm⟩
  exact fun hcomp => hM (ComputablePred.computable_of_manyOneReducible hred hcomp)

/-- **Section 5 Theorem** (`main.tex:959-961`): the provability problem for $\mathbf{ILLRR}$
is undecidable. -/
theorem theorem_undecidable_illrr :
    ¬ ComputablePred (fun s : ISequentMinus ℕ => ILLRRProvable s.ant s.suc) := by
  obtain ⟨N, M, hM⟩ := fact_undecidable_twoCounterMachine
  have hred : M.Accepts ≤₀ (fun s : ISequentMinus ℕ => ILLRRProvable s.ant s.suc) :=
    ⟨encodeISequentMinus M (natCounterVar N), (primrec_encodeISequentMinus M).to_comp,
      fun id => (corollary_main_illrr M (natCounterVar N) id).symm⟩
  exact fun hcomp => hM (ComputablePred.computable_of_manyOneReducible hred hcomp)

/-- Undecidability of $\mathbf{CLL}$ (Lincoln et al. 1992; obtained unconditionally via the
two-counter machine simulation). -/
theorem theorem_undecidable_cll :
    ¬ ComputablePred (fun s : Sequent ℕ => CLLProvable s.ant s.suc) := by
  obtain ⟨N, M, hM⟩ := fact_undecidable_twoCounterMachine
  have hred : M.Accepts ≤₀ (fun s : Sequent ℕ => CLLProvable s.ant s.suc) :=
    ⟨encodeSequent M (natCounterVar N), (primrec_encodeSequent M).to_comp,
      fun id => (corollary_main_cll M (natCounterVar N) id).symm⟩
  exact fun hcomp => hM (ComputablePred.computable_of_manyOneReducible hred hcomp)

/-- Undecidability of $\mathbf{ILL}$ (obtained unconditionally via the two-counter machine
simulation). -/
theorem theorem_undecidable_ill :
    ¬ ComputablePred (fun s : ISequent ℕ => ILLProvable s.ant s.suc) := by
  obtain ⟨N, M, hM⟩ := fact_undecidable_twoCounterMachine
  have hred : M.Accepts ≤₀ (fun s : ISequent ℕ => ILLProvable s.ant s.suc) :=
    ⟨encodeISequent M (natCounterVar N), (primrec_encodeISequent M).to_comp,
      fun id => (corollary_main_ill M (natCounterVar N) id).symm⟩
  exact fun hcomp => hM (ComputablePred.computable_of_manyOneReducible hred hcomp)

/-- **Theorem `\ref{Main Theorem 1}`** (`main.tex:530-532`): the provability problem for
$\mathbf{CLLR}$ is undecidable, proved by reducing $\mathbf{CLL}$ to $\mathbf{CLLR}$ via
Corollary `\ref{cllr_iff_cll}` (`cll_manyOneReducible_cllr`). -/
theorem theorem_undecidable_cllr :
    ¬ ComputablePred (fun s : Sequent ℕ => CLLRProvable s.ant s.suc) :=
  fun hcomp =>
    theorem_undecidable_cll
      (ComputablePred.computable_of_manyOneReducible (cll_manyOneReducible_cllr (α := ℕ)) hcomp)

end Undecidability

end Papers.arxiv_2509_00644
