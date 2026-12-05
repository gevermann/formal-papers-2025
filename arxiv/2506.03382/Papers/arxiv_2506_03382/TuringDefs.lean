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

public import Cslib.Foundations.Relation.RelatesInSteps
public import Mathlib.Computability.TuringMachine.Tape
public import Mathlib.Data.Fintype.Card
public import PaperLib.Computability.Complexity.HonestBijection
public import Papers.arxiv_2506_03382.Defs

import Mathlib.Data.List.Basic

/-!
# `ForNo` Computable Functions, Semi-Infinite `PTIME` Turing Machines, and `FPTIME`

This module formalizes the Turing machine and `FPTIME` preliminaries, Definition 1
(`def:forno_computable_function`, `Riscrittura_completezza_PTIME.tex:8-28`), and the `Honest` and
`Two-way Bijection` definitions (`two-ways-bijection.tex:10-12`) of Matteo Palazzo and Luca Roversi
(`arXiv:2506.03382`).

## Main definitions

- `Papers.arxiv_2506_03382.Encoding`, `encodeWord`, `initInputState`, `Computes`,
  `ComputesZeroGarbage`, `ForNoComputable`, `ForNoComputableZeroGarbage`: Definition 1
  (`def:forno_computable_function`).
- `Papers.arxiv_2506_03382.TuringMachine`, `TMCfg`, `TuringMachine.Step`,
  `TuringMachine.YieldsIn`, `TuringMachine.IsPTime`, `TuringMachine.ComputesWithinPoly`,
  `InFPTIME`: semi-infinite single-tape polynomial-time Turing machines and `FPTIME`.
- `Papers.arxiv_2506_03382.IsHonest`, `IsTwoWayBijection`: polynomially honest word functions and
  two-way bijections (`two-ways-bijection.tex:10-12`).

## Main results

- `Papers.arxiv_2506_03382.ComputesZeroGarbage.eval_eq_initInputState`: under zero-garbage
  computation, the final store is uniquely `Function.update emptyStore outReg ⟪f x⟫`.
- `Papers.arxiv_2506_03382.InFPTIME.isPolyLengthBounded`: every `FPTIME` word function is
  polynomially length-bounded.
-/

public section

open Function Polynomial PaperLib.Computability

namespace Papers.arxiv_2506_03382

/-! ## 1. Definition 1 (`def:forno_computable_function`,
  `Riscrittura_completezza_PTIME.tex:21-28`) -/

/-- An *encoding* of a finite alphabet `Sym` (`Riscrittura_completezza_PTIME.tex:23`) is a
bijection $\llangle \cdot \rrangle : \mathrm{Sym} \simeq \{0, \dots, |\mathrm{Sym}| - 1\}$. -/
abbrev Encoding (Sym : Type*) [Fintype Sym] : Type _ :=
  Sym ≃ Fin (Fintype.card Sym)

/-- Word encoding $\llangle w \rrangle \in \mathcal{S}$ (`Riscrittura_completezza_PTIME.tex:23`),
defined by $\llangle \epsilon \rrangle = []$ and
$\llangle a \cdot x \rrangle = \llangle a \rrangle :: \llangle x \rrangle$. -/
@[expose]
def encodeWord {Sym : Type*} [Fintype Sym] (enc : Encoding Sym) (w : List Sym) : Stack :=
  w.map (fun a ↦ (enc a).val)

@[simp]
theorem encodeWord_nil {Sym : Type*} [Fintype Sym] (enc : Encoding Sym) :
    encodeWord enc [] = [] := by
  rfl

@[simp]
theorem encodeWord_cons {Sym : Type*} [Fintype Sym] (enc : Encoding Sym) (a : Sym)
    (x : List Sym) :
    encodeWord enc (a :: x) = (enc a).val :: encodeWord enc x := by
  rfl

@[simp]
theorem encodeWord_append {Sym : Type*} [Fintype Sym] (enc : Encoding Sym) (u v : List Sym) :
    encodeWord enc (u ++ v) = encodeWord enc u ++ encodeWord enc v := by
  exact List.map_append

@[simp]
theorem length_encodeWord {Sym : Type*} [Fintype Sym] (enc : Encoding Sym) (w : List Sym) :
    (encodeWord enc w).length = w.length := by
  exact List.length_map _

/-- Every encoding bit `(enc a).val` in `encodeWord enc w` is strictly less than `Fintype.card Sym`.
-/
theorem mem_encodeWord_lt {Sym : Type*} [Fintype Sym] (enc : Encoding Sym) {w : List Sym}
    {i : ℕ} (hi : i ∈ encodeWord enc w) :
    i < Fintype.card Sym := by
  simp only [encodeWord, List.mem_map] at hi
  rcases hi with ⟨a, _, rfl⟩
  exact (enc a).isLt

/-- Word encoding is injective because `enc` is a bijection. -/
theorem encodeWord_injective {Sym : Type*} [Fintype Sym] (enc : Encoding Sym) :
    Injective (encodeWord enc) :=
  List.map_injective_iff.mpr (Fin.val_injective.comp enc.injective)

/-- Initial sound state $(\varnothing[\mathrm{in} \to \llangle x \rrangle], 0)$ for input word `x`.
-/
@[expose]
def initInputState {Reg Sym : Type*} [DecidableEq Reg] [Fintype Sym]
    (enc : Encoding Sym) (inReg : Reg) (x : List Sym) : State Reg :=
  (Function.update emptyStore inReg (encodeWord enc x), 0)

@[simp]
theorem initInputState_fst {Reg Sym : Type*} [DecidableEq Reg] [Fintype Sym]
    (enc : Encoding Sym) (inReg : Reg) (x : List Sym) :
    (initInputState enc inReg x).1 = Function.update emptyStore inReg (encodeWord enc x) :=
  rfl

@[simp]
theorem initInputState_snd {Reg Sym : Type*} [DecidableEq Reg] [Fintype Sym]
    (enc : Encoding Sym) (inReg : Reg) (x : List Sym) :
    (initInputState enc inReg x).2 = 0 :=
  rfl

/-- **Definition 1 (`def:forno_computable_function`, part 1)**
(`Riscrittura_completezza_PTIME.tex:25-27`): a `ForNo` term `t` *computes*
$f : \mathrm{Sym}^* \to \mathrm{Sym}^*$ via registers `inReg`, `outReg` and encoding `enc` iff for
every $x \in \mathrm{Sym}^*$,
$\langle t, (\varnothing[\mathrm{in} \to \llangle x \rrangle], 0) \rangle \Downarrow (\phi, 0)$
(equivalently, `eval t (initInputState enc inReg x) = (φ, 0)` by `eval_iff`) with
$\phi(\mathrm{out}) = \llangle f(x) \rrangle$. -/
@[expose]
def Computes {Reg Sym : Type*} [DecidableEq Reg] [Fintype Sym]
    (t : RawTerm Reg) (inReg outReg : Reg) (enc : Encoding Sym)
    (f : List Sym → List Sym) : Prop :=
  ∀ x : List Sym, ∃ φ : Store Reg,
    eval t (initInputState enc inReg x) = (φ, 0) ∧ φ outReg = encodeWord enc (f x)

/-- **Definition 1 (`def:forno_computable_function`, part 2)**
(`Riscrittura_completezza_PTIME.tex:27-28`): a `ForNo` term `t` *computes $f$ with zero-garbage*
iff for every $x \in \mathrm{Sym}^*$,
$\langle t, (\varnothing[\mathrm{in} \to \llangle x \rrangle], 0) \rangle \Downarrow (\phi, 0)$
(equivalently, `eval t (initInputState enc inReg x) = (φ, 0)` by `eval_iff`) with
$\phi(\mathrm{out}) = \llangle f(x) \rrangle$ and $\phi(y) = []$ for every
$y \neq \mathrm{out}$. -/
@[expose]
def ComputesZeroGarbage {Reg Sym : Type*} [DecidableEq Reg] [Fintype Sym]
    (t : RawTerm Reg) (inReg outReg : Reg) (enc : Encoding Sym)
    (f : List Sym → List Sym) : Prop :=
  ∀ x : List Sym, ∃ φ : Store Reg,
    eval t (initInputState enc inReg x) = (φ, 0) ∧
      φ outReg = encodeWord enc (f x) ∧
      ∀ y : Reg, y ≠ outReg → φ y = []

/-- Big-step operational semantics characterization of `Computes` (Definition 1,
`Riscrittura_completezza_PTIME.tex:25-27`). -/
theorem computes_iff {Reg Sym : Type*} [DecidableEq Reg] [Fintype Sym]
    {t : RawTerm Reg} {inReg outReg : Reg} {enc : Encoding Sym}
    {f : List Sym → List Sym} :
    Computes t inReg outReg enc f ↔
      ∀ x : List Sym, ∃ φ : Store Reg,
        Eval t (initInputState enc inReg x) (φ, 0) ∧ φ outReg = encodeWord enc (f x) := by
  simp only [Computes, eval_iff]

/-- Big-step operational semantics characterization of `ComputesZeroGarbage` (Definition 1,
`Riscrittura_completezza_PTIME.tex:27-28`). -/
theorem computesZeroGarbage_iff {Reg Sym : Type*} [DecidableEq Reg] [Fintype Sym]
    {t : RawTerm Reg} {inReg outReg : Reg} {enc : Encoding Sym}
    {f : List Sym → List Sym} :
    ComputesZeroGarbage t inReg outReg enc f ↔
      ∀ x : List Sym, ∃ φ : Store Reg,
        Eval t (initInputState enc inReg x) (φ, 0) ∧
          φ outReg = encodeWord enc (f x) ∧
          ∀ y : Reg, y ≠ outReg → φ y = [] := by
  simp only [ComputesZeroGarbage, eval_iff]

/-- Zero-garbage computability implies ordinary `ForNo` computability. -/
theorem ComputesZeroGarbage.computes {Reg Sym : Type*} [DecidableEq Reg] [Fintype Sym]
    {t : RawTerm Reg} {inReg outReg : Reg} {enc : Encoding Sym} {f : List Sym → List Sym}
    (h : ComputesZeroGarbage t inReg outReg enc f) :
    Computes t inReg outReg enc f :=
  fun x ↦ let ⟨φ, heval, hout, _⟩ := h x; ⟨φ, heval, hout⟩

/-- Under `ComputesZeroGarbage`, the terminal state on input `x` is uniquely
`initInputState enc outReg (f x)`. -/
theorem ComputesZeroGarbage.eval_eq_initInputState {Reg Sym : Type*} [DecidableEq Reg]
    [Fintype Sym] {t : RawTerm Reg} {inReg outReg : Reg} {enc : Encoding Sym}
    {f : List Sym → List Sym} (h : ComputesZeroGarbage t inReg outReg enc f) (x : List Sym) :
    eval t (initInputState enc inReg x) = initInputState enc outReg (f x) := by
  rcases h x with ⟨φ, heval, hout, hgarb⟩
  rw [heval]
  ext y
  · by_cases hy : y = outReg
    · subst hy
      simp [initInputState, hout]
    · simp [initInputState, Function.update_of_ne hy, hgarb y hy]
  · rfl

/-- Existential computability of $f : \mathrm{Sym}^* \to \mathrm{Sym}^*$ in `ForNo` over the
countable register set $\mathcal{R} = \mathbb{N}$. -/
@[expose]
def ForNoComputable {Sym : Type*} [Fintype Sym] (f : List Sym → List Sym) : Prop :=
  ∃ (t : RawTerm ℕ) (inReg outReg : ℕ) (enc : Encoding Sym),
    t.IsForNo ∧ Computes t inReg outReg enc f

/-- Existential zero-garbage computability of $f : \mathrm{Sym}^* \to \mathrm{Sym}^*$ in `ForNo`
over the countable register set $\mathcal{R} = \mathbb{N}$. -/
@[expose]
def ForNoComputableZeroGarbage {Sym : Type*} [Fintype Sym] (f : List Sym → List Sym) : Prop :=
  ∃ (t : RawTerm ℕ) (inReg outReg : ℕ) (enc : Encoding Sym),
    t.IsForNo ∧ ComputesZeroGarbage t inReg outReg enc f

/-- Class-level zero-garbage computability implies class-level `ForNo` computability. -/
theorem ForNoComputableZeroGarbage.forNoComputable {Sym : Type*} [Fintype Sym]
    {f : List Sym → List Sym} (h : ForNoComputableZeroGarbage f) :
    ForNoComputable f := by
  rcases h with ⟨t, inReg, outReg, enc, ht, hcomp⟩
  exact ⟨t, inReg, outReg, enc, ht, hcomp.computes⟩

/-- Characterization of `ForNoComputable`. -/
theorem forNoComputable_iff {Sym : Type*} [Fintype Sym] {f : List Sym → List Sym} :
    ForNoComputable f ↔
      ∃ (t : RawTerm ℕ) (inReg outReg : ℕ) (enc : Encoding Sym),
        t.IsForNo ∧ Computes t inReg outReg enc f :=
  Iff.rfl

/-- Characterization of `ForNoComputableZeroGarbage`. -/
theorem forNoComputableZeroGarbage_iff {Sym : Type*} [Fintype Sym] {f : List Sym → List Sym} :
    ForNoComputableZeroGarbage f ↔
      ∃ (t : RawTerm ℕ) (inReg outReg : ℕ) (enc : Encoding Sym),
        t.IsForNo ∧ ComputesZeroGarbage t inReg outReg enc f :=
  Iff.rfl

/-! ## 2. Semi-Infinite Single-Tape Turing Machines & `FPTIME`
(`Riscrittura_completezza_PTIME.tex:8-20`) -/

/-- Strip trailing occurrences of `blank` from the right end of a tape word
(`Riscrittura_completezza_PTIME.tex:15`). -/
@[expose]
def trimBlank {Γ : Type*} [DecidableEq Γ] (blank : Γ) (l : List Γ) : List Γ :=
  (l.reverse.dropWhile (· == blank)).reverse

@[simp]
theorem trimBlank_nil {Γ : Type*} [DecidableEq Γ] (blank : Γ) :
    trimBlank blank ([] : List Γ) = [] := by
  rfl

/-- `trimBlank` never ends with `blank`. -/
theorem trimBlank_getLast?_ne_blank {Γ : Type*} [DecidableEq Γ] (blank : Γ) (l : List Γ) :
    (trimBlank blank l).getLast? ≠ some blank := by
  unfold trimBlank
  rw [List.getLast?_reverse]
  generalize l.reverse = r
  induction r with
  | nil => simp
  | cons a tl ih =>
    simp only [List.dropWhile_cons]
    split_ifs with h
    · exact ih
    · simp only [List.head?_cons, ne_eq, Option.some.injEq]
      intro heq
      subst heq
      simp at h

/-- Words not ending with `blank` are fixed by `trimBlank`. -/
theorem trimBlank_eq_self_of_getLast?_ne {Γ : Type*} [DecidableEq Γ] {blank : Γ} {l : List Γ}
    (h : l.getLast? ≠ some blank) :
    trimBlank blank l = l := by
  unfold trimBlank
  rw [List.getLast?_eq_head?_reverse] at h
  cases hr : l.reverse with
  | nil =>
    have hl : l = [] := List.reverse_eq_nil_iff.mp hr
    subst hl; rfl
  | cons a tl =>
    rw [hr] at h
    have hne : (a == blank) = false := by
      rw [beq_eq_false_iff_ne]
      intro hab
      exact h (by simp [hab])
    have hdrop : (a :: tl).dropWhile (· == blank) = a :: tl := by
      simp [hne]
    rw [hdrop, ← hr, List.reverse_reverse]

/-- Every list decomposes as `trimBlank blank l` followed by `k` trailing blanks. -/
theorem exists_append_replicate_trimBlank {Γ : Type*} [DecidableEq Γ] (blank : Γ) (l : List Γ) :
    ∃ k : ℕ, l = trimBlank blank l ++ List.replicate k blank := by
  unfold trimBlank
  suffices ∀ r : List Γ, ∃ k : ℕ, r = List.replicate k blank ++ r.dropWhile (· == blank) by
    rcases this l.reverse with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hrev := congrArg List.reverse hk
    simpa [List.reverse_append] using hrev
  intro r
  induction r with
  | nil => exact ⟨0, rfl⟩
  | cons a tl ih =>
    by_cases h : (a == blank) = true
    · have hab : a = blank := beq_iff_eq.mp h
      subst hab
      rcases ih with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte, List.replicate_succ,
        List.cons_append]
      exact congrArg (a :: ·) hk
    · refine ⟨0, ?_⟩
      simp [h]

/-- `trimBlank` does not increase list length. -/
theorem length_trimBlank_le {Γ : Type*} [DecidableEq Γ] (blank : Γ) (l : List Γ) :
    (trimBlank blank l).length ≤ l.length := by
  rcases exists_append_replicate_trimBlank blank l with ⟨k, hk⟩
  have hlen := congrArg List.length hk
  rw [List.length_append] at hlen
  omega

/-- Prepending a non-blank element `h ≠ blank` commutes with `trimBlank blank`. -/
theorem trimBlank_cons_of_ne {Γ : Type*} [DecidableEq Γ] {blank h : Γ} (hne : h ≠ blank)
    (l : List Γ) :
    trimBlank blank (h :: l) = h :: trimBlank blank l := by
  unfold trimBlank
  have hne' : (h == blank) = false := beq_eq_false_iff_ne.mpr hne
  have hdrop : ∀ r : List Γ,
      (r ++ [h]).dropWhile (· == blank) = r.dropWhile (· == blank) ++ [h] := by
    intro r
    induction r with
    | nil => simp [hne']
    | cons a tl ih =>
      simp only [List.cons_append, List.dropWhile_cons]
      split_ifs
      · exact ih
      · rfl
  rw [List.reverse_cons, hdrop l.reverse, List.reverse_append, List.reverse_singleton,
    List.singleton_append]

/-- Lists containing no `blank` elements are fixed by `trimBlank blank`. -/
theorem trimBlank_eq_self_of_forall_ne {Γ : Type*} [DecidableEq Γ] {blank : Γ} {l : List Γ}
    (h : ∀ x ∈ l, x ≠ blank) :
    trimBlank blank l = l := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    rw [trimBlank_cons_of_ne (h a (.head _)), ih (fun x hx ↦ h x (.tail _ hx))]

/-- Appending trailing `blank` symbols does not change `trimBlank blank`. -/
@[simp]
theorem trimBlank_append_replicate {Γ : Type*} [DecidableEq Γ] (blank : Γ) (l : List Γ) (k : ℕ) :
    trimBlank blank (l ++ List.replicate k blank) = trimBlank blank l := by
  unfold trimBlank
  rw [List.reverse_append, List.reverse_replicate]
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, List.dropWhile_cons, beq_self_eq_true,
      ↓reduceIte]
    exact ih

@[simp]
theorem trimBlank_replicate {Γ : Type*} [DecidableEq Γ] (blank : Γ) (k : ℕ) :
    trimBlank blank (List.replicate k blank) = [] := by
  simpa using trimBlank_append_replicate blank [] k

@[simp]
theorem trimBlank_idem {Γ : Type*} [DecidableEq Γ] (blank : Γ) (l : List Γ) :
    trimBlank blank (trimBlank blank l) = trimBlank blank l :=
  trimBlank_eq_self_of_getLast?_ne (trimBlank_getLast?_ne_blank blank l)

/-- A deterministic single-tape semi-infinite Turing machine over input/output alphabet `Sym`
(`Riscrittura_completezza_PTIME.tex:8-13`). -/
structure TuringMachine (Sym : Type*) where
  /-- Finite state set $Q$. -/
  Q : Type
  /-- Finiteness of $Q$. -/
  [qFintype : Fintype Q]
  /-- Decidable equality on $Q$. -/
  [qDecEq : DecidableEq Q]
  /-- Initial state $q_0 \in Q$. -/
  q0 : Q
  /-- Halting state $q_{\mathrm{HALT}} \in Q$. -/
  qHalt : Q
  /-- Finite tape alphabet $\Gamma$. -/
  Γ : Type
  /-- Finiteness of $\Gamma$. -/
  [gFintype : Fintype Γ]
  /-- Decidable equality on $\Gamma$. -/
  [gDecEq : DecidableEq Γ]
  /-- Blank tape symbol $\textvisiblespace \in \Gamma$. -/
  blank : Γ
  /-- Inclusion $\mathrm{Sym} \hookrightarrow \Gamma$ of the input/output alphabet into $\Gamma$. -/
  embedSigma : Sym ↪ Γ
  /-- Requirement $\textvisiblespace \notin \mathrm{Sym}$
  (`Riscrittura_completezza_PTIME.tex:10`). -/
  embedSigma_ne_blank : ∀ a : Sym, embedSigma a ≠ blank
  /-- Transition function $\delta : (Q \setminus \{q_{\mathrm{HALT}}\}) \times \Gamma \to Q \times
  \Gamma \times \{L, R\}$. -/
  δ : { q : Q // q ≠ qHalt } → Γ → Q × Γ × Turing.Dir

attribute [local instance] TuringMachine.qFintype TuringMachine.qDecEq
attribute [local instance] TuringMachine.gFintype TuringMachine.gDecEq

namespace TuringMachine

variable {Sym : Type*} (M : TuringMachine Sym)

/-- Strict alphabet size inequality $|\mathrm{Sym}| < |\Gamma|$
(`Riscrittura_completezza_PTIME.tex:47`), since `Sym` embeds into `Γ` and omits `blank`. -/
theorem card_sigma_lt_card_gamma [Fintype Sym] : Fintype.card Sym < Fintype.card M.Γ := by
  classical
  have hle : Fintype.card (Option Sym) ≤ Fintype.card M.Γ := by
    refine Fintype.card_le_of_injective
      (fun o : Option Sym ↦ match o with | none => M.blank | some a => M.embedSigma a) ?_
    intro o₁ o₂ h
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some a => exact False.elim (M.embedSigma_ne_blank a h.symm)
    | some a =>
      cases o₂ with
      | none => exact False.elim (M.embedSigma_ne_blank a h)
      | some b => exact congrArg some (M.embedSigma.injective h)
  simpa using hle

/-- An embedded input/output word over `Sym` never ends with `M.blank`. -/
theorem map_embedSigma_getLast?_ne_blank (w : List Sym) :
    (w.map M.embedSigma).getLast? ≠ some M.blank := by
  induction w with
  | nil => simp
  | cons a tl ih =>
    cases tl with
    | nil => simp [M.embedSigma_ne_blank a]
    | cons _ _ => simpa using ih

end TuringMachine

/-- A configuration $c = (u, q, v)$ of a Turing machine `M`
(`Riscrittura_completezza_PTIME.tex:14-16`), where `u` stores the tape cells to the left of the
head (nearest cell at `u.head?`), `q` is the current state, and `v` stores the meaningful tape
from the head rightwards, never terminating with `M.blank`. -/
@[ext]
structure TMCfg {Sym : Type*} (M : TuringMachine Sym) where
  /-- Left tape portion (head-adjacent cell first). -/
  u : List M.Γ
  /-- Current control state. -/
  q : M.Q
  /-- Meaningful right tape portion starting at the head cell, excluding trailing blanks. -/
  v : List M.Γ
  /-- Invariant that `v` never terminates with `M.blank` (`Riscrittura_completezza_PTIME.tex:15`).
  -/
  no_trailing_blank : v.getLast? ≠ some M.blank

namespace TMCfg

variable {Sym : Type*} {M : TuringMachine Sym}

/-- A configuration is *halting* iff its control state is `M.qHalt`. -/
@[expose]
def IsHalting (c : TMCfg M) : Prop :=
  c.q = M.qHalt

/-- Characterization of halting configurations via `c.q = M.qHalt`. -/
theorem isHalting_iff (c : TMCfg M) : c.IsHalting ↔ c.q = M.qHalt :=
  Iff.rfl

/-- The character currently scanned under the head (`c.v.head?`, defaulting to `M.blank` when `c.v`
is empty). -/
@[expose]
def scanned (c : TMCfg M) : M.Γ :=
  c.v.headD M.blank

/-- When `c.v = []`, the scanned character is `M.blank`. -/
theorem scanned_of_v_nil {c : TMCfg M} (hv : c.v = []) : c.scanned = M.blank := by
  simp [scanned, hv]

/-- When `c.v = a :: tl`, the scanned character is `a`. -/
theorem scanned_of_v_cons {c : TMCfg M} {a : M.Γ} {tl : List M.Γ} (hv : c.v = a :: tl) :
    c.scanned = a := by
  simp [scanned, hv]

/-- Total active tape span `c.u.length + c.v.length`. -/
@[expose]
def span (c : TMCfg M) : ℕ :=
  c.u.length + c.v.length

/-- Taking `tail` of `c.v` preserves the non-trailing-blank invariant. -/
theorem tail_getLast?_ne_blank (c : TMCfg M) : c.v.tail.getLast? ≠ some M.blank := by
  rcases c with ⟨u, q, _ | ⟨a, tl⟩, hnb⟩
  · simp
  · cases tl with
    | nil => simp
    | cons _ _ => simpa using hnb

end TMCfg

namespace TuringMachine

variable {Sym : Type*} (M : TuringMachine Sym)

/-- Starting configuration $c_w = (\epsilon, q_0, w)$ on input $w \in \mathrm{Sym}^*$
(`Riscrittura_completezza_PTIME.tex:19, 118`). -/
@[expose]
def startCfg (w : List Sym) : TMCfg M where
  u := []
  q := M.q0
  v := w.map M.embedSigma
  no_trailing_blank := M.map_embedSigma_getLast?_ne_blank w

@[simp]
theorem startCfg_u (w : List Sym) : (M.startCfg w).u = [] :=
  rfl

@[simp]
theorem startCfg_q (w : List Sym) : (M.startCfg w).q = M.q0 :=
  rfl

@[simp]
theorem startCfg_v (w : List Sym) : (M.startCfg w).v = w.map M.embedSigma :=
  rfl

/-- Clean halting configuration $(\epsilon, q_{\mathrm{HALT}}, y)$ with head at the leftmost cell
and only $y \in \mathrm{Sym}^*$ on the tape (`Riscrittura_completezza_PTIME.tex:19`). -/
@[expose]
def haltOutputCfg (y : List Sym) : TMCfg M where
  u := []
  q := M.qHalt
  v := y.map M.embedSigma
  no_trailing_blank := M.map_embedSigma_getLast?_ne_blank y

@[simp]
theorem haltOutputCfg_u (y : List Sym) : (M.haltOutputCfg y).u = [] :=
  rfl

@[simp]
theorem haltOutputCfg_q (y : List Sym) : (M.haltOutputCfg y).q = M.qHalt :=
  rfl

@[simp]
theorem haltOutputCfg_v (y : List Sym) : (M.haltOutputCfg y).v = y.map M.embedSigma :=
  rfl

/-- Partial single-step transition of `M` (`none` when already in `M.qHalt`, clamping leftward
moves at the left boundary `u = []` of the semi-infinite tape). -/
@[expose]
def stepOpt (c : TMCfg M) : Option (TMCfg M) :=
  if hq : c.q = M.qHalt then
    none
  else
    let res := M.δ ⟨c.q, hq⟩ c.scanned
    let q' := res.1
    let a' := res.2.1
    let d := res.2.2
    match d with
    | .right =>
        some
          { u := a' :: c.u
            q := q'
            v := c.v.tail
            no_trailing_blank := c.tail_getLast?_ne_blank }
    | .left =>
        match c.u with
        | [] =>
            some
              { u := []
                q := q'
                v := trimBlank M.blank (a' :: c.v.tail)
                no_trailing_blank := trimBlank_getLast?_ne_blank M.blank _ }
        | b :: u' =>
            some
              { u := u'
                q := q'
                v := trimBlank M.blank (b :: a' :: c.v.tail)
                no_trailing_blank := trimBlank_getLast?_ne_blank M.blank _ }

/-- Single-step transition relation $c \rightsquigarrow c'$
(`Riscrittura_completezza_PTIME.tex:16`). -/
@[expose]
def Step (c c' : TMCfg M) : Prop :=
  M.stepOpt c = some c'

/-- A halting configuration has no outgoing single-step transition. -/
theorem Step.not_isHalting {c c' : TMCfg M} (h : M.Step c c') : ¬ c.IsHalting := by
  intro hhalt
  rw [TMCfg.IsHalting] at hhalt
  simp [Step, stepOpt, hhalt] at h

/-- Single-step transitions of `M` are deterministic. -/
theorem Step.deterministic {c c₁ c₂ : TMCfg M} (h₁ : M.Step c c₁) (h₂ : M.Step c c₂) :
    c₁ = c₂ :=
  Option.some.inj (h₁.symm.trans h₂)

/-- Case analysis on a single step `M.Step c c'` according to the transition direction and left
tape `c.u`. -/
theorem Step.cases_dir {c c' : TMCfg M} (h : M.Step c c') (hq : c.q ≠ M.qHalt) :
    let res := M.δ ⟨c.q, hq⟩ c.scanned
    (res.2.2 = .right ∧
      c' = { u := res.2.1 :: c.u
             q := res.1
             v := c.v.tail
             no_trailing_blank := c.tail_getLast?_ne_blank }) ∨
    (res.2.2 = .left ∧ c.u = [] ∧
      c' = { u := []
             q := res.1
             v := trimBlank M.blank (res.2.1 :: c.v.tail)
             no_trailing_blank := trimBlank_getLast?_ne_blank M.blank _ }) ∨
    (∃ b u', res.2.2 = .left ∧ c.u = b :: u' ∧
      c' = { u := u'
             q := res.1
             v := trimBlank M.blank (b :: res.2.1 :: c.v.tail)
             no_trailing_blank := trimBlank_getLast?_ne_blank M.blank _ }) := by
  simp only [Step, stepOpt, hq, ↓reduceDIte] at h
  cases hd : (M.δ ⟨c.q, hq⟩ c.scanned).2.2 with
  | right =>
    rw [hd] at h
    exact .inl ⟨hd, (Option.some.inj h).symm⟩
  | left =>
    rw [hd] at h
    cases hu : c.u with
    | nil =>
      rw [hu] at h
      exact .inr (.inl ⟨hd, rfl, (Option.some.inj h).symm⟩)
    | cons b u' =>
      rw [hu] at h
      exact .inr (.inr ⟨b, u', hd, rfl, (Option.some.inj h).symm⟩)

/-- Each step increases the active tape span by at most `1`. -/
theorem Step.span_le {c c' : TMCfg M} (h : M.Step c c') : c'.span ≤ c.span + 1 := by
  by_cases hq : c.q = M.qHalt
  · simp [Step, stepOpt, hq] at h
  · simp only [Step, stepOpt, hq, ↓reduceDIte] at h
    cases hd : (M.δ ⟨c.q, hq⟩ c.scanned).2.2 with
    | right =>
      rw [hd] at h
      injection h with h'
      subst h'
      simp only [TMCfg.span, List.length_cons, List.length_tail]
      omega
    | left =>
      rw [hd] at h
      cases hu : c.u with
      | nil =>
        rw [hu] at h
        injection h with h'
        subst h'
        have hlen := length_trimBlank_le M.blank ((M.δ ⟨c.q, hq⟩ c.scanned).2.1 :: c.v.tail)
        simp only [TMCfg.span, hu, List.length_nil, zero_add, List.length_cons,
          List.length_tail] at hlen ⊢
        omega
      | cons b u' =>
        rw [hu] at h
        injection h with h'
        subst h'
        have hlen := length_trimBlank_le M.blank
          (b :: (M.δ ⟨c.q, hq⟩ c.scanned).2.1 :: c.v.tail)
        simp only [TMCfg.span, hu, List.length_cons, List.length_tail] at hlen ⊢
        omega

/-- Multi-step transition relation $c \yield{n} c'$ (`Riscrittura_completezza_PTIME.tex:16`). -/
@[expose]
def YieldsIn (n : ℕ) (c c' : TMCfg M) : Prop :=
  Relation.RelatesInSteps M.Step c c' n

/-- Over `n` steps, the active tape span grows by at most `n`. -/
theorem YieldsIn.span_le {n : ℕ} {c c' : TMCfg M} (h : M.YieldsIn n c c') :
    c'.span ≤ c.span + n := by
  induction h with
  | refl => omega
  | tail _ _ _ _ hstep ih =>
    have hs := hstep.span_le
    omega

/-- Construct a rightward `Step` of `M`. -/
theorem Step.mk_right {c : TMCfg M} (hq : c.q ≠ M.qHalt) {q' : M.Q} {a' : M.Γ}
    (hδ : M.δ ⟨c.q, hq⟩ c.scanned = (q', a', .right)) :
    M.Step c
      { u := a' :: c.u
        q := q'
        v := c.v.tail
        no_trailing_blank := c.tail_getLast?_ne_blank } := by
  simp [Step, stepOpt, hq, hδ]

/-- Construct a clamped leftward `Step` of `M` when `c.u = []`. -/
theorem Step.mk_left_nil {c : TMCfg M} (hq : c.q ≠ M.qHalt) (hu : c.u = []) {q' : M.Q} {a' : M.Γ}
    (hδ : M.δ ⟨c.q, hq⟩ c.scanned = (q', a', .left)) :
    M.Step c
      { u := []
        q := q'
        v := trimBlank M.blank (a' :: c.v.tail)
        no_trailing_blank := trimBlank_getLast?_ne_blank M.blank _ } := by
  simp [Step, stepOpt, hq, hu, hδ]

/-- Construct a leftward `Step` of `M` when `c.u = b :: u'`. -/
theorem Step.mk_left_cons {c : TMCfg M} (hq : c.q ≠ M.qHalt) {b : M.Γ} {u' : List M.Γ}
    (hu : c.u = b :: u') {q' : M.Q} {a' : M.Γ}
    (hδ : M.δ ⟨c.q, hq⟩ c.scanned = (q', a', .left)) :
    M.Step c
      { u := u'
        q := q'
        v := trimBlank M.blank (b :: a' :: c.v.tail)
        no_trailing_blank := trimBlank_getLast?_ne_blank M.blank _ } := by
  simp [Step, stepOpt, hq, hu, hδ]

/-- Zero-step `YieldsIn`. -/
theorem YieldsIn.refl (c : TMCfg M) : M.YieldsIn 0 c c :=
  Relation.RelatesInSteps.refl c

/-- Single-step `YieldsIn`. -/
theorem YieldsIn.single {c c' : TMCfg M} (h : M.Step c c') : M.YieldsIn 1 c c' :=
  Relation.RelatesInSteps.single h

/-- Prepend a single `Step` to a `YieldsIn` derivation. -/
theorem YieldsIn.head {n : ℕ} {c₁ c₂ c₃ : TMCfg M} (h₁ : M.Step c₁ c₂)
    (h₂ : M.YieldsIn n c₂ c₃) : M.YieldsIn (1 + n) c₁ c₃ :=
  Relation.RelatesInSteps.trans (Relation.RelatesInSteps.single h₁) h₂

/-- Transitivity of `YieldsIn`. -/
theorem YieldsIn.trans {m n : ℕ} {c₁ c₂ c₃ : TMCfg M} (h₁ : M.YieldsIn m c₁ c₂)
    (h₂ : M.YieldsIn n c₂ c₃) : M.YieldsIn (m + n) c₁ c₃ :=
  Relation.RelatesInSteps.trans h₁ h₂

/-- `M` is a *polynomial-time Turing machine* (`PTIME TM`) characterized by polynomial `p`
(`Riscrittura_completezza_PTIME.tex:18`) iff for every input $w \in \mathrm{Sym}^*$, `M` enters a
halting configuration within at most `p.eval w.length` steps. -/
@[expose]
def IsPTime (p : Polynomial ℕ) : Prop :=
  ∀ w : List Sym, ∃ t ≤ p.eval w.length, ∃ cHalt : TMCfg M,
    cHalt.IsHalting ∧ M.YieldsIn t (M.startCfg w) cHalt

/-- `M` computes $f : \mathrm{Sym}^* \to \mathrm{Sym}^*$ within polynomial `p`
(`Riscrittura_completezza_PTIME.tex:18-20`) iff on every input `w`, `M` halts within at most
`p.eval w.length` steps at $(\epsilon, q_{\mathrm{HALT}}, f(w))$. -/
@[expose]
def ComputesWithinPoly (p : Polynomial ℕ) (f : List Sym → List Sym) : Prop :=
  ∀ w : List Sym, ∃ t ≤ p.eval w.length, M.YieldsIn t (M.startCfg w) (M.haltOutputCfg (f w))

/-- Every machine computing `f` within polynomial `p` is a `PTIME TM` characterized by `p`. -/
theorem ComputesWithinPoly.isPTime {p : Polynomial ℕ} {f : List Sym → List Sym}
    (h : M.ComputesWithinPoly p f) : M.IsPTime p :=
  fun w ↦ let ⟨t, htle, hy⟩ := h w; ⟨t, htle, M.haltOutputCfg (f w), rfl, hy⟩

end TuringMachine

/-- Membership of a total word function $f : \mathrm{Sym}^* \to \mathrm{Sym}^*$ in
$\mathsf{FPTIME}$ (`Riscrittura_completezza_PTIME.tex:18-20`). -/
@[expose]
def InFPTIME {Sym : Type*} (f : List Sym → List Sym) : Prop :=
  ∃ (M : TuringMachine Sym) (p : Polynomial ℕ), M.ComputesWithinPoly p f

/-- Characterization of `InFPTIME`. -/
theorem inFPTIME_iff {Sym : Type*} {f : List Sym → List Sym} :
    InFPTIME f ↔ ∃ (M : TuringMachine Sym) (p : Polynomial ℕ), M.ComputesWithinPoly p f :=
  Iff.rfl

/-- Every function in `InFPTIME` is polynomially length-bounded (`two-ways-bijection.tex:23-24`).
-/
theorem InFPTIME.isPolyLengthBounded {Sym : Type*} {f : List Sym → List Sym} (hf : InFPTIME f) :
    IsPolyLengthBounded f := by
  rw [isPolyLengthBounded_iff]
  rcases hf with ⟨M, p, hcomp⟩
  refine ⟨X + p, fun w ↦ ?_⟩
  rcases hcomp w with ⟨t, htle, hy⟩
  have hspan := hy.span_le
  simp only [TuringMachine.haltOutputCfg, TuringMachine.startCfg, TMCfg.span, List.length_nil,
    zero_add, List.length_map, eval_add, eval_X] at hspan ⊢
  omega

/-- A word function $f : \mathrm{Sym}^* \to \mathrm{Sym}^*$ is *Honest*
(`two-ways-bijection.tex:10-11`) iff $|x| \le q(|f(x)|)$ for some polynomial $q \in \mathbb{N}[X]$.
-/
abbrev IsHonest {Sym : Type*} (f : List Sym → List Sym) : Prop :=
  IsPolynomiallyHonest f

/-- A word function $f : \mathrm{Sym}^* \to \mathrm{Sym}^*$ is a *Two-way Bijection*
(`two-ways-bijection.tex:12`) iff $f$ is a bijection and both $f$ and $f^{-1}$ are `Honest` and in
`FPTIME`. -/
@[expose]
def IsTwoWayBijection {Sym : Type*} (f : List Sym → List Sym) : Prop :=
  IsTwoWayBijectionWrt InFPTIME f

/-- Characterization of `IsTwoWayBijection`. -/
theorem isTwoWayBijection_iff {Sym : Type*} {f : List Sym → List Sym} :
    IsTwoWayBijection f ↔ IsTwoWayBijectionWrt InFPTIME f :=
  Iff.rfl

end Papers.arxiv_2506_03382
