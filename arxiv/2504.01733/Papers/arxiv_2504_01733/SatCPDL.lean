module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liang, Yì N. Wáng, "Epistemic
   Skills: Reasoning about Knowledge and Oblivion", arXiv:2504.01733,
   https://arxiv.org/abs/2504.01733, DOI: https://doi.org/10.46298/lmcs-22(2:21)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01733.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith

/-!
# Combinatory Propositional Dynamic Logic (`CPDL`) Semantics & Type-Elimination Decision Procedure

This module formalizes Combinatory Propositional Dynamic Logic (`CPDL`) from Section 4.2 of
Liang and Wáng (`arXiv:2504.01733`, `main.tex:1900-1924`):
* `CPDLFormula` and `CPDLProgram` (with atomic programs `a`, sequential composition `π₁; π₂`,
  nondeterministic choice `π₁ ∪ π₂`, Kleene star `π*`, test `φ?`, and universal program `ν`);
* `CPDLModel`, `CPDLModels`, `CPDLRel`, and the satisfiability problem `CPDLSat`;
* Prefix-order binary encoding `encCPDL : CPDLFormula ↪ List Bool`;
* Fischer–Ladner closure `cpdlFL` (computed via bounded fixed-point iteration `cpdlFLTokens`) and
  a Pratt-style type-elimination decision procedure `cpdlSatDecide (φ, 2 ^ |φ|)` using Warshall
  transitive closure, together with its soundness and completeness (`cpdlSatDecide_iff`).

Polynomial-time computability of `cpdlSatDecide` in `(φ, 2 ^ |φ|)` (with the second argument in
unary) and the unconditional membership theorem `cpdlSat_mem_EXP : CPDLSat ∈ EXP encCPDL` are
established in `SatCPDLPoly.lean`.
-/

public section

namespace Papers.arxiv_2504_01733

open Turing.MultiTapeTM

/-! ### CPDL syntax and semantics (`main.tex:1904-1923`) -/

mutual
  /-- Formulas of Combinatory Propositional Dynamic Logic (`CPDL`). -/
  inductive CPDLFormula : Type where
    | atom : ℕ → CPDLFormula
    | neg : CPDLFormula → CPDLFormula
    | imp : CPDLFormula → CPDLFormula → CPDLFormula
    | box : CPDLProgram → CPDLFormula → CPDLFormula
    deriving DecidableEq, Repr, Inhabited

  /-- Programs of `CPDL` (including the universal program `ν`). -/
  inductive CPDLProgram : Type where
    | act : ℕ → CPDLProgram
    | seq : CPDLProgram → CPDLProgram → CPDLProgram
    | cup : CPDLProgram → CPDLProgram → CPDLProgram
    | star : CPDLProgram → CPDLProgram
    | test : CPDLFormula → CPDLProgram
    | univ : CPDLProgram
    deriving DecidableEq, Repr, Inhabited
end

/-- A `CPDL` Kripke model `N = (W, R, V)` (`main.tex:1911-1918`). -/
structure CPDLModel (W : Type) where
  /-- Binary accessibility relation for each atomic program `a : ℕ`. -/
  R : ℕ → Set (W × W)
  /-- Propositional valuation assigning each atom its set of true worlds. -/
  V : ℕ → Set W

mutual
  /-- Satisfaction `N, w ⊨_CPDL φ` (`main.tex:1920-1923`). -/
  @[expose] def CPDLModels {W : Type} (N : CPDLModel W) (w : W) : CPDLFormula → Prop
    | .atom p => w ∈ N.V p
    | .neg φ => ¬ CPDLModels N w φ
    | .imp φ ψ => CPDLModels N w φ → CPDLModels N w ψ
    | .box π φ => ∀ u, CPDLRel N π w u → CPDLModels N u φ

  /-- Program accessibility relation `R(π)` (`main.tex:1912-1918`). -/
  @[expose] def CPDLRel {W : Type} (N : CPDLModel W) : CPDLProgram → W → W → Prop
    | .act a, w, u => (w, u) ∈ N.R a
    | .seq π₁ π₂, w, u => ∃ v, CPDLRel N π₁ w v ∧ CPDLRel N π₂ v u
    | .cup π₁ π₂, w, u => CPDLRel N π₁ w u ∨ CPDLRel N π₂ w u
    | .star π, w, u => Relation.ReflTransGen (CPDLRel N π) w u
    | .test φ, w, u => w = u ∧ CPDLModels N w φ
    | .univ, _, _ => True
end

/-- The satisfiability problem for `CPDL`. -/
@[expose] def CPDLSat : Set CPDLFormula :=
  {φ | ∃ (W : Type) (N : CPDLModel W) (w : W), CPDLModels N w φ}

/-! ### Prefix-order serialization and binary encoding `encCPDL` -/

/-- Node kinds for prefix-order serialization of `CPDLFormula` and `CPDLProgram`. -/
inductive CPDLKind where
  | atom
  | neg
  | imp
  | box
  | act
  | seq
  | cup
  | star
  | test
  | univ
  deriving DecidableEq, Repr, Inhabited

/-- Injectively map `CPDLKind` to `ℕ`. -/
@[expose] def CPDLKind.toNat : CPDLKind → ℕ
  | .atom => 0
  | .neg => 1
  | .imp => 2
  | .box => 3
  | .act => 4
  | .seq => 5
  | .cup => 6
  | .star => 7
  | .test => 8
  | .univ => 9

theorem CPDLKind.toNat_injective : Function.Injective CPDLKind.toNat := by
  intro a b h; cases a <;> cases b <;> simp_all [CPDLKind.toNat]

instance : Fintype CPDLKind :=
  ⟨{.atom, .neg, .imp, .box, .act, .seq, .cup, .star, .test, .univ},
    fun k => by cases k <;> simp⟩

/-- Whether a `CPDLKind` starts a program (as opposed to a formula). -/
@[expose] def CPDLKind.isProg : CPDLKind → Bool
  | .act | .seq | .cup | .star | .test | .univ => true
  | .atom | .neg | .imp | .box => false

/-- A single token in a serialized `CPDL` formula or program. -/
abbrev CPDLToken := CPDLKind × ℕ

mutual
  /-- Prefix-order token list of a `CPDLFormula`. -/
  @[expose] def CPDLFormula.tokens : CPDLFormula → List CPDLToken
    | .atom p => [(.atom, p)]
    | .neg φ => (.neg, 0) :: φ.tokens
    | .imp φ ψ => (.imp, 0) :: (φ.tokens ++ ψ.tokens)
    | .box π φ => (.box, 0) :: (π.tokens ++ φ.tokens)

  /-- Prefix-order token list of a `CPDLProgram`. -/
  @[expose] def CPDLProgram.tokens : CPDLProgram → List CPDLToken
    | .act a => [(.act, a)]
    | .seq π₁ π₂ => (.seq, 0) :: (π₁.tokens ++ π₂.tokens)
    | .cup π₁ π₂ => (.cup, 0) :: (π₁.tokens ++ π₂.tokens)
    | .star π => (.star, 0) :: π.tokens
    | .test φ => (.test, 0) :: φ.tokens
    | .univ => [(.univ, 0)]
end

theorem CPDLFormula.tokens_length_pos (φ : CPDLFormula) : 0 < φ.tokens.length := by
  cases φ <;> simp [CPDLFormula.tokens]

theorem CPDLProgram.tokens_length_pos (π : CPDLProgram) : 0 < π.tokens.length := by
  cases π <;> simp [CPDLProgram.tokens]

private theorem cpdl_tokens_append_inj :
    (∀ (φ₁ φ₂ : CPDLFormula) (r₁ r₂ : List CPDLToken),
      φ₁.tokens ++ r₁ = φ₂.tokens ++ r₂ → φ₁ = φ₂ ∧ r₁ = r₂) ∧
    (∀ (π₁ π₂ : CPDLProgram) (r₁ r₂ : List CPDLToken),
      π₁.tokens ++ r₁ = π₂.tokens ++ r₂ → π₁ = π₂ ∧ r₁ = r₂) := by
  suffices h : ∀ n,
      (∀ (φ₁ φ₂ : CPDLFormula) (r₁ r₂ : List CPDLToken), φ₁.tokens.length ≤ n →
        φ₁.tokens ++ r₁ = φ₂.tokens ++ r₂ → φ₁ = φ₂ ∧ r₁ = r₂) ∧
      (∀ (π₁ π₂ : CPDLProgram) (r₁ r₂ : List CPDLToken), π₁.tokens.length ≤ n →
        π₁.tokens ++ r₁ = π₂.tokens ++ r₂ → π₁ = π₂ ∧ r₁ = r₂) by
    exact ⟨fun φ₁ φ₂ r₁ r₂ heq => (h φ₁.tokens.length).1 φ₁ φ₂ r₁ r₂ le_rfl heq,
           fun π₁ π₂ r₁ r₂ heq => (h π₁.tokens.length).2 π₁ π₂ r₁ r₂ le_rfl heq⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun φ₁ _ _ _ hle _ => absurd hle (Nat.not_le.mpr φ₁.tokens_length_pos),
            fun π₁ _ _ _ hle _ => absurd hle (Nat.not_le.mpr π₁.tokens_length_pos)⟩
  | succ n ih =>
    constructor
    · intro φ₁ φ₂ r₁ r₂ hle heq
      cases φ₁ with
      | atom p₁ =>
        cases φ₂ <;> simp only [CPDLFormula.tokens, List.cons_append, List.nil_append,
          List.cons.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at heq
        exact ⟨congrArg _ heq.1.2, heq.2⟩
      | neg ψ₁ =>
        cases φ₂ <;> simp only [CPDLFormula.tokens, List.cons_append, List.nil_append,
          List.cons.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at heq
        rename_i ψ₂
        have h := ih.1 ψ₁ ψ₂ r₁ r₂ (by simp [CPDLFormula.tokens] at hle; omega) heq.2
        exact ⟨congrArg _ h.1, h.2⟩
      | imp a₁ b₁ =>
        cases φ₂ <;> simp only [CPDLFormula.tokens, List.cons_append, List.nil_append,
          List.append_assoc, List.cons.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at heq
        rename_i a₂ b₂
        simp only [CPDLFormula.tokens, List.length_cons, List.length_append] at hle
        rcases ih.1 a₁ a₂ (b₁.tokens ++ r₁) (b₂.tokens ++ r₂) (by omega) heq.2 with ⟨rfl, hr⟩
        rcases ih.1 b₁ b₂ r₁ r₂ (by omega) hr with ⟨rfl, hr'⟩
        exact ⟨rfl, hr'⟩
      | box π₁ ψ₁ =>
        cases φ₂ <;> simp only [CPDLFormula.tokens, List.cons_append, List.nil_append,
          List.append_assoc, List.cons.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at heq
        rename_i π₂ ψ₂
        simp only [CPDLFormula.tokens, List.length_cons, List.length_append] at hle
        rcases ih.2 π₁ π₂ (ψ₁.tokens ++ r₁) (ψ₂.tokens ++ r₂) (by omega) heq.2 with ⟨rfl, hr⟩
        rcases ih.1 ψ₁ ψ₂ r₁ r₂ (by omega) hr with ⟨rfl, hr'⟩
        exact ⟨rfl, hr'⟩
    · intro π₁ π₂ r₁ r₂ hle heq
      cases π₁ with
      | act a₁ =>
        cases π₂ <;> simp only [CPDLProgram.tokens, List.cons_append, List.nil_append,
          List.cons.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at heq
        exact ⟨congrArg _ heq.1.2, heq.2⟩
      | univ =>
        cases π₂ <;> simp only [CPDLProgram.tokens, List.cons_append, List.nil_append,
          List.cons.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at heq
        exact ⟨rfl, heq.2⟩
      | star α₁ =>
        cases π₂ <;> simp only [CPDLProgram.tokens, List.cons_append, List.nil_append,
          List.cons.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at heq
        rename_i α₂
        have h := ih.2 α₁ α₂ r₁ r₂ (by simp [CPDLProgram.tokens] at hle; omega) heq.2
        exact ⟨congrArg _ h.1, h.2⟩
      | test ψ₁ =>
        cases π₂ <;> simp only [CPDLProgram.tokens, List.cons_append, List.nil_append,
          List.cons.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at heq
        rename_i ψ₂
        have h := ih.1 ψ₁ ψ₂ r₁ r₂ (by simp [CPDLProgram.tokens] at hle; omega) heq.2
        exact ⟨congrArg _ h.1, h.2⟩
      | seq α₁ β₁ =>
        cases π₂ <;> simp only [CPDLProgram.tokens, List.cons_append, List.nil_append,
          List.append_assoc, List.cons.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at heq
        rename_i α₂ β₂
        simp only [CPDLProgram.tokens, List.length_cons, List.length_append] at hle
        rcases ih.2 α₁ α₂ (β₁.tokens ++ r₁) (β₂.tokens ++ r₂) (by omega) heq.2 with ⟨rfl, hr⟩
        rcases ih.2 β₁ β₂ r₁ r₂ (by omega) hr with ⟨rfl, hr'⟩
        exact ⟨rfl, hr'⟩
      | cup α₁ β₁ =>
        cases π₂ <;> simp only [CPDLProgram.tokens, List.cons_append, List.nil_append,
          List.append_assoc, List.cons.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at heq
        rename_i α₂ β₂
        simp only [CPDLProgram.tokens, List.length_cons, List.length_append] at hle
        rcases ih.2 α₁ α₂ (β₁.tokens ++ r₁) (β₂.tokens ++ r₂) (by omega) heq.2 with ⟨rfl, hr⟩
        rcases ih.2 β₁ β₂ r₁ r₂ (by omega) hr with ⟨rfl, hr'⟩
        exact ⟨rfl, hr'⟩

theorem CPDLFormula.tokens_injective : Function.Injective CPDLFormula.tokens := fun _ _ h =>
  (cpdl_tokens_append_inj.1 _ _ [] [] (by simpa using h)).1

theorem CPDLProgram.tokens_injective : Function.Injective CPDLProgram.tokens := fun _ _ h =>
  (cpdl_tokens_append_inj.2 _ _ [] [] (by simpa using h)).1

/-- Binary encoding of `CPDLKind`. -/
@[expose] def encCPDLKind : CPDLKind ↪ List Bool :=
  ⟨fun k => encUnary k.toNat, encUnary.injective.comp CPDLKind.toNat_injective⟩

/-- Binary encoding of `CPDLToken`. -/
abbrev encCPDLToken : CPDLToken ↪ List Bool := encPair encCPDLKind encNat

/-- Binary encoding of `CPDLFormula`. -/
@[expose] def encCPDL : CPDLFormula ↪ List Bool :=
  ⟨fun φ => encList encCPDLToken φ.tokens,
    fun _ _ h => CPDLFormula.tokens_injective ((encList encCPDLToken).injective h)⟩

theorem encCPDL_apply (φ : CPDLFormula) : encCPDL φ = encList encCPDLToken φ.tokens := rfl

/-! ### Token-length table for prefix-serialized CPDL terms -/

/-- Bottom-up step computing the token span of a CPDL formula or program node. -/
@[expose] def cpdlLenStep (lim : ℕ) (t : CPDLToken) (acc : List ℕ) : List ℕ :=
  if t.1 == .atom || t.1 == .act || t.1 == .univ then 1 :: acc
  else if t.1 == .neg || t.1 == .star || t.1 == .test then
    min (1 + acc.headD 1) lim :: acc
  else
    let l1 := acc.headD 1
    let l2 := acc.getD l1 1
    min (1 + l1 + l2) lim :: acc

/-- Token-span table of `toks`. -/
@[expose] def cpdlLensAux (lim : ℕ) (toks : List CPDLToken) : List ℕ :=
  toks.foldr (cpdlLenStep lim) []

/-- Exact token-span table of `toks`. -/
@[expose] def cpdlLens (toks : List CPDLToken) : List ℕ :=
  cpdlLensAux (toks.length + 1) toks

private theorem cpdlLensAux_length (lim : ℕ) (toks : List CPDLToken) :
    (cpdlLensAux lim toks).length = toks.length := by
  induction toks with
  | nil => rfl
  | cons t ts ih =>
    simp only [cpdlLensAux, List.foldr_cons, cpdlLenStep] at ih ⊢
    split_ifs <;> simp [ih]

private theorem cpdlLensAux_spec :
    ∀ n,
      (∀ (φ : CPDLFormula) (lim : ℕ) (rest : List CPDLToken),
        φ.tokens.length ≤ n → φ.tokens.length ≤ lim →
        ∃ pre : List ℕ,
          cpdlLensAux lim (φ.tokens ++ rest) = pre ++ cpdlLensAux lim rest ∧
          pre.length = φ.tokens.length ∧ pre.headD 1 = φ.tokens.length) ∧
      (∀ (π : CPDLProgram) (lim : ℕ) (rest : List CPDLToken),
        π.tokens.length ≤ n → π.tokens.length ≤ lim →
        ∃ pre : List ℕ,
          cpdlLensAux lim (π.tokens ++ rest) = pre ++ cpdlLensAux lim rest ∧
          pre.length = π.tokens.length ∧ pre.headD 1 = π.tokens.length) := by
  intro n
  induction n with
  | zero =>
    exact ⟨fun φ _ _ h _ => absurd h (Nat.not_le.mpr φ.tokens_length_pos),
           fun π _ _ h _ => absurd h (Nat.not_le.mpr π.tokens_length_pos)⟩
  | succ n ih =>
    constructor
    · intro φ lim rest hn hlim
      cases φ with
      | atom p =>
        refine ⟨[1], ?_, rfl, rfl⟩
        simp [CPDLFormula.tokens, cpdlLensAux, cpdlLenStep]
      | neg ψ =>
        simp only [CPDLFormula.tokens, List.length_cons] at hn hlim
        rcases ih.1 ψ lim rest (by omega) (by omega) with ⟨pre, heq, hlen, hhd⟩
        cases pre with
        | nil => exact absurd hlen.symm (Nat.ne_of_gt ψ.tokens_length_pos)
        | cons hd tl =>
          simp only [List.headD_cons] at hhd
          refine ⟨(1 + hd) :: hd :: tl, ?_,
            by simp only [CPDLFormula.tokens, List.length_cons]; rw [← hlen]; simp,
            by simp [CPDLFormula.tokens]; omega⟩
          simp only [CPDLFormula.tokens, List.cons_append, cpdlLensAux, List.foldr_cons]
          change cpdlLenStep lim (.neg, 0) (cpdlLensAux lim (ψ.tokens ++ rest)) = _
          rw [heq]
          change min (1 + ((hd :: tl) ++ cpdlLensAux lim rest).headD 1) lim ::
            ((hd :: tl) ++ cpdlLensAux lim rest) = _
          simp [min_eq_left (by omega : 1 + hd ≤ lim)]; rfl
      | imp ψ χ =>
        simp only [CPDLFormula.tokens, List.length_cons, List.length_append] at hn hlim
        rcases ih.1 χ lim rest (by omega) (by omega) with ⟨pre₂, heq₂, hlen₂, hhd₂⟩
        rcases ih.1 ψ lim (χ.tokens ++ rest) (by omega) (by omega) with ⟨pre₁, heq₁, hlen₁, hhd₁⟩
        cases pre₁ with
        | nil => exact absurd hlen₁.symm (Nat.ne_of_gt ψ.tokens_length_pos)
        | cons hd₁ tl₁ =>
          cases pre₂ with
          | nil => exact absurd hlen₂.symm (Nat.ne_of_gt χ.tokens_length_pos)
          | cons hd₂ tl₂ =>
            simp only [List.headD_cons] at hhd₁ hhd₂
            have hget : ((hd₁ :: tl₁) ++ (hd₂ :: tl₂) ++ cpdlLensAux lim rest).getD hd₁ 1 =
              hd₂ := by
              rw [List.append_assoc, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by rw [hlen₁, hhd₁]),
                show hd₁ - (hd₁ :: tl₁).length = 0 by rw [hlen₁, hhd₁]; omega]
              rfl
            refine ⟨(1 + hd₁ + hd₂) :: ((hd₁ :: tl₁) ++ (hd₂ :: tl₂)), ?_,
              by simp only [CPDLFormula.tokens, List.length_cons, List.length_append];
                 rw [← hlen₁, ← hlen₂]; simp,
              by simp [CPDLFormula.tokens]; omega⟩
            simp only [CPDLFormula.tokens, List.cons_append, List.append_assoc, cpdlLensAux,
              List.foldr_cons]
            change cpdlLenStep lim (.imp, 0) (cpdlLensAux lim (ψ.tokens ++ (χ.tokens ++ rest))) = _
            rw [heq₁, heq₂, ← List.append_assoc]
            have hhd : ((hd₁ :: tl₁) ++ (hd₂ :: tl₂) ++ cpdlLensAux lim rest).headD 1 = hd₁ := rfl
            change (min (1 + ((hd₁ :: tl₁) ++ (hd₂ :: tl₂) ++ cpdlLensAux lim rest).headD 1 +
              ((hd₁ :: tl₁) ++ (hd₂ :: tl₂) ++ cpdlLensAux lim rest).getD
                (((hd₁ :: tl₁) ++ (hd₂ :: tl₂) ++ cpdlLensAux lim rest).headD 1) 1) lim) ::
              ((hd₁ :: tl₁) ++ (hd₂ :: tl₂) ++ cpdlLensAux lim rest) = _
            rw [hhd, hget, min_eq_left (by omega : 1 + hd₁ + hd₂ ≤ lim)]
            simp [List.append_assoc]; rfl
      | box π ψ =>
        simp only [CPDLFormula.tokens, List.length_cons, List.length_append] at hn hlim
        rcases ih.1 ψ lim rest (by omega) (by omega) with ⟨pre₂, heq₂, hlen₂, hhd₂⟩
        rcases ih.2 π lim (ψ.tokens ++ rest) (by omega) (by omega) with ⟨pre₁, heq₁, hlen₁, hhd₁⟩
        cases pre₁ with
        | nil => exact absurd hlen₁.symm (Nat.ne_of_gt π.tokens_length_pos)
        | cons hd₁ tl₁ =>
          cases pre₂ with
          | nil => exact absurd hlen₂.symm (Nat.ne_of_gt ψ.tokens_length_pos)
          | cons hd₂ tl₂ =>
            simp only [List.headD_cons] at hhd₁ hhd₂
            have hget : ((hd₁ :: tl₁) ++ (hd₂ :: tl₂) ++ cpdlLensAux lim rest).getD hd₁ 1 =
              hd₂ := by
              rw [List.append_assoc, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by rw [hlen₁, hhd₁]),
                show hd₁ - (hd₁ :: tl₁).length = 0 by rw [hlen₁, hhd₁]; omega]
              rfl
            refine ⟨(1 + hd₁ + hd₂) :: ((hd₁ :: tl₁) ++ (hd₂ :: tl₂)), ?_,
              by simp only [CPDLFormula.tokens, List.length_cons, List.length_append];
                 rw [← hlen₁, ← hlen₂]; simp,
              by simp [CPDLFormula.tokens]; omega⟩
            simp only [CPDLFormula.tokens, List.cons_append, List.append_assoc, cpdlLensAux,
              List.foldr_cons]
            change cpdlLenStep lim (.box, 0) (cpdlLensAux lim (π.tokens ++ (ψ.tokens ++ rest))) = _
            rw [heq₁, heq₂, ← List.append_assoc]
            have hhd : ((hd₁ :: tl₁) ++ (hd₂ :: tl₂) ++ cpdlLensAux lim rest).headD 1 = hd₁ := rfl
            change (min (1 + ((hd₁ :: tl₁) ++ (hd₂ :: tl₂) ++ cpdlLensAux lim rest).headD 1 +
              ((hd₁ :: tl₁) ++ (hd₂ :: tl₂) ++ cpdlLensAux lim rest).getD
                (((hd₁ :: tl₁) ++ (hd₂ :: tl₂) ++ cpdlLensAux lim rest).headD 1) 1) lim) ::
              ((hd₁ :: tl₁) ++ (hd₂ :: tl₂) ++ cpdlLensAux lim rest) = _
            rw [hhd, hget, min_eq_left (by omega : 1 + hd₁ + hd₂ ≤ lim)]
            simp [List.append_assoc]; rfl
    · intro π lim rest hn hlim
      cases π with
      | act a =>
        refine ⟨[1], ?_, rfl, rfl⟩
        simp [CPDLProgram.tokens, cpdlLensAux, cpdlLenStep]
      | univ =>
        refine ⟨[1], ?_, rfl, rfl⟩
        simp [CPDLProgram.tokens, cpdlLensAux, cpdlLenStep]
      | star α =>
        simp only [CPDLProgram.tokens, List.length_cons] at hn hlim
        rcases ih.2 α lim rest (by omega) (by omega) with ⟨pre, heq, hlen, hhd⟩
        cases pre with
        | nil => exact absurd hlen.symm (Nat.ne_of_gt α.tokens_length_pos)
        | cons hd tl =>
          simp only [List.headD_cons] at hhd
          refine ⟨(1 + hd) :: hd :: tl, ?_,
            by simp only [CPDLProgram.tokens, List.length_cons]; rw [← hlen]; simp,
            by simp [CPDLProgram.tokens]; omega⟩
          simp only [CPDLProgram.tokens, List.cons_append, cpdlLensAux, List.foldr_cons]
          change cpdlLenStep lim (.star, 0) (cpdlLensAux lim (α.tokens ++ rest)) = _
          rw [heq]
          change min (1 + ((hd :: tl) ++ cpdlLensAux lim rest).headD 1) lim ::
            ((hd :: tl) ++ cpdlLensAux lim rest) = _
          simp [min_eq_left (by omega : 1 + hd ≤ lim)]; rfl
      | test ψ =>
        simp only [CPDLProgram.tokens, List.length_cons] at hn hlim
        rcases ih.1 ψ lim rest (by omega) (by omega) with ⟨pre, heq, hlen, hhd⟩
        cases pre with
        | nil => exact absurd hlen.symm (Nat.ne_of_gt ψ.tokens_length_pos)
        | cons hd tl =>
          simp only [List.headD_cons] at hhd
          refine ⟨(1 + hd) :: hd :: tl, ?_,
            by simp only [CPDLProgram.tokens, List.length_cons]; rw [← hlen]; simp,
            by simp [CPDLProgram.tokens]; omega⟩
          simp only [CPDLProgram.tokens, List.cons_append, cpdlLensAux, List.foldr_cons]
          change cpdlLenStep lim (.test, 0) (cpdlLensAux lim (ψ.tokens ++ rest)) = _
          rw [heq]
          change min (1 + ((hd :: tl) ++ cpdlLensAux lim rest).headD 1) lim ::
            ((hd :: tl) ++ cpdlLensAux lim rest) = _
          simp [min_eq_left (by omega : 1 + hd ≤ lim)]; rfl
      | seq α β =>
        simp only [CPDLProgram.tokens, List.length_cons, List.length_append] at hn hlim
        rcases ih.2 β lim rest (by omega) (by omega) with ⟨pre₂, heq₂, hlen₂, hhd₂⟩
        rcases ih.2 α lim (β.tokens ++ rest) (by omega) (by omega) with ⟨pre₁, heq₁, hlen₁, hhd₁⟩
        cases pre₁ with
        | nil => exact absurd hlen₁.symm (Nat.ne_of_gt α.tokens_length_pos)
        | cons hd₁ tl₁ =>
          cases pre₂ with
          | nil => exact absurd hlen₂.symm (Nat.ne_of_gt β.tokens_length_pos)
          | cons hd₂ tl₂ =>
            simp only [List.headD_cons] at hhd₁ hhd₂
            have hget : ((hd₁ :: tl₁) ++ (hd₂ :: tl₂) ++ cpdlLensAux lim rest).getD hd₁ 1 =
              hd₂ := by
              rw [List.append_assoc, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by rw [hlen₁, hhd₁]),
                show hd₁ - (hd₁ :: tl₁).length = 0 by rw [hlen₁, hhd₁]; omega]
              rfl
            refine ⟨(1 + hd₁ + hd₂) :: ((hd₁ :: tl₁) ++ (hd₂ :: tl₂)), ?_,
              by simp only [CPDLProgram.tokens, List.length_cons, List.length_append];
                 rw [← hlen₁, ← hlen₂]; simp,
              by simp [CPDLProgram.tokens]; omega⟩
            simp only [CPDLProgram.tokens, List.cons_append, List.append_assoc, cpdlLensAux,
              List.foldr_cons]
            change cpdlLenStep lim (.seq, 0) (cpdlLensAux lim (α.tokens ++ (β.tokens ++ rest))) = _
            rw [heq₁, heq₂, ← List.append_assoc]
            have hhd : ((hd₁ :: tl₁) ++ (hd₂ :: tl₂) ++ cpdlLensAux lim rest).headD 1 = hd₁ := rfl
            change (min (1 + ((hd₁ :: tl₁) ++ (hd₂ :: tl₂) ++ cpdlLensAux lim rest).headD 1 +
              ((hd₁ :: tl₁) ++ (hd₂ :: tl₂) ++ cpdlLensAux lim rest).getD
                (((hd₁ :: tl₁) ++ (hd₂ :: tl₂) ++ cpdlLensAux lim rest).headD 1) 1) lim) ::
              ((hd₁ :: tl₁) ++ (hd₂ :: tl₂) ++ cpdlLensAux lim rest) = _
            rw [hhd, hget, min_eq_left (by omega : 1 + hd₁ + hd₂ ≤ lim)]
            simp [List.append_assoc]; rfl
      | cup α β =>
        simp only [CPDLProgram.tokens, List.length_cons, List.length_append] at hn hlim
        rcases ih.2 β lim rest (by omega) (by omega) with ⟨pre₂, heq₂, hlen₂, hhd₂⟩
        rcases ih.2 α lim (β.tokens ++ rest) (by omega) (by omega) with ⟨pre₁, heq₁, hlen₁, hhd₁⟩
        cases pre₁ with
        | nil => exact absurd hlen₁.symm (Nat.ne_of_gt α.tokens_length_pos)
        | cons hd₁ tl₁ =>
          cases pre₂ with
          | nil => exact absurd hlen₂.symm (Nat.ne_of_gt β.tokens_length_pos)
          | cons hd₂ tl₂ =>
            simp only [List.headD_cons] at hhd₁ hhd₂
            have hget : ((hd₁ :: tl₁) ++ (hd₂ :: tl₂) ++ cpdlLensAux lim rest).getD hd₁ 1 =
              hd₂ := by
              rw [List.append_assoc, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by rw [hlen₁, hhd₁]),
                show hd₁ - (hd₁ :: tl₁).length = 0 by rw [hlen₁, hhd₁]; omega]
              rfl
            refine ⟨(1 + hd₁ + hd₂) :: ((hd₁ :: tl₁) ++ (hd₂ :: tl₂)), ?_,
              by simp only [CPDLProgram.tokens, List.length_cons, List.length_append];
                 rw [← hlen₁, ← hlen₂]; simp,
              by simp [CPDLProgram.tokens]; omega⟩
            simp only [CPDLProgram.tokens, List.cons_append, List.append_assoc, cpdlLensAux,
              List.foldr_cons]
            change cpdlLenStep lim (.cup, 0) (cpdlLensAux lim (α.tokens ++ (β.tokens ++ rest))) = _
            rw [heq₁, heq₂, ← List.append_assoc]
            have hhd : ((hd₁ :: tl₁) ++ (hd₂ :: tl₂) ++ cpdlLensAux lim rest).headD 1 = hd₁ := rfl
            change (min (1 + ((hd₁ :: tl₁) ++ (hd₂ :: tl₂) ++ cpdlLensAux lim rest).headD 1 +
              ((hd₁ :: tl₁) ++ (hd₂ :: tl₂) ++ cpdlLensAux lim rest).getD
                (((hd₁ :: tl₁) ++ (hd₂ :: tl₂) ++ cpdlLensAux lim rest).headD 1) 1) lim) ::
              ((hd₁ :: tl₁) ++ (hd₂ :: tl₂) ++ cpdlLensAux lim rest) = _
            rw [hhd, hget, min_eq_left (by omega : 1 + hd₁ + hd₂ ≤ lim)]
            simp [List.append_assoc]; rfl

theorem cpdlLens_getD_formula {toks pre suf : List CPDLToken} {ψ : CPDLFormula}
    (h : toks = pre ++ ψ.tokens ++ suf) :
    (cpdlLens toks).getD pre.length 1 = ψ.tokens.length := by
  unfold cpdlLens
  set lim := toks.length + 1
  have hlim : ψ.tokens.length ≤ lim := by
    have : toks.length = pre.length + ψ.tokens.length + suf.length := by rw [h]; simp; omega
    omega
  have h1 : cpdlLensAux lim toks =
      (cpdlLensAux lim toks).take pre.length ++ cpdlLensAux lim (ψ.tokens ++ suf) := by
    rw [h, List.append_assoc]; clear h hlim
    induction pre with
    | nil => simp
    | cons t ts ih =>
      simp only [List.cons_append, List.length_cons, cpdlLensAux, List.foldr_cons]
      change cpdlLenStep lim t (cpdlLensAux lim (ts ++ (ψ.tokens ++ suf))) =
        (cpdlLenStep lim t (cpdlLensAux lim (ts ++ (ψ.tokens ++ suf)))).take (ts.length + 1) ++
          cpdlLensAux lim (ψ.tokens ++ suf)
      have hstep : ∀ (x : ℕ) (l : List ℕ), (x :: l).take (ts.length + 1) = x :: l.take ts.length :=
        fun _ _ => rfl
      simp only [cpdlLenStep]
      split_ifs <;> rw [hstep, List.cons_append, ← ih]
  rcases (cpdlLensAux_spec ψ.tokens.length).1 ψ lim suf le_rfl hlim with ⟨p, heq, hlen, hhd⟩
  have htl : ((cpdlLensAux lim toks).take pre.length).length = pre.length := by
    rw [List.length_take, cpdlLensAux_length, h]; simp
  rw [h1, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), htl, Nat.sub_self, heq]
  cases p with
  | nil => exact absurd hlen.symm (Nat.ne_of_gt ψ.tokens_length_pos)
  | cons hd tl => simpa using hhd

theorem cpdlLens_getD_prog {toks pre suf : List CPDLToken} {π : CPDLProgram}
    (h : toks = pre ++ π.tokens ++ suf) :
    (cpdlLens toks).getD pre.length 1 = π.tokens.length := by
  unfold cpdlLens
  set lim := toks.length + 1
  have hlim : π.tokens.length ≤ lim := by
    have : toks.length = pre.length + π.tokens.length + suf.length := by rw [h]; simp; omega
    omega
  have h1 : cpdlLensAux lim toks =
      (cpdlLensAux lim toks).take pre.length ++ cpdlLensAux lim (π.tokens ++ suf) := by
    rw [h, List.append_assoc]; clear h hlim
    induction pre with
    | nil => simp
    | cons t ts ih =>
      simp only [List.cons_append, List.length_cons, cpdlLensAux, List.foldr_cons]
      change cpdlLenStep lim t (cpdlLensAux lim (ts ++ (π.tokens ++ suf))) =
        (cpdlLenStep lim t (cpdlLensAux lim (ts ++ (π.tokens ++ suf)))).take (ts.length + 1) ++
          cpdlLensAux lim (π.tokens ++ suf)
      have hstep : ∀ (x : ℕ) (l : List ℕ), (x :: l).take (ts.length + 1) = x :: l.take ts.length :=
        fun _ _ => rfl
      simp only [cpdlLenStep]
      split_ifs <;> rw [hstep, List.cons_append, ← ih]
  rcases (cpdlLensAux_spec π.tokens.length).2 π lim suf le_rfl hlim with ⟨p, heq, hlen, hhd⟩
  have htl : ((cpdlLensAux lim toks).take pre.length).length = pre.length := by
    rw [List.length_take, cpdlLensAux_length, h]; simp
  rw [h1, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), htl, Nat.sub_self, heq]
  cases p with
  | nil => exact absurd hlen.symm (Nat.ne_of_gt π.tokens_length_pos)
  | cons hd tl => simpa using hhd

/-! ### Fischer–Ladner closure & subprogram extraction (token-level + semantic) -/

mutual
  /-- Fischer–Ladner closure of a `CPDLFormula`. -/
  @[expose] def flF : CPDLFormula → List CPDLFormula
    | .atom p => [.atom p]
    | .neg ψ => .neg ψ :: flF ψ
    | .imp ψ χ => .imp ψ χ :: (flF ψ ++ flF χ)
    | .box π ψ => flBox π ψ ++ flF ψ

  /-- Fischer–Ladner box-unfolding closure `FL([π]ψ)` (excluding `flF ψ`). -/
  @[expose] def flBox : CPDLProgram → CPDLFormula → List CPDLFormula
    | .act a, ψ => [.box (.act a) ψ]
    | .univ, ψ => [.box .univ ψ]
    | .test χ, ψ => .box (.test χ) ψ :: flF χ
    | .cup π₁ π₂, ψ => .box (.cup π₁ π₂) ψ :: (flBox π₁ ψ ++ flBox π₂ ψ)
    | .seq π₁ π₂, ψ => .box (.seq π₁ π₂) ψ :: (flBox π₁ (.box π₂ ψ) ++ flBox π₂ ψ)
    | .star π, ψ => .box (.star π) ψ :: flBox π (.box (.star π) ψ)
end

private theorem fl_length_bounds :
    ∀ n,
      (∀ (φ : CPDLFormula), φ.tokens.length ≤ n → (flF φ).length ≤ φ.tokens.length) ∧
      (∀ (π : CPDLProgram) (ψ : CPDLFormula),
        π.tokens.length ≤ n → (flBox π ψ).length ≤ π.tokens.length) := by
  intro n
  induction n with
  | zero =>
    exact ⟨fun φ h => absurd h (Nat.not_le.mpr φ.tokens_length_pos),
           fun π _ h => absurd h (Nat.not_le.mpr π.tokens_length_pos)⟩
  | succ n ih =>
    constructor
    · intro φ h
      cases φ with
      | atom _ => simp [flF, CPDLFormula.tokens]
      | neg ψ =>
        simp only [flF, CPDLFormula.tokens, List.length_cons] at h ⊢
        have := ih.1 ψ (by omega); omega
      | imp ψ χ =>
        simp only [flF, CPDLFormula.tokens, List.length_cons, List.length_append] at h ⊢
        have h1 := ih.1 ψ (by omega); have h2 := ih.1 χ (by omega); omega
      | box π ψ =>
        simp only [flF, CPDLFormula.tokens, List.length_cons, List.length_append] at h ⊢
        have h1 := ih.2 π ψ (by omega); have h2 := ih.1 ψ (by omega); omega
    · intro π ψ h
      cases π with
      | act _ => simp [flBox, CPDLProgram.tokens]
      | univ => simp [flBox, CPDLProgram.tokens]
      | test χ =>
        simp only [flBox, CPDLProgram.tokens, List.length_cons] at h ⊢
        have := ih.1 χ (by omega); omega
      | cup α β =>
        simp only [flBox, CPDLProgram.tokens, List.length_cons, List.length_append] at h ⊢
        have h1 := ih.2 α ψ (by omega); have h2 := ih.2 β ψ (by omega); omega
      | seq α β =>
        simp only [flBox, CPDLProgram.tokens, List.length_cons, List.length_append] at h ⊢
        have h1 := ih.2 α (.box β ψ) (by omega); have h2 := ih.2 β ψ (by omega); omega
      | star α =>
        simp only [flBox, CPDLProgram.tokens, List.length_cons] at h ⊢
        have := ih.2 α (.box (.star α) ψ) (by omega); omega

theorem flF_length_le (φ : CPDLFormula) : (flF φ).length ≤ φ.tokens.length :=
  (fl_length_bounds φ.tokens.length).1 φ le_rfl

/-- One-step Fischer–Ladner expansion on a serialized `CPDLFormula` token list. -/
@[expose] def flExpandTok (toks : List CPDLToken) : List (List CPDLToken) :=
  let lens := cpdlLens toks
  match toks with
  | (.neg, _) :: rest => [rest]
  | (.imp, _) :: rest =>
    let l1 := lens.getD 1 1
    [rest.take l1, rest.drop l1]
  | (.box, _) :: rest =>
    let lp := lens.getD 1 1
    let ptoks := rest.take lp
    let ftoks := rest.drop lp
    let plens := cpdlLens ptoks
    match ptoks with
    | (.act, _) :: _ => [ftoks]
    | (.univ, _) :: _ => [ftoks]
    | (.test, _) :: prest => [prest, ftoks]
    | (.cup, _) :: prest =>
      let l1 := plens.getD 1 1
      [(.box, 0) :: (prest.take l1 ++ ftoks), (.box, 0) :: (prest.drop l1 ++ ftoks), ftoks]
    | (.seq, _) :: prest =>
      let l1 := plens.getD 1 1
      let f2 := (.box, 0) :: (prest.drop l1 ++ ftoks)
      [(.box, 0) :: (prest.take l1 ++ f2), f2, ftoks]
    | (.star, _) :: prest =>
      [ftoks, (.box, 0) :: (prest ++ toks)]
    | _ => []
  | _ => []

/-- Deduplicate a list while keeping first occurrences. -/
@[expose] def dedupList {α : Type} [BEq α] (l : List α) : List α :=
  l.foldl (fun acc x => if acc.elem x then acc else acc ++ [x]) []

theorem mem_dedupList {α : Type} [BEq α] [LawfulBEq α] (l : List α) (x : α) :
    x ∈ dedupList l ↔ x ∈ l := by
  unfold dedupList
  suffices h : ∀ (l acc : List α),
      x ∈ l.foldl (fun acc y => if acc.elem y then acc else acc ++ [y]) acc ↔ x ∈ acc ∨ x ∈ l by
    simpa using h l []
  intro l
  induction l with
  | nil => intro acc; simp
  | cons y ys ih =>
    intro acc
    simp only [List.foldl_cons, ih, List.mem_cons]
    split_ifs with he
    · simp only [List.elem_eq_mem, decide_eq_true_eq] at he
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl he
        · exact Or.inr h
    · simp only [List.mem_append, List.mem_singleton]
      tauto

theorem nodup_dedupList {α : Type} [BEq α] [LawfulBEq α] (l : List α) : (dedupList l).Nodup := by
  unfold dedupList
  suffices h : ∀ (l acc : List α), acc.Nodup →
      (l.foldl (fun acc y => if acc.elem y then acc else acc ++ [y]) acc).Nodup by
    exact h l [] List.nodup_nil
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons y ys ih =>
    intro acc h
    simp only [List.foldl_cons]
    split_ifs with he
    · exact ih acc h
    · simp only [List.elem_eq_mem, decide_eq_true_eq] at he
      refine ih (acc ++ [y]) ?_
      rw [List.nodup_append]
      exact ⟨h, List.nodup_singleton y, fun a ha b hb hab => by
        rw [List.mem_singleton.mp hb] at hab; subst hab; exact he ha⟩

/-- One step of Fischer–Ladner closure generation on token lists. -/
@[expose] def flStepTok (S : List (List CPDLToken)) : List (List CPDLToken) :=
  dedupList (S ++ S.flatMap flExpandTok)

/-- Fischer–Ladner closure of `φ` as a deduplicated list of serialized formula token lists,
obtained by `φ.tokens.length` iterations of `flStepTok`. -/
@[expose] def cpdlFLTokens (φ : CPDLFormula) : List (List CPDLToken) :=
  flStepTok^[φ.tokens.length] [φ.tokens]

/-- Extract all program token-lists appearing inside `φ.tokens`, in reverse preorder (so every
subprogram appears BEFORE every compound program containing it). -/
@[expose] def cpdlProgTokens (φ : CPDLFormula) : List (List CPDLToken) :=
  let toks := φ.tokens
  let lens := cpdlLens toks
  dedupList (((List.range toks.length).reverse.filter fun i =>
    (toks.getD i (.atom, 0)).1.isProg).map fun i => (toks.drop i).take (lens.getD i 1))

theorem flExpandTok_formula (θ : CPDLFormula) :
    flExpandTok θ.tokens =
      match θ with
      | .atom _ => []
      | .neg ψ => [ψ.tokens]
      | .imp ψ χ => [ψ.tokens, χ.tokens]
      | .box (.act _) ψ => [ψ.tokens]
      | .box .univ ψ => [ψ.tokens]
      | .box (.test χ) ψ => [χ.tokens, ψ.tokens]
      | .box (.cup π₁ π₂) ψ =>
          [(CPDLFormula.box π₁ ψ).tokens, (CPDLFormula.box π₂ ψ).tokens, ψ.tokens]
      | .box (.seq π₁ π₂) ψ =>
          [(CPDLFormula.box π₁ (.box π₂ ψ)).tokens, (CPDLFormula.box π₂ ψ).tokens, ψ.tokens]
      | .box (.star π) ψ => [ψ.tokens, (CPDLFormula.box π (.box (.star π) ψ)).tokens] := by
  cases θ with
  | atom _ => rfl
  | neg ψ => rfl
  | imp ψ χ =>
    have hsp : (CPDLFormula.imp ψ χ).tokens = [(.imp, 0)] ++ ψ.tokens ++ χ.tokens := by
      simp [CPDLFormula.tokens]
    have hl := cpdlLens_getD_formula hsp
    simp only [List.length_singleton, CPDLFormula.tokens] at hl
    simp only [flExpandTok, CPDLFormula.tokens, hl, List.take_left, List.drop_left]
  | box π ψ =>
    have hsp : (CPDLFormula.box π ψ).tokens = [(.box, 0)] ++ π.tokens ++ ψ.tokens := by
      simp [CPDLFormula.tokens]
    have hlp := cpdlLens_getD_prog hsp
    simp only [List.length_singleton, CPDLFormula.tokens] at hlp
    simp only [flExpandTok, CPDLFormula.tokens, hlp, List.take_left, List.drop_left]
    cases π with
    | act a => simp [CPDLProgram.tokens]
    | univ => simp [CPDLProgram.tokens]
    | test χ => simp [CPDLProgram.tokens]
    | star α => simp [CPDLProgram.tokens]
    | cup α β =>
      have hspP : (CPDLProgram.cup α β).tokens = [(.cup, 0)] ++ α.tokens ++ β.tokens := by
        simp [CPDLProgram.tokens]
      have hl1 := cpdlLens_getD_prog hspP
      simp only [List.length_singleton, CPDLProgram.tokens] at hl1
      simp only [CPDLProgram.tokens, hl1, List.take_left, List.drop_left]
    | seq α β =>
      have hspP : (CPDLProgram.seq α β).tokens = [(.seq, 0)] ++ α.tokens ++ β.tokens := by
        simp [CPDLProgram.tokens]
      have hl1 := cpdlLens_getD_prog hspP
      simp only [List.length_singleton, CPDLProgram.tokens] at hl1
      simp only [CPDLProgram.tokens, hl1, List.take_left, List.drop_left]

private theorem flF_mem_self (φ : CPDLFormula) : φ ∈ flF φ := by
  cases φ with
  | atom _ | neg _ | imp _ _ => simp [flF]
  | box π ψ =>
    simp only [flF, List.mem_append]
    left
    cases π <;> simp [flBox]

private theorem flF_closed_expand :
    ∀ n,
      (∀ (φ θ : CPDLFormula), φ.tokens.length ≤ n → θ ∈ flF φ →
        ∀ t ∈ flExpandTok θ.tokens, ∃ η ∈ flF φ, η.tokens = t) ∧
      (∀ (π : CPDLProgram) (ψ θ : CPDLFormula), π.tokens.length ≤ n → θ ∈ flBox π ψ →
        ∀ t ∈ flExpandTok θ.tokens, ∃ η ∈ flBox π ψ ++ flF ψ, η.tokens = t) := by
  intro n
  induction n with
  | zero =>
    exact ⟨fun φ _ h _ _ _ => absurd h (Nat.not_le.mpr φ.tokens_length_pos),
           fun π _ _ h _ _ _ => absurd h (Nat.not_le.mpr π.tokens_length_pos)⟩
  | succ n ih =>
    constructor
    · intro φ θ hle hθ t ht
      cases φ with
      | atom p =>
        simp only [flF, List.mem_singleton] at hθ; subst hθ
        rw [flExpandTok_formula] at ht; simp at ht
      | neg ψ =>
        simp only [flF, List.mem_cons] at hθ
        rcases hθ with rfl | hsub
        · rw [flExpandTok_formula] at ht; simp only [List.mem_singleton] at ht; subst ht
          exact ⟨ψ, List.mem_cons_of_mem _ (flF_mem_self ψ), rfl⟩
        · rcases ih.1 ψ θ (by simp [CPDLFormula.tokens] at hle; omega) hsub t ht with ⟨η, hη, rfl⟩
          exact ⟨η, List.mem_cons_of_mem _ hη, rfl⟩
      | imp ψ χ =>
        simp only [flF, List.mem_cons, List.mem_append] at hθ
        simp only [CPDLFormula.tokens, List.length_cons, List.length_append] at hle
        rcases hθ with rfl | h1 | h2
        · rw [flExpandTok_formula] at ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact ⟨ψ, List.mem_cons_of_mem _ (List.mem_append_left _ (flF_mem_self ψ)), rfl⟩
          · exact ⟨χ, List.mem_cons_of_mem _ (List.mem_append_right _ (flF_mem_self χ)), rfl⟩
        · rcases ih.1 ψ θ (by omega) h1 t ht with ⟨η, hη, rfl⟩
          exact ⟨η, List.mem_cons_of_mem _ (List.mem_append_left _ hη), rfl⟩
        · rcases ih.1 χ θ (by omega) h2 t ht with ⟨η, hη, rfl⟩
          exact ⟨η, List.mem_cons_of_mem _ (List.mem_append_right _ hη), rfl⟩
      | box π ψ =>
        simp only [flF, List.mem_append] at hθ
        simp only [CPDLFormula.tokens, List.length_cons, List.length_append] at hle
        rcases hθ with hb | hf
        · exact ih.2 π ψ θ (by omega) hb t ht
        · rcases ih.1 ψ θ (by omega) hf t ht with ⟨η, hη, rfl⟩
          exact ⟨η, List.mem_append_right _ hη, rfl⟩
    · intro π ψ θ hle hθ t ht
      cases π with
      | act a =>
        simp only [flBox, List.mem_singleton] at hθ; subst hθ
        rw [flExpandTok_formula] at ht; simp only [List.mem_singleton] at ht; subst ht
        exact ⟨ψ, List.mem_append_right _ (flF_mem_self ψ), rfl⟩
      | univ =>
        simp only [flBox, List.mem_singleton] at hθ; subst hθ
        rw [flExpandTok_formula] at ht; simp only [List.mem_singleton] at ht; subst ht
        exact ⟨ψ, List.mem_append_right _ (flF_mem_self ψ), rfl⟩
      | test χ =>
        simp only [flBox, List.mem_cons] at hθ
        simp only [CPDLProgram.tokens, List.length_cons] at hle
        rcases hθ with rfl | hχ
        · rw [flExpandTok_formula] at ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact ⟨χ, List.mem_append_left _ (List.mem_cons_of_mem _ (flF_mem_self χ)), rfl⟩
          · exact ⟨ψ, List.mem_append_right _ (flF_mem_self ψ), rfl⟩
        · rcases ih.1 χ θ (by omega) hχ t ht with ⟨η, hη, rfl⟩
          exact ⟨η, List.mem_append_left _ (List.mem_cons_of_mem _ hη), rfl⟩
      | cup α β =>
        simp only [flBox, List.mem_cons, List.mem_append] at hθ
        simp only [CPDLProgram.tokens, List.length_cons, List.length_append] at hle
        have hbox_mem : ∀ (γ : CPDLProgram) (φ' : CPDLFormula), .box γ φ' ∈ flBox γ φ' :=
          fun γ _ => by
          cases γ <;> simp [flBox]
        rcases hθ with rfl | h1 | h2
        · rw [flExpandTok_formula] at ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          · exact ⟨.box α ψ, List.mem_append_left _ (List.mem_cons_of_mem _
              (List.mem_append_left _ (hbox_mem α ψ))), rfl⟩
          · exact ⟨.box β ψ, List.mem_append_left _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (hbox_mem β ψ))), rfl⟩
          · exact ⟨ψ, List.mem_append_right _ (flF_mem_self ψ), rfl⟩
        · rcases ih.2 α ψ θ (by omega) h1 t ht with ⟨η, hη, rfl⟩
          simp only [List.mem_append] at hη
          rcases hη with ha | hf
          · exact ⟨η, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ ha)),
            rfl⟩
          · exact ⟨η, List.mem_append_right _ hf, rfl⟩
        · rcases ih.2 β ψ θ (by omega) h2 t ht with ⟨η, hη, rfl⟩
          simp only [List.mem_append] at hη
          rcases hη with hb | hf
          · exact ⟨η, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _ hb)),
            rfl⟩
          · exact ⟨η, List.mem_append_right _ hf, rfl⟩
      | seq α β =>
        simp only [flBox, List.mem_cons, List.mem_append] at hθ
        simp only [CPDLProgram.tokens, List.length_cons, List.length_append] at hle
        have hbox_mem : ∀ (γ : CPDLProgram) (φ' : CPDLFormula), .box γ φ' ∈ flBox γ φ' :=
          fun γ _ => by
          cases γ <;> simp [flBox]
        rcases hθ with rfl | h1 | h2
        · rw [flExpandTok_formula] at ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          · exact ⟨.box α (.box β ψ), List.mem_append_left _ (List.mem_cons_of_mem _
              (List.mem_append_left _ (hbox_mem α (.box β ψ)))), rfl⟩
          · exact ⟨.box β ψ, List.mem_append_left _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (hbox_mem β ψ))), rfl⟩
          · exact ⟨ψ, List.mem_append_right _ (flF_mem_self ψ), rfl⟩
        · rcases ih.2 α (.box β ψ) θ (by omega) h1 t ht with ⟨η, hη, rfl⟩
          simp only [List.mem_append, flF] at hη
          rcases hη with ha | hb | hf
          · exact ⟨η, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ ha)),
            rfl⟩
          · exact ⟨η, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _ hb)),
            rfl⟩
          · exact ⟨η, List.mem_append_right _ hf, rfl⟩
        · rcases ih.2 β ψ θ (by omega) h2 t ht with ⟨η, hη, rfl⟩
          simp only [List.mem_append] at hη
          rcases hη with hb | hf
          · exact ⟨η, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _ hb)),
            rfl⟩
          · exact ⟨η, List.mem_append_right _ hf, rfl⟩
      | star α =>
        simp only [flBox, List.mem_cons] at hθ
        simp only [CPDLProgram.tokens, List.length_cons] at hle
        have hbox_mem : ∀ (γ : CPDLProgram) (φ' : CPDLFormula), .box γ φ' ∈ flBox γ φ' :=
          fun γ _ => by
          cases γ <;> simp [flBox]
        rcases hθ with rfl | h1
        · rw [flExpandTok_formula] at ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact ⟨ψ, List.mem_append_right _ (flF_mem_self ψ), rfl⟩
          · exact ⟨.box α (.box (.star α) ψ),
              List.mem_append_left _ (List.mem_cons_of_mem _ (hbox_mem α _)), rfl⟩
        · rcases ih.2 α (.box (.star α) ψ) θ (by omega) h1 t ht with ⟨η, hη, rfl⟩
          simp only [List.mem_append, flF, flBox, List.mem_cons] at hη
          rcases hη with ha | (rfl | ha) | hf
          · exact ⟨η, List.mem_append_left _ (List.mem_cons_of_mem _ ha), rfl⟩
          · exact ⟨.box (.star α) ψ, List.mem_append_left _ (List.mem_cons_self ..), rfl⟩
          · exact ⟨η, List.mem_append_left _ (List.mem_cons_of_mem _ ha), rfl⟩
          · exact ⟨η, List.mem_append_right _ hf, rfl⟩

theorem cpdlFLTokens_spec (φ : CPDLFormula) :
    φ.tokens ∈ cpdlFLTokens φ ∧
    (cpdlFLTokens φ).Nodup ∧
    (∀ t ∈ cpdlFLTokens φ, ∃ θ ∈ flF φ, θ.tokens = t) ∧
    (cpdlFLTokens φ).length ≤ φ.tokens.length ∧
    (∀ t ∈ cpdlFLTokens φ, ∀ t' ∈ flExpandTok t, t' ∈ cpdlFLTokens φ) := by
  have hsub : ∀ k, (∀ t ∈ flStepTok^[k] [φ.tokens], ∃ θ ∈ flF φ, θ.tokens = t) ∧
      φ.tokens ∈ flStepTok^[k] [φ.tokens] ∧ (flStepTok^[k] [φ.tokens]).Nodup := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun t ht => by
        simp only [Function.iterate_zero, id_eq, List.mem_singleton] at ht; subst ht
        exact ⟨φ, flF_mem_self φ, rfl⟩, by simp, List.nodup_singleton _⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨?_, ?_, nodup_dedupList _⟩
      · intro t ht
        rw [flStepTok, mem_dedupList, List.mem_append, List.mem_flatMap] at ht
        rcases ht with h1 | ⟨s, hs, hts⟩
        · exact ih.1 t h1
        · rcases ih.1 s hs with ⟨θ, hθ, rfl⟩
          exact (flF_closed_expand φ.tokens.length).1 φ θ le_rfl hθ t hts
      · rw [flStepTok, mem_dedupList, List.mem_append]
        exact Or.inl ih.2.1
  have hmono : ∀ k t, t ∈ flStepTok^[k] [φ.tokens] → t ∈ flStepTok^[k + 1] [φ.tokens] := by
    intro k t ht
    rw [Function.iterate_succ_apply', flStepTok, mem_dedupList, List.mem_append]
    exact Or.inl ht
  have hlen : ∀ k, (flStepTok^[k] [φ.tokens]).length ≤ φ.tokens.length := by
    intro k
    have hsub_map : flStepTok^[k] [φ.tokens] ⊆ (flF φ).map CPDLFormula.tokens := by
      intro t ht
      rcases (hsub k).1 t ht with ⟨θ, hθ, rfl⟩
      exact List.mem_map.mpr ⟨θ, hθ, rfl⟩
    have hle1 : (flStepTok^[k] [φ.tokens]).length ≤ ((flF φ).map CPDLFormula.tokens).length :=
      (hsub k).2.2.length_le_of_subset hsub_map
    simpa [List.length_map] using hle1.trans (by simpa [List.length_map] using flF_length_le φ)
  have hclosed : ∀ t ∈ cpdlFLTokens φ, ∀ t' ∈ flExpandTok t, t' ∈ cpdlFLTokens φ := by
    -- If every step `0..L-1` strictly increased length, `len_L ≥ L + 1`, contradicting `len_L ≤ L`.
    have hfix : ∃ k < φ.tokens.length,
        (flStepTok^[k + 1] [φ.tokens]).length = (flStepTok^[k] [φ.tokens]).length := by
      by_contra hno
      push Not at hno
      have hgrow : ∀ k ≤ φ.tokens.length, k + 1 ≤ (flStepTok^[k] [φ.tokens]).length := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have hsub_step : flStepTok^[k] [φ.tokens] ⊆ flStepTok^[k + 1] [φ.tokens] :=
            fun x hx => hmono k x hx
          have hle_step : (flStepTok^[k] [φ.tokens]).length ≤
              (flStepTok^[k + 1] [φ.tokens]).length :=
            (hsub k).2.2.length_le_of_subset hsub_step
          have hne := hno k (by omega)
          have := ih (by omega)
          omega
      have := hgrow φ.tokens.length le_rfl
      have := hlen φ.tokens.length
      omega
    rcases hfix with ⟨k, hk, heq_len⟩
    have hclosed_k : ∀ t ∈ flStepTok^[k] [φ.tokens], ∀ t' ∈ flExpandTok t,
        t' ∈ flStepTok^[k] [φ.tokens] := by
      intro t ht t' ht'
      have hmem1 : t' ∈ flStepTok^[k + 1] [φ.tokens] := by
        rw [Function.iterate_succ_apply', flStepTok, mem_dedupList, List.mem_append,
          List.mem_flatMap]
        exact Or.inr ⟨t, ht, ht'⟩
      by_contra hnot
      have hnodup' : (t' :: flStepTok^[k] [φ.tokens]).Nodup :=
        List.nodup_cons.mpr ⟨hnot, (hsub k).2.2⟩
      have hsub' : t' :: flStepTok^[k] [φ.tokens] ⊆ flStepTok^[k + 1] [φ.tokens] := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hmem1
        · exact hmono k x hx'
      have := hnodup'.length_le_of_subset hsub'
      simp only [List.length_cons] at this
      omega
    have hconst : ∀ m, ∀ t, t ∈ flStepTok^[k + m] [φ.tokens] ↔ t ∈ flStepTok^[k] [φ.tokens] := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro t
        rw [show k + (m + 1) = (k + m) + 1 by omega, Function.iterate_succ_apply', flStepTok,
          mem_dedupList, List.mem_append, List.mem_flatMap]
        constructor
        · rintro (h | ⟨s, hs, hts⟩)
          · exact (ihm t).mp h
          · exact hclosed_k s ((ihm s).mp hs) t hts
        · intro h; exact Or.inl ((ihm t).mpr h)
    intro t ht t' ht'
    unfold cpdlFLTokens at ht ⊢
    rw [show φ.tokens.length = k + (φ.tokens.length - k) by omega] at ht ⊢
    exact (hconst _ t').mpr (hclosed_k t ((hconst _ t).mp ht) t' ht')
  exact ⟨(hsub φ.tokens.length).2.1, (hsub φ.tokens.length).2.2, (hsub φ.tokens.length).1,
    hlen φ.tokens.length, hclosed⟩

/-- Helper lemma: every program occurring in a formula of `flF φ` appears in `cpdlProgTokens φ`. -/
private theorem subprog_in_cpdlProgTokens :
    ∀ n,
      (∀ (φ : CPDLFormula) (pre suf : List CPDLToken) (toks : List CPDLToken),
        φ.tokens.length ≤ n → toks = pre ++ φ.tokens ++ suf →
        ∀ θ ∈ flF φ, ∀ π ψ, θ = .box π ψ →
          ∃ i < toks.length, (toks.getD i (.atom, 0)).1.isProg = true ∧
            (toks.drop i).take ((cpdlLens toks).getD i 1) = π.tokens) ∧
      (∀ (π₀ : CPDLProgram) (ψ₀ : CPDLFormula) (pre suf : List CPDLToken) (toks : List CPDLToken),
        π₀.tokens.length ≤ n → toks = pre ++ π₀.tokens ++ suf →
        ∀ θ ∈ flBox π₀ ψ₀, ∀ π ψ, θ = .box π ψ →
          ∃ i < toks.length, (toks.getD i (.atom, 0)).1.isProg = true ∧
            (toks.drop i).take ((cpdlLens toks).getD i 1) = π.tokens) := by
  intro n
  induction n with
  | zero =>
    exact ⟨fun φ _ _ _ h _ _ _ _ _ _ => absurd h (Nat.not_le.mpr φ.tokens_length_pos),
           fun π _ _ _ _ h _ _ _ _ _ _ => absurd h (Nat.not_le.mpr π.tokens_length_pos)⟩
  | succ n ih =>
    have hprog_at : ∀ {toks pre suf : List CPDLToken} {π : CPDLProgram},
        toks = pre ++ π.tokens ++ suf →
        ∃ i < toks.length, (toks.getD i (.atom, 0)).1.isProg = true ∧
          (toks.drop i).take ((cpdlLens toks).getD i 1) = π.tokens := by
      intro toks pre suf π hsp
      have hlt : pre.length < toks.length := by
        have := π.tokens_length_pos; rw [hsp]; simp; omega
      have hlen := cpdlLens_getD_prog hsp
      refine ⟨pre.length, hlt, ?_, ?_⟩
      · rw [hsp, List.getD_eq_getElem?_getD, List.append_assoc,
          List.getElem?_append_right (le_refl _), Nat.sub_self]
        cases π <;> simp [CPDLProgram.tokens, CPDLKind.isProg]
      · rw [hlen, hsp, List.append_assoc, List.drop_left, List.take_left]
    constructor
    · intro φ pre suf toks hle hsp θ hθ π ψ heq
      cases φ with
      | atom _ =>
        simp only [flF, List.mem_singleton] at hθ; subst hθ; cases heq
      | neg χ =>
        simp only [flF, List.mem_cons] at hθ
        rcases hθ with rfl | hsub
        · cases heq
        · exact ih.1 χ (pre ++ [(.neg, 0)]) suf toks (by simp [CPDLFormula.tokens] at hle; omega)
            (by simpa [CPDLFormula.tokens, List.append_assoc] using hsp) θ hsub π ψ heq
      | imp χ₁ χ₂ =>
        simp only [flF, List.mem_cons, List.mem_append] at hθ
        simp only [CPDLFormula.tokens, List.length_cons, List.length_append] at hle
        rcases hθ with rfl | h1 | h2
        · cases heq
        · exact ih.1 χ₁ (pre ++ [(.imp, 0)]) (χ₂.tokens ++ suf) toks (by omega)
            (by simpa [CPDLFormula.tokens, List.append_assoc] using hsp) θ h1 π ψ heq
        · exact ih.1 χ₂ (pre ++ [(.imp, 0)] ++ χ₁.tokens) suf toks (by omega)
            (by simpa [CPDLFormula.tokens, List.append_assoc] using hsp) θ h2 π ψ heq
      | box π₀ ψ₀ =>
        simp only [flF, List.mem_append] at hθ
        simp only [CPDLFormula.tokens, List.length_cons, List.length_append] at hle
        rcases hθ with hb | hf
        · exact ih.2 π₀ ψ₀ (pre ++ [(.box, 0)]) (ψ₀.tokens ++ suf) toks (by omega)
            (by simpa [CPDLFormula.tokens, List.append_assoc] using hsp) θ hb π ψ heq
        · exact ih.1 ψ₀ (pre ++ [(.box, 0)] ++ π₀.tokens) suf toks (by omega)
            (by simpa [CPDLFormula.tokens, List.append_assoc] using hsp) θ hf π ψ heq
    · intro π₀ ψ₀ pre suf toks hle hsp θ hθ π ψ heq
      cases π₀ with
      | act a =>
        simp only [flBox, List.mem_singleton] at hθ; subst hθ; cases heq
        exact hprog_at hsp
      | univ =>
        simp only [flBox, List.mem_singleton] at hθ; subst hθ; cases heq
        exact hprog_at hsp
      | test χ =>
        simp only [flBox, List.mem_cons] at hθ
        rcases hθ with rfl | hsub
        · cases heq; exact hprog_at hsp
        · exact ih.1 χ (pre ++ [(.test, 0)]) suf toks (by simp [CPDLProgram.tokens] at hle; omega)
            (by simpa [CPDLProgram.tokens, List.append_assoc] using hsp) θ hsub π ψ heq
      | star α =>
        simp only [flBox, List.mem_cons] at hθ
        rcases hθ with rfl | hsub
        · cases heq; exact hprog_at hsp
        · exact ih.2 α _ (pre ++ [(.star, 0)]) suf toks
            (by simp [CPDLProgram.tokens] at hle; omega)
            (by simpa [CPDLProgram.tokens, List.append_assoc] using hsp) θ hsub π ψ heq
      | cup α β =>
        simp only [flBox, List.mem_cons, List.mem_append] at hθ
        simp only [CPDLProgram.tokens, List.length_cons, List.length_append] at hle
        rcases hθ with rfl | h1 | h2
        · cases heq; exact hprog_at hsp
        · exact ih.2 α _ (pre ++ [(.cup, 0)]) (β.tokens ++ suf) toks (by omega)
            (by simpa [CPDLProgram.tokens, List.append_assoc] using hsp) θ h1 π ψ heq
        · exact ih.2 β _ (pre ++ [(.cup, 0)] ++ α.tokens) suf toks (by omega)
            (by simpa [CPDLProgram.tokens, List.append_assoc] using hsp) θ h2 π ψ heq
      | seq α β =>
        simp only [flBox, List.mem_cons, List.mem_append] at hθ
        simp only [CPDLProgram.tokens, List.length_cons, List.length_append] at hle
        rcases hθ with rfl | h1 | h2
        · cases heq; exact hprog_at hsp
        · exact ih.2 α _ (pre ++ [(.seq, 0)]) (β.tokens ++ suf) toks (by omega)
            (by simpa [CPDLProgram.tokens, List.append_assoc] using hsp) θ h1 π ψ heq
        · exact ih.2 β _ (pre ++ [(.seq, 0)] ++ α.tokens) suf toks (by omega)
            (by simpa [CPDLProgram.tokens, List.append_assoc] using hsp) θ h2 π ψ heq

theorem prog_mem_cpdlProgTokens {φ : CPDLFormula} {π : CPDLProgram} {ψ : CPDLFormula}
    (hmem : (CPDLFormula.box π ψ).tokens ∈ cpdlFLTokens φ) :
    π.tokens ∈ cpdlProgTokens φ := by
  rcases (cpdlFLTokens_spec φ).2.2.1 _ hmem with ⟨θ, hθ, htok⟩
  have heq : θ = .box π ψ := CPDLFormula.tokens_injective htok
  subst heq
  rcases (subprog_in_cpdlProgTokens φ.tokens.length).1 φ [] [] φ.tokens le_rfl (by simp)
    (.box π ψ) hθ π ψ rfl with ⟨i, hi, his, htake⟩
  unfold cpdlProgTokens
  rw [mem_dedupList, List.mem_map]
  refine ⟨i, List.mem_filter.mpr ⟨List.mem_reverse.mpr (List.mem_range.mpr hi), his⟩, htake⟩

private theorem flF_tokens_subset_of_closed (S : List (List CPDLToken))
    (hclosed : ∀ t ∈ S, ∀ t' ∈ flExpandTok t, t' ∈ S) :
    ∀ n,
      (∀ φ θ : CPDLFormula, φ.tokens.length ≤ n → φ.tokens ∈ S → θ ∈ flF φ → θ.tokens ∈ S) ∧
      (∀ (π : CPDLProgram) (ψ θ : CPDLFormula), π.tokens.length ≤ n →
        (CPDLFormula.box π ψ).tokens ∈ S → θ ∈ flBox π ψ → θ.tokens ∈ S) := by
  intro n
  induction n with
  | zero =>
    exact ⟨fun φ _ h _ _ => absurd h (Nat.not_le.mpr φ.tokens_length_pos),
           fun π _ _ h _ _ => absurd h (Nat.not_le.mpr π.tokens_length_pos)⟩
  | succ n ih =>
    constructor
    · intro φ θ hle hφ hθ
      cases φ with
      | atom _ =>
        simp only [flF, List.mem_singleton] at hθ; subst hθ; exact hφ
      | neg ψ =>
        simp only [flF, List.mem_cons] at hθ
        rcases hθ with rfl | hsub
        · exact hφ
        · exact ih.1 ψ θ (by simp [CPDLFormula.tokens] at hle; omega)
            (hclosed _ hφ _ (by rw [flExpandTok_formula]; simp)) hsub
      | imp ψ χ =>
        simp only [flF, List.mem_cons, List.mem_append] at hθ
        simp only [CPDLFormula.tokens, List.length_cons, List.length_append] at hle
        rcases hθ with rfl | h1 | h2
        · exact hφ
        · exact ih.1 ψ θ (by omega)
            (hclosed _ hφ _ (by rw [flExpandTok_formula]; simp)) h1
        · exact ih.1 χ θ (by omega)
            (hclosed _ hφ _ (by rw [flExpandTok_formula]; simp)) h2
      | box π ψ =>
        simp only [flF, List.mem_append] at hθ
        simp only [CPDLFormula.tokens, List.length_cons, List.length_append] at hle
        rcases hθ with hb | hf
        · exact ih.2 π ψ θ (by omega) hφ hb
        · have hψ : ψ.tokens ∈ S := by
            cases π <;> exact hclosed _ hφ _ (by rw [flExpandTok_formula]; simp)
          exact ih.1 ψ θ (by omega) hψ hf
    · intro π ψ θ hle hbox hθ
      cases π with
      | act _ | univ =>
        simp only [flBox, List.mem_singleton] at hθ; subst hθ; exact hbox
      | test χ =>
        simp only [flBox, List.mem_cons] at hθ
        rcases hθ with rfl | hsub
        · exact hbox
        · exact ih.1 χ θ (by simp [CPDLProgram.tokens] at hle; omega)
            (hclosed _ hbox _ (by rw [flExpandTok_formula]; simp)) hsub
      | star α =>
        simp only [flBox, List.mem_cons] at hθ
        rcases hθ with rfl | hsub
        · exact hbox
        · exact ih.2 α (.box (.star α) ψ) θ (by simp [CPDLProgram.tokens] at hle; omega)
            (hclosed _ hbox _ (by rw [flExpandTok_formula]; simp)) hsub
      | cup α β =>
        simp only [flBox, List.mem_cons, List.mem_append] at hθ
        simp only [CPDLProgram.tokens, List.length_cons, List.length_append] at hle
        rcases hθ with rfl | h1 | h2
        · exact hbox
        · exact ih.2 α ψ θ (by omega)
            (hclosed _ hbox _ (by rw [flExpandTok_formula]; simp)) h1
        · exact ih.2 β ψ θ (by omega)
            (hclosed _ hbox _ (by rw [flExpandTok_formula]; simp)) h2
      | seq α β =>
        simp only [flBox, List.mem_cons, List.mem_append] at hθ
        simp only [CPDLProgram.tokens, List.length_cons, List.length_append] at hle
        rcases hθ with rfl | h1 | h2
        · exact hbox
        · exact ih.2 α (.box β ψ) θ (by omega)
            (hclosed _ hbox _ (by rw [flExpandTok_formula]; simp)) h1
        · exact ih.2 β ψ θ (by omega)
            (hclosed _ hbox _ (by rw [flExpandTok_formula]; simp)) h2

private theorem test_at_pos_in_flF :
    ∀ n,
      (∀ (φ : CPDLFormula) (pre suf toks : List CPDLToken) (i : ℕ),
        φ.tokens.length ≤ n → toks = pre ++ φ.tokens ++ suf →
        pre.length ≤ i → i < pre.length + φ.tokens.length →
        (toks.getD i (.atom, 0)).1 = .test →
        ∃ χ ∈ flF φ,
          (toks.drop i).take ((cpdlLens toks).getD i 1) = (CPDLProgram.test χ).tokens) ∧
      (∀ (π : CPDLProgram) (ψ : CPDLFormula) (pre suf toks : List CPDLToken) (i : ℕ),
        π.tokens.length ≤ n → toks = pre ++ π.tokens ++ suf →
        pre.length ≤ i → i < pre.length + π.tokens.length →
        (toks.getD i (.atom, 0)).1 = .test →
        ∃ χ ∈ flBox π ψ,
          (toks.drop i).take ((cpdlLens toks).getD i 1) = (CPDLProgram.test χ).tokens) := by
  intro n
  induction n with
  | zero =>
    exact ⟨fun φ _ _ _ _ h _ _ _ _ => absurd h (Nat.not_le.mpr φ.tokens_length_pos),
           fun π _ _ _ _ _ h _ _ _ _ => absurd h (Nat.not_le.mpr π.tokens_length_pos)⟩
  | succ n ih =>
    have hhead_eq : ∀ {pre suf toks : List CPDLToken} {t : CPDLToken} {rest : List CPDLToken},
        toks = pre ++ (t :: rest) ++ suf → (toks.getD pre.length (.atom, 0)).1 = t.1 := by
      intro pre suf toks t rest hsp
      rw [hsp, List.getD_eq_getElem?_getD, List.append_assoc,
        List.getElem?_append_right (le_refl _), Nat.sub_self]
      simp
    constructor
    · intro φ pre suf toks i hle hsp hlo hhi htest
      cases φ with
      | atom p =>
        simp only [CPDLFormula.tokens, List.length_singleton] at hhi
        have hi : i = pre.length := by omega
        subst hi
        have := hhead_eq (rest := []) (by simpa [CPDLFormula.tokens] using hsp)
        rw [this] at htest; cases htest
      | neg ψ =>
        simp only [CPDLFormula.tokens, List.length_cons] at hle hhi
        by_cases hi : i = pre.length
        · subst hi
          have := hhead_eq (by simpa [CPDLFormula.tokens] using hsp)
          rw [this] at htest; cases htest
        · rcases ih.1 ψ (pre ++ [(.neg, 0)]) suf toks i (by omega)
            (by simpa [CPDLFormula.tokens, List.append_assoc] using hsp)
            (by simp; omega) (by simp; omega) htest with ⟨χ, hχ, htake⟩
          exact ⟨χ, List.mem_cons_of_mem _ hχ, htake⟩
      | imp ψ₁ ψ₂ =>
        simp only [CPDLFormula.tokens, List.length_cons, List.length_append] at hle hhi
        by_cases hi : i = pre.length
        · subst hi
          have := hhead_eq (by simpa [CPDLFormula.tokens] using hsp)
          rw [this] at htest; cases htest
        · by_cases h1 : i < pre.length + 1 + ψ₁.tokens.length
          · rcases ih.1 ψ₁ (pre ++ [(.imp, 0)]) (ψ₂.tokens ++ suf) toks i (by omega)
              (by simpa [CPDLFormula.tokens, List.append_assoc] using hsp)
              (by simp; omega) (by simp; omega) htest with ⟨χ, hχ, htake⟩
            exact ⟨χ, List.mem_cons_of_mem _ (List.mem_append_left _ hχ), htake⟩
          · rcases ih.1 ψ₂ (pre ++ [(.imp, 0)] ++ ψ₁.tokens) suf toks i (by omega)
              (by simpa [CPDLFormula.tokens, List.append_assoc] using hsp)
              (by simp; omega) (by simp; omega) htest with ⟨χ, hχ, htake⟩
            exact ⟨χ, List.mem_cons_of_mem _ (List.mem_append_right _ hχ), htake⟩
      | box π ψ =>
        simp only [CPDLFormula.tokens, List.length_cons, List.length_append] at hle hhi
        by_cases hi : i = pre.length
        · subst hi
          have := hhead_eq (by simpa [CPDLFormula.tokens] using hsp)
          rw [this] at htest; cases htest
        · by_cases h1 : i < pre.length + 1 + π.tokens.length
          · rcases ih.2 π ψ (pre ++ [(.box, 0)]) (ψ.tokens ++ suf) toks i (by omega)
              (by simpa [CPDLFormula.tokens, List.append_assoc] using hsp)
              (by simp; omega) (by simp; omega) htest with ⟨χ, hχ, htake⟩
            exact ⟨χ, List.mem_append_left _ hχ, htake⟩
          · rcases ih.1 ψ (pre ++ [(.box, 0)] ++ π.tokens) suf toks i (by omega)
              (by simpa [CPDLFormula.tokens, List.append_assoc] using hsp)
              (by simp; omega) (by simp; omega) htest with ⟨χ, hχ, htake⟩
            exact ⟨χ, List.mem_append_right _ hχ, htake⟩
    · intro π ψ pre suf toks i hle hsp hlo hhi htest
      cases π with
      | act _ | univ =>
        simp only [CPDLProgram.tokens, List.length_singleton] at hhi
        have hi : i = pre.length := by omega
        subst hi
        have := hhead_eq (rest := []) (by simpa [CPDLProgram.tokens] using hsp)
        rw [this] at htest; cases htest
      | test χ =>
        simp only [CPDLProgram.tokens, List.length_cons] at hle hhi
        by_cases hi : i = pre.length
        · subst hi
          have hlen := cpdlLens_getD_prog hsp
          refine ⟨χ, List.mem_cons_of_mem _ (flF_mem_self χ), ?_⟩
          rw [hlen, hsp, List.append_assoc, List.drop_left, List.take_left]
        · rcases ih.1 χ (pre ++ [(.test, 0)]) suf toks i (by omega)
            (by simpa [CPDLProgram.tokens, List.append_assoc] using hsp)
            (by simp; omega) (by simp; omega) htest with ⟨χ', hχ', htake⟩
          exact ⟨χ', List.mem_cons_of_mem _ hχ', htake⟩
      | star α =>
        simp only [CPDLProgram.tokens, List.length_cons] at hle hhi
        by_cases hi : i = pre.length
        · subst hi
          have := hhead_eq (by simpa [CPDLProgram.tokens] using hsp)
          rw [this] at htest; cases htest
        · rcases ih.2 α (.box (.star α) ψ) (pre ++ [(.star, 0)]) suf toks i (by omega)
            (by simpa [CPDLProgram.tokens, List.append_assoc] using hsp)
            (by simp; omega) (by simp; omega) htest with ⟨χ, hχ, htake⟩
          exact ⟨χ, List.mem_cons_of_mem _ hχ, htake⟩
      | cup α β =>
        simp only [CPDLProgram.tokens, List.length_cons, List.length_append] at hle hhi
        by_cases hi : i = pre.length
        · subst hi
          have := hhead_eq (by simpa [CPDLProgram.tokens] using hsp)
          rw [this] at htest; cases htest
        · by_cases h1 : i < pre.length + 1 + α.tokens.length
          · rcases ih.2 α ψ (pre ++ [(.cup, 0)]) (β.tokens ++ suf) toks i (by omega)
              (by simpa [CPDLProgram.tokens, List.append_assoc] using hsp)
              (by simp; omega) (by simp; omega) htest with ⟨χ, hχ, htake⟩
            exact ⟨χ, List.mem_cons_of_mem _ (List.mem_append_left _ hχ), htake⟩
          · rcases ih.2 β ψ (pre ++ [(.cup, 0)] ++ α.tokens) suf toks i (by omega)
              (by simpa [CPDLProgram.tokens, List.append_assoc] using hsp)
              (by simp; omega) (by simp; omega) htest with ⟨χ, hχ, htake⟩
            exact ⟨χ, List.mem_cons_of_mem _ (List.mem_append_right _ hχ), htake⟩
      | seq α β =>
        simp only [CPDLProgram.tokens, List.length_cons, List.length_append] at hle hhi
        by_cases hi : i = pre.length
        · subst hi
          have := hhead_eq (by simpa [CPDLProgram.tokens] using hsp)
          rw [this] at htest; cases htest
        · by_cases h1 : i < pre.length + 1 + α.tokens.length
          · rcases ih.2 α (.box β ψ) (pre ++ [(.seq, 0)]) (β.tokens ++ suf) toks i (by omega)
              (by simpa [CPDLProgram.tokens, List.append_assoc] using hsp)
              (by simp; omega) (by simp; omega) htest with ⟨χ, hχ, htake⟩
            exact ⟨χ, List.mem_cons_of_mem _ (List.mem_append_left _ hχ), htake⟩
          · rcases ih.2 β ψ (pre ++ [(.seq, 0)] ++ α.tokens) suf toks i (by omega)
              (by simpa [CPDLProgram.tokens, List.append_assoc] using hsp)
              (by simp; omega) (by simp; omega) htest with ⟨χ, hχ, htake⟩
            exact ⟨χ, List.mem_cons_of_mem _ (List.mem_append_right _ hχ), htake⟩

theorem test_mem_cpdlFLTokens (φ : CPDLFormula) {χ : CPDLFormula}
    (hmem : (CPDLProgram.test χ).tokens ∈ cpdlProgTokens φ) :
    χ.tokens ∈ cpdlFLTokens φ := by
  unfold cpdlProgTokens at hmem
  rw [mem_dedupList, List.mem_map] at hmem
  rcases hmem with ⟨i, hi_filt, htake⟩
  have hi_lt : i < φ.tokens.length :=
    List.mem_range.mp (List.mem_reverse.mp (List.mem_filter.mp hi_filt).1)
  have htest : (φ.tokens.getD i (.atom, 0)).1 = .test := by
    have h0 := congrArg (fun l => l.getD 0 (.atom, 0)) htake
    have hpos : 0 < (cpdlLens φ.tokens).getD i 1 := by
      have hlen := congrArg List.length htake
      simp only [List.length_take, CPDLProgram.tokens, List.length_cons] at hlen
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hpos, List.getElem?_drop,
      Nat.add_zero, ← List.getD_eq_getElem?_getD] at h0
    simpa [CPDLProgram.tokens] using congrArg Prod.fst h0
  rcases (test_at_pos_in_flF φ.tokens.length).1 φ [] [] φ.tokens i le_rfl (by simp)
    (Nat.zero_le i) (by simpa using hi_lt) htest with ⟨χ', hχ', htake'⟩
  have htok : (CPDLProgram.test χ').tokens = (CPDLProgram.test χ).tokens := htake'.symm.trans htake
  have heq : χ' = χ := by
    have := CPDLProgram.tokens_injective htok
    cases this; rfl
  subst heq
  have hspec := cpdlFLTokens_spec φ
  exact (flF_tokens_subset_of_closed (cpdlFLTokens φ) hspec.2.2.2.2 φ.tokens.length).1
    φ χ' le_rfl hspec.1 hχ'

/-! ### Public equation API -/

section SatCPDLAPI

theorem encCPDLToken_def : encCPDLToken = encPair encCPDLKind encNat := rfl
theorem CPDLKind.isProg_def (k : CPDLKind) :
    k.isProg = match k with
      | .act | .seq | .cup | .star | .test | .univ => true
      | .atom | .neg | .imp | .box => false := by
  cases k <;> rfl
theorem cpdlLenStep_def (lim : ℕ) (t : CPDLToken) (acc : List ℕ) :
    cpdlLenStep lim t acc =
      if t.1 == .atom || t.1 == .act || t.1 == .univ then 1 :: acc
      else if t.1 == .neg || t.1 == .star || t.1 == .test then
        min (1 + acc.headD 1) lim :: acc
      else
        let l1 := acc.headD 1
        let l2 := acc.getD l1 1
        min (1 + l1 + l2) lim :: acc := rfl
theorem cpdlLensAux_def (lim : ℕ) (toks : List CPDLToken) :
    cpdlLensAux lim toks = toks.foldr (cpdlLenStep lim) [] := rfl
theorem cpdlLens_def (toks : List CPDLToken) :
    cpdlLens toks = cpdlLensAux (toks.length + 1) toks := rfl
theorem dedupList_def {α : Type} [BEq α] (l : List α) :
    dedupList l = l.foldl (fun acc x => if acc.elem x then acc else acc ++ [x]) [] := rfl
theorem flStepTok_def (S : List (List CPDLToken)) :
    flStepTok S = dedupList (S ++ S.flatMap flExpandTok) := rfl
theorem cpdlProgTokens_def (φ : CPDLFormula) :
    cpdlProgTokens φ =
      let toks := φ.tokens
      let lens := cpdlLens toks
      dedupList (((List.range toks.length).reverse.filter fun i =>
        (toks.getD i (.atom, 0)).1.isProg).map fun i => (toks.drop i).take (lens.getD i 1)) := rfl
theorem flExpandTok_box (n : ℕ) (rest : List CPDLToken) :
    flExpandTok ((.box, n) :: rest) =
      let toks := (.box, n) :: rest
      let lp := (cpdlLens toks).getD 1 1
      let ptoks := rest.take lp
      let ftoks := rest.drop lp
      let plens := cpdlLens ptoks
      match ptoks with
      | (.act, _) :: _ => [ftoks]
      | (.univ, _) :: _ => [ftoks]
      | (.test, _) :: prest => [prest, ftoks]
      | (.cup, _) :: prest =>
        let l1 := plens.getD 1 1
        [(.box, 0) :: (prest.take l1 ++ ftoks), (.box, 0) :: (prest.drop l1 ++ ftoks), ftoks]
      | (.seq, _) :: prest =>
        let l1 := plens.getD 1 1
        let f2 := (.box, 0) :: (prest.drop l1 ++ ftoks)
        [(.box, 0) :: (prest.take l1 ++ f2), f2, ftoks]
      | (.star, _) :: prest => [ftoks, (.box, 0) :: (prest ++ toks)]
      | _ => [] := rfl

end SatCPDLAPI

end Papers.arxiv_2504_01733
