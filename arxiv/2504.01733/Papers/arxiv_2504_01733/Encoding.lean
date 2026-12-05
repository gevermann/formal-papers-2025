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

public import Papers.arxiv_2504_01733.Syntax
public import CslibFrontier.Foundations.Syntax.PrefixParser
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Basic

/-!
# Binary Encodings and Finite Models for Complexity Analysis

This module defines polynomial-time binary encodings for:
* `Formula` (via prefix-order token lists `Formula.tokens` and `Cslib.PrefixParser`),
* `FinModel` (finite weighted Kripke models with domain `Fin (numWorlds + 1)` encoded in unary to
  match the input-size convention `|M| = |W| + |E| + |C| + |β|` of Convention `sec:inputsize`),
* `MCInstance` (model-checking instances `(M, w, φ)` and the decision problem `ModelChecking m`).

It also provides `ComputableInPolyTime` combinators for formula constructors, sublanguage tests,
and prefix-order subformula extraction.
-/

public section

namespace Papers.arxiv_2504_01733

open Turing.MultiTapeTM

/-! ### Prefix-order token encoding of `Formula` -/

/-- Node kinds for prefix-order serialization of `Formula`. -/
inductive FormulaKind where
  | atom
  | neg
  | imp
  | know
  | common
  | distrib
  | every
  | field
  | upskill
  | downskill
  | reskill
  | learn
  | boxPlus
  | boxMinus
  | boxReskill
  | univ
  deriving DecidableEq, Repr, Inhabited

/-- Injectively map `FormulaKind` to `ℕ`. -/
@[expose] def FormulaKind.toNat : FormulaKind → ℕ
  | .atom => 0
  | .neg => 1
  | .imp => 2
  | .know => 3
  | .common => 4
  | .distrib => 5
  | .every => 6
  | .field => 7
  | .upskill => 8
  | .downskill => 9
  | .reskill => 10
  | .learn => 11
  | .boxPlus => 12
  | .boxMinus => 13
  | .boxReskill => 14
  | .univ => 15

theorem FormulaKind.toNat_injective : Function.Injective FormulaKind.toNat := by
  intro a b h
  cases a <;> cases b <;> simp_all [FormulaKind.toNat]

instance : Fintype FormulaKind :=
  ⟨{.atom, .neg, .imp, .know, .common, .distrib, .every, .field,
    .upskill, .downskill, .reskill, .learn, .boxPlus, .boxMinus, .boxReskill, .univ},
    fun k => by cases k <;> simp⟩

/-- A token of a serialized formula: `(kind, primaryId, auxList)`. -/
abbrev FormulaToken := FormulaKind × ℕ × List ℕ

/-- Prefix-order token list of a formula. -/
@[expose] def Formula.tokens : Formula → List FormulaToken
  | .atom p => [(.atom, p, [])]
  | .neg ψ => (.neg, 0, []) :: ψ.tokens
  | .imp ψ χ => (.imp, 0, []) :: (ψ.tokens ++ χ.tokens)
  | .know a ψ => (.know, a, []) :: ψ.tokens
  | .common G ψ => (.common, G.1, G.2) :: ψ.tokens
  | .distrib G ψ => (.distrib, G.1, G.2) :: ψ.tokens
  | .every G ψ => (.every, G.1, G.2) :: ψ.tokens
  | .field G ψ => (.field, G.1, G.2) :: ψ.tokens
  | .upskill S a ψ => (.upskill, a, S) :: ψ.tokens
  | .downskill S a ψ => (.downskill, a, S) :: ψ.tokens
  | .reskill S a ψ => (.reskill, a, S) :: ψ.tokens
  | .learn b a ψ => (.learn, a, [b]) :: ψ.tokens
  | .boxPlus a ψ => (.boxPlus, a, []) :: ψ.tokens
  | .boxMinus a ψ => (.boxMinus, a, []) :: ψ.tokens
  | .boxReskill a ψ => (.boxReskill, a, []) :: ψ.tokens
  | .univ ψ => (.univ, 0, []) :: ψ.tokens

/-- Interpret a single `FormulaToken` as a `Cslib.PrefixParser.Step`. -/
@[expose] def Formula.readToken : FormulaToken → Option (Cslib.PrefixParser.Step Formula)
  | (.atom, p, []) => some (.atom (.atom p))
  | (.neg, 0, []) => some (.unary .neg)
  | (.imp, 0, []) => some (.binary .imp)
  | (.know, a, []) => some (.unary (.know a))
  | (.common, a, rest) => some (.unary (.common (a, rest)))
  | (.distrib, a, rest) => some (.unary (.distrib (a, rest)))
  | (.every, a, rest) => some (.unary (.every (a, rest)))
  | (.field, a, rest) => some (.unary (.field (a, rest)))
  | (.upskill, a, S) => some (.unary (.upskill S a))
  | (.downskill, a, S) => some (.unary (.downskill S a))
  | (.reskill, a, S) => some (.unary (.reskill S a))
  | (.learn, a, [b]) => some (.unary (.learn b a))
  | (.boxPlus, a, []) => some (.unary (.boxPlus a))
  | (.boxMinus, a, []) => some (.unary (.boxMinus a))
  | (.boxReskill, a, []) => some (.unary (.boxReskill a))
  | (.univ, 0, []) => some (.unary .univ)
  | _ => none

theorem Formula.parseFuel_tokens (φ : Formula) (rest : List FormulaToken) (fuel : ℕ)
    (hf : φ.tokens.length ≤ fuel) :
    Cslib.PrefixParser.parseFuel Formula.readToken fuel (φ.tokens ++ rest) = some (φ, rest) := by
  induction φ generalizing fuel rest with
  | atom p =>
    cases fuel <;> simp_all [Formula.tokens, Cslib.PrefixParser.parseFuel, Formula.readToken]
  | imp ψ χ ih₁ ih₂ =>
    cases fuel with
    | zero => simp [Formula.tokens] at hf
    | succ fuel =>
      simp only [Formula.tokens, List.length_cons, List.length_append] at hf
      simp only [Formula.tokens, List.cons_append, List.append_assoc,
        Cslib.PrefixParser.parseFuel, Formula.readToken]
      rw [ih₁ (χ.tokens ++ rest) fuel ((Nat.le_add_right _ _).trans (Nat.le_of_succ_le_succ hf))]
      dsimp only [Bind.bind, Option.bind]
      rw [ih₂ rest fuel ((Nat.le_add_left _ _).trans (Nat.le_of_succ_le_succ hf))]
      rfl
  | neg ψ ih | know _ ψ ih | common _ ψ ih | distrib _ ψ ih | every _ ψ ih | field _ ψ ih
  | upskill _ _ ψ ih | downskill _ _ ψ ih | reskill _ _ ψ ih | learn _ _ ψ ih
  | boxPlus _ ψ ih | boxMinus _ _ ih | boxReskill _ ψ ih | univ ψ ih =>
    cases fuel with
    | zero => simp [Formula.tokens] at hf
    | succ fuel =>
      simp only [Formula.tokens, List.length_cons] at hf
      simp only [Formula.tokens, List.cons_append, Cslib.PrefixParser.parseFuel, Formula.readToken]
      rw [ih rest fuel (Nat.le_of_succ_le_succ hf)]
      rfl

theorem Formula.tokens_append_inj {φ ψ : Formula} {r r' : List FormulaToken}
    (h : φ.tokens ++ r = ψ.tokens ++ r') : φ = ψ ∧ r = r' :=
  Cslib.PrefixParser.append_injective Formula.parseFuel_tokens h

theorem Formula.tokens_injective : Function.Injective Formula.tokens := fun _ _ h =>
  (Formula.tokens_append_inj (r := []) (r' := []) (by simpa using h)).1

theorem Formula.tokens_ne_nil (φ : Formula) : φ.tokens ≠ [] := by
  cases φ <;> simp [Formula.tokens]

/-- Binary encoding of `FormulaKind` via unary index. -/
@[expose] def encFormulaKind : FormulaKind ↪ List Bool :=
  ⟨fun k => encUnary k.toNat, encUnary.injective.comp FormulaKind.toNat_injective⟩

/-- Binary encoding of `FormulaToken`. -/
abbrev encFormulaToken : FormulaToken ↪ List Bool :=
  encPair encFormulaKind (encPair encNat (encList encNat))

/-- Binary encoding of `Formula` via its prefix-order token list. -/
@[expose] def encFormula : Formula ↪ List Bool :=
  ⟨fun φ => encList encFormulaToken φ.tokens,
    fun _ _ h => Formula.tokens_injective ((encList encFormulaToken).injective h)⟩

theorem encFormula_apply (φ : Formula) : encFormula φ = encList encFormulaToken φ.tokens := rfl

theorem length_tokens_le_encFormula (φ : Formula) : φ.tokens.length ≤ (encFormula φ).length := by
  rw [encFormula_apply]
  induction φ.tokens with
  | nil => simp
  | cons t ts ih =>
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    omega

/-! ### Polynomial-time combinators for `Formula` -/

section FormulaPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

@[fun_prop]
theorem computableInPolyTime_formulaTokens :
    ComputableInPolyTime Formula.tokens encFormula (encList encFormulaToken) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem computableInPolyTime_of_formulaTokens {f : γ → Formula} {l : γ → List FormulaToken}
    (hl : ComputableInPolyTime l encIn (encList encFormulaToken))
    (h : ∀ x, (f x).tokens = l x) :
    ComputableInPolyTime f encIn encFormula :=
  hl.of_enc_eq fun x => by rw [encFormula_apply, h]

/-- Whether a single token kind is permitted by a feature mask `m`. -/
@[expose] def FormulaKind.allowed (m : LangMask) : FormulaKind → Bool
  | .atom | .neg | .imp | .know => true
  | .common => m.hasC
  | .distrib => m.hasD
  | .every => m.hasE
  | .field => m.hasF
  | .upskill => m.hasUp
  | .downskill => m.hasDown
  | .reskill => m.hasReskill
  | .learn => m.hasLearn
  | .boxPlus => m.hasBoxPlus
  | .boxMinus => m.hasBoxMinus
  | .boxReskill => m.hasBoxReskill
  | .univ => m.hasU

theorem Formula.inLang_eq_all_tokens (m : LangMask) (φ : Formula) :
    φ.inLang m = φ.tokens.all (fun t => t.1.allowed m) := by
  induction φ with
  | atom _ => simp [tokens, FormulaKind.allowed]
  | neg ψ ih => simpa [tokens, FormulaKind.allowed] using ih
  | imp ψ χ ih₁ ih₂ => simp [tokens, FormulaKind.allowed, ih₁, ih₂]
  | know _ ψ ih => simpa [tokens, FormulaKind.allowed] using ih
  | common _ ψ ih => simp [tokens, FormulaKind.allowed, ih]
  | distrib _ ψ ih => simp [tokens, FormulaKind.allowed, ih]
  | every _ ψ ih => simp [tokens, FormulaKind.allowed, ih]
  | field _ ψ ih => simp [tokens, FormulaKind.allowed, ih]
  | upskill _ _ ψ ih => simp [tokens, FormulaKind.allowed, ih]
  | downskill _ _ ψ ih => simp [tokens, FormulaKind.allowed, ih]
  | reskill _ _ ψ ih => simp [tokens, FormulaKind.allowed, ih]
  | learn _ _ ψ ih => simp [tokens, FormulaKind.allowed, ih]
  | boxPlus _ ψ ih => simp [tokens, FormulaKind.allowed, ih]
  | boxMinus _ ψ ih => simp [tokens, FormulaKind.allowed, ih]
  | boxReskill _ ψ ih => simp [tokens, FormulaKind.allowed, ih]
  | univ ψ ih => simp [tokens, FormulaKind.allowed, ih]

@[fun_prop]
theorem computableInPolyTime_inLang (m : LangMask) :
    ComputableInPolyTime (Formula.inLang m) encFormula encBool := by
  have hall : ComputableInPolyTime
      (fun ts : List FormulaToken => ts.all fun t => t.1.allowed m)
      (encList encFormulaToken) encBool := by
    polytime
  exact (hall.comp computableInPolyTime_formulaTokens).of_enc_eq
    fun φ => congrArg encBool (Formula.inLang_eq_all_tokens m φ)

@[fun_prop]
theorem computableInPolyTime_formula_atom {p : γ → ℕ}
    (hp : ComputableInPolyTime p encIn encNat) :
    ComputableInPolyTime (fun x => Formula.atom (p x)) encIn encFormula :=
  computableInPolyTime_of_formulaTokens (l := fun x => [(.atom, p x, [])]) (by polytime)
    fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_formula_neg {φ : γ → Formula}
    (hφ : ComputableInPolyTime φ encIn encFormula) :
    ComputableInPolyTime (fun x => Formula.neg (φ x)) encIn encFormula :=
  computableInPolyTime_of_formulaTokens (l := fun x => (.neg, 0, []) :: (φ x).tokens)
    (by polytime) fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_formula_imp {φ ψ : γ → Formula}
    (hφ : ComputableInPolyTime φ encIn encFormula)
    (hψ : ComputableInPolyTime ψ encIn encFormula) :
    ComputableInPolyTime (fun x => Formula.imp (φ x) (ψ x)) encIn encFormula :=
  computableInPolyTime_of_formulaTokens
    (l := fun x => (.imp, 0, []) :: ((φ x).tokens ++ (ψ x).tokens))
    (by polytime) fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_formula_know {a : γ → ℕ} {φ : γ → Formula}
    (ha : ComputableInPolyTime a encIn encNat)
    (hφ : ComputableInPolyTime φ encIn encFormula) :
    ComputableInPolyTime (fun x => Formula.know (a x) (φ x)) encIn encFormula :=
  computableInPolyTime_of_formulaTokens (l := fun x => (.know, a x, []) :: (φ x).tokens)
    (by polytime) fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_formula_common {G : γ → AgentGroup} {φ : γ → Formula}
    (hG : ComputableInPolyTime G encIn (encPair encNat (encList encNat)))
    (hφ : ComputableInPolyTime φ encIn encFormula) :
    ComputableInPolyTime (fun x => Formula.common (G x) (φ x)) encIn encFormula :=
  computableInPolyTime_of_formulaTokens
    (l := fun x => (.common, (G x).1, (G x).2) :: (φ x).tokens) (by polytime) fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_formula_distrib {G : γ → AgentGroup} {φ : γ → Formula}
    (hG : ComputableInPolyTime G encIn (encPair encNat (encList encNat)))
    (hφ : ComputableInPolyTime φ encIn encFormula) :
    ComputableInPolyTime (fun x => Formula.distrib (G x) (φ x)) encIn encFormula :=
  computableInPolyTime_of_formulaTokens
    (l := fun x => (.distrib, (G x).1, (G x).2) :: (φ x).tokens) (by polytime) fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_formula_boxPlus {a : γ → ℕ} {φ : γ → Formula}
    (ha : ComputableInPolyTime a encIn encNat)
    (hφ : ComputableInPolyTime φ encIn encFormula) :
    ComputableInPolyTime (fun x => Formula.boxPlus (a x) (φ x)) encIn encFormula :=
  computableInPolyTime_of_formulaTokens (l := fun x => (.boxPlus, a x, []) :: (φ x).tokens)
    (by polytime) fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_formula_boxMinus {a : γ → ℕ} {φ : γ → Formula}
    (ha : ComputableInPolyTime a encIn encNat)
    (hφ : ComputableInPolyTime φ encIn encFormula) :
    ComputableInPolyTime (fun x => Formula.boxMinus (a x) (φ x)) encIn encFormula :=
  computableInPolyTime_of_formulaTokens (l := fun x => (.boxMinus, a x, []) :: (φ x).tokens)
    (by polytime) fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_formula_boxReskill {a : γ → ℕ} {φ : γ → Formula}
    (ha : ComputableInPolyTime a encIn encNat)
    (hφ : ComputableInPolyTime φ encIn encFormula) :
    ComputableInPolyTime (fun x => Formula.boxReskill (a x) (φ x)) encIn encFormula :=
  computableInPolyTime_of_formulaTokens (l := fun x => (.boxReskill, a x, []) :: (φ x).tokens)
    (by polytime) fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_formula_univ {φ : γ → Formula}
    (hφ : ComputableInPolyTime φ encIn encFormula) :
    ComputableInPolyTime (fun x => Formula.univ (φ x)) encIn encFormula :=
  computableInPolyTime_of_formulaTokens (l := fun x => (.univ, 0, []) :: (φ x).tokens)
    (by polytime) fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_formula_and {φ ψ : γ → Formula}
    (hφ : ComputableInPolyTime φ encIn encFormula)
    (hψ : ComputableInPolyTime ψ encIn encFormula) :
    ComputableInPolyTime (fun x => Formula.and (φ x) (ψ x)) encIn encFormula := by
  simp only [Formula.and_def]
  fun_prop

@[fun_prop]
theorem computableInPolyTime_formula_or {φ ψ : γ → Formula}
    (hφ : ComputableInPolyTime φ encIn encFormula)
    (hψ : ComputableInPolyTime ψ encIn encFormula) :
    ComputableInPolyTime (fun x => Formula.or (φ x) (ψ x)) encIn encFormula := by
  simp only [Formula.or_def]
  fun_prop

@[fun_prop]
theorem computableInPolyTime_formula_iff {φ ψ : γ → Formula}
    (hφ : ComputableInPolyTime φ encIn encFormula)
    (hψ : ComputableInPolyTime ψ encIn encFormula) :
    ComputableInPolyTime (fun x => Formula.iff (φ x) (ψ x)) encIn encFormula := by
  simp only [Formula.iff_def]
  fun_prop

@[fun_prop]
theorem computableInPolyTime_formula_hatK {a : γ → ℕ} {φ : γ → Formula}
    (ha : ComputableInPolyTime a encIn encNat)
    (hφ : ComputableInPolyTime φ encIn encFormula) :
    ComputableInPolyTime (fun x => Formula.hatK (a x) (φ x)) encIn encFormula := by
  simp only [Formula.hatK_def]
  fun_prop

@[fun_prop]
theorem computableInPolyTime_formula_diaPlus {a : γ → ℕ} {φ : γ → Formula}
    (ha : ComputableInPolyTime a encIn encNat)
    (hφ : ComputableInPolyTime φ encIn encFormula) :
    ComputableInPolyTime (fun x => Formula.diaPlus (a x) (φ x)) encIn encFormula := by
  simp only [Formula.diaPlus_def]
  fun_prop

@[fun_prop]
theorem computableInPolyTime_formula_diaMinus {a : γ → ℕ} {φ : γ → Formula}
    (ha : ComputableInPolyTime a encIn encNat)
    (hφ : ComputableInPolyTime φ encIn encFormula) :
    ComputableInPolyTime (fun x => Formula.diaMinus (a x) (φ x)) encIn encFormula := by
  simp only [Formula.diaMinus_def]
  fun_prop

@[fun_prop]
theorem computableInPolyTime_formula_diaReskill {a : γ → ℕ} {φ : γ → Formula}
    (ha : ComputableInPolyTime a encIn encNat)
    (hφ : ComputableInPolyTime φ encIn encFormula) :
    ComputableInPolyTime (fun x => Formula.diaReskill (a x) (φ x)) encIn encFormula := by
  simp only [Formula.diaReskill_def]
  fun_prop

/-- Token-level expansion of `Formula.bigAnd`: avoids quadratic copying via flat concatenation. -/
@[expose] def bigAndTokens : List (List FormulaToken) → List FormulaToken
  | [] => Formula.top.tokens
  | [ts] => ts
  | ts :: rest => (.neg, 0, []) :: (.imp, 0, []) :: ts ++ (.neg, 0, []) :: bigAndTokens rest

theorem tokens_bigAnd (fs : List Formula) :
    (Formula.bigAnd fs).tokens = bigAndTokens (fs.map Formula.tokens) := by
  induction fs with
  | nil => rfl
  | cons φ fs ih =>
    cases fs with
    | nil => rfl
    | cons ψ rest =>
      simp only [Formula.bigAnd_cons_cons, Formula.and_def, Formula.tokens, List.map_cons,
        bigAndTokens] at ih ⊢
      rw [ih]
      simp

/-- Non-recursive linear-time implementation of `bigAndTokens` via `foldr`/`reverse`. -/
@[expose] def bigAndTokensRev (tss : List (List FormulaToken)) : List FormulaToken :=
  match tss.reverse with
  | [] => Formula.top.tokens
  | last :: revInit =>
    revInit.foldl
      (fun acc ts => (.neg, 0, []) :: (.imp, 0, []) :: ts ++ (.neg, 0, []) :: acc) last

theorem bigAndTokensRev_eq (tss : List (List FormulaToken)) :
    bigAndTokensRev tss = bigAndTokens tss := by
  unfold bigAndTokensRev
  induction tss with
  | nil => rfl
  | cons ts rest ih =>
    cases rest with
    | nil => rfl
    | cons ts₂ rest₂ =>
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at ih ⊢
      cases hr : rest₂.reverse with
      | nil =>
        have hnil : rest₂ = [] := by
          have := congrArg List.reverse hr
          simpa using this
        subst hnil
        simp [bigAndTokens]
      | cons l ls =>
        simp only [hr, List.cons_append, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
        rw [ih]
        rfl

/-- Token-level expansion of `Formula.bigOr`. -/
@[expose] def bigOrTokens : List (List FormulaToken) → List FormulaToken
  | [] => Formula.bot.tokens
  | [ts] => ts
  | ts :: rest => (.imp, 0, []) :: (.neg, 0, []) :: ts ++ bigOrTokens rest

theorem tokens_bigOr (fs : List Formula) :
    (Formula.bigOr fs).tokens = bigOrTokens (fs.map Formula.tokens) := by
  induction fs with
  | nil => rfl
  | cons φ fs ih =>
    cases fs with
    | nil => rfl
    | cons ψ rest =>
      simp only [Formula.bigOr_cons_cons, Formula.or_def, Formula.tokens, List.map_cons,
        bigOrTokens] at ih ⊢
      rw [ih]
      simp

theorem tokens_iterK (a n : ℕ) (φ : Formula) :
    (Formula.iterK a n φ).tokens = List.replicate n (.know, a, []) ++ φ.tokens := by
  induction n with
  | zero => simp
  | succ n ih => simp [Formula.tokens, List.replicate_succ, ih]

/-- Non-recursive linear-time implementation of `bigOrTokens` via `foldl`/`reverse`. -/
@[expose] def bigOrTokensRev (tss : List (List FormulaToken)) : List FormulaToken :=
  match tss.reverse with
  | [] => Formula.bot.tokens
  | last :: revInit =>
    revInit.foldl
      (fun acc ts => (.imp, 0, []) :: (.neg, 0, []) :: ts ++ acc) last

theorem bigOrTokensRev_eq (tss : List (List FormulaToken)) :
    bigOrTokensRev tss = bigOrTokens tss := by
  unfold bigOrTokensRev
  induction tss with
  | nil => rfl
  | cons ts rest ih =>
    cases rest with
    | nil => rfl
    | cons ts₂ rest₂ =>
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at ih ⊢
      cases hr : rest₂.reverse with
      | nil =>
        have hnil : rest₂ = [] := by
          have := congrArg List.reverse hr
          simpa using this
        subst hnil
        simp [bigOrTokens]
      | cons l ls =>
        simp only [hr, List.cons_append, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
        rw [ih]
        rfl

private theorem length_encList_mem_le_aux {α : Type} (enc : α ↪ List Bool) {a : α} {l : List α}
    (ha : a ∈ l) : (enc a).length ≤ (encList enc l).length := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp ha with rfl | hxs
    · omega
    · have := ih hxs; omega

@[fun_prop]
theorem computableInPolyTime_formula_bigAnd {fs : γ → List Formula}
    (hfs : ComputableInPolyTime fs encIn (encList encFormula)) :
    ComputableInPolyTime (fun x => Formula.bigAnd (fs x)) encIn encFormula := by
  refine computableInPolyTime_of_formulaTokens
    (l := fun x => bigAndTokensRev ((fs x).map Formula.tokens))
    ?_ (fun x => by rw [tokens_bigAnd, bigAndTokensRev_eq])
  have hmap : ComputableInPolyTime (fun x => (fs x).map Formula.tokens) encIn
      (encList (encList encFormulaToken)) := by
    have h1 : ComputableInPolyTime (fun l : List Formula => l.map Formula.tokens)
        (encList encFormula) (encList (encList encFormulaToken)) :=
      ComputableInPolyTime.of_eq fun l => by
        induction l with
        | nil => simp [encList_nil]
        | cons φ rest ih => simp [encList_cons, encFormula_apply, ih]
    exact h1.comp hfs
  have hrev : ComputableInPolyTime bigAndTokensRev (encList (encList encFormulaToken))
      (encList encFormulaToken) := by
    let step : List FormulaToken → List FormulaToken → List FormulaToken :=
      fun acc ts => (.neg, 0, []) :: (.imp, 0, []) :: ts ++ (.neg, 0, []) :: acc
    have hstep : ComputableInPolyTime
        (fun p : List FormulaToken × List FormulaToken => step p.1 p.2)
        (encPair (encList encFormulaToken) (encList encFormulaToken))
        (encList encFormulaToken) := by
      dsimp only [step]
      polytime
    let c0 : ℕ := 6 * (encFormulaToken (.neg, 0, [])).length +
      3 * (encFormulaToken (.imp, 0, [])).length + 20
    have hfold : ComputableInPolyTime (fun rev : List (List FormulaToken) =>
        rev.tail.foldl step (rev.headD []))
        (encList (encList encFormulaToken)) (encList encFormulaToken) := by
      refine ComputableInPolyTime.foldlWith_of_bounded_growth
        (par := fun _ => false) (list := List.tail) (init := fun rev => rev.headD [])
        (step := fun _ acc ts => step acc ts) (ComputableInPolyTime.const false)
        (by polytime) (by polytime)
        (hstep.comp ((ComputableInPolyTime.fst (encPair encBool (encList encFormulaToken))
          (encList encFormulaToken)).snd'.prod (ComputableInPolyTime.snd _ _)))
        (growth := fun rev => (encList (encList encFormulaToken) rev).length + c0)
        (PolyBounded.self.add (.const c0)) ?_
      intro rev acc ts hts
      have hts_mem : ts ∈ rev := List.mem_of_mem_tail hts
      have hts_le : (encList encFormulaToken ts).length ≤
          (encList (encList encFormulaToken) rev).length :=
        length_encList_mem_le_aux (encList encFormulaToken) hts_mem
      dsimp only [step, c0]
      have hlen1 : (encList encFormulaToken ((.neg, 0, []) :: (.imp, 0, []) ::
          ts ++ (.neg, 0, []) :: acc)).length =
          (encList encFormulaToken ([(.neg, 0, []), (.imp, 0, [])] ++
          ts ++ (.neg, 0, []) :: acc)).length := rfl
      rw [hlen1]
      simp only [encList_append, encList_cons, encList_nil, List.length_append, List.length_nil,
        length_frame]
      omega
    have hmain : ComputableInPolyTime (fun rev : List (List FormulaToken) =>
        if rev.isEmpty then Formula.top.tokens else rev.tail.foldl step (rev.headD []))
        (encList (encList encFormulaToken)) (encList encFormulaToken) := by
      polytime
    have hmain' : ComputableInPolyTime (fun rev : List (List FormulaToken) =>
        match rev with
        | [] => Formula.top.tokens
        | last :: revInit => revInit.foldl step last)
        (encList (encList encFormulaToken)) (encList encFormulaToken) :=
      hmain.of_enc_eq fun rev => by cases rev <;> rfl
    exact hmain'.comp (ComputableInPolyTime.listReverse (encList encFormulaToken))
  exact hrev.comp hmap

@[fun_prop]
theorem computableInPolyTime_formula_bigOr {fs : γ → List Formula}
    (hfs : ComputableInPolyTime fs encIn (encList encFormula)) :
    ComputableInPolyTime (fun x => Formula.bigOr (fs x)) encIn encFormula := by
  refine computableInPolyTime_of_formulaTokens
    (l := fun x => bigOrTokensRev ((fs x).map Formula.tokens))
    ?_ (fun x => by rw [tokens_bigOr, bigOrTokensRev_eq])
  have hmap : ComputableInPolyTime (fun x => (fs x).map Formula.tokens) encIn
      (encList (encList encFormulaToken)) := by
    have h1 : ComputableInPolyTime (fun l : List Formula => l.map Formula.tokens)
        (encList encFormula) (encList (encList encFormulaToken)) :=
      ComputableInPolyTime.of_eq fun l => by
        induction l with
        | nil => simp [encList_nil]
        | cons φ rest ih => simp [encList_cons, encFormula_apply, ih]
    exact h1.comp hfs
  have hrev : ComputableInPolyTime bigOrTokensRev (encList (encList encFormulaToken))
      (encList encFormulaToken) := by
    let step : List FormulaToken → List FormulaToken → List FormulaToken :=
      fun acc ts => (.imp, 0, []) :: (.neg, 0, []) :: ts ++ acc
    have hstep : ComputableInPolyTime
        (fun p : List FormulaToken × List FormulaToken => step p.1 p.2)
        (encPair (encList encFormulaToken) (encList encFormulaToken))
        (encList encFormulaToken) := by
      dsimp only [step]
      polytime
    let c0 : ℕ := 3 * (encFormulaToken (.neg, 0, [])).length +
      3 * (encFormulaToken (.imp, 0, [])).length + 20
    have hfold : ComputableInPolyTime (fun rev : List (List FormulaToken) =>
        rev.tail.foldl step (rev.headD []))
        (encList (encList encFormulaToken)) (encList encFormulaToken) := by
      refine ComputableInPolyTime.foldlWith_of_bounded_growth
        (par := fun _ => false) (list := List.tail) (init := fun rev => rev.headD [])
        (step := fun _ acc ts => step acc ts) (ComputableInPolyTime.const false)
        (by polytime) (by polytime)
        (hstep.comp ((ComputableInPolyTime.fst (encPair encBool (encList encFormulaToken))
          (encList encFormulaToken)).snd'.prod (ComputableInPolyTime.snd _ _)))
        (growth := fun rev => (encList (encList encFormulaToken) rev).length + c0)
        (PolyBounded.self.add (.const c0)) ?_
      intro rev acc ts hts
      have hts_mem : ts ∈ rev := List.mem_of_mem_tail hts
      have hts_le : (encList encFormulaToken ts).length ≤
          (encList (encList encFormulaToken) rev).length :=
        length_encList_mem_le_aux (encList encFormulaToken) hts_mem
      dsimp only [step, c0]
      have hlen1 : (encList encFormulaToken ((.imp, 0, []) :: (.neg, 0, []) :: ts ++ acc)).length =
          (encList encFormulaToken ([(.imp, 0, []), (.neg, 0, [])] ++ ts ++ acc)).length := rfl
      rw [hlen1]
      simp only [encList_append, encList_cons, encList_nil, List.length_append, List.length_nil,
        length_frame]
      omega
    have hmain : ComputableInPolyTime (fun rev : List (List FormulaToken) =>
        if rev.isEmpty then Formula.bot.tokens else rev.tail.foldl step (rev.headD []))
        (encList (encList encFormulaToken)) (encList encFormulaToken) := by
      polytime
    have hmain' : ComputableInPolyTime (fun rev : List (List FormulaToken) =>
        match rev with
        | [] => Formula.bot.tokens
        | last :: revInit => revInit.foldl step last)
        (encList (encList encFormulaToken)) (encList encFormulaToken) :=
      hmain.of_enc_eq fun rev => by cases rev <;> rfl
    exact hmain'.comp (ComputableInPolyTime.listReverse (encList encFormulaToken))
  exact hrev.comp hmap

@[fun_prop]
theorem computableInPolyTime_formula_iterK {a n : γ → ℕ} {φ : γ → Formula}
    (ha : ComputableInPolyTime a encIn encNat)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hφ : ComputableInPolyTime φ encIn encFormula) :
    ComputableInPolyTime (fun x => Formula.iterK (a x) (n x) (φ x)) encIn encFormula := by
  have htok : ComputableInPolyTime (fun x => ((.know, a x, []) : FormulaToken))
      encIn encFormulaToken := by polytime
  exact computableInPolyTime_of_formulaTokens
    (l := fun x => List.replicate (n x) (.know, a x, []) ++ (φ x).tokens)
    (by polytime) (fun x => tokens_iterK (a x) (n x) (φ x))

end FormulaPolyTime

/-! ### Finite weighted Kripke models and model-checking problem -/

/-- A finite weighted Kripke model on worlds `Fin (numWorlds + 1)` (`main.tex:793-801`).
The edge relation is symmetrized by union over both orientations `(u, v)` and `(v, u)`, and
every edge/capability/valuation entry is finite, so positivity and symmetry hold automatically. -/
@[ext]
structure FinModel where
  /-- One less than the number of worlds (`|W| = numWorlds + 1 ≥ 1`). -/
  numWorlds : ℕ
  /-- Finite list of edge entries `(u, v, S)`. -/
  edges : List (ℕ × ℕ × List ℕ)
  /-- Finite list of capability entries `(a, S)`. -/
  caps : List (ℕ × List ℕ)
  /-- Finite list of valuation entries `(w, ps)`. -/
  vals : List (ℕ × List ℕ)
  deriving DecidableEq, Repr, Inhabited

namespace FinModel

/-- Skills on the undirected pair `{u, v}` in `M`. -/
@[expose] def edgeSkills (M : FinModel) (u v : ℕ) : List ℕ :=
  (M.edges.filter fun e => (e.1 == u && e.2.1 == v) || (e.1 == v && e.2.1 == u)).flatMap
    fun e => e.2.2

/-- Skills assigned to agent `a` in `M`. -/
@[expose] def capSkills (M : FinModel) (a : ℕ) : List ℕ :=
  (M.caps.filter fun c => c.1 == a).flatMap fun c => c.2

/-- Atomic propositions true at world `w` in `M`. -/
@[expose] def valAtoms (M : FinModel) (w : ℕ) : List ℕ :=
  (M.vals.filter fun p => p.1 == w).flatMap fun p => p.2

theorem mem_edgeSkills_comm (M : FinModel) (u v s : ℕ) :
    s ∈ M.edgeSkills u v ↔ s ∈ M.edgeSkills v u := by
  simp only [edgeSkills, List.mem_flatMap, List.mem_filter, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq]
  constructor <;> rintro ⟨e, ⟨he, h⟩, hs⟩ <;> exact ⟨e, ⟨he, h.symm⟩, hs⟩

/-- Convert a finite model `M` to a genuine `WeightedModel (Fin (M.numWorlds + 1))`. -/
@[expose] def toWeightedModel (M : FinModel) : WeightedModel (Fin (M.numWorlds + 1)) where
  nonempty := ⟨⟨0, Nat.zero_lt_succ _⟩⟩
  E u v := {s | s ∈ M.edgeSkills u.1 v.1}
  C a := {s | s ∈ M.capSkills a}
  val w := {p | p ∈ M.valAtoms w.1}
  positivity u v h := by
    exfalso
    have hfin : ({s | s ∈ M.edgeSkills u.1 v.1} : Set ℕ).Finite :=
      (M.edgeSkills u.1 v.1).finite_toSet
    rw [h] at hfin
    exact Set.infinite_univ hfin
  symmetry u v := by
    ext s
    exact mem_edgeSkills_comm M u.1 v.1 s

/-- Convert a `FinModel` to a flat tuple for binary encoding. `numWorlds` is encoded in unary to
reflect `|W|` in Convention `sec:inputsize` (`main.tex:795`). -/
@[expose] def toTuple (M : FinModel) :
    ℕ × List (ℕ × ℕ × List ℕ) × List (ℕ × List ℕ) × List (ℕ × List ℕ) :=
  (M.numWorlds, M.edges, M.caps, M.vals)

theorem toTuple_injective : Function.Injective FinModel.toTuple := by
  intro a b h
  cases a; cases b
  simp only [toTuple, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  rfl

end FinModel

/-- Binary encoding of the flat tuple representation of `FinModel`. -/
abbrev encFinModelTuple :
    (ℕ × List (ℕ × ℕ × List ℕ) × List (ℕ × List ℕ) × List (ℕ × List ℕ)) ↪ List Bool :=
  encPair encUnary
    (encPair (encList (encPair encNat (encPair encNat (encList encNat))))
      (encPair (encList (encPair encNat (encList encNat)))
        (encList (encPair encNat (encList encNat)))))

/-- Binary encoding of `FinModel` with `numWorlds` in unary (`|W|`). -/
@[expose] def encFinModel : FinModel ↪ List Bool :=
  (⟨FinModel.toTuple, FinModel.toTuple_injective⟩ :
    FinModel ↪ ℕ × List (ℕ × ℕ × List ℕ) × List (ℕ × List ℕ) × List (ℕ × List ℕ)).trans
    encFinModelTuple

/-- A model-checking instance `(M, w, φ)`. -/
abbrev MCInstance := FinModel × ℕ × Formula

/-- Binary encoding of model-checking instances `(M, w, φ)`. -/
abbrev encMCInstance : MCInstance ↪ List Bool :=
  encPair encFinModel (encPair encNat encFormula)

/-- The model checking decision problem for the logic with feature mask `m` (`main.tex:778`). -/
@[expose] def ModelChecking (m : LangMask) : Set MCInstance :=
  {x | ∃ h : x.2.1 < x.1.numWorlds + 1,
    x.2.2.inLang m = true ∧ Models x.1.toWeightedModel ⟨x.2.1, h⟩ x.2.2}

theorem mem_ModelChecking {m : LangMask} {M : FinModel} {w : ℕ} {φ : Formula} :
    (M, w, φ) ∈ ModelChecking m ↔
      ∃ h : w < M.numWorlds + 1, φ.inLang m = true ∧ Models M.toWeightedModel ⟨w, h⟩ φ :=
  Iff.rfl

@[fun_prop]
theorem computableInPolyTime_finModel_toTuple :
    ComputableInPolyTime FinModel.toTuple encFinModel encFinModelTuple :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[fun_prop]
theorem computableInPolyTime_finModel_numWorlds :
    ComputableInPolyTime FinModel.numWorlds encFinModel encUnary :=
  (ComputableInPolyTime.fst encUnary _).comp computableInPolyTime_finModel_toTuple

@[fun_prop]
theorem computableInPolyTime_finModel_edges :
    ComputableInPolyTime FinModel.edges encFinModel
      (encList (encPair encNat (encPair encNat (encList encNat)))) :=
  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd encUnary _)).comp
    computableInPolyTime_finModel_toTuple

@[fun_prop]
theorem computableInPolyTime_finModel_caps :
    ComputableInPolyTime FinModel.caps encFinModel (encList (encPair encNat (encList encNat))) :=
  ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd encUnary _))).comp
    computableInPolyTime_finModel_toTuple

@[fun_prop]
theorem computableInPolyTime_finModel_vals :
    ComputableInPolyTime FinModel.vals encFinModel (encList (encPair encNat (encList encNat))) :=
  ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd encUnary _))).comp
    computableInPolyTime_finModel_toTuple

@[fun_prop]
theorem computableInPolyTime_finModel_mk {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {e : γ → List (ℕ × ℕ × List ℕ)}
    {c : γ → List (ℕ × List ℕ)} {v : γ → List (ℕ × List ℕ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (he : ComputableInPolyTime e encIn
      (encList (encPair encNat (encPair encNat (encList encNat)))))
    (hc : ComputableInPolyTime c encIn (encList (encPair encNat (encList encNat))))
    (hv : ComputableInPolyTime v encIn (encList (encPair encNat (encList encNat)))) :
    ComputableInPolyTime (fun x => FinModel.mk (n x) (e x) (c x) (v x)) encIn encFinModel :=
  (hn.prod (he.prod (hc.prod hv))).of_enc_eq fun _ => rfl

/-! ### Public equation and projection API -/

section EncodingAPI

theorem FormulaKind.toNat_def (k : FormulaKind) :
    k.toNat = match k with
      | .atom => 0 | .neg => 1 | .imp => 2 | .know => 3 | .common => 4 | .distrib => 5
      | .every => 6 | .field => 7 | .upskill => 8 | .downskill => 9 | .reskill => 10
      | .learn => 11 | .boxPlus => 12 | .boxMinus => 13 | .boxReskill => 14 | .univ => 15 := by
  cases k <;> rfl

theorem FormulaKind.allowed_def (m : LangMask) (k : FormulaKind) :
    k.allowed m = match k with
      | .atom | .neg | .imp | .know => true
      | .common => m.hasC | .distrib => m.hasD | .every => m.hasE | .field => m.hasF
      | .upskill => m.hasUp | .downskill => m.hasDown | .reskill => m.hasReskill
      | .learn => m.hasLearn | .boxPlus => m.hasBoxPlus | .boxMinus => m.hasBoxMinus
      | .boxReskill => m.hasBoxReskill | .univ => m.hasU := by
  cases k <;> rfl

theorem encFormulaKind_apply (k : FormulaKind) : encFormulaKind k = encUnary k.toNat := rfl

theorem encFormulaToken_def :
    encFormulaToken = encPair encFormulaKind (encPair encNat (encList encNat)) := rfl

namespace Formula

@[simp] theorem tokens_atom (p : ℕ) : (atom p).tokens = [(.atom, p, [])] := rfl
@[simp] theorem tokens_neg (ψ : Formula) : (neg ψ).tokens = (.neg, 0, []) :: ψ.tokens := rfl
@[simp] theorem tokens_imp (ψ χ : Formula) :
    (imp ψ χ).tokens = (.imp, 0, []) :: (ψ.tokens ++ χ.tokens) := rfl
@[simp] theorem tokens_know (a : ℕ) (ψ : Formula) :
    (know a ψ).tokens = (.know, a, []) :: ψ.tokens := rfl
@[simp] theorem tokens_common (G : AgentGroup) (ψ : Formula) :
    (common G ψ).tokens = (.common, G.1, G.2) :: ψ.tokens := rfl
@[simp] theorem tokens_distrib (G : AgentGroup) (ψ : Formula) :
    (distrib G ψ).tokens = (.distrib, G.1, G.2) :: ψ.tokens := rfl
@[simp] theorem tokens_every (G : AgentGroup) (ψ : Formula) :
    (every G ψ).tokens = (.every, G.1, G.2) :: ψ.tokens := rfl
@[simp] theorem tokens_field (G : AgentGroup) (ψ : Formula) :
    (field G ψ).tokens = (.field, G.1, G.2) :: ψ.tokens := rfl
@[simp] theorem tokens_upskill (S : List ℕ) (a : ℕ) (ψ : Formula) :
    (upskill S a ψ).tokens = (.upskill, a, S) :: ψ.tokens := rfl
@[simp] theorem tokens_downskill (S : List ℕ) (a : ℕ) (ψ : Formula) :
    (downskill S a ψ).tokens = (.downskill, a, S) :: ψ.tokens := rfl
@[simp] theorem tokens_reskill (S : List ℕ) (a : ℕ) (ψ : Formula) :
    (reskill S a ψ).tokens = (.reskill, a, S) :: ψ.tokens := rfl
@[simp] theorem tokens_learn (b a : ℕ) (ψ : Formula) :
    (learn b a ψ).tokens = (.learn, a, [b]) :: ψ.tokens := rfl
@[simp] theorem tokens_boxPlus (a : ℕ) (ψ : Formula) :
    (boxPlus a ψ).tokens = (.boxPlus, a, []) :: ψ.tokens := rfl
@[simp] theorem tokens_boxMinus (a : ℕ) (ψ : Formula) :
    (boxMinus a ψ).tokens = (.boxMinus, a, []) :: ψ.tokens := rfl
@[simp] theorem tokens_boxReskill (a : ℕ) (ψ : Formula) :
    (boxReskill a ψ).tokens = (.boxReskill, a, []) :: ψ.tokens := rfl
@[simp] theorem tokens_univ (ψ : Formula) : (univ ψ).tokens = (.univ, 0, []) :: ψ.tokens := rfl

end Formula

namespace FinModel

theorem edgeSkills_def (M : FinModel) (u v : ℕ) :
    M.edgeSkills u v =
      (M.edges.filter fun e => (e.1 == u && e.2.1 == v) || (e.1 == v && e.2.1 == u)).flatMap
        fun e => e.2.2 := rfl

theorem capSkills_def (M : FinModel) (a : ℕ) :
    M.capSkills a = (M.caps.filter fun c => c.1 == a).flatMap fun c => c.2 := rfl

theorem valAtoms_def (M : FinModel) (w : ℕ) :
    M.valAtoms w = (M.vals.filter fun p => p.1 == w).flatMap fun p => p.2 := rfl

@[simp] theorem toWeightedModel_E (M : FinModel) (u v : Fin (M.numWorlds + 1)) :
    M.toWeightedModel.E u v = {s | s ∈ M.edgeSkills u.1 v.1} := rfl

@[simp] theorem toWeightedModel_C (M : FinModel) (a : ℕ) :
    M.toWeightedModel.C a = {s | s ∈ M.capSkills a} := rfl

@[simp] theorem toWeightedModel_val (M : FinModel) (w : Fin (M.numWorlds + 1)) :
    M.toWeightedModel.val w = {p | p ∈ M.valAtoms w.1} := rfl

end FinModel

end EncodingAPI

end Papers.arxiv_2504_01733
