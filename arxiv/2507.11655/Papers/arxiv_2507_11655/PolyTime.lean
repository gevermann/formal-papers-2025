module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohimenul Kabir, Supratik Chakraborty,
   Kuldeep S Meel, "Counting Answer Sets of Disjunctive Answer Set Programs", arXiv:2507.11655,
   https://arxiv.org/abs/2507.11655. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Logics.Propositional.CNF.Encoding
public import Papers.arxiv_2507_11655.Counting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-!
# Polynomial-Time Computability and Subtractive Reduction (Theorem 1)

This module proves the polynomial-time computability part of **Theorem 1** (`theorem:counting`,
`main.tex` L676–687) and the **subtractive reduction** (Section 2, L367–376; Section 4, L690–693)
using multi-tape Turing machines (`Turing.MultiTapeTM.ComputableInPolyTime`) from `CslibFrontier`.

## Main definitions

* `PropToken`, `propToTokens`, `encProposition`: canonical Polish prefix encoding of
  `Cslib.Logic.PL.Proposition`.
* `encRule`, `encProgram`, `encCopyVar`, `encSurplusVar`: canonical framed encodings of rules,
  programs, and copy/surplus variable spaces.
* `IsSubtractiveReduction`: Durand–Hermann–Kolaitis (2005) strong subtractive reduction between
  counting problems (Section 2).

## Main results

* `theorem_phi1_computableInPolyTime`: `φ₁ = Comp(P)` is computable in polynomial time.
* `theorem_phi2_computableInPolyTime`: `φ₂(at(P), CV', CV⋆)` is computable in polynomial time.
* `theorem_projectionList_computableInPolyTime`: `X = CV' ∪ CV⋆` is computable in polynomial time.
* `theorem_counting_full`: complete statement of **Theorem 1** combining the exact counting
  identity `|AS(P)| = #φ₁ - #∃ X φ₂` with polynomial-time computability of both `φ₁` and `φ₂`.
* `theorem_subtractive_reduction`: disjunctive answer set counting strongly reduces to projected
  propositional model counting via a subtractive reduction.
-/

public section

namespace Papers.arxiv_2507_11655

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### Canonical Prefix Encoding of `Proposition` and Framed Encodings of ASP Programs -/

section Encodings

variable {V W : Type*}

/-- Prefix-notation token for encoding `Cslib.Logic.PL.Proposition V`:
binary connectives (`and`, `or`, `imp`) live in `Bool × Bool`, while `falsum` (`none`) and atoms
(`some x`) live in `Option V`. -/
abbrev PropToken (V : Type*) : Type _ :=
  (Bool × Bool) ⊕ Option V

/-- Token tag for conjunction. -/
@[expose] def tokAnd : PropToken V := .inl (false, false)

/-- Token tag for disjunction. -/
@[expose] def tokOr : PropToken V := .inl (false, true)

/-- Token tag for implication. -/
@[expose] def tokImp : PropToken V := .inl (true, false)

/-- Prefix (Polish) serialization of a `Proposition V`. -/
@[expose] def propToTokens : Proposition V → List (PropToken V)
  | .atom x => [.inr (some x)]
  | .falsum => [.inr none]
  | .and a b => tokAnd :: (propToTokens a ++ propToTokens b)
  | .or a b => tokOr :: (propToTokens a ++ propToTokens b)
  | .imp a b => tokImp :: (propToTokens a ++ propToTokens b)

/-- Prefix serialization is prefix-free (unique parsing with arbitrary trailing tokens). -/
theorem propToTokens_append_inj :
    ∀ {a b : Proposition V} {r₁ r₂ : List (PropToken V)},
      propToTokens a ++ r₁ = propToTokens b ++ r₂ → a = b ∧ r₁ = r₂ := by
  intro a
  induction a with
  | atom x =>
    intro b r₁ r₂ h
    cases b <;> simp only [propToTokens, tokAnd, tokOr, tokImp, List.cons_append, List.nil_append,
      List.cons.injEq, Sum.inr.injEq, Option.some.injEq, reduceCtorEq, false_and] at h
    exact ⟨congrArg Proposition.atom h.1, h.2⟩
  | falsum =>
    intro b r₁ r₂ h
    cases b <;> simp only [propToTokens, tokAnd, tokOr, tokImp, List.cons_append, List.nil_append,
      List.cons.injEq, Sum.inr.injEq, reduceCtorEq, true_and, false_and] at h
    exact ⟨rfl, h⟩
  | and a₁ a₂ ih₁ ih₂ =>
    intro b r₁ r₂ h
    cases b <;> simp only [propToTokens, tokAnd, tokOr, tokImp, List.cons_append, List.cons.injEq,
      Sum.inl.injEq, Prod.mk.injEq, Bool.false_eq_true, reduceCtorEq,
      true_and, false_and, and_false] at h
    rename_i b₁ b₂
    have h1 := ih₁ (by simpa only [List.append_assoc] using h)
    have h2 := ih₂ h1.2
    exact ⟨by rw [h1.1, h2.1], h2.2⟩
  | or a₁ a₂ ih₁ ih₂ =>
    intro b r₁ r₂ h
    cases b <;> simp only [propToTokens, tokAnd, tokOr, tokImp, List.cons_append, List.cons.injEq,
      Sum.inl.injEq, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, reduceCtorEq,
      and_self, true_and, false_and, and_false] at h
    rename_i b₁ b₂
    have h1 := ih₁ (by simpa only [List.append_assoc] using h)
    have h2 := ih₂ h1.2
    exact ⟨by rw [h1.1, h2.1], h2.2⟩
  | imp a₁ a₂ ih₁ ih₂ =>
    intro b r₁ r₂ h
    cases b <;> simp only [propToTokens, tokAnd, tokOr, tokImp, List.cons_append, List.cons.injEq,
      Sum.inl.injEq, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, reduceCtorEq,
      and_self, true_and, false_and] at h
    rename_i b₁ b₂
    have h1 := ih₁ (by simpa only [List.append_assoc] using h)
    have h2 := ih₂ h1.2
    exact ⟨by rw [h1.1, h2.1], h2.2⟩

/-- `propToTokens` is injective. -/
theorem propToTokens_injective : Function.Injective (propToTokens (V := V)) := fun a b h =>
  (propToTokens_append_inj (r₁ := []) (r₂ := []) (by simpa using h)).1

/-- Token encoding induced by a variable encoding `encV`. -/
@[expose] def encPropToken (encV : V ↪ List Bool) : PropToken V ↪ List Bool :=
  encSum (encPair encBool encBool) (encOption encV)

/-- Canonical bit-string encoding of `Proposition V` via Polish prefix tokens. -/
@[expose] def encProposition (encV : V ↪ List Bool) : Proposition V ↪ List Bool :=
  ⟨fun φ => encList (encPropToken encV) (propToTokens φ),
    (encList (encPropToken encV)).injective.comp propToTokens_injective⟩

/-- Canonical bit-string encoding of a disjunctive ASP `Rule V`. -/
@[expose] def encRule (encV : V ↪ List Bool) : Rule V ↪ List Bool :=
  ⟨fun r => encPair (encList encV) (encPair (encList encV) (encList encV))
      (r.head, r.posBody, r.negBody), by
    intro r₁ r₂ h
    have heq := (encPair (encList encV) (encPair (encList encV) (encList encV))).injective h
    simp only [Prod.mk.injEq] at heq
    exact Rule.ext heq.1 heq.2.1 heq.2.2⟩

/-- Canonical bit-string encoding of a disjunctive ASP `Program V`. -/
@[expose] def encProgram (encV : V ↪ List Bool) : Program V ↪ List Bool :=
  ⟨fun P => encList (encRule encV) P.rules, by
    intro P₁ P₂ h
    exact Program.ext ((encList (encRule encV)).injective h)⟩

/-- Canonical bit-string encoding of `CopyVar V`. -/
@[expose] def encCopyVar (encV : V ↪ List Bool) : Program.CopyVar V ↪ List Bool :=
  ⟨fun v => encSum encV encV (match v with | .orig x => .inl x | .copy x => .inr x), by
    intro v₁ v₂ h
    have heq := (encSum encV encV).injective h
    cases v₁ <;> cases v₂ <;> simp_all⟩

/-- Canonical bit-string encoding of `SurplusVar V`. -/
@[expose] def encSurplusVar (encV : V ↪ List Bool) : Program.SurplusVar V ↪ List Bool :=
  ⟨fun v => encSum encV (encSum encV encV)
      (match v with
       | .orig x => .inl x
       | .copyPrime x => .inr (.inl x)
       | .copyStar x => .inr (.inr x)), by
    intro v₁ v₂ h
    have heq := (encSum encV (encSum encV encV)).injective h
    cases v₁ <;> cases v₂ <;> simp_all⟩

/-- Token-level flattening identity for `bigAnd`. -/
private theorem propToTokens_bigAnd (fs : List (Proposition V)) :
    propToTokens (bigAnd fs) =
      (fs.flatMap fun φ => tokAnd :: propToTokens φ) ++ propToTokens propTop := by
  induction fs with
  | nil => rfl
  | cons φ rest ih =>
    simp [propToTokens, ih, List.append_assoc]

/-- Token-level flattening identity for `bigOr`. -/
private theorem propToTokens_bigOr (fs : List (Proposition V)) :
    propToTokens (bigOr fs) =
      (fs.flatMap fun φ => tokOr :: propToTokens φ) ++ [.inr none] := by
  induction fs with
  | nil => rfl
  | cons φ rest ih =>
    simp [propToTokens, ih, List.append_assoc]

/-- Token-level map identity for `propRelabel`. -/
private def tokenMap (f : V → W) : PropToken V → PropToken W
  | .inl op => .inl op
  | .inr none => .inr none
  | .inr (some x) => .inr (some (f x))

private theorem propToTokens_propRelabel (f : V → W) (φ : Proposition V) :
    propToTokens (propRelabel f φ) = (propToTokens φ).map (tokenMap f) := by
  induction φ with
  | atom x => rfl
  | falsum => rfl
  | and a b iha ihb => simp [propToTokens, tokenMap, tokAnd, iha, ihb]
  | or a b iha ihb => simp [propToTokens, tokenMap, tokOr, iha, ihb]
  | imp a b iha ihb => simp [propToTokens, tokenMap, tokImp, iha, ihb]

end Encodings

/-! ### Polynomial-Time Combinators for Propositions and ASP Programs -/

section PolyTimeProofs

variable {V W α : Type} {encV : V ↪ List Bool} {encW : W ↪ List Bool} {encA : α ↪ List Bool}

private theorem of_propToTokens {f : α → Proposition V}
    (h : ComputableInPolyTime (fun x => propToTokens (f x)) encA
      (encList (encPropToken encV))) :
    ComputableInPolyTime f encA (encProposition encV) := by
  obtain ⟨t, s, ht, hs, k, S, hfin, tm, htm⟩ := h
  exact ⟨t, s, ht, hs, k, S, hfin, tm, htm⟩

private theorem to_propToTokens {f : α → Proposition V}
    (h : ComputableInPolyTime f encA (encProposition encV)) :
    ComputableInPolyTime (fun x => propToTokens (f x)) encA
      (encList (encPropToken encV)) := by
  obtain ⟨t, s, ht, hs, k, S, hfin, tm, htm⟩ := h
  exact ⟨t, s, ht, hs, k, S, hfin, tm, htm⟩

private theorem computableInPolyTime_propAtom (encV : V ↪ List Bool) :
    ComputableInPolyTime (Proposition.atom (Atom := V)) encV (encProposition encV) := by
  apply of_propToTokens
  have htok : ComputableInPolyTime (fun x : V => (Sum.inr (some x) : PropToken V))
      encV (encPropToken encV) :=
    (sumInr (encPair encBool encBool) (encOption encV)).comp (optionSome encV)
  have hnil : ComputableInPolyTime (fun _ : V => ([] : List (PropToken V)))
      encV (encList (encPropToken encV)) := const []
  exact (cons (encPropToken encV)).comp (htok.prod hnil)

private theorem computableInPolyTime_propNot (encV : V ↪ List Bool) :
    ComputableInPolyTime (propNot (V := V)) (encProposition encV) (encProposition encV) := by
  apply of_propToTokens
  have htoks : ComputableInPolyTime (propToTokens (V := V))
      (encProposition encV) (encList (encPropToken encV)) := to_propToTokens id'
  have hnil : ComputableInPolyTime (fun _ : Proposition V => ([Sum.inr none] : List (PropToken V)))
      (encProposition encV) (encList (encPropToken encV)) :=
    const ([Sum.inr none] : List (PropToken V))
  have happ : ComputableInPolyTime (fun φ : Proposition V => propToTokens φ ++ [Sum.inr none])
      (encProposition encV) (encList (encPropToken encV)) :=
    (listAppend (encPropToken encV)).comp (htoks.prod hnil)
  have htag : ComputableInPolyTime (fun _ : Proposition V => (tokImp : PropToken V))
      (encProposition encV) (encPropToken encV) := const tokImp
  exact (cons (encPropToken encV)).comp (htag.prod happ)

private theorem computableInPolyTime_propBin
    (op : Proposition V → Proposition V → Proposition V) (tok : PropToken V)
    (htok : ∀ a b, propToTokens (op a b) = tok :: (propToTokens a ++ propToTokens b))
    (encV : V ↪ List Bool) :
    ComputableInPolyTime (fun p : Proposition V × Proposition V => op p.1 p.2)
      (encPair (encProposition encV) (encProposition encV)) (encProposition encV) := by
  apply of_propToTokens
  have h1 : ComputableInPolyTime (fun p : Proposition V × Proposition V => propToTokens p.1)
      (encPair (encProposition encV) (encProposition encV)) (encList (encPropToken encV)) :=
    to_propToTokens (fst (encProposition encV) (encProposition encV))
  have h2 : ComputableInPolyTime (fun p : Proposition V × Proposition V => propToTokens p.2)
      (encPair (encProposition encV) (encProposition encV)) (encList (encPropToken encV)) :=
    to_propToTokens (snd (encProposition encV) (encProposition encV))
  have happ := (listAppend (encPropToken encV)).comp (h1.prod h2)
  have htag : ComputableInPolyTime (fun _ : Proposition V × Proposition V => tok)
      (encPair (encProposition encV) (encProposition encV)) (encPropToken encV) := const tok
  have hcons := (cons (encPropToken encV)).comp (htag.prod happ)
  simpa only [htok, Function.comp_def] using hcons

private theorem computableInPolyTime_propAnd (encV : V ↪ List Bool) :
    ComputableInPolyTime (fun p : Proposition V × Proposition V => Proposition.and p.1 p.2)
      (encPair (encProposition encV) (encProposition encV)) (encProposition encV) :=
  computableInPolyTime_propBin Proposition.and tokAnd (fun _ _ => rfl) encV

private theorem computableInPolyTime_propAnd_apply {f g : α → Proposition V}
    (hf : ComputableInPolyTime f encA (encProposition encV))
    (hg : ComputableInPolyTime g encA (encProposition encV)) :
    ComputableInPolyTime (fun x => Proposition.and (f x) (g x)) encA (encProposition encV) :=
  (computableInPolyTime_propAnd encV).comp' (hf.prod hg)

private theorem computableInPolyTime_propImp (encV : V ↪ List Bool) :
    ComputableInPolyTime (fun p : Proposition V × Proposition V => Proposition.imp p.1 p.2)
      (encPair (encProposition encV) (encProposition encV)) (encProposition encV) :=
  computableInPolyTime_propBin Proposition.imp tokImp (fun _ _ => rfl) encV

private theorem computableInPolyTime_propImp_apply {f g : α → Proposition V}
    (hf : ComputableInPolyTime f encA (encProposition encV))
    (hg : ComputableInPolyTime g encA (encProposition encV)) :
    ComputableInPolyTime (fun x => Proposition.imp (f x) (g x)) encA (encProposition encV) :=
  (computableInPolyTime_propImp encV).comp' (hf.prod hg)

private theorem computableInPolyTime_append_apply {β : Type} {encB : β ↪ List Bool}
    {f g : α → List β}
    (hf : ComputableInPolyTime f encA (encList encB))
    (hg : ComputableInPolyTime g encA (encList encB)) :
    ComputableInPolyTime (fun x => f x ++ g x) encA (encList encB) :=
  (listAppend encB).comp' (hf.prod hg)

private theorem computableInPolyTime_bigAnd (encV : V ↪ List Bool) :
    ComputableInPolyTime (bigAnd (V := V))
      (encList (encProposition encV)) (encProposition encV) := by
  apply of_propToTokens
  have hflat : ComputableInPolyTime
      (fun fs : List (Proposition V) => fs.flatMap fun φ => tokAnd :: propToTokens φ)
      (encList (encProposition encV)) (encList (encPropToken encV)) := by
    refine flatMapWithInput id' ?_
    have h2 : ComputableInPolyTime
        (fun p : List (Proposition V) × Proposition V => propToTokens p.2)
        (encPair (encList (encProposition encV)) (encProposition encV))
        (encList (encPropToken encV)) :=
      to_propToTokens (snd (encList (encProposition encV)) (encProposition encV))
    have htag : ComputableInPolyTime
        (fun _ : List (Proposition V) × Proposition V => (tokAnd : PropToken V))
        (encPair (encList (encProposition encV)) (encProposition encV))
        (encPropToken encV) := const tokAnd
    exact (cons (encPropToken encV)).comp (htag.prod h2)
  have htop : ComputableInPolyTime
      (fun _ : List (Proposition V) => propToTokens (propTop (V := V)))
      (encList (encProposition encV)) (encList (encPropToken encV)) :=
    const (propToTokens propTop)
  have happ := (listAppend (encPropToken encV)).comp (hflat.prod htop)
  simpa only [propToTokens_bigAnd, Function.comp_def] using happ

private theorem computableInPolyTime_bigOr (encV : V ↪ List Bool) :
    ComputableInPolyTime (bigOr (V := V))
      (encList (encProposition encV)) (encProposition encV) := by
  apply of_propToTokens
  have hflat : ComputableInPolyTime
      (fun fs : List (Proposition V) => fs.flatMap fun φ => tokOr :: propToTokens φ)
      (encList (encProposition encV)) (encList (encPropToken encV)) := by
    refine flatMapWithInput id' ?_
    have h2 : ComputableInPolyTime
        (fun p : List (Proposition V) × Proposition V => propToTokens p.2)
        (encPair (encList (encProposition encV)) (encProposition encV))
        (encList (encPropToken encV)) :=
      to_propToTokens (snd (encList (encProposition encV)) (encProposition encV))
    have htag : ComputableInPolyTime
        (fun _ : List (Proposition V) × Proposition V => (tokOr : PropToken V))
        (encPair (encList (encProposition encV)) (encProposition encV))
        (encPropToken encV) := const tokOr
    exact (cons (encPropToken encV)).comp (htag.prod h2)
  have hbot : ComputableInPolyTime
      (fun _ : List (Proposition V) => ([Sum.inr none] : List (PropToken V)))
      (encList (encProposition encV)) (encList (encPropToken encV)) :=
    const ([Sum.inr none] : List (PropToken V))
  have happ := (listAppend (encPropToken encV)).comp (hflat.prod hbot)
  simpa only [propToTokens_bigOr, Function.comp_def] using happ

private theorem computableInPolyTime_propRelabel {f : V → W}
    (hf : ComputableInPolyTime f encV encW) :
    ComputableInPolyTime (propRelabel f) (encProposition encV) (encProposition encW) := by
  apply of_propToTokens
  have htok : ComputableInPolyTime (tokenMap f) (encPropToken encV) (encPropToken encW) := by
    have hleft : ComputableInPolyTime (fun p : Bool × Bool => (Sum.inl p : PropToken W))
        (encPair encBool encBool) (encPropToken encW) :=
      sumInl (encPair encBool encBool) (encOption encW)
    have hopt : ComputableInPolyTime
        (fun o : Option V => o.elim (none : Option W) fun x => some (f x))
        (encOption encV) (encOption encW) :=
      optionElimWithInput id' (const none)
        ((optionSome encW).comp (hf.comp (snd (encOption encV) encV)))
    have hright : ComputableInPolyTime
        (fun o : Option V =>
          (Sum.inr (o.elim (none : Option W) fun x => some (f x)) : PropToken W))
        (encOption encV) (encPropToken encW) :=
      (sumInr (encPair encBool encBool) (encOption encW)).comp hopt
    have hsum := sumElim hleft hright
    have heq : Sum.elim (fun p : Bool × Bool => (Sum.inl p : PropToken W))
        (fun o : Option V =>
          (Sum.inr (o.elim (none : Option W) fun x => some (f x)) : PropToken W)) =
        tokenMap f := by
      funext t
      rcases t with op | o
      · rfl
      · cases o <;> rfl
    rwa [heq] at hsum
  have hmap := (map htok).comp (to_propToTokens id')
  simpa only [Function.comp_def, propToTokens_propRelabel] using hmap

private theorem computableInPolyTime_litToProp (encV : V ↪ List Bool) :
    ComputableInPolyTime (litToProp (V := V))
      (encPair encV encBool) (encProposition encV) := by
  have hcond : ComputableInPolyTime (fun l : Literal V => l.2)
      (encPair encV encBool) encBool := snd encV encBool
  have ht : ComputableInPolyTime (fun l : Literal V => Proposition.atom l.1)
      (encPair encV encBool) (encProposition encV) :=
    (computableInPolyTime_propAtom encV).comp (fst encV encBool)
  have hf : ComputableInPolyTime (fun l : Literal V => propNot (.atom l.1))
      (encPair encV encBool) (encProposition encV) :=
    (computableInPolyTime_propNot encV).comp ht
  exact hcond.ite ht hf

private theorem computableInPolyTime_clauseToProp (encV : V ↪ List Bool) :
    ComputableInPolyTime (clauseToProp (V := V))
      (encClause encV) (encProposition encV) :=
  (computableInPolyTime_bigOr encV).comp (map (computableInPolyTime_litToProp encV))

private theorem computableInPolyTime_cnfToProp (encV : V ↪ List Bool) :
    ComputableInPolyTime (cnfToProp (V := V))
      (encCNFOver encV) (encProposition encV) :=
  (computableInPolyTime_bigAnd encV).comp (map (computableInPolyTime_clauseToProp encV))

/-! ### Rule and Program Projections and Atom Enumeration -/

private theorem computableInPolyTime_rule_head (encV : V ↪ List Bool) :
    ComputableInPolyTime (Rule.head (V := V)) (encRule encV) (encList encV) := by
  have h : ComputableInPolyTime
      (fun r : Rule V => (r.head, r.posBody, r.negBody))
      (encRule encV) (encPair (encList encV) (encPair (encList encV) (encList encV))) :=
    of_eq fun _ => rfl
  exact (fst (encList encV) (encPair (encList encV) (encList encV))).comp h

private theorem computableInPolyTime_rule_posBody (encV : V ↪ List Bool) :
    ComputableInPolyTime (Rule.posBody (V := V)) (encRule encV) (encList encV) := by
  have h : ComputableInPolyTime
      (fun r : Rule V => (r.head, r.posBody, r.negBody))
      (encRule encV) (encPair (encList encV) (encPair (encList encV) (encList encV))) :=
    of_eq fun _ => rfl
  exact (fst (encList encV) (encList encV)).comp
    ((snd (encList encV) (encPair (encList encV) (encList encV))).comp h)

private theorem computableInPolyTime_rule_negBody (encV : V ↪ List Bool) :
    ComputableInPolyTime (Rule.negBody (V := V)) (encRule encV) (encList encV) := by
  have h : ComputableInPolyTime
      (fun r : Rule V => (r.head, r.posBody, r.negBody))
      (encRule encV) (encPair (encList encV) (encPair (encList encV) (encList encV))) :=
    of_eq fun _ => rfl
  exact (snd (encList encV) (encList encV)).comp
    ((snd (encList encV) (encPair (encList encV) (encList encV))).comp h)

private theorem computableInPolyTime_program_rules (encV : V ↪ List Bool) :
    ComputableInPolyTime (Program.rules (V := V)) (encProgram encV) (encList (encRule encV)) :=
  of_eq fun _ => rfl

private theorem computableInPolyTime_rule_atoms (encV : V ↪ List Bool) :
    ComputableInPolyTime (Rule.atoms (V := V)) (encRule encV) (encList encV) := by
  have h1 := (listAppend encV).comp
    ((computableInPolyTime_rule_head encV).prod (computableInPolyTime_rule_posBody encV))
  exact (listAppend encV).comp (h1.prod (computableInPolyTime_rule_negBody encV))

private theorem computableInPolyTime_rawAtoms (encV : V ↪ List Bool) :
    ComputableInPolyTime (Program.rawAtoms (V := V)) (encProgram encV) (encList encV) :=
  flatMapWithInput (computableInPolyTime_program_rules encV)
    ((computableInPolyTime_rule_atoms encV).comp (snd (encProgram encV) (encRule encV)))

/-- Listing the distinct atoms `at(P)` is polynomial-time. -/
theorem computableInPolyTime_atomList [DecidableEq V] (encV : V ↪ List Bool) :
    ComputableInPolyTime (Program.atomList (V := V)) (encProgram encV) (encList encV) := by
  have hraw := computableInPolyTime_rawAtoms encV
  have hzip := (zipIdx encV).comp hraw
  have hrep : ComputableInPolyTime
      (fun P : Program V => List.replicate P.rawAtoms.length true) (encProgram encV) encBits :=
    (of_eq (f := fun n => List.replicate n true) (encIn := encUnary)
      (encOut := encBits) fun _ => rfl).comp ((length_list encV).comp hraw)
  have hindex := snd (encProgram encV) (encPair encV encUnary)
  have hfirst := idxOfWithInput (hraw.comp (fst _ _)) hindex.fst'
  have htest := bool_and'
    (bitsGetDWithInput (hrep.comp (fst _ _)) hindex.snd' false)
    (decide_eq' hfirst hindex.snd')
  exact (map (fst encV encUnary)).comp (filterWithInput hzip htest)

/-! ### Polynomial-Time Computation of Loop Atoms `LA(P)` -/

private theorem computableInPolyTime_adjBool [DecidableEq V] (encV : V ↪ List Bool) :
    ComputableInPolyTime (fun p : (Program V × V) × V => p.1.1.adjBool p.1.2 p.2)
      (encPair (encPair (encProgram encV) encV) encV) encBool := by
  have hrules : ComputableInPolyTime (fun p : (Program V × V) × V => p.1.1.rules)
      (encPair (encPair (encProgram encV) encV) encV) (encList (encRule encV)) :=
    (computableInPolyTime_program_rules encV).comp
      ((fst (encProgram encV) encV).comp (fst (encPair (encProgram encV) encV) encV))
  refine anyWithInput hrules ?_
  have hr := snd (encPair (encPair (encProgram encV) encV) encV) (encRule encV)
  have hhead := (computableInPolyTime_rule_head encV).comp hr
  have hpos := (computableInPolyTime_rule_posBody encV).comp hr
  have hy := (snd (encProgram encV) encV).comp
    ((fst (encPair (encProgram encV) encV) encV).comp
      (fst (encPair (encPair (encProgram encV) encV) encV) (encRule encV)))
  have hx := (snd (encPair (encProgram encV) encV) encV).comp
    (fst (encPair (encPair (encProgram encV) encV) encV) (encRule encV))
  exact bool_and' (decide_mem hhead hy) (decide_mem hpos hx)

private theorem computableInPolyTime_initReached [DecidableEq V] (encV : V ↪ List Bool) :
    ComputableInPolyTime (fun p : Program V × V => p.1.initReached p.1.atomList p.2)
      (encPair (encProgram encV) encV) encBits := by
  have hvs : ComputableInPolyTime (fun p : Program V × V => p.1.atomList)
      (encPair (encProgram encV) encV) (encList encV) :=
    (computableInPolyTime_atomList encV).comp (fst (encProgram encV) encV)
  have hmap : ComputableInPolyTime
      (fun p : Program V × V => p.1.atomList.map fun y => p.1.adjBool p.2 y)
      (encPair (encProgram encV) encV) (encList encBool) :=
    mapWith (computableInPolyTime_adjBool encV) id' hvs
  exact (bits_encList_polyTime encBool).2.comp hmap

private theorem computableInPolyTime_stepReached [DecidableEq V] (encV : V ↪ List Bool) :
    ComputableInPolyTime
      (fun p : ((Program V × List V) × List Bool) × V => p.1.1.1.stepReached p.1.1.2 p.1.2)
      (encPair (encPair (encPair (encProgram encV) (encList encV)) encBits) encV) encBits := by
  let encS := encPair (encPair (encProgram encV) (encList encV)) encBits
  have hP : ComputableInPolyTime (fun q : (Program V × List V) × List Bool => q.1.1)
      encS (encProgram encV) :=
    (fst (encProgram encV) (encList encV)).comp
      (fst (encPair (encProgram encV) (encList encV)) encBits)
  have hvs : ComputableInPolyTime (fun q : (Program V × List V) × List Bool => q.1.2)
      encS (encList encV) :=
    (snd (encProgram encV) (encList encV)).comp
      (fst (encPair (encProgram encV) (encList encV)) encBits)
  have hreached : ComputableInPolyTime (fun q : (Program V × List V) × List Bool => q.2)
      encS (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp (snd (encPair (encProgram encV) (encList encV)) encBits)
  have hzip : ComputableInPolyTime
      (fun q : (Program V × List V) × List Bool => q.1.2.zip q.2)
      encS (encList (encPair encV encBool)) :=
    (zip encV encBool).comp (hvs.prod hreached)
  have hinner : ComputableInPolyTime
      (fun r : ((Program V × List V) × List Bool) × (V × Bool) =>
        r.2.2 || ((r.1.1.2.zip r.1.2).any fun p => p.2 && r.1.1.1.adjBool p.1 r.2.1))
      (encPair encS (encPair encV encBool)) encBool := by
    have hq2 := (snd encV encBool).comp (snd encS (encPair encV encBool))
    have hany : ComputableInPolyTime
        (fun r : ((Program V × List V) × List Bool) × (V × Bool) =>
          (r.1.1.2.zip r.1.2).any fun p => p.2 && r.1.1.1.adjBool p.1 r.2.1)
        (encPair encS (encPair encV encBool)) encBool := by
      refine anyWithInput (hzip.comp (fst encS (encPair encV encBool))) ?_
      have hp := snd (encPair encS (encPair encV encBool)) (encPair encV encBool)
      have hr := fst (encPair encS (encPair encV encBool)) (encPair encV encBool)
      have hp2 := (snd encV encBool).comp hp
      have hp1 := (fst encV encBool).comp hp
      have hP' := hP.comp ((fst encS (encPair encV encBool)).comp hr)
      have hq1 := (fst encV encBool).comp ((snd encS (encPair encV encBool)).comp hr)
      have hadj := (computableInPolyTime_adjBool encV).comp ((hP'.prod hp1).prod hq1)
      exact bool_and' hp2 hadj
    exact bool_or' hq2 hany
  have hstep : ComputableInPolyTime
      (fun q : (Program V × List V) × List Bool => q.1.1.stepReached q.1.2 q.2)
      encS encBits :=
    (bits_encList_polyTime encBool).2.comp (mapWith hinner id' hzip)
  exact hstep.comp (fst encS encV)

private theorem length_foldl_stepReached_eq [DecidableEq V] (P : Program V) (vs : List V)
    (start : V) (l : List V) :
    (l.foldl (fun acc _ => P.stepReached vs acc) (P.initReached vs start)).length = vs.length := by
  induction l using List.reverseRecOn with
  | nil => exact P.length_initReached vs start
  | append_singleton l a ih =>
    rw [List.foldl_append]
    exact P.length_stepReached vs _ ih

private theorem computableInPolyTime_reachAfter [DecidableEq V] (encV : V ↪ List Bool) :
    ComputableInPolyTime (fun p : Program V × V => p.1.reachAfter p.1.atomList p.2)
      (encPair (encProgram encV) encV) encBits := by
  have hvs : ComputableInPolyTime (fun p : Program V × V => p.1.atomList)
      (encPair (encProgram encV) encV) (encList encV) :=
    (computableInPolyTime_atomList encV).comp (fst (encProgram encV) encV)
  have hpar : ComputableInPolyTime (fun p : Program V × V => (p.1, p.1.atomList))
      (encPair (encProgram encV) encV) (encPair (encProgram encV) (encList encV)) :=
    (fst (encProgram encV) encV).prod hvs
  have hB : PolyBounded (fun p : Program V × V => (encPair (encProgram encV) encV p).length)
      (fun p => (encList encV p.1.atomList).length) := hvs.polyBounded_length
  refine foldlWith (par := fun p : Program V × V => (p.1, p.1.atomList))
    (list := fun p : Program V × V => p.1.atomList)
    (init := fun p : Program V × V => p.1.initReached p.1.atomList p.2)
    (step := fun par acc _ => par.1.stepReached par.2 acc)
    hpar hvs (computableInPolyTime_initReached encV)
    (computableInPolyTime_stepReached encV) hB ?_
  intro p i _
  simp only [encBits_apply, length_foldl_stepReached_eq]
  exact SizedListEncoding.length_le (encA := encV) (encL := encList encV) p.1.atomList

private theorem computableInPolyTime_isLoopAtomBool [DecidableEq V] (encV : V ↪ List Bool) :
    ComputableInPolyTime (fun p : Program V × V => p.1.isLoopAtomBool p.2)
      (encPair (encProgram encV) encV) encBool := by
  have hvs : ComputableInPolyTime (fun p : Program V × V => p.1.atomList)
      (encPair (encProgram encV) encV) (encList encV) :=
    (computableInPolyTime_atomList encV).comp (fst (encProgram encV) encV)
  have hreach : ComputableInPolyTime
      (fun p : Program V × V => p.1.reachAfter p.1.atomList p.2)
      (encPair (encProgram encV) encV) (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp (computableInPolyTime_reachAfter encV)
  have hzip := (zip encV encBool).comp (hvs.prod hreach)
  refine anyWithInput hzip ?_
  have hleft := fst (encPair (encProgram encV) encV) (encPair encV encBool)
  have hright := snd (encPair (encProgram encV) encV) (encPair encV encBool)
  exact bool_and'
    (decide_eq' ((fst encV encBool).comp hright) ((snd (encProgram encV) encV).comp hleft))
    ((snd encV encBool).comp hright)

/-- Computing the loop atoms `LA(P)` of a program `P` is polynomial-time. -/
theorem computableInPolyTime_loopAtomList [DecidableEq V] (encV : V ↪ List Bool) :
    ComputableInPolyTime (Program.loopAtomList (V := V)) (encProgram encV) (encList encV) :=
  filterWithInput (computableInPolyTime_atomList encV) (computableInPolyTime_isLoopAtomBool encV)

/-! ### Polynomial-Time Computation of `Comp(P)` (`φ₁`), `Copy(P)`, and `φ₂` -/

private theorem computableInPolyTime_ruleBodyProp (encV : V ↪ List Bool) :
    ComputableInPolyTime (Program.ruleBodyProp (V := V))
      (encRule encV) (encProposition encV) := by
  have hpos := (map (computableInPolyTime_propAtom encV)).comp
    (computableInPolyTime_rule_posBody encV)
  have hneg := (map ((computableInPolyTime_propNot encV).comp
    (computableInPolyTime_propAtom encV))).comp (computableInPolyTime_rule_negBody encV)
  exact (computableInPolyTime_bigAnd encV).comp
    ((listAppend (encProposition encV)).comp (hpos.prod hneg))

private theorem computableInPolyTime_ruleHeadProp (encV : V ↪ List Bool) :
    ComputableInPolyTime (Program.ruleHeadProp (V := V))
      (encRule encV) (encProposition encV) :=
  (computableInPolyTime_bigOr encV).comp
    ((map (computableInPolyTime_propAtom encV)).comp (computableInPolyTime_rule_head encV))

private theorem computableInPolyTime_hasHead [DecidableEq V] (encV : V ↪ List Bool) :
    ComputableInPolyTime (fun p : Program V × V => p.1.rules.any fun r => decide (p.2 ∈ r.head))
      (encPair (encProgram encV) encV) encBool := by
  refine anyWithInput
    ((computableInPolyTime_program_rules encV).comp (fst (encProgram encV) encV)) ?_
  have hhead := (computableInPolyTime_rule_head encV).comp
    (snd (encPair (encProgram encV) encV) (encRule encV))
  have ha := (snd (encProgram encV) encV).comp
    (fst (encPair (encProgram encV) encV) (encRule encV))
  exact decide_mem hhead ha

private theorem computableInPolyTime_clarkGroup1 [DecidableEq V] (encV : V ↪ List Bool) :
    ComputableInPolyTime (Program.clarkGroup1 (V := V))
      (encProgram encV) (encList (encProposition encV)) := by
  have hfilt : ComputableInPolyTime
      (fun P : Program V => P.atomList.filter fun a => !(P.rules.any fun r => decide (a ∈ r.head)))
      (encProgram encV) (encList encV) :=
    filterWithInput (computableInPolyTime_atomList encV)
      (bool_not.comp (computableInPolyTime_hasHead encV))
  exact (map ((computableInPolyTime_propNot encV).comp (computableInPolyTime_propAtom encV))).comp
    hfilt

private theorem computableInPolyTime_clarkGroup2 (encV : V ↪ List Bool) :
    ComputableInPolyTime (Program.clarkGroup2 (V := V))
      (encProgram encV) (encList (encProposition encV)) :=
  (map ((computableInPolyTime_propImp encV).comp
    ((computableInPolyTime_ruleBodyProp encV).prod (computableInPolyTime_ruleHeadProp encV)))).comp
    (computableInPolyTime_program_rules encV)

private theorem computableInPolyTime_clarkGroup3 [DecidableEq V] (encV : V ↪ List Bool) :
    ComputableInPolyTime (Program.clarkGroup3 (V := V))
      (encProgram encV) (encList (encProposition encV)) := by
  have hdom : ComputableInPolyTime
      (fun P : Program V => P.atomList.filter fun a => P.rules.any fun r => decide (a ∈ r.head))
      (encProgram encV) (encList encV) :=
    filterWithInput (computableInPolyTime_atomList encV) (computableInPolyTime_hasHead encV)
  have hbodyFn : ComputableInPolyTime
      (fun p : Program V × V =>
        Proposition.imp (.atom p.2)
          (bigOr ((p.1.rules.filter fun r => decide (p.2 ∈ r.head)).map fun r =>
            Proposition.and (Program.ruleBodyProp r)
              (bigAnd ((r.head.filter fun x => decide (x ≠ p.2)).map fun x =>
                propNot (.atom x))))))
      (encPair (encProgram encV) encV) (encProposition encV) := by
    have hatom : ComputableInPolyTime (fun p : Program V × V => Proposition.atom p.2)
        (encPair (encProgram encV) encV) (encProposition encV) :=
      (computableInPolyTime_propAtom encV).comp (snd (encProgram encV) encV)
    have hrules_a : ComputableInPolyTime
        (fun p : Program V × V => p.1.rules.filter fun r => decide (p.2 ∈ r.head))
        (encPair (encProgram encV) encV) (encList (encRule encV)) := by
      refine filterWithInput
        ((computableInPolyTime_program_rules encV).comp (fst (encProgram encV) encV)) ?_
      have hhead := (computableInPolyTime_rule_head encV).comp
        (snd (encPair (encProgram encV) encV) (encRule encV))
      have ha := (snd (encProgram encV) encV).comp
        (fst (encPair (encProgram encV) encV) (encRule encV))
      exact decide_mem hhead ha
    have hterm : ComputableInPolyTime
        (fun q : (Program V × V) × Rule V =>
          Proposition.and (Program.ruleBodyProp q.2)
            (bigAnd ((q.2.head.filter fun x => decide (x ≠ q.1.2)).map fun x =>
              propNot (.atom x))))
        (encPair (encPair (encProgram encV) encV) (encRule encV)) (encProposition encV) := by
      have hbody := (computableInPolyTime_ruleBodyProp encV).comp
        (snd (encPair (encProgram encV) encV) (encRule encV))
      have hoth_list : ComputableInPolyTime
          (fun q : (Program V × V) × Rule V => q.2.head.filter fun x => decide (x ≠ q.1.2))
          (encPair (encPair (encProgram encV) encV) (encRule encV)) (encList encV) := by
        refine filterWithInput
          ((computableInPolyTime_rule_head encV).comp
            (snd (encPair (encProgram encV) encV) (encRule encV))) ?_
        have hx := snd (encPair (encPair (encProgram encV) encV) (encRule encV)) encV
        have ha := (snd (encProgram encV) encV).comp
          ((fst (encPair (encProgram encV) encV) (encRule encV)).comp
            (fst (encPair (encPair (encProgram encV) encV) (encRule encV)) encV))
        exact decide_ne hx ha
      have hoth_prop := (computableInPolyTime_bigAnd encV).comp'
        ((map ((computableInPolyTime_propNot encV).comp'
          (computableInPolyTime_propAtom encV))).comp' hoth_list)
      exact computableInPolyTime_propAnd_apply hbody hoth_prop
    have hdisj := (computableInPolyTime_bigOr encV).comp' (mapWith hterm id' hrules_a)
    exact computableInPolyTime_propImp_apply hatom hdisj
  exact mapWith hbodyFn id' hdom

/-- **Theorem 1 (Polynomial-Time Computability of `φ₁`)**:
the overcount formula `φ₁ = Comp(P)` is computable in polynomial time. -/
theorem theorem_phi1_computableInPolyTime [DecidableEq V] (encV : V ↪ List Bool) :
    ComputableInPolyTime (Program.phi1 (V := V)) (encProgram encV) (encProposition encV) := by
  have hg1 : ComputableInPolyTime (fun P : Program V => bigAnd P.clarkGroup1)
      (encProgram encV) (encProposition encV) :=
    (computableInPolyTime_bigAnd encV).comp' (computableInPolyTime_clarkGroup1 encV)
  have hg2 : ComputableInPolyTime (fun P : Program V => bigAnd P.clarkGroup2)
      (encProgram encV) (encProposition encV) :=
    (computableInPolyTime_bigAnd encV).comp' (computableInPolyTime_clarkGroup2 encV)
  have hg3 : ComputableInPolyTime (fun P : Program V => bigAnd P.clarkGroup3)
      (encProgram encV) (encProposition encV) :=
    (computableInPolyTime_bigAnd encV).comp' (computableInPolyTime_clarkGroup3 encV)
  exact computableInPolyTime_propAnd_apply hg1 (computableInPolyTime_propAnd_apply hg2 hg3)

private theorem computableInPolyTime_copyVar_orig (encV : V ↪ List Bool) :
    ComputableInPolyTime (Program.CopyVar.orig (V := V)) encV (encCopyVar encV) := by
  have h := sumInl encV encV
  obtain ⟨t, s, ht, hs, k, S, hfin, tm, htm⟩ := h
  exact ⟨t, s, ht, hs, k, S, hfin, tm, htm⟩

private theorem computableInPolyTime_copyVar_copy (encV : V ↪ List Bool) :
    ComputableInPolyTime (Program.CopyVar.copy (V := V)) encV (encCopyVar encV) := by
  have h := sumInr encV encV
  obtain ⟨t, s, ht, hs, k, S, hfin, tm, htm⟩ := h
  exact ⟨t, s, ht, hs, k, S, hfin, tm, htm⟩

private theorem computableInPolyTime_surplusVar_orig (encV : V ↪ List Bool) :
    ComputableInPolyTime (Program.SurplusVar.orig (V := V)) encV (encSurplusVar encV) := by
  have h := sumInl encV (encSum encV encV)
  obtain ⟨t, s, ht, hs, k, S, hfin, tm, htm⟩ := h
  exact ⟨t, s, ht, hs, k, S, hfin, tm, htm⟩

private theorem computableInPolyTime_surplusVar_copyPrime (encV : V ↪ List Bool) :
    ComputableInPolyTime (Program.SurplusVar.copyPrime (V := V)) encV (encSurplusVar encV) := by
  have h := (sumInr encV (encSum encV encV)).comp (sumInl encV encV)
  obtain ⟨t, s, ht, hs, k, S, hfin, tm, htm⟩ := h
  exact ⟨t, s, ht, hs, k, S, hfin, tm, htm⟩

private theorem computableInPolyTime_surplusVar_copyStar (encV : V ↪ List Bool) :
    ComputableInPolyTime (Program.SurplusVar.copyStar (V := V)) encV (encSurplusVar encV) := by
  have h := (sumInr encV (encSum encV encV)).comp (sumInr encV encV)
  obtain ⟨t, s, ht, hs, k, S, hfin, tm, htm⟩ := h
  exact ⟨t, s, ht, hs, k, S, hfin, tm, htm⟩

private theorem computableInPolyTime_toPrime (encV : V ↪ List Bool) :
    ComputableInPolyTime (Program.CopyVar.toPrime (V := V))
      (encCopyVar encV) (encSurplusVar encV) := by
  have hsum : ComputableInPolyTime
      (Sum.elim (Program.SurplusVar.orig (V := V)) (Program.SurplusVar.copyPrime (V := V)))
      (encSum encV encV) (encSurplusVar encV) :=
    sumElim (computableInPolyTime_surplusVar_orig encV)
      (computableInPolyTime_surplusVar_copyPrime encV)
  have hto : ComputableInPolyTime
      (fun v : Program.CopyVar V => match v with | .orig x => Sum.inl x | .copy x => Sum.inr x)
      (encCopyVar encV) (encSum encV encV) := of_eq fun _ => rfl
  have hcomp := hsum.comp hto
  have heq : (Sum.elim (Program.SurplusVar.orig (V := V))
      (Program.SurplusVar.copyPrime (V := V)) ∘
      fun v : Program.CopyVar V => match v with | .orig x => Sum.inl x | .copy x => Sum.inr x) =
      Program.CopyVar.toPrime := by
    funext v
    cases v <;> rfl
  rwa [heq] at hcomp

private theorem computableInPolyTime_toStar (encV : V ↪ List Bool) :
    ComputableInPolyTime (Program.CopyVar.toStar (V := V))
      (encCopyVar encV) (encSurplusVar encV) := by
  have hsum : ComputableInPolyTime
      (Sum.elim (Program.SurplusVar.orig (V := V)) (Program.SurplusVar.copyStar (V := V)))
      (encSum encV encV) (encSurplusVar encV) :=
    sumElim (computableInPolyTime_surplusVar_orig encV)
      (computableInPolyTime_surplusVar_copyStar encV)
  have hto : ComputableInPolyTime
      (fun v : Program.CopyVar V => match v with | .orig x => Sum.inl x | .copy x => Sum.inr x)
      (encCopyVar encV) (encSum encV encV) := of_eq fun _ => rfl
  have hcomp := hsum.comp hto
  have heq : (Sum.elim (Program.SurplusVar.orig (V := V))
      (Program.SurplusVar.copyStar (V := V)) ∘
      fun v : Program.CopyVar V => match v with | .orig x => Sum.inl x | .copy x => Sum.inr x) =
      Program.CopyVar.toStar := by
    funext v
    cases v <;> rfl
  rwa [heq] at hcomp

private theorem computableInPolyTime_psiVar [DecidableEq V] (encV : V ↪ List Bool) :
    ComputableInPolyTime (fun p : Program V × V => p.1.psiVar p.2)
      (encPair (encProgram encV) encV) (encCopyVar encV) := by
  have hcond := decide_mem
    ((computableInPolyTime_loopAtomList encV).comp (fst (encProgram encV) encV))
    (snd (encProgram encV) encV)
  have ht := (computableInPolyTime_copyVar_copy encV).comp (snd (encProgram encV) encV)
  have hf := (computableInPolyTime_copyVar_orig encV).comp (snd (encProgram encV) encV)
  have hite := hcond.ite ht hf
  have hEq : (fun p : Program V × V =>
      if decide (p.2 ∈ (Program.loopAtomList ∘ Prod.fst) p) = true then
        (Program.CopyVar.copy ∘ Prod.snd) p
      else (Program.CopyVar.orig ∘ Prod.snd) p) = fun p => p.1.psiVar p.2 := by
    funext ⟨P, x⟩
    by_cases hx : x ∈ P.loopAtomList <;> simp [hx]
  exact hEq ▸ hite

private theorem computableInPolyTime_copyCNF [DecidableEq V] (encV : V ↪ List Bool) :
    ComputableInPolyTime (Program.copyCNF (V := V))
      (encProgram encV) (encCNFOver (encCopyVar encV)) := by
  have ht1 : ComputableInPolyTime (Program.copyType1 (V := V))
      (encProgram encV) (encCNFOver (encCopyVar encV)) := by
    have hcl : ComputableInPolyTime
        (fun x : V => ([(Program.CopyVar.copy x, false), (Program.CopyVar.orig x, true)] :
          Clause (Program.CopyVar V)))
        encV (encClause (encCopyVar encV)) := by
      have hf : ComputableInPolyTime (fun _ : V => false) encV encBool := const false
      have ht : ComputableInPolyTime (fun _ : V => true) encV encBool := const true
      have hnil : ComputableInPolyTime (fun _ : V => ([] : Clause (Program.CopyVar V)))
          encV (encClause (encCopyVar encV)) := const []
      have hl1 := (computableInPolyTime_copyVar_copy encV).prod hf
      have hl2 := (computableInPolyTime_copyVar_orig encV).prod ht
      exact (cons (encPair (encCopyVar encV) encBool)).comp
        (hl1.prod ((cons (encPair (encCopyVar encV) encBool)).comp (hl2.prod hnil)))
    exact (map hcl).comp (computableInPolyTime_loopAtomList encV)
  have ht2 : ComputableInPolyTime (Program.copyType2 (V := V))
      (encProgram encV) (encCNFOver (encCopyVar encV)) := by
    have hfilt : ComputableInPolyTime
        (fun P : Program V => P.rules.filter fun r =>
          r.head.any fun a => decide (a ∈ P.loopAtomList))
        (encProgram encV) (encList (encRule encV)) := by
      refine filterWithInput (computableInPolyTime_program_rules encV) ?_
      refine anyWithInput
        ((computableInPolyTime_rule_head encV).comp (snd (encProgram encV) (encRule encV))) ?_
      exact decide_mem
        ((computableInPolyTime_loopAtomList encV).comp
          ((fst (encProgram encV) (encRule encV)).comp
            (fst (encPair (encProgram encV) (encRule encV)) encV)))
        (snd (encPair (encProgram encV) (encRule encV)) encV)
    have hclauseFn : ComputableInPolyTime
        (fun p : Program V × Rule V =>
          (p.2.posBody.map fun b => (p.1.psiVar b, false)) ++
            (p.2.negBody.map fun c => (Program.CopyVar.orig c, true)) ++
            (p.2.head.map fun a => (p.1.psiVar a, true)))
        (encPair (encProgram encV) (encRule encV)) (encClause (encCopyVar encV)) := by
      have hP := fst (encProgram encV) (encRule encV)
      have hr := snd (encProgram encV) (encRule encV)
      have hf : ComputableInPolyTime (fun _ : Program V × V => false)
          (encPair (encProgram encV) encV) encBool := const false
      have ht : ComputableInPolyTime (fun _ : Program V × V => true)
          (encPair (encProgram encV) encV) encBool := const true
      have htV : ComputableInPolyTime (fun _ : V => true) encV encBool := const true
      have hpos : ComputableInPolyTime
          (fun p : Program V × Rule V => p.2.posBody.map fun b => (p.1.psiVar b, false))
          (encPair (encProgram encV) (encRule encV)) (encClause (encCopyVar encV)) :=
        mapWith ((computableInPolyTime_psiVar encV).prod hf) hP
          ((computableInPolyTime_rule_posBody encV).comp hr)
      have hneg : ComputableInPolyTime
          (fun p : Program V × Rule V => p.2.negBody.map fun c => (Program.CopyVar.orig c, true))
          (encPair (encProgram encV) (encRule encV)) (encClause (encCopyVar encV)) :=
        (map ((computableInPolyTime_copyVar_orig encV).prod htV)).comp
          ((computableInPolyTime_rule_negBody encV).comp hr)
      have hhead : ComputableInPolyTime
          (fun p : Program V × Rule V => p.2.head.map fun a => (p.1.psiVar a, true))
          (encPair (encProgram encV) (encRule encV)) (encClause (encCopyVar encV)) :=
        mapWith ((computableInPolyTime_psiVar encV).prod ht) hP
          ((computableInPolyTime_rule_head encV).comp hr)
      have h12 := computableInPolyTime_append_apply hpos hneg
      exact computableInPolyTime_append_apply h12 hhead
    exact mapWith hclauseFn id' hfilt
  exact computableInPolyTime_append_apply ht1 ht2

/-- The lifted overcount formula `φ₁` over `SurplusVar V` is computable in polynomial time. -/
theorem theorem_phi1Lifted_computableInPolyTime [DecidableEq V] (encV : V ↪ List Bool) :
    ComputableInPolyTime (Program.phi1Lifted (V := V))
      (encProgram encV) (encProposition (encSurplusVar encV)) :=
  (computableInPolyTime_propRelabel (computableInPolyTime_surplusVar_orig encV)).comp
    (theorem_phi1_computableInPolyTime encV)

/-- **Theorem 1 (Polynomial-Time Computability of `φ₂`)**:
the surplus formula `φ₂(at(P), CV', CV⋆)` is computable in polynomial time. -/
theorem theorem_phi2_computableInPolyTime [DecidableEq V] (encV : V ↪ List Bool) :
    ComputableInPolyTime (Program.phi2 (V := V))
      (encProgram encV) (encProposition (encSurplusVar encV)) := by
  let encS := encSurplusVar encV
  have hcomp := theorem_phi1Lifted_computableInPolyTime encV
  have hcopyP : ComputableInPolyTime
      (fun P : Program V => cnfToProp (P.copyCNF.relabel Program.CopyVar.toPrime))
      (encProgram encV) (encProposition encS) :=
    (computableInPolyTime_cnfToProp encS).comp
      ((CNF.computableInPolyTime_relabel (computableInPolyTime_toPrime encV)).comp
        (computableInPolyTime_copyCNF encV))
  have hcopyS : ComputableInPolyTime
      (fun P : Program V => cnfToProp (P.copyCNF.relabel Program.CopyVar.toStar))
      (encProgram encV) (encProposition encS) :=
    (computableInPolyTime_cnfToProp encS).comp
      ((CNF.computableInPolyTime_relabel (computableInPolyTime_toStar encV)).comp
        (computableInPolyTime_copyCNF encV))
  have hatomP : ComputableInPolyTime
      (fun x : V => Proposition.atom (Program.SurplusVar.copyPrime x))
      encV (encProposition encS) :=
    (computableInPolyTime_propAtom encS).comp (computableInPolyTime_surplusVar_copyPrime encV)
  have hatomS : ComputableInPolyTime
      (fun x : V => Proposition.atom (Program.SurplusVar.copyStar x))
      encV (encProposition encS) :=
    (computableInPolyTime_propAtom encS).comp (computableInPolyTime_surplusVar_copyStar encV)
  have hmono : ComputableInPolyTime
      (fun P : Program V => bigAnd (P.loopAtomList.map fun x =>
        Proposition.imp (.atom (.copyPrime x)) (.atom (.copyStar x))))
      (encProgram encV) (encProposition encS) :=
    (computableInPolyTime_bigAnd encS).comp
      ((map ((computableInPolyTime_propImp encS).comp (hatomP.prod hatomS))).comp
        (computableInPolyTime_loopAtomList encV))
  have hstrict : ComputableInPolyTime
      (fun P : Program V => bigOr (P.loopAtomList.map fun x =>
        Proposition.and (propNot (.atom (.copyPrime x))) (.atom (.copyStar x))))
      (encProgram encV) (encProposition encS) :=
    (computableInPolyTime_bigOr encS).comp
      ((map ((computableInPolyTime_propAnd encS).comp
        (((computableInPolyTime_propNot encS).comp hatomP).prod hatomS))).comp
        (computableInPolyTime_loopAtomList encV))
  have h45 := computableInPolyTime_propAnd_apply hmono hstrict
  have h345 := computableInPolyTime_propAnd_apply hcopyS h45
  have h2345 := computableInPolyTime_propAnd_apply hcopyP h345
  exact computableInPolyTime_propAnd_apply hcomp h2345

/-- Computing the projection variable list `X = CV' ∪ CV⋆` is polynomial-time. -/
theorem theorem_projectionList_computableInPolyTime [DecidableEq V] (encV : V ↪ List Bool) :
    ComputableInPolyTime (Program.projectionList (V := V))
      (encProgram encV) (encList (encSurplusVar encV)) := by
  have h1 := (map (computableInPolyTime_surplusVar_copyPrime encV)).comp
    (computableInPolyTime_loopAtomList encV)
  have h2 := (map (computableInPolyTime_surplusVar_copyStar encV)).comp
    (computableInPolyTime_loopAtomList encV)
  exact (listAppend (encSurplusVar encV)).comp (h1.prod h2)

/-- **Theorem 1 (Full Statement)** (`theorem:counting`, `main.tex` L676–679):
for any program `P`, `|AS(P)| = #φ₁ - #∃ X φ₂` where `X = CV' ∪ CV⋆`, and both `φ₁` and `φ₂`
are computable in polynomial time. -/
theorem theorem_counting_full [DecidableEq V] (encV : V ↪ List Bool) :
    (∀ P : Program V,
      P.answerSets.card = propModelCount P.phi1 - projectedModelCount P.phi2 P.projectionSet) ∧
    ComputableInPolyTime (Program.phi1 (V := V)) (encProgram encV) (encProposition encV) ∧
    ComputableInPolyTime (Program.phi2 (V := V)) (encProgram encV)
      (encProposition (encSurplusVar encV)) :=
  ⟨Program.theorem_answer_set_counting, theorem_phi1_computableInPolyTime encV,
    theorem_phi2_computableInPolyTime encV⟩

/-! ### Strong Subtractive Reduction (Section 2 & Section 4) -/

/-- Strong subtractive reduction of counting problem `#Q₁` to `#Q₂` (Durand, Hermann, and
Kolaitis 2005; Section 2, L367–376): polynomial-time functions `f, g` with
`Q₂(g(x)) ⊆ Q₂(f(x))` and `|Q₁(x)| = |Q₂(f(x))| - |Q₂(g(x))|`. -/
@[expose] def IsSubtractiveReduction {α β γ₁ γ₂ : Type*}
    (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (Q₁ : α → Finset γ₁) (Q₂ : β → Finset γ₂) : Prop :=
  ∃ f g : α → β,
    ComputableInPolyTime f encA encB ∧
    ComputableInPolyTime g encA encB ∧
    (∀ x, Q₂ (g x) ⊆ Q₂ (f x)) ∧
    (∀ x, (Q₁ x).card = (Q₂ (f x)).card - (Q₂ (g x)).card)

/-- **Subtractive Reduction Theorem** (Section 2, L367–376; Section 4, L690–693):
disjunctive answer set counting strongly reduces via a subtractive reduction to projected
propositional model counting, via `f(P) = (φ₁, ∅)` and `g(P) = (φ₂, CV' ∪ CV⋆)`. -/
theorem theorem_subtractive_reduction [DecidableEq V] (encV : V ↪ List Bool) :
    IsSubtractiveReduction
      (encProgram encV)
      (encPair (encProposition (encSurplusVar encV)) (encList (encSurplusVar encV)))
      (Program.answerSets (V := V))
      (fun q => projectedModelSet q.1 q.2.toFinset) := by
  refine ⟨fun P => (P.phi1Lifted, []), fun P => (P.phi2, P.projectionList), ?_, ?_, ?_, ?_⟩
  · have hnil : ComputableInPolyTime (fun _ : Program V => ([] : List (Program.SurplusVar V)))
        (encProgram encV) (encList (encSurplusVar encV)) := const []
    exact (theorem_phi1Lifted_computableInPolyTime encV).prod hnil
  · exact (theorem_phi2_computableInPolyTime encV).prod
      (theorem_projectionList_computableInPolyTime encV)
  · intro P
    change projectedModelSet P.phi2 P.projectionSet ⊆ projectedModelSet P.phi1Lifted ∅
    exact Program.projectedModelSet_phi2_subset_phi1Lifted P
  · intro P
    change P.answerSets.card =
      projectedModelCount P.phi1Lifted ∅ - projectedModelCount P.phi2 P.projectionSet
    rw [Program.projectedModelCount_phi1Lifted_empty]
    exact Program.theorem_answer_set_counting P

end PolyTimeProofs

end Papers.arxiv_2507_11655
