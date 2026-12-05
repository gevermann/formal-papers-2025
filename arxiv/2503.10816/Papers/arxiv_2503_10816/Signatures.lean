module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Bonzio, Gavin St. John, "On the
   structure and theory of McCarthy algebras", arXiv:2503.10816,
   https://arxiv.org/abs/2503.10816v3, DOI: https://doi.org/10.1007/s00233-026-10641-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.UniversalAlgebra.EquationalBasis
public import Papers.arxiv_2503_10816.Basic

/-!
# First-Order Signatures, Syntactic De Morgan Duality, and Varieties of i-Ubands

This module formalizes the universal-algebraic infrastructure of `arXiv:2503.10816` (*On the
structure and theory of McCarthy algebras*): the first-order signatures `iUbandLang` and
`iMonoidLang`, syntactic De Morgan duality (`deMorganDualTerm`,
`satisfiesEquation_deMorganDualTerm_iff`),
homomorphism/embedding/isomorphism constructors on `IMonoid`, finite equational bases
`iMonoidFinEquations` and `iUbandFinEquations`, the varieties `iMonoidVariety` and `iUbandVariety`
(`iUbandCloseds`), and single-algebra variety generation `iUbandVarGen`.

## Main declarations

- `IUbandFunc`, `iUbandLang`, `instStructureIMonoid`, `CompatibleIMonoidStructure`,
  `IMonoidFunc`, `iMonoidLang`.
- `toReducedTerm`, `ofReducedTerm`, `deMorganDualTerm`, `realize_deMorganDualTerm`,
  `satisfiesEquation_deMorganDualTerm_iff`.
- `IMonoid.mkHom`, `IMonoid.mkEmbedding`, `IMonoid.mkEquiv`.
- `IMonoidEquationalAxiom`, `iMonoidFinEquations`, `iUbandFinEquations`, `iMonoidVariety`,
  `iUbandVariety`, `iMonoidCloseds`, `iUbandCloseds`, `IMonoid.ofStructure`,
  `IUband.ofStructure`, `iUbandVarGen`, `iUbandVarGen_le_iUbandCloseds`,
  `bundled_mem_iUbandVarGen_iff`.

## Source correspondence

- Specification file: `McCarthy_algebras.tex`
- Lines 250–260, 286–305: `iUbandLang`, `iMonoidLang`, `toReducedTerm`, `ofReducedTerm`,
  `iUbandVarGen`, `bundled_mem_iUbandVarGen_iff`.
- `\label{t:DMduals}` (ll. 390–397): `deMorganDualTerm`, `realize_deMorganDualTerm`,
  `satisfiesEquation_deMorganDualTerm_iff`.
- `\label{def:imonoids}` (ll. 401–403): `iMonoidVariety`, `iUbandVariety`, `iMonoidCloseds`,
  `iUbandCloseds`, `IMonoid.ofStructure`, `IUband.ofStructure`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_10816

universe u v w

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

/-! ### Section 6: First-Order Signatures `iUbandLang` and `iMonoidLang`, and De Morgan Duality -/

/-- Function symbols of the `(2, 2, 1, 0, 0)` algebraic signature `(+, *, ᶜ, 0, 1)` of i-ubands. -/
inductive IUbandFunc : ℕ → Type
  /-- Nullary disjunctive constant `0`. -/ | zero : IUbandFunc 0
  /-- Nullary multiplicative constant `1`. -/ | one : IUbandFunc 0
  /-- Unary involutive complement `ᶜ`. -/ | compl : IUbandFunc 1
  /-- Binary disjunctive operation `+`. -/ | add : IUbandFunc 2
  /-- Binary conjunctive/multiplicative operation `*`. -/ | mul : IUbandFunc 2
  deriving DecidableEq

/-- Dual function symbol swapping `zero ↔ one` and `add ↔ mul` while fixing `compl`. -/
def IUbandFunc.deMorganDual : ∀ {n : ℕ}, IUbandFunc n → IUbandFunc n
  | _, .zero => .one | _, .one => .zero | _, .compl => .compl | _, .add => .mul | _, .mul => .add
@[simp] theorem IUbandFunc.deMorganDual_deMorganDual {n : ℕ} (f : IUbandFunc n) :
    f.deMorganDual.deMorganDual = f := by cases f <;> rfl

/-- First-order algebraic language of i-ubands with signature `(+, *, ᶜ, 0, 1)`. -/
def iUbandLang : Language.{0, 0} := { Functions := IUbandFunc, Relations := fun _ ↦ Empty }
theorem iUbandLang_def :
    iUbandLang = { Functions := IUbandFunc, Relations := fun _ ↦ Empty } := rfl
/-- `iUbandLang` is an algebraic first-order language. -/
instance instIsAlgebraicIUbandLang : iUbandLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)
/-- Decidable equality on function symbols of `iUbandLang`. -/
instance instDecidableEqIUbandLangFunctions (n : ℕ) : DecidableEq (iUbandLang.Functions n) :=
  inferInstanceAs (DecidableEq (IUbandFunc n))

/-- Nullary `0` symbol typed as `iUbandLang.Functions 0`. -/
abbrev iUbandZeroFunc : iUbandLang.Functions 0 := IUbandFunc.zero
/-- Nullary `1` symbol typed as `iUbandLang.Functions 0`. -/
abbrev iUbandOneFunc : iUbandLang.Functions 0 := IUbandFunc.one
/-- Unary `ᶜ` symbol typed as `iUbandLang.Functions 1`. -/
abbrev iUbandComplFunc : iUbandLang.Functions 1 := IUbandFunc.compl
/-- Binary `+` symbol typed as `iUbandLang.Functions 2`. -/
abbrev iUbandAddFunc : iUbandLang.Functions 2 := IUbandFunc.add
/-- Binary `*` symbol typed as `iUbandLang.Functions 2`. -/
abbrev iUbandMulFunc : iUbandLang.Functions 2 := IUbandFunc.mul

/-- Function symbols of the reduced `(2, 1, 0)` signature `(*, ᶜ, 1)` of i-monoids. -/
inductive IMonoidFunc : ℕ → Type
  /-- Nullary multiplicative unit `1`. -/ | one : IMonoidFunc 0
  /-- Unary involutive complement `ᶜ`. -/ | compl : IMonoidFunc 1
  /-- Binary multiplication `*`. -/ | mul : IMonoidFunc 2
  deriving DecidableEq

/-- Reduced first-order algebraic language of i-monoids with signature `(*, ᶜ, 1)`. -/
def iMonoidLang : Language.{0, 0} := { Functions := IMonoidFunc, Relations := fun _ ↦ Empty }
theorem iMonoidLang_def :
    iMonoidLang = { Functions := IMonoidFunc, Relations := fun _ ↦ Empty } := rfl
/-- `iMonoidLang` is an algebraic first-order language. -/
instance instIsAlgebraicIMonoidLang : iMonoidLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)
/-- Decidable equality on function symbols of `iMonoidLang`. -/
instance instDecidableEqIMonoidLangFunctions (n : ℕ) : DecidableEq (iMonoidLang.Functions n) :=
  inferInstanceAs (DecidableEq (IMonoidFunc n))

/-- Nullary `1` symbol typed as `iMonoidLang.Functions 0`. -/
abbrev iMonoidOneFunc : iMonoidLang.Functions 0 := IMonoidFunc.one
/-- Unary `ᶜ` symbol typed as `iMonoidLang.Functions 1`. -/
abbrev iMonoidComplFunc : iMonoidLang.Functions 1 := IMonoidFunc.compl
/-- Binary `*` symbol typed as `iMonoidLang.Functions 2`. -/
abbrev iMonoidMulFunc : iMonoidLang.Functions 2 := IMonoidFunc.mul

/-- Canonical `iUbandLang.Structure` on any `IMonoid M` (at priority `100` so
`uliftLanguageStructure`, `punitStructure`, `prodStructure`, and `piStructure` remain
definitionally primary on composite carriers). -/
instance (priority := 100) instStructureIMonoid {M : Type*} [IMonoid M] :
    iUbandLang.Structure M where
  funMap
    | .zero, _ => 0 | .one, _ => 1 | .compl, x => (x 0)ᶜ | .add, x => x 0 + x 1
    | .mul, x => x 0 * x 1
  RelMap r _ := Empty.elim r

/-- Double `DeMorganDual` recovers the exact same `iUbandLang.Structure` by `rfl`. -/
theorem DeMorganDual.dual_dual_structure {M : Type*} [H : IMonoid M] :
    @instStructureIMonoid (DeMorganDual (DeMorganDual M)) inferInstance =
      @instStructureIMonoid M H := rfl

/-- Canonical `iMonoidLang.Structure` on any `IMonoid M` (at priority `100`). -/
instance (priority := 100) instReducedStructureIMonoid {M : Type*} [IMonoid M] :
    iMonoidLang.Structure M where
  funMap | .one, _ => 1 | .compl, x => (x 0)ᶜ | .mul, x => x 0 * x 1
  RelMap r _ := Empty.elim r

/-- Compatibility mixin asserting that an `iUbandLang.Structure M` interprets `.zero`, `.one`,
`.compl`, `.add`, and `.mul` by `0`, `1`, `ᶜ`, `+`, and `*`. -/
class CompatibleIMonoidStructure (M : Type*) [IMonoid M] [iUbandLang.Structure M] : Prop where
  /-- `.zero` evaluates to `0`. -/
  funMap_zero (x : Fin 0 → M) : Structure.funMap iUbandZeroFunc x = 0
  /-- `.one` evaluates to `1`. -/
  funMap_one (x : Fin 0 → M) : Structure.funMap iUbandOneFunc x = 1
  /-- `.compl` evaluates to `ᶜ`. -/
  funMap_compl (x : Fin 1 → M) : Structure.funMap iUbandComplFunc x = (x 0)ᶜ
  /-- `.add` evaluates to `+`. -/
  funMap_add (x : Fin 2 → M) : Structure.funMap iUbandAddFunc x = x 0 + x 1
  /-- `.mul` evaluates to `*`. -/
  funMap_mul (x : Fin 2 → M) : Structure.funMap iUbandMulFunc x = x 0 * x 1

section CompatibleIMonoidStructureSimp
variable {M : Type*} [IMonoid M] [iUbandLang.Structure M] [CompatibleIMonoidStructure M]

@[simp, grind =] theorem CompatibleIMonoidStructure.funMap_zero_eq (x : Fin 0 → M) :
    Structure.funMap iUbandZeroFunc x = 0 := CompatibleIMonoidStructure.funMap_zero x
@[simp, grind =] theorem CompatibleIMonoidStructure.funMap_one_eq (x : Fin 0 → M) :
    Structure.funMap iUbandOneFunc x = 1 := CompatibleIMonoidStructure.funMap_one x
@[simp, grind =] theorem CompatibleIMonoidStructure.funMap_compl_eq (x : Fin 1 → M) :
    Structure.funMap iUbandComplFunc x = (x 0)ᶜ := CompatibleIMonoidStructure.funMap_compl x
@[simp, grind =] theorem CompatibleIMonoidStructure.funMap_add_eq (x : Fin 2 → M) :
    Structure.funMap iUbandAddFunc x = x 0 + x 1 := CompatibleIMonoidStructure.funMap_add x
@[simp, grind =] theorem CompatibleIMonoidStructure.funMap_mul_eq (x : Fin 2 → M) :
    Structure.funMap iUbandMulFunc x = x 0 * x 1 := CompatibleIMonoidStructure.funMap_mul x

end CompatibleIMonoidStructureSimp

/-- `instStructureIMonoid` is compatible with the `IMonoid` operations on `M`. -/
instance (priority := 100) instCompatibleIMonoidStructure {M : Type*} [IMonoid M] :
    CompatibleIMonoidStructure M :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- `punitStructure` is compatible with the `IMonoid` operations on `PUnit`. -/
instance instCompatibleIMonoidStructurePUnit : CompatibleIMonoidStructure PUnit.{w + 1} :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- `uliftLanguageStructure` preserves `CompatibleIMonoidStructure`. -/
instance instCompatibleIMonoidStructureULift {M : Type*} [IMonoid M] [iUbandLang.Structure M]
    [CompatibleIMonoidStructure M] : CompatibleIMonoidStructure (ULift.{w} M) :=
  ⟨fun _ ↦ ULift.ext (by simp), fun _ ↦ ULift.ext (by simp), fun _ ↦ ULift.ext (by simp),
   fun _ ↦ ULift.ext (by simp), fun _ ↦ ULift.ext (by simp)⟩
/-- `prodStructure` preserves `CompatibleIMonoidStructure`. -/
instance instCompatibleIMonoidStructureProd {M N : Type*} [IMonoid M] [iUbandLang.Structure M]
    [CompatibleIMonoidStructure M] [IMonoid N] [iUbandLang.Structure N]
    [CompatibleIMonoidStructure N] : CompatibleIMonoidStructure (M × N) :=
  ⟨fun _ ↦ Prod.ext (by simp) (by simp), fun _ ↦ Prod.ext (by simp) (by simp),
   fun _ ↦ Prod.ext (by simp) (by simp), fun _ ↦ Prod.ext (by simp) (by simp),
   fun _ ↦ Prod.ext (by simp) (by simp)⟩
/-- `piStructure` preserves `CompatibleIMonoidStructure`. -/
instance instCompatibleIMonoidStructurePi {ι : Type*} {F : ι → Type*} [∀ i, IMonoid (F i)]
    [∀ i, iUbandLang.Structure (F i)] [∀ i, CompatibleIMonoidStructure (F i)] :
    CompatibleIMonoidStructure (∀ i, F i) :=
  ⟨fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp,
   fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp,
   fun _ ↦ funext fun _ ↦ by simp⟩

/-- Any two `CompatibleIMonoidStructure` instances on the same `IMonoid` are equal. -/
theorem iUbandLang_structure_eq_of_compatible {M : Type*} [IMonoid M]
    (s₁ s₂ : iUbandLang.Structure M) [@CompatibleIMonoidStructure M _ s₁]
    [@CompatibleIMonoidStructure M _ s₂] : s₁ = s₂ := by
  apply Language.Structure.ext
  · funext _ f x; cases f
    · exact (@CompatibleIMonoidStructure.funMap_zero M _ s₁ _ x).trans
        (@CompatibleIMonoidStructure.funMap_zero M _ s₂ _ x).symm
    · exact (@CompatibleIMonoidStructure.funMap_one M _ s₁ _ x).trans
        (@CompatibleIMonoidStructure.funMap_one M _ s₂ _ x).symm
    · exact (@CompatibleIMonoidStructure.funMap_compl M _ s₁ _ x).trans
        (@CompatibleIMonoidStructure.funMap_compl M _ s₂ _ x).symm
    · exact (@CompatibleIMonoidStructure.funMap_add M _ s₁ _ x).trans
        (@CompatibleIMonoidStructure.funMap_add M _ s₂ _ x).symm
    · exact (@CompatibleIMonoidStructure.funMap_mul M _ s₁ _ x).trans
        (@CompatibleIMonoidStructure.funMap_mul M _ s₂ _ x).symm
  · funext _ r; exact Empty.elim r

/-- On `ULift.{w} M`, `instStructureIMonoid` agrees with `uliftLanguageStructure`. -/
theorem instStructureIMonoid_ulift_eq (M : Type*) [IMonoid M] :
    @instStructureIMonoid (ULift.{w} M) inferInstance =
      FirstOrder.Language.uliftLanguageStructure :=
  iUbandLang_structure_eq_of_compatible _ _
/-- On `PUnit`, `instStructureIMonoid` agrees with `FirstOrder.Language.punitStructure`. -/
theorem instStructureIMonoid_punit_eq :
    @instStructureIMonoid PUnit.{w + 1} inferInstance = FirstOrder.Language.punitStructure :=
  iUbandLang_structure_eq_of_compatible _ _
/-- On `M × N`, `instStructureIMonoid` agrees with `FirstOrder.Language.prodStructure`. -/
theorem instStructureIMonoid_prod_eq (M N : Type*) [IMonoid M] [IMonoid N] :
    @instStructureIMonoid (M × N) inferInstance = FirstOrder.Language.prodStructure :=
  iUbandLang_structure_eq_of_compatible _ _
/-- On `∀ i, F i`, `instStructureIMonoid` agrees with `FirstOrder.Language.piStructure`. -/
theorem instStructureIMonoid_pi_eq {ι : Type*} (F : ι → Type*) [∀ i, IMonoid (F i)] :
    @instStructureIMonoid (∀ i, F i) inferInstance = FirstOrder.Language.piStructure :=
  iUbandLang_structure_eq_of_compatible _ _

section TermConstructors
variable {α : Type*}

/-- Constant term `0` in `iUbandLang.Term α`. -/
def zeroTerm : iUbandLang.Term α := Term.func iUbandZeroFunc Fin.elim0
theorem zeroTerm_def : (zeroTerm : iUbandLang.Term α) = Term.func iUbandZeroFunc Fin.elim0 := rfl
/-- Constant term `1` in `iUbandLang.Term α`. -/
def oneTerm : iUbandLang.Term α := Term.func iUbandOneFunc Fin.elim0
theorem oneTerm_def : (oneTerm : iUbandLang.Term α) = Term.func iUbandOneFunc Fin.elim0 := rfl
/-- Unary complement term `tᶜ` in `iUbandLang.Term α`. -/
def complTerm (t : iUbandLang.Term α) : iUbandLang.Term α := Term.func iUbandComplFunc ![t]
theorem complTerm_def (t : iUbandLang.Term α) : complTerm t = Term.func iUbandComplFunc ![t] := rfl
/-- Binary addition term `s + t` in `iUbandLang.Term α`. -/
def addTerm (s t : iUbandLang.Term α) : iUbandLang.Term α := Term.func iUbandAddFunc ![s, t]
theorem addTerm_def (s t : iUbandLang.Term α) :
    addTerm s t = Term.func iUbandAddFunc ![s, t] := rfl
/-- Binary multiplication term `s * t` in `iUbandLang.Term α`. -/
def mulTerm (s t : iUbandLang.Term α) : iUbandLang.Term α := Term.func iUbandMulFunc ![s, t]
theorem mulTerm_def (s t : iUbandLang.Term α) :
    mulTerm s t = Term.func iUbandMulFunc ![s, t] := rfl
/-- Derived local-unit term `1_t := t + 1` in `iUbandLang.Term α`. -/
def oneAtTerm (t : iUbandLang.Term α) : iUbandLang.Term α := addTerm t oneTerm
theorem oneAtTerm_def (t : iUbandLang.Term α) : oneAtTerm t = addTerm t oneTerm := rfl
/-- Derived local-zero term `0_t := t * 0` in `iUbandLang.Term α`. -/
def zeroAtTerm (t : iUbandLang.Term α) : iUbandLang.Term α := mulTerm t zeroTerm
theorem zeroAtTerm_def (t : iUbandLang.Term α) : zeroAtTerm t = mulTerm t zeroTerm := rfl
/-- Derived local-top term `t_t := t + tᶜ` in `iUbandLang.Term α`. -/
def topAtTerm (t : iUbandLang.Term α) : iUbandLang.Term α := addTerm t (complTerm t)
theorem topAtTerm_def (t : iUbandLang.Term α) : topAtTerm t = addTerm t (complTerm t) := rfl
/-- Derived local-bottom term `f_t := t * tᶜ` in `iUbandLang.Term α`. -/
def botAtTerm (t : iUbandLang.Term α) : iUbandLang.Term α := mulTerm t (complTerm t)
theorem botAtTerm_def (t : iUbandLang.Term α) : botAtTerm t = mulTerm t (complTerm t) := rfl

section RealizeTerms
variable {M : Type*} [IMonoid M] [iUbandLang.Structure M] [CompatibleIMonoidStructure M]
@[simp, grind =] theorem realize_zeroTerm (v : α → M) :
    (zeroTerm : iUbandLang.Term α).realize v = 0 := by simp [zeroTerm_def]
@[simp, grind =] theorem realize_oneTerm (v : α → M) :
    (oneTerm : iUbandLang.Term α).realize v = 1 := by simp [oneTerm_def]
@[simp, grind =] theorem realize_complTerm (t : iUbandLang.Term α) (v : α → M) :
    (complTerm t).realize v = (t.realize v)ᶜ := by simp [complTerm_def]
@[simp, grind =] theorem realize_addTerm (s t : iUbandLang.Term α) (v : α → M) :
    (addTerm s t).realize v = s.realize v + t.realize v := by simp [addTerm_def]
@[simp, grind =] theorem realize_mulTerm (s t : iUbandLang.Term α) (v : α → M) :
    (mulTerm s t).realize v = s.realize v * t.realize v := by simp [mulTerm_def]
@[simp, grind =] theorem realize_oneAtTerm (t : iUbandLang.Term α) (v : α → M) :
    (oneAtTerm t).realize v = oneAt (t.realize v) := by simp [oneAtTerm_def, oneAt_def]
@[simp, grind =] theorem realize_zeroAtTerm (t : iUbandLang.Term α) (v : α → M) :
    (zeroAtTerm t).realize v = zeroAt (t.realize v) := by simp [zeroAtTerm_def, zeroAt_def]
@[simp, grind =] theorem realize_topAtTerm (t : iUbandLang.Term α) (v : α → M) :
    (topAtTerm t).realize v = topAt (t.realize v) := by simp [topAtTerm_def, topAt_def]
@[simp, grind =] theorem realize_botAtTerm (t : iUbandLang.Term α) (v : α → M) :
    (botAtTerm t).realize v = botAt (t.realize v) := by simp [botAtTerm_def, botAt_def]
end RealizeTerms
end TermConstructors

private lemma fin0_eta {α : Type*} (x : Fin 0 → α) : x = Fin.elim0 := funext fun i ↦ Fin.elim0 i
private lemma fin1_eta {α : Type*} (x : Fin 1 → α) : x = ![x 0] :=
  funext fun i ↦ by fin_cases i; rfl
private lemma fin2_eta {α : Type*} (x : Fin 2 → α) : x = ![x 0, x 1] :=
  funext fun i ↦ by fin_cases i <;> rfl

/-- Translate a term in the full `(+, *, ᶜ, 0, 1)` signature `iUbandLang` into a term-equivalent
expression in the reduced `(*, ᶜ, 1)` signature `iMonoidLang`. -/
def toReducedTerm {α : Type*} : iUbandLang.Term α → iMonoidLang.Term α
  | .var a => .var a
  | .func .zero _ => Term.func iMonoidComplFunc ![Term.func iMonoidOneFunc Fin.elim0]
  | .func .one _ => Term.func iMonoidOneFunc Fin.elim0
  | .func .compl ts => Term.func iMonoidComplFunc ![toReducedTerm (ts 0)]
  | .func .add ts =>
    Term.func iMonoidComplFunc ![Term.func iMonoidMulFunc
      ![Term.func iMonoidComplFunc ![toReducedTerm (ts 0)],
        Term.func iMonoidComplFunc ![toReducedTerm (ts 1)] ] ]
  | .func .mul ts => Term.func iMonoidMulFunc ![toReducedTerm (ts 0), toReducedTerm (ts 1)]

/-- Embed a term in the reduced `(*, ᶜ, 1)` signature `iMonoidLang` into `iUbandLang`. -/
def ofReducedTerm {α : Type*} : iMonoidLang.Term α → iUbandLang.Term α
  | .var a => .var a
  | .func .one _ => oneTerm
  | .func .compl ts => complTerm (ofReducedTerm (ts 0))
  | .func .mul ts => mulTerm (ofReducedTerm (ts 0)) (ofReducedTerm (ts 1))

/-- Syntactic De Morgan dual `t^∂` of an `iUbandLang` term, simultaneously swapping `add ↔ mul`
and `zero ↔ one` throughout `t`. -/
def deMorganDualTerm {α : Type*} : iUbandLang.Term α → iUbandLang.Term α
  | .var a => .var a
  | .func f ts => .func f.deMorganDual fun i ↦ deMorganDualTerm (ts i)

section TermTranslationsAndDuality
variable {α : Type*}

/-- Embedding a reduced `iMonoidLang` term into `iUbandLang` and translating back is the
identity. -/
@[simp] theorem toReducedTerm_ofReducedTerm (t : iMonoidLang.Term α) :
    toReducedTerm (ofReducedTerm t) = t := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    cases f
    · exact congrArg (Term.func iMonoidOneFunc) (fin0_eta ts).symm
    · simp only [ofReducedTerm, complTerm_def, toReducedTerm, Matrix.cons_val_zero, ih 0]
      exact congrArg (Term.func iMonoidComplFunc) (fin1_eta ts).symm
    · simp only [ofReducedTerm, mulTerm_def, toReducedTerm, Matrix.cons_val_zero,
        Matrix.cons_val_one, ih 0, ih 1]
      exact congrArg (Term.func iMonoidMulFunc) (fin2_eta ts).symm

/-- Realizing `ofReducedTerm t` in any `IMonoid` agrees with realizing `t` in `iMonoidLang`. -/
@[simp] theorem realize_ofReducedTerm {M : Type*} [IMonoid M] (t : iMonoidLang.Term α)
    (v : α → M) : (ofReducedTerm t).realize v = t.realize v := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    cases f
    · rfl
    · change ((ofReducedTerm (ts 0)).realize v)ᶜ = ((ts 0).realize v)ᶜ; rw [ih 0]
    · change (ofReducedTerm (ts 0)).realize v * (ofReducedTerm (ts 1)).realize v =
        (ts 0).realize v * (ts 1).realize v
      rw [ih 0, ih 1]

/-- Realizing `toReducedTerm t` in any `IMonoid` agrees with realizing `t` in `iUbandLang`. -/
@[simp] theorem realize_toReducedTerm {M : Type*} [IMonoid M] (t : iUbandLang.Term α)
    (v : α → M) : (toReducedTerm t).realize v = t.realize v := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    cases f
    · exact IMonoid.compl_one
    · rfl
    · change ((toReducedTerm (ts 0)).realize v)ᶜ = ((ts 0).realize v)ᶜ; rw [ih 0]
    · change (((toReducedTerm (ts 0)).realize v)ᶜ * ((toReducedTerm (ts 1)).realize v)ᶜ)ᶜ =
        (ts 0).realize v + (ts 1).realize v
      rw [ih 0, ih 1, ← IMonoid.add_eq_compl_mul_compl]
    · change (toReducedTerm (ts 0)).realize v * (toReducedTerm (ts 1)).realize v =
        (ts 0).realize v * (ts 1).realize v
      rw [ih 0, ih 1]

/-- Term-equivalence on `[IMonoid M]`: `toReducedTerm s ≈ toReducedTerm t` holds iff `s ≈ t`. -/
theorem satisfiesEquation_toReducedTerm_iff {M : Type*} [IMonoid M] (s t : iUbandLang.Term α) :
    iMonoidLang.SatisfiesEquation M (toReducedTerm s) (toReducedTerm t) ↔
      iUbandLang.SatisfiesEquation M s t := by
  simp only [satisfiesEquation_iff, realize_toReducedTerm]

/-- Term-equivalence on `[IMonoid M]`: `ofReducedTerm s ≈ ofReducedTerm t` holds iff `s ≈ t`. -/
theorem satisfiesEquation_ofReducedTerm_iff {M : Type*} [IMonoid M] (s t : iMonoidLang.Term α) :
    iUbandLang.SatisfiesEquation M (ofReducedTerm s) (ofReducedTerm t) ↔
      iMonoidLang.SatisfiesEquation M s t := by
  simp only [satisfiesEquation_iff, realize_ofReducedTerm]

/-- Every `iUbandLang` term is equationally equivalent over `[IMonoid M]` to
`ofReducedTerm (toReducedTerm t)`. -/
theorem satisfiesEquation_ofReducedTerm_toReducedTerm {M : Type*} [IMonoid M]
    (t : iUbandLang.Term α) :
    iUbandLang.SatisfiesEquation M (ofReducedTerm (toReducedTerm t)) t := fun v ↦ by
  rw [realize_ofReducedTerm, realize_toReducedTerm]

/-- Syntactic De Morgan duality `deMorganDualTerm` is an involution. -/
@[simp] theorem deMorganDualTerm_deMorganDualTerm (t : iUbandLang.Term α) :
    deMorganDualTerm (deMorganDualTerm t) = t := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    have hts : (fun i ↦ deMorganDualTerm (deMorganDualTerm (ts i))) = ts := funext ih
    cases f <;> exact congrArg _ hts

/-- Syntactic De Morgan duality is involutive on `iUbandLang.Term α`. -/
theorem deMorganDualTerm_involutive : Function.Involutive (deMorganDualTerm (α := α)) :=
  deMorganDualTerm_deMorganDualTerm

@[simp] theorem deMorganDualTerm_var (a : α) :
    deMorganDualTerm (Term.var a : iUbandLang.Term α) = Term.var a := rfl
@[simp] theorem deMorganDualTerm_zeroTerm :
    deMorganDualTerm (zeroTerm : iUbandLang.Term α) = oneTerm := by
  dsimp only [zeroTerm, oneTerm, deMorganDualTerm, IUbandFunc.deMorganDual]
  exact congrArg (Term.func iUbandOneFunc) (fin0_eta _)
@[simp] theorem deMorganDualTerm_oneTerm :
    deMorganDualTerm (oneTerm : iUbandLang.Term α) = zeroTerm := by
  dsimp only [zeroTerm, oneTerm, deMorganDualTerm, IUbandFunc.deMorganDual]
  exact congrArg (Term.func iUbandZeroFunc) (fin0_eta _)
@[simp] theorem deMorganDualTerm_complTerm (t : iUbandLang.Term α) :
    deMorganDualTerm (complTerm t) = complTerm (deMorganDualTerm t) := by
  dsimp only [complTerm, deMorganDualTerm, IUbandFunc.deMorganDual]
  exact congrArg (Term.func iUbandComplFunc) (fin1_eta _)
@[simp] theorem deMorganDualTerm_addTerm (s t : iUbandLang.Term α) :
    deMorganDualTerm (addTerm s t) = mulTerm (deMorganDualTerm s) (deMorganDualTerm t) := by
  dsimp only [addTerm, mulTerm, deMorganDualTerm, IUbandFunc.deMorganDual]
  exact congrArg (Term.func iUbandMulFunc) (fin2_eta _)
@[simp] theorem deMorganDualTerm_mulTerm (s t : iUbandLang.Term α) :
    deMorganDualTerm (mulTerm s t) = addTerm (deMorganDualTerm s) (deMorganDualTerm t) := by
  dsimp only [addTerm, mulTerm, deMorganDualTerm, IUbandFunc.deMorganDual]
  exact congrArg (Term.func iUbandAddFunc) (fin2_eta _)
@[simp] theorem deMorganDualTerm_oneAtTerm (t : iUbandLang.Term α) :
    deMorganDualTerm (oneAtTerm t) = zeroAtTerm (deMorganDualTerm t) := by
  simp only [oneAtTerm_def, zeroAtTerm_def, deMorganDualTerm_addTerm, deMorganDualTerm_oneTerm]
@[simp] theorem deMorganDualTerm_zeroAtTerm (t : iUbandLang.Term α) :
    deMorganDualTerm (zeroAtTerm t) = oneAtTerm (deMorganDualTerm t) := by
  simp only [zeroAtTerm_def, oneAtTerm_def, deMorganDualTerm_mulTerm, deMorganDualTerm_zeroTerm]
@[simp] theorem deMorganDualTerm_topAtTerm (t : iUbandLang.Term α) :
    deMorganDualTerm (topAtTerm t) = botAtTerm (deMorganDualTerm t) := by
  simp only [topAtTerm_def, botAtTerm_def, deMorganDualTerm_addTerm, deMorganDualTerm_complTerm]
@[simp] theorem deMorganDualTerm_botAtTerm (t : iUbandLang.Term α) :
    deMorganDualTerm (botAtTerm t) = topAtTerm (deMorganDualTerm t) := by
  simp only [botAtTerm_def, topAtTerm_def, deMorganDualTerm_mulTerm, deMorganDualTerm_complTerm]

/-- Over any `IMonoid M`, every `iUbandLang` term satisfies `t(v) = (t^∂(vᶜ))ᶜ`. -/
theorem realize_deMorganDualTerm {M : Type*} [IMonoid M] (t : iUbandLang.Term α) (v : α → M) :
    t.realize v = ((deMorganDualTerm t).realize fun a ↦ (v a)ᶜ)ᶜ := by
  induction t with
  | var a => exact (IMonoid.compl_compl (v a)).symm
  | func f ts ih =>
    cases f
    · exact IMonoid.zero_eq_compl_one
    · exact IMonoid.compl_zero.symm
    · exact congrArg Compl.compl (ih 0)
    · change (ts 0).realize v + (ts 1).realize v =
        ((deMorganDualTerm (ts 0)).realize (fun a ↦ (v a)ᶜ) *
          (deMorganDualTerm (ts 1)).realize (fun a ↦ (v a)ᶜ))ᶜ
      rw [ih 0, ih 1, IMonoid.add_eq_compl_mul_compl, IMonoid.compl_compl, IMonoid.compl_compl]
    · change (ts 0).realize v * (ts 1).realize v =
        ((deMorganDualTerm (ts 0)).realize (fun a ↦ (v a)ᶜ) +
          (deMorganDualTerm (ts 1)).realize (fun a ↦ (v a)ᶜ))ᶜ
      rw [ih 0, ih 1, IMonoid.mul_eq_compl_add_compl, IMonoid.compl_compl, IMonoid.compl_compl]

/-- **De Morgan Dual Equivalence**: an `IMonoid M` satisfies an `iUbandLang`-identity `s ≈ t` if and
only if it satisfies the dual identity `s^∂ ≈ t^∂`. -/
theorem satisfiesEquation_deMorganDualTerm_iff {M : Type*} [IMonoid M]
    (s t : iUbandLang.Term α) :
    iUbandLang.SatisfiesEquation M s t ↔
      iUbandLang.SatisfiesEquation M (deMorganDualTerm s) (deMorganDualTerm t) := by
  have fwd : ∀ p q : iUbandLang.Term α,
      iUbandLang.SatisfiesEquation M p q →
        iUbandLang.SatisfiesEquation M (deMorganDualTerm p) (deMorganDualTerm q) :=
    fun p q hpq v ↦ by
      apply IMonoid.compl_injective
      have hp := realize_deMorganDualTerm p (fun a ↦ (v a)ᶜ)
      have hq := realize_deMorganDualTerm q (fun a ↦ (v a)ᶜ)
      simp only [IMonoid.compl_compl] at hp hq
      rw [← hp, ← hq, hpq]
  exact ⟨fwd s t, fun h ↦ by
    simpa only [deMorganDualTerm_deMorganDualTerm] using
      fwd (deMorganDualTerm s) (deMorganDualTerm t) h⟩

end TermTranslationsAndDuality

/-! ### Homomorphism Characterizations and Constructors on `IMonoid` -/

namespace IMonoid
section Morphisms
variable {M N : Type*} [IMonoid M] [IMonoid N]

/-- Any map between `IMonoid`s preserving `1` and `ᶜ` automatically preserves `0`. -/
theorem map_zero_of_map_one_compl {f : M → N} (hone : f 1 = 1)
    (hcompl : ∀ x, f xᶜ = (f x)ᶜ) : f 0 = 0 := by
  rw [zero_eq_compl_one, hcompl, hone, compl_one]

/-- Any map between `IMonoid`s preserving `*` and `ᶜ` automatically preserves `+`. -/
theorem map_add_of_map_mul_compl {f : M → N} (hmul : ∀ x y, f (x * y) = f x * f y)
    (hcompl : ∀ x, f xᶜ = (f x)ᶜ) (x y : M) : f (x + y) = f x + f y := by
  rw [add_eq_compl_mul_compl, hcompl, hmul, hcompl, hcompl, ← add_eq_compl_mul_compl]

variable [iUbandLang.Structure M] [CompatibleIMonoidStructure M]
  [iUbandLang.Structure N] [CompatibleIMonoidStructure N]

section HomClassSimp
variable {F : Type*} [FunLike F M N] [HomClass iUbandLang F M N]
@[simp] theorem map_zero (f : F) : f 0 = 0 := by
  simpa only [CompatibleIMonoidStructure.funMap_zero] using
    HomClass.map_fun f iUbandZeroFunc Fin.elim0
@[simp] theorem map_one (f : F) : f 1 = 1 := by
  simpa only [CompatibleIMonoidStructure.funMap_one] using
    HomClass.map_fun f iUbandOneFunc Fin.elim0
@[simp] theorem map_compl (f : F) (x : M) : f xᶜ = (f x)ᶜ := by
  simpa only [CompatibleIMonoidStructure.funMap_compl, Matrix.cons_val_zero, Function.comp_apply]
    using HomClass.map_fun f iUbandComplFunc ![x]
@[simp] theorem map_add (f : F) (x y : M) : f (x + y) = f x + f y := by
  simpa only [CompatibleIMonoidStructure.funMap_add, Matrix.cons_val_zero, Matrix.cons_val_one,
    Function.comp_apply] using HomClass.map_fun f iUbandAddFunc ![x, y]
@[simp] theorem map_mul (f : F) (x y : M) : f (x * y) = f x * f y := by
  simpa only [CompatibleIMonoidStructure.funMap_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Function.comp_apply] using HomClass.map_fun f iUbandMulFunc ![x, y]
@[simp] theorem map_oneAt (f : F) (x : M) : f (oneAt x) = oneAt (f x) := by
  rw [oneAt_def, map_add, map_one, oneAt_def]
@[simp] theorem map_zeroAt (f : F) (x : M) : f (zeroAt x) = zeroAt (f x) := by
  rw [zeroAt_def, map_mul, map_zero, zeroAt_def]
@[simp] theorem map_topAt (f : F) (x : M) : f (topAt x) = topAt (f x) := by
  rw [topAt_def, map_add, map_compl, topAt_def]
@[simp] theorem map_botAt (f : F) (x : M) : f (botAt x) = botAt (f x) := by
  rw [botAt_def, map_mul, map_compl, botAt_def]
end HomClassSimp

/-- Construct an `iUbandLang`-homomorphism `M →[iUbandLang] N` between `IMonoid`s from preservation
of `*`, `1`, and `ᶜ` alone. -/
def mkHom (f : M → N) (hmul : ∀ x y, f (x * y) = f x * f y) (hone : f 1 = 1)
    (hcompl : ∀ x, f xᶜ = (f x)ᶜ) : M →[iUbandLang] N where
  toFun := f
  map_fun' := fun {n} sym x ↦ by
    cases sym
    · simp only [CompatibleIMonoidStructure.funMap_zero, map_zero_of_map_one_compl hone hcompl]
    · simp only [CompatibleIMonoidStructure.funMap_one, hone]
    · simp only [CompatibleIMonoidStructure.funMap_compl, Function.comp_apply, hcompl]
    · simp only [CompatibleIMonoidStructure.funMap_add, Function.comp_apply,
        map_add_of_map_mul_compl hmul hcompl]
    · simp only [CompatibleIMonoidStructure.funMap_mul, Function.comp_apply, hmul]
  map_rel' r := Empty.elim r

theorem mkHom_def (f : M → N) (hmul : ∀ x y, f (x * y) = f x * f y) (hone : f 1 = 1)
    (hcompl : ∀ x, f xᶜ = (f x)ᶜ) : (mkHom f hmul hone hcompl : M → N) = f := rfl
@[simp, grind =] theorem mkHom_apply (f : M → N) (hmul : ∀ x y, f (x * y) = f x * f y)
    (hone : f 1 = 1) (hcompl : ∀ x, f xᶜ = (f x)ᶜ) (x : M) :
    mkHom f hmul hone hcompl x = f x := rfl

/-- Construct an `iUbandLang`-embedding `M ↪[iUbandLang] N` between `IMonoid`s from an injection
preserving `*`, `1`, and `ᶜ`. -/
def mkEmbedding (f : M ↪ N) (hmul : ∀ x y, f (x * y) = f x * f y) (hone : f 1 = 1)
    (hcompl : ∀ x, f xᶜ = (f x)ᶜ) : M ↪[iUbandLang] N :=
  ⟨f, (mkHom f hmul hone hcompl).map_fun', fun r ↦ Empty.elim r⟩

theorem mkEmbedding_def (f : M ↪ N) (hmul : ∀ x y, f (x * y) = f x * f y) (hone : f 1 = 1)
    (hcompl : ∀ x, f xᶜ = (f x)ᶜ) : (mkEmbedding f hmul hone hcompl).toEmbedding = f := rfl
@[simp, grind =] theorem mkEmbedding_apply (f : M ↪ N) (hmul : ∀ x y, f (x * y) = f x * f y)
    (hone : f 1 = 1) (hcompl : ∀ x, f xᶜ = (f x)ᶜ) (x : M) :
    mkEmbedding f hmul hone hcompl x = f x := rfl

/-- Construct an `iUbandLang`-isomorphism `M ≃[iUbandLang] N` between `IMonoid`s from a bijection
preserving `*`, `1`, and `ᶜ`. -/
def mkEquiv (e : M ≃ N) (hmul : ∀ x y, e (x * y) = e x * e y) (hone : e 1 = 1)
    (hcompl : ∀ x, e xᶜ = (e x)ᶜ) : M ≃[iUbandLang] N :=
  ⟨e, (mkHom e hmul hone hcompl).map_fun', fun r ↦ Empty.elim r⟩

theorem mkEquiv_def (e : M ≃ N) (hmul : ∀ x y, e (x * y) = e x * e y) (hone : e 1 = 1)
    (hcompl : ∀ x, e xᶜ = (e x)ᶜ) : (mkEquiv e hmul hone hcompl).toEquiv = e := rfl
@[simp, grind =] theorem mkEquiv_apply (e : M ≃ N) (hmul : ∀ x y, e (x * y) = e x * e y)
    (hone : e 1 = 1) (hcompl : ∀ x, e xᶜ = (e x)ᶜ) (x : M) :
    mkEquiv e hmul hone hcompl x = e x := rfl
@[simp, grind =] theorem mkEquiv_symm_apply (e : M ≃ N) (hmul : ∀ x y, e (x * y) = e x * e y)
    (hone : e 1 = 1) (hcompl : ∀ x, e xᶜ = (e x)ᶜ) (y : N) :
    (mkEquiv e hmul hone hcompl).symm y = e.symm y := rfl

/-- A function `f : M → N` between `IMonoid`s underlies an `iUbandLang`-homomorphism iff it
preserves `*`, `1`, and `ᶜ`. -/
theorem exists_hom_iff (f : M → N) :
    (∃ φ : M →[iUbandLang] N, ⇑φ = f) ↔
      (∀ x y, f (x * y) = f x * f y) ∧ f 1 = 1 ∧ ∀ x, f xᶜ = (f x)ᶜ :=
  ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ ⟨map_mul φ, map_one φ, map_compl φ⟩,
   fun ⟨hmul, hone, hcompl⟩ ↦ ⟨mkHom f hmul hone hcompl, rfl⟩⟩

end Morphisms
end IMonoid

/-- Canonical `iUbandLang`-isomorphism `x ↦ toDual xᶜ` from any `IMonoid M` to `DeMorganDual M`. -/
def DeMorganDual.complEquiv (M : Type*) [IMonoid M] : M ≃[iUbandLang] DeMorganDual M :=
  IMonoid.mkEquiv (DeMorganDual.complMulEquiv M).toEquiv
    (fun x y ↦ (DeMorganDual.complMulEquiv M).map_mul x y)
    (by simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv,
      DeMorganDual.complMulEquiv_apply, IMonoid.compl_one, DeMorganDual.toDual_one])
    (fun x ↦ by simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv,
      DeMorganDual.complMulEquiv_apply, IMonoid.compl_compl, DeMorganDual.toDual_compl])

@[simp] theorem DeMorganDual.complEquiv_apply {M : Type*} [IMonoid M] (x : M) :
    DeMorganDual.complEquiv M x = DeMorganDual.toDual xᶜ := rfl
@[simp] theorem DeMorganDual.complEquiv_symm_apply {M : Type*} [IMonoid M] (y : DeMorganDual M) :
    (DeMorganDual.complEquiv M).symm y = (DeMorganDual.ofDual y)ᶜ := rfl

/-! ### Section 7: Equational Axioms, Varieties `iMonoidVariety` / `iUbandVariety`, and
`iUbandVarGen` -/

/-- Enumeration of the six defining finitary equational axioms of `IMonoid` over `iUbandLang`. -/
inductive IMonoidEquationalAxiom : Type
  /-- Associativity of multiplication `(x₀ * x₁) * x₂ ≈ x₀ * (x₁ * x₂)`. -/ | mulAssoc
  /-- Left multiplicative unit `1 * x₀ ≈ x₀`. -/ | oneMul
  /-- Right multiplicative unit `x₀ * 1 ≈ x₀`. -/ | mulOne
  /-- Involution `x₀ᶜᶜ ≈ x₀`. -/ | complCompl
  /-- Definition of `0` via `0 ≈ 1ᶜ`. -/ | zeroDef
  /-- Definition of `+` via `x₀ + x₁ ≈ (x₀ᶜ * x₁ᶜ)ᶜ`. -/ | addDef
  deriving DecidableEq

/-- Finitary `iUbandLang` equation corresponding to each `IMonoidEquationalAxiom`. -/
def IMonoidEquationalAxiom.toFinEquation : IMonoidEquationalAxiom → iUbandLang.FinEquation
  | .mulAssoc => ⟨3, mulTerm (mulTerm (.var 0) (.var 1)) (.var 2),
      mulTerm (.var 0) (mulTerm (.var 1) (.var 2))⟩
  | .oneMul => ⟨1, mulTerm oneTerm (.var 0), .var 0⟩
  | .mulOne => ⟨1, mulTerm (.var 0) oneTerm, .var 0⟩
  | .complCompl => ⟨1, complTerm (complTerm (.var 0)), .var 0⟩
  | .zeroDef => ⟨0, zeroTerm, complTerm oneTerm⟩
  | .addDef => ⟨2, addTerm (.var 0) (.var 1),
      complTerm (mulTerm (complTerm (.var 0)) (complTerm (.var 1)))⟩

/-- Explicit finite set of `iUbandLang` equations axiomatizing `IMonoid`. -/
def iMonoidFinEquations : Set iUbandLang.FinEquation :=
  Set.range IMonoidEquationalAxiom.toFinEquation
theorem iMonoidFinEquations_def :
    iMonoidFinEquations = Set.range IMonoidEquationalAxiom.toFinEquation := rfl

/-- Multiplicative idempotency equation `x₀ * x₀ ≈ x₀` in `iUbandLang`. -/
def mulIdemFinEquation : iUbandLang.FinEquation := ⟨1, mulTerm (.var 0) (.var 0), .var 0⟩
theorem mulIdemFinEquation_def :
    mulIdemFinEquation = ⟨1, mulTerm (.var 0) (.var 0), .var 0⟩ := rfl

/-- Explicit finite set of `iUbandLang` equations axiomatizing `IUband`. -/
def iUbandFinEquations : Set iUbandLang.FinEquation :=
  insert mulIdemFinEquation iMonoidFinEquations
theorem iUbandFinEquations_def :
    iUbandFinEquations = insert mulIdemFinEquation iMonoidFinEquations := rfl

/-- `iMonoidFinEquations` is a finite set of equations. -/
theorem iMonoidFinEquations_finite : iMonoidFinEquations.Finite := by
  have : Finite IMonoidEquationalAxiom :=
    Finite.of_injective (f := fun
      | .mulAssoc => (0 : Fin 6) | .oneMul => 1 | .mulOne => 2
      | .complCompl => 3 | .zeroDef => 4 | .addDef => 5)
      (by intro a b h; cases a <;> cases b <;> simp_all)
  exact Set.finite_range _

/-- `iUbandFinEquations` is a finite set of equations. -/
theorem iUbandFinEquations_finite : iUbandFinEquations.Finite := iMonoidFinEquations_finite.insert _

/-- The equational variety of i-monoids in universe `w`. -/
def iMonoidVariety : Set (Bundled.{w} iUbandLang.Structure) :=
  iUbandLang.modelsFinEquations iMonoidFinEquations
theorem iMonoidVariety_def :
    iMonoidVariety.{w} = iUbandLang.modelsFinEquations iMonoidFinEquations := rfl

/-- The equational variety of i-ubands in universe `w`. -/
def iUbandVariety : Set (Bundled.{w} iUbandLang.Structure) :=
  iUbandLang.modelsFinEquations iUbandFinEquations
theorem iUbandVariety_def :
    iUbandVariety.{w} = iUbandLang.modelsFinEquations iUbandFinEquations := rfl

/-- Every i-uband in `iUbandVariety` belongs to `iMonoidVariety`. -/
theorem iUbandVariety_subset_iMonoidVariety : iUbandVariety.{w} ⊆ iMonoidVariety.{w} :=
  modelsFinEquations_anti (Set.subset_insert _ _)

/-- `iMonoidVariety` is an equational variety. -/
theorem isEquationalVariety_iMonoidVariety : IsEquationalVariety iMonoidVariety.{w} :=
  ⟨iMonoidFinEquations, rfl⟩
/-- `iUbandVariety` is an equational variety. -/
theorem isEquationalVariety_iUbandVariety : IsEquationalVariety iUbandVariety.{w} :=
  ⟨iUbandFinEquations, rfl⟩

/-- The variety of i-monoids as a closed element of `iUbandLang.hspClosureOperator`. -/
def iMonoidCloseds : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds :=
  ⟨iMonoidVariety.{w}, classHSP_modelsFinEquations iMonoidFinEquations⟩
theorem iMonoidCloseds_def :
    (iMonoidCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)) = iMonoidVariety.{w} := rfl

/-- The variety of i-ubands as a closed element of `iUbandLang.hspClosureOperator`. -/
def iUbandCloseds : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds :=
  ⟨iUbandVariety.{w}, classHSP_modelsFinEquations iUbandFinEquations⟩
theorem iUbandCloseds_def :
    (iUbandCloseds.{w} : Set (Bundled.{w} iUbandLang.Structure)) = iUbandVariety.{w} := rfl

/-- `iUbandCloseds` is a subvariety of `iMonoidCloseds`. -/
theorem iUbandCloseds_le_iMonoidCloseds : iUbandCloseds.{w} ≤ iMonoidCloseds.{w} :=
  iUbandVariety_subset_iMonoidVariety

private lemma satisfies_iMonoidEquationalAxiom (M : Type w) [IMonoid M]
    [iUbandLang.Structure M] [CompatibleIMonoidStructure M] (ax : IMonoidEquationalAxiom) :
    iUbandLang.SatisfiesEquation M (ax.toFinEquation).2.1 (ax.toFinEquation).2.2 := by
  cases ax <;> rw [IMonoidEquationalAxiom.toFinEquation, satisfiesEquation_iff] <;> intro v <;>
    simp [mul_assoc]

/-- Every `IMonoid M` (with any `CompatibleIMonoidStructure`) belongs to `iMonoidVariety`. -/
theorem bundled_mem_iMonoidVariety (M : Type w) [IMonoid M]
    [iUbandLang.Structure M] [CompatibleIMonoidStructure M] :
    Bundled.of (c := iUbandLang.Structure) M ∈ iMonoidVariety.{w} := by
  rw [iMonoidVariety_def, mem_modelsFinEquations_iff, iMonoidFinEquations_def]
  rintro _ ⟨ax, rfl⟩; exact satisfies_iMonoidEquationalAxiom M ax

/-- Every `IUband M` (with any `CompatibleIMonoidStructure`) belongs to `iUbandVariety`. -/
theorem bundled_mem_iUbandVariety (M : Type w) [IUband M]
    [iUbandLang.Structure M] [CompatibleIMonoidStructure M] :
    Bundled.of (c := iUbandLang.Structure) M ∈ iUbandVariety.{w} := by
  rw [iUbandVariety_def, mem_modelsFinEquations_iff, iUbandFinEquations_def]
  rintro e (rfl | ⟨ax, rfl⟩)
  · dsimp only [mulIdemFinEquation]
    refine satisfiesEquation_iff.mpr fun v : Fin 1 → M ↦ ?_
    change (mulTerm (.var 0) (.var 0)).realize v = v 0
    rw [realize_mulTerm, Term.realize_var, IsBand.mul_self]
  · exact satisfies_iMonoidEquationalAxiom M ax

section ReconstructStructure

private lemma realize_zero_raw {M : Type w} [iUbandLang.Structure M] {α : Type*} (v : α → M) :
    (zeroTerm : iUbandLang.Term α).realize v = Structure.funMap iUbandZeroFunc Fin.elim0 :=
  congrArg (Structure.funMap iUbandZeroFunc) (fin0_eta _)
private lemma realize_one_raw {M : Type w} [iUbandLang.Structure M] {α : Type*} (v : α → M) :
    (oneTerm : iUbandLang.Term α).realize v = Structure.funMap iUbandOneFunc Fin.elim0 :=
  congrArg (Structure.funMap iUbandOneFunc) (fin0_eta _)
private lemma realize_compl_raw {M : Type w} [iUbandLang.Structure M] {α : Type*}
    (t : iUbandLang.Term α) (v : α → M) :
    (complTerm t).realize v = Structure.funMap iUbandComplFunc ![t.realize v] :=
  congrArg (Structure.funMap iUbandComplFunc) (fin1_eta _)
private lemma realize_add_raw {M : Type w} [iUbandLang.Structure M] {α : Type*}
    (s t : iUbandLang.Term α) (v : α → M) :
    (addTerm s t).realize v = Structure.funMap iUbandAddFunc ![s.realize v, t.realize v] :=
  congrArg (Structure.funMap iUbandAddFunc) (fin2_eta _)
private lemma realize_mul_raw {M : Type w} [iUbandLang.Structure M] {α : Type*}
    (s t : iUbandLang.Term α) (v : α → M) :
    (mulTerm s t).realize v = Structure.funMap iUbandMulFunc ![s.realize v, t.realize v] :=
  congrArg (Structure.funMap iUbandMulFunc) (fin2_eta _)

/-- Reconstruct an `IMonoid M` from an `iUbandLang.Structure M` modeling `iMonoidVariety`. -/
@[instance_reducible]
def IMonoid.ofStructure (M : Type w) [iUbandLang.Structure M]
    (h : Bundled.of (c := iUbandLang.Structure) M ∈ iMonoidVariety.{w}) : IMonoid M where
  zero := Structure.funMap iUbandZeroFunc Fin.elim0
  one := Structure.funMap iUbandOneFunc Fin.elim0
  compl a := Structure.funMap iUbandComplFunc ![a]
  add a b := Structure.funMap iUbandAddFunc ![a, b]
  mul a b := Structure.funMap iUbandMulFunc ![a, b]
  mul_assoc a b c := by
    have H := satisfiesEquation_iff.mp ((mem_modelsFinEquations_iff.mp h) _ ⟨.mulAssoc, rfl⟩)
      ![a, b, c]
    simp only [IMonoidEquationalAxiom.toFinEquation, realize_mul_raw, Term.realize_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at H
    exact H
  one_mul a := by
    have H := satisfiesEquation_iff.mp ((mem_modelsFinEquations_iff.mp h) _ ⟨.oneMul, rfl⟩) ![a]
    simp only [IMonoidEquationalAxiom.toFinEquation, realize_mul_raw, realize_one_raw,
      Term.realize_var, Matrix.cons_val_zero] at H; exact H
  mul_one a := by
    have H := satisfiesEquation_iff.mp ((mem_modelsFinEquations_iff.mp h) _ ⟨.mulOne, rfl⟩) ![a]
    simp only [IMonoidEquationalAxiom.toFinEquation, realize_mul_raw, realize_one_raw,
      Term.realize_var, Matrix.cons_val_zero] at H; exact H
  compl_compl a := by
    have H := satisfiesEquation_iff.mp ((mem_modelsFinEquations_iff.mp h) _ ⟨.complCompl, rfl⟩) ![a]
    simp only [IMonoidEquationalAxiom.toFinEquation, realize_compl_raw, Term.realize_var,
      Matrix.cons_val_zero] at H; exact H
  zero_eq_compl_one := by
    have H := satisfiesEquation_iff.mp ((mem_modelsFinEquations_iff.mp h) _ ⟨.zeroDef, rfl⟩)
      Fin.elim0
    simp only [IMonoidEquationalAxiom.toFinEquation, realize_zero_raw, realize_compl_raw,
      realize_one_raw] at H; exact H
  add_eq_compl_mul_compl a b := by
    have H := satisfiesEquation_iff.mp ((mem_modelsFinEquations_iff.mp h) _ ⟨.addDef, rfl⟩) ![a, b]
    simp only [IMonoidEquationalAxiom.toFinEquation, realize_add_raw, realize_compl_raw,
      realize_mul_raw, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] at H; exact H

/-- The `instStructureIMonoid` induced by `IMonoid.ofStructure M h` equals the given
`iUbandLang.Structure M`. -/
@[simp] theorem IMonoid.instStructure_ofStructure (M : Type w) [str : iUbandLang.Structure M]
    (h : Bundled.of (c := iUbandLang.Structure) M ∈ iMonoidVariety.{w}) :
    @instStructureIMonoid M (IMonoid.ofStructure M h) = str := by
  apply Language.Structure.ext
  · funext _ f x; cases f
    · exact congrArg (Structure.funMap iUbandZeroFunc) (fin0_eta x).symm
    · exact congrArg (Structure.funMap iUbandOneFunc) (fin0_eta x).symm
    · exact congrArg (Structure.funMap iUbandComplFunc) (fin1_eta x).symm
    · exact congrArg (Structure.funMap iUbandAddFunc) (fin2_eta x).symm
    · exact congrArg (Structure.funMap iUbandMulFunc) (fin2_eta x).symm
  · funext _ r; exact Empty.elim r

/-- Reconstruct an `IUband M` from an `iUbandLang.Structure M` modeling `iUbandVariety`. -/
@[instance_reducible]
def IUband.ofStructure (M : Type w) [iUbandLang.Structure M]
    (h : Bundled.of (c := iUbandLang.Structure) M ∈ iUbandVariety.{w}) : IUband M :=
  { IMonoid.ofStructure M (iUbandVariety_subset_iMonoidVariety h) with
    mul_idem := fun a ↦ by
      have hidem : iUbandLang.SatisfiesEquation M mulIdemFinEquation.2.1 mulIdemFinEquation.2.2 :=
        (mem_modelsFinEquations_iff.mp h) mulIdemFinEquation (Set.mem_insert _ _)
      have H := satisfiesEquation_iff.mp hidem ![a]
      simp only [mulIdemFinEquation_def, realize_mul_raw, Term.realize_var,
        Matrix.cons_val_zero] at H; exact H }

/-- The `instStructureIMonoid` induced by `IUband.ofStructure M h` equals the given
`iUbandLang.Structure M`. -/
theorem IUband.instStructure_ofStructure (M : Type w) [str : iUbandLang.Structure M]
    (h : Bundled.of (c := iUbandLang.Structure) M ∈ iUbandVariety.{w}) :
    @instStructureIMonoid M (IUband.ofStructure M h).toIMonoid = str :=
  IMonoid.instStructure_ofStructure M (iUbandVariety_subset_iMonoidVariety h)

end ReconstructStructure

/-- A bundled `iUbandLang`-structure `A` lies in `iMonoidVariety` iff `A` carries an `IMonoid`
structure whose `instStructureIMonoid` equals `A.str`. -/
theorem mem_iMonoidVariety_iff {A : Bundled.{w} iUbandLang.Structure} :
    A ∈ iMonoidVariety.{w} ↔ ∃ inst : IMonoid A, @instStructureIMonoid A inst = A.str := by
  rcases A with ⟨M, str⟩
  change Bundled.mk M str ∈ iMonoidVariety.{w} ↔
    ∃ inst : IMonoid M, @instStructureIMonoid M inst = str
  refine ⟨fun h ↦ ⟨@IMonoid.ofStructure M str h, @IMonoid.instStructure_ofStructure M str h⟩, ?_⟩
  rintro ⟨inst, hstr⟩; subst hstr
  exact @bundled_mem_iMonoidVariety M inst (@instStructureIMonoid M inst)
    (@instCompatibleIMonoidStructure M inst)

/-- A bundled `iUbandLang`-structure `A` lies in `iUbandVariety` iff `A` carries an `IUband`
structure whose `instStructureIMonoid` equals `A.str`. -/
theorem mem_iUbandVariety_iff {A : Bundled.{w} iUbandLang.Structure} :
    A ∈ iUbandVariety.{w} ↔
      ∃ inst : IUband A, @instStructureIMonoid A inst.toIMonoid = A.str := by
  rcases A with ⟨M, str⟩
  change Bundled.mk M str ∈ iUbandVariety.{w} ↔
    ∃ inst : IUband M, @instStructureIMonoid M inst.toIMonoid = str
  refine ⟨fun h ↦ ⟨@IUband.ofStructure M str h, @IUband.instStructure_ofStructure M str h⟩, ?_⟩
  rintro ⟨inst, hstr⟩; subst hstr
  exact @bundled_mem_iUbandVariety M inst (@instStructureIMonoid M inst.toIMonoid)
    (@instCompatibleIMonoidStructure M inst.toIMonoid)

/-- The equational variety `V(A)` in universe `w` generated by an `iUbandLang`-algebra
`A : Type u`, realized as a closed element of `iUbandLang.hspClosureOperator.{0, 0, w}`. -/
def iUbandVarGen (A : Type u) [iUbandLang.Structure A] :
    (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds :=
  ⟨iUbandLang.modelsFinEquations.{0, 0, w} (iUbandLang.finEqTheory A),
   iUbandLang.classHSP_modelsFinEquations _⟩

/-- Definitional equality for the underlying class of `iUbandVarGen`. -/
theorem iUbandVarGen_def (A : Type u) [iUbandLang.Structure A] :
    (iUbandVarGen.{u, w} A : Set (Bundled.{w} iUbandLang.Structure)) =
      iUbandLang.modelsFinEquations.{0, 0, w} (iUbandLang.finEqTheory A) := rfl

/-- Realization of `iUbandVarGen A` as the `HSP` closure of `{A}` at the same universe level. -/
theorem iUbandVarGen_eq_classHSP (A : Type w) [iUbandLang.Structure A] :
    (iUbandVarGen.{w, w} A : Set (Bundled.{w} iUbandLang.Structure)) =
      iUbandLang.classHSP {Bundled.of (c := iUbandLang.Structure) A} := by
  rw [iUbandVarGen_def, finEqTheory_eq_finEquationalTheory_singleton,
    modelsFinEquations_finEquationalTheory_eq_classHSP.{0, 0, w}]

/-- For any `IUband A`, the variety `iUbandVarGen A` generated by `A` is a subvariety of
`iUbandCloseds`. -/
theorem iUbandVarGen_le_iUbandCloseds (A : Type u) [IUband A] :
    iUbandVarGen.{u, w} A ≤ iUbandCloseds.{w} := fun _ hB e he ↦
  hB e (mem_modelsFinEquations_iff.mp (bundled_mem_iUbandVariety A) e he)

/-- **Tarski / Birkhoff Equational Characterization of `V(A)`**: a `w`-small `iUbandLang`-algebra
`B` belongs to `iUbandVarGen.{u, w} A` if and only if `B` satisfies every finitary equation in the
equational theory `iUbandLang.finEqTheory A` of `A`. -/
theorem bundled_mem_iUbandVarGen_iff (A : Type u) [iUbandLang.Structure A]
    (B : Type w) [iUbandLang.Structure B] :
    Bundled.of (c := iUbandLang.Structure) B ∈
        (iUbandVarGen.{u, w} A : Set (Bundled.{w} iUbandLang.Structure)) ↔
      ∀ e ∈ iUbandLang.finEqTheory A, iUbandLang.SatisfiesEquation B e.2.1 e.2.2 :=
  mem_modelsFinEquations_iff

end Papers.arxiv_2503_10816
