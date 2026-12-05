module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Carrara, Michele Pra Baldi,
   "The external version of a subclassical logic", arXiv:2502.08257,
   https://arxiv.org/abs/2502.08257v1, DOI: https://doi.org/10.1017/s1755020325100993. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08257.Subclassical

/-!
# Concrete Three-Valued Algebras, Figure 1 Discrepancy, and Example 3.2 Logics

Formalization of `ImpPropLang` (`⟨∧, ∨, ¬, →⟩`), Figure 1 truth tables (`skAnd`–`z3Imp`),
tagged carriers (`SKVal`–`Z3Val`), the compiled Figure 1 `S₃` source-table refutation
(`matS3Source`, `not_isSubreduct_bool_s3Source`, `not_isSubclassicalMatrix_matS3Source`), and
Example 3.2 matrices and logics (`K₃`, `LP`, `B`, `PWK`, `RM₃`, `S`, `S_t`, `Ł₃`, `J₃`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), following Carrara and Pra
Baldi, *The external version of a subclassical logic* (`arXiv:2502.08257v1`).

## Main declarations

- `ImpPropFunc`, `ImpPropLang`, `impPropClassicalHom`, `impPropAnd`–`semImp`: language
  `⟨∧, ∨, ¬, →⟩`.
- `skAnd`–`z3Imp`, `SKVal`–`Z3Val`: Figure 1 truth tables and tagged three-valued carriers.
- `matS3Source`, `not_isSubreduct_bool_s3Source`, `not_isSubclassicalMatrix_matS3Source`:
  compiled Figure 1 `S₃` source-table refutation (`0 ∨^{S₃} 0 = 1`).
- `matK3`–`matJ3`, `logicK3`–`logicJ3`, `isSubclassicalMatrix_mat*`, `zeroVal_mat*`,
  `halfVal_mat*`, `oneVal_mat*`, `isSubclassicalDefiningMatrix_mat*`, `isSubclassicalAt_logic*`:
  Example 3.2 matrices, logics, canonical values, and defining-matrix proofs.

## Source correspondence

- `main.tex` (`arXiv:2502.08257v1`): Figure 1, Example 3.2.
- Formalization note (`main.tex:403`): Figure 1 prints `0 ∨^{S₃} 0 = 1`, refuted by
  `not_isSubreduct_bool_s3Source`; `s3Or` repairs `0 ∨^{S₃} 0 = 0`.
-/

public section

universe uV w

namespace Papers.arxiv_2502_08257

open FirstOrder Language LogicalMatrix

/-! ### 1. Expanded Language `ImpPropLang` and Figure 1 Operations -/

/-- Function symbols of the expanded propositional language `⟨∧, ∨, ¬, →⟩` (`⟨2, 2, 1, 2⟩`). -/
inductive ImpPropFunc : ℕ → Type
  /-- Binary conjunction symbol `∧`. -/ | andSym : ImpPropFunc 2
  /-- Binary disjunction symbol `∨`. -/ | orSym : ImpPropFunc 2
  /-- Binary implication symbol `→`. -/ | impSym : ImpPropFunc 2
  /-- Unary negation symbol `¬`. -/ | negSym : ImpPropFunc 1

/-- Algebraic language of propositional logic with implication `⟨∧, ∨, ¬, →⟩`. -/
abbrev ImpPropLang : Language.{0, 0} where
  Functions := ImpPropFunc
  Relations _ := Empty

/-- `ImpPropLang` has no relation symbols. -/
instance instIsAlgebraicImpPropLang : ImpPropLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Canonical fragment inclusion `classicalPropLang →ᴸ ImpPropLang`. -/
@[expose] def impPropClassicalHom : classicalPropLang →ᴸ ImpPropLang where
  onFunction
    | _, .andSym => ImpPropFunc.andSym
    | _, .orSym => ImpPropFunc.orSym
    | _, .negSym => ImpPropFunc.negSym
  onRelation _ r := Empty.elim r
theorem impPropClassicalHom_def :
    impPropClassicalHom =
      ⟨fun | _, .andSym => .andSym | _, .orSym => .orSym | _, .negSym => .negSym,
        fun _ r ↦ Empty.elim r⟩ := rfl
@[simp] theorem impPropClassicalHom_andSym :
    impPropClassicalHom.onFunction .andSym = ImpPropFunc.andSym := rfl
@[simp] theorem impPropClassicalHom_orSym :
    impPropClassicalHom.onFunction .orSym = ImpPropFunc.orSym := rfl
@[simp] theorem impPropClassicalHom_negSym :
    impPropClassicalHom.onFunction .negSym = ImpPropFunc.negSym := rfl

/-- `impPropClassicalHom` is injective on symbols. -/
theorem impPropClassicalHom_injective : impPropClassicalHom.Injective := by
  refine ⟨fun {n} f₁ f₂ hf ↦ ?_, fun {_} r ↦ Empty.elim r⟩
  cases f₁ <;> cases f₂ <;> first | rfl | exact absurd hf (by simp)

section ImpPropConnectives

variable {Var : Type uV}

/-- Syntactic conjunction `φ ∧ ψ` in `ImpPropLang`. -/
@[expose] def impPropAnd (φ ψ : ImpPropLang.Term Var) : ImpPropLang.Term Var :=
  Functions.apply₂ ImpPropFunc.andSym φ ψ
theorem impPropAnd_def (φ ψ : ImpPropLang.Term Var) :
    impPropAnd φ ψ = Functions.apply₂ ImpPropFunc.andSym φ ψ := rfl

/-- Syntactic disjunction `φ ∨ ψ` in `ImpPropLang`. -/
@[expose] def impPropOr (φ ψ : ImpPropLang.Term Var) : ImpPropLang.Term Var :=
  Functions.apply₂ ImpPropFunc.orSym φ ψ
theorem impPropOr_def (φ ψ : ImpPropLang.Term Var) :
    impPropOr φ ψ = Functions.apply₂ ImpPropFunc.orSym φ ψ := rfl

/-- Syntactic implication `φ → ψ` in `ImpPropLang`. -/
@[expose] def impPropImp (φ ψ : ImpPropLang.Term Var) : ImpPropLang.Term Var :=
  Functions.apply₂ ImpPropFunc.impSym φ ψ
theorem impPropImp_def (φ ψ : ImpPropLang.Term Var) :
    impPropImp φ ψ = Functions.apply₂ ImpPropFunc.impSym φ ψ := rfl

/-- Syntactic negation `¬φ` in `ImpPropLang`. -/
@[expose] def impPropNeg (φ : ImpPropLang.Term Var) : ImpPropLang.Term Var :=
  Functions.apply₁ ImpPropFunc.negSym φ
theorem impPropNeg_def (φ : ImpPropLang.Term Var) :
    impPropNeg φ = Functions.apply₁ ImpPropFunc.negSym φ := rfl

@[simp] theorem fragAnd_impPropClassicalHom (φ ψ : ImpPropLang.Term Var) :
    fragAnd impPropClassicalHom φ ψ = impPropAnd φ ψ := rfl
@[simp] theorem fragOr_impPropClassicalHom (φ ψ : ImpPropLang.Term Var) :
    fragOr impPropClassicalHom φ ψ = impPropOr φ ψ := rfl
@[simp] theorem fragNeg_impPropClassicalHom (φ : ImpPropLang.Term Var) :
    fragNeg impPropClassicalHom φ = impPropNeg φ := rfl

/-- Semantic implication `a →^B b` on any `ImpPropLang.Structure B`. -/
@[expose] def semImp {B : Type w} [ImpPropLang.Structure B] (a b : B) : B :=
  Structure.funMap (L := ImpPropLang) ImpPropFunc.impSym ![a, b]
theorem semImp_def {B : Type w} [ImpPropLang.Structure B] (a b : B) :
    semImp a b = Structure.funMap (L := ImpPropLang) ImpPropFunc.impSym ![a, b] := rfl

@[simp, grind =] theorem realize_impPropAnd {B : Type w} [ImpPropLang.Structure B]
    (φ ψ : ImpPropLang.Term Var) (v : Var → B) :
    (impPropAnd φ ψ).realize v = semAnd impPropClassicalHom (φ.realize v) (ψ.realize v) := by
  rw [impPropAnd_def, semAnd_def, Term.realize_functions_apply₂]; rfl

@[simp, grind =] theorem realize_impPropOr {B : Type w} [ImpPropLang.Structure B]
    (φ ψ : ImpPropLang.Term Var) (v : Var → B) :
    (impPropOr φ ψ).realize v = semOr impPropClassicalHom (φ.realize v) (ψ.realize v) := by
  rw [impPropOr_def, semOr_def, Term.realize_functions_apply₂]; rfl

@[simp, grind =] theorem realize_impPropImp {B : Type w} [ImpPropLang.Structure B]
    (φ ψ : ImpPropLang.Term Var) (v : Var → B) :
    (impPropImp φ ψ).realize v = semImp (φ.realize v) (ψ.realize v) := by
  rw [impPropImp_def, semImp_def, Term.realize_functions_apply₂]

@[simp, grind =] theorem realize_impPropNeg {B : Type w} [ImpPropLang.Structure B]
    (φ : ImpPropLang.Term Var) (v : Var → B) :
    (impPropNeg φ).realize v = semNeg impPropClassicalHom (φ.realize v) := by
  rw [impPropNeg_def, semNeg_def, Term.realize_functions_apply₁]; rfl

end ImpPropConnectives

/-! #### Figure 1 Truth Tables on `ThreeVal` -/

/-- Strong Kleene conjunction `∧^{SK}` (Figure 1, also used in `L₃` and `Z₃`). -/
@[expose] def skAnd : ThreeVal → ThreeVal → ThreeVal
  | .zero, _ => .zero
  | .half, .zero => .zero
  | .half, _ => .half
  | .one, y => y
theorem skAnd_def (x y : ThreeVal) : skAnd x y = match x, y with
  | .zero, _ => .zero | .half, .zero => .zero | .half, _ => .half | .one, z => z := rfl

/-- Strong Kleene disjunction `∨^{SK}` (Figure 1, also used in `L₃` and `Z₃`). -/
@[expose] def skOr : ThreeVal → ThreeVal → ThreeVal
  | .zero, y => y
  | .half, .one => .one
  | .half, _ => .half
  | .one, _ => .one
theorem skOr_def (x y : ThreeVal) : skOr x y = match x, y with
  | .zero, z => z | .half, .one => .one | .half, _ => .half | .one, _ => .one := rfl

/-- Weak Kleene (Bochvar internal) conjunction `∧^{WK}` (Figure 1). -/
@[expose] def wkAnd : ThreeVal → ThreeVal → ThreeVal
  | .half, _ => .half
  | _, .half => .half
  | .one, .one => .one
  | _, _ => .zero
theorem wkAnd_def (x y : ThreeVal) : wkAnd x y = match x, y with
  | .half, _ => .half | _, .half => .half | .one, .one => .one | _, _ => .zero := rfl

/-- Weak Kleene (Bochvar internal) disjunction `∨^{WK}` (Figure 1). -/
@[expose] def wkOr : ThreeVal → ThreeVal → ThreeVal
  | .half, _ => .half
  | _, .half => .half
  | .zero, .zero => .zero
  | _, _ => .one
theorem wkOr_def (x y : ThreeVal) : wkOr x y = match x, y with
  | .half, _ => .half | _, .half => .half | .zero, .zero => .zero | _, _ => .one := rfl

/-- Łukasiewicz implication `→^{L₃}` (Figure 1). -/
@[expose] def l3Imp : ThreeVal → ThreeVal → ThreeVal
  | .zero, _ => .one
  | .half, .zero => .half
  | .half, _ => .one
  | .one, y => y
theorem l3Imp_def (x y : ThreeVal) : l3Imp x y = match x, y with
  | .zero, _ => .one | .half, .zero => .half | .half, _ => .one | .one, z => z := rfl

/-- Sobociński conjunction `∧^{S₃}` (Figure 1). -/
@[expose] def s3And : ThreeVal → ThreeVal → ThreeVal
  | .zero, _ => .zero
  | .half, .zero => .zero
  | .half, .half => .half
  | .half, .one => .one
  | .one, .zero => .zero
  | .one, _ => .one
theorem s3And_def (x y : ThreeVal) : s3And x y = match x, y with
  | .zero, _ => .zero | .half, .zero => .zero | .half, .half => .half
  | .half, .one => .one | .one, .zero => .zero | .one, _ => .one := rfl

/-- Compiled source disjunction `∨^{S₃}` in Figure 1 (`0 ∨ 0 = 1`, `main.tex:403`). -/
@[expose] def s3SourceOr : ThreeVal → ThreeVal → ThreeVal
  | .zero, .zero => .one
  | .zero, .half => .zero
  | .zero, .one => .one
  | .half, .zero => .zero
  | .half, .half => .half
  | .half, .one => .one
  | .one, _ => .one
theorem s3SourceOr_def (x y : ThreeVal) : s3SourceOr x y = match x, y with
  | .zero, .zero => .one | .zero, .half => .zero | .zero, .one => .one
  | .half, .zero => .zero | .half, .half => .half | .half, .one => .one
  | .one, _ => .one := rfl

/-- Repaired Sobociński disjunction `∨^{S₃}` (`0 ∨ 0 = 0`, De Morgan dual of `s3And`). -/
@[expose] def s3Or : ThreeVal → ThreeVal → ThreeVal
  | .zero, .zero => .zero
  | .zero, .half => .zero
  | .zero, .one => .one
  | .half, .zero => .zero
  | .half, .half => .half
  | .half, .one => .one
  | .one, _ => .one
theorem s3Or_def (x y : ThreeVal) : s3Or x y = match x, y with
  | .zero, .zero => .zero | .zero, .half => .zero | .zero, .one => .one
  | .half, .zero => .zero | .half, .half => .half | .half, .one => .one
  | .one, _ => .one := rfl

/-- `RM₃` implication `→^{Z₃}` (Figure 1). -/
@[expose] def z3Imp : ThreeVal → ThreeVal → ThreeVal
  | .zero, _ => .one
  | .half, y => y
  | .one, .one => .one
  | .one, _ => .zero
theorem z3Imp_def (x y : ThreeVal) : z3Imp x y = match x, y with
  | .zero, _ => .one | .half, z => z | .one, .one => .one | .one, _ => .zero := rfl

/-! ### 2. Tagged Three-Valued Carrier Structures -/

/-- Carrier of the strong Kleene algebra `SK` (`⟨∧^{SK}, ∨^{SK}, ¬⟩`). -/
@[ext] structure SKVal : Type where
  /-- Wraps a truth value `val : ThreeVal` in `SKVal`. -/ ofVal ::
  /-- Underlying truth value in `ThreeVal`. -/ val : ThreeVal
  deriving DecidableEq

namespace SKVal
@[simp] theorem val_ofVal (x : ThreeVal) : (ofVal x).val = x := rfl
theorem ofVal_inj {x y : ThreeVal} : ofVal x = ofVal y ↔ x = y := by simp
/-- Canonical equivalence `ThreeVal ≃ SKVal`. -/
@[expose] def equiv : ThreeVal ≃ SKVal := ⟨ofVal, val, fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem equiv_def : equiv = ⟨ofVal, val, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl
@[simp] theorem equiv_apply (x : ThreeVal) : equiv x = ofVal x := rfl
@[simp] theorem equiv_symm_apply (x : SKVal) : equiv.symm x = x.val := rfl
instance instFintype : Fintype SKVal := Fintype.ofEquiv ThreeVal equiv
@[simp] theorem fintype_card : Fintype.card SKVal = 3 := Fintype.card_congr equiv.symm
@[grind =] theorem nat_card : Nat.card SKVal = 3 := by simp
instance instStructure : classicalPropLang.Structure SKVal where
  funMap
    | .andSym, xs => ofVal (skAnd (xs 0).val (xs 1).val)
    | .orSym, xs => ofVal (skOr (xs 0).val (xs 1).val)
    | .negSym, xs => ofVal (xs 0).val.neg
  RelMap r _ := Empty.elim r
@[simp, grind =] theorem semAnd_eq (a b : SKVal) :
    semAnd (LHom.id classicalPropLang) a b = ofVal (skAnd a.val b.val) := rfl
@[simp, grind =] theorem semOr_eq (a b : SKVal) :
    semOr (LHom.id classicalPropLang) a b = ofVal (skOr a.val b.val) := rfl
@[simp, grind =] theorem semNeg_eq (a : SKVal) :
    semNeg (LHom.id classicalPropLang) a = ofVal a.val.neg := rfl
end SKVal

/-- Carrier of the weak Kleene algebra `WK` (`⟨∧^{WK}, ∨^{WK}, ¬⟩`). -/
@[ext] structure WKVal : Type where
  /-- Wraps a truth value `val : ThreeVal` in `WKVal`. -/ ofVal ::
  /-- Underlying truth value in `ThreeVal`. -/ val : ThreeVal
  deriving DecidableEq

namespace WKVal
@[simp] theorem val_ofVal (x : ThreeVal) : (ofVal x).val = x := rfl
theorem ofVal_inj {x y : ThreeVal} : ofVal x = ofVal y ↔ x = y := by simp
/-- Canonical equivalence `ThreeVal ≃ WKVal`. -/
@[expose] def equiv : ThreeVal ≃ WKVal := ⟨ofVal, val, fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem equiv_def : equiv = ⟨ofVal, val, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl
@[simp] theorem equiv_apply (x : ThreeVal) : equiv x = ofVal x := rfl
@[simp] theorem equiv_symm_apply (x : WKVal) : equiv.symm x = x.val := rfl
instance instFintype : Fintype WKVal := Fintype.ofEquiv ThreeVal equiv
@[simp] theorem fintype_card : Fintype.card WKVal = 3 := Fintype.card_congr equiv.symm
@[grind =] theorem nat_card : Nat.card WKVal = 3 := by simp
instance instStructure : classicalPropLang.Structure WKVal where
  funMap
    | .andSym, xs => ofVal (wkAnd (xs 0).val (xs 1).val)
    | .orSym, xs => ofVal (wkOr (xs 0).val (xs 1).val)
    | .negSym, xs => ofVal (xs 0).val.neg
  RelMap r _ := Empty.elim r
@[simp, grind =] theorem semAnd_eq (a b : WKVal) :
    semAnd (LHom.id classicalPropLang) a b = ofVal (wkAnd a.val b.val) := rfl
@[simp, grind =] theorem semOr_eq (a b : WKVal) :
    semOr (LHom.id classicalPropLang) a b = ofVal (wkOr a.val b.val) := rfl
@[simp, grind =] theorem semNeg_eq (a : WKVal) :
    semNeg (LHom.id classicalPropLang) a = ofVal a.val.neg := rfl
end WKVal

/-- Carrier of the repaired Sobociński algebra `S₃` (`⟨∧^{S₃}, ∨^{S₃}, ¬⟩`). -/
@[ext] structure S3Val : Type where
  /-- Wraps a truth value `val : ThreeVal` in `S3Val`. -/ ofVal ::
  /-- Underlying truth value in `ThreeVal`. -/ val : ThreeVal
  deriving DecidableEq

namespace S3Val
@[simp] theorem val_ofVal (x : ThreeVal) : (ofVal x).val = x := rfl
theorem ofVal_inj {x y : ThreeVal} : ofVal x = ofVal y ↔ x = y := by simp
/-- Canonical equivalence `ThreeVal ≃ S3Val`. -/
@[expose] def equiv : ThreeVal ≃ S3Val := ⟨ofVal, val, fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem equiv_def : equiv = ⟨ofVal, val, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl
@[simp] theorem equiv_apply (x : ThreeVal) : equiv x = ofVal x := rfl
@[simp] theorem equiv_symm_apply (x : S3Val) : equiv.symm x = x.val := rfl
instance instFintype : Fintype S3Val := Fintype.ofEquiv ThreeVal equiv
@[simp] theorem fintype_card : Fintype.card S3Val = 3 := Fintype.card_congr equiv.symm
@[grind =] theorem nat_card : Nat.card S3Val = 3 := by simp
instance instStructure : classicalPropLang.Structure S3Val where
  funMap
    | .andSym, xs => ofVal (s3And (xs 0).val (xs 1).val)
    | .orSym, xs => ofVal (s3Or (xs 0).val (xs 1).val)
    | .negSym, xs => ofVal (xs 0).val.neg
  RelMap r _ := Empty.elim r
@[simp, grind =] theorem semAnd_eq (a b : S3Val) :
    semAnd (LHom.id classicalPropLang) a b = ofVal (s3And a.val b.val) := rfl
@[simp, grind =] theorem semOr_eq (a b : S3Val) :
    semOr (LHom.id classicalPropLang) a b = ofVal (s3Or a.val b.val) := rfl
@[simp, grind =] theorem semNeg_eq (a : S3Val) :
    semNeg (LHom.id classicalPropLang) a = ofVal a.val.neg := rfl
end S3Val

/-- Carrier of the unedited Figure 1 source table `S₃Source` (`0 ∨ 0 = 1`). -/
@[ext] structure S3SourceVal : Type where
  /-- Wraps a truth value `val : ThreeVal` in `S3SourceVal`. -/ ofVal ::
  /-- Underlying truth value in `ThreeVal`. -/ val : ThreeVal
  deriving DecidableEq

namespace S3SourceVal
@[simp] theorem val_ofVal (x : ThreeVal) : (ofVal x).val = x := rfl
theorem ofVal_inj {x y : ThreeVal} : ofVal x = ofVal y ↔ x = y := by simp
/-- Canonical equivalence `ThreeVal ≃ S3SourceVal`. -/
@[expose] def equiv : ThreeVal ≃ S3SourceVal := ⟨ofVal, val, fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem equiv_def : equiv = ⟨ofVal, val, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl
@[simp] theorem equiv_apply (x : ThreeVal) : equiv x = ofVal x := rfl
@[simp] theorem equiv_symm_apply (x : S3SourceVal) : equiv.symm x = x.val := rfl
instance instFintype : Fintype S3SourceVal := Fintype.ofEquiv ThreeVal equiv
@[simp] theorem fintype_card : Fintype.card S3SourceVal = 3 := Fintype.card_congr equiv.symm
@[grind =] theorem nat_card : Nat.card S3SourceVal = 3 := by simp
instance instStructure : classicalPropLang.Structure S3SourceVal where
  funMap
    | .andSym, xs => ofVal (s3And (xs 0).val (xs 1).val)
    | .orSym, xs => ofVal (s3SourceOr (xs 0).val (xs 1).val)
    | .negSym, xs => ofVal (xs 0).val.neg
  RelMap r _ := Empty.elim r
@[simp, grind =] theorem semAnd_eq (a b : S3SourceVal) :
    semAnd (LHom.id classicalPropLang) a b = ofVal (s3And a.val b.val) := rfl
@[simp, grind =] theorem semOr_eq (a b : S3SourceVal) :
    semOr (LHom.id classicalPropLang) a b = ofVal (s3SourceOr a.val b.val) := rfl
@[simp, grind =] theorem semNeg_eq (a : S3SourceVal) :
    semNeg (LHom.id classicalPropLang) a = ofVal a.val.neg := rfl
end S3SourceVal

/-- Carrier of the three-valued Łukasiewicz algebra `L₃` (`⟨∧^{SK}, ∨^{SK}, ¬, →^{L₃}⟩`). -/
@[ext] structure L3Val : Type where
  /-- Wraps a truth value `val : ThreeVal` in `L3Val`. -/ ofVal ::
  /-- Underlying truth value in `ThreeVal`. -/ val : ThreeVal
  deriving DecidableEq

namespace L3Val
@[simp] theorem val_ofVal (x : ThreeVal) : (ofVal x).val = x := rfl
theorem ofVal_inj {x y : ThreeVal} : ofVal x = ofVal y ↔ x = y := by simp
/-- Canonical equivalence `ThreeVal ≃ L3Val`. -/
@[expose] def equiv : ThreeVal ≃ L3Val := ⟨ofVal, val, fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem equiv_def : equiv = ⟨ofVal, val, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl
@[simp] theorem equiv_apply (x : ThreeVal) : equiv x = ofVal x := rfl
@[simp] theorem equiv_symm_apply (x : L3Val) : equiv.symm x = x.val := rfl
instance instFintype : Fintype L3Val := Fintype.ofEquiv ThreeVal equiv
@[simp] theorem fintype_card : Fintype.card L3Val = 3 := Fintype.card_congr equiv.symm
@[grind =] theorem nat_card : Nat.card L3Val = 3 := by simp
instance instStructure : ImpPropLang.Structure L3Val where
  funMap
    | .andSym, xs => ofVal (skAnd (xs 0).val (xs 1).val)
    | .orSym, xs => ofVal (skOr (xs 0).val (xs 1).val)
    | .impSym, xs => ofVal (l3Imp (xs 0).val (xs 1).val)
    | .negSym, xs => ofVal (xs 0).val.neg
  RelMap r _ := Empty.elim r
@[simp, grind =] theorem semAnd_eq (a b : L3Val) :
    semAnd impPropClassicalHom a b = ofVal (skAnd a.val b.val) := rfl
@[simp, grind =] theorem semOr_eq (a b : L3Val) :
    semOr impPropClassicalHom a b = ofVal (skOr a.val b.val) := rfl
@[simp, grind =] theorem semImp_eq (a b : L3Val) :
    semImp a b = ofVal (l3Imp a.val b.val) := rfl
@[simp, grind =] theorem semNeg_eq (a : L3Val) :
    semNeg impPropClassicalHom a = ofVal a.val.neg := rfl
end L3Val

/-- Carrier of the `RM₃` defining algebra `Z₃` (`⟨∧^{SK}, ∨^{SK}, ¬, →^{Z₃}⟩`). -/
@[ext] structure Z3Val : Type where
  /-- Wraps a truth value `val : ThreeVal` in `Z3Val`. -/ ofVal ::
  /-- Underlying truth value in `ThreeVal`. -/ val : ThreeVal
  deriving DecidableEq

namespace Z3Val
@[simp] theorem val_ofVal (x : ThreeVal) : (ofVal x).val = x := rfl
theorem ofVal_inj {x y : ThreeVal} : ofVal x = ofVal y ↔ x = y := by simp
/-- Canonical equivalence `ThreeVal ≃ Z3Val`. -/
@[expose] def equiv : ThreeVal ≃ Z3Val := ⟨ofVal, val, fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem equiv_def : equiv = ⟨ofVal, val, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl
@[simp] theorem equiv_apply (x : ThreeVal) : equiv x = ofVal x := rfl
@[simp] theorem equiv_symm_apply (x : Z3Val) : equiv.symm x = x.val := rfl
instance instFintype : Fintype Z3Val := Fintype.ofEquiv ThreeVal equiv
@[simp] theorem fintype_card : Fintype.card Z3Val = 3 := Fintype.card_congr equiv.symm
@[grind =] theorem nat_card : Nat.card Z3Val = 3 := by simp
instance instStructure : ImpPropLang.Structure Z3Val where
  funMap
    | .andSym, xs => ofVal (skAnd (xs 0).val (xs 1).val)
    | .orSym, xs => ofVal (skOr (xs 0).val (xs 1).val)
    | .impSym, xs => ofVal (z3Imp (xs 0).val (xs 1).val)
    | .negSym, xs => ofVal (xs 0).val.neg
  RelMap r _ := Empty.elim r
@[simp, grind =] theorem semAnd_eq (a b : Z3Val) :
    semAnd impPropClassicalHom a b = ofVal (skAnd a.val b.val) := rfl
@[simp, grind =] theorem semOr_eq (a b : Z3Val) :
    semOr impPropClassicalHom a b = ofVal (skOr a.val b.val) := rfl
@[simp, grind =] theorem semImp_eq (a b : Z3Val) :
    semImp a b = ofVal (z3Imp a.val b.val) := rfl
@[simp, grind =] theorem semNeg_eq (a : Z3Val) :
    semNeg impPropClassicalHom a = ofVal a.val.neg := rfl
end Z3Val

/-! ### 3. Figure 1 Source Table (`S₃Source`) and Example 3.2 Matrices & Logics -/

/-- Source matrix `⟨S₃Source, {1, ½}⟩` using the compiled Figure 1 disjunction (`0 ∨ 0 = 1`). -/
@[expose] def matS3Source : classicalPropLang.LogicalMatrix.{0, 0, 0} :=
  LogicalMatrix.of classicalPropLang S3SourceVal {S3SourceVal.ofVal .one, S3SourceVal.ofVal .half}
theorem matS3Source_def : matS3Source = LogicalMatrix.of classicalPropLang S3SourceVal
    {S3SourceVal.ofVal .one, S3SourceVal.ofVal .half} := rfl
@[simp] theorem coe_matS3Source : (matS3Source : Type) = S3SourceVal := rfl
@[simp, grind =] theorem designated_matS3Source :
    matS3Source.designated = {S3SourceVal.ofVal .one, S3SourceVal.ofVal .half} := rfl

/-- **Source Table Refutation (Algebraic Subreduct)**: `boolClassicalMatrix` does not embed into
`S3SourceVal` (`0 ∨ 0 = 1` prevents any idempotent Boolean element with `¬b ≠ b`). -/
theorem not_isSubreduct_bool_s3Source :
    ¬ IsSubreduct (LHom.id classicalPropLang) boolClassicalMatrix S3SourceVal := by
  rintro ⟨emb⟩
  have hneg (b : Bool) : semNeg (LHom.id classicalPropLang) (emb (b : boolClassicalMatrix)) =
      emb ((!b : Bool) : boolClassicalMatrix) := by
    have hm := @Language.Embedding.map_fun classicalPropLang boolClassicalMatrix S3SourceVal
      _ ((LHom.id classicalPropLang).reduct S3SourceVal) emb 1 ClassicalPropFunc.negSym
      ![(b : boolClassicalMatrix)]
    have harg : (emb ∘ ![(b : boolClassicalMatrix)]) = ![emb (b : boolClassicalMatrix)] :=
      funext fun i ↦ by rw [Fin.eq_zero i]; rfl
    rw [semNeg_def, LHom.id_onFunction, ← harg]; exact hm.symm
  have hor (b : Bool) : semOr (LHom.id classicalPropLang) (emb (b : boolClassicalMatrix))
      (emb (b : boolClassicalMatrix)) = emb (b : boolClassicalMatrix) := by
    have hm := @Language.Embedding.map_fun classicalPropLang boolClassicalMatrix S3SourceVal
      _ ((LHom.id classicalPropLang).reduct S3SourceVal) emb 2 ClassicalPropFunc.orSym
      ![(b : boolClassicalMatrix), (b : boolClassicalMatrix)]
    have harg : (emb ∘ ![(b : boolClassicalMatrix), (b : boolClassicalMatrix)]) =
        ![emb (b : boolClassicalMatrix), emb (b : boolClassicalMatrix)] :=
      funext fun i ↦ Fin.cases rfl (fun j ↦ by rw [Fin.eq_zero j]; rfl) i
    have hor_bool : (Structure.funMap (L := classicalPropLang) ClassicalPropFunc.orSym
        ![(b : boolClassicalMatrix), (b : boolClassicalMatrix)]) =
        (b : boolClassicalMatrix) := by cases b <;> rfl
    rw [semOr_def, LHom.id_onFunction, ← harg]; exact hm.symm.trans (congrArg emb hor_bool)
  have hne : (emb (false : boolClassicalMatrix)).val ≠ (emb (true : boolClassicalMatrix)).val :=
    fun h ↦ Bool.false_ne_true (emb.injective (S3SourceVal.ext h))
  have h0 : s3SourceOr (emb (false : boolClassicalMatrix)).val
      (emb (false : boolClassicalMatrix)).val = (emb (false : boolClassicalMatrix)).val := by
    simpa [S3SourceVal.semOr_eq] using congrArg S3SourceVal.val (hor false)
  have h1 : s3SourceOr (emb (true : boolClassicalMatrix)).val
      (emb (true : boolClassicalMatrix)).val = (emb (true : boolClassicalMatrix)).val := by
    simpa [S3SourceVal.semOr_eq] using congrArg S3SourceVal.val (hor true)
  have hn0 : (emb (false : boolClassicalMatrix)).val.neg =
      (emb (true : boolClassicalMatrix)).val := by
    simpa [S3SourceVal.semNeg_eq] using congrArg S3SourceVal.val (hneg false)
  cases hfv : (emb (false : boolClassicalMatrix)).val <;>
    cases htv : (emb (true : boolClassicalMatrix)).val <;>
    simp only [hfv, htv, s3SourceOr, ThreeVal.neg_zero, ThreeVal.neg_half,
      ThreeVal.neg_one] at h0 h1 hn0 <;>
    first | exact absurd h0 (by decide) | exact absurd h1 (by decide) |
      exact absurd hn0 (by decide) | exact hne (hfv.trans htv.symm)

/-- No designated subset on `S3SourceVal` yields a subclassical matrix. -/
theorem not_isSubclassicalMatrix_matS3Source_of_designated (F : Set S3SourceVal) :
    ¬ IsSubclassicalMatrix (LHom.id classicalPropLang)
      (LogicalMatrix.of classicalPropLang S3SourceVal F) := fun h ↦
  not_isSubreduct_bool_s3Source (IsSubclassicalMatrix.isMatrixSubreduct h).isSubreduct

/-- **Source Table Refutation**: `matS3Source` is not a subclassical matrix. -/
theorem not_isSubclassicalMatrix_matS3Source :
    ¬ IsSubclassicalMatrix (LHom.id classicalPropLang) matS3Source :=
  not_isSubclassicalMatrix_matS3Source_of_designated _

private lemma isSubclassicalMatrix_of_threeValEquiv {L : Language.{0, 0}}
    (g : classicalPropLang →ᴸ L) (M : L.LogicalMatrix.{0, 0, 0}) (e : ThreeVal ≃ M)
    {fAnd fOr : ThreeVal → ThreeVal → ThreeVal}
    (hAnd : ∀ x y, semAnd g (e x) (e y) = e (fAnd x y))
    (hOr : ∀ x y, semOr g (e x) (e y) = e (fOr x y))
    (hNeg : ∀ x, semNeg g (e x) = e x.neg)
    (hand_b : ∀ a b : Bool,
      fAnd (ThreeVal.ofBool a) (ThreeVal.ofBool b) = ThreeVal.ofBool (a && b))
    (hor_b : ∀ a b : Bool,
      fOr (ThreeVal.ofBool a) (ThreeVal.ofBool b) = ThreeVal.ofBool (a || b))
    (hdes : ∀ b : Bool, e (ThreeVal.ofBool b) ∈ M.designated ↔ b = true) :
    IsSubclassicalMatrix g M := by
  have : Finite M := Finite.of_equiv ThreeVal e
  have hcard : Nat.card M = 3 := by rw [Nat.card_congr e.symm, ThreeVal.nat_card]
  rw [isSubclassicalMatrix_iff]
  refine ⟨this, hcard, isMatrixSubreduct_iff.mpr ⟨?_, ?_⟩, fun x ↦ ?_⟩
  · refine @Language.Embedding.mk classicalPropLang boolClassicalMatrix M _ (g.reduct M)
      ⟨fun b ↦ e (ThreeVal.ofBool b), fun _ _ h ↦
        ThreeVal.ofBool_injective (e.injective h)⟩ ?_ (fun r _ ↦ r.elim)
    intro n f xs
    have h2 : ∀ xs : Fin 2 → Bool, (fun i : Fin 2 ↦ e (ThreeVal.ofBool (xs i))) =
        ![e (ThreeVal.ofBool (xs 0)), e (ThreeVal.ofBool (xs 1))] := fun xs ↦
      funext fun i ↦ Fin.cases rfl (fun j ↦ by rw [Fin.eq_zero j]; rfl) i
    cases f with
    | andSym =>
      change e (ThreeVal.ofBool (xs 0 && xs 1)) =
        Structure.funMap (g.onFunction .andSym) (fun i ↦ e (ThreeVal.ofBool (xs i)))
      rw [h2 xs, ← semAnd_def, hAnd]; exact congrArg e (hand_b _ _).symm
    | orSym =>
      change e (ThreeVal.ofBool (xs 0 || xs 1)) =
        Structure.funMap (g.onFunction .orSym) (fun i ↦ e (ThreeVal.ofBool (xs i)))
      rw [h2 xs, ← semOr_def, hOr]; exact congrArg e (hor_b _ _).symm
    | negSym =>
      have h1 : (fun i : Fin 1 ↦ e (ThreeVal.ofBool (xs i))) =
          ![e (ThreeVal.ofBool (xs 0))] := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
      change e (ThreeVal.ofBool (!(xs 0))) =
        Structure.funMap (g.onFunction .negSym) (fun i ↦ e (ThreeVal.ofBool (xs i)))
      rw [h1, ← semNeg_def, hNeg]; exact congrArg e (ThreeVal.neg_ofBool _).symm
  · ext b
    change (b : boolClassicalMatrix) ∈ boolClassicalMatrix.designated ↔
      e (ThreeVal.ofBool b) ∈ M.designated
    have h1 : (b : boolClassicalMatrix) ∈ ({true} : Set boolClassicalMatrix) ↔ b = true :=
      Set.mem_singleton_iff
    rw [designated_boolClassicalMatrix, h1, hdes b]; exact Iff.rfl
  · obtain ⟨y, rfl⟩ := e.surjective x; rw [hNeg, hNeg, ThreeVal.neg_neg]

/-! #### Example 3.2: The Nine Subclassical Matrices and Logics -/

/-- Matrix `⟨SK, {1}⟩` defining Strong Kleene logic `K₃`. -/
@[expose] def matK3 : classicalPropLang.LogicalMatrix.{0, 0, 0} :=
  LogicalMatrix.of classicalPropLang SKVal {SKVal.ofVal .one}
theorem matK3_def : matK3 = LogicalMatrix.of classicalPropLang SKVal {SKVal.ofVal .one} := rfl
@[simp] theorem coe_matK3 : (matK3 : Type) = SKVal := rfl
@[simp, grind =] theorem designated_matK3 : matK3.designated = {SKVal.ofVal .one} := rfl
/-- Strong Kleene logic `K₃` over `Var`. -/
@[expose] def logicK3 (Var : Type uV) : classicalPropLang.VarSententialLogic Var := matK3.logic Var
theorem logicK3_def (Var : Type uV) : logicK3 Var = matK3.logic Var := rfl

/-- Matrix `⟨SK, {1, ½}⟩` defining Priest's Logic of Paradox `LP`. -/
@[expose] def matLP : classicalPropLang.LogicalMatrix.{0, 0, 0} :=
  LogicalMatrix.of classicalPropLang SKVal {SKVal.ofVal .one, SKVal.ofVal .half}
theorem matLP_def : matLP = LogicalMatrix.of classicalPropLang SKVal
    {SKVal.ofVal .one, SKVal.ofVal .half} := rfl
@[simp] theorem coe_matLP : (matLP : Type) = SKVal := rfl
@[simp, grind =] theorem designated_matLP :
    matLP.designated = {SKVal.ofVal .one, SKVal.ofVal .half} := rfl
/-- Logic of Paradox `LP` over `Var`. -/
@[expose] def logicLP (Var : Type uV) : classicalPropLang.VarSententialLogic Var := matLP.logic Var
theorem logicLP_def (Var : Type uV) : logicLP Var = matLP.logic Var := rfl

/-- Matrix `⟨WK, {1}⟩` defining Bochvar logic `B`. -/
@[expose] def matB : classicalPropLang.LogicalMatrix.{0, 0, 0} :=
  LogicalMatrix.of classicalPropLang WKVal {WKVal.ofVal .one}
theorem matB_def : matB = LogicalMatrix.of classicalPropLang WKVal {WKVal.ofVal .one} := rfl
@[simp] theorem coe_matB : (matB : Type) = WKVal := rfl
@[simp, grind =] theorem designated_matB : matB.designated = {WKVal.ofVal .one} := rfl
/-- Bochvar logic `B` over `Var`. -/
@[expose] def logicB (Var : Type uV) : classicalPropLang.VarSententialLogic Var := matB.logic Var
theorem logicB_def (Var : Type uV) : logicB Var = matB.logic Var := rfl

/-- Matrix `⟨WK, {1, ½}⟩` defining Paraconsistent Weak Kleene logic `PWK`. -/
@[expose] def matPWK : classicalPropLang.LogicalMatrix.{0, 0, 0} :=
  LogicalMatrix.of classicalPropLang WKVal {WKVal.ofVal .one, WKVal.ofVal .half}
theorem matPWK_def : matPWK = LogicalMatrix.of classicalPropLang WKVal
    {WKVal.ofVal .one, WKVal.ofVal .half} := rfl
@[simp] theorem coe_matPWK : (matPWK : Type) = WKVal := rfl
@[simp, grind =] theorem designated_matPWK :
    matPWK.designated = {WKVal.ofVal .one, WKVal.ofVal .half} := rfl
/-- Paraconsistent Weak Kleene logic `PWK` over `Var`. -/
@[expose] def logicPWK (Var : Type uV) : classicalPropLang.VarSententialLogic Var :=
  matPWK.logic Var
theorem logicPWK_def (Var : Type uV) : logicPWK Var = matPWK.logic Var := rfl

/-- Matrix `⟨Z₃, {1, ½}⟩` defining three-valued R-Mingle `RM₃`. -/
@[expose] def matRM3 : ImpPropLang.LogicalMatrix.{0, 0, 0} :=
  LogicalMatrix.of ImpPropLang Z3Val {Z3Val.ofVal .one, Z3Val.ofVal .half}
theorem matRM3_def :
    matRM3 = LogicalMatrix.of ImpPropLang Z3Val {Z3Val.ofVal .one, Z3Val.ofVal .half} := rfl
@[simp] theorem coe_matRM3 : (matRM3 : Type) = Z3Val := rfl
@[simp, grind =] theorem designated_matRM3 :
    matRM3.designated = {Z3Val.ofVal .one, Z3Val.ofVal .half} := rfl
/-- Relevant logic `RM₃` over `Var`. -/
@[expose] def logicRM3 (Var : Type uV) : ImpPropLang.VarSententialLogic Var := matRM3.logic Var
theorem logicRM3_def (Var : Type uV) : logicRM3 Var = matRM3.logic Var := rfl

/-- Matrix `⟨S₃, {1, ½}⟩` defining Sobociński logic `S`. -/
@[expose] def matS : classicalPropLang.LogicalMatrix.{0, 0, 0} :=
  LogicalMatrix.of classicalPropLang S3Val {S3Val.ofVal .one, S3Val.ofVal .half}
theorem matS_def : matS = LogicalMatrix.of classicalPropLang S3Val
    {S3Val.ofVal .one, S3Val.ofVal .half} := rfl
@[simp] theorem coe_matS : (matS : Type) = S3Val := rfl
@[simp, grind =] theorem designated_matS :
    matS.designated = {S3Val.ofVal .one, S3Val.ofVal .half} := rfl
/-- Sobociński logic `S` over `Var`. -/
@[expose] def logicS (Var : Type uV) : classicalPropLang.VarSententialLogic Var := matS.logic Var
theorem logicS_def (Var : Type uV) : logicS Var = matS.logic Var := rfl

/-- Matrix `⟨S₃, {1}⟩` defining the strict-designate Sobociński logic `S_t`. -/
@[expose] def matSt : classicalPropLang.LogicalMatrix.{0, 0, 0} :=
  LogicalMatrix.of classicalPropLang S3Val {S3Val.ofVal .one}
theorem matSt_def : matSt = LogicalMatrix.of classicalPropLang S3Val {S3Val.ofVal .one} := rfl
@[simp] theorem coe_matSt : (matSt : Type) = S3Val := rfl
@[simp, grind =] theorem designated_matSt : matSt.designated = {S3Val.ofVal .one} := rfl
/-- Strict-designate Sobociński logic `S_t` over `Var`. -/
@[expose] def logicSt (Var : Type uV) : classicalPropLang.VarSententialLogic Var := matSt.logic Var
theorem logicSt_def (Var : Type uV) : logicSt Var = matSt.logic Var := rfl

/-- Matrix `⟨L₃, {1}⟩` defining three-valued Łukasiewicz logic `Ł₃`. -/
@[expose] def matL3 : ImpPropLang.LogicalMatrix.{0, 0, 0} :=
  LogicalMatrix.of ImpPropLang L3Val {L3Val.ofVal .one}
theorem matL3_def : matL3 = LogicalMatrix.of ImpPropLang L3Val {L3Val.ofVal .one} := rfl
@[simp] theorem coe_matL3 : (matL3 : Type) = L3Val := rfl
@[simp, grind =] theorem designated_matL3 : matL3.designated = {L3Val.ofVal .one} := rfl
/-- Three-valued Łukasiewicz logic `Ł₃` over `Var`. -/
@[expose] def logicL3 (Var : Type uV) : ImpPropLang.VarSententialLogic Var := matL3.logic Var
theorem logicL3_def (Var : Type uV) : logicL3 Var = matL3.logic Var := rfl

/-- Matrix `⟨L₃, {1, ½}⟩` defining D'Ottaviano–da Costa logic `J₃`. -/
@[expose] def matJ3 : ImpPropLang.LogicalMatrix.{0, 0, 0} :=
  LogicalMatrix.of ImpPropLang L3Val {L3Val.ofVal .one, L3Val.ofVal .half}
theorem matJ3_def :
    matJ3 = LogicalMatrix.of ImpPropLang L3Val {L3Val.ofVal .one, L3Val.ofVal .half} := rfl
@[simp] theorem coe_matJ3 : (matJ3 : Type) = L3Val := rfl
@[simp, grind =] theorem designated_matJ3 :
    matJ3.designated = {L3Val.ofVal .one, L3Val.ofVal .half} := rfl
/-- Paraconsistent Łukasiewicz logic `J₃` over `Var`. -/
@[expose] def logicJ3 (Var : Type uV) : ImpPropLang.VarSententialLogic Var := matJ3.logic Var
theorem logicJ3_def (Var : Type uV) : logicJ3 Var = matJ3.logic Var := rfl

theorem isSubclassicalMatrix_matK3 : IsSubclassicalMatrix (LHom.id classicalPropLang) matK3 :=
  isSubclassicalMatrix_of_threeValEquiv (LHom.id _) matK3 SKVal.equiv (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (by decide) (by decide)
    (fun b ↦ by cases b <;> (dsimp [matK3]; decide))
theorem isSubclassicalMatrix_matLP : IsSubclassicalMatrix (LHom.id classicalPropLang) matLP :=
  isSubclassicalMatrix_of_threeValEquiv (LHom.id _) matLP SKVal.equiv (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (by decide) (by decide)
    (fun b ↦ by cases b <;> (dsimp [matLP]; decide))
theorem isSubclassicalMatrix_matB : IsSubclassicalMatrix (LHom.id classicalPropLang) matB :=
  isSubclassicalMatrix_of_threeValEquiv (LHom.id _) matB WKVal.equiv (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (by decide) (by decide)
    (fun b ↦ by cases b <;> (dsimp [matB]; decide))
theorem isSubclassicalMatrix_matPWK : IsSubclassicalMatrix (LHom.id classicalPropLang) matPWK :=
  isSubclassicalMatrix_of_threeValEquiv (LHom.id _) matPWK WKVal.equiv (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (by decide) (by decide)
    (fun b ↦ by cases b <;> (dsimp [matPWK]; decide))
theorem isSubclassicalMatrix_matRM3 : IsSubclassicalMatrix impPropClassicalHom matRM3 :=
  isSubclassicalMatrix_of_threeValEquiv impPropClassicalHom matRM3 Z3Val.equiv (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (by decide) (by decide)
    (fun b ↦ by cases b <;> (dsimp [matRM3]; decide))
theorem isSubclassicalMatrix_matS : IsSubclassicalMatrix (LHom.id classicalPropLang) matS :=
  isSubclassicalMatrix_of_threeValEquiv (LHom.id _) matS S3Val.equiv (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (by decide) (by decide)
    (fun b ↦ by cases b <;> (dsimp [matS]; decide))
theorem isSubclassicalMatrix_matSt : IsSubclassicalMatrix (LHom.id classicalPropLang) matSt :=
  isSubclassicalMatrix_of_threeValEquiv (LHom.id _) matSt S3Val.equiv (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (by decide) (by decide)
    (fun b ↦ by cases b <;> (dsimp [matSt]; decide))
theorem isSubclassicalMatrix_matL3 : IsSubclassicalMatrix impPropClassicalHom matL3 :=
  isSubclassicalMatrix_of_threeValEquiv impPropClassicalHom matL3 L3Val.equiv (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (by decide) (by decide)
    (fun b ↦ by cases b <;> (dsimp [matL3]; decide))
theorem isSubclassicalMatrix_matJ3 : IsSubclassicalMatrix impPropClassicalHom matJ3 :=
  isSubclassicalMatrix_of_threeValEquiv impPropClassicalHom matJ3 L3Val.equiv (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (by decide) (by decide)
    (fun b ↦ by cases b <;> (dsimp [matJ3]; decide))

@[simp] theorem zeroVal_matK3 :
    zeroVal matK3 (LHom.id _) isSubclassicalMatrix_matK3 = SKVal.ofVal .zero :=
  (zeroVal_eq isSubclassicalMatrix_matK3
    (by dsimp [matK3]; decide) (by dsimp [matK3]; decide)).symm
@[simp] theorem halfVal_matK3 :
    halfVal matK3 (LHom.id _) isSubclassicalMatrix_matK3 = SKVal.ofVal .half :=
  (halfVal_eq isSubclassicalMatrix_matK3 rfl).symm
@[simp] theorem oneVal_matK3 :
    oneVal matK3 (LHom.id _) isSubclassicalMatrix_matK3 = SKVal.ofVal .one :=
  (oneVal_eq isSubclassicalMatrix_matK3
    (by dsimp [matK3]; decide) (by dsimp [matK3]; decide)).symm
@[simp] theorem zeroVal_matLP :
    zeroVal matLP (LHom.id _) isSubclassicalMatrix_matLP = SKVal.ofVal .zero :=
  (zeroVal_eq isSubclassicalMatrix_matLP
    (by dsimp [matLP]; decide) (by dsimp [matLP]; decide)).symm
@[simp] theorem halfVal_matLP :
    halfVal matLP (LHom.id _) isSubclassicalMatrix_matLP = SKVal.ofVal .half :=
  (halfVal_eq isSubclassicalMatrix_matLP rfl).symm
@[simp] theorem oneVal_matLP :
    oneVal matLP (LHom.id _) isSubclassicalMatrix_matLP = SKVal.ofVal .one :=
  (oneVal_eq isSubclassicalMatrix_matLP
    (by dsimp [matLP]; decide) (by dsimp [matLP]; decide)).symm
@[simp] theorem zeroVal_matB :
    zeroVal matB (LHom.id _) isSubclassicalMatrix_matB = WKVal.ofVal .zero :=
  (zeroVal_eq isSubclassicalMatrix_matB
    (by dsimp [matB]; decide) (by dsimp [matB]; decide)).symm
@[simp] theorem halfVal_matB :
    halfVal matB (LHom.id _) isSubclassicalMatrix_matB = WKVal.ofVal .half :=
  (halfVal_eq isSubclassicalMatrix_matB rfl).symm
@[simp] theorem oneVal_matB :
    oneVal matB (LHom.id _) isSubclassicalMatrix_matB = WKVal.ofVal .one :=
  (oneVal_eq isSubclassicalMatrix_matB
    (by dsimp [matB]; decide) (by dsimp [matB]; decide)).symm
@[simp] theorem zeroVal_matPWK :
    zeroVal matPWK (LHom.id _) isSubclassicalMatrix_matPWK = WKVal.ofVal .zero :=
  (zeroVal_eq isSubclassicalMatrix_matPWK
    (by dsimp [matPWK]; decide) (by dsimp [matPWK]; decide)).symm
@[simp] theorem halfVal_matPWK :
    halfVal matPWK (LHom.id _) isSubclassicalMatrix_matPWK = WKVal.ofVal .half :=
  (halfVal_eq isSubclassicalMatrix_matPWK rfl).symm
@[simp] theorem oneVal_matPWK :
    oneVal matPWK (LHom.id _) isSubclassicalMatrix_matPWK = WKVal.ofVal .one :=
  (oneVal_eq isSubclassicalMatrix_matPWK
    (by dsimp [matPWK]; decide) (by dsimp [matPWK]; decide)).symm
@[simp] theorem zeroVal_matRM3 :
    zeroVal matRM3 impPropClassicalHom isSubclassicalMatrix_matRM3 = Z3Val.ofVal .zero :=
  (zeroVal_eq isSubclassicalMatrix_matRM3
    (by dsimp [matRM3]; decide) (by dsimp [matRM3]; decide)).symm
@[simp] theorem halfVal_matRM3 :
    halfVal matRM3 impPropClassicalHom isSubclassicalMatrix_matRM3 = Z3Val.ofVal .half :=
  (halfVal_eq isSubclassicalMatrix_matRM3 rfl).symm
@[simp] theorem oneVal_matRM3 :
    oneVal matRM3 impPropClassicalHom isSubclassicalMatrix_matRM3 = Z3Val.ofVal .one :=
  (oneVal_eq isSubclassicalMatrix_matRM3
    (by dsimp [matRM3]; decide) (by dsimp [matRM3]; decide)).symm
@[simp] theorem zeroVal_matS :
    zeroVal matS (LHom.id _) isSubclassicalMatrix_matS = S3Val.ofVal .zero :=
  (zeroVal_eq isSubclassicalMatrix_matS
    (by dsimp [matS]; decide) (by dsimp [matS]; decide)).symm
@[simp] theorem halfVal_matS :
    halfVal matS (LHom.id _) isSubclassicalMatrix_matS = S3Val.ofVal .half :=
  (halfVal_eq isSubclassicalMatrix_matS rfl).symm
@[simp] theorem oneVal_matS :
    oneVal matS (LHom.id _) isSubclassicalMatrix_matS = S3Val.ofVal .one :=
  (oneVal_eq isSubclassicalMatrix_matS
    (by dsimp [matS]; decide) (by dsimp [matS]; decide)).symm
@[simp] theorem zeroVal_matSt :
    zeroVal matSt (LHom.id _) isSubclassicalMatrix_matSt = S3Val.ofVal .zero :=
  (zeroVal_eq isSubclassicalMatrix_matSt
    (by dsimp [matSt]; decide) (by dsimp [matSt]; decide)).symm
@[simp] theorem halfVal_matSt :
    halfVal matSt (LHom.id _) isSubclassicalMatrix_matSt = S3Val.ofVal .half :=
  (halfVal_eq isSubclassicalMatrix_matSt rfl).symm
@[simp] theorem oneVal_matSt :
    oneVal matSt (LHom.id _) isSubclassicalMatrix_matSt = S3Val.ofVal .one :=
  (oneVal_eq isSubclassicalMatrix_matSt
    (by dsimp [matSt]; decide) (by dsimp [matSt]; decide)).symm
@[simp] theorem zeroVal_matL3 :
    zeroVal matL3 impPropClassicalHom isSubclassicalMatrix_matL3 = L3Val.ofVal .zero :=
  (zeroVal_eq isSubclassicalMatrix_matL3
    (by dsimp [matL3]; decide) (by dsimp [matL3]; decide)).symm
@[simp] theorem halfVal_matL3 :
    halfVal matL3 impPropClassicalHom isSubclassicalMatrix_matL3 = L3Val.ofVal .half :=
  (halfVal_eq isSubclassicalMatrix_matL3 rfl).symm
@[simp] theorem oneVal_matL3 :
    oneVal matL3 impPropClassicalHom isSubclassicalMatrix_matL3 = L3Val.ofVal .one :=
  (oneVal_eq isSubclassicalMatrix_matL3
    (by dsimp [matL3]; decide) (by dsimp [matL3]; decide)).symm
@[simp] theorem zeroVal_matJ3 :
    zeroVal matJ3 impPropClassicalHom isSubclassicalMatrix_matJ3 = L3Val.ofVal .zero :=
  (zeroVal_eq isSubclassicalMatrix_matJ3
    (by dsimp [matJ3]; decide) (by dsimp [matJ3]; decide)).symm
@[simp] theorem halfVal_matJ3 :
    halfVal matJ3 impPropClassicalHom isSubclassicalMatrix_matJ3 = L3Val.ofVal .half :=
  (halfVal_eq isSubclassicalMatrix_matJ3 rfl).symm
@[simp] theorem oneVal_matJ3 :
    oneVal matJ3 impPropClassicalHom isSubclassicalMatrix_matJ3 = L3Val.ofVal .one :=
  (oneVal_eq isSubclassicalMatrix_matJ3
    (by dsimp [matJ3]; decide) (by dsimp [matJ3]; decide)).symm

private lemma isSubclassicalDefiningMatrix_of_equiv_mem {L : Language.{0, 0}}
    (g : classicalPropLang →ᴸ L) (M : L.LogicalMatrix.{0, 0, 0})
    (hM : IsSubclassicalMatrix g M) (e : ThreeVal ≃ M)
    (hh_neg : semNeg g (e .half) = e .half) (hh_mem : e .half ∈ M.designated)
    (Var : Type uV) [Nontrivial Var] : IsSubclassicalDefiningMatrix g M (M.logic Var) :=
  ⟨isNValuedAt_three_of_halfVal_mem M g hM ((halfVal_eq hM hh_neg).symm ▸ hh_mem) Var,
    M.isCharacteristicFor_logic Var,
    isReducedModelOf_logic_of_isSubclassicalMatrix M g hM Var, hM⟩

private lemma isSubclassicalDefiningMatrix_of_equiv_notMem {L : Language.{0, 0}}
    (g : classicalPropLang →ᴸ L) (M : L.LogicalMatrix.{0, 0, 0})
    (hM : IsSubclassicalMatrix g M) (e : ThreeVal ≃ M)
    {fOr : ThreeVal → ThreeVal → ThreeVal}
    (hOr : ∀ x y, semOr g (e x) (e y) = e (fOr x y))
    (hNeg : ∀ x, semNeg g (e x) = e x.neg)
    (hdes : ∀ x : ThreeVal, e x ∈ M.designated ↔ x = .one)
    (hbot : fOr .half .half ≠ .one) (hsymm : ∀ a b : ThreeVal, fOr a b = .one → fOr b a = .one)
    (Var : Type uV) [Nontrivial Var] : IsSubclassicalDefiningMatrix g M (M.logic Var) := by
  have hh_eq : halfVal M g hM = e .half := (halfVal_eq hM (hNeg .half)).symm
  have h1_eq : oneVal M g hM = e .one :=
    (oneVal_eq hM (by rw [hNeg]; exact fun h ↦ absurd (e.injective h) (by decide))
      ((hdes .one).mpr rfl)).symm
  refine ⟨isNValuedAt_three_of_halfVal_notMem M g hM (hh_eq.symm ▸ by simp [hdes]) ?_ ?_ Var,
    M.isCharacteristicFor_logic Var,
    isReducedModelOf_logic_of_isSubclassicalMatrix M g hM Var, hM⟩
  · rw [hh_eq, h1_eq, hOr]; exact fun h ↦ hbot (e.injective h)
  · intro a b hab; obtain ⟨x, rfl⟩ := e.surjective a; obtain ⟨y, rfl⟩ := e.surjective b
    rw [h1_eq, hOr] at hab ⊢; exact congrArg e (hsymm x y (e.injective hab))

theorem isSubclassicalDefiningMatrix_matK3 (Var : Type uV) [Nontrivial Var] :
    IsSubclassicalDefiningMatrix (LHom.id classicalPropLang) matK3 (logicK3 Var) :=
  isSubclassicalDefiningMatrix_of_equiv_notMem _ matK3 isSubclassicalMatrix_matK3 SKVal.equiv
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun x ↦ by cases x <;> (dsimp [matK3]; decide))
    (by decide) (by decide) Var
theorem isSubclassicalDefiningMatrix_matLP (Var : Type uV) [Nontrivial Var] :
    IsSubclassicalDefiningMatrix (LHom.id classicalPropLang) matLP (logicLP Var) :=
  isSubclassicalDefiningMatrix_of_equiv_mem _ matLP isSubclassicalMatrix_matLP
    SKVal.equiv rfl (by dsimp [matLP]; decide) Var
theorem isSubclassicalDefiningMatrix_matB (Var : Type uV) [Nontrivial Var] :
    IsSubclassicalDefiningMatrix (LHom.id classicalPropLang) matB (logicB Var) :=
  isSubclassicalDefiningMatrix_of_equiv_notMem _ matB isSubclassicalMatrix_matB WKVal.equiv
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun x ↦ by cases x <;> (dsimp [matB]; decide))
    (by decide) (by decide) Var
theorem isSubclassicalDefiningMatrix_matPWK (Var : Type uV) [Nontrivial Var] :
    IsSubclassicalDefiningMatrix (LHom.id classicalPropLang) matPWK (logicPWK Var) :=
  isSubclassicalDefiningMatrix_of_equiv_mem _ matPWK isSubclassicalMatrix_matPWK
    WKVal.equiv rfl (by dsimp [matPWK]; decide) Var
theorem isSubclassicalDefiningMatrix_matRM3 (Var : Type uV) [Nontrivial Var] :
    IsSubclassicalDefiningMatrix impPropClassicalHom matRM3 (logicRM3 Var) :=
  isSubclassicalDefiningMatrix_of_equiv_mem _ matRM3 isSubclassicalMatrix_matRM3
    Z3Val.equiv rfl (by dsimp [matRM3]; decide) Var
theorem isSubclassicalDefiningMatrix_matS (Var : Type uV) [Nontrivial Var] :
    IsSubclassicalDefiningMatrix (LHom.id classicalPropLang) matS (logicS Var) :=
  isSubclassicalDefiningMatrix_of_equiv_mem _ matS isSubclassicalMatrix_matS
    S3Val.equiv rfl (by dsimp [matS]; decide) Var
theorem isSubclassicalDefiningMatrix_matSt (Var : Type uV) [Nontrivial Var] :
    IsSubclassicalDefiningMatrix (LHom.id classicalPropLang) matSt (logicSt Var) :=
  isSubclassicalDefiningMatrix_of_equiv_notMem _ matSt isSubclassicalMatrix_matSt S3Val.equiv
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun x ↦ by cases x <;> (dsimp [matSt]; decide))
    (by decide) (by decide) Var
theorem isSubclassicalDefiningMatrix_matL3 (Var : Type uV) [Nontrivial Var] :
    IsSubclassicalDefiningMatrix impPropClassicalHom matL3 (logicL3 Var) :=
  isSubclassicalDefiningMatrix_of_equiv_notMem _ matL3 isSubclassicalMatrix_matL3 L3Val.equiv
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun x ↦ by cases x <;> (dsimp [matL3]; decide))
    (by decide) (by decide) Var
theorem isSubclassicalDefiningMatrix_matJ3 (Var : Type uV) [Nontrivial Var] :
    IsSubclassicalDefiningMatrix impPropClassicalHom matJ3 (logicJ3 Var) :=
  isSubclassicalDefiningMatrix_of_equiv_mem _ matJ3 isSubclassicalMatrix_matJ3
    L3Val.equiv rfl (by dsimp [matJ3]; decide) Var

theorem isSubclassicalAt_logicK3 (Var : Type uV) [Nontrivial Var] :
    IsSubclassicalAt.{0, 0, uV, 0} (LHom.id classicalPropLang) (logicK3 Var) :=
  ⟨matK3, isSubclassicalDefiningMatrix_matK3 Var⟩
theorem isSubclassicalAt_logicLP (Var : Type uV) [Nontrivial Var] :
    IsSubclassicalAt.{0, 0, uV, 0} (LHom.id classicalPropLang) (logicLP Var) :=
  ⟨matLP, isSubclassicalDefiningMatrix_matLP Var⟩
theorem isSubclassicalAt_logicB (Var : Type uV) [Nontrivial Var] :
    IsSubclassicalAt.{0, 0, uV, 0} (LHom.id classicalPropLang) (logicB Var) :=
  ⟨matB, isSubclassicalDefiningMatrix_matB Var⟩
theorem isSubclassicalAt_logicPWK (Var : Type uV) [Nontrivial Var] :
    IsSubclassicalAt.{0, 0, uV, 0} (LHom.id classicalPropLang) (logicPWK Var) :=
  ⟨matPWK, isSubclassicalDefiningMatrix_matPWK Var⟩
theorem isSubclassicalAt_logicRM3 (Var : Type uV) [Nontrivial Var] :
    IsSubclassicalAt.{0, 0, uV, 0} impPropClassicalHom (logicRM3 Var) :=
  ⟨matRM3, isSubclassicalDefiningMatrix_matRM3 Var⟩
theorem isSubclassicalAt_logicS (Var : Type uV) [Nontrivial Var] :
    IsSubclassicalAt.{0, 0, uV, 0} (LHom.id classicalPropLang) (logicS Var) :=
  ⟨matS, isSubclassicalDefiningMatrix_matS Var⟩
theorem isSubclassicalAt_logicSt (Var : Type uV) [Nontrivial Var] :
    IsSubclassicalAt.{0, 0, uV, 0} (LHom.id classicalPropLang) (logicSt Var) :=
  ⟨matSt, isSubclassicalDefiningMatrix_matSt Var⟩
theorem isSubclassicalAt_logicL3 (Var : Type uV) [Nontrivial Var] :
    IsSubclassicalAt.{0, 0, uV, 0} impPropClassicalHom (logicL3 Var) :=
  ⟨matL3, isSubclassicalDefiningMatrix_matL3 Var⟩
theorem isSubclassicalAt_logicJ3 (Var : Type uV) [Nontrivial Var] :
    IsSubclassicalAt.{0, 0, uV, 0} impPropClassicalHom (logicJ3 Var) :=
  ⟨matJ3, isSubclassicalDefiningMatrix_matJ3 Var⟩

end Papers.arxiv_2502_08257
