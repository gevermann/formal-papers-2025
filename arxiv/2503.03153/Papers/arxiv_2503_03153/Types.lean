module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. B. Aberlé, Chris Martens, Frank
   Pfenning, "Substructural Parametricity", arXiv:2503.03153, https://arxiv.org/abs/2503.03153.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Forall2
public import Mathlib.Data.List.Nodup

/-!
# Syntax, Types, Equirecursive Signatures, and Closed Substitution

Core syntactic definitions for the Curry-style substructural polymorphic lambda calculus of
C. B. Aberlé, Chris Martens, and Frank Pfenning, *Substructural Parametricity*
(`arXiv:2503.03153`, Sections 2, 5, 6, and 9).

## Main definitions

- `Papers.arxiv_2503_03153.Discipline`: substructural discipline (`ordered` or `linear`).
- `Papers.arxiv_2503_03153.PosTy`, `TypeDef`, `Sig`: contractive purely positive equirecursive
  type definitions (Section 6).
- `Papers.arxiv_2503_03153.Ty`, `TyEquiv`: types with De Bruijn type variables, ordered and
  unrestricted implications, fuse, twist, unit, sums, universal quantification, and equirecursive
  type names, together with equirecursive type equivalence.
- `Papers.arxiv_2503_03153.Expr`, `Val`, `ClosedVal`: untyped expressions, values, closed values,
  free variables, and capture-free closed value substitution.
-/

public section

namespace Papers.arxiv_2503_03153

/-- Term variable identifiers. -/
public abbrev Var : Type := String

/-- Sum branch labels. -/
public abbrev Label : Type := String

/-- Equirecursive type constructor names. -/
public abbrev TypeName : Type := String

/-- Substructural discipline: ordered (no exchange) or linear (with exchange). -/
public inductive Discipline : Type where
  | ordered
  | linear
  deriving DecidableEq, Repr

/-- Purely positive type expressions used in equirecursive type definitions (Section 6). -/
public inductive PosTy : Type where
  | tvar (idx : ℕ)
  | unit
  | fuse (lhs rhs : PosTy)
  | twist (lhs rhs : PosTy)
  | sum (branches : List (Label × PosTy))
  | recApp (name : TypeName) (args : List PosTy)
  deriving Repr

/-- Types of the substructural polymorphic calculus with De Bruijn type variables
(Sections 2, 5, 6, and 9). -/
public inductive Ty : Type where
  | tvar (idx : ℕ)
  | unit
  | fuse (lhs rhs : Ty)
  | twist (lhs rhs : Ty)
  | rarrow (dom cod : Ty)
  | lunder (dom cod : Ty)
  | uarrow (dom cod : Ty)
  | all (body : Ty)
  | sum (branches : List (Label × Ty))
  | recApp (name : TypeName) (args : List Ty)
  deriving Repr

private theorem sizeOf_snd_lt_of_mem {α β : Type*} [SizeOf α] [SizeOf β]
    {p : α × β} {xs : List (α × β)} (h : p ∈ xs) : sizeOf p.2 < sizeOf xs := by
  have h1 := List.sizeOf_lt_of_mem h
  have h2 : sizeOf p.2 < sizeOf p := by
    cases p
    simp_wf
    omega
  exact Nat.lt_trans h2 h1

/-- Contractiveness predicate on purely positive type bodies: the outermost constructor is an
observable value former (`unit`, `fuse`, `twist`, or `sum`), never a bare type variable or type
name (Section 6). -/
@[expose] public def PosTy.IsContractive : PosTy → Prop
  | .unit => True
  | .fuse _ _ => True
  | .twist _ _ => True
  | .sum _ => True
  | .tvar _ => False
  | .recApp _ _ => False

mutual
/-- Well-formedness of a purely positive type body with `arity` type parameters against a table
of type constructor arities. -/
@[expose] public def PosTy.WF (P : PosTy) (arity : ℕ) (arities : TypeName → Option ℕ) : Prop :=
  match P with
  | .tvar i => i < arity
  | .unit => True
  | .fuse A B => A.WF arity arities ∧ B.WF arity arities
  | .twist A B => A.WF arity arities ∧ B.WF arity arities
  | .sum bs => (bs.map Prod.fst).Nodup ∧ PosTy.WFBranches bs arity arities
  | .recApp F ps =>
      ∃ k, arities F = some k ∧ ps.length = k ∧ PosTy.WFList ps arity arities

/-- Structural helper checking well-formedness of sum branches of a purely positive type. -/
@[expose] public def PosTy.WFBranches :
    List (Label × PosTy) → ℕ → (TypeName → Option ℕ) → Prop
  | [], _, _ => True
  | (_, A) :: bs, arity, arities => A.WF arity arities ∧ PosTy.WFBranches bs arity arities

/-- Structural helper checking well-formedness of a list of purely positive type arguments. -/
@[expose] public def PosTy.WFList :
    List PosTy → ℕ → (TypeName → Option ℕ) → Prop
  | [], _, _ => True
  | P :: ps, arity, arities => P.WF arity arities ∧ PosTy.WFList ps arity arities
end

/-- `PosTy.WFBranches` holds iff every branch body is well-formed. -/
public theorem PosTy.wfBranches_iff {bs : List (Label × PosTy)} {arity : ℕ}
    {arities : TypeName → Option ℕ} :
    PosTy.WFBranches bs arity arities ↔ ∀ p ∈ bs, p.2.WF arity arities := by
  induction bs with
  | nil => simp [PosTy.WFBranches]
  | cons p ps ih =>
      rcases p with ⟨l, A⟩
      simp [PosTy.WFBranches, ih]

/-- `PosTy.WFList` holds iff every element is well-formed. -/
public theorem PosTy.wfList_iff {ps : List PosTy} {arity : ℕ}
    {arities : TypeName → Option ℕ} :
    PosTy.WFList ps arity arities ↔ ∀ p ∈ ps, p.WF arity arities := by
  induction ps with
  | nil => simp [PosTy.WFList]
  | cons P ps ih => simp [PosTy.WFList, ih]

mutual
/-- Instantiating a purely positive type body with a list of type arguments. -/
@[expose] public def PosTy.subst (P : PosTy) (args : List Ty) : Ty :=
  match P with
  | .tvar i => args.getD i .unit
  | .unit => .unit
  | .fuse A B => .fuse (A.subst args) (B.subst args)
  | .twist A B => .twist (A.subst args) (B.subst args)
  | .sum bs => .sum (PosTy.substBranches bs args)
  | .recApp F ps => .recApp F (PosTy.substList ps args)

/-- Structural helper instantiating a list of sum branches of a purely positive type. -/
@[expose] public def PosTy.substBranches :
    List (Label × PosTy) → List Ty → List (Label × Ty)
  | [], _ => []
  | (l, A) :: bs, args => (l, A.subst args) :: PosTy.substBranches bs args

/-- Structural helper instantiating a list of positive type arguments. -/
@[expose] public def PosTy.substList : List PosTy → List Ty → List Ty
  | [], _ => []
  | P :: ps, args => P.subst args :: PosTy.substList ps args
end

/-- `PosTy.substBranches` agrees with `List.map`. -/
public theorem PosTy.substBranches_eq_map (bs : List (Label × PosTy)) (args : List Ty) :
    PosTy.substBranches bs args = bs.map fun p ↦ (p.1, p.2.subst args) := by
  induction bs with
  | nil => rfl
  | cons p ps ih =>
      rcases p with ⟨l, A⟩
      simp [PosTy.substBranches, ih]

/-- `PosTy.substList` agrees with `List.map`. -/
public theorem PosTy.substList_eq_map (ps : List PosTy) (args : List Ty) :
    PosTy.substList ps args = ps.map fun P ↦ P.subst args := by
  induction ps with
  | nil => rfl
  | cons P ps ih => simp [PosTy.substList, ih]

mutual
/-- Substituting a list of purely positive types into a purely positive type body. -/
@[expose] public def PosTy.substPos (P : PosTy) (ps : List PosTy) : PosTy :=
  match P with
  | .tvar i => ps.getD i .unit
  | .unit => .unit
  | .fuse A B => .fuse (A.substPos ps) (B.substPos ps)
  | .twist A B => .twist (A.substPos ps) (B.substPos ps)
  | .sum bs => .sum (PosTy.substPosBranches bs ps)
  | .recApp F qs => .recApp F (PosTy.substPosList qs ps)

/-- Structural helper substituting purely positive types into sum branches. -/
@[expose] public def PosTy.substPosBranches :
    List (Label × PosTy) → List PosTy → List (Label × PosTy)
  | [], _ => []
  | (l, A) :: bs, ps => (l, A.substPos ps) :: PosTy.substPosBranches bs ps

/-- Structural helper substituting purely positive types into a list of arguments. -/
@[expose] public def PosTy.substPosList : List PosTy → List PosTy → List PosTy
  | [], _ => []
  | Q :: qs, ps => Q.substPos ps :: PosTy.substPosList qs ps
end

/-- `PosTy.substPosBranches` agrees with `List.map`. -/
public theorem PosTy.substPosBranches_eq_map (bs : List (Label × PosTy)) (ps : List PosTy) :
    PosTy.substPosBranches bs ps = bs.map fun p ↦ (p.1, p.2.substPos ps) := by
  induction bs with
  | nil => rfl
  | cons p qs ih =>
      rcases p with ⟨l, A⟩
      simp [PosTy.substPosBranches, ih]

/-- `PosTy.substPosList` agrees with `List.map`. -/
public theorem PosTy.substPosList_eq_map (qs ps : List PosTy) :
    PosTy.substPosList qs ps = qs.map fun Q ↦ Q.substPos ps := by
  induction qs with
  | nil => rfl
  | cons Q qs ih => simp [PosTy.substPosList, ih]

/-- Composition of `PosTy.substPos` followed by `PosTy.subst`. -/
public theorem PosTy.subst_substPos (P : PosTy) (ps : List PosTy) (args : List Ty) :
    (P.substPos ps).subst args = P.subst (ps.map fun Q ↦ Q.subst args) := by
  match P with
  | .tvar i =>
      simp only [PosTy.substPos, PosTy.subst, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases ps[i]? <;> rfl
  | .unit => rfl
  | .fuse A B =>
      simp only [PosTy.substPos, PosTy.subst, A.subst_substPos ps args, B.subst_substPos ps args]
  | .twist A B =>
      simp only [PosTy.substPos, PosTy.subst, A.subst_substPos ps args, B.subst_substPos ps args]
  | .sum bs =>
      simp only [PosTy.substPos, PosTy.subst, PosTy.substPosBranches_eq_map,
        PosTy.substBranches_eq_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro p hp
      have hsz : sizeOf p.2 < sizeOf bs := sizeOf_snd_lt_of_mem hp
      simp only [Function.comp_apply]
      congr 1
      exact p.2.subst_substPos ps args
  | .recApp F qs =>
      simp only [PosTy.substPos, PosTy.subst, PosTy.substPosList_eq_map,
        PosTy.substList_eq_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro Q hQ
      have hsz : sizeOf Q < sizeOf qs := List.sizeOf_lt_of_mem hQ
      exact Q.subst_substPos ps args
termination_by sizeOf P

/-- A single contractive purely positive equirecursive type definition `F[Δ] = A⁺`. -/
@[ext]
public structure TypeDef : Type where
  /-- Number of type parameters in `Δ`. -/
  arity : ℕ
  /-- Purely positive definiens `A⁺`. -/
  body : PosTy
  /-- Contractiveness of `body`. -/
  contractive : body.IsContractive

/-- A signature `Σ` of mutually recursive contractive purely positive type definitions. -/
@[ext]
public structure Sig : Type where
  /-- Lookup table mapping type names to their definitions. -/
  defs : TypeName → Option TypeDef
  /-- Every defining body is well-formed with respect to the signature's arities. -/
  wf : ∀ F d, defs F = some d → d.body.WF d.arity (fun G ↦ (defs G).map TypeDef.arity)

/-- The empty signature with no equirecursive type definitions. -/
@[expose] public def emptySig : Sig where
  defs := fun _ ↦ none
  wf := by intro _ _ h; cases h

/-- Indicator `1` for equirecursive type applications `F[θ]` and `0` for all other types. -/
@[expose] public def Ty.isRecApp : Ty → ℕ
  | .recApp _ _ => 1
  | _ => 0

mutual
/-- Negative/implicational nesting rank of a type. Purely positive constructors preserve the
maximum rank of their children, while implications and universal quantifiers strictly increase it.
This serves as the primary component of the termination measure for the nested-inductive logical
predicate. -/
@[expose] public def Ty.arrowRank : Ty → ℕ
  | .tvar _ => 0
  | .unit => 0
  | .fuse A B => max A.arrowRank B.arrowRank
  | .twist A B => max A.arrowRank B.arrowRank
  | .rarrow A B => max A.arrowRank B.arrowRank + 1
  | .lunder A B => max A.arrowRank B.arrowRank + 1
  | .uarrow A B => max A.arrowRank B.arrowRank + 1
  | .all A => A.arrowRank + 1
  | .sum bs => Ty.arrowRankBranches bs
  | .recApp _ args => Ty.arrowRankList args

/-- Maximum `arrowRank` over a list of sum branches. -/
@[expose] public def Ty.arrowRankBranches : List (Label × Ty) → ℕ
  | [] => 0
  | (_, A) :: bs => max A.arrowRank (Ty.arrowRankBranches bs)

/-- Maximum `arrowRank` over a list of type arguments. -/
@[expose] public def Ty.arrowRankList : List Ty → ℕ
  | [] => 0
  | A :: args => max A.arrowRank (Ty.arrowRankList args)
end

/-- Every member of a list has `arrowRank` at most `Ty.arrowRankList`. -/
public theorem Ty.arrowRank_le_arrowRankList {A : Ty} {args : List Ty} (h : A ∈ args) :
    A.arrowRank ≤ Ty.arrowRankList args := by
  induction args with
  | nil => cases h
  | cons B bs ih =>
      simp only [Ty.arrowRankList]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

/-- Every branch of a sum type has `arrowRank` at most `Ty.arrowRankBranches`. -/
public theorem Ty.arrowRank_le_arrowRankBranches {l : Label} {A : Ty}
    {bs : List (Label × Ty)} (h : (l, A) ∈ bs) :
    A.arrowRank ≤ Ty.arrowRankBranches bs := by
  induction bs with
  | nil => cases h
  | cons p ps ih =>
      rcases p with ⟨l', B⟩
      simp only [Ty.arrowRankBranches]
      rcases List.mem_cons.mp h with heq | hmem
      · cases heq
        exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

/-- Helper: `lookup` into an association list yields a member of the list. -/
public theorem mem_of_lookup_eq_some {α β : Type*} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} {k : α} {v : β} (h : xs.lookup k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => simp [List.lookup] at h
  | cons p ps ih =>
      simp only [List.lookup] at h
      split at h
      · rename_i heq
        have hk : k = p.1 := eq_of_beq heq
        have hv : p.2 = v := Option.some.inj h
        subst hk; subst hv
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

/-- `arrowRank` of a branch looked up in `Ty.sum bs` is at most `arrowRank (Ty.sum bs)`. -/
public theorem arrowRank_le_sum_of_lookup {bs : List (Label × Ty)} {l : Label} {A : Ty}
    (h : bs.lookup l = some A) : A.arrowRank ≤ (Ty.sum bs).arrowRank :=
  Ty.arrowRank_le_arrowRankBranches (mem_of_lookup_eq_some h)

/-- Unfolding a purely positive body never increases `arrowRank` beyond the maximum `arrowRank` of
its type arguments. -/
public theorem PosTy.arrowRank_subst_le (P : PosTy) (args : List Ty) :
    (P.subst args).arrowRank ≤ Ty.arrowRankList args := by
  match P with
  | .tvar i =>
      simp only [PosTy.subst, List.getD_eq_getElem?_getD]
      cases h : args[i]? with
      | none => simp [Ty.arrowRank]
      | some A =>
          simp only [Option.getD_some]
          exact Ty.arrowRank_le_arrowRankList (List.mem_of_getElem? h)
  | .unit =>
      simp [PosTy.subst, Ty.arrowRank]
  | .fuse A B =>
      simp only [PosTy.subst, Ty.arrowRank]
      exact Nat.max_le.mpr ⟨A.arrowRank_subst_le args, B.arrowRank_subst_le args⟩
  | .twist A B =>
      simp only [PosTy.subst, Ty.arrowRank]
      exact Nat.max_le.mpr ⟨A.arrowRank_subst_le args, B.arrowRank_subst_le args⟩
  | .sum bs =>
      simp only [PosTy.subst, Ty.arrowRank]
      suffices ∀ xs : List (Label × PosTy),
          (∀ p ∈ xs, (p.2.subst args).arrowRank ≤ Ty.arrowRankList args) →
          Ty.arrowRankBranches (PosTy.substBranches xs args) ≤ Ty.arrowRankList args by
        refine this bs fun p hp ↦ ?_
        have hsz : sizeOf p.2 < sizeOf bs := sizeOf_snd_lt_of_mem hp
        exact p.2.arrowRank_subst_le args
      intro xs hxs
      induction xs with
      | nil => simp [PosTy.substBranches, Ty.arrowRankBranches]
      | cons p ps ih =>
          rcases p with ⟨l, A⟩
          simp only [PosTy.substBranches, Ty.arrowRankBranches]
          exact Nat.max_le.mpr ⟨hxs (l, A) List.mem_cons_self,
            ih fun q hq ↦ hxs q (List.mem_cons_of_mem _ hq)⟩
  | .recApp F ps =>
      simp only [PosTy.subst, Ty.arrowRank]
      suffices ∀ xs : List PosTy,
          (∀ p ∈ xs, (p.subst args).arrowRank ≤ Ty.arrowRankList args) →
          Ty.arrowRankList (PosTy.substList xs args) ≤ Ty.arrowRankList args by
        refine this ps fun p hp ↦ ?_
        have hsz : sizeOf p < sizeOf ps := List.sizeOf_lt_of_mem hp
        exact p.arrowRank_subst_le args
      intro xs hxs
      induction xs with
      | nil => simp [PosTy.substList, Ty.arrowRankList]
      | cons p ps ih =>
          simp only [PosTy.substList, Ty.arrowRankList]
          exact Nat.max_le.mpr ⟨hxs p List.mem_cons_self,
            ih fun q hq ↦ hxs q (List.mem_cons_of_mem _ hq)⟩
termination_by sizeOf P

/-- Substituting into a contractive purely positive body never yields a `Ty.recApp`. -/
public theorem PosTy.isRecApp_subst_eq_zero {P : PosTy} (h : P.IsContractive) (args : List Ty) :
    (P.subst args).isRecApp = 0 := by
  cases P with
  | unit => rfl
  | fuse _ _ => rfl
  | twist _ _ => rfl
  | sum _ => rfl
  | tvar _ => cases h
  | recApp _ _ => cases h

mutual
/-- Well-formedness of a type under `Δ` bound type variables and signature `sig`. -/
@[expose] public def Ty.WF (A : Ty) (sig : Sig) (Δ : ℕ) : Prop :=
  match A with
  | .tvar i => i < Δ
  | .unit => True
  | .fuse A B => A.WF sig Δ ∧ B.WF sig Δ
  | .twist A B => A.WF sig Δ ∧ B.WF sig Δ
  | .rarrow A B => A.WF sig Δ ∧ B.WF sig Δ
  | .lunder A B => A.WF sig Δ ∧ B.WF sig Δ
  | .uarrow A B => A.WF sig Δ ∧ B.WF sig Δ
  | .all A => A.WF sig (Δ + 1)
  | .sum bs => (bs.map Prod.fst).Nodup ∧ Ty.WFBranches bs sig Δ
  | .recApp F args =>
      ∃ d, sig.defs F = some d ∧ args.length = d.arity ∧ Ty.WFList args sig Δ

/-- Structural helper checking well-formedness of sum branches of a type. -/
@[expose] public def Ty.WFBranches : List (Label × Ty) → Sig → ℕ → Prop
  | [], _, _ => True
  | (_, A) :: bs, sig, Δ => A.WF sig Δ ∧ Ty.WFBranches bs sig Δ

/-- Structural helper checking well-formedness of a list of type arguments. -/
@[expose] public def Ty.WFList : List Ty → Sig → ℕ → Prop
  | [], _, _ => True
  | A :: args, sig, Δ => A.WF sig Δ ∧ Ty.WFList args sig Δ
end

/-- `Ty.WFBranches` holds iff every branch type is well-formed. -/
public theorem Ty.wfBranches_iff {bs : List (Label × Ty)} {sig : Sig} {Δ : ℕ} :
    Ty.WFBranches bs sig Δ ↔ ∀ p ∈ bs, p.2.WF sig Δ := by
  induction bs with
  | nil => simp [Ty.WFBranches]
  | cons p ps ih =>
      rcases p with ⟨l, A⟩
      simp [Ty.WFBranches, ih]

/-- `Ty.WFList` holds iff every argument type is well-formed. -/
public theorem Ty.wfList_iff {args : List Ty} {sig : Sig} {Δ : ℕ} :
    Ty.WFList args sig Δ ↔ ∀ A ∈ args, A.WF sig Δ := by
  induction args with
  | nil => simp [Ty.WFList]
  | cons A as ih => simp [Ty.WFList, ih]

mutual
/-- Renaming type variables in a type by `f : ℕ → ℕ`. -/
@[expose] public def Ty.rename (A : Ty) (f : ℕ → ℕ) : Ty :=
  match A with
  | .tvar i => .tvar (f i)
  | .unit => .unit
  | .fuse A B => .fuse (A.rename f) (B.rename f)
  | .twist A B => .twist (A.rename f) (B.rename f)
  | .rarrow A B => .rarrow (A.rename f) (B.rename f)
  | .lunder A B => .lunder (A.rename f) (B.rename f)
  | .uarrow A B => .uarrow (A.rename f) (B.rename f)
  | .all A => .all (A.rename fun i ↦ match i with | 0 => 0 | k + 1 => f k + 1)
  | .sum bs => .sum (Ty.renameBranches bs f)
  | .recApp F args => .recApp F (Ty.renameList args f)

/-- Structural helper renaming sum branches. -/
@[expose] public def Ty.renameBranches : List (Label × Ty) → (ℕ → ℕ) → List (Label × Ty)
  | [], _ => []
  | (l, A) :: bs, f => (l, A.rename f) :: Ty.renameBranches bs f

/-- Structural helper renaming a list of type arguments. -/
@[expose] public def Ty.renameList : List Ty → (ℕ → ℕ) → List Ty
  | [], _ => []
  | A :: args, f => A.rename f :: Ty.renameList args f
end

/-- `Ty.renameBranches` agrees with `List.map`. -/
public theorem Ty.renameBranches_eq_map (bs : List (Label × Ty)) (f : ℕ → ℕ) :
    Ty.renameBranches bs f = bs.map fun p ↦ (p.1, p.2.rename f) := by
  induction bs with
  | nil => rfl
  | cons p ps ih =>
      rcases p with ⟨l, A⟩
      simp [Ty.renameBranches, ih]

/-- `Ty.renameList` agrees with `List.map`. -/
public theorem Ty.renameList_eq_map (args : List Ty) (f : ℕ → ℕ) :
    Ty.renameList args f = args.map fun A ↦ A.rename f := by
  induction args with
  | nil => rfl
  | cons A as ih => simp [Ty.renameList, ih]

/-- Shifting all free type variables up by `1` (used when entering `∀ α. ...`). -/
@[expose] public def Ty.shift (A : Ty) : Ty := A.rename (· + 1)

/-- Lifting a type substitution `σ : ℕ → Ty` under one `∀`-binder. -/
@[expose] public def liftTySubst (σ : ℕ → Ty) : ℕ → Ty
  | 0 => .tvar 0
  | k + 1 => (σ k).shift

mutual
/-- Simultaneous substitution of types for De Bruijn type variables. -/
@[expose] public def Ty.substTy (A : Ty) (σ : ℕ → Ty) : Ty :=
  match A with
  | .tvar i => σ i
  | .unit => .unit
  | .fuse A B => .fuse (A.substTy σ) (B.substTy σ)
  | .twist A B => .twist (A.substTy σ) (B.substTy σ)
  | .rarrow A B => .rarrow (A.substTy σ) (B.substTy σ)
  | .lunder A B => .lunder (A.substTy σ) (B.substTy σ)
  | .uarrow A B => .uarrow (A.substTy σ) (B.substTy σ)
  | .all A => .all (A.substTy (liftTySubst σ))
  | .sum bs => .sum (Ty.substTyBranches bs σ)
  | .recApp F args => .recApp F (Ty.substTyList args σ)

/-- Structural helper substituting into sum branches. -/
@[expose] public def Ty.substTyBranches : List (Label × Ty) → (ℕ → Ty) → List (Label × Ty)
  | [], _ => []
  | (l, A) :: bs, σ => (l, A.substTy σ) :: Ty.substTyBranches bs σ

/-- Structural helper substituting into a list of type arguments. -/
@[expose] public def Ty.substTyList : List Ty → (ℕ → Ty) → List Ty
  | [], _ => []
  | A :: args, σ => A.substTy σ :: Ty.substTyList args σ
end

/-- `Ty.substTyBranches` agrees with `List.map`. -/
public theorem Ty.substTyBranches_eq_map (bs : List (Label × Ty)) (σ : ℕ → Ty) :
    Ty.substTyBranches bs σ = bs.map fun p ↦ (p.1, p.2.substTy σ) := by
  induction bs with
  | nil => rfl
  | cons p ps ih =>
      rcases p with ⟨l, A⟩
      simp [Ty.substTyBranches, ih]

/-- `Ty.substTyList` agrees with `List.map`. -/
public theorem Ty.substTyList_eq_map (args : List Ty) (σ : ℕ → Ty) :
    Ty.substTyList args σ = args.map fun A ↦ A.substTy σ := by
  induction args with
  | nil => rfl
  | cons A as ih => simp [Ty.substTyList, ih]

/-- Substituting a type `A` for the outermost bound type variable `0` in `B`. -/
@[expose] public def Ty.substTy0 (A B : Ty) : Ty :=
  B.substTy fun i ↦ match i with | 0 => A | k + 1 => .tvar k

/-- Helper: `lookup` commutes with `List.map` on values. -/
public theorem lookup_map_snd {α β γ : Type*} [BEq α]
    (f : β → γ) (xs : List (α × β)) (k : α) :
    (xs.map fun p ↦ (p.1, f p.2)).lookup k = (xs.lookup k).map f := by
  induction xs with
  | nil => simp [List.lookup]
  | cons p ps ih =>
      simp only [List.map_cons, List.lookup]
      split
      · rfl
      · exact ih

/-- Type renaming commutes with `PosTy.subst` on well-formed positive bodies. -/
public theorem PosTy.subst_rename {arities : TypeName → Option ℕ}
    (P : PosTy) (f : ℕ → ℕ) (args : List Ty) (hP : P.WF args.length arities) :
    (P.subst args).rename f = P.subst (args.map fun A ↦ A.rename f) := by
  match P with
  | .tvar i =>
      simp only [PosTy.WF] at hP
      simp [PosTy.subst, List.getD_eq_getElem?_getD, hP]
  | .unit => rfl
  | .fuse A B =>
      simp only [PosTy.WF] at hP
      simp only [PosTy.subst, Ty.rename, A.subst_rename f args hP.1, B.subst_rename f args hP.2]
  | .twist A B =>
      simp only [PosTy.WF] at hP
      simp only [PosTy.subst, Ty.rename, A.subst_rename f args hP.1, B.subst_rename f args hP.2]
  | .sum bs =>
      simp only [PosTy.WF, PosTy.wfBranches_iff] at hP
      simp only [PosTy.subst, Ty.rename, PosTy.substBranches_eq_map, Ty.renameBranches_eq_map,
        List.map_map]
      congr 1
      apply List.map_congr_left
      intro p hp
      have hsz : sizeOf p.2 < sizeOf bs := sizeOf_snd_lt_of_mem hp
      simp only [Function.comp_apply]
      congr 1
      exact p.2.subst_rename f args (hP.2 p hp)
  | .recApp F ps =>
      simp only [PosTy.WF, PosTy.wfList_iff] at hP
      rcases hP with ⟨k, _, _, hps⟩
      simp only [PosTy.subst, Ty.rename, PosTy.substList_eq_map, Ty.renameList_eq_map,
        List.map_map]
      congr 1
      apply List.map_congr_left
      intro p hp
      have hsz : sizeOf p < sizeOf ps := List.sizeOf_lt_of_mem hp
      exact p.subst_rename f args (hps p hp)
termination_by sizeOf P

/-- Type substitution commutes with `PosTy.subst` on well-formed positive bodies. -/
public theorem PosTy.subst_substTy {arities : TypeName → Option ℕ}
    (P : PosTy) (σ : ℕ → Ty) (args : List Ty) (hP : P.WF args.length arities) :
    (P.subst args).substTy σ = P.subst (args.map fun A ↦ A.substTy σ) := by
  match P with
  | .tvar i =>
      simp only [PosTy.WF] at hP
      simp [PosTy.subst, List.getD_eq_getElem?_getD, hP]
  | .unit => rfl
  | .fuse A B =>
      simp only [PosTy.WF] at hP
      simp only [PosTy.subst, Ty.substTy, A.subst_substTy σ args hP.1,
        B.subst_substTy σ args hP.2]
  | .twist A B =>
      simp only [PosTy.WF] at hP
      simp only [PosTy.subst, Ty.substTy, A.subst_substTy σ args hP.1,
        B.subst_substTy σ args hP.2]
  | .sum bs =>
      simp only [PosTy.WF, PosTy.wfBranches_iff] at hP
      simp only [PosTy.subst, Ty.substTy, PosTy.substBranches_eq_map, Ty.substTyBranches_eq_map,
        List.map_map]
      congr 1
      apply List.map_congr_left
      intro p hp
      have hsz : sizeOf p.2 < sizeOf bs := sizeOf_snd_lt_of_mem hp
      simp only [Function.comp_apply]
      congr 1
      exact p.2.subst_substTy σ args (hP.2 p hp)
  | .recApp F ps =>
      simp only [PosTy.WF, PosTy.wfList_iff] at hP
      rcases hP with ⟨k, _, _, hps⟩
      simp only [PosTy.subst, Ty.substTy, PosTy.substList_eq_map, Ty.substTyList_eq_map,
        List.map_map]
      congr 1
      apply List.map_congr_left
      intro p hp
      have hsz : sizeOf p < sizeOf ps := List.sizeOf_lt_of_mem hp
      exact p.subst_substTy σ args (hps p hp)
termination_by sizeOf P

/-- `Ty.rename` preserves `arrowRank`. -/
public theorem Ty.arrowRank_rename (A : Ty) (f : ℕ → ℕ) :
    (A.rename f).arrowRank = A.arrowRank := by
  match A with
  | .tvar _ | .unit => rfl
  | .fuse A B | .twist A B | .rarrow A B | .lunder A B | .uarrow A B =>
      simp only [Ty.rename, Ty.arrowRank, A.arrowRank_rename f, B.arrowRank_rename f]
  | .all A =>
      simp only [Ty.rename, Ty.arrowRank, A.arrowRank_rename]
  | .sum bs =>
      simp only [Ty.rename, Ty.arrowRank]
      suffices ∀ xs : List (Label × Ty),
          (∀ p ∈ xs, (p.2.rename f).arrowRank = p.2.arrowRank) →
          Ty.arrowRankBranches (Ty.renameBranches xs f) = Ty.arrowRankBranches xs by
        refine this bs fun p hp ↦ ?_
        have hsz : sizeOf p.2 < sizeOf bs := sizeOf_snd_lt_of_mem hp
        exact p.2.arrowRank_rename f
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons p ps ih =>
          rcases p with ⟨l, B⟩
          simp only [Ty.renameBranches, Ty.arrowRankBranches, hxs (l, B) List.mem_cons_self,
            ih fun q hq ↦ hxs q (List.mem_cons_of_mem _ hq)]
  | .recApp F args =>
      simp only [Ty.rename, Ty.arrowRank]
      suffices ∀ xs : List Ty,
          (∀ X ∈ xs, (X.rename f).arrowRank = X.arrowRank) →
          Ty.arrowRankList (Ty.renameList xs f) = Ty.arrowRankList xs by
        refine this args fun X hX ↦ ?_
        have hsz : sizeOf X < sizeOf args := List.sizeOf_lt_of_mem hX
        exact X.arrowRank_rename f
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons X Xs ih =>
          simp only [Ty.renameList, Ty.arrowRankList, hxs X List.mem_cons_self,
            ih fun Y hY ↦ hxs Y (List.mem_cons_of_mem _ hY)]
termination_by sizeOf A

mutual
/-- Equirecursive type equivalence under a signature `sig` (Section 6: silent folding/unfolding of
`F[θ]` and structural congruence). -/
public inductive TyEquiv (sig : Sig) : Ty → Ty → Prop where
  | refl (A : Ty) : TyEquiv sig A A
  | symm {A B : Ty} : TyEquiv sig A B → TyEquiv sig B A
  | trans {A B C : Ty} : TyEquiv sig A B → TyEquiv sig B C → TyEquiv sig A C
  | unfold {F : TypeName} {d : TypeDef} {args : List Ty} :
      sig.defs F = some d → args.length = d.arity →
      TyEquiv sig (.recApp F args) (d.body.subst args)
  | fuse {A₁ A₂ B₁ B₂ : Ty} :
      TyEquiv sig A₁ A₂ → TyEquiv sig B₁ B₂ → TyEquiv sig (.fuse A₁ B₁) (.fuse A₂ B₂)
  | twist {A₁ A₂ B₁ B₂ : Ty} :
      TyEquiv sig A₁ A₂ → TyEquiv sig B₁ B₂ → TyEquiv sig (.twist A₁ B₁) (.twist A₂ B₂)
  | rarrow {A₁ A₂ B₁ B₂ : Ty} :
      TyEquiv sig A₁ A₂ → TyEquiv sig B₁ B₂ → TyEquiv sig (.rarrow A₁ B₁) (.rarrow A₂ B₂)
  | lunder {A₁ A₂ B₁ B₂ : Ty} :
      TyEquiv sig A₁ A₂ → TyEquiv sig B₁ B₂ → TyEquiv sig (.lunder A₁ B₁) (.lunder A₂ B₂)
  | uarrow {A₁ A₂ B₁ B₂ : Ty} :
      TyEquiv sig A₁ A₂ → TyEquiv sig B₁ B₂ → TyEquiv sig (.uarrow A₁ B₁) (.uarrow A₂ B₂)
  | all {A₁ A₂ : Ty} : TyEquiv sig A₁ A₂ → TyEquiv sig (.all A₁) (.all A₂)
  | sum {bs₁ bs₂ : List (Label × Ty)} :
      TyEquivBranches sig bs₁ bs₂ → TyEquiv sig (.sum bs₁) (.sum bs₂)
  | recApp {F : TypeName} {args₁ args₂ : List Ty} :
      TyEquivList sig args₁ args₂ → TyEquiv sig (.recApp F args₁) (.recApp F args₂)

/-- Pointwise equirecursive type equivalence on sum branch lists. -/
public inductive TyEquivBranches (sig : Sig) :
    List (Label × Ty) → List (Label × Ty) → Prop where
  | nil : TyEquivBranches sig [] []
  | cons {l : Label} {A₁ A₂ : Ty} {bs₁ bs₂ : List (Label × Ty)} :
      TyEquiv sig A₁ A₂ → TyEquivBranches sig bs₁ bs₂ →
      TyEquivBranches sig ((l, A₁) :: bs₁) ((l, A₂) :: bs₂)

/-- Pointwise equirecursive type equivalence on lists of type arguments. -/
public inductive TyEquivList (sig : Sig) : List Ty → List Ty → Prop where
  | nil : TyEquivList sig [] []
  | cons {A₁ A₂ : Ty} {args₁ args₂ : List Ty} :
      TyEquiv sig A₁ A₂ → TyEquivList sig args₁ args₂ →
      TyEquivList sig (A₁ :: args₁) (A₂ :: args₂)
end

/-! ### Structural API Lemmas -/

/-- Well-formedness of a positive type variable. -/
public theorem PosTy.WF_tvar {i ar : ℕ} {arities : TypeName → Option ℕ} :
    (PosTy.tvar i).WF ar arities ↔ i < ar := Iff.rfl

/-- Well-formedness of the positive unit type. -/
@[simp] public theorem PosTy.WF_unit {ar : ℕ} {arities : TypeName → Option ℕ} :
    PosTy.unit.WF ar arities ↔ True := Iff.rfl

/-- Well-formedness of a positive fuse type. -/
public theorem PosTy.WF_fuse {A B : PosTy} {ar : ℕ} {arities : TypeName → Option ℕ} :
    (PosTy.fuse A B).WF ar arities ↔ A.WF ar arities ∧ B.WF ar arities := Iff.rfl

/-- Well-formedness of a positive twist type. -/
public theorem PosTy.WF_twist {A B : PosTy} {ar : ℕ} {arities : TypeName → Option ℕ} :
    (PosTy.twist A B).WF ar arities ↔ A.WF ar arities ∧ B.WF ar arities := Iff.rfl

/-- Well-formedness of a positive sum type. -/
public theorem PosTy.WF_sum {bs : List (Label × PosTy)} {ar : ℕ}
    {arities : TypeName → Option ℕ} :
    (PosTy.sum bs).WF ar arities ↔
      (bs.map Prod.fst).Nodup ∧ PosTy.WFBranches bs ar arities := Iff.rfl

/-- Well-formedness of a positive recursive application. -/
public theorem PosTy.WF_recApp {F : TypeName} {ps : List PosTy} {ar : ℕ}
    {arities : TypeName → Option ℕ} :
    (PosTy.recApp F ps).WF ar arities ↔
      ∃ k, arities F = some k ∧ ps.length = k ∧ PosTy.WFList ps ar arities := Iff.rfl

/-- Well-formedness of empty positive sum branches. -/
@[simp] public theorem PosTy.WFBranches_nil {ar : ℕ} {arities : TypeName → Option ℕ} :
    PosTy.WFBranches [] ar arities ↔ True := Iff.rfl

/-- Well-formedness of a cons cell of positive sum branches. -/
public theorem PosTy.WFBranches_cons {l : Label} {A : PosTy} {bs : List (Label × PosTy)}
    {ar : ℕ} {arities : TypeName → Option ℕ} :
    PosTy.WFBranches ((l, A) :: bs) ar arities ↔
      A.WF ar arities ∧ PosTy.WFBranches bs ar arities := Iff.rfl

/-- Well-formedness of an empty positive argument list. -/
@[simp] public theorem PosTy.WFList_nil {ar : ℕ} {arities : TypeName → Option ℕ} :
    PosTy.WFList [] ar arities ↔ True := Iff.rfl

/-- Well-formedness of a cons cell of positive type arguments. -/
public theorem PosTy.WFList_cons {P : PosTy} {ps : List PosTy} {ar : ℕ}
    {arities : TypeName → Option ℕ} :
    PosTy.WFList (P :: ps) ar arities ↔ P.WF ar arities ∧ PosTy.WFList ps ar arities := Iff.rfl

/-- Substituting into a positive type variable. -/
@[simp] public theorem PosTy.subst_tvar (i : ℕ) (args : List Ty) :
    (PosTy.tvar i).subst args = args.getD i .unit := rfl

/-- Substituting into the positive unit type. -/
@[simp] public theorem PosTy.subst_unit (args : List Ty) :
    PosTy.unit.subst args = .unit := rfl

/-- Substituting into a positive fuse type. -/
@[simp] public theorem PosTy.subst_fuse (A B : PosTy) (args : List Ty) :
    (PosTy.fuse A B).subst args = .fuse (A.subst args) (B.subst args) := rfl

/-- Substituting into a positive twist type. -/
@[simp] public theorem PosTy.subst_twist (A B : PosTy) (args : List Ty) :
    (PosTy.twist A B).subst args = .twist (A.subst args) (B.subst args) := rfl

/-- Substituting into a positive sum type. -/
@[simp] public theorem PosTy.subst_sum (bs : List (Label × PosTy)) (args : List Ty) :
    (PosTy.sum bs).subst args = .sum (PosTy.substBranches bs args) := rfl

/-- Substituting into a positive recursive application. -/
@[simp] public theorem PosTy.subst_recApp (F : TypeName) (ps : List PosTy) (args : List Ty) :
    (PosTy.recApp F ps).subst args = .recApp F (PosTy.substList ps args) := rfl

/-- Substituting into empty positive sum branches. -/
@[simp] public theorem PosTy.substBranches_nil (args : List Ty) :
    PosTy.substBranches [] args = [] := rfl

/-- Substituting into a cons cell of positive sum branches. -/
@[simp] public theorem PosTy.substBranches_cons (l : Label) (A : PosTy)
    (bs : List (Label × PosTy)) (args : List Ty) :
    PosTy.substBranches ((l, A) :: bs) args =
      (l, A.subst args) :: PosTy.substBranches bs args := rfl

/-- Substituting into an empty positive argument list. -/
@[simp] public theorem PosTy.substList_nil (args : List Ty) :
    PosTy.substList [] args = [] := rfl

/-- Substituting into a cons cell of positive type arguments. -/
@[simp] public theorem PosTy.substList_cons (P : PosTy) (ps : List PosTy) (args : List Ty) :
    PosTy.substList (P :: ps) args = P.subst args :: PosTy.substList ps args := rfl

/-- Well-formedness of a type variable. -/
public theorem Ty.WF_tvar {sig : Sig} {Δ i : ℕ} :
    (Ty.tvar i).WF sig Δ ↔ i < Δ := Iff.rfl

/-- Well-formedness of the unit type. -/
@[simp] public theorem Ty.WF_unit {sig : Sig} {Δ : ℕ} :
    Ty.unit.WF sig Δ ↔ True := Iff.rfl

/-- Well-formedness of a fuse type. -/
public theorem Ty.WF_fuse {sig : Sig} {Δ : ℕ} {A B : Ty} :
    (Ty.fuse A B).WF sig Δ ↔ A.WF sig Δ ∧ B.WF sig Δ := Iff.rfl

/-- Well-formedness of a twist type. -/
public theorem Ty.WF_twist {sig : Sig} {Δ : ℕ} {A B : Ty} :
    (Ty.twist A B).WF sig Δ ↔ A.WF sig Δ ∧ B.WF sig Δ := Iff.rfl

/-- Well-formedness of a right-arrow type. -/
public theorem Ty.WF_rarrow {sig : Sig} {Δ : ℕ} {A B : Ty} :
    (Ty.rarrow A B).WF sig Δ ↔ A.WF sig Δ ∧ B.WF sig Δ := Iff.rfl

/-- Well-formedness of a left-under type. -/
public theorem Ty.WF_lunder {sig : Sig} {Δ : ℕ} {A B : Ty} :
    (Ty.lunder A B).WF sig Δ ↔ A.WF sig Δ ∧ B.WF sig Δ := Iff.rfl

/-- Well-formedness of an unrestricted arrow type. -/
public theorem Ty.WF_uarrow {sig : Sig} {Δ : ℕ} {A B : Ty} :
    (Ty.uarrow A B).WF sig Δ ↔ A.WF sig Δ ∧ B.WF sig Δ := Iff.rfl

/-- Well-formedness of a universal type. -/
public theorem Ty.WF_all {sig : Sig} {Δ : ℕ} {A : Ty} :
    (Ty.all A).WF sig Δ ↔ A.WF sig (Δ + 1) := Iff.rfl

/-- Well-formedness of a sum type. -/
public theorem Ty.WF_sum {sig : Sig} {Δ : ℕ} {bs : List (Label × Ty)} :
    (Ty.sum bs).WF sig Δ ↔ (bs.map Prod.fst).Nodup ∧ Ty.WFBranches bs sig Δ := Iff.rfl

/-- Well-formedness of a recursive application type. -/
public theorem Ty.WF_recApp {sig : Sig} {Δ : ℕ} {F : TypeName} {args : List Ty} :
    (Ty.recApp F args).WF sig Δ ↔
      ∃ d, sig.defs F = some d ∧ args.length = d.arity ∧ Ty.WFList args sig Δ := Iff.rfl

/-- Well-formedness of empty sum branches. -/
@[simp] public theorem Ty.WFBranches_nil {sig : Sig} {Δ : ℕ} :
    Ty.WFBranches [] sig Δ ↔ True := Iff.rfl

/-- Well-formedness of a cons cell of sum branches. -/
public theorem Ty.WFBranches_cons {l : Label} {A : Ty} {bs : List (Label × Ty)}
    {sig : Sig} {Δ : ℕ} :
    Ty.WFBranches ((l, A) :: bs) sig Δ ↔ A.WF sig Δ ∧ Ty.WFBranches bs sig Δ := Iff.rfl

/-- Well-formedness of an empty type argument list. -/
@[simp] public theorem Ty.WFList_nil {sig : Sig} {Δ : ℕ} :
    Ty.WFList [] sig Δ ↔ True := Iff.rfl

/-- Well-formedness of a cons cell of type arguments. -/
public theorem Ty.WFList_cons {A : Ty} {args : List Ty} {sig : Sig} {Δ : ℕ} :
    Ty.WFList (A :: args) sig Δ ↔ A.WF sig Δ ∧ Ty.WFList args sig Δ := Iff.rfl

/-- Renaming a type variable. -/
@[simp] public theorem Ty.rename_tvar (i : ℕ) (f : ℕ → ℕ) :
    (Ty.tvar i).rename f = .tvar (f i) := rfl

/-- Renaming the unit type. -/
@[simp] public theorem Ty.rename_unit (f : ℕ → ℕ) : Ty.unit.rename f = .unit := rfl

/-- Renaming a fuse type. -/
@[simp] public theorem Ty.rename_fuse (A B : Ty) (f : ℕ → ℕ) :
    (Ty.fuse A B).rename f = .fuse (A.rename f) (B.rename f) := rfl

/-- Renaming a twist type. -/
@[simp] public theorem Ty.rename_twist (A B : Ty) (f : ℕ → ℕ) :
    (Ty.twist A B).rename f = .twist (A.rename f) (B.rename f) := rfl

/-- Renaming a right-arrow type. -/
@[simp] public theorem Ty.rename_rarrow (A B : Ty) (f : ℕ → ℕ) :
    (Ty.rarrow A B).rename f = .rarrow (A.rename f) (B.rename f) := rfl

/-- Renaming a left-under type. -/
@[simp] public theorem Ty.rename_lunder (A B : Ty) (f : ℕ → ℕ) :
    (Ty.lunder A B).rename f = .lunder (A.rename f) (B.rename f) := rfl

/-- Renaming an unrestricted arrow type. -/
@[simp] public theorem Ty.rename_uarrow (A B : Ty) (f : ℕ → ℕ) :
    (Ty.uarrow A B).rename f = .uarrow (A.rename f) (B.rename f) := rfl

/-- Renaming a universal type. -/
@[simp] public theorem Ty.rename_all (A : Ty) (f : ℕ → ℕ) :
    (Ty.all A).rename f = .all (A.rename fun i ↦ match i with | 0 => 0 | k + 1 => f k + 1) := rfl

/-- Renaming a sum type. -/
@[simp] public theorem Ty.rename_sum (bs : List (Label × Ty)) (f : ℕ → ℕ) :
    (Ty.sum bs).rename f = .sum (Ty.renameBranches bs f) := rfl

/-- Renaming a recursive application type. -/
@[simp] public theorem Ty.rename_recApp (F : TypeName) (args : List Ty) (f : ℕ → ℕ) :
    (Ty.recApp F args).rename f = .recApp F (Ty.renameList args f) := rfl

/-- Shifting a type equals renaming by `(· + 1)`. -/
public theorem Ty.shift_eq_rename (A : Ty) : A.shift = A.rename (· + 1) := rfl

/-- Substituting into a type variable. -/
@[simp] public theorem Ty.substTy_tvar (i : ℕ) (σ : ℕ → Ty) :
    (Ty.tvar i).substTy σ = σ i := rfl

/-- Substituting into the unit type. -/
@[simp] public theorem Ty.substTy_unit (σ : ℕ → Ty) : Ty.unit.substTy σ = .unit := rfl

/-- Substituting into a fuse type. -/
@[simp] public theorem Ty.substTy_fuse (A B : Ty) (σ : ℕ → Ty) :
    (Ty.fuse A B).substTy σ = .fuse (A.substTy σ) (B.substTy σ) := rfl

/-- Substituting into a twist type. -/
@[simp] public theorem Ty.substTy_twist (A B : Ty) (σ : ℕ → Ty) :
    (Ty.twist A B).substTy σ = .twist (A.substTy σ) (B.substTy σ) := rfl

/-- Substituting into a right-arrow type. -/
@[simp] public theorem Ty.substTy_rarrow (A B : Ty) (σ : ℕ → Ty) :
    (Ty.rarrow A B).substTy σ = .rarrow (A.substTy σ) (B.substTy σ) := rfl

/-- Substituting into a left-under type. -/
@[simp] public theorem Ty.substTy_lunder (A B : Ty) (σ : ℕ → Ty) :
    (Ty.lunder A B).substTy σ = .lunder (A.substTy σ) (B.substTy σ) := rfl

/-- Substituting into an unrestricted arrow type. -/
@[simp] public theorem Ty.substTy_uarrow (A B : Ty) (σ : ℕ → Ty) :
    (Ty.uarrow A B).substTy σ = .uarrow (A.substTy σ) (B.substTy σ) := rfl

/-- Substituting into a universal type. -/
@[simp] public theorem Ty.substTy_all (A : Ty) (σ : ℕ → Ty) :
    (Ty.all A).substTy σ = .all (A.substTy (liftTySubst σ)) := rfl

/-- Substituting into a sum type. -/
@[simp] public theorem Ty.substTy_sum (bs : List (Label × Ty)) (σ : ℕ → Ty) :
    (Ty.sum bs).substTy σ = .sum (Ty.substTyBranches bs σ) := rfl

/-- Substituting into a recursive application type. -/
@[simp] public theorem Ty.substTy_recApp (F : TypeName) (args : List Ty) (σ : ℕ → Ty) :
    (Ty.recApp F args).substTy σ = .recApp F (Ty.substTyList args σ) := rfl

/-- `Ty.substTy0 A B` is simultaneous substitution replacing `0` by `A` and shifting others down. -/
public theorem Ty.substTy0_eq_substTy (A B : Ty) :
    Ty.substTy0 A B = B.substTy (fun i ↦ match i with | 0 => A | k + 1 => .tvar k) := rfl

end Papers.arxiv_2503_03153
