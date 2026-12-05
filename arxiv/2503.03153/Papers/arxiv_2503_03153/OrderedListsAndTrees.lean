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

public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2503_03153.LogicalPredicate
import Papers.arxiv_2503_03153.FundamentalTheorem
import Papers.arxiv_2503_03153.BinaryFundamentalTheorem
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Order.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.OfFn

/-!
# Free Theorems for Ordered Lists, Fold, Binary Trees, and Linear Lists

Formalizes Sections 7, 8, and 9 of C. B. Aberlé, Chris Martens, and Frank Pfenning,
*Substructural Parametricity* (`arXiv:2503.03153`):
- Section 7: `llist` and `rlist` unfolding lemma (`lm:ordlist`), identity on `llist` (`ex:listid`),
  identity/reversal theorems on `llist` and `rlist`, and uniqueness of right `fold`.
- Section 8: `lxrtree`, `xlrtree`, and `lrxtree` (with the typo `xlrtree` on the right-hand side of
  `lrxtree` at `main.tex:1115` repaired; see `NonVacuityAndNotes.lean` for the disproof of the
  literal typo) and uniqueness of inorder, preorder, and postorder traversals (`thm:tree-traverse`).
- Section 9: linear list functions `∀ α. list α ⊸ list α` are permutations (both pointwise
  `ws.Perm vs` and uniform per-length `Equiv.Perm (Fin n)` via the binary linear FTLR).

## Main definitions

- `Papers.arxiv_2503_03153.stdSig`: contractive well-formed signature defining `llist`, `rlist`,
  `lxrtree`, `xlrtree`, and `lrxtree`.
- `Papers.arxiv_2503_03153.valList`, `BinTree`, `valLxrTree`, `valXlrTree`, `valLrxTree`,
  `inorder`, `preorder`, `postorder`: canonical closed-value encodings and tree traversals.

## Main results

- `Papers.arxiv_2503_03153.logVal_llist_iff`, `logVal_rlist_iff`: Lemma `lm:ordlist` (Section 7).
- `Papers.arxiv_2503_03153.llist_to_llist_eq_id`: Theorem `ex:listid` (Section 7).
- `Papers.arxiv_2503_03153.ordered_list_free_theorems`: 3-part ordered list theorem (Section 7).
- `Papers.arxiv_2503_03153.ordered_fold_unique`, `ordered_fold_unique_of_typed`: uniqueness of
  `fold` (Section 7).
- `Papers.arxiv_2503_03153.tree_traverse_free_theorems`: Theorem `thm:tree-traverse` (Section 8).
- `Papers.arxiv_2503_03153.linear_list_eq_perm`, `linear_list_uniform_perm`: linear list
  permutation theorems (Section 9).
-/

namespace Papers.arxiv_2503_03153

public section

/-! ### Standard signature for ordered lists and binary trees -/

/-- Recursive definition `llist α = ⊕{nil : 1, cons : α • llist α}` (Section 7, main.tex:960). -/
@[expose] public def llistDef : TypeDef where
  arity := 1
  body := .sum [("nil", .unit), ("cons", .fuse (.tvar 0) (.recApp "llist" [.tvar 0]))]
  contractive := trivial

/-- Recursive definition `rlist α = ⊕{nil : 1, cons : α ∘ rlist α}` (Section 7, main.tex:961). -/
@[expose] public def rlistDef : TypeDef where
  arity := 1
  body := .sum [("nil", .unit), ("cons", .twist (.tvar 0) (.recApp "rlist" [.tvar 0]))]
  contractive := trivial

/-- Recursive definition `lxrtree α = ⊕{leaf : 1, cons : (lxrtree α • α) • lxrtree α}`
(Section 8, main.tex:1113). -/
@[expose] public def lxrtreeDef : TypeDef where
  arity := 1
  body := .sum [
    ("leaf", .unit),
    ("cons", .fuse (.fuse (.recApp "lxrtree" [.tvar 0]) (.tvar 0)) (.recApp "lxrtree" [.tvar 0]))
  ]
  contractive := trivial

/-- Recursive definition `xlrtree α = ⊕{leaf : 1, cons : (xlrtree α ∘ α) • xlrtree α}`
(Section 8, main.tex:1114). -/
@[expose] public def xlrtreeDef : TypeDef where
  arity := 1
  body := .sum [
    ("leaf", .unit),
    ("cons", .fuse (.twist (.recApp "xlrtree" [.tvar 0]) (.tvar 0)) (.recApp "xlrtree" [.tvar 0]))
  ]
  contractive := trivial

/-- Recursive definition `lrxtree α = ⊕{leaf : 1, cons : lrxtree α • (α ∘ lrxtree α)}`
(Section 8, main.tex:1115, repairing the literal typo `xlrtree` on the right-hand side to
`lrxtree`). -/
@[expose] public def lrxtreeDef : TypeDef where
  arity := 1
  body := .sum [
    ("leaf", .unit),
    ("cons", .fuse (.recApp "lrxtree" [.tvar 0]) (.twist (.tvar 0) (.recApp "lrxtree" [.tvar 0])))
  ]
  contractive := trivial

/-- Well-formedness of `llistDef` in any arity table binding `"llist"` to arity `1`. -/
public theorem llistDef_wf (arities : TypeName → Option ℕ) (h : arities "llist" = some 1) :
    llistDef.body.WF 1 arities := by
  simp [llistDef, PosTy.WF_sum, PosTy.WF_fuse, PosTy.WF_tvar, PosTy.WF_recApp,
    PosTy.WFBranches_cons, PosTy.WFList_cons, h]

/-- Well-formedness of `rlistDef` in any arity table binding `"rlist"` to arity `1`. -/
public theorem rlistDef_wf (arities : TypeName → Option ℕ) (h : arities "rlist" = some 1) :
    rlistDef.body.WF 1 arities := by
  simp [rlistDef, PosTy.WF_sum, PosTy.WF_twist, PosTy.WF_tvar, PosTy.WF_recApp,
    PosTy.WFBranches_cons, PosTy.WFList_cons, h]

/-- Well-formedness of `lxrtreeDef` in any arity table binding `"lxrtree"` to arity `1`. -/
public theorem lxrtreeDef_wf (arities : TypeName → Option ℕ) (h : arities "lxrtree" = some 1) :
    lxrtreeDef.body.WF 1 arities := by
  simp [lxrtreeDef, PosTy.WF_sum, PosTy.WF_fuse, PosTy.WF_tvar, PosTy.WF_recApp,
    PosTy.WFBranches_cons, PosTy.WFList_cons, h]

/-- Well-formedness of `xlrtreeDef` in any arity table binding `"xlrtree"` to arity `1`. -/
public theorem xlrtreeDef_wf (arities : TypeName → Option ℕ) (h : arities "xlrtree" = some 1) :
    xlrtreeDef.body.WF 1 arities := by
  simp [xlrtreeDef, PosTy.WF_sum, PosTy.WF_fuse, PosTy.WF_twist, PosTy.WF_tvar, PosTy.WF_recApp,
    PosTy.WFBranches_cons, PosTy.WFList_cons, h]

/-- Well-formedness of `lrxtreeDef` in any arity table binding `"lrxtree"` to arity `1`. -/
public theorem lrxtreeDef_wf (arities : TypeName → Option ℕ) (h : arities "lrxtree" = some 1) :
    lrxtreeDef.body.WF 1 arities := by
  simp [lrxtreeDef, PosTy.WF_sum, PosTy.WF_fuse, PosTy.WF_twist, PosTy.WF_tvar, PosTy.WF_recApp,
    PosTy.WFBranches_cons, PosTy.WFList_cons, h]

/-- Standard signature containing `llist`, `rlist`, `lxrtree`, `xlrtree`, and `lrxtree`. -/
@[expose] public def stdSig : Sig where
  defs F :=
    match F with
    | "llist" => some llistDef
    | "rlist" => some rlistDef
    | "lxrtree" => some lxrtreeDef
    | "xlrtree" => some xlrtreeDef
    | "lrxtree" => some lrxtreeDef
    | _ => none
  wf F d hdef := by
    by_cases h1 : F = "llist"
    · subst h1; simp only [Option.some.injEq] at hdef; subst hdef
      exact llistDef_wf _ rfl
    · by_cases h2 : F = "rlist"
      · subst h2; simp only [Option.some.injEq] at hdef; subst hdef
        exact rlistDef_wf _ rfl
      · by_cases h3 : F = "lxrtree"
        · subst h3; simp only [Option.some.injEq] at hdef; subst hdef
          exact lxrtreeDef_wf _ rfl
        · by_cases h4 : F = "xlrtree"
          · subst h4; simp only [Option.some.injEq] at hdef; subst hdef
            exact xlrtreeDef_wf _ rfl
          · by_cases h5 : F = "lrxtree"
            · subst h5; simp only [Option.some.injEq] at hdef; subst hdef
              exact lrxtreeDef_wf _ rfl
            · split at hdef
              · exact absurd rfl h1
              · exact absurd rfl h2
              · exact absurd rfl h3
              · exact absurd rfl h4
              · exact absurd rfl h5
              · cases hdef

/-- Type `llist A`. -/
public abbrev llistTy (A : Ty) : Ty := .recApp "llist" [A]

/-- Type `rlist A`. -/
public abbrev rlistTy (A : Ty) : Ty := .recApp "rlist" [A]

/-- Type `lxrtree A`. -/
public abbrev lxrtreeTy (A : Ty) : Ty := .recApp "lxrtree" [A]

/-- Type `xlrtree A`. -/
public abbrev xlrtreeTy (A : Ty) : Ty := .recApp "xlrtree" [A]

/-- Type `lrxtree A`. -/
public abbrev lrxtreeTy (A : Ty) : Ty := .recApp "lrxtree" [A]

/-- Polymorphic type of right fold `∀ α. ∀ β. ((α • β) ↠ β) → β → llist α ↠ β`
(Section 7, main.tex:1066–1067). -/
public abbrev foldTy : Ty :=
  .all (.all (.uarrow (.rarrow (.fuse (.tvar 1) (.tvar 0)) (.tvar 0))
    (.uarrow (.tvar 0) (.rarrow (llistTy (.tvar 1)) (.tvar 0)))))

/-! ### Value encodings of lists and binary trees -/

/-- Closed-value encoding `[v₁, ..., vₙ] = cons(v₁, ..., cons(vₙ, nil ()))`. -/
@[expose] public def valList : List ClosedVal → ClosedVal
  | [] => ClosedVal.inj "nil" ClosedVal.unit
  | v :: vs => ClosedVal.inj "cons" (ClosedVal.pair v (valList vs))

/-- `valList` is injective on lists of closed values. -/
public theorem valList_injective : Function.Injective valList := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys =>
          have hv := congrArg ClosedVal.val h
          simp [valList] at hv
  | cons x xs ih =>
      cases ys with
      | nil =>
          have hv := congrArg ClosedVal.val h
          simp [valList] at hv
      | cons y ys =>
          have hv := congrArg ClosedVal.val h
          simp only [valList, ClosedVal.val_inj, ClosedVal.val_pair, Val.inj.injEq,
            Val.pair.injEq, true_and] at hv
          exact congrArg₂ List.cons (ClosedVal.ext hv.1) (ih (ClosedVal.ext hv.2))

/-- Binary trees with node labels of type `α`. -/
public inductive BinTree (α : Type*) where
  | leaf : BinTree α
  | node : BinTree α → α → BinTree α → BinTree α
  deriving Repr, DecidableEq

/-- Inorder traversal (left, root, right). -/
@[expose] public def inorder {α : Type*} : BinTree α → List α
  | .leaf => []
  | .node l x r => inorder l ++ [x] ++ inorder r

/-- Preorder traversal (root, left, right). -/
@[expose] public def preorder {α : Type*} : BinTree α → List α
  | .leaf => []
  | .node l x r => [x] ++ preorder l ++ preorder r

/-- Postorder traversal (left, right, root). -/
@[expose] public def postorder {α : Type*} : BinTree α → List α
  | .leaf => []
  | .node l x r => postorder l ++ postorder r ++ [x]

/-- Closed-value encoding of a binary tree matching `lxrtree` (`((l, x), r)`). -/
@[expose] public def valLxrTree : BinTree ClosedVal → ClosedVal
  | .leaf => ClosedVal.inj "leaf" ClosedVal.unit
  | .node l x r => ClosedVal.inj "cons" (ClosedVal.pair (ClosedVal.pair (valLxrTree l) x)
      (valLxrTree r))

/-- Closed-value encoding of a binary tree matching `xlrtree` (`((l, x), r)`). -/
@[expose] public def valXlrTree : BinTree ClosedVal → ClosedVal
  | .leaf => ClosedVal.inj "leaf" ClosedVal.unit
  | .node l x r => ClosedVal.inj "cons" (ClosedVal.pair (ClosedVal.pair (valXlrTree l) x)
      (valXlrTree r))

/-- Closed-value encoding of a binary tree matching `lrxtree` (`(l, (x, r))`). -/
@[expose] public def valLrxTree : BinTree ClosedVal → ClosedVal
  | .leaf => ClosedVal.inj "leaf" ClosedVal.unit
  | .node l x r => ClosedVal.inj "cons" (ClosedVal.pair (valLrxTree l)
      (ClosedVal.pair x (valLrxTree r)))

/-! ### Section 7: Ordered Lists Lemma (`lm:ordlist`) and Free Theorems -/

/-- **Ordered Lists Lemma (Part 1, `lm:ordlist`, Section 7 of `arXiv:2503.03153`,
main.tex:964–981)**: one-step unfolding of `m ⊩^S v ∈ [llist A]`. -/
public theorem logVal_llist_iff {M : Type*} [Monoid M]
    (A : Ty) (S : TyEnv M) (m : M) (v : ClosedVal) :
    LogVal stdSig (llistTy A) S m v ↔
      (m = 1 ∧ v = ClosedVal.inj "nil" ClosedVal.unit) ∨
      ∃ m₁ m₂ : M, m = m₁ * m₂ ∧ ∃ v₁ v₂ : ClosedVal,
        v = ClosedVal.inj "cons" (ClosedVal.pair v₁ v₂) ∧
        LogVal stdSig A S m₁ v₁ ∧ LogVal stdSig (llistTy A) S m₂ v₂ := by
  rw [logVal_recApp_iff]
  constructor
  · rintro ⟨d, hdef, _, hbody⟩
    simp only [stdSig, Option.some.injEq] at hdef
    subst hdef
    simp only [llistDef, PosTy.subst_sum, PosTy.subst_unit, PosTy.subst_fuse,
      PosTy.subst_tvar, PosTy.subst_recApp, PosTy.substBranches_cons, PosTy.substBranches_nil,
      PosTy.substList_cons, PosTy.substList_nil, List.getD, List.getElem?_cons_zero,
      Option.getD_some, logVal_sum_iff] at hbody
    rcases hbody with ⟨l, u, A_l, rfl, hlook, hu⟩
    by_cases hnil : l = "nil"
    · subst hnil
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hlook
      subst hlook
      rw [logVal_unit_iff] at hu
      rcases hu with ⟨rfl, huval⟩
      left
      exact ⟨rfl, congrArg (ClosedVal.inj "nil") (ClosedVal.ext huval)⟩
    · by_cases hcons : l = "cons"
      · subst hcons
        have hne : ("cons" == "nil") = false := by decide
        simp only [List.lookup, hne, beq_self_eq_true, Option.some.injEq] at hlook
        subst hlook
        rw [logVal_fuse_iff] at hu
        rcases hu with ⟨m₁, m₂, hm, v₁, v₂, rfl, hv₁, hv₂⟩
        right
        exact ⟨m₁, m₂, hm, v₁, v₂, rfl, hv₁, hv₂⟩
      · have hne1 : (l == "nil") = false := beq_false_of_ne hnil
        have hne2 : (l == "cons") = false := beq_false_of_ne hcons
        simp [List.lookup, hne1, hne2] at hlook
  · intro h
    refine ⟨llistDef, rfl, rfl, ?_⟩
    simp only [llistDef, PosTy.subst_sum, PosTy.subst_unit, PosTy.subst_fuse,
      PosTy.subst_tvar, PosTy.subst_recApp, PosTy.substBranches_cons, PosTy.substBranches_nil,
      PosTy.substList_cons, PosTy.substList_nil, List.getD, List.getElem?_cons_zero,
      Option.getD_some, logVal_sum_iff]
    rcases h with ⟨rfl, rfl⟩ | ⟨m₁, m₂, hm, v₁, v₂, rfl, hv₁, hv₂⟩
    · refine ⟨"nil", ClosedVal.unit, .unit, rfl, rfl, ?_⟩
      rw [logVal_unit_iff]; exact ⟨rfl, rfl⟩
    · refine ⟨"cons", ClosedVal.pair v₁ v₂, .fuse A (llistTy A), rfl, rfl, ?_⟩
      rw [logVal_fuse_iff]; exact ⟨m₁, m₂, hm, v₁, v₂, rfl, hv₁, hv₂⟩

/-- **Ordered Lists Lemma (Part 2, `lm:ordlist`, Section 7 of `arXiv:2503.03153`,
main.tex:964–981)**: one-step unfolding of `m ⊩^S v ∈ [rlist A]`. -/
public theorem logVal_rlist_iff {M : Type*} [Monoid M]
    (A : Ty) (S : TyEnv M) (m : M) (v : ClosedVal) :
    LogVal stdSig (rlistTy A) S m v ↔
      (m = 1 ∧ v = ClosedVal.inj "nil" ClosedVal.unit) ∨
      ∃ m₁ m₂ : M, m = m₂ * m₁ ∧ ∃ v₁ v₂ : ClosedVal,
        v = ClosedVal.inj "cons" (ClosedVal.pair v₁ v₂) ∧
        LogVal stdSig A S m₁ v₁ ∧ LogVal stdSig (rlistTy A) S m₂ v₂ := by
  rw [logVal_recApp_iff]
  constructor
  · rintro ⟨d, hdef, _, hbody⟩
    simp only [stdSig, Option.some.injEq] at hdef
    subst hdef
    simp only [rlistDef, PosTy.subst_sum, PosTy.subst_unit, PosTy.subst_twist,
      PosTy.subst_tvar, PosTy.subst_recApp, PosTy.substBranches_cons, PosTy.substBranches_nil,
      PosTy.substList_cons, PosTy.substList_nil, List.getD, List.getElem?_cons_zero,
      Option.getD_some, logVal_sum_iff] at hbody
    rcases hbody with ⟨l, u, A_l, rfl, hlook, hu⟩
    by_cases hnil : l = "nil"
    · subst hnil
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hlook
      subst hlook
      rw [logVal_unit_iff] at hu
      rcases hu with ⟨rfl, huval⟩
      left
      exact ⟨rfl, congrArg (ClosedVal.inj "nil") (ClosedVal.ext huval)⟩
    · by_cases hcons : l = "cons"
      · subst hcons
        have hne : ("cons" == "nil") = false := by decide
        simp only [List.lookup, hne, beq_self_eq_true, Option.some.injEq] at hlook
        subst hlook
        rw [logVal_twist_iff] at hu
        rcases hu with ⟨m₁, m₂, hm, v₁, v₂, rfl, hv₁, hv₂⟩
        right
        exact ⟨m₁, m₂, hm, v₁, v₂, rfl, hv₁, hv₂⟩
      · have hne1 : (l == "nil") = false := beq_false_of_ne hnil
        have hne2 : (l == "cons") = false := beq_false_of_ne hcons
        simp [List.lookup, hne1, hne2] at hlook
  · intro h
    refine ⟨rlistDef, rfl, rfl, ?_⟩
    simp only [rlistDef, PosTy.subst_sum, PosTy.subst_unit, PosTy.subst_twist,
      PosTy.subst_tvar, PosTy.subst_recApp, PosTy.substBranches_cons, PosTy.substBranches_nil,
      PosTy.substList_cons, PosTy.substList_nil, List.getD, List.getElem?_cons_zero,
      Option.getD_some, logVal_sum_iff]
    rcases h with ⟨rfl, rfl⟩ | ⟨m₁, m₂, hm, v₁, v₂, rfl, hv₁, hv₂⟩
    · refine ⟨"nil", ClosedVal.unit, .unit, rfl, rfl, ?_⟩
      rw [logVal_unit_iff]; exact ⟨rfl, rfl⟩
    · refine ⟨"cons", ClosedVal.pair v₁ v₂, .twist A (rlistTy A), rfl, rfl, ?_⟩
      rw [logVal_twist_iff]; exact ⟨m₁, m₂, hm, v₁, v₂, rfl, hv₁, hv₂⟩

/-- Multi-element characterization of `llist` (Section 7, main.tex:991–994):
`m ⊩^S v ∈ [llist A]` iff `v = [v₁, ..., vₙ]` and `m = m₁ * ... * mₙ` with `mᵢ ⊩^S vᵢ ∈ [A]`. -/
public theorem logVal_llist_list_iff {M : Type*} [Monoid M]
    (A : Ty) (S : TyEnv M) (m : M) (v : ClosedVal) :
    LogVal stdSig (llistTy A) S m v ↔
      ∃ pairs : List (M × ClosedVal),
        m = (pairs.map Prod.fst).prod ∧
        v = valList (pairs.map Prod.snd) ∧
        ∀ p ∈ pairs, LogVal stdSig A S p.1 p.2 := by
  constructor
  · suffices ∀ (n : ℕ) (v : ClosedVal) (m : M), v.size ≤ n →
        LogVal stdSig (llistTy A) S m v →
        ∃ pairs : List (M × ClosedVal),
          m = (pairs.map Prod.fst).prod ∧
          v = valList (pairs.map Prod.snd) ∧
          ∀ p ∈ pairs, LogVal stdSig A S p.1 p.2 from
      fun h ↦ this v.size v m (Nat.le_refl _) h
    intro n
    induction n with
    | zero =>
        intro v _ hv
        have hpos : 0 < v.size := by
          rcases v with ⟨val, _⟩
          cases val <;> simp <;> omega
        omega
    | succ n ih =>
        intro v m hle hv
        rw [logVal_llist_iff] at hv
        rcases hv with ⟨rfl, rfl⟩ | ⟨m₁, m₂, rfl, v₁, v₂, rfl, hv₁, hv₂⟩
        · exact ⟨[], rfl, rfl, by intro p hp; cases hp⟩
        · have hv₂_le : v₂.size ≤ n := by
            simp only [ClosedVal.size_inj, ClosedVal.size_pair] at hle; omega
          rcases ih v₂ m₂ hv₂_le hv₂ with ⟨pairs, hm₂, hv₂_eq, hpairs⟩
          refine ⟨(m₁, v₁) :: pairs, by simp [hm₂], by simp [valList, hv₂_eq], ?_⟩
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hmem
          · exact hv₁
          · exact hpairs p hmem
  · rintro ⟨pairs, rfl, rfl, hpairs⟩
    induction pairs with
    | nil =>
        rw [logVal_llist_iff]
        exact Or.inl ⟨rfl, rfl⟩
    | cons p ps ih =>
        rw [logVal_llist_iff]
        right
        refine ⟨p.1, (ps.map Prod.fst).prod, rfl, p.2, valList (ps.map Prod.snd), rfl,
          hpairs p (List.mem_cons_self), ih (fun q hq ↦ hpairs q (List.mem_cons_of_mem _ hq))⟩

/-- Multi-element characterization of `rlist` (Section 7, main.tex:996–999):
`m ⊩^S v ∈ [rlist A]` iff `v = [v₁, ..., vₙ]` and `m = mₙ * ... * m₁` with `mᵢ ⊩^S vᵢ ∈ [A]`. -/
public theorem logVal_rlist_list_iff {M : Type*} [Monoid M]
    (A : Ty) (S : TyEnv M) (m : M) (v : ClosedVal) :
    LogVal stdSig (rlistTy A) S m v ↔
      ∃ pairs : List (M × ClosedVal),
        m = (pairs.map Prod.fst).reverse.prod ∧
        v = valList (pairs.map Prod.snd) ∧
        ∀ p ∈ pairs, LogVal stdSig A S p.1 p.2 := by
  constructor
  · suffices ∀ (n : ℕ) (v : ClosedVal) (m : M), v.size ≤ n →
        LogVal stdSig (rlistTy A) S m v →
        ∃ pairs : List (M × ClosedVal),
          m = (pairs.map Prod.fst).reverse.prod ∧
          v = valList (pairs.map Prod.snd) ∧
          ∀ p ∈ pairs, LogVal stdSig A S p.1 p.2 from
      fun h ↦ this v.size v m (Nat.le_refl _) h
    intro n
    induction n with
    | zero =>
        intro v _ hv
        have hpos : 0 < v.size := by
          rcases v with ⟨val, _⟩
          cases val <;> simp <;> omega
        omega
    | succ n ih =>
        intro v m hle hv
        rw [logVal_rlist_iff] at hv
        rcases hv with ⟨rfl, rfl⟩ | ⟨m₁, m₂, rfl, v₁, v₂, rfl, hv₁, hv₂⟩
        · exact ⟨[], rfl, rfl, by intro p hp; cases hp⟩
        · have hv₂_le : v₂.size ≤ n := by
            simp only [ClosedVal.size_inj, ClosedVal.size_pair] at hle; omega
          rcases ih v₂ m₂ hv₂_le hv₂ with ⟨pairs, hm₂, hv₂_eq, hpairs⟩
          refine ⟨(m₁, v₁) :: pairs, by simp [hm₂, List.reverse_cons, List.prod_append],
            by simp [valList, hv₂_eq], ?_⟩
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hmem
          · exact hv₁
          · exact hpairs p hmem
  · rintro ⟨pairs, rfl, rfl, hpairs⟩
    induction pairs with
    | nil =>
        rw [logVal_rlist_iff]
        exact Or.inl ⟨rfl, rfl⟩
    | cons p ps ih =>
        rw [logVal_rlist_iff]
        right
        refine ⟨p.1, (ps.map Prod.fst).reverse.prod,
          by simp [List.reverse_cons, List.prod_append],
          p.2, valList (ps.map Prod.snd), rfl,
          hpairs p (List.mem_cons_self), ih (fun q hq ↦ hpairs q (List.mem_cons_of_mem _ hq))⟩

/-- Tautological relation in the free monoid `FreeMonoid ClosedVal`: `m R v ↔ m = FreeMonoid.of v`.
-/
private def freeIdRel : SemRel (FreeMonoid ClosedVal) :=
  fun m v ↦ m = FreeMonoid.of v

private theorem prod_map_freeMonoid_of (vs : List ClosedVal) :
    (vs.map FreeMonoid.of).prod = FreeMonoid.ofList vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [FreeMonoid.ofList_cons, ih]

private theorem logVal_llist_freeId_iff (m : FreeMonoid ClosedVal) (v : ClosedVal) :
    LogVal stdSig (llistTy (.tvar 0))
      (tyEnvCons freeIdRel (emptyTyEnv (FreeMonoid ClosedVal))) m v ↔
      ∃ vs : List ClosedVal, v = valList vs ∧ m = FreeMonoid.ofList vs := by
  rw [logVal_llist_list_iff]
  constructor
  · rintro ⟨pairs, rfl, rfl, hpairs⟩
    refine ⟨pairs.map Prod.snd, rfl, ?_⟩
    have hfst : pairs.map Prod.fst = (pairs.map Prod.snd).map FreeMonoid.of := by
      induction pairs with
      | nil => rfl
      | cons p ps ih =>
          have hp : p.1 = FreeMonoid.of p.2 := by
            simpa [logVal_tvar_iff, freeIdRel] using hpairs p (List.mem_cons_self)
          simp [hp, ih (fun q hq ↦ hpairs q (List.mem_cons_of_mem _ hq))]
    rw [hfst, prod_map_freeMonoid_of]
  · rintro ⟨vs, rfl, rfl⟩
    refine ⟨vs.map fun x ↦ (FreeMonoid.of x, x), ?_, ?_, ?_⟩
    · simp [Function.comp_def, prod_map_freeMonoid_of]
    · simp [Function.comp_def]
    · intro p hp
      rcases List.mem_map.mp hp with ⟨x, _, rfl⟩
      simp [logVal_tvar_iff, freeIdRel]

private theorem logVal_rlist_freeId_iff (m : FreeMonoid ClosedVal) (v : ClosedVal) :
    LogVal stdSig (rlistTy (.tvar 0))
      (tyEnvCons freeIdRel (emptyTyEnv (FreeMonoid ClosedVal))) m v ↔
      ∃ vs : List ClosedVal, v = valList vs ∧ m = FreeMonoid.ofList vs.reverse := by
  rw [logVal_rlist_list_iff]
  constructor
  · rintro ⟨pairs, rfl, rfl, hpairs⟩
    refine ⟨pairs.map Prod.snd, rfl, ?_⟩
    have hfst : pairs.map Prod.fst = (pairs.map Prod.snd).map FreeMonoid.of := by
      induction pairs with
      | nil => rfl
      | cons p ps ih =>
          have hp : p.1 = FreeMonoid.of p.2 := by
            simpa [logVal_tvar_iff, freeIdRel] using hpairs p (List.mem_cons_self)
          simp [hp, ih (fun q hq ↦ hpairs q (List.mem_cons_of_mem _ hq))]
    rw [hfst, ← List.map_reverse, prod_map_freeMonoid_of]
  · rintro ⟨vs, rfl, rfl⟩
    refine ⟨vs.map fun x ↦ (FreeMonoid.of x, x), ?_, ?_, ?_⟩
    · simp [Function.comp_def, ← List.map_reverse, prod_map_freeMonoid_of]
    · simp [Function.comp_def]
    · intro p hp
      rcases List.mem_map.mp hp with ⟨x, _, rfl⟩
      simp [logVal_tvar_iff, freeIdRel]

/-- **Ordered List Identity Theorem (`ex:listid`, Section 7 of `arXiv:2503.03153`,
main.tex:1007–1011)**: every closed term of type `∀ α. llist α ↠ llist α` is extensionally equal
to the identity function on lists. -/
public theorem llist_to_llist_eq_id {f : Expr}
    (hder : HasType .ordered stdSig 0 [] [] f
      (.all (.rarrow (llistTy (.tvar 0)) (llistTy (.tvar 0)))))
    (vs : List ClosedVal) :
    Eval (.app f (valList vs).toExpr) (valList vs).val := by
  rcases fundamental_ordered_closed (M := FreeMonoid ClosedVal) hder with ⟨fv, hev_f, hfv⟩
  rw [logVal_all_iff] at hfv
  have hf := hfv freeIdRel
  rw [logVal_rarrow_iff] at hf
  have hin : LogVal stdSig (llistTy (.tvar 0))
      (tyEnvCons freeIdRel (emptyTyEnv (FreeMonoid ClosedVal)))
      (FreeMonoid.ofList vs) (valList vs) :=
    (logVal_llist_freeId_iff _ _).mpr ⟨vs, rfl, rfl⟩
  rcases hf (FreeMonoid.ofList vs) (valList vs) hin with ⟨w, hev_w, hw⟩
  rw [one_mul, logVal_llist_freeId_iff] at hw
  rcases hw with ⟨ws, rfl, hword⟩
  have hvs : vs = ws := by
    have := congrArg FreeMonoid.toList hword
    simpa [FreeMonoid.toList_ofList] using this
  subst hvs
  exact Eval.app_of_left hev_f hev_w

/-- **Ordered `rlist` Identity Theorem (Section 7 of `arXiv:2503.03153`, main.tex:1041–1042)**:
every closed term of type `∀ α. rlist α ↠ rlist α` is extensionally equal to the identity on lists.
-/
public theorem rlist_to_rlist_eq_id {f : Expr}
    (hder : HasType .ordered stdSig 0 [] [] f
      (.all (.rarrow (rlistTy (.tvar 0)) (rlistTy (.tvar 0)))))
    (vs : List ClosedVal) :
    Eval (.app f (valList vs).toExpr) (valList vs).val := by
  rcases fundamental_ordered_closed (M := FreeMonoid ClosedVal) hder with ⟨fv, hev_f, hfv⟩
  rw [logVal_all_iff] at hfv
  have hf := hfv freeIdRel
  rw [logVal_rarrow_iff] at hf
  have hin : LogVal stdSig (rlistTy (.tvar 0))
      (tyEnvCons freeIdRel (emptyTyEnv (FreeMonoid ClosedVal)))
      (FreeMonoid.ofList vs.reverse) (valList vs) :=
    (logVal_rlist_freeId_iff _ _).mpr ⟨vs, rfl, rfl⟩
  rcases hf (FreeMonoid.ofList vs.reverse) (valList vs) hin with ⟨w, hev_w, hw⟩
  rw [one_mul, logVal_rlist_freeId_iff] at hw
  rcases hw with ⟨ws, rfl, hword⟩
  have hrev : vs.reverse = ws.reverse := by
    have := congrArg FreeMonoid.toList hword
    simpa [FreeMonoid.toList_ofList] using this
  have hvs : vs = ws := List.reverse_injective hrev
  subst hvs
  exact Eval.app_of_left hev_f hev_w

/-- **Ordered `rlist`-to-`llist` Reversal Theorem (Section 7 of `arXiv:2503.03153`,
main.tex:1043–1044)**: every closed term of type `∀ α. rlist α ↠ llist α` is extensionally equal
to list reversal. -/
public theorem rlist_to_llist_eq_reverse {f : Expr}
    (hder : HasType .ordered stdSig 0 [] [] f
      (.all (.rarrow (rlistTy (.tvar 0)) (llistTy (.tvar 0)))))
    (vs : List ClosedVal) :
    Eval (.app f (valList vs).toExpr) (valList vs.reverse).val := by
  rcases fundamental_ordered_closed (M := FreeMonoid ClosedVal) hder with ⟨fv, hev_f, hfv⟩
  rw [logVal_all_iff] at hfv
  have hf := hfv freeIdRel
  rw [logVal_rarrow_iff] at hf
  have hin : LogVal stdSig (rlistTy (.tvar 0))
      (tyEnvCons freeIdRel (emptyTyEnv (FreeMonoid ClosedVal)))
      (FreeMonoid.ofList vs.reverse) (valList vs) :=
    (logVal_rlist_freeId_iff _ _).mpr ⟨vs, rfl, rfl⟩
  rcases hf (FreeMonoid.ofList vs.reverse) (valList vs) hin with ⟨w, hev_w, hw⟩
  rw [one_mul, logVal_llist_freeId_iff] at hw
  rcases hw with ⟨ws, rfl, hword⟩
  have hws : ws = vs.reverse := by
    have := congrArg FreeMonoid.toList hword
    simpa [FreeMonoid.toList_ofList] using this.symm
  subst hws
  exact Eval.app_of_left hev_f hev_w

/-- **Ordered `llist`-to-`rlist` Reversal Theorem (Section 7 of `arXiv:2503.03153`,
main.tex:1045–1046)**: every closed term of type `∀ α. llist α ↠ rlist α` is extensionally equal
to list reversal. -/
public theorem llist_to_rlist_eq_reverse {f : Expr}
    (hder : HasType .ordered stdSig 0 [] [] f
      (.all (.rarrow (llistTy (.tvar 0)) (rlistTy (.tvar 0)))))
    (vs : List ClosedVal) :
    Eval (.app f (valList vs).toExpr) (valList vs.reverse).val := by
  rcases fundamental_ordered_closed (M := FreeMonoid ClosedVal) hder with ⟨fv, hev_f, hfv⟩
  rw [logVal_all_iff] at hfv
  have hf := hfv freeIdRel
  rw [logVal_rarrow_iff] at hf
  have hin : LogVal stdSig (llistTy (.tvar 0))
      (tyEnvCons freeIdRel (emptyTyEnv (FreeMonoid ClosedVal)))
      (FreeMonoid.ofList vs) (valList vs) :=
    (logVal_llist_freeId_iff _ _).mpr ⟨vs, rfl, rfl⟩
  rcases hf (FreeMonoid.ofList vs) (valList vs) hin with ⟨w, hev_w, hw⟩
  rw [one_mul, logVal_rlist_freeId_iff] at hw
  rcases hw with ⟨ws, rfl, hword⟩
  have hrev : vs = ws.reverse := by
    have := congrArg FreeMonoid.toList hword
    simpa [FreeMonoid.toList_ofList] using this
  have hws : ws = vs.reverse := by rw [hrev, List.reverse_reverse]
  subst hws
  exact Eval.app_of_left hev_f hev_w

/-- Combined 3-part **Ordered List Free Theorems (Section 7 of `arXiv:2503.03153`,
main.tex:1039–1048)**. -/
public theorem ordered_list_free_theorems :
    (∀ {f : Expr},
      HasType .ordered stdSig 0 [] [] f (.all (.rarrow (rlistTy (.tvar 0)) (rlistTy (.tvar 0)))) →
      ∀ vs : List ClosedVal, Eval (.app f (valList vs).toExpr) (valList vs).val) ∧
    (∀ {f : Expr},
      HasType .ordered stdSig 0 [] [] f (.all (.rarrow (rlistTy (.tvar 0)) (llistTy (.tvar 0)))) →
      ∀ vs : List ClosedVal, Eval (.app f (valList vs).toExpr) (valList vs.reverse).val) ∧
    (∀ {f : Expr},
      HasType .ordered stdSig 0 [] [] f (.all (.rarrow (llistTy (.tvar 0)) (rlistTy (.tvar 0)))) →
      ∀ vs : List ClosedVal, Eval (.app f (valList vs).toExpr) (valList vs.reverse).val) :=
  ⟨fun h ↦ rlist_to_rlist_eq_id h,
   fun h ↦ rlist_to_llist_eq_reverse h,
   fun h ↦ llist_to_rlist_eq_reverse h⟩

/-! ### Section 7: Uniqueness of Right Fold -/

/-- **Uniqueness of Fold (Section 7 of `arXiv:2503.03153`, main.tex:1063–1073)** for any closed
combining function `g` that terminates on pairs `(v, d)` with `v ∈ vs` and fold-reachable `d`. -/
public theorem ordered_fold_unique {f : Expr}
    (hder : HasType .ordered stdSig 0 [] [] f foldTy)
    (g b : ClosedVal) (vs : List ClosedVal)
    (hg_tot : ∀ v ∈ vs, ∀ d : ClosedVal,
      (∃ xs : List ClosedVal,
        (∀ x ∈ xs, x ∈ vs) ∧ Eval (foldrExpr g.toExpr b.toExpr (xs.map ClosedVal.toExpr)) d.val) →
      ∃ u : ClosedVal, Eval (.app g.toExpr (ClosedVal.pair v d).toExpr) u.val) :
    ∃ w : ClosedVal,
      Eval (.app (.app (.app f g.toExpr) b.toExpr) (valList vs).toExpr) w.val ∧
      Eval (foldrExpr g.toExpr b.toExpr (vs.map ClosedVal.toExpr)) w.val := by
  rcases fundamental_ordered_closed (M := FreeMonoid ClosedVal) hder with ⟨fv, hev_f, hfv⟩
  let R_A : SemRel (FreeMonoid ClosedVal) := fun m v ↦ v ∈ vs ∧ m = FreeMonoid.of v
  let R_B : SemRel (FreeMonoid ClosedVal) := fun m d ↦
    (∀ x ∈ m.toList, x ∈ vs) ∧
      Eval (foldrExpr g.toExpr b.toExpr (m.toList.map ClosedVal.toExpr)) d.val
  rw [foldTy, logVal_all_iff] at hfv
  have h1 := hfv R_A
  rw [logVal_all_iff] at h1
  have h2 := h1 R_B
  let S := tyEnvCons R_B (tyEnvCons R_A (emptyTyEnv (FreeMonoid ClosedVal)))
  have hg_log : LogVal stdSig (.rarrow (.fuse (.tvar 1) (.tvar 0)) (.tvar 0)) S 1 g := by
    rw [logVal_rarrow_iff]
    intro k p hp
    rw [one_mul]
    rw [logVal_fuse_iff] at hp
    rcases hp with ⟨m₁, m₂, rfl, v, d, rfl, hv, hd⟩
    rw [logVal_tvar_iff] at hv hd
    rcases hv with ⟨hv_mem, rfl⟩
    rcases hd with ⟨hm₂_mem, hd_ev⟩
    rcases hg_tot v hv_mem d ⟨m₂.toList, hm₂_mem, hd_ev⟩ with ⟨u, hevu⟩
    refine ⟨u, hevu, ?_⟩
    rw [logVal_tvar_iff]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [FreeMonoid.toList_of_mul] at hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hv_mem
      · exact hm₂_mem x hx'
    · rw [FreeMonoid.toList_of_mul, List.map_cons]
      exact eval_foldrExpr_cons.mpr ⟨d.val, hd_ev, hevu⟩
  have hb_log : LogVal stdSig (.tvar 0) S 1 b := by
    rw [logVal_tvar_iff]
    refine ⟨by simp [FreeMonoid.toList_one], ?_⟩
    rw [FreeMonoid.toList_one, List.map_nil]
    exact eval_foldrExpr_nil.mpr rfl
  have hvs_log : LogVal stdSig (llistTy (.tvar 1)) S (FreeMonoid.ofList vs) (valList vs) := by
    rw [logVal_llist_list_iff]
    refine ⟨vs.map fun x ↦ (FreeMonoid.of x, x), ?_, ?_, ?_⟩
    · simp [Function.comp_def, prod_map_freeMonoid_of]
    · simp [Function.comp_def]
    · intro p hp
      rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
      rw [logVal_tvar_iff]
      exact ⟨hx, rfl⟩
  rw [logVal_uarrow_iff] at h2
  rcases h2 g hg_log with ⟨f₁, hev_f₁, hf₁⟩
  rw [logVal_uarrow_iff] at hf₁
  rcases hf₁ b hb_log with ⟨f₂, hev_f₂, hf₂⟩
  rw [logVal_rarrow_iff] at hf₂
  rcases hf₂ (FreeMonoid.ofList vs) (valList vs) hvs_log with ⟨w, hev_w, hw⟩
  rw [one_mul, logVal_tvar_iff] at hw
  refine ⟨w, Eval.app_of_left (Eval.app_of_left (Eval.app_of_left hev_f hev_f₁) hev_f₂) hev_w, ?_⟩
  simpa [FreeMonoid.toList_ofList] using hw.2

/-- **Typed Uniqueness of Fold (Section 7 of `arXiv:2503.03153`, main.tex:1063–1073)**: for any
closed types `A, B` and well-typed `g : (A • B) ↠ B`, `b : B`, and list elements `vᵢ : A`, no
external totality hypothesis on `g` is needed — termination of `g` on well-typed pairs follows
automatically from the Fundamental Theorem. -/
public theorem ordered_fold_unique_of_typed {f g_e b_e : Expr} {A B : Ty}
    (hder : HasType .ordered stdSig 0 [] [] f foldTy)
    (hg : HasType .ordered stdSig 0 [] [] g_e (.rarrow (.fuse A B) B))
    (hb : HasType .ordered stdSig 0 [] [] b_e B)
    (vs : List ClosedVal)
    (hvs : ∀ v ∈ vs, HasType .ordered stdSig 0 [] [] v.toExpr A) :
    ∃ (gv bv w : ClosedVal),
      Eval g_e gv.val ∧ Eval b_e bv.val ∧
      Eval (.app (.app (.app f g_e) b_e) (valList vs).toExpr) w.val ∧
      Eval (foldrExpr gv.toExpr bv.toExpr (vs.map ClosedVal.toExpr)) w.val := by
  rcases fundamental_ordered_closed (M := Unit) hg with ⟨gv, hev_g, hgv⟩
  rcases fundamental_ordered_closed (M := Unit) hb with ⟨bv, hev_b, hbv⟩
  have hvs_u : ∀ v ∈ vs, LogVal stdSig A (emptyTyEnv Unit) () v := by
    intro v hv
    rcases fundamental_ordered_closed (M := Unit) (hvs v hv) with ⟨v', hev', hv'⟩
    have heq : v = v' := ClosedVal.ext (eval_val_iff.mp hev').symm
    exact heq ▸ hv'
  rcases fundamental_ordered_closed (M := FreeMonoid ClosedVal) hder with ⟨fv, hev_f, hfv⟩
  let R_A : SemRel (FreeMonoid ClosedVal) :=
    fun m v ↦ LogVal stdSig A (emptyTyEnv Unit) () v ∧ m = FreeMonoid.of v
  let R_B : SemRel (FreeMonoid ClosedVal) :=
    fun m d ↦ LogVal stdSig B (emptyTyEnv Unit) () d ∧
      Eval (foldrExpr gv.toExpr bv.toExpr (m.toList.map ClosedVal.toExpr)) d.val
  rw [foldTy, logVal_all_iff] at hfv
  have h1 := hfv R_A
  rw [logVal_all_iff] at h1
  have h2 := h1 R_B
  let S := tyEnvCons R_B (tyEnvCons R_A (emptyTyEnv (FreeMonoid ClosedVal)))
  have hgv_log : LogVal stdSig (.rarrow (.fuse (.tvar 1) (.tvar 0)) (.tvar 0)) S 1 gv := by
    rw [logVal_rarrow_iff]
    intro k p hp
    rw [one_mul]
    rw [logVal_fuse_iff] at hp
    rcases hp with ⟨m₁, m₂, rfl, v, d, rfl, hv, hd⟩
    rw [logVal_tvar_iff] at hv hd
    rcases hv with ⟨hv_u, rfl⟩
    rcases hd with ⟨hd_u, hd_ev⟩
    rw [logVal_rarrow_iff] at hgv
    have hp_u : LogVal stdSig (.fuse A B) (emptyTyEnv Unit) () (ClosedVal.pair v d) := by
      rw [logVal_fuse_iff]; exact ⟨(), (), rfl, v, d, rfl, hv_u, hd_u⟩
    rcases hgv () (ClosedVal.pair v d) hp_u with ⟨u, hevu, hu_u⟩
    refine ⟨u, hevu, ?_⟩
    rw [logVal_tvar_iff]
    refine ⟨hu_u, ?_⟩
    rw [FreeMonoid.toList_of_mul, List.map_cons]
    exact eval_foldrExpr_cons.mpr ⟨d.val, hd_ev, hevu⟩
  have hbv_log : LogVal stdSig (.tvar 0) S 1 bv := by
    rw [logVal_tvar_iff]
    refine ⟨hbv, ?_⟩
    rw [FreeMonoid.toList_one, List.map_nil]
    exact eval_foldrExpr_nil.mpr rfl
  have hvs_log : LogVal stdSig (llistTy (.tvar 1)) S (FreeMonoid.ofList vs) (valList vs) := by
    rw [logVal_llist_list_iff]
    refine ⟨vs.map fun x ↦ (FreeMonoid.of x, x), ?_, ?_, ?_⟩
    · simp [Function.comp_def, prod_map_freeMonoid_of]
    · simp [Function.comp_def]
    · intro p hp
      rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
      rw [logVal_tvar_iff]
      exact ⟨hvs_u x hx, rfl⟩
  rw [logVal_uarrow_iff] at h2
  rcases h2 gv hgv_log with ⟨f₁, hev_f₁, hf₁⟩
  rw [logVal_uarrow_iff] at hf₁
  rcases hf₁ bv hbv_log with ⟨f₂, hev_f₂, hf₂⟩
  rw [logVal_rarrow_iff] at hf₂
  rcases hf₂ (FreeMonoid.ofList vs) (valList vs) hvs_log with ⟨w, hev_w, hw⟩
  rw [one_mul, logVal_tvar_iff] at hw
  refine ⟨gv, bv, w, hev_g, hev_b, ?_, by simpa [FreeMonoid.toList_ofList] using hw.2⟩
  exact Eval.app_of_left
    (Eval.app_of_left (Eval.app_of_left hev_f (Eval.app_of_right hev_g hev_f₁))
      (Eval.app_of_right hev_b hev_f₂))
    hev_w

/-! ### Section 8: Binary Tree Unfolding Lemmas and Traversal Free Theorems -/

private theorem logVal_leafCons_iff {M : Type*} [Monoid M]
    (C : Ty) (S : TyEnv M) (m : M) (t : ClosedVal) :
    LogVal stdSig (.sum [("leaf", .unit), ("cons", C)]) S m t ↔
      (m = 1 ∧ t = ClosedVal.inj "leaf" ClosedVal.unit) ∨
      ∃ u : ClosedVal, t = ClosedVal.inj "cons" u ∧ LogVal stdSig C S m u := by
  rw [logVal_sum_iff]
  constructor
  · rintro ⟨l, u, A_l, rfl, hlook, hu⟩
    by_cases hleaf : l = "leaf"
    · subst hleaf
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hlook
      subst hlook
      rw [logVal_unit_iff] at hu
      rcases hu with ⟨rfl, huval⟩
      exact Or.inl ⟨rfl, congrArg (ClosedVal.inj "leaf") (ClosedVal.ext huval)⟩
    · by_cases hcons : l = "cons"
      · subst hcons
        have hne : ("cons" == "leaf") = false := by decide
        simp only [List.lookup, hne, beq_self_eq_true, Option.some.injEq] at hlook
        subst hlook
        exact Or.inr ⟨u, rfl, hu⟩
      · have hne1 : (l == "leaf") = false := beq_false_of_ne hleaf
        have hne2 : (l == "cons") = false := beq_false_of_ne hcons
        simp [List.lookup, hne1, hne2] at hlook
  · rintro (⟨rfl, rfl⟩ | ⟨u, rfl, hu⟩)
    · refine ⟨"leaf", ClosedVal.unit, .unit, rfl, rfl, ?_⟩
      rw [logVal_unit_iff]; exact ⟨rfl, rfl⟩
    · exact ⟨"cons", u, C, rfl, rfl, hu⟩

/-- One-step unfolding of `m ⊩^S t ∈ [lxrtree A]` (Section 8 of `arXiv:2503.03153`,
main.tex:1137–1143). -/
public theorem logVal_lxrtree_iff {M : Type*} [Monoid M]
    (A : Ty) (S : TyEnv M) (m : M) (t : ClosedVal) :
    LogVal stdSig (lxrtreeTy A) S m t ↔
      (m = 1 ∧ t = ClosedVal.inj "leaf" ClosedVal.unit) ∨
      ∃ m₁ k m₂ : M, m = (m₁ * k) * m₂ ∧ ∃ t₁ v t₂ : ClosedVal,
        t = ClosedVal.inj "cons" (ClosedVal.pair (ClosedVal.pair t₁ v) t₂) ∧
        LogVal stdSig (lxrtreeTy A) S m₁ t₁ ∧
        LogVal stdSig A S k v ∧
        LogVal stdSig (lxrtreeTy A) S m₂ t₂ := by
  have hbody_eq : lxrtreeDef.body.subst [A] =
      .sum [("leaf", .unit), ("cons", .fuse (.fuse (lxrtreeTy A) A) (lxrtreeTy A))] := rfl
  rw [logVal_recApp_iff]
  constructor
  · rintro ⟨d, hdef, _, hbody⟩
    simp only [stdSig, Option.some.injEq] at hdef
    subst hdef
    rw [hbody_eq, logVal_leafCons_iff] at hbody
    rcases hbody with hleaf | ⟨u, rfl, hu⟩
    · exact Or.inl hleaf
    · rw [logVal_fuse_iff] at hu
      rcases hu with ⟨ml, m₂, hm, vl, t₂, rfl, hvl, ht₂⟩
      rw [logVal_fuse_iff] at hvl
      rcases hvl with ⟨m₁, k, rfl, t₁, v, rfl, ht₁, hv⟩
      exact Or.inr ⟨m₁, k, m₂, hm, t₁, v, t₂, rfl, ht₁, hv, ht₂⟩
  · intro h
    refine ⟨lxrtreeDef, rfl, rfl, ?_⟩
    rw [hbody_eq, logVal_leafCons_iff]
    rcases h with hleaf | ⟨m₁, k, m₂, hm, t₁, v, t₂, rfl, ht₁, hv, ht₂⟩
    · exact Or.inl hleaf
    · refine Or.inr ⟨ClosedVal.pair (ClosedVal.pair t₁ v) t₂, rfl, ?_⟩
      rw [logVal_fuse_iff]
      exact ⟨m₁ * k, m₂, hm, ClosedVal.pair t₁ v, t₂, rfl,
        logVal_fuse_iff.mpr ⟨m₁, k, rfl, t₁, v, rfl, ht₁, hv⟩, ht₂⟩

/-- One-step unfolding of `m ⊩^S t ∈ [xlrtree A]`. -/
public theorem logVal_xlrtree_iff {M : Type*} [Monoid M]
    (A : Ty) (S : TyEnv M) (m : M) (t : ClosedVal) :
    LogVal stdSig (xlrtreeTy A) S m t ↔
      (m = 1 ∧ t = ClosedVal.inj "leaf" ClosedVal.unit) ∨
      ∃ m₁ k m₂ : M, m = (k * m₁) * m₂ ∧ ∃ t₁ v t₂ : ClosedVal,
        t = ClosedVal.inj "cons" (ClosedVal.pair (ClosedVal.pair t₁ v) t₂) ∧
        LogVal stdSig (xlrtreeTy A) S m₁ t₁ ∧
        LogVal stdSig A S k v ∧
        LogVal stdSig (xlrtreeTy A) S m₂ t₂ := by
  have hbody_eq : xlrtreeDef.body.subst [A] =
      .sum [("leaf", .unit), ("cons", .fuse (.twist (xlrtreeTy A) A) (xlrtreeTy A))] := rfl
  rw [logVal_recApp_iff]
  constructor
  · rintro ⟨d, hdef, _, hbody⟩
    simp only [stdSig, Option.some.injEq] at hdef
    subst hdef
    rw [hbody_eq, logVal_leafCons_iff] at hbody
    rcases hbody with hleaf | ⟨u, rfl, hu⟩
    · exact Or.inl hleaf
    · rw [logVal_fuse_iff] at hu
      rcases hu with ⟨ml, m₂, hm, vl, t₂, rfl, hvl, ht₂⟩
      rw [logVal_twist_iff] at hvl
      rcases hvl with ⟨m₁, k, rfl, t₁, v, rfl, ht₁, hv⟩
      exact Or.inr ⟨m₁, k, m₂, hm, t₁, v, t₂, rfl, ht₁, hv, ht₂⟩
  · intro h
    refine ⟨xlrtreeDef, rfl, rfl, ?_⟩
    rw [hbody_eq, logVal_leafCons_iff]
    rcases h with hleaf | ⟨m₁, k, m₂, hm, t₁, v, t₂, rfl, ht₁, hv, ht₂⟩
    · exact Or.inl hleaf
    · refine Or.inr ⟨ClosedVal.pair (ClosedVal.pair t₁ v) t₂, rfl, ?_⟩
      rw [logVal_fuse_iff]
      exact ⟨k * m₁, m₂, hm, ClosedVal.pair t₁ v, t₂, rfl,
        logVal_twist_iff.mpr ⟨m₁, k, rfl, t₁, v, rfl, ht₁, hv⟩, ht₂⟩

/-- One-step unfolding of `m ⊩^S t ∈ [lrxtree A]`. -/
public theorem logVal_lrxtree_iff {M : Type*} [Monoid M]
    (A : Ty) (S : TyEnv M) (m : M) (t : ClosedVal) :
    LogVal stdSig (lrxtreeTy A) S m t ↔
      (m = 1 ∧ t = ClosedVal.inj "leaf" ClosedVal.unit) ∨
      ∃ m₁ k m₂ : M, m = m₁ * (m₂ * k) ∧ ∃ t₁ v t₂ : ClosedVal,
        t = ClosedVal.inj "cons" (ClosedVal.pair t₁ (ClosedVal.pair v t₂)) ∧
        LogVal stdSig (lrxtreeTy A) S m₁ t₁ ∧
        LogVal stdSig A S k v ∧
        LogVal stdSig (lrxtreeTy A) S m₂ t₂ := by
  have hbody_eq : lrxtreeDef.body.subst [A] =
      .sum [("leaf", .unit), ("cons", .fuse (lrxtreeTy A) (.twist A (lrxtreeTy A)))] := rfl
  rw [logVal_recApp_iff]
  constructor
  · rintro ⟨d, hdef, _, hbody⟩
    simp only [stdSig, Option.some.injEq] at hdef
    subst hdef
    rw [hbody_eq, logVal_leafCons_iff] at hbody
    rcases hbody with hleaf | ⟨u, rfl, hu⟩
    · exact Or.inl hleaf
    · rw [logVal_fuse_iff] at hu
      rcases hu with ⟨m₁, mr, hm, t₁, vr, rfl, ht₁, hvr⟩
      rw [logVal_twist_iff] at hvr
      rcases hvr with ⟨k, m₂, rfl, v, t₂, rfl, hv, ht₂⟩
      exact Or.inr ⟨m₁, k, m₂, hm, t₁, v, t₂, rfl, ht₁, hv, ht₂⟩
  · intro h
    refine ⟨lrxtreeDef, rfl, rfl, ?_⟩
    rw [hbody_eq, logVal_leafCons_iff]
    rcases h with hleaf | ⟨m₁, k, m₂, hm, t₁, v, t₂, rfl, ht₁, hv, ht₂⟩
    · exact Or.inl hleaf
    · refine Or.inr ⟨ClosedVal.pair t₁ (ClosedVal.pair v t₂), rfl, ?_⟩
      rw [logVal_fuse_iff]
      exact ⟨m₁, m₂ * k, hm, t₁, ClosedVal.pair v t₂, rfl, ht₁,
        logVal_twist_iff.mpr ⟨k, m₂, rfl, v, t₂, rfl, hv, ht₂⟩⟩

private theorem logVal_lxrtree_val (t : BinTree ClosedVal) :
    LogVal stdSig (lxrtreeTy (.tvar 0))
      (tyEnvCons freeIdRel (emptyTyEnv (FreeMonoid ClosedVal)))
      (FreeMonoid.ofList (inorder t)) (valLxrTree t) := by
  induction t with
  | leaf =>
      rw [logVal_lxrtree_iff]
      exact Or.inl ⟨rfl, rfl⟩
  | node l x r ihl ihr =>
      rw [logVal_lxrtree_iff]
      refine Or.inr ⟨FreeMonoid.ofList (inorder l), FreeMonoid.of x,
        FreeMonoid.ofList (inorder r), ?_, valLxrTree l, x, valLxrTree r, rfl, ihl, ?_, ihr⟩
      · simp [inorder, FreeMonoid.ofList_append, mul_assoc]
      · simp [logVal_tvar_iff, freeIdRel]

private theorem logVal_xlrtree_val (t : BinTree ClosedVal) :
    LogVal stdSig (xlrtreeTy (.tvar 0))
      (tyEnvCons freeIdRel (emptyTyEnv (FreeMonoid ClosedVal)))
      (FreeMonoid.ofList (preorder t)) (valXlrTree t) := by
  induction t with
  | leaf =>
      rw [logVal_xlrtree_iff]
      exact Or.inl ⟨rfl, rfl⟩
  | node l x r ihl ihr =>
      rw [logVal_xlrtree_iff]
      refine Or.inr ⟨FreeMonoid.ofList (preorder l), FreeMonoid.of x,
        FreeMonoid.ofList (preorder r), ?_, valXlrTree l, x, valXlrTree r, rfl, ihl, ?_, ihr⟩
      · simp [preorder, FreeMonoid.ofList_append, mul_assoc]
      · simp [logVal_tvar_iff, freeIdRel]

private theorem logVal_lrxtree_val (t : BinTree ClosedVal) :
    LogVal stdSig (lrxtreeTy (.tvar 0))
      (tyEnvCons freeIdRel (emptyTyEnv (FreeMonoid ClosedVal)))
      (FreeMonoid.ofList (postorder t)) (valLrxTree t) := by
  induction t with
  | leaf =>
      rw [logVal_lrxtree_iff]
      exact Or.inl ⟨rfl, rfl⟩
  | node l x r ihl ihr =>
      rw [logVal_lrxtree_iff]
      refine Or.inr ⟨FreeMonoid.ofList (postorder l), FreeMonoid.of x,
        FreeMonoid.ofList (postorder r), ?_, valLrxTree l, x, valLrxTree r, rfl, ihl, ?_, ihr⟩
      · simp [postorder, FreeMonoid.ofList_append]
      · simp [logVal_tvar_iff, freeIdRel]

/-- **Inorder Tree Traversal Theorem (`thm:tree-traverse`, Part 1, Section 8 of `arXiv:2503.03153`,
main.tex:1123–1124)**: every closed term `f : ∀ α. lxrtree α ↠ llist α` outputs the inorder
traversal of its input tree. -/
public theorem lxrtree_to_llist_eq_inorder {f : Expr}
    (hder : HasType .ordered stdSig 0 [] [] f
      (.all (.rarrow (lxrtreeTy (.tvar 0)) (llistTy (.tvar 0)))))
    (t : BinTree ClosedVal) :
    Eval (.app f (valLxrTree t).toExpr) (valList (inorder t)).val := by
  rcases fundamental_ordered_closed (M := FreeMonoid ClosedVal) hder with ⟨fv, hev_f, hfv⟩
  rw [logVal_all_iff] at hfv
  have hf := hfv freeIdRel
  rw [logVal_rarrow_iff] at hf
  rcases hf (FreeMonoid.ofList (inorder t)) (valLxrTree t) (logVal_lxrtree_val t) with
    ⟨w, hev_w, hw⟩
  rw [one_mul, logVal_llist_freeId_iff] at hw
  rcases hw with ⟨ws, rfl, hword⟩
  have hws : ws = inorder t := by
    have := congrArg FreeMonoid.toList hword
    simpa [FreeMonoid.toList_ofList] using this.symm
  subst hws
  exact Eval.app_of_left hev_f hev_w

/-- **Preorder Tree Traversal Theorem (`thm:tree-traverse`, Part 2, Section 8 of `arXiv:2503.03153`,
main.tex:1125–1126)**: every closed term `f : ∀ α. xlrtree α ↠ llist α` outputs the preorder
traversal of its input tree. -/
public theorem xlrtree_to_llist_eq_preorder {f : Expr}
    (hder : HasType .ordered stdSig 0 [] [] f
      (.all (.rarrow (xlrtreeTy (.tvar 0)) (llistTy (.tvar 0)))))
    (t : BinTree ClosedVal) :
    Eval (.app f (valXlrTree t).toExpr) (valList (preorder t)).val := by
  rcases fundamental_ordered_closed (M := FreeMonoid ClosedVal) hder with ⟨fv, hev_f, hfv⟩
  rw [logVal_all_iff] at hfv
  have hf := hfv freeIdRel
  rw [logVal_rarrow_iff] at hf
  rcases hf (FreeMonoid.ofList (preorder t)) (valXlrTree t) (logVal_xlrtree_val t) with
    ⟨w, hev_w, hw⟩
  rw [one_mul, logVal_llist_freeId_iff] at hw
  rcases hw with ⟨ws, rfl, hword⟩
  have hws : ws = preorder t := by
    have := congrArg FreeMonoid.toList hword
    simpa [FreeMonoid.toList_ofList] using this.symm
  subst hws
  exact Eval.app_of_left hev_f hev_w

/-- **Postorder Tree Traversal Theorem (`thm:tree-traverse`, Part 3, Section 8 of
`arXiv:2503.03153`, main.tex:1127–1128)**: every closed term `f : ∀ α. lrxtree α ↠ llist α` outputs
the postorder traversal of its input tree. -/
public theorem lrxtree_to_llist_eq_postorder {f : Expr}
    (hder : HasType .ordered stdSig 0 [] [] f
      (.all (.rarrow (lrxtreeTy (.tvar 0)) (llistTy (.tvar 0)))))
    (t : BinTree ClosedVal) :
    Eval (.app f (valLrxTree t).toExpr) (valList (postorder t)).val := by
  rcases fundamental_ordered_closed (M := FreeMonoid ClosedVal) hder with ⟨fv, hev_f, hfv⟩
  rw [logVal_all_iff] at hfv
  have hf := hfv freeIdRel
  rw [logVal_rarrow_iff] at hf
  rcases hf (FreeMonoid.ofList (postorder t)) (valLrxTree t) (logVal_lrxtree_val t) with
    ⟨w, hev_w, hw⟩
  rw [one_mul, logVal_llist_freeId_iff] at hw
  rcases hw with ⟨ws, rfl, hword⟩
  have hws : ws = postorder t := by
    have := congrArg FreeMonoid.toList hword
    simpa [FreeMonoid.toList_ofList] using this.symm
  subst hws
  exact Eval.app_of_left hev_f hev_w

/-- Combined 3-part **Tree Traversal Free Theorems (`thm:tree-traverse`, Section 8 of
`arXiv:2503.03153`, main.tex:1120–1130)**. -/
public theorem tree_traverse_free_theorems :
    (∀ {f : Expr},
      HasType .ordered stdSig 0 [] [] f
        (.all (.rarrow (lxrtreeTy (.tvar 0)) (llistTy (.tvar 0)))) →
      ∀ t : BinTree ClosedVal, Eval (.app f (valLxrTree t).toExpr) (valList (inorder t)).val) ∧
    (∀ {f : Expr},
      HasType .ordered stdSig 0 [] [] f
        (.all (.rarrow (xlrtreeTy (.tvar 0)) (llistTy (.tvar 0)))) →
      ∀ t : BinTree ClosedVal, Eval (.app f (valXlrTree t).toExpr) (valList (preorder t)).val) ∧
    (∀ {f : Expr},
      HasType .ordered stdSig 0 [] [] f
        (.all (.rarrow (lrxtreeTy (.tvar 0)) (llistTy (.tvar 0)))) →
      ∀ t : BinTree ClosedVal, Eval (.app f (valLrxTree t).toExpr) (valList (postorder t)).val) :=
  ⟨fun h ↦ lxrtree_to_llist_eq_inorder h,
   fun h ↦ xlrtree_to_llist_eq_preorder h,
   fun h ↦ lrxtree_to_llist_eq_postorder h⟩

/-! ### Section 9: Linear List Permutation Theorems -/

private def multisetIdRel : SemRel (Multiplicative (Multiset ClosedVal)) :=
  fun m v ↦ m = Multiplicative.ofAdd ({v} : Multiset ClosedVal)

private theorem prod_map_multiset_singleton (vs : List ClosedVal) :
    (vs.map fun x ↦ Multiplicative.ofAdd ({x} : Multiset ClosedVal)).prod =
      Multiplicative.ofAdd (vs : Multiset ClosedVal) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      simp only [List.map_cons, List.prod_cons, ih, ← ofAdd_add, Multiset.singleton_add]
      rfl

private theorem logVal_llist_multiset_iff (m : Multiplicative (Multiset ClosedVal))
    (v : ClosedVal) :
    LogVal stdSig (llistTy (.tvar 0))
      (tyEnvCons multisetIdRel (emptyTyEnv (Multiplicative (Multiset ClosedVal)))) m v ↔
      ∃ ws : List ClosedVal, v = valList ws ∧
        m = Multiplicative.ofAdd (ws : Multiset ClosedVal) := by
  rw [logVal_llist_list_iff]
  constructor
  · rintro ⟨pairs, rfl, rfl, hpairs⟩
    refine ⟨pairs.map Prod.snd, rfl, ?_⟩
    have hfst : pairs.map Prod.fst =
        (pairs.map Prod.snd).map (fun x ↦ Multiplicative.ofAdd ({x} : Multiset ClosedVal)) := by
      induction pairs with
      | nil => rfl
      | cons p ps ih =>
          have hp : p.1 = Multiplicative.ofAdd ({p.2} : Multiset ClosedVal) := by
            simpa [logVal_tvar_iff, multisetIdRel] using
              hpairs p (List.mem_cons_self)
          simp [hp, ih (fun q hq ↦ hpairs q (List.mem_cons_of_mem _ hq))]
    rw [hfst, prod_map_multiset_singleton]
  · rintro ⟨ws, rfl, rfl⟩
    refine ⟨ws.map fun x ↦ (Multiplicative.ofAdd ({x} : Multiset ClosedVal), x), ?_, ?_, ?_⟩
    · simp [Function.comp_def, prod_map_multiset_singleton]
    · simp [Function.comp_def]
    · intro p hp
      rcases List.mem_map.mp hp with ⟨x, _, rfl⟩
      simp [logVal_tvar_iff, multisetIdRel]

/-- **Linear List Permutation Theorem (Section 9 of `arXiv:2503.03153`, main.tex:1278–1282)**:
for every closed linear term `e : ∀ α. list α ⊸ list α` and every list `vs`, `e [vs]` evaluates to
a permutation of `vs`. -/
public theorem linear_list_eq_perm {e : Expr}
    (hder : HasType .linear stdSig 0 [] [] e
      (.all (.rarrow (llistTy (.tvar 0)) (llistTy (.tvar 0)))))
    (vs : List ClosedVal) :
    ∃ ws : List ClosedVal,
      Eval (.app e (valList vs).toExpr) (valList ws).val ∧ ws.Perm vs := by
  rcases fundamental_linear_closed (M := Multiplicative (Multiset ClosedVal)) hder with
    ⟨fe, hev_e, hfe⟩
  rw [logVal_all_iff] at hfe
  have hf := hfe multisetIdRel
  rw [logVal_rarrow_iff] at hf
  have hin : LogVal stdSig (llistTy (.tvar 0))
      (tyEnvCons multisetIdRel (emptyTyEnv (Multiplicative (Multiset ClosedVal))))
      (Multiplicative.ofAdd (vs : Multiset ClosedVal)) (valList vs) :=
    (logVal_llist_multiset_iff _ _).mpr ⟨vs, rfl, rfl⟩
  rcases hf (Multiplicative.ofAdd (vs : Multiset ClosedVal)) (valList vs) hin with ⟨w, hev_w, hw⟩
  rw [one_mul, logVal_llist_multiset_iff] at hw
  rcases hw with ⟨ws, rfl, hms⟩
  have hcoe : (vs : Multiset ClosedVal) = (ws : Multiset ClosedVal) :=
    Multiplicative.ofAdd.injective hms
  exact ⟨ws, Eval.app_of_left hev_e hev_w, (Multiset.coe_eq_coe.mp hcoe).symm⟩

/-- Countably infinite family of pairwise distinct closed values used as uniform probes for linear
list permutations. -/
private def canonVal : ℕ → ClosedVal
  | 0 => ClosedVal.unit
  | n + 1 => ClosedVal.inj "s" (canonVal n)

private theorem canonVal_injective : Function.Injective canonVal := by
  intro m n h
  induction m generalizing n with
  | zero =>
      cases n with
      | zero => rfl
      | succ k =>
          have hv := congrArg ClosedVal.val h
          simp [canonVal] at hv
  | succ m ih =>
      cases n with
      | zero =>
          have hv := congrArg ClosedVal.val h
          simp [canonVal] at hv
      | succ k =>
          have hv := congrArg ClosedVal.val h
          simp only [canonVal, ClosedVal.val_inj, Val.inj.injEq, true_and] at hv
          exact congrArg Nat.succ (ih (ClosedVal.ext hv))

private theorem binLogVal_llist_iff {M : Type*} [Monoid M]
    (A : Ty) (S : BinTyEnv M) (m : M) (v₁ v₂ : ClosedVal) :
    BinLogVal stdSig (llistTy A) S m v₁ v₂ ↔
      (m = 1 ∧ v₁ = ClosedVal.inj "nil" ClosedVal.unit ∧ v₂ = ClosedVal.inj "nil" ClosedVal.unit) ∨
      ∃ m₁ m₂ : M, m = m₁ * m₂ ∧ ∃ a₁ b₁ a₂ b₂ : ClosedVal,
        v₁ = ClosedVal.inj "cons" (ClosedVal.pair a₁ b₁) ∧
        v₂ = ClosedVal.inj "cons" (ClosedVal.pair a₂ b₂) ∧
        BinLogVal stdSig A S m₁ a₁ a₂ ∧ BinLogVal stdSig (llistTy A) S m₂ b₁ b₂ := by
  rw [binLogVal_recApp_iff]
  constructor
  · rintro ⟨d, hdef, _, hbody⟩
    simp only [stdSig, Option.some.injEq] at hdef
    subst hdef
    simp only [llistDef, PosTy.subst_sum, PosTy.subst_unit, PosTy.subst_fuse,
      PosTy.subst_tvar, PosTy.subst_recApp, PosTy.substBranches_cons, PosTy.substBranches_nil,
      PosTy.substList_cons, PosTy.substList_nil, List.getD, List.getElem?_cons_zero,
      Option.getD_some, binLogVal_sum_iff] at hbody
    rcases hbody with ⟨l, u₁, u₂, A_l, rfl, rfl, hlook, hu⟩
    by_cases hnil : l = "nil"
    · subst hnil
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hlook
      subst hlook
      rw [binLogVal_unit_iff] at hu
      rcases hu with ⟨rfl, hu₁, hu₂⟩
      exact Or.inl ⟨rfl, congrArg (ClosedVal.inj "nil") (ClosedVal.ext hu₁),
        congrArg (ClosedVal.inj "nil") (ClosedVal.ext hu₂)⟩
    · by_cases hcons : l = "cons"
      · subst hcons
        have hne : ("cons" == "nil") = false := by decide
        simp only [List.lookup, hne, beq_self_eq_true, Option.some.injEq] at hlook
        subst hlook
        rw [binLogVal_fuse_iff] at hu
        rcases hu with ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩
        exact Or.inr ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩
      · have hne1 : (l == "nil") = false := beq_false_of_ne hnil
        have hne2 : (l == "cons") = false := beq_false_of_ne hcons
        simp [List.lookup, hne1, hne2] at hlook
  · intro h
    refine ⟨llistDef, rfl, rfl, ?_⟩
    simp only [llistDef, PosTy.subst_sum, PosTy.subst_unit, PosTy.subst_fuse,
      PosTy.subst_tvar, PosTy.subst_recApp, PosTy.substBranches_cons, PosTy.substBranches_nil,
      PosTy.substList_cons, PosTy.substList_nil, List.getD, List.getElem?_cons_zero,
      Option.getD_some, binLogVal_sum_iff]
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩
    · refine ⟨"nil", ClosedVal.unit, ClosedVal.unit, .unit, rfl, rfl, rfl, ?_⟩
      rw [binLogVal_unit_iff]; exact ⟨rfl, rfl, rfl⟩
    · refine ⟨"cons", ClosedVal.pair a₁ b₁, ClosedVal.pair a₂ b₂, .fuse A (llistTy A),
        rfl, rfl, rfl, ?_⟩
      rw [binLogVal_fuse_iff]; exact ⟨m₁, m₂, hm, a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩

private theorem binLogVal_llist_of_list {M : Type*} [Monoid M]
    (R : BinRel M) (xs : List (M × ClosedVal × ClosedVal))
    (hxs : ∀ p ∈ xs, R p.1 p.2.1 p.2.2) :
    BinLogVal stdSig (llistTy (.tvar 0)) (binTyEnvCons R (emptyBinTyEnv M))
      (xs.map Prod.fst).prod
      (valList (xs.map fun p ↦ p.2.1)) (valList (xs.map fun p ↦ p.2.2)) := by
  induction xs with
  | nil =>
      rw [binLogVal_llist_iff]
      exact Or.inl ⟨rfl, rfl, rfl⟩
  | cons p ps ih =>
      rw [binLogVal_llist_iff]
      right
      refine ⟨p.1, (ps.map Prod.fst).prod, rfl,
        p.2.1, valList (ps.map fun q ↦ q.2.1), p.2.2, valList (ps.map fun q ↦ q.2.2), rfl, rfl,
        ?_, ih (fun q hq ↦ hxs q (List.mem_cons_of_mem _ hq))⟩
      rw [binLogVal_tvar_iff]
      exact hxs p (List.mem_cons_self)

private theorem binLogVal_llist_dest {n : ℕ} (probe v : Fin n → ClosedVal) :
    ∀ (sz : ℕ) (u₁ u₂ : ClosedVal) (m : Multiplicative (Multiset (Fin n))),
      u₁.size ≤ sz →
      BinLogVal stdSig (llistTy (.tvar 0))
        (binTyEnvCons
          (fun k x y ↦ ∃ i : Fin n, k = Multiplicative.ofAdd ({i} : Multiset (Fin n)) ∧
            x = probe i ∧ y = v i)
          (emptyBinTyEnv (Multiplicative (Multiset (Fin n))))) m u₁ u₂ →
      ∃ is : List (Fin n), u₁ = valList (is.map probe) ∧ u₂ = valList (is.map v) := by
  intro sz
  induction sz with
  | zero =>
      intro u₁ _ _ hle
      have hpos : 0 < u₁.size := by
        rcases u₁ with ⟨val, _⟩
        cases val <;> simp <;> omega
      omega
  | succ sz ih =>
      intro u₁ u₂ m hle hlog
      rw [binLogVal_llist_iff] at hlog
      rcases hlog with ⟨_, rfl, rfl⟩ | ⟨m₁, m₂, _, a₁, b₁, a₂, b₂, rfl, rfl, ha, hb⟩
      · exact ⟨[], rfl, rfl⟩
      · rw [binLogVal_tvar_iff] at ha
        rcases ha with ⟨i, _, rfl, rfl⟩
        have hb_le : b₁.size ≤ sz := by
          simp only [ClosedVal.size_inj, ClosedVal.size_pair] at hle; omega
        rcases ih b₁ b₂ m₂ hb_le hb with ⟨is, rfl, rfl⟩
        exact ⟨i :: is, rfl, rfl⟩

/-- **Strong Uniform Linear List Permutation Theorem (Section 9 of `arXiv:2503.03153`,
main.tex:1278–1282)**: for every closed linear term `e : ∀ α. list α ⊸ list α` and every list
length `n`, there exists a single fixed permutation `π : Equiv.Perm (Fin n)` such that for all
`v : Fin n → ClosedVal`, `e [v₀, ..., vₙ₋₁]` evaluates to `[v(π 0), ..., v(π (n-1))]`. -/
public theorem linear_list_uniform_perm {e : Expr}
    (hder : HasType .linear stdSig 0 [] [] e
      (.all (.rarrow (llistTy (.tvar 0)) (llistTy (.tvar 0)))))
    (n : ℕ) :
    ∃ π : Equiv.Perm (Fin n), ∀ v : Fin n → ClosedVal,
      Eval (.app e (valList (List.ofFn v)).toExpr)
        (valList (List.ofFn (v ∘ π))).val := by
  let probe : Fin n → ClosedVal := fun i ↦ canonVal i.1
  have hprobe_inj : Function.Injective probe := by
    intro i j hij
    exact Fin.ext (canonVal_injective hij)
  -- Step 1: evaluate on the canonical distinct-element probe list
  rcases linear_list_eq_perm hder (List.ofFn probe) with ⟨ws, hev_probe, hperm⟩
  have hlen : ws.length = n := by
    simpa [List.length_ofFn] using hperm.length_eq
  have hmem : ∀ k : Fin n, ∃ i : Fin n, ws[k.1]'(hlen.symm ▸ k.2) = probe i := by
    intro k
    have hmk : ws[k.1]'(hlen.symm ▸ k.2) ∈ List.ofFn probe :=
      hperm.subset (List.getElem_mem _)
    rcases List.mem_ofFn.mp hmk with ⟨i, hi⟩
    exact ⟨i, hi.symm⟩
  choose f hf using hmem
  have hnodup_probe : (List.ofFn probe).Nodup :=
    List.nodup_ofFn.mpr hprobe_inj
  have hnodup_ws : ws.Nodup := hperm.nodup_iff.mpr hnodup_probe
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ hfeq
    have hget : ws[k₁.1]'(hlen.symm ▸ k₁.2) = ws[k₂.1]'(hlen.symm ▸ k₂.2) := by
      rw [hf k₁, hf k₂, hfeq]
    have hidx : (⟨k₁.1, hlen.symm ▸ k₁.2⟩ : Fin ws.length) = ⟨k₂.1, hlen.symm ▸ k₂.2⟩ :=
      (List.nodup_iff_injective_getElem.mp hnodup_ws) hget
    exact Fin.ext (congrArg (Fin.val (n := ws.length)) hidx)
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hws_eq : ws = List.ofFn (probe ∘ π) := by
    apply List.ext_getElem (by simp [hlen])
    intro k hk₁ hk₂
    simp only [List.getElem_ofFn, Function.comp_apply]
    exact hf ⟨k, by omega⟩
  rw [hws_eq] at hev_probe
  -- Step 2: transfer uniformly to any input vector `v : Fin n → ClosedVal` via binary linear FTLR
  refine ⟨π, ?_⟩
  intro v
  rcases bin_fundamental_linear_closed (M := Multiplicative (Multiset (Fin n))) hder with
    ⟨fe₁, fe₂, hev_e₁, hev_e₂, hfe⟩
  let R₂ : BinRel (Multiplicative (Multiset (Fin n))) :=
    fun k x y ↦ ∃ i : Fin n, k = Multiplicative.ofAdd ({i} : Multiset (Fin n)) ∧
      x = probe i ∧ y = v i
  rw [binLogVal_all_iff] at hfe
  have hf2 := hfe R₂
  rw [binLogVal_rarrow_iff] at hf2
  let triples : List (Multiplicative (Multiset (Fin n)) × ClosedVal × ClosedVal) :=
    (List.finRange n).map fun i ↦ (Multiplicative.ofAdd ({i} : Multiset (Fin n)), probe i, v i)
  have htriples_l : (triples.map fun p ↦ p.2.1) = List.ofFn probe := by
    simp [triples, List.ofFn_eq_map]
  have htriples_r : (triples.map fun p ↦ p.2.2) = List.ofFn v := by
    simp [triples, List.ofFn_eq_map]
  have hin : BinLogVal stdSig (llistTy (.tvar 0))
      (binTyEnvCons R₂ (emptyBinTyEnv (Multiplicative (Multiset (Fin n)))))
      (triples.map Prod.fst).prod (valList (List.ofFn probe)) (valList (List.ofFn v)) := by
    rw [← htriples_l, ← htriples_r]
    exact binLogVal_llist_of_list R₂ triples (by
      intro p hp
      rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
      exact ⟨i, rfl, rfl, rfl⟩)
  rcases hf2 (triples.map Prod.fst).prod (valList (List.ofFn probe))
      (valList (List.ofFn v)) hin with ⟨u₁, u₂, hev_u₁, hev_u₂, hu⟩
  rw [one_mul] at hu
  rcases binLogVal_llist_dest probe v u₁.size u₁ u₂ _ (Nat.le_refl _) hu with ⟨is, rfl, rfl⟩
  have hevL : Eval (.app e (valList (List.ofFn probe)).toExpr) (valList (is.map probe)).val :=
    Eval.app_of_left hev_e₁ hev_u₁
  have hevR : Eval (.app e (valList (List.ofFn v)).toExpr) (valList (is.map v)).val :=
    Eval.app_of_left hev_e₂ hev_u₂
  have hu₁_eq : valList (List.ofFn (probe ∘ π)) = valList (is.map probe) :=
    ClosedVal.ext (hev_probe.deterministic hevL)
  have hmap_eq : List.ofFn (probe ∘ π) = is.map probe := valList_injective hu₁_eq
  have his_eq : is = List.ofFn π := by
    have h1 : is.map probe = (List.ofFn π).map probe := by
      rw [← hmap_eq, List.map_ofFn]
    exact List.map_injective_iff.mpr hprobe_inj h1
  rw [his_eq, List.map_ofFn] at hevR
  exact hevR

/-! ### Structural API Lemmas for Lists and Trees -/

/-- `valList` on the empty list. -/
@[simp] public theorem valList_nil : valList [] = ClosedVal.inj "nil" ClosedVal.unit := rfl

/-- `valList` on a cons list. -/
@[simp] public theorem valList_cons (v : ClosedVal) (vs : List ClosedVal) :
    valList (v :: vs) = ClosedVal.inj "cons" (ClosedVal.pair v (valList vs)) := rfl

/-- `valXlrTree` on a leaf. -/
@[simp] public theorem valXlrTree_leaf :
    valXlrTree .leaf = ClosedVal.inj "leaf" ClosedVal.unit := rfl

/-- `valXlrTree` on a node. -/
@[simp] public theorem valXlrTree_node (l : BinTree ClosedVal) (x : ClosedVal)
    (r : BinTree ClosedVal) :
    valXlrTree (.node l x r) =
      ClosedVal.inj "cons" (ClosedVal.pair (ClosedVal.pair (valXlrTree l) x) (valXlrTree r)) := rfl

/-- Preorder traversal of a leaf. -/
@[simp] public theorem preorder_leaf {α : Type*} : preorder (BinTree.leaf : BinTree α) = [] := rfl

/-- Preorder traversal of a node. -/
@[simp] public theorem preorder_node {α : Type*} (l : BinTree α) (x : α) (r : BinTree α) :
    preorder (.node l x r) = x :: preorder l ++ preorder r := rfl

/-- Postorder traversal of a leaf. -/
@[simp] public theorem postorder_leaf {α : Type*} :
    postorder (BinTree.leaf : BinTree α) = [] := rfl

/-- Postorder traversal of a node. -/
@[simp] public theorem postorder_node {α : Type*} (l : BinTree α) (x : α) (r : BinTree α) :
    postorder (.node l x r) = postorder l ++ postorder r ++ [x] := rfl

end

end Papers.arxiv_2503_03153
