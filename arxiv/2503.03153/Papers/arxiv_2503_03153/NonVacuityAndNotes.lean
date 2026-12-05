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

public import Papers.arxiv_2503_03153.OrderedListsAndTrees
public import Mathlib.Algebra.Group.PUnit
import Papers.arxiv_2503_03153.FundamentalTheorem
import Papers.arxiv_2503_03153.PairClassification

/-!
# Non-Vacuity Witnesses and Formalization Notes Counterexamples

Provides:
1. Concrete compiled, well-typed, non-degenerate inhabitant witnesses for every headline theorem in
   `arXiv:2503.03153`: ordered pairs (Section 4), all four unrestricted pair functions (Section 5),
   both linear pair functions (Section 9), ordered/linear list identity, recursive `llist ↠ rlist`
   and `rlist ↠ llist` reversal, recursive right `fold` (Section 7), and recursive inorder,
   preorder, and postorder binary tree traversals (Section 8).
2. Compiling counterexample theorems (under standard Lean axioms) for the three literal
   compiled-LaTeX discrepancies identified in `main.tex`:
   - `main.tex:853` (`1E` premise written `e : A ∘ B` instead of `e : 1`);
   - `main.tex:863` (`⊕E` branch premise written `e_ℓ : A_ℓ` instead of `e_ℓ : C`);
   - `main.tex:1115` (`lrxtree` right-hand side referencing `xlrtree` instead of `lrxtree`).

## Main definitions

- `Papers.arxiv_2503_03153.idListLam`, `revLtoRTerm`, `revRtoLTerm`, `foldTerm`,
  `inorderTerm`, `preorderTerm`, `postorderTerm`: concrete well-typed recursive programs witnessing
  non-vacuity of Sections 7, 8, and 9.
- `Papers.arxiv_2503_03153.LiteralUnitERule`, `LiteralSumERule`, `literalLrxtreeDef`,
  `literalStdSig`: exact encodings of the three literal compiled-LaTeX rules/definitions.

## Main results

- `Papers.arxiv_2503_03153.pairLam_minTyped`, `pairLam_mixedTyped`, `swapPairLam_mixedTyped`,
  `fstDupLam_mixedTyped`, `sndDupLam_mixedTyped`, `pairLam_linTyped`, `swapPairLam_linTyped`,
  `idListLam_llistTyped`, `idListLam_rlistTyped`, `revLtoRTerm_typed`, `revRtoLTerm_typed`,
  `foldTerm_typed`, `inorderTerm_typed`, `preorderTerm_typed`, `postorderTerm_typed`: joint
  non-vacuity typing witnesses.
- `Papers.arxiv_2503_03153.counterexample_literal_unitE`: disproves soundness of literal
  `main.tex:853`.
- `Papers.arxiv_2503_03153.counterexample_literal_sumE`: disproves soundness of literal
  `main.tex:863`.
- `Papers.arxiv_2503_03153.counterexample_literal_lrxtree`: disproves `thm:tree-traverse`
  part 3 under the literal `main.tex:1115` definition of `lrxtree`.
-/

namespace Papers.arxiv_2503_03153

public section

/-! ### Helper constructors for 2-branch sums and recursive type folding/unfolding -/

private theorem disj {Ω₁ Ω₂ : Ctx}
    (h : ((ctxDom Ω₁).all fun x ↦ !(ctxDom Ω₂).contains x) = true := by rfl) :
    List.Disjoint (ctxDom Ω₁) (ctxDom Ω₂) := by
  intro x hx₁ hx₂
  have h1 := List.all_eq_true.mp h x hx₁
  simp [List.contains_eq_mem, hx₂] at h1

private theorem sumE_two {mode : Discipline} {sig : Sig} {Ψ : RecCtx} {Δ : ℕ}
    {Γ Ω_L Ω Ω_R : Ctx} {e : Expr} {l₁ l₂ : Label} {A₁ A₂ C : Ty} {x₁ x₂ : Var} {e₁ e₂ : Expr}
    (hl : l₁ ≠ l₂)
    (hLO : List.Disjoint (ctxDom Ω_L) (ctxDom Ω))
    (hLR : List.Disjoint (ctxDom Ω_L) (ctxDom Ω_R))
    (hOR : List.Disjoint (ctxDom Ω) (ctxDom Ω_R))
    (hx₁Γ : x₁ ∉ ctxDom Γ) (hx₁L : x₁ ∉ ctxDom Ω_L)
    (hx₁R : x₁ ∉ ctxDom Ω_R) (hx₁Ψ : x₁ ∉ recVars Ψ)
    (hx₂Γ : x₂ ∉ ctxDom Γ) (hx₂L : x₂ ∉ ctxDom Ω_L)
    (hx₂R : x₂ ∉ ctxDom Ω_R) (hx₂Ψ : x₂ ∉ recVars Ψ)
    (he : HasTypeRec mode sig Ψ Δ Γ Ω e (.sum [(l₁, A₁), (l₂, A₂)]))
    (he₁ : HasTypeRec mode sig (recBindFromExpr e [x₁] Ψ) Δ Γ (Ω_L ++ [(x₁, A₁)] ++ Ω_R) e₁ C)
    (he₂ : HasTypeRec mode sig (recBindFromExpr e [x₂] Ψ) Δ Γ (Ω_L ++ [(x₂, A₂)] ++ Ω_R) e₂ C) :
    HasTypeRec mode sig Ψ Δ Γ (Ω_L ++ Ω ++ Ω_R) (.matchSum e [(l₁, x₁, e₁), (l₂, x₂, e₂)]) C := by
  have hne : (l₂ == l₁) = false := beq_false_of_ne hl.symm
  refine .sumE hLO hLR hOR (by simp [hl]) ?_ ?_ he ?_
  · intro l x_l e_l hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
    · exact ⟨A₁, by simp [List.lookup]⟩
    · exact ⟨A₂, by simp [List.lookup, hne]⟩
  · intro l A_l hlook
    by_cases h1 : l = l₁
    · subst h1
      exact ⟨x₁, e₁, by simp [List.lookup], hx₁Γ, hx₁L, hx₁R, hx₁Ψ⟩
    · by_cases h2 : l = l₂
      · subst h2
        exact ⟨x₂, e₂, by simp [List.lookup, hne], hx₂Γ, hx₂L, hx₂R, hx₂Ψ⟩
      · have hb1 : (l == l₁) = false := beq_false_of_ne h1
        have hb2 : (l == l₂) = false := beq_false_of_ne h2
        simp [List.lookup, hb1, hb2] at hlook
  · intro l A_l x_l e_l hty hbs
    by_cases h1 : l = l₁
    · subst h1
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hty hbs
      rcases hbs with ⟨rfl, rfl⟩; subst hty
      exact he₁
    · by_cases h2 : l = l₂
      · subst h2
        simp only [List.lookup, hne, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hty hbs
        rcases hbs with ⟨rfl, rfl⟩; subst hty
        exact he₂
      · have hb1 : (l == l₁) = false := beq_false_of_ne h1
        have hb2 : (l == l₂) = false := beq_false_of_ne h2
        simp [List.lookup, hb1, hb2] at hty

private theorem llist_unfold (A : Ty) :
    TyEquiv stdSig (llistTy A) (.sum [("nil", .unit), ("cons", .fuse A (llistTy A))]) :=
  .unfold (F := "llist") (d := llistDef) (args := [A]) rfl rfl

private theorem rlist_unfold (A : Ty) :
    TyEquiv stdSig (rlistTy A) (.sum [("nil", .unit), ("cons", .twist A (rlistTy A))]) :=
  .unfold (F := "rlist") (d := rlistDef) (args := [A]) rfl rfl

private theorem lxrtree_unfold (A : Ty) :
    TyEquiv stdSig (lxrtreeTy A)
      (.sum [("leaf", .unit), ("cons", .fuse (.fuse (lxrtreeTy A) A) (lxrtreeTy A))]) :=
  .unfold (F := "lxrtree") (d := lxrtreeDef) (args := [A]) rfl rfl

private theorem xlrtree_unfold (A : Ty) :
    TyEquiv stdSig (xlrtreeTy A)
      (.sum [("leaf", .unit), ("cons", .fuse (.twist (xlrtreeTy A) A) (xlrtreeTy A))]) :=
  .unfold (F := "xlrtree") (d := xlrtreeDef) (args := [A]) rfl rfl

private theorem lrxtree_unfold (A : Ty) :
    TyEquiv stdSig (lrxtreeTy A)
      (.sum [("leaf", .unit), ("cons", .fuse (lrxtreeTy A) (.twist A (lrxtreeTy A)))]) :=
  .unfold (F := "lrxtree") (d := lrxtreeDef) (args := [A]) rfl rfl

/-! ### Part 1: Concrete Non-Vacuity Witnesses for All Headline Theorems -/

/-- Non-vacuity witness for Section 4 (`mustbe_ordered_pair_of_typed`):
`pairLam = λ x. λ y. (x, y)` is well-typed in the purely ordered calculus `MinHasType`. -/
public theorem pairLam_minTyped : MinHasType 0 [] pairLam ordPairTy := by
  refine .allI ?_
  refine .rarrowI (by decide) ?_
  refine .rarrowI (by decide) ?_
  exact .fuseI (Ω_A := [("x", .tvar 0)]) (Ω_B := [("y", .tvar 0)]) disj .hyp .hyp

/-- Non-vacuity witness 1 for Section 5 (`unrestricted_pair_classification`):
`pairLam = λ x. λ y. (x, y)` has type `unrPairTy` in `MixedHasType`. -/
public theorem pairLam_mixedTyped : MixedHasType 0 [] [] pairLam unrPairTy := by
  refine .allI (.uarrowI (by decide) (.uarrowI (by decide) ?_))
  exact .fuseI (Ω_A := []) (Ω_B := []) disj (.uhyp rfl) (.uhyp rfl)

/-- Non-vacuity witness 2 for Section 5 (`unrestricted_pair_classification`):
`swapPairLam = λ x. λ y. (y, x)` has type `unrPairTy` in `MixedHasType`. -/
public theorem swapPairLam_mixedTyped : MixedHasType 0 [] [] swapPairLam unrPairTy := by
  refine .allI (.uarrowI (by decide) (.uarrowI (by decide) ?_))
  exact .fuseI (Ω_A := []) (Ω_B := []) disj (.uhyp rfl) (.uhyp rfl)

/-- Non-vacuity witness 3 for Section 5 (`unrestricted_pair_classification`):
`fstDupLam = λ x. λ y. (x, x)` has type `unrPairTy` in `MixedHasType`. -/
public theorem fstDupLam_mixedTyped : MixedHasType 0 [] [] fstDupLam unrPairTy := by
  refine .allI (.uarrowI (by decide) (.uarrowI (by decide) ?_))
  exact .fuseI (Ω_A := []) (Ω_B := []) disj (.uhyp rfl) (.uhyp rfl)

/-- Non-vacuity witness 4 for Section 5 (`unrestricted_pair_classification`):
`sndDupLam = λ x. λ y. (y, y)` has type `unrPairTy` in `MixedHasType`. -/
public theorem sndDupLam_mixedTyped : MixedHasType 0 [] [] sndDupLam unrPairTy := by
  refine .allI (.uarrowI (by decide) (.uarrowI (by decide) ?_))
  exact .fuseI (Ω_A := []) (Ω_B := []) disj (.uhyp rfl) (.uhyp rfl)

/-- Non-vacuity witness 1 for Section 9 (`linear_pair_classification`):
`pairLam = λ x. λ y. (x, y)` has type `ordPairTy` in the linear calculus. -/
public theorem pairLam_linTyped {sig : Sig} : HasType .linear sig 0 [] [] pairLam ordPairTy :=
  (pairLam_minTyped.toMixed.toHasType (sig := sig)).toLinear

/-- Non-vacuity witness 2 for Section 9 (`linear_pair_classification`):
`swapPairLam = λ x. λ y. (y, x)` has type `ordPairTy` in the linear calculus (using `exchange`). -/
public theorem swapPairLam_linTyped {sig : Sig} :
    HasType .linear sig 0 [] [] swapPairLam ordPairTy := by
  refine .allI ?_
  refine .rarrowI (by decide) (by decide) (by decide) ?_
  refine .rarrowI (by decide) (by decide) (by decide) ?_
  refine .exchange (Ω_L := []) (Ω_R := []) rfl (by decide) ?_
  exact .fuseI (Ω_A := [("y", .tvar 0)]) (Ω_B := [("x", .tvar 0)]) disj
    (.hyp (by decide) (by decide)) (.hyp (by decide) (by decide))

/-- Polymorphic identity function `λ xs. xs` inhabiting list identity types. -/
@[expose] public def idListLam : Expr := .lam "xs" (.var "xs")

/-- Non-vacuity witness for `llist_to_llist_eq_id` (Section 7) and `linear_list_eq_perm` /
`linear_list_uniform_perm` (Section 9). -/
public theorem idListLam_llistTyped :
    HasType .ordered stdSig 0 [] [] idListLam
      (.all (.rarrow (llistTy (.tvar 0)) (llistTy (.tvar 0)))) :=
  .allI (.rarrowI (by decide) (by decide) (by decide) (.hyp (by decide) (by decide)))

/-- Non-vacuity witness for `rlist_to_rlist_eq_id` (Section 7). -/
public theorem idListLam_rlistTyped :
    HasType .ordered stdSig 0 [] [] idListLam
      (.all (.rarrow (rlistTy (.tvar 0)) (rlistTy (.tvar 0)))) :=
  .allI (.rarrowI (by decide) (by decide) (by decide) (.hyp (by decide) (by decide)))

/-- Non-vacuity witness for `linear_list_eq_perm` and `linear_list_uniform_perm` (Section 9). -/
public theorem idListLam_linearLlistTyped :
    HasType .linear stdSig 0 [] [] idListLam
      (.all (.rarrow (llistTy (.tvar 0)) (llistTy (.tvar 0)))) :=
  idListLam_llistTyped.toLinear

/-- Structurally recursive accumulator helper reversing `llist α` into `rlist α`:
`fix go xs. match xs { nil u => match u (() => λ acc. acc)
                     | cons p => match p ((h, t) => λ acc. (go t) (cons (h, acc))) }`. -/
@[expose] public def revLtoRAcc : Expr :=
  .fix "go" "xs"
    (.matchSum (.var "xs")
      [("nil", "u", .matchUnit (.var "u") (.lam "acc" (.var "acc"))),
       ("cons", "p", .matchPair (.var "p") "h" "t"
         (.lam "acc" (.app (.app (.var "go") (.var "t"))
           (.inj "cons" (.pair (.var "h") (.var "acc"))))))])

/-- Structurally recursive list reversal `llist α ↠ rlist α` in the pure ordered calculus. -/
@[expose] public def revLtoRTerm : Expr :=
  .lam "xs" (.app (.app revLtoRAcc (.var "xs")) (.inj "nil" .unit))

/-- Non-vacuity witness for `llist_to_rlist_eq_reverse` (Section 7): `revLtoRTerm` is well-typed
in the ordered calculus with type `∀ α. llist α ↠ rlist α`. -/
public theorem revLtoRTerm_typed :
    HasType .ordered stdSig 0 [] [] revLtoRTerm
      (.all (.rarrow (llistTy (.tvar 0)) (rlistTy (.tvar 0)))) := by
  let α : Ty := .tvar 0
  have hacc : HasType .ordered stdSig 1 [] [] revLtoRAcc
      (.rarrow (llistTy α) (.lunder (rlistTy α) (rlistTy α))) := by
    refine .fix (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    refine sumE_two (Ω_L := []) (Ω := [("xs", llistTy α)]) (Ω_R := [])
      (by decide) disj disj disj
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (.conv (.hyp (by decide) (by decide)) (llist_unfold α)) ?_ ?_
    · refine .unitE (Ω_L := []) (Ω := [("u", .unit)]) (Ω_R := [])
        disj disj disj (.hyp (by decide) (by decide)) ?_
      exact .lunderI (by decide) (by decide) (by decide) (.hyp (by decide) (by decide))
    · refine .fuseE (Ω_L := []) (Ω := [("p", .fuse α (llistTy α))]) (Ω_R := [])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        disj disj disj (.hyp (by decide) (by decide)) ?_
      refine .lunderI (by decide) (by decide) (by decide) ?_
      refine .lunderE (A := rlistTy α) (Ω_A := [("acc", rlistTy α), ("h", α)])
        (Ω := [("t", llistTy α)]) disj ?_ ?_
      · exact .recCall (r := ⟨"go", llistTy α, .lunder (rlistTy α) (rlistTy α),
            ["xs"], ["h", "t", "p"]⟩)
          (by simp) (by decide)
          (by decide) (by decide) (by decide)
      · refine .conv (.sumI (k := "cons") (A_k := .twist α (rlistTy α)) rfl ?_)
          (.symm (rlist_unfold α))
        exact .twistI (Ω_A := [("h", α)]) (Ω_B := [("acc", rlistTy α)]) disj
          (.hyp (by decide) (by decide)) (.hyp (by decide) (by decide))
  refine .allI (.rarrowI (by decide) (by decide) (by decide) ?_)
  refine .lunderE (A := rlistTy α) (Ω_A := []) (Ω := [("xs", llistTy α)]) disj ?_ ?_
  · exact .rarrowE (A := llistTy α) (Ω := []) (Ω_A := [("xs", llistTy α)]) disj hacc
      (.hyp (by decide) (by decide))
  · exact .conv (.sumI (k := "nil") (A_k := .unit) rfl .unitI) (.symm (rlist_unfold α))

/-- Structurally recursive accumulator helper reversing `rlist α` into `llist α`. -/
@[expose] public def revRtoLAcc : Expr :=
  .fix "go" "xs"
    (.matchSum (.var "xs")
      [("nil", "u", .matchUnit (.var "u") (.lam "acc" (.var "acc"))),
       ("cons", "p", .matchPair (.var "p") "h" "t"
         (.lam "acc" (.app (.app (.var "go") (.var "t"))
           (.inj "cons" (.pair (.var "h") (.var "acc"))))))])

/-- Structurally recursive list reversal `rlist α ↠ llist α` in the pure ordered calculus. -/
@[expose] public def revRtoLTerm : Expr :=
  .lam "xs" (.app (.app revRtoLAcc (.var "xs")) (.inj "nil" .unit))

/-- Non-vacuity witness for `rlist_to_llist_eq_reverse` (Section 7): `revRtoLTerm` is well-typed
in the ordered calculus with type `∀ α. rlist α ↠ llist α`. -/
public theorem revRtoLTerm_typed :
    HasType .ordered stdSig 0 [] [] revRtoLTerm
      (.all (.rarrow (rlistTy (.tvar 0)) (llistTy (.tvar 0)))) := by
  let α : Ty := .tvar 0
  have hacc : HasType .ordered stdSig 1 [] [] revRtoLAcc
      (.rarrow (rlistTy α) (.rarrow (llistTy α) (llistTy α))) := by
    refine .fix (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    refine sumE_two (Ω_L := []) (Ω := [("xs", rlistTy α)]) (Ω_R := [])
      (by decide) disj disj disj
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (.conv (.hyp (by decide) (by decide)) (rlist_unfold α)) ?_ ?_
    · refine .unitE (Ω_L := []) (Ω := [("u", .unit)]) (Ω_R := [])
        disj disj disj (.hyp (by decide) (by decide)) ?_
      exact .rarrowI (by decide) (by decide) (by decide) (.hyp (by decide) (by decide))
    · refine .twistE (Ω_L := []) (Ω := [("p", .twist α (rlistTy α))]) (Ω_R := [])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        disj disj disj (.hyp (by decide) (by decide)) ?_
      refine .rarrowI (by decide) (by decide) (by decide) ?_
      refine .rarrowE (A := llistTy α) (Ω := [("t", rlistTy α)])
        (Ω_A := [("h", α), ("acc", llistTy α)]) disj ?_ ?_
      · exact .recCall (r := ⟨"go", rlistTy α, .rarrow (llistTy α) (llistTy α),
            ["xs"], ["h", "t", "p"]⟩)
          (by simp) (by decide)
          (by decide) (by decide) (by decide)
      · refine .conv (.sumI (k := "cons") (A_k := .fuse α (llistTy α)) rfl ?_)
          (.symm (llist_unfold α))
        exact .fuseI (Ω_A := [("h", α)]) (Ω_B := [("acc", llistTy α)]) disj
          (.hyp (by decide) (by decide)) (.hyp (by decide) (by decide))
  refine .allI (.rarrowI (by decide) (by decide) (by decide) ?_)
  refine .rarrowE (A := llistTy α) (Ω := [("xs", rlistTy α)]) (Ω_A := []) disj ?_ ?_
  · exact .rarrowE (A := rlistTy α) (Ω := []) (Ω_A := [("xs", rlistTy α)]) disj hacc
      (.hyp (by decide) (by decide))
  · exact .conv (.sumI (k := "nil") (A_k := .unit) rfl .unitI) (.symm (llist_unfold α))

/-- Structurally recursive right-fold function `fold` in the ordered calculus (Section 7). -/
@[expose] public def foldTerm : Expr :=
  .lam "g" (.lam "b" (.fix "go" "xs"
    (.matchSum (.var "xs")
      [("nil", "u", .matchUnit (.var "u") (.var "b")),
       ("cons", "p", .matchPair (.var "p") "h" "t"
         (.app (.var "g") (.pair (.var "h") (.app (.var "go") (.var "t")))))])))

/-- Non-vacuity witness for `ordered_fold_unique` and `ordered_fold_unique_of_typed` (Section 7):
`foldTerm` is well-typed with type `foldTy`. -/
public theorem foldTerm_typed : HasType .ordered stdSig 0 [] [] foldTerm foldTy := by
  let α : Ty := .tvar 1
  let β : Ty := .tvar 0
  refine .allI (.allI (.uarrowI (by decide) (by decide) (.uarrowI (by decide) (by decide) ?_)))
  refine .fix (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  refine sumE_two (Ω_L := []) (Ω := [("xs", llistTy α)]) (Ω_R := [])
    (by decide) disj disj disj
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (.conv (.hyp (by decide) (by decide)) (llist_unfold α)) ?_ ?_
  · refine .unitE (Ω_L := []) (Ω := [("u", .unit)]) (Ω_R := [])
      disj disj disj (.hyp (by decide) (by decide)) ?_
    exact .uhyp rfl (by decide)
  · refine .fuseE (Ω_L := []) (Ω := [("p", .fuse α (llistTy α))]) (Ω_R := [])
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      disj disj disj (.hyp (by decide) (by decide)) ?_
    refine .rarrowE (A := .fuse α β) (Ω := []) (Ω_A := [("h", α), ("t", llistTy α)]) disj
      (.uhyp rfl (by decide)) ?_
    refine .fuseI (Ω_A := [("h", α)]) (Ω_B := [("t", llistTy α)]) disj
      (.hyp (by decide) (by decide)) ?_
    exact .recCall (r := ⟨"go", llistTy α, β, ["xs"], ["h", "t", "p"]⟩)
      (by simp [α, β]) (by decide)
      (by decide) (by decide) (by decide)

/-- Structurally recursive continuation-passing helper for inorder traversal of `lxrtree α`. -/
@[expose] public def inorderAcc : Expr :=
  .fix "go" "t"
    (.matchSum (.var "t")
      [("leaf", "u", .matchUnit (.var "u") (.lam "k" (.var "k"))),
       ("cons", "p", .matchPair (.var "p") "lx" "r"
         (.matchPair (.var "lx") "l" "x"
           (.lam "k" (.app (.app (.var "go") (.var "l"))
             (.inj "cons" (.pair (.var "x") (.app (.app (.var "go") (.var "r")) (.var "k"))))))))])

/-- Structurally recursive inorder traversal `lxrtree α ↠ llist α` (Section 8). -/
@[expose] public def inorderTerm : Expr :=
  .lam "t" (.app (.app inorderAcc (.var "t")) (.inj "nil" .unit))

/-- Non-vacuity witness for `lxrtree_to_llist_eq_inorder` (Section 8, `thm:tree-traverse` part 1).
-/
public theorem inorderTerm_typed :
    HasType .ordered stdSig 0 [] [] inorderTerm
      (.all (.rarrow (lxrtreeTy (.tvar 0)) (llistTy (.tvar 0)))) := by
  let α : Ty := .tvar 0
  have hacc : HasType .ordered stdSig 1 [] [] inorderAcc
      (.rarrow (lxrtreeTy α) (.rarrow (llistTy α) (llistTy α))) := by
    refine .fix (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    refine sumE_two (Ω_L := []) (Ω := [("t", lxrtreeTy α)]) (Ω_R := [])
      (by decide) disj disj disj
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (.conv (.hyp (by decide) (by decide)) (lxrtree_unfold α)) ?_ ?_
    · refine .unitE (Ω_L := []) (Ω := [("u", .unit)]) (Ω_R := [])
        disj disj disj (.hyp (by decide) (by decide)) ?_
      exact .rarrowI (by decide) (by decide) (by decide) (.hyp (by decide) (by decide))
    · refine .fuseE (Ω_L := [])
        (Ω := [("p", .fuse (.fuse (lxrtreeTy α) α) (lxrtreeTy α))]) (Ω_R := [])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        disj disj disj (.hyp (by decide) (by decide)) ?_
      refine .fuseE (Ω_L := []) (Ω := [("lx", .fuse (lxrtreeTy α) α)])
        (Ω_R := [("r", lxrtreeTy α)])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        disj disj disj (.hyp (by decide) (by decide)) ?_
      refine .rarrowI (by decide) (by decide) (by decide) ?_
      refine .rarrowE (A := llistTy α) (Ω := [("l", lxrtreeTy α)])
        (Ω_A := [("x", α), ("r", lxrtreeTy α), ("k", llistTy α)]) disj ?_ ?_
      · exact .recCall (r := ⟨"go", lxrtreeTy α, .rarrow (llistTy α) (llistTy α),
            ["t"], ["l", "x", "lx", "r", "p"]⟩)
          (by simp) (by decide)
          (by decide) (by decide) (by decide)
      · refine .conv (.sumI (k := "cons") (A_k := .fuse α (llistTy α)) rfl ?_)
          (.symm (llist_unfold α))
        refine .fuseI (Ω_A := [("x", α)])
          (Ω_B := [("r", lxrtreeTy α), ("k", llistTy α)]) disj
          (.hyp (by decide) (by decide)) ?_
        refine .rarrowE (A := llistTy α) (Ω := [("r", lxrtreeTy α)]) (Ω_A := [("k", llistTy α)])
          disj ?_ (.hyp (by decide) (by decide))
        exact .recCall (r := ⟨"go", lxrtreeTy α, .rarrow (llistTy α) (llistTy α),
            ["t"], ["l", "x", "lx", "r", "p"]⟩)
          (by simp) (by decide)
          (by decide) (by decide) (by decide)
  refine .allI (.rarrowI (by decide) (by decide) (by decide) ?_)
  refine .rarrowE (A := llistTy α) (Ω := [("t", lxrtreeTy α)]) (Ω_A := []) disj ?_ ?_
  · exact .rarrowE (A := lxrtreeTy α) (Ω := []) (Ω_A := [("t", lxrtreeTy α)]) disj hacc
      (.hyp (by decide) (by decide))
  · exact .conv (.sumI (k := "nil") (A_k := .unit) rfl .unitI) (.symm (llist_unfold α))

/-- Structurally recursive continuation-passing helper for preorder traversal of `xlrtree α`. -/
@[expose] public def preorderAcc : Expr :=
  .fix "go" "t"
    (.matchSum (.var "t")
      [("leaf", "u", .matchUnit (.var "u") (.lam "k" (.var "k"))),
       ("cons", "p", .matchPair (.var "p") "lx" "r"
         (.matchPair (.var "lx") "l" "x"
           (.lam "k" (.inj "cons" (.pair (.var "x")
             (.app (.app (.var "go") (.var "l"))
               (.app (.app (.var "go") (.var "r")) (.var "k"))))))))])

/-- Structurally recursive preorder traversal `xlrtree α ↠ llist α` (Section 8). -/
@[expose] public def preorderTerm : Expr :=
  .lam "t" (.app (.app preorderAcc (.var "t")) (.inj "nil" .unit))

private theorem preorderAcc_typed_sig {sig : Sig}
    (hxlr : sig.defs "xlrtree" = some xlrtreeDef)
    (hll : sig.defs "llist" = some llistDef) :
    HasType .ordered sig 1 [] [] preorderAcc
      (.rarrow (xlrtreeTy (.tvar 0)) (.rarrow (llistTy (.tvar 0)) (llistTy (.tvar 0)))) := by
  let α : Ty := .tvar 0
  have hxlr_u : TyEquiv sig (xlrtreeTy α)
      (.sum [("leaf", .unit), ("cons", .fuse (.twist (xlrtreeTy α) α) (xlrtreeTy α))]) :=
    .unfold (F := "xlrtree") (d := xlrtreeDef) (args := [α]) hxlr rfl
  have hll_u : TyEquiv sig (llistTy α)
      (.sum [("nil", .unit), ("cons", .fuse α (llistTy α))]) :=
    .unfold (F := "llist") (d := llistDef) (args := [α]) hll rfl
  refine .fix (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  refine sumE_two (Ω_L := []) (Ω := [("t", xlrtreeTy α)]) (Ω_R := [])
    (by decide) disj disj disj
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (.conv (.hyp (by decide) (by decide)) hxlr_u) ?_ ?_
  · refine .unitE (Ω_L := []) (Ω := [("u", .unit)]) (Ω_R := [])
      disj disj disj (.hyp (by decide) (by decide)) ?_
    exact .rarrowI (by decide) (by decide) (by decide) (.hyp (by decide) (by decide))
  · refine .fuseE (Ω_L := [])
      (Ω := [("p", .fuse (.twist (xlrtreeTy α) α) (xlrtreeTy α))]) (Ω_R := [])
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      disj disj disj (.hyp (by decide) (by decide)) ?_
    refine .twistE (Ω_L := []) (Ω := [("lx", .twist (xlrtreeTy α) α)])
      (Ω_R := [("r", xlrtreeTy α)])
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      disj disj disj (.hyp (by decide) (by decide)) ?_
    refine .rarrowI (by decide) (by decide) (by decide) ?_
    refine .conv (.sumI (k := "cons") (A_k := .fuse α (llistTy α)) rfl ?_) (.symm hll_u)
    refine .fuseI (Ω_A := [("x", α)])
      (Ω_B := [("l", xlrtreeTy α), ("r", xlrtreeTy α), ("k", llistTy α)]) disj
      (.hyp (by decide) (by decide)) ?_
    refine .rarrowE (A := llistTy α) (Ω := [("l", xlrtreeTy α)])
      (Ω_A := [("r", xlrtreeTy α), ("k", llistTy α)]) disj ?_ ?_
    · exact .recCall (r := ⟨"go", xlrtreeTy α, .rarrow (llistTy α) (llistTy α),
          ["t"], ["l", "x", "lx", "r", "p"]⟩)
        (by simp [α]) (by decide)
        (by decide) (by decide) (by decide)
    · refine .rarrowE (A := llistTy α) (Ω := [("r", xlrtreeTy α)]) (Ω_A := [("k", llistTy α)])
        disj ?_ (.hyp (by decide) (by decide))
      exact .recCall (r := ⟨"go", xlrtreeTy α, .rarrow (llistTy α) (llistTy α),
          ["t"], ["l", "x", "lx", "r", "p"]⟩)
        (by simp [α]) (by decide)
        (by decide) (by decide) (by decide)

/-- Non-vacuity witness for `xlrtree_to_llist_eq_preorder` (Section 8, `thm:tree-traverse` part 2).
-/
public theorem preorderTerm_typed :
    HasType .ordered stdSig 0 [] [] preorderTerm
      (.all (.rarrow (xlrtreeTy (.tvar 0)) (llistTy (.tvar 0)))) := by
  let α : Ty := .tvar 0
  refine .allI (.rarrowI (by decide) (by decide) (by decide) ?_)
  refine .rarrowE (A := llistTy α) (Ω := [("t", xlrtreeTy α)]) (Ω_A := []) disj ?_ ?_
  · exact .rarrowE (A := xlrtreeTy α) (Ω := []) (Ω_A := [("t", xlrtreeTy α)]) disj
      (preorderAcc_typed_sig rfl rfl) (.hyp (by decide) (by decide))
  · exact .conv (.sumI (k := "nil") (A_k := .unit) rfl .unitI) (.symm (llist_unfold α))

/-- Structurally recursive continuation-passing helper for postorder traversal of `lrxtree α`. -/
@[expose] public def postorderAcc : Expr :=
  .fix "go" "t"
    (.matchSum (.var "t")
      [("leaf", "u", .matchUnit (.var "u") (.lam "k" (.var "k"))),
       ("cons", "p", .matchPair (.var "p") "l" "xr"
         (.matchPair (.var "xr") "x" "r"
           (.lam "k" (.app (.app (.var "go") (.var "l"))
             (.app (.app (.var "go") (.var "r"))
               (.inj "cons" (.pair (.var "x") (.var "k"))))))))])

/-- Structurally recursive postorder traversal `lrxtree α ↠ llist α` (Section 8). -/
@[expose] public def postorderTerm : Expr :=
  .lam "t" (.app (.app postorderAcc (.var "t")) (.inj "nil" .unit))

/-- Non-vacuity witness for `lrxtree_to_llist_eq_postorder` (Section 8, `thm:tree-traverse`
part 3). -/
public theorem postorderTerm_typed :
    HasType .ordered stdSig 0 [] [] postorderTerm
      (.all (.rarrow (lrxtreeTy (.tvar 0)) (llistTy (.tvar 0)))) := by
  let α : Ty := .tvar 0
  have hacc : HasType .ordered stdSig 1 [] [] postorderAcc
      (.rarrow (lrxtreeTy α) (.rarrow (llistTy α) (llistTy α))) := by
    refine .fix (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    refine sumE_two (Ω_L := []) (Ω := [("t", lrxtreeTy α)]) (Ω_R := [])
      (by decide) disj disj disj
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (.conv (.hyp (by decide) (by decide)) (lrxtree_unfold α)) ?_ ?_
    · refine .unitE (Ω_L := []) (Ω := [("u", .unit)]) (Ω_R := [])
        disj disj disj (.hyp (by decide) (by decide)) ?_
      exact .rarrowI (by decide) (by decide) (by decide) (.hyp (by decide) (by decide))
    · refine .fuseE (Ω_L := [])
        (Ω := [("p", .fuse (lrxtreeTy α) (.twist α (lrxtreeTy α)))]) (Ω_R := [])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        disj disj disj (.hyp (by decide) (by decide)) ?_
      refine .twistE (Ω_L := [("l", lrxtreeTy α)]) (Ω := [("xr", .twist α (lrxtreeTy α))])
        (Ω_R := [])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        disj disj disj (.hyp (by decide) (by decide)) ?_
      refine .rarrowI (by decide) (by decide) (by decide) ?_
      refine .rarrowE (A := llistTy α) (Ω := [("l", lrxtreeTy α)])
        (Ω_A := [("r", lrxtreeTy α), ("x", α), ("k", llistTy α)]) disj ?_ ?_
      · exact .recCall (r := ⟨"go", lrxtreeTy α, .rarrow (llistTy α) (llistTy α),
            ["t"], ["x", "r", "l", "xr", "p"]⟩)
          (by simp) (by decide)
          (by decide) (by decide) (by decide)
      · refine .rarrowE (A := llistTy α) (Ω := [("r", lrxtreeTy α)])
          (Ω_A := [("x", α), ("k", llistTy α)]) disj ?_ ?_
        · exact .recCall (r := ⟨"go", lrxtreeTy α, .rarrow (llistTy α) (llistTy α),
              ["t"], ["x", "r", "l", "xr", "p"]⟩)
            (by simp) (by decide)
            (by decide) (by decide) (by decide)
        · refine .conv (.sumI (k := "cons") (A_k := .fuse α (llistTy α)) rfl ?_)
            (.symm (llist_unfold α))
          exact .fuseI (Ω_A := [("x", α)]) (Ω_B := [("k", llistTy α)]) disj
            (.hyp (by decide) (by decide)) (.hyp (by decide) (by decide))
  refine .allI (.rarrowI (by decide) (by decide) (by decide) ?_)
  refine .rarrowE (A := llistTy α) (Ω := [("t", lrxtreeTy α)]) (Ω_A := []) disj ?_ ?_
  · exact .rarrowE (A := lrxtreeTy α) (Ω := []) (Ω_A := [("t", lrxtreeTy α)]) disj hacc
      (.hyp (by decide) (by decide))
  · exact .conv (.sumI (k := "nil") (A_k := .unit) rfl .unitI) (.symm (llist_unfold α))

/-! ### Part 2: Compiling Counterexamples for the Three Literal Compiled-TeX Discrepancies -/

/-- Exact formalization of the literal `{\one}E` rule as printed in
`main.tex:853`, where the scrutinee premise is written `e : A ∘ B`
instead of `e : 1`. -/
public inductive LiteralUnitERule (sig : Sig) : ℕ → Ctx → Ctx → Expr → Ty → Prop where
  | mk {Δ : ℕ} {Γ Ω_L Ω Ω_R : Ctx} {e e' : Expr} {A B C : Ty} :
      List.Disjoint (ctxDom Ω_L) (ctxDom Ω) →
      List.Disjoint (ctxDom Ω_L) (ctxDom Ω_R) →
      List.Disjoint (ctxDom Ω) (ctxDom Ω_R) →
      HasType .ordered sig Δ Γ Ω e (.twist A B) →
      HasType .ordered sig Δ Γ (Ω_L ++ Ω_R) e' C →
      LiteralUnitERule sig Δ Γ (Ω_L ++ Ω ++ Ω_R) (.matchUnit e e') C

/-- **Counterexample to literal `main.tex:853` (`{\one}E`)**: under the literal rule with
scrutinee premise `e : A ∘ B`, the closed term `match ((), ()) (() => ())` is derivable of type `1`,
yet it is stuck (evaluates to no value) and therefore violates the Fundamental Theorem. -/
public theorem counterexample_literal_unitE :
    LiteralUnitERule emptySig 0 [] [] (.matchUnit (.pair .unit .unit) .unit) .unit ∧
    ¬ (∃ v : Val, Eval (.matchUnit (.pair .unit .unit) .unit) v) ∧
    ¬ LogExpr emptySig .unit (emptyTyEnv Unit) () (.matchUnit (.pair .unit .unit) .unit) := by
  have hder : LiteralUnitERule emptySig 0 [] [] (.matchUnit (.pair .unit .unit) .unit) .unit :=
    .mk (Ω_L := []) (Ω := []) (Ω_R := []) (A := .unit) (B := .unit)
      disj disj disj
      (.twistI (Ω_A := []) (Ω_B := []) disj .unitI .unitI) .unitI
  have hstuck : ¬ ∃ v : Val, Eval (.matchUnit (.pair .unit .unit) .unit) v := by
    rintro ⟨v, hev⟩
    cases hev with
    | matchUnit hpair _ =>
        cases hpair
  refine ⟨hder, hstuck, ?_⟩
  rintro ⟨v, hev, _⟩
  exact hstuck ⟨v.val, hev⟩

/-- Exact formalization of the literal `{\oplus}E` rule as printed in
`main.tex:863`, where each branch premise is written `e_ℓ : A_ℓ`
instead of `e_ℓ : C`. -/
public inductive LiteralSumERule (sig : Sig) : ℕ → Ctx → Ctx → Expr → Ty → Prop where
  | mk {Δ : ℕ} {Γ Ω_L Ω Ω_R : Ctx} {e : Expr}
      {tyBs : List (Label × Ty)} {bs : List (Label × Var × Expr)} {C : Ty} :
      List.Disjoint (ctxDom Ω_L) (ctxDom Ω) →
      List.Disjoint (ctxDom Ω_L) (ctxDom Ω_R) →
      List.Disjoint (ctxDom Ω) (ctxDom Ω_R) →
      (bs.map Prod.fst).Nodup →
      (∀ l A_l, tyBs.lookup l = some A_l →
        ∃ x_l e_l, bs.lookup l = some (x_l, e_l) ∧
          HasType .ordered sig Δ Γ (Ω_L ++ [(x_l, A_l)] ++ Ω_R) e_l A_l) →
      HasType .ordered sig Δ Γ Ω e (.sum tyBs) →
      LiteralSumERule sig Δ Γ (Ω_L ++ Ω ++ Ω_R) (.matchSum e bs) C

/-- **Counterexample to literal `main.tex:863` (`{\oplus}E`)**: under the literal rule with branch
conclusion `e_ℓ : A_ℓ`, the closed term `match a(()) { a(x) => x }` is derivable of type `1 • 1`,
yet it evaluates to `()`, which is not in `[1 • 1]` (violating the Fundamental Theorem). -/
public theorem counterexample_literal_sumE :
    LiteralSumERule emptySig 0 [] []
      (.matchSum (.inj "a" .unit) [("a", "x", .var "x")]) (.fuse .unit .unit) ∧
    Eval (.matchSum (.inj "a" .unit) [("a", "x", .var "x")]) .unit ∧
    ¬ LogExpr emptySig (.fuse .unit .unit) (emptyTyEnv Unit) ()
      (.matchSum (.inj "a" .unit) [("a", "x", .var "x")]) := by
  have hder : LiteralSumERule emptySig 0 [] []
      (.matchSum (.inj "a" .unit) [("a", "x", .var "x")]) (.fuse .unit .unit) := by
    refine .mk (Ω_L := []) (Ω := []) (Ω_R := []) (tyBs := [("a", .unit)])
      disj disj disj (by decide) ?_
      (.sumI (k := "a") (A_k := .unit) rfl .unitI)
    intro l A_l hlook
    by_cases ha : l = "a"
    · subst ha
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hlook
      subst hlook
      exact ⟨"x", .var "x", rfl, .hyp (by decide) (by decide)⟩
    · have hne : (l == "a") = false := beq_false_of_ne ha
      simp [List.lookup, hne] at hlook
  have hev : Eval (.matchSum (.inj "a" .unit) [("a", "x", .var "x")]) .unit :=
    .matchSum (.inj .unit) rfl (by simpa using Eval.unit)
  refine ⟨hder, hev, ?_⟩
  rintro ⟨v, hev', hv⟩
  have hvu : v.val = .unit := hev'.deterministic hev
  rw [logVal_fuse_iff] at hv
  rcases hv with ⟨_, _, _, a, b, hpair, _⟩
  have hvp := congrArg ClosedVal.val hpair
  rw [hvu] at hvp
  cases hvp

/-- Literal recursive definition of `lrxtree` as printed in
`main.tex:1115`, where the right subtree mistakenly references
`xlrtree` instead of `lrxtree`. -/
@[expose] public def literalLrxtreeDef : TypeDef where
  arity := 1
  body := .sum [
    ("leaf", .unit),
    ("cons", .fuse (.recApp "lrxtree" [.tvar 0]) (.twist (.tvar 0) (.recApp "xlrtree" [.tvar 0])))
  ]
  contractive := trivial

/-- Signature identical to `stdSig` except that `"lrxtree"` uses the literal `main.tex:1115`
definition `literalLrxtreeDef`. -/
@[expose] public def literalStdSig : Sig where
  defs F :=
    match F with
    | "llist" => some llistDef
    | "rlist" => some rlistDef
    | "lxrtree" => some lxrtreeDef
    | "xlrtree" => some xlrtreeDef
    | "lrxtree" => some literalLrxtreeDef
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
              have hxlr : Option.map TypeDef.arity (some xlrtreeDef) = some 1 := rfl
              simp [literalLrxtreeDef, PosTy.WF_sum, PosTy.WF_fuse, PosTy.WF_twist,
                PosTy.WF_tvar, PosTy.WF_recApp, PosTy.WFBranches_cons, PosTy.WFList_cons, hxlr]
            · split at hdef
              · exact absurd rfl h1
              · exact absurd rfl h2
              · exact absurd rfl h3
              · exact absurd rfl h4
              · exact absurd rfl h5
              · cases hdef

/-- Closed-value encoding of a binary tree matching the literal `main.tex:1115` `lrxtree` type
(left subtrees encoded as `lrxtree`, right subtrees encoded as `xlrtree`). -/
@[expose] public def valLrxLiteralTree : BinTree ClosedVal → ClosedVal
  | .leaf => ClosedVal.inj "leaf" ClosedVal.unit
  | .node l x r => ClosedVal.inj "cons" (ClosedVal.pair (valLrxLiteralTree l)
      (ClosedVal.pair x (valXlrTree r)))

/-- Well-typed closed term of type `∀ α. lrxtree α ↠ llist α` under the literal `main.tex:1115`
signature `literalStdSig` that traverses left subtrees in postorder and right subtrees in preorder.
-/
@[expose] public def literalLrxBadTerm : Expr :=
  .app
    (.lam "pre"
      (.lam "t" (.app (.app
        (.fix "go" "t"
          (.matchSum (.var "t")
            [("leaf", "u", .matchUnit (.var "u") (.lam "k" (.var "k"))),
             ("cons", "p", .matchPair (.var "p") "l" "xr"
               (.matchPair (.var "xr") "x" "r"
                 (.lam "k" (.app (.app (.var "go") (.var "l"))
                   (.app (.app (.var "pre") (.var "r"))
                     (.inj "cons" (.pair (.var "x") (.var "k"))))))))]))
        (.var "t")) (.inj "nil" .unit))))
    preorderAcc

private theorem literalLrxBadTerm_typed :
    HasType .ordered literalStdSig 0 [] [] literalLrxBadTerm
      (.all (.rarrow (lrxtreeTy (.tvar 0)) (llistTy (.tvar 0)))) := by
  let α : Ty := .tvar 0
  have hlrx_u : TyEquiv literalStdSig (lrxtreeTy α)
      (.sum [("leaf", .unit), ("cons", .fuse (lrxtreeTy α) (.twist α (xlrtreeTy α)))]) :=
    .unfold (F := "lrxtree") (d := literalLrxtreeDef) (args := [α]) rfl rfl
  have hll_u : TyEquiv literalStdSig (llistTy α)
      (.sum [("nil", .unit), ("cons", .fuse α (llistTy α))]) :=
    .unfold (F := "llist") (d := llistDef) (args := [α]) rfl rfl
  refine .allI ?_
  refine .uarrowE (A := .rarrow (xlrtreeTy α) (.rarrow (llistTy α) (llistTy α))) ?_
    (preorderAcc_typed_sig rfl rfl)
  refine .uarrowI (by decide) (by decide) ?_
  let Γ : Ctx := [("pre", .rarrow (xlrtreeTy α) (.rarrow (llistTy α) (llistTy α)))]
  have hacc : HasType .ordered literalStdSig 1 Γ []
      (.fix "go" "t"
        (.matchSum (.var "t")
          [("leaf", "u", .matchUnit (.var "u") (.lam "k" (.var "k"))),
           ("cons", "p", .matchPair (.var "p") "l" "xr"
             (.matchPair (.var "xr") "x" "r"
               (.lam "k" (.app (.app (.var "go") (.var "l"))
                 (.app (.app (.var "pre") (.var "r"))
                   (.inj "cons" (.pair (.var "x") (.var "k"))))))))]))
      (.rarrow (lrxtreeTy α) (.rarrow (llistTy α) (llistTy α))) := by
    refine .fix (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    refine sumE_two (Ω_L := []) (Ω := [("t", lrxtreeTy α)]) (Ω_R := [])
      (by decide) disj disj disj
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (.conv (.hyp (by decide) (by decide)) hlrx_u) ?_ ?_
    · refine .unitE (Ω_L := []) (Ω := [("u", .unit)]) (Ω_R := [])
        disj disj disj (.hyp (by decide) (by decide)) ?_
      exact .rarrowI (by decide) (by decide) (by decide) (.hyp (by decide) (by decide))
    · refine .fuseE (Ω_L := [])
        (Ω := [("p", .fuse (lrxtreeTy α) (.twist α (xlrtreeTy α)))]) (Ω_R := [])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        disj disj disj (.hyp (by decide) (by decide)) ?_
      refine .twistE (Ω_L := [("l", lrxtreeTy α)]) (Ω := [("xr", .twist α (xlrtreeTy α))])
        (Ω_R := [])
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        disj disj disj (.hyp (by decide) (by decide)) ?_
      refine .rarrowI (by decide) (by decide) (by decide) ?_
      refine .rarrowE (A := llistTy α) (Ω := [("l", lrxtreeTy α)])
        (Ω_A := [("r", xlrtreeTy α), ("x", α), ("k", llistTy α)]) disj ?_ ?_
      · exact .recCall (r := ⟨"go", lrxtreeTy α, .rarrow (llistTy α) (llistTy α),
            ["t"], ["x", "r", "l", "xr", "p"]⟩)
          (by simp) (by decide)
          (by decide) (by decide) (by decide)
      · refine .rarrowE (A := llistTy α) (Ω := [("r", xlrtreeTy α)])
          (Ω_A := [("x", α), ("k", llistTy α)]) disj ?_ ?_
        · exact .rarrowE (A := xlrtreeTy α) (Ω := []) (Ω_A := [("r", xlrtreeTy α)]) disj
            (.uhyp rfl (by decide)) (.hyp (by decide) (by decide))
        · refine .conv (.sumI (k := "cons") (A_k := .fuse α (llistTy α)) rfl ?_) (.symm hll_u)
          exact .fuseI (Ω_A := [("x", α)]) (Ω_B := [("k", llistTy α)]) disj
            (.hyp (by decide) (by decide)) (.hyp (by decide) (by decide))
  refine .rarrowI (by decide) (by decide) (by decide) ?_
  refine .rarrowE (A := llistTy α) (Ω := [("t", lrxtreeTy α)]) (Ω_A := []) disj ?_ ?_
  · exact .rarrowE (A := lrxtreeTy α) (Ω := []) (Ω_A := [("t", lrxtreeTy α)]) disj hacc
      (.hyp (by decide) (by decide))
  · exact .conv (.sumI (k := "nil") (A_k := .unit) rfl .unitI) (.symm hll_u)

private theorem closedVal_subst (v : ClosedVal) (x : Var) (e : Expr) :
    v.toExpr.subst x e = v.toExpr :=
  Expr.subst_of_closed v.toExpr v.closed

private theorem preorderAcc_closed : preorderAcc.IsClosed := by
  intro z hz
  simp [preorderAcc] at hz

private theorem eval_preorderAcc (t : BinTree ClosedVal) (ks : List ClosedVal) :
    Eval (.app (.app preorderAcc (valXlrTree t).toExpr) (valList ks).toExpr)
      (valList (preorder t ++ ks)).val := by
  induction t generalizing ks with
  | leaf =>
      have h1 : Eval (.app preorderAcc (valXlrTree .leaf).toExpr)
          (.lam "k" (.var "k")) := by
        refine .appFix (.fix _ _ _) (eval_closedVal _) ?_
        have hsub1 :
            ((Expr.matchSum (.var "t")
              [("leaf", "u", .matchUnit (.var "u") (.lam "k" (.var "k"))),
               ("cons", "p", .matchPair (.var "p") "lx" "r"
                 (.matchPair (.var "lx") "l" "x"
                   (.lam "k" (.inj "cons" (.pair (.var "x")
                     (.app (.app (.var "go") (.var "l"))
                       (.app (.app (.var "go") (.var "r")) (.var "k"))))))))]).subst
              "t" (valXlrTree .leaf).toExpr).subst "go" preorderAcc =
            .matchSum (.inj "leaf" .unit)
              [("leaf", "u", .matchUnit (.var "u") (.lam "k" (.var "k"))),
               ("cons", "p", .matchPair (.var "p") "lx" "r"
                 (.matchPair (.var "lx") "l" "x"
                   (.lam "k" (.inj "cons" (.pair (.var "x")
                     (.app (.app preorderAcc (.var "l"))
                       (.app (.app preorderAcc (.var "r")) (.var "k"))))))))] := by
          simp
        change Eval _ _
        rw [show (Val.fix "go" "t" _).toExpr = preorderAcc from rfl]
        rw [show (valXlrTree .leaf).val.toExpr = (valXlrTree .leaf).toExpr from rfl]
        rw [hsub1]
        refine .matchSum (.inj .unit) rfl ?_
        have hsub2 : (Expr.matchUnit (.var "u") (.lam "k" (.var "k"))).subst "u" .unit =
            .matchUnit .unit (.lam "k" (.var "k")) := by
          simp
        rw [show Val.unit.toExpr = Expr.unit from rfl, hsub2]
        exact .matchUnit .unit (.lam "k" (.var "k"))
      exact .appLam h1 (eval_closedVal _)
        (by simpa using eval_val (valList ks).val)
  | node l x r ihl ihr =>
      have hstep : Eval (.app preorderAcc (valXlrTree (.node l x r)).toExpr)
          (.lam "k" (.inj "cons" (.pair x.toExpr
            (.app (.app preorderAcc (valXlrTree l).toExpr)
              (.app (.app preorderAcc (valXlrTree r).toExpr) (.var "k")))))) := by
        refine .appFix (.fix _ _ _) (eval_closedVal _) ?_
        have hsub1 :
            ((Expr.matchSum (.var "t")
              [("leaf", "u", .matchUnit (.var "u") (.lam "k" (.var "k"))),
               ("cons", "p", .matchPair (.var "p") "lx" "r"
                 (.matchPair (.var "lx") "l" "x"
                   (.lam "k" (.inj "cons" (.pair (.var "x")
                     (.app (.app (.var "go") (.var "l"))
                       (.app (.app (.var "go") (.var "r")) (.var "k"))))))))]).subst
              "t" (valXlrTree (.node l x r)).toExpr).subst "go" preorderAcc =
            .matchSum (valXlrTree (.node l x r)).toExpr
              [("leaf", "u", .matchUnit (.var "u") (.lam "k" (.var "k"))),
               ("cons", "p", .matchPair (.var "p") "lx" "r"
                 (.matchPair (.var "lx") "l" "x"
                   (.lam "k" (.inj "cons" (.pair (.var "x")
                     (.app (.app preorderAcc (.var "l"))
                       (.app (.app preorderAcc (.var "r")) (.var "k"))))))))] := by
          simp [closedVal_subst]
        rw [show (Val.fix "go" "t" _).toExpr = preorderAcc from rfl]
        rw [show (valXlrTree (.node l x r)).val.toExpr = (valXlrTree (.node l x r)).toExpr from rfl]
        rw [hsub1]
        refine .matchSum (eval_closedVal _) rfl ?_
        have hsub2 :
            (Expr.matchPair (.var "p") "lx" "r"
              (.matchPair (.var "lx") "l" "x"
                (.lam "k" (.inj "cons" (.pair (.var "x")
                  (.app (.app preorderAcc (.var "l"))
                    (.app (.app preorderAcc (.var "r")) (.var "k")))))))).subst
              "p" (ClosedVal.pair (ClosedVal.pair (valXlrTree l) x) (valXlrTree r)).toExpr =
            .matchPair (ClosedVal.pair (ClosedVal.pair (valXlrTree l) x) (valXlrTree r)).toExpr
              "lx" "r"
              (.matchPair (.var "lx") "l" "x"
                (.lam "k" (.inj "cons" (.pair (.var "x")
                  (.app (.app preorderAcc (.var "l"))
                    (.app (.app preorderAcc (.var "r")) (.var "k"))))))) := by
          simp [Expr.subst_of_closed _ preorderAcc_closed]
        rw [show (ClosedVal.pair (ClosedVal.pair (valXlrTree l) x) (valXlrTree r)).val.toExpr =
            (ClosedVal.pair (ClosedVal.pair (valXlrTree l) x) (valXlrTree r)).toExpr from rfl]
        rw [hsub2]
        refine .matchPair (eval_closedVal _) ?_
        have hsub3 :
            ((Expr.matchPair (.var "lx") "l" "x"
              (.lam "k" (.inj "cons" (.pair (.var "x")
                (.app (.app preorderAcc (.var "l"))
                  (.app (.app preorderAcc (.var "r")) (.var "k"))))))).subst
              "r" (valXlrTree r).toExpr).subst "lx" (ClosedVal.pair (valXlrTree l) x).toExpr =
            .matchPair (ClosedVal.pair (valXlrTree l) x).toExpr "l" "x"
              (.lam "k" (.inj "cons" (.pair (.var "x")
                (.app (.app preorderAcc (.var "l"))
                  (.app (.app preorderAcc (valXlrTree r).toExpr) (.var "k")))))) := by
          simp [Expr.subst_of_closed _ preorderAcc_closed, closedVal_subst]
        rw [show (valXlrTree r).val.toExpr = (valXlrTree r).toExpr from rfl]
        rw [show (ClosedVal.pair (valXlrTree l) x).val.toExpr =
            (ClosedVal.pair (valXlrTree l) x).toExpr from rfl]
        rw [hsub3]
        refine .matchPair (eval_closedVal _) ?_
        have hsub4 :
            ((Expr.lam "k" (.inj "cons" (.pair (.var "x")
              (.app (.app preorderAcc (.var "l"))
                (.app (.app preorderAcc (valXlrTree r).toExpr) (.var "k")))))).subst
              "x" x.toExpr).subst "l" (valXlrTree l).toExpr =
            .lam "k" (.inj "cons" (.pair x.toExpr
              (.app (.app preorderAcc (valXlrTree l).toExpr)
                (.app (.app preorderAcc (valXlrTree r).toExpr) (.var "k"))))) := by
          simp [Expr.subst_of_closed _ preorderAcc_closed, closedVal_subst]
        rw [show x.val.toExpr = x.toExpr from rfl]
        rw [show (valXlrTree l).val.toExpr = (valXlrTree l).toExpr from rfl]
        rw [hsub4]
        exact .lam "k" _
      refine .appLam hstep (eval_closedVal _) ?_
      have hsub5 :
          (Expr.inj "cons" (.pair x.toExpr
            (.app (.app preorderAcc (valXlrTree l).toExpr)
              (.app (.app preorderAcc (valXlrTree r).toExpr) (.var "k"))))).subst
            "k" (valList ks).toExpr =
          .inj "cons" (.pair x.toExpr
            (.app (.app preorderAcc (valXlrTree l).toExpr)
              (.app (.app preorderAcc (valXlrTree r).toExpr) (valList ks).toExpr))) := by
        simp [Expr.subst_of_closed _ preorderAcc_closed, closedVal_subst]
      rw [show (valList ks).val.toExpr = (valList ks).toExpr from rfl, hsub5]
      have hev_r := ihr ks
      have hev_l := ihl (preorder r ++ ks)
      have hev_app : Eval (.app (.app preorderAcc (valXlrTree l).toExpr)
          (.app (.app preorderAcc (valXlrTree r).toExpr) (valList ks).toExpr))
          (valList (preorder l ++ (preorder r ++ ks))).val :=
        Eval.app_of_right hev_r hev_l
      simpa [List.append_assoc] using
        Eval.inj (l := "cons") (Eval.pair (eval_closedVal x) hev_app)

/-- **Counterexample to literal `main.tex:1115` (`lrxtree` typo)**: under the literal signature
`literalStdSig` where `lrxtree α = ⊕{leaf : 1, cons : lrxtree α • (α ∘ xlrtree α)}`, the closed
well-typed term `literalLrxBadTerm : ∀ α. lrxtree α ↠ llist α` outputs `[v₂, v₁, v₀]` rather than
the postorder traversal `[v₁, v₂, v₀]` on the concrete 3-node tree
`t₀ = node leaf v₀ (node (node leaf v₁ leaf) v₂ leaf)`, disproving `thm:tree-traverse` part 3
under the literal definition. -/
public theorem counterexample_literal_lrxtree :
    let v₀ : ClosedVal := ClosedVal.unit
    let v₁ : ClosedVal := ClosedVal.inj "a" ClosedVal.unit
    let v₂ : ClosedVal := ClosedVal.inj "b" ClosedVal.unit
    let t₀ : BinTree ClosedVal := .node .leaf v₀ (.node (.node .leaf v₁ .leaf) v₂ .leaf)
    HasType .ordered literalStdSig 0 [] [] literalLrxBadTerm
      (.all (.rarrow (lrxtreeTy (.tvar 0)) (llistTy (.tvar 0)))) ∧
    Eval (.app literalLrxBadTerm (valLrxLiteralTree t₀).toExpr) (valList [v₂, v₁, v₀]).val ∧
    ¬ Eval (.app literalLrxBadTerm (valLrxLiteralTree t₀).toExpr) (valList (postorder t₀)).val := by
  let v₀ : ClosedVal := ClosedVal.unit
  let v₁ : ClosedVal := ClosedVal.inj "a" ClosedVal.unit
  let v₂ : ClosedVal := ClosedVal.inj "b" ClosedVal.unit
  let tR : BinTree ClosedVal := .node (.node .leaf v₁ .leaf) v₂ .leaf
  let t₀ : BinTree ClosedVal := .node .leaf v₀ tR
  let badFix : Expr :=
    .fix "go" "t"
      (.matchSum (.var "t")
        [("leaf", "u", .matchUnit (.var "u") (.lam "k" (.var "k"))),
         ("cons", "p", .matchPair (.var "p") "l" "xr"
           (.matchPair (.var "xr") "x" "r"
             (.lam "k" (.app (.app (.var "go") (.var "l"))
               (.app (.app preorderAcc (.var "r"))
                 (.inj "cons" (.pair (.var "x") (.var "k"))))))))])
  have hbad_cl : badFix.IsClosed := by
    intro z hz
    simp [badFix, preorderAcc] at hz
  have hbody_ev : Eval literalLrxBadTerm
      (.lam "t" (.app (.app badFix (.var "t")) (.inj "nil" .unit))) := by
    refine .appLam (.lam _ _) (.fix _ _ _) ?_
    have hsub :
        (Expr.lam "t" (.app (.app
          (.fix "go" "t"
            (.matchSum (.var "t")
              [("leaf", "u", .matchUnit (.var "u") (.lam "k" (.var "k"))),
               ("cons", "p", .matchPair (.var "p") "l" "xr"
                 (.matchPair (.var "xr") "x" "r"
                   (.lam "k" (.app (.app (.var "go") (.var "l"))
                     (.app (.app (.var "pre") (.var "r"))
                       (.inj "cons" (.pair (.var "x") (.var "k"))))))))]))
          (.var "t")) (.inj "nil" .unit))).subst "pre" preorderAcc =
        .lam "t" (.app (.app badFix (.var "t")) (.inj "nil" .unit)) := by
      simp [badFix]
    rw [show (Val.fix "go" "t" _).toExpr = preorderAcc from rfl, hsub]
    exact .lam "t" _
  have hev_leaf : Eval (.app badFix (valLrxLiteralTree .leaf).toExpr) (.lam "k" (.var "k")) := by
    refine .appFix (.fix _ _ _) (eval_closedVal _) ?_
    have hsub1 :
        ((Expr.matchSum (.var "t")
          [("leaf", "u", .matchUnit (.var "u") (.lam "k" (.var "k"))),
           ("cons", "p", .matchPair (.var "p") "l" "xr"
             (.matchPair (.var "xr") "x" "r"
               (.lam "k" (.app (.app (.var "go") (.var "l"))
                 (.app (.app preorderAcc (.var "r"))
                   (.inj "cons" (.pair (.var "x") (.var "k"))))))))]).subst
          "t" (valLrxLiteralTree .leaf).toExpr).subst "go" badFix =
        .matchSum (.inj "leaf" .unit)
          [("leaf", "u", .matchUnit (.var "u") (.lam "k" (.var "k"))),
           ("cons", "p", .matchPair (.var "p") "l" "xr"
             (.matchPair (.var "xr") "x" "r"
               (.lam "k" (.app (.app badFix (.var "l"))
                 (.app (.app preorderAcc (.var "r"))
                   (.inj "cons" (.pair (.var "x") (.var "k"))))))))] := by
      simp [valLrxLiteralTree, Expr.subst_of_closed _ preorderAcc_closed]
    rw [show (Val.fix "go" "t" _).toExpr = badFix from rfl]
    rw [show (valLrxLiteralTree .leaf).val.toExpr = (valLrxLiteralTree .leaf).toExpr from rfl]
    rw [hsub1]
    refine .matchSum (.inj .unit) rfl ?_
    have hsub2 : (Expr.matchUnit (.var "u") (.lam "k" (.var "k"))).subst "u" .unit =
        .matchUnit .unit (.lam "k" (.var "k")) := by
      simp
    rw [show Val.unit.toExpr = Expr.unit from rfl, hsub2]
    exact .matchUnit .unit (.lam "k" (.var "k"))
  have hev_t0 : Eval (.app badFix (valLrxLiteralTree t₀).toExpr)
      (.lam "k" (.app (.app badFix (valLrxLiteralTree .leaf).toExpr)
        (.app (.app preorderAcc (valXlrTree tR).toExpr)
          (.inj "cons" (.pair v₀.toExpr (.var "k")))))) := by
    refine .appFix (.fix _ _ _) (eval_closedVal _) ?_
    have hsub1 :
        ((Expr.matchSum (.var "t")
          [("leaf", "u", .matchUnit (.var "u") (.lam "k" (.var "k"))),
           ("cons", "p", .matchPair (.var "p") "l" "xr"
             (.matchPair (.var "xr") "x" "r"
               (.lam "k" (.app (.app (.var "go") (.var "l"))
                 (.app (.app preorderAcc (.var "r"))
                   (.inj "cons" (.pair (.var "x") (.var "k"))))))))]).subst
          "t" (valLrxLiteralTree t₀).toExpr).subst "go" badFix =
        .matchSum (valLrxLiteralTree t₀).toExpr
          [("leaf", "u", .matchUnit (.var "u") (.lam "k" (.var "k"))),
           ("cons", "p", .matchPair (.var "p") "l" "xr"
             (.matchPair (.var "xr") "x" "r"
               (.lam "k" (.app (.app badFix (.var "l"))
                 (.app (.app preorderAcc (.var "r"))
                   (.inj "cons" (.pair (.var "x") (.var "k"))))))))] := by
      simp [Expr.subst_of_closed _ preorderAcc_closed, closedVal_subst]
    rw [show (Val.fix "go" "t" _).toExpr = badFix from rfl]
    rw [show (valLrxLiteralTree t₀).val.toExpr = (valLrxLiteralTree t₀).toExpr from rfl]
    rw [hsub1]
    refine .matchSum (eval_closedVal _) rfl ?_
    have hsub2 :
        (Expr.matchPair (.var "p") "l" "xr"
          (.matchPair (.var "xr") "x" "r"
            (.lam "k" (.app (.app badFix (.var "l"))
              (.app (.app preorderAcc (.var "r"))
                (.inj "cons" (.pair (.var "x") (.var "k")))))))).subst
          "p" (ClosedVal.pair (valLrxLiteralTree .leaf)
            (ClosedVal.pair v₀ (valXlrTree tR))).toExpr =
        .matchPair (ClosedVal.pair (valLrxLiteralTree .leaf)
            (ClosedVal.pair v₀ (valXlrTree tR))).toExpr "l" "xr"
          (.matchPair (.var "xr") "x" "r"
            (.lam "k" (.app (.app badFix (.var "l"))
              (.app (.app preorderAcc (.var "r"))
                (.inj "cons" (.pair (.var "x") (.var "k"))))))) := by
      simp [Expr.subst_of_closed _ preorderAcc_closed, Expr.subst_of_closed _ hbad_cl]
    rw [show (ClosedVal.pair (valLrxLiteralTree .leaf)
        (ClosedVal.pair v₀ (valXlrTree tR))).val.toExpr =
        (ClosedVal.pair (valLrxLiteralTree .leaf)
        (ClosedVal.pair v₀ (valXlrTree tR))).toExpr from rfl, hsub2]
    refine .matchPair (eval_closedVal _) ?_
    have hsub3 :
        ((Expr.matchPair (.var "xr") "x" "r"
          (.lam "k" (.app (.app badFix (.var "l"))
            (.app (.app preorderAcc (.var "r"))
              (.inj "cons" (.pair (.var "x") (.var "k"))))))).subst
          "xr" (ClosedVal.pair v₀ (valXlrTree tR)).toExpr).subst
          "l" (valLrxLiteralTree .leaf).toExpr =
        .matchPair (ClosedVal.pair v₀ (valXlrTree tR)).toExpr "x" "r"
          (.lam "k" (.app (.app badFix (valLrxLiteralTree .leaf).toExpr)
            (.app (.app preorderAcc (.var "r"))
              (.inj "cons" (.pair (.var "x") (.var "k")))))) := by
      simp [Expr.subst_of_closed _ preorderAcc_closed,
        Expr.subst_of_closed _ hbad_cl, closedVal_subst]
    rw [show (ClosedVal.pair v₀ (valXlrTree tR)).val.toExpr =
        (ClosedVal.pair v₀ (valXlrTree tR)).toExpr from rfl]
    rw [show (valLrxLiteralTree .leaf).val.toExpr = (valLrxLiteralTree .leaf).toExpr from rfl]
    rw [hsub3]
    refine .matchPair (eval_closedVal _) ?_
    have hsub4 :
        ((Expr.lam "k" (.app (.app badFix (valLrxLiteralTree .leaf).toExpr)
          (.app (.app preorderAcc (.var "r"))
            (.inj "cons" (.pair (.var "x") (.var "k")))))).subst
          "r" (valXlrTree tR).toExpr).subst "x" v₀.toExpr =
        .lam "k" (.app (.app badFix (valLrxLiteralTree .leaf).toExpr)
          (.app (.app preorderAcc (valXlrTree tR).toExpr)
            (.inj "cons" (.pair v₀.toExpr (.var "k"))))) := by
      simp [Expr.subst_of_closed _ preorderAcc_closed,
        Expr.subst_of_closed _ hbad_cl, closedVal_subst]
    rw [show (valXlrTree tR).val.toExpr = (valXlrTree tR).toExpr from rfl]
    rw [show v₀.val.toExpr = v₀.toExpr from rfl, hsub4]
    exact .lam "k" _
  have hev_main : Eval (.app literalLrxBadTerm (valLrxLiteralTree t₀).toExpr)
      (valList [v₂, v₁, v₀]).val := by
    refine .appLam hbody_ev (eval_closedVal _) ?_
    have hsub1 :
        (Expr.app (.app badFix (.var "t")) (.inj "nil" .unit)).subst
          "t" (valLrxLiteralTree t₀).toExpr =
        .app (.app badFix (valLrxLiteralTree t₀).toExpr) (.inj "nil" .unit) := by
      simp [Expr.subst_of_closed _ hbad_cl]
    rw [show (valLrxLiteralTree t₀).val.toExpr = (valLrxLiteralTree t₀).toExpr from rfl, hsub1]
    refine .appLam hev_t0 (.inj .unit) ?_
    have hsub2 :
        (Expr.app (.app badFix (valLrxLiteralTree .leaf).toExpr)
          (.app (.app preorderAcc (valXlrTree tR).toExpr)
            (.inj "cons" (.pair v₀.toExpr (.var "k"))))).subst
          "k" (.inj "nil" .unit) =
        .app (.app badFix (valLrxLiteralTree .leaf).toExpr)
          (.app (.app preorderAcc (valXlrTree tR).toExpr)
            (.inj "cons" (.pair v₀.toExpr (.inj "nil" .unit)))) := by
      simp [Expr.subst_of_closed _ preorderAcc_closed,
        Expr.subst_of_closed _ hbad_cl, closedVal_subst]
    rw [show (Val.inj "nil" .unit).toExpr = .inj "nil" .unit from rfl, hsub2]
    have hev_pre : Eval (.app (.app preorderAcc (valXlrTree tR).toExpr)
        (.inj "cons" (.pair v₀.toExpr (.inj "nil" .unit))))
        (valList [v₂, v₁, v₀]).val := by
      have hcons : (.inj "cons" (.pair v₀.toExpr (.inj "nil" .unit)) : Expr) =
          (valList [v₀]).toExpr := rfl
      rw [hcons]
      simpa [tR] using eval_preorderAcc tR [v₀]
    exact .appLam hev_leaf hev_pre
      (by simpa using eval_val (valList [v₂, v₁, v₀]).val)
  refine ⟨literalLrxBadTerm_typed, hev_main, ?_⟩
  intro hpost
  have hdet := ClosedVal.ext (hev_main.deterministic hpost)
  have hlist := valList_injective hdet
  simp only [postorder_node, postorder_leaf, List.nil_append, List.cons_append,
    List.cons.injEq] at hlist
  have hv := congrArg ClosedVal.val hlist.1
  simp [v₂] at hv

end

end Papers.arxiv_2503_03153

