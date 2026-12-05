module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Guilloud, Clément Pit-Claudel,
   "Verified and Optimized Implementation of Orthologic Proof Search", arXiv:2501.09418,
   https://arxiv.org/abs/2501.09418. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09418.DecisionProcedure
public import Std.Data.TreeMap.Basic
import Std.Data.TreeMap.Lemmas

/-!
# Verified Memoization: State Monad, List Maps, and Balanced Tree Maps

This module formalizes Section 5 (`sect:memoization`) of Guilloud and Pit-Claudel
(`arXiv:2501.09418`):
1. The state-monadic short-circuiting combinators `mor` and `mand` and their generic
   invariant-preservation lemmas;
2. The abstract `LawfulMemoMap` interface and generic memoized decision procedure
   `decideOL_memoGen`, proved sound jointly with `memomapCorrect` (`decideOL_memo_correct`);
3. Concrete list-based memoization (`ListMemoMap`, `decideOL_memo`, complexity `Õ(n⁵)`);
4. Total lexicographic order on `Term`, `AnTerm`, and `Sequent`, and balanced search-tree
   memoization via `Std.TreeMap` (`FMapMemo`, `decideOL_fmap`, complexity `Õ(n³)`);
5. The subformula-bounded cache-domain invariant showing every cached key lies in
   `sequentsOver (Sequent.subterms (g, d))` (size `(2 n + 1)² = O(n²)`).

## Main definitions

- `Papers.arxiv_2501_09418.mor`, `mand`, `mret`: State-monad Boolean combinators.
- `Papers.arxiv_2501_09418.LawfulMemoMap`: Specification of a sound memoization map.
- `Papers.arxiv_2501_09418.compareTerm`, `compareAnTerm`, `compareSequent`:
  Total structural orders on labelled trees and sequents.
- `Papers.arxiv_2501_09418.decideOL_memoGen`, `decideOL_memo`, `decideOL_fmap`:
  Generic, list-memoized, and balanced-tree-memoized proof search procedures.

## Main results

- `Papers.arxiv_2501_09418.decideOL_memoGen_correct`, `decideOL_memo_correct`,
  `decideOL_fmap_correct`: Joint map-invariant preservation and soundness relative to
  `decideOL_base` (`sect:memoization`).
- `Papers.arxiv_2501_09418.decideOL_memoGen_domain_subterms`: Every cached sequent lies
  within the `O(n²)` subformula sequent universe `sequentsOver S`.
- `Papers.arxiv_2501_09418.eval_le_of_decideOL_memo`, `eval_eq_of_decideOL_memo`,
  `eval_le_of_decideOL_fmap`, `eval_eq_of_decideOL_fmap`: Reflection theorems.
-/

public section

namespace Papers.arxiv_2501_09418

/-! ### State-Monad Combinators (`mor`, `mand`, `mret`) -/

/-- Short-circuiting state-monadic Boolean disjunction (`sect:memoization`, `mor`). -/
@[expose]
def mor {M : Type*} (left right : M → Bool × M) : M → Bool × M :=
  fun memo ↦
    match left memo with
    | (true, m) => (true, m)
    | (false, m) => right m

/-- Short-circuiting state-monadic Boolean conjunction (`sect:memoization`). -/
@[expose]
def mand {M : Type*} (left right : M → Bool × M) : M → Bool × M :=
  fun memo ↦
    match left memo with
    | (false, m) => (false, m)
    | (true, m) => right m

/-- Constant state-monadic Boolean return. -/
@[expose]
def mret {M : Type*} (b : Bool) : M → Bool × M :=
  fun memo ↦ (b, memo)

/-- Joint invariant preservation and soundness for `mor`. -/
theorem mor_correct {M : Type*} {P : M → Prop} {Q : Prop} {l r : M → Bool × M}
    (hl : ∀ m, P m → P (l m).2 ∧ ((l m).1 = true → Q))
    (hr : ∀ m, P m → P (r m).2 ∧ ((r m).1 = true → Q))
    {m : M} (hm : P m) :
    P (mor l r m).2 ∧ ((mor l r m).1 = true → Q) := by
  unfold mor
  rcases hl m hm with ⟨hm1, hq1⟩
  cases hres : l m with
  | mk b m1 =>
    rw [hres] at hm1 hq1
    cases b with
    | true => exact ⟨hm1, fun _ ↦ hq1 rfl⟩
    | false => exact hr m1 hm1

/-- Joint invariant preservation and soundness for `mand`. -/
theorem mand_correct {M : Type*} {P : M → Prop} {Q₁ Q₂ : Prop} {l r : M → Bool × M}
    (hl : ∀ m, P m → P (l m).2 ∧ ((l m).1 = true → Q₁))
    (hr : ∀ m, P m → P (r m).2 ∧ ((r m).1 = true → Q₂))
    {m : M} (hm : P m) :
    P (mand l r m).2 ∧ ((mand l r m).1 = true → Q₁ ∧ Q₂) := by
  unfold mand
  rcases hl m hm with ⟨hm1, hq1⟩
  cases hres : l m with
  | mk b m1 =>
    rw [hres] at hm1 hq1
    cases b with
    | false => exact ⟨hm1, fun h ↦ by cases h⟩
    | true =>
      rcases hr m1 hm1 with ⟨hm2, hq2⟩
      exact ⟨hm2, fun h ↦ ⟨hq1 rfl, hq2 h⟩⟩

/-- Pure state-invariant preservation for `mor` (ignoring the Boolean output). -/
theorem mor_preserves_state {M : Type*} {P : M → Prop} {l r : M → Bool × M}
    (hl : ∀ m, P m → P (l m).2) (hr : ∀ m, P m → P (r m).2)
    {m : M} (hm : P m) : P (mor l r m).2 :=
  (mor_correct (Q := True) (fun m' hm' ↦ ⟨hl m' hm', fun _ ↦ trivial⟩)
    (fun m' hm' ↦ ⟨hr m' hm', fun _ ↦ trivial⟩) hm).1

/-- Pure state-invariant preservation for `mand` (ignoring the Boolean output). -/
theorem mand_preserves_state {M : Type*} {P : M → Prop} {l r : M → Bool × M}
    (hl : ∀ m, P m → P (l m).2) (hr : ∀ m, P m → P (r m).2)
    {m : M} (hm : P m) : P (mand l r m).2 :=
  (mand_correct (Q₁ := True) (Q₂ := True) (fun m' hm' ↦ ⟨hl m' hm', fun _ ↦ trivial⟩)
    (fun m' hm' ↦ ⟨hr m' hm', fun _ ↦ trivial⟩) hm).1

/-! ### Abstract Lawful Memoization Maps -/

/-- Abstract interface of a verified memoization table mapping keys `K` to `Bool`
(`sect:memoization`). -/
class LawfulMemoMap (K : Type*) (M : Type*) where
  /-- Empty memoization map. -/
  empty : M
  /-- Lookup a key in the memoization map. -/
  find : K → M → Option Bool
  /-- Insert or overwrite a key-value entry in the memoization map. -/
  update : K → Bool → M → M
  /-- Lookup in the empty map always yields `none`. -/
  find_empty : ∀ k : K, find k empty = none
  /-- Lookup after `update k b m` at key `k` returns `some b`. -/
  find_update_eq : ∀ (k : K) (b : Bool) (m : M), find k (update k b m) = some b
  /-- Lookup after `update k b m` at any key `k' ≠ k` delegates to `m`. -/
  find_update_ne : ∀ (k k' : K) (b : Bool) (m : M),
    k ≠ k' → find k' (update k b m) = find k' m

/-! ### Instance 1: Association-List Memoization Map (`ListMemoMap`) -/

/-- Association-list memoization map (`sect:memoization`, `OL+o+l`). -/
abbrev ListMemoMap (K : Type*) : Type _ := List (K × Bool)

/-- Linear lookup in an association list. -/
@[expose]
def ListMemoMap.find {K : Type*} [DecidableEq K] (k : K) : ListMemoMap K → Option Bool
  | [] => none
  | (k', b) :: rest => if k' = k then some b else ListMemoMap.find k rest

/-- `ListMemoMap K` implements `LawfulMemoMap` for any decidable key type `K`. -/
instance instLawfulMemoMapList {K : Type*} [DecidableEq K] :
    LawfulMemoMap K (ListMemoMap K) where
  empty := []
  find := ListMemoMap.find
  update k b m := (k, b) :: m
  find_empty _ := rfl
  find_update_eq k b m := by simp [ListMemoMap.find]
  find_update_ne k k' b m hne := by simp [ListMemoMap.find, hne]

/-! ### Total Lexicographic Order on `Term`, `AnTerm`, and `Sequent` (`Std.TreeMap`) -/

/-- Lexicographic product comparator for two comparators `cmp1` and `cmp2`. -/
@[expose]
def compareLex {α β : Type*} (cmp1 : α → α → Ordering) (cmp2 : β → β → Ordering)
    (p q : α × β) : Ordering :=
  (cmp1 p.1 q.1).then (cmp2 p.2 q.2)

/-- `compareLex` is oriented whenever both component comparators are oriented. -/
theorem compareLex_oriented {α β : Type*} {cmp1 : α → α → Ordering} {cmp2 : β → β → Ordering}
    [Std.OrientedCmp cmp1] [Std.OrientedCmp cmp2] :
    Std.OrientedCmp (compareLex cmp1 cmp2) where
  eq_swap {a b} := by
    simp only [compareLex, Ordering.swap_then,
      Std.OrientedCmp.eq_swap (cmp := cmp1) (a := a.1) (b := b.1),
      Std.OrientedCmp.eq_swap (cmp := cmp2) (a := a.2) (b := b.2)]

/-- Helper: transitivity of `.isLE` for lexicographic `.then`. -/
theorem ordering_then_isLE_trans {o1 o2 o3 o4 o5 o6 : Ordering}
    (h1 : (o1.then o4).isLE = true) (h2 : (o2.then o5).isLE = true)
    (h12 : o1.isLE = true → o2.isLE = true → o3.isLE = true)
    (h12eq : o1 = .eq → o2 = .eq → o3 = .eq)
    (h12lt1 : o1 = .lt → o2.isLE = true → o3 = .lt)
    (h12lt2 : o1.isLE = true → o2 = .lt → o3 = .lt)
    (h45 : o4.isLE = true → o5.isLE = true → o6.isLE = true) :
    (o3.then o6).isLE = true := by
  cases o1 with
  | gt => simp [Ordering.then, Ordering.isLE] at h1
  | lt =>
    have ho2 : o2.isLE = true := by
      cases o2 <;> simp [Ordering.then, Ordering.isLE] at h2 ⊢
    rw [h12lt1 rfl ho2]
    rfl
  | eq =>
    cases o2 with
    | gt => simp [Ordering.then, Ordering.isLE] at h2
    | lt =>
      rw [h12lt2 rfl rfl]
      rfl
    | eq =>
      rw [h12eq rfl rfl]
      simp only [Ordering.then] at h1 h2 ⊢
      exact h45 h1 h2

private theorem transCmp_lt_of_lt_isLE {α : Type*} {cmp : α → α → Ordering} [Std.TransCmp cmp]
    {a b c : α} (h1 : cmp a b = .lt) (h2 : (cmp b c).isLE = true) : cmp a c = .lt := by
  have h1le : (cmp a b).isLE = true := by rw [h1]; rfl
  have hac : (cmp a c).isLE = true := Std.TransCmp.isLE_trans h1le h2
  cases h : cmp a c with
  | lt => rfl
  | gt => rw [h] at hac; cases hac
  | eq =>
    have hca : (cmp c a).isLE = true := by
      rw [Std.OrientedCmp.eq_swap (cmp := cmp), h]; rfl
    have hba : (cmp b a).isLE = true := Std.TransCmp.isLE_trans h2 hca
    rw [Std.OrientedCmp.eq_swap (cmp := cmp), h1] at hba
    cases hba

private theorem transCmp_lt_of_isLE_lt {α : Type*} {cmp : α → α → Ordering} [Std.TransCmp cmp]
    {a b c : α} (h1 : (cmp a b).isLE = true) (h2 : cmp b c = .lt) : cmp a c = .lt := by
  have h2le : (cmp b c).isLE = true := by rw [h2]; rfl
  have hac : (cmp a c).isLE = true := Std.TransCmp.isLE_trans h1 h2le
  cases h : cmp a c with
  | lt => rfl
  | gt => rw [h] at hac; cases hac
  | eq =>
    have hca : (cmp c a).isLE = true := by
      rw [Std.OrientedCmp.eq_swap (cmp := cmp), h]; rfl
    have hcb : (cmp c b).isLE = true := Std.TransCmp.isLE_trans hca h1
    rw [Std.OrientedCmp.eq_swap (cmp := cmp), h2] at hcb
    cases hcb

private theorem transCmp_eq_trans {α : Type*} {cmp : α → α → Ordering} [Std.TransCmp cmp]
    {a b c : α} (h1 : cmp a b = .eq) (h2 : cmp b c = .eq) : cmp a c = .eq := by
  have hab : (cmp a b).isLE = true := by rw [h1]; rfl
  have hbc : (cmp b c).isLE = true := by rw [h2]; rfl
  have hba : (cmp b a).isLE = true := by rw [Std.OrientedCmp.eq_swap (cmp := cmp), h1]; rfl
  have hcb : (cmp c b).isLE = true := by rw [Std.OrientedCmp.eq_swap (cmp := cmp), h2]; rfl
  have hac : (cmp a c).isLE = true := Std.TransCmp.isLE_trans hab hbc
  have hca : (cmp c a).isLE = true := Std.TransCmp.isLE_trans hcb hba
  rw [Std.OrientedCmp.eq_swap (cmp := cmp)] at hca
  cases h : cmp a c <;> simp_all [Ordering.swap, Ordering.isLE]

/-- `compareLex` is a transitive comparator whenever both components are transitive. -/
theorem compareLex_trans {α β : Type*} {cmp1 : α → α → Ordering} {cmp2 : β → β → Ordering}
    [Std.TransCmp cmp1] [Std.TransCmp cmp2] :
    Std.TransCmp (compareLex cmp1 cmp2) :=
  let _ := compareLex_oriented (cmp1 := cmp1) (cmp2 := cmp2)
  { isLE_trans := fun {_ _ _} hab hbc ↦
      ordering_then_isLE_trans hab hbc
        Std.TransCmp.isLE_trans
        transCmp_eq_trans
        transCmp_lt_of_lt_isLE
        transCmp_lt_of_isLE_lt
        Std.TransCmp.isLE_trans }

/-- `compareLex` satisfies `LawfulEqCmp` whenever both components do. -/
theorem compareLex_lawfulEq {α β : Type*} {cmp1 : α → α → Ordering} {cmp2 : β → β → Ordering}
    [Std.LawfulEqCmp cmp1] [Std.LawfulEqCmp cmp2] :
    Std.LawfulEqCmp (compareLex cmp1 cmp2) where
  compare_self {a} := by
    simp [compareLex, Std.ReflCmp.compare_self]
  eq_of_compare {a b} h := by
    simp only [compareLex] at h
    cases h1 : cmp1 a.1 b.1 with
    | lt => rw [h1] at h; cases h
    | gt => rw [h1] at h; cases h
    | eq =>
      rw [h1] at h
      exact Prod.ext (Std.LawfulEqCmp.eq_of_compare h1) (Std.LawfulEqCmp.eq_of_compare h)

/-- Total structural lexicographic order on `Term` (`sect:memoization`, usual total order on
labelled ordered trees). -/
@[expose]
def compareTerm : Term → Term → Ordering
  | .var m, .var n => compare m n
  | .var _, _ => .lt
  | _, .var _ => .gt
  | .meet a1 b1, .meet a2 b2 => (compareTerm a1 a2).then (compareTerm b1 b2)
  | .meet _ _, _ => .lt
  | _, .meet _ _ => .gt
  | .join a1 b1, .join a2 b2 => (compareTerm a1 a2).then (compareTerm b1 b2)
  | .join _ _, _ => .lt
  | _, .join _ _ => .gt
  | .not a1, .not a2 => compareTerm a1 a2

private theorem compareTerm_eq_swap (a b : Term) :
    compareTerm a b = (compareTerm b a).swap := by
  induction a generalizing b with
  | var m =>
    cases b with
    | var n => exact Std.OrientedCmp.eq_swap (cmp := compare)
    | _ => rfl
  | meet a1 a2 ih1 ih2 =>
    cases b with
    | meet b1 b2 =>
      simp only [compareTerm, Ordering.swap_then, ih1 b1, ih2 b2]
    | _ => rfl
  | join a1 a2 ih1 ih2 =>
    cases b with
    | join b1 b2 =>
      simp only [compareTerm, Ordering.swap_then, ih1 b1, ih2 b2]
    | _ => rfl
  | not a1 ih1 =>
    cases b with
    | not b1 => exact ih1 b1
    | _ => rfl

/-- `compareTerm` is oriented. -/
instance instOrientedCmpTerm : Std.OrientedCmp compareTerm where
  eq_swap {a b} := compareTerm_eq_swap a b

private theorem compareTerm_self (a : Term) : compareTerm a a = .eq := by
  induction a with
  | var m => exact Std.ReflCmp.compare_self
  | meet _ _ ih1 ih2 => simp [compareTerm, ih1, ih2]
  | join _ _ ih1 ih2 => simp [compareTerm, ih1, ih2]
  | not _ ih => exact ih

private theorem eq_of_compareTerm {a b : Term} (h : compareTerm a b = .eq) : a = b := by
  induction a generalizing b with
  | var m =>
    cases b with
    | var n => exact congrArg Term.var (Std.LawfulEqCmp.eq_of_compare h)
    | _ => cases h
  | meet a1 a2 ih1 ih2 =>
    cases b with
    | meet b1 b2 =>
      simp only [compareTerm] at h
      cases h1 : compareTerm a1 b1 with
      | lt => rw [h1] at h; cases h
      | gt => rw [h1] at h; cases h
      | eq => rw [h1] at h; exact congrArg₂ Term.meet (ih1 h1) (ih2 h)
    | _ => cases h
  | join a1 a2 ih1 ih2 =>
    cases b with
    | join b1 b2 =>
      simp only [compareTerm] at h
      cases h1 : compareTerm a1 b1 with
      | lt => rw [h1] at h; cases h
      | gt => rw [h1] at h; cases h
      | eq => rw [h1] at h; exact congrArg₂ Term.join (ih1 h1) (ih2 h)
    | _ => cases h
  | not a1 ih1 =>
    cases b with
    | not b1 => exact congrArg Term.not (ih1 h)
    | _ => cases h

/-- `compareTerm` satisfies `LawfulEqCmp`. -/
instance instLawfulEqCmpTerm : Std.LawfulEqCmp compareTerm where
  compare_self {a} := compareTerm_self a
  eq_of_compare := eq_of_compareTerm

private theorem compareTerm_isLE_trans (a b c : Term)
    (hab : (compareTerm a b).isLE = true) (hbc : (compareTerm b c).isLE = true) :
    (compareTerm a c).isLE = true := by
  induction a generalizing b c with
  | var m =>
    cases b with
    | var n =>
      cases c with
      | var k => exact Std.TransCmp.isLE_trans (cmp := compare) hab hbc
      | _ => rfl
    | meet _ _ | join _ _ | not _ =>
      cases c with
      | var _ => simp [compareTerm, Ordering.isLE] at hbc
      | _ => rfl
  | meet a1 a2 ih1 ih2 =>
    cases b with
    | var _ => simp [compareTerm, Ordering.isLE] at hab
    | meet b1 b2 =>
      cases c with
      | var _ => simp [compareTerm, Ordering.isLE] at hbc
      | meet c1 c2 =>
        simp only [compareTerm] at hab hbc ⊢
        refine ordering_then_isLE_trans hab hbc (ih1 b1 c1) ?_ ?_ ?_ (ih2 b2 c2)
        · intro h1 h2
          rw [eq_of_compareTerm h1, eq_of_compareTerm h2, compareTerm_self]
        · intro hlt hle
          have hle' : (compareTerm a1 c1).isLE = true := ih1 b1 c1 (by rw [hlt]; rfl) hle
          cases hc : compareTerm a1 c1 with
          | lt => rfl
          | gt => rw [hc] at hle'; cases hle'
          | eq =>
            have heq := eq_of_compareTerm hc
            subst heq
            rw [compareTerm_eq_swap, hlt] at hle
            cases hle
        · intro hle hlt
          have hle' : (compareTerm a1 c1).isLE = true := ih1 b1 c1 hle (by rw [hlt]; rfl)
          cases hc : compareTerm a1 c1 with
          | lt => rfl
          | gt => rw [hc] at hle'; cases hle'
          | eq =>
            have heq := eq_of_compareTerm hc
            subst heq
            rw [compareTerm_eq_swap, hlt] at hle
            cases hle
      | _ => rfl
    | join _ _ =>
      cases c with
      | var _ | meet _ _ => simp [compareTerm, Ordering.isLE] at hbc
      | _ => rfl
    | not _ =>
      cases c with
      | not _ => rfl
      | _ => simp [compareTerm, Ordering.isLE] at hbc
  | join a1 a2 ih1 ih2 =>
    cases b with
    | var _ | meet _ _ => simp [compareTerm, Ordering.isLE] at hab
    | join b1 b2 =>
      cases c with
      | var _ | meet _ _ => simp [compareTerm, Ordering.isLE] at hbc
      | join c1 c2 =>
        simp only [compareTerm] at hab hbc ⊢
        refine ordering_then_isLE_trans hab hbc (ih1 b1 c1) ?_ ?_ ?_ (ih2 b2 c2)
        · intro h1 h2
          rw [eq_of_compareTerm h1, eq_of_compareTerm h2, compareTerm_self]
        · intro hlt hle
          have hle' : (compareTerm a1 c1).isLE = true := ih1 b1 c1 (by rw [hlt]; rfl) hle
          cases hc : compareTerm a1 c1 with
          | lt => rfl
          | gt => rw [hc] at hle'; cases hle'
          | eq =>
            have heq := eq_of_compareTerm hc
            subst heq
            rw [compareTerm_eq_swap, hlt] at hle
            cases hle
        · intro hle hlt
          have hle' : (compareTerm a1 c1).isLE = true := ih1 b1 c1 hle (by rw [hlt]; rfl)
          cases hc : compareTerm a1 c1 with
          | lt => rfl
          | gt => rw [hc] at hle'; cases hle'
          | eq =>
            have heq := eq_of_compareTerm hc
            subst heq
            rw [compareTerm_eq_swap, hlt] at hle
            cases hle
      | not _ => rfl
    | not _ =>
      cases c with
      | not _ => rfl
      | _ => simp [compareTerm, Ordering.isLE] at hbc
  | not a1 ih1 =>
    cases b with
    | not b1 =>
      cases c with
      | not c1 => exact ih1 b1 c1 hab hbc
      | _ => simp [compareTerm, Ordering.isLE] at hbc
    | _ => simp [compareTerm, Ordering.isLE] at hab

/-- `compareTerm` is a transitive total comparator (`Std.TransCmp`). -/
instance instTransCmpTerm : Std.TransCmp compareTerm where
  isLE_trans {a b c} := compareTerm_isLE_trans a b c

/-- Total structural order on `AnTerm` (`sect:memoization`). -/
@[expose]
def compareAnTerm : AnTerm → AnTerm → Ordering
  | .N, .N => .eq
  | .N, _ => .lt
  | _, .N => .gt
  | .L a, .L b => compareTerm a b
  | .L _, .R _ => .lt
  | .R _, .L _ => .gt
  | .R a, .R b => compareTerm a b

/-- `compareAnTerm` is oriented. -/
instance instOrientedCmpAnTerm : Std.OrientedCmp compareAnTerm where
  eq_swap {a b} := by
    cases a <;> cases b <;>
      first | rfl | exact Std.OrientedCmp.eq_swap (cmp := compareTerm)

/-- `compareAnTerm` satisfies `LawfulEqCmp`. -/
instance instLawfulEqCmpAnTerm : Std.LawfulEqCmp compareAnTerm where
  compare_self {a} := by
    cases a <;> first | rfl | exact Std.ReflCmp.compare_self (cmp := compareTerm)
  eq_of_compare {a b} h := by
    cases a <;> cases b
    · rfl
    · cases h
    · cases h
    · cases h
    · exact congrArg AnTerm.L (Std.LawfulEqCmp.eq_of_compare h)
    · cases h
    · cases h
    · cases h
    · exact congrArg AnTerm.R (Std.LawfulEqCmp.eq_of_compare h)

/-- `compareAnTerm` is a transitive total comparator (`Std.TransCmp`). -/
instance instTransCmpAnTerm : Std.TransCmp compareAnTerm where
  isLE_trans {a b c} hab hbc := by
    cases a <;> cases b <;> cases c <;>
      first
      | rfl
      | (simp [compareAnTerm, Ordering.isLE] at hab; done)
      | (simp [compareAnTerm, Ordering.isLE] at hbc; done)
      | exact Std.TransCmp.isLE_trans (cmp := compareTerm) hab hbc

/-- Total structural order on `Sequent = AnTerm × AnTerm`. -/
@[expose]
def compareSequent : Sequent → Sequent → Ordering :=
  compareLex compareAnTerm compareAnTerm

/-- `compareSequent` is a transitive total comparator (`Std.TransCmp`). -/
instance instTransCmpSequent : Std.TransCmp compareSequent :=
  compareLex_trans

/-- `compareSequent` satisfies `LawfulEqCmp`. -/
instance instLawfulEqCmpSequent : Std.LawfulEqCmp compareSequent :=
  compareLex_lawfulEq

/-! ### Instance 2: Balanced Search Tree Memoization Map (`Std.TreeMap`) -/

/-- Generic `LawfulMemoMap` constructor for Lean's balanced search tree `Std.TreeMap`
given any `Std.TransCmp` + `Std.LawfulEqCmp` comparator on keys. -/
@[expose, implicit_reducible]
def lawfulMemoMapOfTreeMap {K : Type*} (cmp : K → K → Ordering)
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] :
    LawfulMemoMap K (Std.TreeMap K Bool cmp) where
  empty := ∅
  find k m := m[k]?
  update k b m := m.insert k b
  find_empty _ := by exact Std.TreeMap.getElem?_emptyc
  find_update_eq k b m := by
    rw [Std.TreeMap.getElem?_insert]
    simp [Std.ReflCmp.compare_self]
  find_update_ne k k' b m hne := by
    rw [Std.TreeMap.getElem?_insert]
    have hcmp : cmp k k' ≠ .eq := fun heq ↦ hne (Std.LawfulEqCmp.eq_of_compare heq)
    simp [hcmp]

/-- Balanced search-tree memoization map for structural sequents (`sect:memoization`,
`OL+o+m`). -/
abbrev FMapMemo : Type := Std.TreeMap Sequent Bool compareSequent

/-- `FMapMemo` implements `LawfulMemoMap Sequent FMapMemo`. -/
instance instLawfulMemoMapFMap : LawfulMemoMap Sequent FMapMemo :=
  lawfulMemoMapOfTreeMap compareSequent

/-! ### Generic Memoized Orthologic Proof Search (`decideOL_memoGen`) -/

/-- Soundness invariant for a memoization map (`sect:memoization`, `memomap_correct`):
every sequent cached as `some true` is accepted by `decideOL_base` at some fuel. -/
def memomapCorrect {M : Type*} [LawfulMemoMap Sequent M] (m : M) : Prop :=
  ∀ g d : AnTerm, LawfulMemoMap.find (g, d) m = some true →
    ∃ n, decideOL_base n g d = true

/-- The empty memoization map trivially satisfies `memomapCorrect`. -/
theorem memomapCorrect_empty {M : Type*} [LawfulMemoMap Sequent M] :
    memomapCorrect (LawfulMemoMap.empty (K := Sequent) : M) := by
  intro g d h
  rw [LawfulMemoMap.find_empty] at h
  cases h

/-- Updating a sound memoization map with a verified result preserves `memomapCorrect`. -/
theorem memomapCorrect_update {M : Type*} [LawfulMemoMap Sequent M]
    {m : M} (hm : memomapCorrect m) {g d : AnTerm} {b : Bool}
    (hb : b = true → ∃ n, decideOL_base n g d = true) :
    memomapCorrect (LawfulMemoMap.update (g, d) b m) := by
  intro g' d' hfind
  by_cases heq : (g, d) = (g', d')
  · cases heq
    rw [LawfulMemoMap.find_update_eq] at hfind
    exact hb (Option.some.inj hfind)
  · rw [LawfulMemoMap.find_update_ne _ _ _ _ heq] at hfind
    exact hm g' d' hfind

/-- Non-invertible memoized fallback step when neither slot has an invertible outer
connective. -/
@[expose]
def decideOL_memo_nonInv {M : Type*} (rec : AnTerm → AnTerm → M → Bool × M)
    (g d : AnTerm) : M → Bool × M :=
  mor
    (mret (match g, d with
      | .L (.var a), .R (.var b) => a == b
      | .R (.var a), .L (.var b) => a == b
      | _, _ => false))
    (mor
      (match g with
        | .L (.meet a b) => mor (rec (.L a) d) (rec (.L b) d)
        | _ => mret false)
      (mor
        (match d with
          | .R (.join a b) => mor (rec g (.R a)) (rec g (.R b))
          | _ => mret false)
        (mor
          (match d with
            | .L (.meet a b) => mor (rec g (.L a)) (rec g (.L b))
            | _ => mret false)
          (mor
            (match g with
              | .R (.join a b) => mor (rec (.R a) d) (rec (.R b) d)
              | _ => mret false)
            (mor
              (match d with
                | .N => rec g g
                | _ => rec g .N)
              (match g with
                | .N => rec d d
                | _ => rec .N d))))))

/-- Generic state-monadic memoized proof search (`sect:memoization`, parameterized over any
`LawfulMemoMap Sequent M`), combining invertible-rule pruning with memoization lookup/update. -/
@[expose]
def decideOL_memoGen {M : Type*} [LawfulMemoMap Sequent M]
    (fuel : ℕ) (g d : AnTerm) (memo : M) : Bool × M :=
  match LawfulMemoMap.find (g, d) memo with
  | some b => (b, memo)
  | none =>
    match fuel with
    | 0 => (false, memo)
    | n + 1 =>
      let res :=
        match g with
        | .L (.not a) => decideOL_memoGen n (.R a) d memo
        | .R (.not a) => decideOL_memoGen n (.L a) d memo
        | .L (.join a b) =>
          mand (decideOL_memoGen n (.L a) d) (decideOL_memoGen n (.L b) d) memo
        | .R (.meet a b) =>
          mand (decideOL_memoGen n (.R a) d) (decideOL_memoGen n (.R b) d) memo
        | _ =>
          match d with
          | .R (.not a) => decideOL_memoGen n g (.L a) memo
          | .L (.not a) => decideOL_memoGen n g (.R a) memo
          | .R (.meet a b) =>
            mand (decideOL_memoGen n g (.R a)) (decideOL_memoGen n g (.R b)) memo
          | .L (.join a b) =>
            mand (decideOL_memoGen n g (.L a)) (decideOL_memoGen n g (.L b)) memo
          | _ => decideOL_memo_nonInv (decideOL_memoGen n) g d memo
      (res.1, LawfulMemoMap.update (g, d) res.1 res.2)

private theorem decideOL_memo_nonInv_correct {M : Type*} [LawfulMemoMap Sequent M]
    {rec : AnTerm → AnTerm → M → Bool × M}
    (hrec : ∀ g d m, memomapCorrect m →
      memomapCorrect (rec g d m).2 ∧ ((rec g d m).1 = true → Nonempty (OLProof (g, d))))
    (g d : AnTerm) (m : M) (hm : memomapCorrect m) :
    memomapCorrect (decideOL_memo_nonInv rec g d m).2 ∧
    ((decideOL_memo_nonInv rec g d m).1 = true → Nonempty (OLProof (g, d))) := by
  unfold decideOL_memo_nonInv
  apply mor_correct
  · intro m' hm'
    refine ⟨hm', fun h ↦ ?_⟩
    cases g with
    | L t =>
      cases t with
      | var a =>
        cases d with
        | R u =>
          cases u with
          | var b =>
            have hab : a = b := beq_iff_eq.mp h
            subst hab
            exact ⟨.hyp a⟩
          | _ => cases h
        | _ => cases h
      | _ => cases h
    | R t =>
      cases t with
      | var a =>
        cases d with
        | L u =>
          cases u with
          | var b =>
            have hab : a = b := beq_iff_eq.mp h
            subst hab
            exact ⟨.swap (.hyp a)⟩
          | _ => cases h
        | _ => cases h
      | _ => cases h
    | N => cases h
  · intro m1 hm1
    apply mor_correct
    · intro m' hm'
      cases g with
      | L t =>
        cases t with
        | meet a b =>
          exact mor_correct
            (fun m'' hm'' ↦
              let ⟨h1, h2⟩ := hrec _ _ m'' hm''
              ⟨h1, fun ht ↦ let ⟨p⟩ := h2 ht; ⟨.leftAnd1 p⟩⟩)
            (fun m'' hm'' ↦
              let ⟨h1, h2⟩ := hrec _ _ m'' hm''
              ⟨h1, fun ht ↦ let ⟨p⟩ := h2 ht; ⟨.leftAnd2 p⟩⟩)
            hm'
        | _ => exact ⟨hm', fun h ↦ by cases h⟩
      | _ => exact ⟨hm', fun h ↦ by cases h⟩
    · intro m2 hm2
      apply mor_correct
      · intro m' hm'
        cases d with
        | R t =>
          cases t with
          | join a b =>
            exact mor_correct
              (fun m'' hm'' ↦
                let ⟨h1, h2⟩ := hrec _ _ m'' hm''
                ⟨h1, fun ht ↦ let ⟨p⟩ := h2 ht; ⟨.rightOr1 p⟩⟩)
              (fun m'' hm'' ↦
                let ⟨h1, h2⟩ := hrec _ _ m'' hm''
                ⟨h1, fun ht ↦ let ⟨p⟩ := h2 ht; ⟨.rightOr2 p⟩⟩)
              hm'
          | _ => exact ⟨hm', fun h ↦ by cases h⟩
        | _ => exact ⟨hm', fun h ↦ by cases h⟩
      · intro m3 hm3
        apply mor_correct
        · intro m' hm'
          cases d with
          | L t =>
            cases t with
            | meet a b =>
              exact mor_correct
                (fun m'' hm'' ↦ let ⟨h1, h2⟩ := hrec _ _ m'' hm''
                  ⟨h1, fun ht ↦ let ⟨p⟩ := h2 ht; ⟨.swap (.leftAnd1 (.swap p))⟩⟩)
                (fun m'' hm'' ↦ let ⟨h1, h2⟩ := hrec _ _ m'' hm''
                  ⟨h1, fun ht ↦ let ⟨p⟩ := h2 ht; ⟨.swap (.leftAnd2 (.swap p))⟩⟩)
                hm'
            | _ => exact ⟨hm', fun h ↦ by cases h⟩
          | _ => exact ⟨hm', fun h ↦ by cases h⟩
        · intro m4 hm4
          apply mor_correct
          · intro m' hm'
            cases g with
            | R t =>
              cases t with
              | join a b =>
                exact mor_correct
                  (fun m'' hm'' ↦ let ⟨h1, h2⟩ := hrec _ _ m'' hm''
                    ⟨h1, fun ht ↦ let ⟨p⟩ := h2 ht; ⟨.swap (.rightOr1 (.swap p))⟩⟩)
                  (fun m'' hm'' ↦ let ⟨h1, h2⟩ := hrec _ _ m'' hm''
                    ⟨h1, fun ht ↦ let ⟨p⟩ := h2 ht; ⟨.swap (.rightOr2 (.swap p))⟩⟩)
                  hm'
              | _ => exact ⟨hm', fun h ↦ by cases h⟩
            | _ => exact ⟨hm', fun h ↦ by cases h⟩
          · intro m5 hm5
            apply mor_correct
            · intro m' hm'
              cases d with
              | N =>
                let ⟨h1, h2⟩ := hrec g g m' hm'
                exact ⟨h1, fun ht ↦ let ⟨p⟩ := h2 ht; ⟨.contract p⟩⟩
              | L _ | R _ =>
                let ⟨h1, h2⟩ := hrec g .N m' hm'
                exact ⟨h1, fun ht ↦ let ⟨p⟩ := h2 ht; ⟨.weaken p⟩⟩
            · intro m' hm'
              cases g with
              | N =>
                let ⟨h1, h2⟩ := hrec d d m' hm'
                exact ⟨h1, fun ht ↦ let ⟨p⟩ := h2 ht; ⟨.swap (.contract p)⟩⟩
              | L _ | R _ =>
                let ⟨h1, h2⟩ := hrec .N d m' hm'
                exact ⟨h1, fun ht ↦ let ⟨p⟩ := h2 ht; ⟨.swap (.weaken (.swap p))⟩⟩
            · exact hm5
          · exact hm4
        · exact hm3
      · exact hm2
    · exact hm1
  · exact hm

/-- Joint correctness theorem for generic memoized orthologic proof search
(`sect:memoization`, `decideOL_memo_correct`):
preserving `memomapCorrect` and soundness relative to `decideOL_base`. -/
theorem decideOL_memoGen_correct {M : Type*} [LawfulMemoMap Sequent M]
    (n : ℕ) (g d : AnTerm) (l : M) (hl : memomapCorrect l) :
    memomapCorrect (decideOL_memoGen n g d l).2 ∧
    ((decideOL_memoGen n g d l).1 = true → ∃ n0, decideOL_base n0 g d = true) := by
  induction n generalizing g d l with
  | zero =>
    unfold decideOL_memoGen
    cases hfind : LawfulMemoMap.find (g, d) l with
    | none => exact ⟨hl, fun h ↦ by cases h⟩
    | some b =>
      refine ⟨hl, fun hb ↦ ?_⟩
      subst hb
      exact hl g d hfind
  | succ n ih =>
    have ihProof : ∀ g' d' m', memomapCorrect m' →
        memomapCorrect (decideOL_memoGen n g' d' m').2 ∧
        ((decideOL_memoGen n g' d' m').1 = true → Nonempty (OLProof (g', d'))) :=
      fun g' d' m' hm' ↦
        let ⟨h1, h2⟩ := ih g' d' m' hm'
        ⟨h1, fun ht ↦ (exists_decideOL_base_iff_provable g' d').mp (h2 ht)⟩
    unfold decideOL_memoGen
    cases hfind : LawfulMemoMap.find (g, d) l with
    | some b =>
      refine ⟨hl, fun hb ↦ ?_⟩
      subst hb
      exact hl g d hfind
    | none =>
      dsimp only
      suffices hbody :
          ∀ res : Bool × M,
            (memomapCorrect res.2 ∧ (res.1 = true → Nonempty (OLProof (g, d)))) →
            memomapCorrect (LawfulMemoMap.update (g, d) res.1 res.2) ∧
            (res.1 = true → ∃ n0, decideOL_base n0 g d = true) by
        apply hbody
        have hdBranch : ∀ g' d',
            let res :=
              match d' with
              | .R (.not a) => decideOL_memoGen n g' (.L a) l
              | .L (.not a) => decideOL_memoGen n g' (.R a) l
              | .R (.meet a b) =>
                mand (decideOL_memoGen n g' (.R a)) (decideOL_memoGen n g' (.R b)) l
              | .L (.join a b) =>
                mand (decideOL_memoGen n g' (.L a)) (decideOL_memoGen n g' (.L b)) l
              | _ => decideOL_memo_nonInv (decideOL_memoGen n) g' d' l
            memomapCorrect res.2 ∧ (res.1 = true → Nonempty (OLProof (g', d'))) := by
          intro g' d'
          cases d' with
          | N => exact decideOL_memo_nonInv_correct ihProof g' .N l hl
          | R u =>
            cases u with
            | not a =>
              let ⟨h1, h2⟩ := ihProof g' (.L a) l hl
              exact ⟨h1, fun ht ↦ let ⟨p⟩ := h2 ht; ⟨.rightNot p⟩⟩
            | meet a b =>
              let ⟨h1, h2⟩ := mand_correct (ihProof g' (.R a)) (ihProof g' (.R b)) hl
              exact ⟨h1, fun ht ↦ let ⟨⟨pa⟩, ⟨pb⟩⟩ := h2 ht; ⟨.rightAnd pa pb⟩⟩
            | var _ | join _ _ => exact decideOL_memo_nonInv_correct ihProof g' _ l hl
          | L u =>
            cases u with
            | not a =>
              let ⟨h1, h2⟩ := ihProof g' (.R a) l hl
              exact ⟨h1, fun ht ↦ let ⟨p⟩ := h2 ht; ⟨.swap (.leftNot (.swap p))⟩⟩
            | join a b =>
              let ⟨h1, h2⟩ := mand_correct (ihProof g' (.L a)) (ihProof g' (.L b)) hl
              exact ⟨h1, fun ht ↦ let ⟨⟨pa⟩, ⟨pb⟩⟩ := h2 ht;
                ⟨.swap (.leftOr (.swap pa) (.swap pb))⟩⟩
            | var _ | meet _ _ => exact decideOL_memo_nonInv_correct ihProof g' _ l hl
        cases g with
        | N => exact hdBranch .N d
        | L t =>
          cases t with
          | not a =>
            let ⟨h1, h2⟩ := ihProof (.R a) d l hl
            exact ⟨h1, fun ht ↦ let ⟨p⟩ := h2 ht; ⟨.leftNot p⟩⟩
          | join a b =>
            let ⟨h1, h2⟩ := mand_correct (ihProof (.L a) d) (ihProof (.L b) d) hl
            exact ⟨h1, fun ht ↦ let ⟨⟨pa⟩, ⟨pb⟩⟩ := h2 ht; ⟨.leftOr pa pb⟩⟩
          | var _ | meet _ _ => exact hdBranch (.L _) d
        | R t =>
          cases t with
          | not a =>
            let ⟨h1, h2⟩ := ihProof (.L a) d l hl
            exact ⟨h1, fun ht ↦ let ⟨p⟩ := h2 ht; ⟨.swap (.rightNot (.swap p))⟩⟩
          | meet a b =>
            let ⟨h1, h2⟩ := mand_correct (ihProof (.R a) d) (ihProof (.R b) d) hl
            exact ⟨h1, fun ht ↦ let ⟨⟨pa⟩, ⟨pb⟩⟩ := h2 ht;
              ⟨.swap (.rightAnd (.swap pa) (.swap pb))⟩⟩
          | var _ | join _ _ => exact hdBranch (.R _) d
      · rintro res ⟨h1, h2⟩
        have hbase : res.1 = true → ∃ n0, decideOL_base n0 g d = true :=
          fun ht ↦ (exists_decideOL_base_iff_provable g d).mpr (h2 ht)
        exact ⟨memomapCorrect_update h1 hbase, hbase⟩

/-! ### Concrete Memoized Implementations: `decideOL_memo` (List) and `decideOL_fmap` (TreeMap) -/

/-- Association-list memoized proof search (`sect:memoization`, `decideOL_memo`, `OL+o+l`). -/
@[expose]
def decideOL_memo (fuel : ℕ) (g d : AnTerm) (memo : ListMemoMap Sequent) :
    Bool × ListMemoMap Sequent :=
  decideOL_memoGen fuel g d memo

/-- Balanced search-tree memoized proof search (`sect:memoization`, `decideOL_fmap`,
`OL+o+m`). -/
@[expose]
def decideOL_fmap (fuel : ℕ) (g d : AnTerm) (memo : FMapMemo) : Bool × FMapMemo :=
  decideOL_memoGen fuel g d memo

/-- Correctness of list-based memoized proof search (`sect:memoization`). -/
theorem decideOL_memo_correct (n : ℕ) (g d : AnTerm) (l : ListMemoMap Sequent)
    (hl : memomapCorrect l) :
    memomapCorrect (decideOL_memo n g d l).2 ∧
    ((decideOL_memo n g d l).1 = true → ∃ n0, decideOL_base n0 g d = true) :=
  decideOL_memoGen_correct n g d l hl

/-- Correctness of balanced-tree-based memoized proof search (`sect:memoization`,
`decideOL_memo_correct` for `decideOL_fmap`). -/
theorem decideOL_fmap_correct (n : ℕ) (g d : AnTerm) (l : FMapMemo)
    (hl : memomapCorrect l) :
    memomapCorrect (decideOL_fmap n g d l).2 ∧
    ((decideOL_fmap n g d l).1 = true → ∃ n0, decideOL_base n0 g d = true) :=
  decideOL_memoGen_correct n g d l hl

/-- Reflection lemma for ortholattice inequalities using `decideOL_memo`. -/
theorem eval_le_of_decideOL_memo {fuel : ℕ} {s t : Term}
    (h : (decideOL_memo fuel (.L s) (.R t) []).1 = true)
    {α : Type*} [Ortholattice α] (v : ℕ → α) : s.eval v ≤ t.eval v := by
  rcases (decideOL_memo_correct fuel (.L s) (.R t) [] memomapCorrect_empty).2 h with ⟨n0, hn0⟩
  exact eval_le_of_decideOL_base hn0 v

/-- Reflection lemma for ortholattice equalities using `decideOL_memo`. -/
theorem eval_eq_of_decideOL_memo {fuel : ℕ} {s t : Term}
    (h1 : (decideOL_memo fuel (.L s) (.R t) []).1 = true)
    (h2 : (decideOL_memo fuel (.L t) (.R s) []).1 = true)
    {α : Type*} [Ortholattice α] (v : ℕ → α) : s.eval v = t.eval v :=
  le_antisymm (eval_le_of_decideOL_memo h1 v) (eval_le_of_decideOL_memo h2 v)

/-- Reflection lemma for ortholattice inequalities using `decideOL_fmap`. -/
theorem eval_le_of_decideOL_fmap {fuel : ℕ} {s t : Term}
    (h : (decideOL_fmap fuel (.L s) (.R t) ∅).1 = true)
    {α : Type*} [Ortholattice α] (v : ℕ → α) : s.eval v ≤ t.eval v := by
  rcases (decideOL_fmap_correct fuel (.L s) (.R t) ∅ memomapCorrect_empty).2 h with ⟨n0, hn0⟩
  exact eval_le_of_decideOL_base hn0 v

/-- Reflection lemma for ortholattice equalities using `decideOL_fmap`. -/
theorem eval_eq_of_decideOL_fmap {fuel : ℕ} {s t : Term}
    (h1 : (decideOL_fmap fuel (.L s) (.R t) ∅).1 = true)
    (h2 : (decideOL_fmap fuel (.L t) (.R s) ∅).1 = true)
    {α : Type*} [Ortholattice α] (v : ℕ → α) : s.eval v = t.eval v :=
  le_antisymm (eval_le_of_decideOL_fmap h1 v) (eval_le_of_decideOL_fmap h2 v)

/-! ### Quadratic Subformula Bound on the Memoization Table Domain -/

/-- Invariant stating that every cached key in `m` belongs to `sequentsOver S`. -/
def memomapDomainSubterms {M : Type*} [LawfulMemoMap Sequent M]
    (S : Finset Term) (m : M) : Prop :=
  ∀ g d : AnTerm, (LawfulMemoMap.find (g, d) m).isSome = true → (g, d) ∈ sequentsOver S

/-- The empty map trivially has its domain contained in `sequentsOver S`. -/
theorem memomapDomainSubterms_empty {M : Type*} [LawfulMemoMap Sequent M] (S : Finset Term) :
    memomapDomainSubterms S (LawfulMemoMap.empty (K := Sequent) : M) := by
  intro g d h
  rw [LawfulMemoMap.find_empty] at h
  cases h

/-- Every key stored by `decideOL_memoGen` starting from a subformula-bounded map remains
inside `sequentsOver S` (which has exact cardinality `(2 * S.card + 1) ^ 2 = O(n²)` by
`card_sequentsOver`, `sect:memoization`). -/
theorem decideOL_memoGen_domain_subterms {M : Type*} [LawfulMemoMap Sequent M]
    {S : Finset Term} (hS : SubformulaClosed S) (fuel : ℕ) (g d : AnTerm) (m : M)
    (hm : memomapDomainSubterms S m) (hgd : (g, d) ∈ sequentsOver S) :
    memomapDomainSubterms S (decideOL_memoGen fuel g d m).2 := by
  induction fuel generalizing g d m with
  | zero =>
    unfold decideOL_memoGen
    cases LawfulMemoMap.find (g, d) m <;> exact hm
  | succ n ih =>
    unfold decideOL_memoGen
    cases LawfulMemoMap.find (g, d) m with
    | some _ => exact hm
    | none =>
      dsimp only
      have hupd : ∀ res : Bool × M, memomapDomainSubterms S res.2 →
          memomapDomainSubterms S (LawfulMemoMap.update (g, d) res.1 res.2) := by
        intro res hres g' d' hfind
        by_cases heq : (g, d) = (g', d')
        · cases heq; exact hgd
        · rw [LawfulMemoMap.find_update_ne _ _ _ _ heq] at hfind
          exact hres g' d' hfind
      apply hupd
      rcases mem_sequentsOver_iff.mp hgd with ⟨hg, hd⟩
      have hnonInv : ∀ (g' d' : AnTerm) (m' : M), memomapDomainSubterms S m' →
          g'.usesSubterms S → d'.usesSubterms S →
          memomapDomainSubterms S (decideOL_memo_nonInv (decideOL_memoGen n) g' d' m').2 := by
        intro g' d' m' hm' hg' hd'
        unfold decideOL_memo_nonInv
        refine mor_preserves_state (fun _ h ↦ h) (fun m1 hm1 ↦ ?_) hm'
        refine mor_preserves_state (fun m' hm' ↦ ?_) (fun m2 hm2 ↦ ?_) hm1
        · cases g' with
          | L t =>
            cases t with
            | meet a b =>
              have hsub := hS.subterms_subset hg'
              exact mor_preserves_state
                (fun m'' hm'' ↦ ih (.L a) d' m'' hm'' (mem_sequentsOver_iff.mpr
                  ⟨hsub (by simp [Term.mem_subterms_self]), hd'⟩))
                (fun m'' hm'' ↦ ih (.L b) d' m'' hm'' (mem_sequentsOver_iff.mpr
                  ⟨hsub (by simp [Term.mem_subterms_self]), hd'⟩)) hm'
            | _ => exact hm'
          | _ => exact hm'
        · refine mor_preserves_state (fun m' hm' ↦ ?_) (fun m3 hm3 ↦ ?_) hm2
          · cases d' with
            | R t =>
              cases t with
              | join a b =>
                have hsub := hS.subterms_subset hd'
                exact mor_preserves_state
                  (fun m'' hm'' ↦ ih g' (.R a) m'' hm'' (mem_sequentsOver_iff.mpr
                    ⟨hg', hsub (by simp [Term.mem_subterms_self])⟩))
                  (fun m'' hm'' ↦ ih g' (.R b) m'' hm'' (mem_sequentsOver_iff.mpr
                    ⟨hg', hsub (by simp [Term.mem_subterms_self])⟩)) hm'
              | _ => exact hm'
            | _ => exact hm'
          · refine mor_preserves_state (fun m' hm' ↦ ?_) (fun m4 hm4 ↦ ?_) hm3
            · cases d' with
              | L t =>
                cases t with
                | meet a b =>
                  have hsub := hS.subterms_subset hd'
                  exact mor_preserves_state
                    (fun m'' hm'' ↦ ih g' (.L a) m'' hm'' (mem_sequentsOver_iff.mpr
                      ⟨hg', hsub (by simp [Term.mem_subterms_self])⟩))
                    (fun m'' hm'' ↦ ih g' (.L b) m'' hm'' (mem_sequentsOver_iff.mpr
                      ⟨hg', hsub (by simp [Term.mem_subterms_self])⟩)) hm'
                | _ => exact hm'
              | _ => exact hm'
            · refine mor_preserves_state (fun m' hm' ↦ ?_) (fun m5 hm5 ↦ ?_) hm4
              · cases g' with
                | R t =>
                  cases t with
                  | join a b =>
                    have hsub := hS.subterms_subset hg'
                    exact mor_preserves_state
                      (fun m'' hm'' ↦ ih (.R a) d' m'' hm'' (mem_sequentsOver_iff.mpr
                        ⟨hsub (by simp [Term.mem_subterms_self]), hd'⟩))
                      (fun m'' hm'' ↦ ih (.R b) d' m'' hm'' (mem_sequentsOver_iff.mpr
                        ⟨hsub (by simp [Term.mem_subterms_self]), hd'⟩)) hm'
                  | _ => exact hm'
                | _ => exact hm'
              · refine mor_preserves_state (fun m' hm' ↦ ?_) (fun m' hm' ↦ ?_) hm5
                · cases d' with
                  | N => exact ih g' g' m' hm' (mem_sequentsOver_iff.mpr ⟨hg', hg'⟩)
                  | L _ | R _ => exact ih g' .N m' hm' (mem_sequentsOver_iff.mpr ⟨hg', trivial⟩)
                · cases g' with
                  | N => exact ih d' d' m' hm' (mem_sequentsOver_iff.mpr ⟨hd', hd'⟩)
                  | L _ | R _ => exact ih .N d' m' hm' (mem_sequentsOver_iff.mpr ⟨trivial, hd'⟩)
      have hdBranch : ∀ (g' d' : AnTerm), g'.usesSubterms S → d'.usesSubterms S →
          memomapDomainSubterms S
            (match d' with
              | .R (.not a) => decideOL_memoGen n g' (.L a) m
              | .L (.not a) => decideOL_memoGen n g' (.R a) m
              | .R (.meet a b) =>
                mand (decideOL_memoGen n g' (.R a)) (decideOL_memoGen n g' (.R b)) m
              | .L (.join a b) =>
                mand (decideOL_memoGen n g' (.L a)) (decideOL_memoGen n g' (.L b)) m
              | _ => decideOL_memo_nonInv (decideOL_memoGen n) g' d' m).2 := by
        intro g' d' hg' hd'
        cases d' with
        | N => exact hnonInv g' .N m hm hg' hd'
        | R u =>
          cases u with
          | not a =>
            have hsub := hS.subterms_subset hd'
            exact ih g' (.L a) m hm (mem_sequentsOver_iff.mpr
              ⟨hg', hsub (by simp [Term.mem_subterms_self])⟩)
          | meet a b =>
            have hsub := hS.subterms_subset hd'
            exact mand_preserves_state
              (fun m' hm' ↦ ih g' (.R a) m' hm' (mem_sequentsOver_iff.mpr
                ⟨hg', hsub (by simp [Term.mem_subterms_self])⟩))
              (fun m' hm' ↦ ih g' (.R b) m' hm' (mem_sequentsOver_iff.mpr
                ⟨hg', hsub (by simp [Term.mem_subterms_self])⟩)) hm
          | var _ | join _ _ => exact hnonInv g' _ m hm hg' hd'
        | L u =>
          cases u with
          | not a =>
            have hsub := hS.subterms_subset hd'
            exact ih g' (.R a) m hm (mem_sequentsOver_iff.mpr
              ⟨hg', hsub (by simp [Term.mem_subterms_self])⟩)
          | join a b =>
            have hsub := hS.subterms_subset hd'
            exact mand_preserves_state
              (fun m' hm' ↦ ih g' (.L a) m' hm' (mem_sequentsOver_iff.mpr
                ⟨hg', hsub (by simp [Term.mem_subterms_self])⟩))
              (fun m' hm' ↦ ih g' (.L b) m' hm' (mem_sequentsOver_iff.mpr
                ⟨hg', hsub (by simp [Term.mem_subterms_self])⟩)) hm
          | var _ | meet _ _ => exact hnonInv g' _ m hm hg' hd'
      cases g with
      | N => exact hdBranch .N d hg hd
      | L t =>
        cases t with
        | not a =>
          have hsub := hS.subterms_subset hg
          exact ih (.R a) d m hm (mem_sequentsOver_iff.mpr
            ⟨hsub (by simp [Term.mem_subterms_self]), hd⟩)
        | join a b =>
          have hsub := hS.subterms_subset hg
          exact mand_preserves_state
            (fun m' hm' ↦ ih (.L a) d m' hm' (mem_sequentsOver_iff.mpr
              ⟨hsub (by simp [Term.mem_subterms_self]), hd⟩))
            (fun m' hm' ↦ ih (.L b) d m' hm' (mem_sequentsOver_iff.mpr
              ⟨hsub (by simp [Term.mem_subterms_self]), hd⟩)) hm
        | var _ | meet _ _ => exact hdBranch _ d hg hd
      | R t =>
        cases t with
        | not a =>
          have hsub := hS.subterms_subset hg
          exact ih (.L a) d m hm (mem_sequentsOver_iff.mpr
            ⟨hsub (by simp [Term.mem_subterms_self]), hd⟩)
        | meet a b =>
          have hsub := hS.subterms_subset hg
          exact mand_preserves_state
            (fun m' hm' ↦ ih (.R a) d m' hm' (mem_sequentsOver_iff.mpr
              ⟨hsub (by simp [Term.mem_subterms_self]), hd⟩))
            (fun m' hm' ↦ ih (.R b) d m' hm' (mem_sequentsOver_iff.mpr
              ⟨hsub (by simp [Term.mem_subterms_self]), hd⟩)) hm
        | var _ | join _ _ => exact hdBranch _ d hg hd

end Papers.arxiv_2501_09418
