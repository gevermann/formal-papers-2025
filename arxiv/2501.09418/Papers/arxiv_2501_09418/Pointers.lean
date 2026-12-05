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

public import Papers.arxiv_2501_09418.Memoization

/-!
# Simulated Reference Equality and Pointer-Memoized Orthologic Proof Search

This module formalizes Section 6 (`sect:pointers`) of Guilloud and Pit-Claudel
(`arXiv:2501.09418`):
1. Pointer-annotated syntax trees (`TermPointer`, `AnPointer`, `AnTermPointer`),
   forgetful projections (`forgetPointer`, `forgetAnPointer`), and pointer getters
   (`getPointer`, `getAnPointer`, denoted `[[g]]`);
2. Total integer-keyed comparator `compareAnPointerPair` for balanced search trees
   (`PointerMemoMap := Std.TreeMap (AnPointer × AnPointer) Bool compareAnPointerPair`),
   eliminating linear-time structural tree comparisons during memoization lookup;
3. Depth-first preorder pointer assignment (`addPointerAux`, `addPointerSeq`), proved to
   preserve structure (`forgetPointer`), allocate disjoint contiguous intervals of pointers
   in `[1, 1 + g.size + d.size)`, and satisfy injectivity on all subterms;
4. Explicit address-lookup inverse `lookupPointer` over the subterm list (`sect:pointers`),
   proved left- and right-inverse to `getPointer` on all subterms;
5. Pointer-memoized proof search `decideOL_pointers` (`OL+o+m+φ`, `Õ(n²)`), proved jointly
   sound (`decideOL_pointers_correct`) and composed end-to-end (`decideOL_withPointers`) with
   reflection theorems for arbitrary ortholattices.

## Main definitions

- `Papers.arxiv_2501_09418.Pointer`, `TermPointer`, `AnPointer`, `AnTermPointer`:
  Pointer-decorated terms and annotated pointer keys.
- `Papers.arxiv_2501_09418.addPointerAux`, `addPointerSeq`:
  Depth-first preorder pointer assignment.
- `Papers.arxiv_2501_09418.lookupPointer`:
  Address-lookup inverse mapping pointers back to subterms.
- `Papers.arxiv_2501_09418.decideOL_pointers`, `decideOL_withPointers`:
  Pointer-memoized proof search and full end-to-end decision pipeline.

## Main results

- `Papers.arxiv_2501_09418.addPointerSeq_injective`: Preorder pointer assignment assigns
  unique pointers to all subterms of an input sequent.
- `Papers.arxiv_2501_09418.lookupPointer_getPointer` and `getPointer_lookupPointer`:
  Left- and right-inverse laws for address lookup (`sect:pointers`).
- `Papers.arxiv_2501_09418.decideOL_pointers_correct` and `decideOL_withPointers_correct`:
  Soundness of pointer-memoized orthologic proof search (`sect:pointers`).
- `Papers.arxiv_2501_09418.eval_le_of_decideOL_withPointers` and
  `eval_eq_of_decideOL_withPointers`: End-to-end reflection theorems.
-/

public section

namespace Papers.arxiv_2501_09418

/-- Numeric node identifier simulating a memory address (`sect:pointers`).
Preorder traversal allocates strictly positive identifiers starting at `1`. -/
abbrev Pointer : Type := ℕ

/-- Orthologic syntax tree with an explicit `Pointer` identifier stored at every node
(`sect:pointers`, `TermPointer`). -/
inductive TermPointer : Type
  /-- Variable node with pointer identifier. -/
  | varP : ℕ → Pointer → TermPointer
  /-- Meet node with pointer identifier. -/
  | meetP : TermPointer → TermPointer → Pointer → TermPointer
  /-- Join node with pointer identifier. -/
  | joinP : TermPointer → TermPointer → Pointer → TermPointer
  /-- Negation node with pointer identifier. -/
  | notP : TermPointer → Pointer → TermPointer
  deriving DecidableEq, Repr, BEq

/-- Projection forgetting pointer annotations (`sect:pointers`, `ForgetPointer`). -/
@[expose]
def forgetPointer : TermPointer → Term
  | .varP v _ => .var v
  | .meetP a b _ => .meet (forgetPointer a) (forgetPointer b)
  | .joinP a b _ => .join (forgetPointer a) (forgetPointer b)
  | .notP a _ => .not (forgetPointer a)

/-- Root pointer getter (`sect:pointers`, `GetPointer`). -/
@[expose]
def getPointer : TermPointer → ℕ
  | .varP _ p => p
  | .meetP _ _ p => p
  | .joinP _ _ p => p
  | .notP _ p => p

/-- Annotated pointer key (`sect:pointers`, `AnPointer`): `NP`, `LP p`, or `RP p`. -/
inductive AnPointer : Type
  /-- Empty formula pointer key. -/
  | NP : AnPointer
  /-- Left-annotated pointer key. -/
  | LP : Pointer → AnPointer
  /-- Right-annotated pointer key. -/
  | RP : Pointer → AnPointer
  deriving DecidableEq, Repr, BEq

/-- Annotated pointer-decorated term (`sect:pointers`, `AnTermPointer`). -/
inductive AnTermPointer : Type
  /-- Empty formula slot. -/
  | NP : AnTermPointer
  /-- Left-annotated pointer-decorated term. -/
  | LP : TermPointer → AnTermPointer
  /-- Right-annotated pointer-decorated term. -/
  | RP : TermPointer → AnTermPointer
  deriving DecidableEq, Repr, BEq

/-- Forgetful projection from `AnTermPointer` to `AnTerm`. -/
@[expose]
def forgetAnPointer : AnTermPointer → AnTerm
  | .NP => .N
  | .LP t => .L (forgetPointer t)
  | .RP t => .R (forgetPointer t)

/-- Extract the annotated pointer key `[[g]]` of an `AnTermPointer` (`sect:pointers`). -/
@[expose]
def getAnPointer : AnTermPointer → AnPointer
  | .NP => .NP
  | .LP t => .LP (getPointer t)
  | .RP t => .RP (getPointer t)

/-! ### Total Order on `AnPointer` and `AnPointer × AnPointer` -/

/-- Total order on `AnPointer`, comparing only integer pointers (`O(1)` word comparison). -/
@[expose]
def compareAnPointer : AnPointer → AnPointer → Ordering
  | .NP, .NP => .eq
  | .NP, _ => .lt
  | _, .NP => .gt
  | .LP p, .LP q => compare p q
  | .LP _, .RP _ => .lt
  | .RP _, .LP _ => .gt
  | .RP p, .RP q => compare p q

/-- `compareAnPointer` is oriented. -/
instance instOrientedCmpAnPointer : Std.OrientedCmp compareAnPointer where
  eq_swap {a b} := by
    cases a <;> cases b <;>
      first | rfl | exact Std.OrientedCmp.eq_swap (cmp := compare)

/-- `compareAnPointer` satisfies `LawfulEqCmp`. -/
instance instLawfulEqCmpAnPointer : Std.LawfulEqCmp compareAnPointer where
  compare_self {a} := by
    cases a <;> first | rfl | exact Std.ReflCmp.compare_self (cmp := compare)
  eq_of_compare {a b} h := by
    cases a <;> cases b
    · rfl
    · cases h
    · cases h
    · cases h
    · exact congrArg AnPointer.LP (Std.LawfulEqCmp.eq_of_compare (cmp := compare) h)
    · cases h
    · cases h
    · cases h
    · exact congrArg AnPointer.RP (Std.LawfulEqCmp.eq_of_compare (cmp := compare) h)

/-- `compareAnPointer` is transitive (`Std.TransCmp`). -/
instance instTransCmpAnPointer : Std.TransCmp compareAnPointer where
  isLE_trans {a b c} hab hbc := by
    cases a <;> cases b <;> cases c <;>
      first
      | rfl
      | (simp [compareAnPointer, Ordering.isLE] at hab; done)
      | (simp [compareAnPointer, Ordering.isLE] at hbc; done)
      | exact Std.TransCmp.isLE_trans (cmp := compare) hab hbc

/-- Lexicographic comparator on pairs of annotated pointers (`sect:pointers`). -/
@[expose]
def compareAnPointerPair : AnPointer × AnPointer → AnPointer × AnPointer → Ordering :=
  compareLex compareAnPointer compareAnPointer

/-- `compareAnPointerPair` is transitive (`Std.TransCmp`). -/
instance instTransCmpAnPointerPair : Std.TransCmp compareAnPointerPair :=
  compareLex_trans

/-- `compareAnPointerPair` satisfies `LawfulEqCmp`. -/
instance instLawfulEqCmpAnPointerPair : Std.LawfulEqCmp compareAnPointerPair :=
  compareLex_lawfulEq

/-- Balanced search-tree memoization map keyed by pairs of annotated pointers
(`sect:pointers`, `AnPointerPairAVLMap`). -/
abbrev PointerMemoMap : Type := Std.TreeMap (AnPointer × AnPointer) Bool compareAnPointerPair

/-- `PointerMemoMap` implements `LawfulMemoMap (AnPointer × AnPointer) PointerMemoMap`. -/
instance instLawfulMemoMapPointer : LawfulMemoMap (AnPointer × AnPointer) PointerMemoMap :=
  lawfulMemoMapOfTreeMap compareAnPointerPair

/-! ### Subterms, Preorder Pointer Assignment, Injectivity, and Address-Lookup Inverse -/

/-- List of all subterms of a `TermPointer` in depth-first preorder (`sect:pointers`). -/
@[expose]
def TermPointer.subtermsList : TermPointer → List TermPointer
  | t@(.varP _ _) => [t]
  | t@(.meetP a b _) => t :: (a.subtermsList ++ b.subtermsList)
  | t@(.joinP a b _) => t :: (a.subtermsList ++ b.subtermsList)
  | t@(.notP a _) => t :: a.subtermsList

/-- List of all subterms of an `AnTermPointer`. -/
@[expose]
def AnTermPointer.subtermsList : AnTermPointer → List TermPointer
  | .NP => []
  | .LP t => t.subtermsList
  | .RP t => t.subtermsList

/-- Every `TermPointer` belongs to its own subterm list. -/
theorem TermPointer.mem_subtermsList_self (t : TermPointer) : t ∈ t.subtermsList := by
  cases t <;> simp [subtermsList]

/-- Depth-first preorder pointer assignment (`sect:pointers`, `add_pointer`),
returning the pointer-decorated tree together with the next unused pointer. -/
@[expose]
def addPointerAux (t : Term) (next : ℕ) : TermPointer × ℕ :=
  match t with
  | .var v => (.varP v next, next + 1)
  | .meet a b =>
    let r1 := addPointerAux a (next + 1)
    let r2 := addPointerAux b r1.2
    (.meetP r1.1 r2.1 next, r2.2)
  | .join a b =>
    let r1 := addPointerAux a (next + 1)
    let r2 := addPointerAux b r1.2
    (.joinP r1.1 r2.1 next, r2.2)
  | .not a =>
    let r1 := addPointerAux a (next + 1)
    (.notP r1.1 next, r1.2)

/-- Preorder pointer assignment for a single `AnTerm`. -/
@[expose]
def addPointerAnAux (a : AnTerm) (next : ℕ) : AnTermPointer × ℕ :=
  match a with
  | .N => (.NP, next)
  | .L t =>
    let r := addPointerAux t next
    (.LP r.1, r.2)
  | .R t =>
    let r := addPointerAux t next
    (.RP r.1, r.2)

/-- Preorder pointer assignment for an entire sequent `(g, d)`, starting from pointer `1`
and threading the counter across both slots (`sect:pointers`). -/
@[expose]
def addPointerSeq (g d : AnTerm) : AnTermPointer × AnTermPointer :=
  let r1 := addPointerAnAux g 1
  let r2 := addPointerAnAux d r1.2
  (r1.1, r2.1)

/-- `addPointerAux` preserves the underlying `Term` exactly. -/
theorem forgetPointer_addPointerAux (t : Term) (next : ℕ) :
    forgetPointer (addPointerAux t next).1 = t := by
  induction t generalizing next with
  | var _ => rfl
  | meet a b iha ihb =>
    simp only [addPointerAux, forgetPointer, iha, ihb]
  | join a b iha ihb =>
    simp only [addPointerAux, forgetPointer, iha, ihb]
  | not a iha =>
    simp only [addPointerAux, forgetPointer, iha]

/-- `addPointerAux` advances the pointer counter by exactly `t.size`. -/
theorem snd_addPointerAux (t : Term) (next : ℕ) :
    (addPointerAux t next).2 = next + t.size := by
  induction t generalizing next with
  | var _ => rfl
  | meet a b iha ihb =>
    simp only [addPointerAux, Term.size_meet, iha, ihb]
    omega
  | join a b iha ihb =>
    simp only [addPointerAux, Term.size_join, iha, ihb]
    omega
  | not a iha =>
    simp only [addPointerAux, Term.size_not, iha]
    omega

/-- `addPointerAnAux` preserves the underlying `AnTerm` exactly. -/
theorem forgetAnPointer_addPointerAnAux (a : AnTerm) (next : ℕ) :
    forgetAnPointer (addPointerAnAux a next).1 = a := by
  cases a with
  | N => rfl
  | L t => simp only [addPointerAnAux, forgetAnPointer, forgetPointer_addPointerAux]
  | R t => simp only [addPointerAnAux, forgetAnPointer, forgetPointer_addPointerAux]

/-- `addPointerAnAux` advances the pointer counter by exactly `a.size`. -/
theorem snd_addPointerAnAux (a : AnTerm) (next : ℕ) :
    (addPointerAnAux a next).2 = next + a.size := by
  cases a with
  | N => simp [addPointerAnAux]
  | L t => simp [addPointerAnAux, snd_addPointerAux]
  | R t => simp [addPointerAnAux, snd_addPointerAux]

/-- `addPointerSeq` preserves both annotated terms of the input sequent. -/
theorem forgetAnPointer_addPointerSeq (g d : AnTerm) :
    forgetAnPointer (addPointerSeq g d).1 = g ∧ forgetAnPointer (addPointerSeq g d).2 = d :=
  ⟨forgetAnPointer_addPointerAnAux g 1, forgetAnPointer_addPointerAnAux d _⟩

/-- Every subterm of `(addPointerAux t next).1` receives a pointer in `[next, next + t.size)`. -/
theorem addPointerAux_subterm_range (t : Term) (next : ℕ) {u : TermPointer}
    (hu : u ∈ (addPointerAux t next).1.subtermsList) :
    next ≤ getPointer u ∧ getPointer u < next + t.size := by
  induction t generalizing next u with
  | var v =>
    simp only [addPointerAux, TermPointer.subtermsList, List.mem_singleton] at hu
    subst hu
    simp [getPointer]
  | meet a b iha ihb =>
    simp only [addPointerAux, TermPointer.subtermsList, List.mem_cons, List.mem_append] at hu
    have hsz1 : (addPointerAux a (next + 1)).2 = next + 1 + a.size := snd_addPointerAux a _
    rcases hu with rfl | ha | hb
    · simp only [getPointer, Term.size_meet]
      have := a.size_pos
      have := b.size_pos
      omega
    · have := iha (next + 1) ha
      simp only [Term.size_meet]
      omega
    · have := ihb (addPointerAux a (next + 1)).2 hb
      simp only [Term.size_meet, hsz1] at this ⊢
      omega
  | join a b iha ihb =>
    simp only [addPointerAux, TermPointer.subtermsList, List.mem_cons, List.mem_append] at hu
    have hsz1 : (addPointerAux a (next + 1)).2 = next + 1 + a.size := snd_addPointerAux a _
    rcases hu with rfl | ha | hb
    · simp only [getPointer, Term.size_join]
      have := a.size_pos
      have := b.size_pos
      omega
    · have := iha (next + 1) ha
      simp only [Term.size_join]
      omega
    · have := ihb (addPointerAux a (next + 1)).2 hb
      simp only [Term.size_join, hsz1] at this ⊢
      omega
  | not a iha =>
    simp only [addPointerAux, TermPointer.subtermsList, List.mem_cons] at hu
    rcases hu with rfl | ha
    · simp only [getPointer, Term.size_not]
      omega
    · have := iha (next + 1) ha
      simp only [Term.size_not]
      omega

/-- Every subterm of `(addPointerAnAux a next).1` receives a pointer in
`[next, next + a.size)`. -/
theorem addPointerAnAux_subterm_range (a : AnTerm) (next : ℕ) {u : TermPointer}
    (hu : u ∈ (addPointerAnAux a next).1.subtermsList) :
    next ≤ getPointer u ∧ getPointer u < next + a.size := by
  cases a with
  | N => simp [addPointerAnAux, AnTermPointer.subtermsList] at hu
  | L t => exact addPointerAux_subterm_range t next hu
  | R t => exact addPointerAux_subterm_range t next hu

/-- Strict injectivity of `getPointer` on all subterms of `(addPointerAux t next).1`
(`sect:pointers`): the root, left subtree, and right subtree occupy pairwise disjoint
pointer intervals `{next}`, `[next + 1, next1)`, and `[next1, next2)`. -/
theorem addPointerAux_injective (t : Term) (next : ℕ) {u v : TermPointer}
    (hu : u ∈ (addPointerAux t next).1.subtermsList)
    (hv : v ∈ (addPointerAux t next).1.subtermsList)
    (heq : getPointer u = getPointer v) : u = v := by
  induction t generalizing next u v with
  | var _ =>
    simp only [addPointerAux, TermPointer.subtermsList, List.mem_singleton] at hu hv
    rw [hu, hv]
  | meet a b iha ihb =>
    simp only [addPointerAux, TermPointer.subtermsList, List.mem_cons, List.mem_append] at hu hv
    have hsz1 : (addPointerAux a (next + 1)).2 = next + 1 + a.size := snd_addPointerAux a _
    rcases hu with rfl | hua | hub <;> rcases hv with rfl | hva | hvb
    · rfl
    · have h := addPointerAux_subterm_range a (next + 1) hva
      change next = getPointer v at heq; omega
    · have h := addPointerAux_subterm_range b _ hvb
      change next = getPointer v at heq; rw [hsz1] at h; omega
    · have h := addPointerAux_subterm_range a (next + 1) hua
      change getPointer u = next at heq; omega
    · exact iha (next + 1) hua hva heq
    · have h1 := addPointerAux_subterm_range a (next + 1) hua
      have h2 := addPointerAux_subterm_range b _ hvb
      rw [hsz1] at h2; omega
    · have h := addPointerAux_subterm_range b _ hub
      change getPointer u = next at heq; rw [hsz1] at h; omega
    · have h1 := addPointerAux_subterm_range b _ hub
      have h2 := addPointerAux_subterm_range a (next + 1) hva
      rw [hsz1] at h1; omega
    · exact ihb _ hub hvb heq
  | join a b iha ihb =>
    simp only [addPointerAux, TermPointer.subtermsList, List.mem_cons, List.mem_append] at hu hv
    have hsz1 : (addPointerAux a (next + 1)).2 = next + 1 + a.size := snd_addPointerAux a _
    rcases hu with rfl | hua | hub <;> rcases hv with rfl | hva | hvb
    · rfl
    · have h := addPointerAux_subterm_range a (next + 1) hva
      change next = getPointer v at heq; omega
    · have h := addPointerAux_subterm_range b _ hvb
      change next = getPointer v at heq; rw [hsz1] at h; omega
    · have h := addPointerAux_subterm_range a (next + 1) hua
      change getPointer u = next at heq; omega
    · exact iha (next + 1) hua hva heq
    · have h1 := addPointerAux_subterm_range a (next + 1) hua
      have h2 := addPointerAux_subterm_range b _ hvb
      rw [hsz1] at h2; omega
    · have h := addPointerAux_subterm_range b _ hub
      change getPointer u = next at heq; rw [hsz1] at h; omega
    · have h1 := addPointerAux_subterm_range b _ hub
      have h2 := addPointerAux_subterm_range a (next + 1) hva
      rw [hsz1] at h1; omega
    · exact ihb _ hub hvb heq
  | not a iha =>
    simp only [addPointerAux, TermPointer.subtermsList, List.mem_cons] at hu hv
    rcases hu with rfl | hua <;> rcases hv with rfl | hva
    · rfl
    · have h := addPointerAux_subterm_range a (next + 1) hva
      change next = getPointer v at heq; omega
    · have h := addPointerAux_subterm_range a (next + 1) hua
      change getPointer u = next at heq; omega
    · exact iha (next + 1) hua hva heq

private theorem addPointerAnAux_injective (a : AnTerm) (next : ℕ) {u v : TermPointer}
    (hu : u ∈ (addPointerAnAux a next).1.subtermsList)
    (hv : v ∈ (addPointerAnAux a next).1.subtermsList)
    (heq : getPointer u = getPointer v) : u = v := by
  cases a with
  | N => simp [addPointerAnAux, AnTermPointer.subtermsList] at hu
  | L t => exact addPointerAux_injective t next hu hv heq
  | R t => exact addPointerAux_injective t next hu hv heq

/-- Joint pointer range bound for `addPointerSeq g d`: every subterm of either slot receives
a pointer in `[1, 1 + g.size + d.size)` (hence at most `g.size + d.size` distinct pointers,
each representable in `O(log n)` bits, `sect:pointers`). -/
theorem addPointerSeq_subterm_range (g d : AnTerm) {u : TermPointer}
    (hu : u ∈ (addPointerSeq g d).1.subtermsList ++ (addPointerSeq g d).2.subtermsList) :
    1 ≤ getPointer u ∧ getPointer u < 1 + g.size + d.size := by
  simp only [addPointerSeq, List.mem_append] at hu
  have hsz1 : (addPointerAnAux g 1).2 = 1 + g.size := snd_addPointerAnAux g 1
  rcases hu with h1 | h2
  · have := addPointerAnAux_subterm_range g 1 h1
    omega
  · have := addPointerAnAux_subterm_range d (addPointerAnAux g 1).2 h2
    rw [hsz1] at this
    omega

/-- Joint strict injectivity of `getPointer` across all subterms of both slots of
`addPointerSeq g d` (`sect:pointers`). -/
theorem addPointerSeq_injective (g d : AnTerm) {u v : TermPointer}
    (hu : u ∈ (addPointerSeq g d).1.subtermsList ++ (addPointerSeq g d).2.subtermsList)
    (hv : v ∈ (addPointerSeq g d).1.subtermsList ++ (addPointerSeq g d).2.subtermsList)
    (heq : getPointer u = getPointer v) : u = v := by
  simp only [addPointerSeq, List.mem_append] at hu hv
  have hsz1 : (addPointerAnAux g 1).2 = 1 + g.size := snd_addPointerAnAux g 1
  rcases hu with hu1 | hu2 <;> rcases hv with hv1 | hv2
  · exact addPointerAnAux_injective g 1 hu1 hv1 heq
  · have h1 := addPointerAnAux_subterm_range g 1 hu1
    have h2 := addPointerAnAux_subterm_range d (addPointerAnAux g 1).2 hv2
    rw [hsz1] at h2; omega
  · have h1 := addPointerAnAux_subterm_range d (addPointerAnAux g 1).2 hu2
    have h2 := addPointerAnAux_subterm_range g 1 hv1
    rw [hsz1] at h1; omega
  · exact addPointerAnAux_injective d (addPointerAnAux g 1).2 hu2 hv2 heq

/-- Explicit address-lookup inverse (`sect:pointers`): maps a pointer `p` to the first
subterm in the subterm list `l` whose pointer equals `p`. -/
@[expose]
def lookupPointer (l : List TermPointer) (p : Pointer) : Option TermPointer :=
  l.find? (fun u ↦ getPointer u == p)

/-- Right-inverse property of `lookupPointer`: if `lookupPointer l p = some u`, then
`getPointer u = p` and `u ∈ l`. -/
theorem getPointer_lookupPointer {l : List TermPointer} {p : Pointer} {u : TermPointer}
    (h : lookupPointer l p = some u) : getPointer u = p ∧ u ∈ l := by
  unfold lookupPointer at h
  have hpred := List.find?_some h
  have hmem : u ∈ l := List.mem_of_find?_eq_some h
  exact ⟨beq_iff_eq.mp hpred, hmem⟩

/-- Left-inverse property of `lookupPointer`: whenever `getPointer` is injective on `l`,
`lookupPointer l (getPointer u) = some u` for every `u ∈ l` (`sect:pointers`). -/
theorem lookupPointer_getPointer {l : List TermPointer}
    (hinj : ∀ u ∈ l, ∀ v ∈ l, getPointer u = getPointer v → u = v)
    {u : TermPointer} (hu : u ∈ l) :
    lookupPointer l (getPointer u) = some u := by
  unfold lookupPointer
  have hne : (l.find? (fun x ↦ getPointer x == getPointer u)).isSome = true :=
    List.find?_isSome.mpr ⟨u, hu, beq_self_eq_true _⟩
  rcases Option.isSome_iff_exists.mp hne with ⟨v, hv⟩
  have hv_mem : v ∈ l := List.mem_of_find?_eq_some hv
  have hv_pred := List.find?_some hv
  have hv_eq : getPointer v = getPointer u := beq_iff_eq.mp hv_pred
  have hvu : v = u := hinj v hv_mem u hu hv_eq
  rw [hv, hvu]

/-- Lifting an address-lookup function `inv : Pointer → Option TermPointer` to annotated
pointers (`AnPointer → Option AnTermPointer`). -/
@[expose]
def liftAnInv (inv : Pointer → Option TermPointer) : AnPointer → Option AnTermPointer
  | .NP => some .NP
  | .LP p => (inv p).map AnTermPointer.LP
  | .RP p => (inv p).map AnTermPointer.RP

/-- Invariant asserting that `inv` is a left inverse to `getPointer` on all subterms of
an `AnTermPointer` (`sect:pointers`). -/
def AnSubtermsInvertible (inv : Pointer → Option TermPointer) (ap : AnTermPointer) : Prop :=
  ∀ u ∈ ap.subtermsList, inv (getPointer u) = some u

/-- If `AnSubtermsInvertible inv ap`, then `liftAnInv inv (getAnPointer ap) = some ap`. -/
theorem liftAnInv_getAnPointer {inv : Pointer → Option TermPointer} {ap : AnTermPointer}
    (h : AnSubtermsInvertible inv ap) : liftAnInv inv (getAnPointer ap) = some ap := by
  cases ap with
  | NP => rfl
  | LP t =>
    have ht : inv (getPointer t) = some t := h t t.mem_subtermsList_self
    simp [liftAnInv, getAnPointer, ht]
  | RP t =>
    have ht : inv (getPointer t) = some t := h t t.mem_subtermsList_self
    simp [liftAnInv, getAnPointer, ht]

/-- `addPointerSeq g d` satisfies `AnSubtermsInvertible` on both slots with respect to its
explicit subterm-list inverse `lookupPointer` (`sect:pointers`). -/
theorem addPointerSeq_invertible (g d : AnTerm) :
    let gp := (addPointerSeq g d).1
    let dp := (addPointerSeq g d).2
    let inv := lookupPointer (gp.subtermsList ++ dp.subtermsList)
    AnSubtermsInvertible inv gp ∧ AnSubtermsInvertible inv dp := by
  intro gp dp inv
  have hinj : ∀ u ∈ gp.subtermsList ++ dp.subtermsList,
      ∀ v ∈ gp.subtermsList ++ dp.subtermsList, getPointer u = getPointer v → u = v :=
    fun _ hu _ hv heq ↦ addPointerSeq_injective g d hu hv heq
  exact
    ⟨fun u hu ↦ lookupPointer_getPointer hinj (List.mem_append_left _ hu),
     fun u hu ↦ lookupPointer_getPointer hinj (List.mem_append_right _ hu)⟩

private theorem anSubtermsInv_flip_L_R {inv : Pointer → Option TermPointer} {t : TermPointer}
    (h : AnSubtermsInvertible inv (.LP t)) : AnSubtermsInvertible inv (.RP t) :=
  h

private theorem anSubtermsInv_flip_R_L {inv : Pointer → Option TermPointer} {t : TermPointer}
    (h : AnSubtermsInvertible inv (.RP t)) : AnSubtermsInvertible inv (.LP t) :=
  h

private theorem anSubtermsInv_NP (inv : Pointer → Option TermPointer) :
    AnSubtermsInvertible inv .NP :=
  fun _ hu ↦ by cases hu

private theorem anSubtermsInv_meet_left {inv : Pointer → Option TermPointer}
    {a b : TermPointer} {p : Pointer} (h : ∀ u ∈ (TermPointer.meetP a b p).subtermsList,
      inv (getPointer u) = some u) :
    ∀ u ∈ a.subtermsList, inv (getPointer u) = some u :=
  fun u hu ↦ h u (List.mem_cons_of_mem _ (List.mem_append_left _ hu))

private theorem anSubtermsInv_meet_right {inv : Pointer → Option TermPointer}
    {a b : TermPointer} {p : Pointer} (h : ∀ u ∈ (TermPointer.meetP a b p).subtermsList,
      inv (getPointer u) = some u) :
    ∀ u ∈ b.subtermsList, inv (getPointer u) = some u :=
  fun u hu ↦ h u (List.mem_cons_of_mem _ (List.mem_append_right _ hu))

private theorem anSubtermsInv_join_left {inv : Pointer → Option TermPointer}
    {a b : TermPointer} {p : Pointer} (h : ∀ u ∈ (TermPointer.joinP a b p).subtermsList,
      inv (getPointer u) = some u) :
    ∀ u ∈ a.subtermsList, inv (getPointer u) = some u :=
  fun u hu ↦ h u (List.mem_cons_of_mem _ (List.mem_append_left _ hu))

private theorem anSubtermsInv_join_right {inv : Pointer → Option TermPointer}
    {a b : TermPointer} {p : Pointer} (h : ∀ u ∈ (TermPointer.joinP a b p).subtermsList,
      inv (getPointer u) = some u) :
    ∀ u ∈ b.subtermsList, inv (getPointer u) = some u :=
  fun u hu ↦ h u (List.mem_cons_of_mem _ (List.mem_append_right _ hu))

private theorem anSubtermsInv_not {inv : Pointer → Option TermPointer}
    {a : TermPointer} {p : Pointer} (h : ∀ u ∈ (TermPointer.notP a p).subtermsList,
      inv (getPointer u) = some u) :
    ∀ u ∈ a.subtermsList, inv (getPointer u) = some u :=
  fun u hu ↦ h u (List.mem_cons_of_mem _ hu)

/-! ### Pointer-Memoized Proof Search (`decideOL_pointers`, `OL+o+m+φ`) -/

/-- Non-invertible pointer-memoized fallback step when neither slot has an invertible outer
connective. -/
@[expose]
def decideOL_pointers_nonInv
    (rec : AnTermPointer → AnTermPointer → PointerMemoMap → Bool × PointerMemoMap)
    (g d : AnTermPointer) : PointerMemoMap → Bool × PointerMemoMap :=
  mor
    (mret (match g, d with
      | .LP (.varP a _), .RP (.varP b _) => a == b
      | .RP (.varP a _), .LP (.varP b _) => a == b
      | _, _ => false))
    (mor
      (match g with
        | .LP (.meetP a b _) => mor (rec (.LP a) d) (rec (.LP b) d)
        | _ => mret false)
      (mor
        (match d with
          | .RP (.joinP a b _) => mor (rec g (.RP a)) (rec g (.RP b))
          | _ => mret false)
        (mor
          (match d with
            | .LP (.meetP a b _) => mor (rec g (.LP a)) (rec g (.LP b))
            | _ => mret false)
          (mor
            (match g with
              | .RP (.joinP a b _) => mor (rec (.RP a) d) (rec (.RP b) d)
              | _ => mret false)
            (mor
              (match d with
                | .NP => rec g g
                | _ => rec g .NP)
              (match g with
                | .NP => rec d d
                | _ => rec .NP d))))))

/-- Pointer-memoized orthologic proof search (`sect:pointers`, `decideOL_pointers`,
`OL+o+m+φ`, `Õ(n²)`): looks up and stores keys `(getAnPointer g, getAnPointer d)`
(`([[g]], [[d]])`) in `PointerMemoMap`, avoiding linear-time tree comparisons. -/
@[expose]
def decideOL_pointers (fuel : ℕ) (g d : AnTermPointer) (memo : PointerMemoMap) :
    Bool × PointerMemoMap :=
  let key := (getAnPointer g, getAnPointer d)
  match LawfulMemoMap.find key memo with
  | some b => (b, memo)
  | none =>
    match fuel with
    | 0 => (false, memo)
    | n + 1 =>
      let res :=
        match g with
        | .LP (.notP a _) => decideOL_pointers n (.RP a) d memo
        | .RP (.notP a _) => decideOL_pointers n (.LP a) d memo
        | .LP (.joinP a b _) =>
          mand (decideOL_pointers n (.LP a) d) (decideOL_pointers n (.LP b) d) memo
        | .RP (.meetP a b _) =>
          mand (decideOL_pointers n (.RP a) d) (decideOL_pointers n (.RP b) d) memo
        | _ =>
          match d with
          | .RP (.notP a _) => decideOL_pointers n g (.LP a) memo
          | .LP (.notP a _) => decideOL_pointers n g (.RP a) memo
          | .RP (.meetP a b _) =>
            mand (decideOL_pointers n g (.RP a)) (decideOL_pointers n g (.RP b)) memo
          | .LP (.joinP a b _) =>
            mand (decideOL_pointers n g (.LP a)) (decideOL_pointers n g (.LP b)) memo
          | _ => decideOL_pointers_nonInv (decideOL_pointers n) g d memo
      (res.1, LawfulMemoMap.update key res.1 res.2)

/-- Soundness invariant for `PointerMemoMap` relative to an address-lookup inverse `inv`
(`sect:pointers`): every pointer pair `(p1, p2)` cached as `some true` decodes via
`liftAnInv inv` to a provable sequent. -/
def pointerMapCorrect (inv : Pointer → Option TermPointer) (m : PointerMemoMap) : Prop :=
  ∀ p1 p2 : AnPointer, LawfulMemoMap.find (p1, p2) m = some true →
    ∃ g d : AnTermPointer,
      liftAnInv inv p1 = some g ∧ liftAnInv inv p2 = some d ∧
      ∃ n, decideOL_base n (forgetAnPointer g) (forgetAnPointer d) = true

/-- The empty pointer map satisfies `pointerMapCorrect inv` for any `inv`. -/
theorem pointerMapCorrect_empty (inv : Pointer → Option TermPointer) :
    pointerMapCorrect inv (LawfulMemoMap.empty (K := AnPointer × AnPointer) : PointerMemoMap) := by
  intro p1 p2 h
  rw [LawfulMemoMap.find_empty] at h
  cases h

/-- Updating a valid `PointerMemoMap` with a verified result on invertible inputs `(g, d)`
preserves `pointerMapCorrect inv`. -/
theorem pointerMapCorrect_update {inv : Pointer → Option TermPointer}
    {m : PointerMemoMap} (hm : pointerMapCorrect inv m)
    {g d : AnTermPointer} (hg : AnSubtermsInvertible inv g) (hd : AnSubtermsInvertible inv d)
    {b : Bool}
    (hb : b = true → ∃ n, decideOL_base n (forgetAnPointer g) (forgetAnPointer d) = true) :
    pointerMapCorrect inv (LawfulMemoMap.update (getAnPointer g, getAnPointer d) b m) := by
  intro p1 p2 hfind
  by_cases heq : (getAnPointer g, getAnPointer d) = (p1, p2)
  · cases heq
    rw [LawfulMemoMap.find_update_eq] at hfind
    exact ⟨g, d, liftAnInv_getAnPointer hg, liftAnInv_getAnPointer hd,
      hb (Option.some.inj hfind)⟩
  · rw [LawfulMemoMap.find_update_ne _ _ _ _ heq] at hfind
    exact hm p1 p2 hfind

private theorem decideOL_pointers_nonInv_correct (inv : Pointer → Option TermPointer)
    {rec : AnTermPointer → AnTermPointer → PointerMemoMap → Bool × PointerMemoMap}
    (hrec : ∀ g d m, AnSubtermsInvertible inv g → AnSubtermsInvertible inv d →
      pointerMapCorrect inv m →
      pointerMapCorrect inv (rec g d m).2 ∧
      ((rec g d m).1 = true → Nonempty (OLProof (forgetAnPointer g, forgetAnPointer d))))
    (g d : AnTermPointer) (m : PointerMemoMap)
    (hg : AnSubtermsInvertible inv g) (hd : AnSubtermsInvertible inv d)
    (hm : pointerMapCorrect inv m) :
    pointerMapCorrect inv (decideOL_pointers_nonInv rec g d m).2 ∧
    ((decideOL_pointers_nonInv rec g d m).1 = true →
      Nonempty (OLProof (forgetAnPointer g, forgetAnPointer d))) := by
  unfold decideOL_pointers_nonInv
  apply mor_correct
  · intro m' hm'
    refine ⟨hm', fun h ↦ ?_⟩
    cases g with
    | LP t =>
      cases t with
      | varP a _ =>
        cases d with
        | RP u =>
          cases u with
          | varP b _ =>
            have hab : a = b := beq_iff_eq.mp h
            subst hab
            exact ⟨.hyp a⟩
          | _ => cases h
        | _ => cases h
      | _ => cases h
    | RP t =>
      cases t with
      | varP a _ =>
        cases d with
        | LP u =>
          cases u with
          | varP b _ =>
            have hab : a = b := beq_iff_eq.mp h
            subst hab
            exact ⟨.swap (.hyp a)⟩
          | _ => cases h
        | _ => cases h
      | _ => cases h
    | NP => cases h
  · intro m1 hm1
    apply mor_correct
    · intro m' hm'
      cases g with
      | LP t =>
        cases t with
        | meetP a b p =>
          exact mor_correct
            (fun m'' hm'' ↦
              let ⟨h1, h2⟩ := hrec (.LP a) d m'' (anSubtermsInv_meet_left hg) hd hm''
              ⟨h1, fun ht ↦ let ⟨pf⟩ := h2 ht; ⟨.leftAnd1 pf⟩⟩)
            (fun m'' hm'' ↦
              let ⟨h1, h2⟩ := hrec (.LP b) d m'' (anSubtermsInv_meet_right hg) hd hm''
              ⟨h1, fun ht ↦ let ⟨pf⟩ := h2 ht; ⟨.leftAnd2 pf⟩⟩)
            hm'
        | _ => exact ⟨hm', fun h ↦ by cases h⟩
      | _ => exact ⟨hm', fun h ↦ by cases h⟩
    · intro m2 hm2
      apply mor_correct
      · intro m' hm'
        cases d with
        | RP t =>
          cases t with
          | joinP a b p =>
            exact mor_correct
              (fun m'' hm'' ↦
                let ⟨h1, h2⟩ := hrec g (.RP a) m'' hg (anSubtermsInv_join_left hd) hm''
                ⟨h1, fun ht ↦ let ⟨pf⟩ := h2 ht; ⟨.rightOr1 pf⟩⟩)
              (fun m'' hm'' ↦
                let ⟨h1, h2⟩ := hrec g (.RP b) m'' hg (anSubtermsInv_join_right hd) hm''
                ⟨h1, fun ht ↦ let ⟨pf⟩ := h2 ht; ⟨.rightOr2 pf⟩⟩)
              hm'
          | _ => exact ⟨hm', fun h ↦ by cases h⟩
        | _ => exact ⟨hm', fun h ↦ by cases h⟩
      · intro m3 hm3
        apply mor_correct
        · intro m' hm'
          cases d with
          | LP t =>
            cases t with
            | meetP a b p =>
              exact mor_correct
                (fun m'' hm'' ↦
                  let ⟨h1, h2⟩ := hrec g (.LP a) m'' hg (anSubtermsInv_meet_left hd) hm''
                  ⟨h1, fun ht ↦ let ⟨pf⟩ := h2 ht; ⟨.swap (.leftAnd1 (.swap pf))⟩⟩)
                (fun m'' hm'' ↦
                  let ⟨h1, h2⟩ := hrec g (.LP b) m'' hg (anSubtermsInv_meet_right hd) hm''
                  ⟨h1, fun ht ↦ let ⟨pf⟩ := h2 ht; ⟨.swap (.leftAnd2 (.swap pf))⟩⟩)
                hm'
            | _ => exact ⟨hm', fun h ↦ by cases h⟩
          | _ => exact ⟨hm', fun h ↦ by cases h⟩
        · intro m4 hm4
          apply mor_correct
          · intro m' hm'
            cases g with
            | RP t =>
              cases t with
              | joinP a b p =>
                exact mor_correct
                  (fun m'' hm'' ↦
                    let ⟨h1, h2⟩ := hrec (.RP a) d m'' (anSubtermsInv_join_left hg) hd hm''
                    ⟨h1, fun ht ↦ let ⟨pf⟩ := h2 ht; ⟨.swap (.rightOr1 (.swap pf))⟩⟩)
                  (fun m'' hm'' ↦
                    let ⟨h1, h2⟩ := hrec (.RP b) d m'' (anSubtermsInv_join_right hg) hd hm''
                    ⟨h1, fun ht ↦ let ⟨pf⟩ := h2 ht; ⟨.swap (.rightOr2 (.swap pf))⟩⟩)
                  hm'
              | _ => exact ⟨hm', fun h ↦ by cases h⟩
            | _ => exact ⟨hm', fun h ↦ by cases h⟩
          · intro m5 hm5
            apply mor_correct
            · intro m' hm'
              cases d with
              | NP =>
                let ⟨h1, h2⟩ := hrec g g m' hg hg hm'
                exact ⟨h1, fun ht ↦ let ⟨pf⟩ := h2 ht; ⟨.contract pf⟩⟩
              | LP _ | RP _ =>
                let ⟨h1, h2⟩ := hrec g .NP m' hg (anSubtermsInv_NP inv) hm'
                exact ⟨h1, fun ht ↦ let ⟨pf⟩ := h2 ht; ⟨.weaken pf⟩⟩
            · intro m' hm'
              cases g with
              | NP =>
                let ⟨h1, h2⟩ := hrec d d m' hd hd hm'
                exact ⟨h1, fun ht ↦ let ⟨pf⟩ := h2 ht; ⟨.swap (.contract pf)⟩⟩
              | LP _ | RP _ =>
                let ⟨h1, h2⟩ := hrec .NP d m' (anSubtermsInv_NP inv) hd hm'
                exact ⟨h1, fun ht ↦ let ⟨pf⟩ := h2 ht; ⟨.swap (.weaken (.swap pf))⟩⟩
            · exact hm5
          · exact hm4
        · exact hm3
      · exact hm2
    · exact hm1
  · exact hm

/-- Main correctness theorem for pointer-memoized proof search (`sect:pointers`,
`decideOL_pointers`): given an address-lookup inverse `inv` valid on all subterms of `(g, d)`
and a sound `PointerMemoMap`, the updated map remains sound and any `true` output witnesses
provability under `decideOL_base`. -/
theorem decideOL_pointers_correct (inv : Pointer → Option TermPointer)
    (fuel : ℕ) (g d : AnTermPointer) (m : PointerMemoMap)
    (hg : AnSubtermsInvertible inv g) (hd : AnSubtermsInvertible inv d)
    (hm : pointerMapCorrect inv m) :
    pointerMapCorrect inv (decideOL_pointers fuel g d m).2 ∧
    ((decideOL_pointers fuel g d m).1 = true →
      ∃ n0, decideOL_base n0 (forgetAnPointer g) (forgetAnPointer d) = true) := by
  induction fuel generalizing g d m with
  | zero =>
    unfold decideOL_pointers
    dsimp only
    cases hfind : LawfulMemoMap.find (getAnPointer g, getAnPointer d) m with
    | none => exact ⟨hm, fun h ↦ by cases h⟩
    | some b =>
      refine ⟨hm, fun hb ↦ ?_⟩
      subst hb
      rcases hm (getAnPointer g) (getAnPointer d) hfind with ⟨g', d', hg', hd', hbase⟩
      rw [liftAnInv_getAnPointer hg] at hg'
      rw [liftAnInv_getAnPointer hd] at hd'
      cases Option.some.inj hg'
      cases Option.some.inj hd'
      exact hbase
  | succ n ih =>
    have ihProof : ∀ g' d' m', AnSubtermsInvertible inv g' → AnSubtermsInvertible inv d' →
        pointerMapCorrect inv m' →
        pointerMapCorrect inv (decideOL_pointers n g' d' m').2 ∧
        ((decideOL_pointers n g' d' m').1 = true →
          Nonempty (OLProof (forgetAnPointer g', forgetAnPointer d'))) :=
      fun g' d' m' hg' hd' hm' ↦
        let ⟨h1, h2⟩ := ih g' d' m' hg' hd' hm'
        ⟨h1, fun ht ↦ (exists_decideOL_base_iff_provable _ _).mp (h2 ht)⟩
    unfold decideOL_pointers
    dsimp only
    cases hfind : LawfulMemoMap.find (getAnPointer g, getAnPointer d) m with
    | some b =>
      refine ⟨hm, fun hb ↦ ?_⟩
      subst hb
      rcases hm (getAnPointer g) (getAnPointer d) hfind with ⟨g', d', hg', hd', hbase⟩
      rw [liftAnInv_getAnPointer hg] at hg'
      rw [liftAnInv_getAnPointer hd] at hd'
      cases Option.some.inj hg'
      cases Option.some.inj hd'
      exact hbase
    | none =>
      dsimp only
      suffices hbody :
          ∀ res : Bool × PointerMemoMap,
            (pointerMapCorrect inv res.2 ∧
              (res.1 = true → Nonempty (OLProof (forgetAnPointer g, forgetAnPointer d)))) →
            pointerMapCorrect inv
              (LawfulMemoMap.update (getAnPointer g, getAnPointer d) res.1 res.2) ∧
            (res.1 = true →
              ∃ n0, decideOL_base n0 (forgetAnPointer g) (forgetAnPointer d) = true) by
        apply hbody
        have hdBranch : ∀ (g' d' : AnTermPointer),
            AnSubtermsInvertible inv g' → AnSubtermsInvertible inv d' →
            let res :=
              match d' with
              | .RP (.notP a _) => decideOL_pointers n g' (.LP a) m
              | .LP (.notP a _) => decideOL_pointers n g' (.RP a) m
              | .RP (.meetP a b _) =>
                mand (decideOL_pointers n g' (.RP a)) (decideOL_pointers n g' (.RP b)) m
              | .LP (.joinP a b _) =>
                mand (decideOL_pointers n g' (.LP a)) (decideOL_pointers n g' (.LP b)) m
              | _ => decideOL_pointers_nonInv (decideOL_pointers n) g' d' m
            pointerMapCorrect inv res.2 ∧
            (res.1 = true → Nonempty (OLProof (forgetAnPointer g', forgetAnPointer d'))) := by
          intro g' d' hg' hd'
          cases d' with
          | NP => exact decideOL_pointers_nonInv_correct inv ihProof g' .NP m hg' hd' hm
          | RP u =>
            cases u with
            | notP a _ =>
              let ⟨h1, h2⟩ := ihProof g' (.LP a) m hg' (anSubtermsInv_not hd') hm
              exact ⟨h1, fun ht ↦ let ⟨pf⟩ := h2 ht; ⟨.rightNot pf⟩⟩
            | meetP a b _ =>
              let ⟨h1, h2⟩ := mand_correct
                (fun m' hm' ↦ ihProof g' (.RP a) m' hg' (anSubtermsInv_meet_left hd') hm')
                (fun m' hm' ↦ ihProof g' (.RP b) m' hg' (anSubtermsInv_meet_right hd') hm') hm
              exact ⟨h1, fun ht ↦ let ⟨⟨pa⟩, ⟨pb⟩⟩ := h2 ht; ⟨.rightAnd pa pb⟩⟩
            | varP _ _ | joinP _ _ _ =>
              exact decideOL_pointers_nonInv_correct inv ihProof g' _ m hg' hd' hm
          | LP u =>
            cases u with
            | notP a _ =>
              let ⟨h1, h2⟩ := ihProof g' (.RP a) m hg' (anSubtermsInv_not hd') hm
              exact ⟨h1, fun ht ↦ let ⟨pf⟩ := h2 ht; ⟨.swap (.leftNot (.swap pf))⟩⟩
            | joinP a b _ =>
              let ⟨h1, h2⟩ := mand_correct
                (fun m' hm' ↦ ihProof g' (.LP a) m' hg' (anSubtermsInv_join_left hd') hm')
                (fun m' hm' ↦ ihProof g' (.LP b) m' hg' (anSubtermsInv_join_right hd') hm') hm
              exact ⟨h1, fun ht ↦ let ⟨⟨pa⟩, ⟨pb⟩⟩ := h2 ht;
                ⟨.swap (.leftOr (.swap pa) (.swap pb))⟩⟩
            | varP _ _ | meetP _ _ _ =>
              exact decideOL_pointers_nonInv_correct inv ihProof g' _ m hg' hd' hm
        cases g with
        | NP => exact hdBranch .NP d hg hd
        | LP t =>
          cases t with
          | notP a _ =>
            let ⟨h1, h2⟩ := ihProof (.RP a) d m (anSubtermsInv_not hg) hd hm
            exact ⟨h1, fun ht ↦ let ⟨pf⟩ := h2 ht; ⟨.leftNot pf⟩⟩
          | joinP a b _ =>
            let ⟨h1, h2⟩ := mand_correct
              (fun m' hm' ↦ ihProof (.LP a) d m' (anSubtermsInv_join_left hg) hd hm')
              (fun m' hm' ↦ ihProof (.LP b) d m' (anSubtermsInv_join_right hg) hd hm') hm
            exact ⟨h1, fun ht ↦ let ⟨⟨pa⟩, ⟨pb⟩⟩ := h2 ht; ⟨.leftOr pa pb⟩⟩
          | varP _ _ | meetP _ _ _ => exact hdBranch (.LP _) d hg hd
        | RP t =>
          cases t with
          | notP a _ =>
            let ⟨h1, h2⟩ := ihProof (.LP a) d m (anSubtermsInv_not hg) hd hm
            exact ⟨h1, fun ht ↦ let ⟨pf⟩ := h2 ht; ⟨.swap (.rightNot (.swap pf))⟩⟩
          | meetP a b _ =>
            let ⟨h1, h2⟩ := mand_correct
              (fun m' hm' ↦ ihProof (.RP a) d m' (anSubtermsInv_meet_left hg) hd hm')
              (fun m' hm' ↦ ihProof (.RP b) d m' (anSubtermsInv_meet_right hg) hd hm') hm
            exact ⟨h1, fun ht ↦ let ⟨⟨pa⟩, ⟨pb⟩⟩ := h2 ht;
              ⟨.swap (.rightAnd (.swap pa) (.swap pb))⟩⟩
          | varP _ _ | joinP _ _ _ => exact hdBranch (.RP _) d hg hd
      · rintro res ⟨h1, h2⟩
        have hbase : res.1 = true →
            ∃ n0, decideOL_base n0 (forgetAnPointer g) (forgetAnPointer d) = true :=
          fun ht ↦ (exists_decideOL_base_iff_provable _ _).mpr (h2 ht)
        exact ⟨pointerMapCorrect_update h1 hg hd hbase, hbase⟩

/-- End-to-end pointer-memoized orthologic decision procedure (`sect:pointers`,
`solve_OL_pointers` / `OL+o+m+φ`): assigns preorder pointers to `(g, d)` and runs
`decideOL_pointers` from an empty `PointerMemoMap`. -/
@[expose]
def decideOL_withPointers (fuel : ℕ) (g d : AnTerm) : Bool :=
  let (gp, dp) := addPointerSeq g d
  (decideOL_pointers fuel gp dp (LawfulMemoMap.empty (K := AnPointer × AnPointer))).1

/-- End-to-end soundness of `decideOL_withPointers` relative to `decideOL_base` and
`OLProof` (`sect:pointers`). -/
theorem decideOL_withPointers_correct (fuel : ℕ) (g d : AnTerm)
    (h : decideOL_withPointers fuel g d = true) :
    Nonempty (OLProof (g, d)) := by
  unfold decideOL_withPointers at h
  rcases addPointerSeq_invertible g d with ⟨hg, hd⟩
  have hcor := (decideOL_pointers_correct _ fuel (addPointerSeq g d).1 (addPointerSeq g d).2
    (LawfulMemoMap.empty (K := AnPointer × AnPointer)) hg hd (pointerMapCorrect_empty _)).2 h
  rcases forgetAnPointer_addPointerSeq g d with ⟨hfg, hfd⟩
  rw [hfg, hfd] at hcor
  exact (exists_decideOL_base_iff_provable g d).mp hcor

/-- Reflection theorem for ortholattice inequalities using the quadratic pointer-memoized
decision procedure `decideOL_withPointers` (`sect:pointers`, `solve_OL_pointers`). -/
theorem eval_le_of_decideOL_withPointers {fuel : ℕ} {s t : Term}
    (h : decideOL_withPointers fuel (.L s) (.R t) = true)
    {α : Type*} [Ortholattice α] (v : ℕ → α) : s.eval v ≤ t.eval v := by
  rcases decideOL_withPointers_correct fuel (.L s) (.R t) h with ⟨p⟩
  exact p.sound_le v

/-- Reflection theorem for ortholattice equalities using `decideOL_withPointers`
(`sect:pointers`, `solve_OL_pointers`). -/
theorem eval_eq_of_decideOL_withPointers {fuel : ℕ} {s t : Term}
    (h1 : decideOL_withPointers fuel (.L s) (.R t) = true)
    (h2 : decideOL_withPointers fuel (.L t) (.R s) = true)
    {α : Type*} [Ortholattice α] (v : ℕ → α) : s.eval v = t.eval v :=
  le_antisymm (eval_le_of_decideOL_withPointers h1 v) (eval_le_of_decideOL_withPointers h2 v)

end Papers.arxiv_2501_09418
