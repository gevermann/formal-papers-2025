module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bertrand Meyer, "The nature of loops in
   programming", arXiv:2504.08126, https://arxiv.org/abs/2504.08126. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2504_08126.Defs
public import Papers.arxiv_2504_08126.Theory

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Catalog of Noetherian Relations and Combinators (Section 4)

This module formalizes every combinator and relation in Section 4 of Bertrand Meyer, *"The
nature of loops in programming"* (`arXiv:2504.08126`):

- Combinators: `[COMPOSE]` (repaired in `Theory.lean`), `[CLOSURE]`, `[SUBREL]`, `[RESTRICT]`,
  `[INDUCED]`, `[PROJECTION]`, `[INVERSE]`.
- Graphs and trees: `[ACYCLIC]`, `[ACYCLIC']`, `[PARENT]`, `[ANCESTOR]`, `[CHILD]`,
  `[DESCENDANT]` (with counterexample to the literal swapped prose of `[PARENT]` on an infinite
  ray tree, and sharp repairs consistent with the paper's §4 naming convention).
- Finite sets: `[SUPSET]`, `[SUBSET]`.
- Numbers: `[SUCCESSOR]`, `[INTGREATER]`, `[PREDECESSOR]`, `[INTLESSER]`, `[INTDIFF]`,
  `[INTSUM]`, `[MAXINT]`, `[MININT]`.
- Finite integer intervals (`IntInterval`): `[SUPINTERVAL]`, `[SUBINTERVAL]` (with counterexamples
  to the literal disjunction formulas lacking the containment conjunct, plus sharp repairs),
  `[INTERVAL]` (with counterexample on singleton vs. empty intervals and repaired length order),
  `[INTERVAL']`, `[INTERVALSUPSET]`, `[INTERVALSUBSET]`, and `[INTERVALMAX]`.
-/

public section

namespace Papers.arxiv_2504_08126

universe u v

/-! ### General combinators (`[CLOSURE]`, `[SUBREL]`, `[RESTRICT]`, `[INDUCED]`, `[PROJECTION]`,
`[INVERSE]`) -/

/-- `[CLOSURE]` (§4): the transitive closure of a Noetherian relation is a Noetherian strict
order. -/
theorem isNoetherianOrder_closure {α : Type u} {r : α → α → Prop} (hr : IsNoetherian r) :
    IsNoetherianOrder (Relation.TransGen r) :=
  isNoetherianOrder_transGen hr

/-- `[SUBREL]` (§4): any subrelation of a Noetherian relation is Noetherian. -/
theorem isNoetherian_subrel {α : Type u} {r r' : α → α → Prop}
    (hr : IsNoetherian r) (hle : r' ≤ r) : IsNoetherian r' :=
  hr.of_le hle

/-- A subrelation of a Noetherian order need not be a strict order (§4, `[SUBREL]`). -/
theorem subrel_not_order_witness :
    ∃ r' : Fin 3 → Fin 3 → Prop,
      r' ≤ ((· > ·) : Fin 3 → Fin 3 → Prop) ∧ IsNoetherian r' ∧ ¬ IsNoetherianOrder r' := by
  let r' : Fin 3 → Fin 3 → Prop := fun a b ↦ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
  have hle : r' ≤ ((· > ·) : Fin 3 → Fin 3 → Prop) := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  have hgt : IsNoetherian ((· > ·) : Fin 3 → Fin 3 → Prop) :=
    WellFounded.onFun (f := Fin.val) Nat.lt_wfRel.wf
  refine ⟨r', hle, isNoetherian_subrel hgt hle, ?_⟩
  intro hord
  have h20 : r' 2 0 := hord.strict.trans 2 1 0 (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
  rcases h20 with ⟨_, h01⟩ | ⟨h21, _⟩
  · exact absurd h01 (by decide)
  · exact absurd h21 (by decide)

/-- `[RESTRICT]` (§4): domain restriction `C : r` of a Noetherian relation is Noetherian. -/
theorem isNoetherian_restrict {α : Type u} (C : Set α) {r : α → α → Prop} (hr : IsNoetherian r) :
    IsNoetherian (domRestrict C r) :=
  isNoetherian_subrel hr (domRestrict_le C r)

/-- Stronger than the §4 remark on `[RESTRICT]`: domain restriction `C : r` always preserves
being a Noetherian strict order. -/
theorem isNoetherianOrder_restrict {α : Type u} (C : Set α) {r : α → α → Prop}
    (hr : IsNoetherianOrder r) : IsNoetherianOrder (domRestrict C r) := by
  rw [isNoetherianOrder_iff]
  refine ⟨{ irrefl := fun a ha ↦ hr.strict.irrefl a (domRestrict_iff.mp ha).2
            trans := fun a b c hab hbc ↦ domRestrict_iff.mpr
              ⟨(domRestrict_iff.mp hab).1,
                hr.strict.trans a b c (domRestrict_iff.mp hab).2 (domRestrict_iff.mp hbc).2⟩ },
    isNoetherian_restrict C hr.noetherian⟩

/-- `[INDUCED]` (§4): pulling back a Noetherian relation along any function `f : α → β` yields a
Noetherian relation. -/
theorem isNoetherian_induced {α : Type u} {β : Type v} {r : β → β → Prop}
    (hr : IsNoetherian r) (f : α → β) : IsNoetherian (Function.onFun r f) :=
  InvImage.wf f hr

/-- `[INDUCED]` preserves being a Noetherian strict order (§4). -/
theorem isNoetherianOrder_induced {α : Type u} {β : Type v} {r : β → β → Prop}
    (hr : IsNoetherianOrder r) (f : α → β) : IsNoetherianOrder (Function.onFun r f) := by
  rw [isNoetherianOrder_iff]
  exact ⟨{ irrefl := fun a ha ↦ hr.strict.irrefl (f a) ha
           trans := fun a b c hab hbc ↦ hr.strict.trans (f a) (f b) (f c) hab hbc },
    isNoetherian_induced hr.noetherian f⟩

/-- `[PROJECTION]` (§4, first coordinate): a Noetherian relation on `α` induces one on `α × β`. -/
theorem isNoetherian_proj_fst {α : Type u} {β : Type v} {r : α → α → Prop} (hr : IsNoetherian r) :
    IsNoetherian (fun p q : α × β ↦ r p.1 q.1) :=
  isNoetherian_induced hr Prod.fst

/-- `[PROJECTION]` (§4, second coordinate): a Noetherian relation on `β` induces one on `α × β`.
-/
theorem isNoetherian_proj_snd {α : Type u} {β : Type v} {r : β → β → Prop} (hr : IsNoetherian r) :
    IsNoetherian (fun p q : α × β ↦ r p.2 q.2) :=
  isNoetherian_induced hr Prod.snd

/-- `[PROJECTION]` (§4, general Cartesian product): a Noetherian order on component `i` induces a
Noetherian order on `∀ j, X j`. -/
theorem isNoetherianOrder_proj_pi {ι : Type u} {X : ι → Type v} (i : ι)
    {r : X i → X i → Prop} (hr : IsNoetherianOrder r) :
    IsNoetherianOrder (fun x y : ∀ j, X j ↦ r (x i) (y i)) :=
  isNoetherianOrder_induced hr (fun x : ∀ j, X j ↦ x i)

/-- Helper: an acyclic relation with finite domain is Noetherian. -/
theorem isNoetherian_of_acyclic_of_finite_dom {α : Type u} {r : α → α → Prop}
    (hacyc : Relation.Acyclic r) (hfin : (Relation.dom r).Finite) : IsNoetherian r := by
  rw [isNoetherian_iff_no_infinite_chain]
  intro f hf
  have hmem : ∀ n, f n ∈ Relation.dom r := fun n ↦ ⟨f (n + 1), hf n⟩
  have _ : Finite (Relation.dom r) := hfin.to_subtype
  obtain ⟨i, j, hij_ne, hij_eq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ (⟨f n, hmem n⟩ : Relation.dom r))
  have hfij : f i = f j := congrArg Subtype.val hij_eq
  have hsteps : ∀ a b, a < b → Relation.TransGen r (f a) (f b) := by
    intro a b hab
    induction b with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
      · exact Relation.TransGen.single (hf a)
      · exact Relation.TransGen.tail (ih hlt) (hf k)
  rcases lt_or_gt_of_ne hij_ne with hlt | hgt
  · have hcyc := hsteps i j hlt
    rw [hfij] at hcyc
    exact hacyc.irrefl (f j) hcyc
  · have hcyc := hsteps j i hgt
    rw [← hfij] at hcyc
    exact hacyc.irrefl (f i) hcyc

/-- `[INVERSE]` (§4): the inverse of a Noetherian relation on a finite type is Noetherian. -/
theorem isNoetherian_inverse {α : Type u} [Finite α] {r : α → α → Prop} (hr : IsNoetherian r) :
    IsNoetherian (Function.swap r) := by
  have hacyc : Relation.Acyclic (Function.swap r) := by
    constructor
    intro a h
    have h' : Relation.TransGen r a a := Relation.transGen_swap.mp h
    exact hr.acyclic.irrefl a h'
  exact isNoetherian_of_acyclic_of_finite_dom hacyc (Set.toFinite _)

/-- `[INVERSE]` preserves being a Noetherian strict order on a finite type (§4). -/
theorem isNoetherianOrder_inverse {α : Type u} [Finite α] {r : α → α → Prop}
    (hr : IsNoetherianOrder r) : IsNoetherianOrder (Function.swap r) := by
  rw [isNoetherianOrder_iff]
  exact ⟨{ irrefl := fun a ha ↦ hr.strict.irrefl a ha
           trans := fun a b c hab hbc ↦ hr.strict.trans c b a hbc hab },
    isNoetherian_inverse hr.noetherian⟩

/-- Finiteness is essential in `[INVERSE]`: `>` on `ℕ` is Noetherian, whereas its inverse `<` on
`ℕ` is not. -/
theorem not_isNoetherian_inverse_nat_gt :
    IsNoetherian ((· > ·) : ℕ → ℕ → Prop) ∧
    ¬ IsNoetherian (Function.swap ((· > ·) : ℕ → ℕ → Prop)) := by
  refine ⟨Nat.lt_wfRel.wf, ?_⟩
  rw [isNoetherian_iff_no_infinite_chain]
  push Not
  exact ⟨fun n ↦ n, fun n ↦ Nat.lt_succ_self n⟩

/-! ### Graphs, trees, and forests (`[ACYCLIC]`, `[ACYCLIC']`, `[PARENT]`, `[ANCESTOR]`,
`[CHILD]`, `[DESCENDANT]`) -/

/-- `[ACYCLIC]` (§4): the edge relation of an acyclic digraph with finitely many edges is
Noetherian (even if the vertex set `V` is infinite). -/
theorem isNoetherian_acyclic_finite_edges {V : Type u} (G : Digraph V)
    (hacyc : Relation.Acyclic G.Adj) (hfin : {p : V × V | G.Adj p.1 p.2}.Finite) :
    IsNoetherian G.Adj := by
  have hdom : (Relation.dom G.Adj).Finite := by
    have hsub : Relation.dom G.Adj ⊆ Prod.fst '' {p : V × V | G.Adj p.1 p.2} := by
      rintro a ⟨b, hab⟩
      exact ⟨(a, b), hab, rfl⟩
    exact (hfin.image Prod.fst).subset hsub
  exact isNoetherian_of_acyclic_of_finite_dom hacyc hdom

/-- `[ACYCLIC]` (§4) for a finite vertex set: any acyclic digraph on a finite type has Noetherian
adjacency. -/
theorem isNoetherian_acyclic_finite {V : Type u} [Finite V] (G : Digraph V)
    (hacyc : Relation.Acyclic G.Adj) : IsNoetherian G.Adj :=
  isNoetherian_of_acyclic_of_finite_dom hacyc (Set.toFinite _)

/-- Consequence of `[ACYCLIC]` (§4): any strict order on a finite type (or with finitely many
related pairs) is a Noetherian order. -/
theorem isNoetherianOrder_of_strictOrder_finite_pairs {α : Type u} {r : α → α → Prop}
    (hs : IsStrictOrder α r) (hfin : {p : α × α | r p.1 p.2}.Finite) :
    IsNoetherianOrder r := by
  have hacyc : Relation.Acyclic r := by
    constructor
    intro a h
    have hrr : ∀ {x y}, Relation.TransGen r x y → r x y := by
      intro x y hxy
      induction hxy with
      | single h => exact h
      | tail _ hstep ih => exact hs.trans _ _ _ ih hstep
    exact hs.irrefl a (hrr h)
  rw [isNoetherianOrder_iff]
  exact ⟨hs, isNoetherian_acyclic_finite_edges ⟨r⟩ hacyc hfin⟩

/-- `[ACYCLIC']` (§4): the reversed edge relation of an acyclic digraph with finitely many edges
is Noetherian. -/
theorem isNoetherian_acyclic_inv_finite_edges {V : Type u} (G : Digraph V)
    (hacyc : Relation.Acyclic G.Adj) (hfin : {p : V × V | G.Adj p.1 p.2}.Finite) :
    IsNoetherian (Function.swap G.Adj) := by
  have hacyc' : Relation.Acyclic (Function.swap G.Adj) :=
    ⟨fun a h ↦ hacyc.irrefl a (Relation.transGen_swap.mp h)⟩
  have hdom : (Relation.dom (Function.swap G.Adj)).Finite := by
    have hsub : Relation.dom (Function.swap G.Adj) ⊆
        Prod.snd '' {p : V × V | G.Adj p.1 p.2} := by
      rintro a ⟨b, hba⟩
      exact ⟨(b, a), hba, rfl⟩
    exact (hfin.image Prod.snd).subset hsub
  exact isNoetherian_of_acyclic_of_finite_dom hacyc' hdom

/-- A rooted forest (possibly infinite in both branching and depth): every vertex has an optional
parent and a well-defined finite distance `depth` to a root. -/
@[ext]
structure RootedForest (V : Type u) where
  /-- The parent pointer (`none` at roots). -/
  parent : V → Option V
  /-- Distance to a root (`0` at roots, `depth parent + 1` at non-roots). -/
  depth : V → ℕ
  /-- Roots have depth `0`. -/
  depth_root : ∀ v, parent v = none → depth v = 0
  /-- Every non-root has depth strictly one greater than its parent. -/
  depth_parent : ∀ v p, parent v = some p → depth v = depth p + 1

namespace RootedForest

/-- `[PARENT]` (§4, repaired to match the §4 naming convention): `parentRel F a b` holds when `b`
is the parent of `a` (moving upward toward the root). -/
def parentRel {V : Type u} (F : RootedForest V) (a b : V) : Prop :=
  F.parent a = some b

/-- `[ANCESTOR]` (§4): transitive closure of `[PARENT]`. -/
def ancestorRel {V : Type u} (F : RootedForest V) : V → V → Prop :=
  Relation.TransGen F.parentRel

/-- `[CHILD]` (§4, repaired to match the §4 naming convention): `childRel F a b` holds when `b` is
a child of `a` (i.e. `a` is the parent of `b`), the inverse of `[PARENT]`. -/
def childRel {V : Type u} (F : RootedForest V) (a b : V) : Prop :=
  F.parent b = some a

/-- `[DESCENDANT]` (§4): transitive closure of `[CHILD]`. -/
def descendantRel {V : Type u} (F : RootedForest V) : V → V → Prop :=
  Relation.TransGen F.childRel

/-- `[PARENT]` is Noetherian on any rooted tree or forest (even of infinite depth and infinite
branching) (§4). -/
theorem isNoetherian_parentRel {V : Type u} (F : RootedForest V) : IsNoetherian F.parentRel := by
  have hgt : IsNoetherian (Function.onFun ((· > ·) : ℕ → ℕ → Prop) F.depth) :=
    isNoetherian_induced Nat.lt_wfRel.wf F.depth
  refine isNoetherian_subrel hgt ?_
  intro a b hab
  have := F.depth_parent a b hab
  change F.depth a > F.depth b
  omega

/-- `[ANCESTOR]` is a Noetherian strict order on any rooted tree or forest (§4). -/
theorem isNoetherianOrder_ancestorRel {V : Type u} (F : RootedForest V) :
    IsNoetherianOrder F.ancestorRel :=
  isNoetherianOrder_closure F.isNoetherian_parentRel

/-- `[CHILD]` is Noetherian on any finite-depth rooted tree or forest (nodes may still have
infinitely many children) (§4). -/
theorem isNoetherian_childRel {V : Type u} (F : RootedForest V) {D : ℕ}
    (hdepth : ∀ v, F.depth v ≤ D) : IsNoetherian F.childRel := by
  have hgt : IsNoetherian (Function.onFun ((· > ·) : ℕ → ℕ → Prop) (fun v ↦ D - F.depth v)) :=
    isNoetherian_induced Nat.lt_wfRel.wf (fun v ↦ D - F.depth v)
  refine isNoetherian_subrel hgt ?_
  intro a b hab
  have hp := F.depth_parent b a hab
  have ha := hdepth a
  have hb := hdepth b
  change D - F.depth a > D - F.depth b
  omega

/-- `[DESCENDANT]` is a Noetherian strict order on any finite-depth rooted tree or forest (§4). -/
theorem isNoetherianOrder_descendantRel {V : Type u} (F : RootedForest V) {D : ℕ}
    (hdepth : ∀ v, F.depth v ≤ D) : IsNoetherianOrder F.descendantRel :=
  isNoetherianOrder_closure (F.isNoetherian_childRel hdepth)

/-- `[DESCENDANT]` is the inverse of `[ANCESTOR]` (§4). -/
theorem descendantRel_eq_swap_ancestorRel {V : Type u} (F : RootedForest V) :
    F.descendantRel = Function.swap F.ancestorRel := by
  ext a b
  exact Relation.transGen_swap

/-- Counterexample refuting the literal swapped prose of `[PARENT]` in §4 ("`a` is the parent of
`a'` in a tree, not necessarily finite"): on the infinite ray tree on `ℕ` (`parent 0 = none`,
`parent (n + 1) = some n`), moving parent-to-child (`childRel`) has the infinite chain
`0, 1, 2, ...` and is not Noetherian, whereas `parentRel` is Noetherian. -/
theorem not_isNoetherian_childRel_infinite_tree :
    ∃ F : RootedForest ℕ, IsNoetherian F.parentRel ∧ ¬ IsNoetherian F.childRel := by
  let F : RootedForest ℕ := {
    parent := fun n ↦ match n with | 0 => none | k + 1 => some k
    depth := id
    depth_root := fun v hv ↦ by cases v <;> simp at hv ⊢
    depth_parent := fun v p hp ↦ by
      cases v with
      | zero => simp at hp
      | succ k =>
        injection hp with hkp
        subst hkp
        rfl
  }
  refine ⟨F, F.isNoetherian_parentRel, ?_⟩
  rw [isNoetherian_iff_no_infinite_chain]
  push Not
  exact ⟨fun n ↦ n, fun _ ↦ rfl⟩

end RootedForest

/-! ### Finite sets (`[SUPSET]`, `[SUBSET]`) -/

/-- `[SUPSET]` (§4): strict superset `⊃` on `Finset α` is a Noetherian strict order (for any type
`α`, finite or infinite). -/
theorem isNoetherianOrder_supset {α : Type u} :
    IsNoetherianOrder (fun s t : Finset α ↦ t ⊂ s) := by
  rw [isNoetherianOrder_iff]
  refine ⟨{ irrefl := fun _ h ↦ ssubset_irrefl _ h
            trans := fun _ _ _ h₁ h₂ ↦ ssubset_trans h₂ h₁ }, ?_⟩
  have hgt : IsNoetherian (Function.onFun ((· > ·) : ℕ → ℕ → Prop) (@Finset.card α)) :=
    isNoetherian_induced Nat.lt_wfRel.wf (@Finset.card α)
  exact isNoetherian_subrel hgt fun _ _ h ↦ Finset.card_lt_card h

/-- `[SUBSET]` (§4): strict subset `⊂` on `Finset α` for a finite ground type `α` is a Noetherian
strict order. -/
theorem isNoetherianOrder_subset {α : Type u} [Finite α] :
    IsNoetherianOrder (fun s t : Finset α ↦ s ⊂ t) := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  exact isNoetherianOrder_inverse (α := Finset α) isNoetherianOrder_supset

/-- Finiteness of the ambient set is essential in `[SUBSET]`: `⊂` on `Finset ℕ` has the infinite
chain `∅ ⊂ {0} ⊂ {0, 1} ⊂ ...`. -/
theorem not_isNoetherian_subset_nat :
    ¬ IsNoetherian (fun s t : Finset ℕ ↦ s ⊂ t) := by
  rw [isNoetherian_iff_no_infinite_chain]
  push Not
  refine ⟨Finset.range, fun n ↦ ?_⟩
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.range_mono (Nat.le_succ n), fun h ↦ ?_⟩
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  rw [← h, Finset.mem_range] at hmem
  exact Nat.lt_irrefl n hmem

/-! ### Numbers (`[SUCCESSOR]`, `[INTGREATER]`, `[PREDECESSOR]`, `[INTLESSER]`, `[INTDIFF]`,
`[INTSUM]`, `[MAXINT]`, `[MININT]`) -/

/-- `[SUCCESSOR]` (§4): the unit-decrement step relation `a = a' + 1` on `ℕ` is Noetherian. -/
theorem isNoetherian_nat_succ_step : IsNoetherian (fun a b : ℕ ↦ a = b + 1) := by
  have hgt : IsNoetherian ((· > ·) : ℕ → ℕ → Prop) := Nat.lt_wfRel.wf
  exact isNoetherian_subrel hgt fun _ _ h ↦ by omega

/-- `[INTGREATER]` (§4): `>` on `ℕ` is a Noetherian strict order and equals the transitive
closure of `a = a' + 1`. -/
theorem isNoetherianOrder_intGreater :
    IsNoetherianOrder ((· > ·) : ℕ → ℕ → Prop) ∧
    Relation.TransGen (fun a b : ℕ ↦ a = b + 1) = ((· > ·) : ℕ → ℕ → Prop) := by
  refine ⟨?_, ?_⟩
  · rw [isNoetherianOrder_iff]
    exact ⟨{ irrefl := fun _ h ↦ lt_irrefl _ h
             trans := fun _ _ _ h₁ h₂ ↦ lt_trans h₂ h₁ }, Nat.lt_wfRel.wf⟩
  · ext a b
    constructor
    · intro h
      induction h with
      | single hstep => omega
      | tail _ hstep ih => omega
    · intro h
      have hdiff : ∀ d : ℕ, d > 0 → Relation.TransGen (fun x y : ℕ ↦ x = y + 1) (b + d) b := by
        intro d hd
        induction d with
        | zero => omega
        | succ k ih =>
          cases k with
          | zero => exact Relation.TransGen.single rfl
          | succ j =>
            exact Relation.TransGen.head (show b + (j + 1 + 1) = (b + (j + 1)) + 1 by omega)
              (ih (Nat.succ_pos j))
      have ha : a = b + (a - b) := by omega
      rw [ha]
      exact hdiff (a - b) (by omega)

/-- `[PREDECESSOR]` (§4): `a = a' - 1` on an upper-bounded subset `S ⊆ ℤ` is Noetherian. -/
theorem isNoetherian_pred_step_bddAbove {S : Set ℤ} (hS : BddAbove S) :
    IsNoetherian (fun a b : ℤ ↦ a ∈ S ∧ b ∈ S ∧ a = b - 1) := by
  obtain ⟨U, hU⟩ := hS
  have hgt : IsNoetherian (Function.onFun ((· > ·) : ℕ → ℕ → Prop) (fun x : ℤ ↦ (U - x).toNat)) :=
    isNoetherian_induced Nat.lt_wfRel.wf (fun x : ℤ ↦ (U - x).toNat)
  refine isNoetherian_subrel hgt ?_
  rintro a b ⟨ha, hb, hab⟩
  have hUa : a ≤ U := hU ha
  have hUb : b ≤ U := hU hb
  change (U - a).toNat > (U - b).toNat
  omega

/-- `[INTLESSER]` (§4, generalized to any upper-bounded subset `S ⊆ ℤ`): `<` restricted to `S` is
a Noetherian strict order. -/
theorem isNoetherianOrder_intLesser_bddAbove {S : Set ℤ} (hS : BddAbove S) :
    IsNoetherianOrder (fun a b : ℤ ↦ a ∈ S ∧ b ∈ S ∧ a < b) := by
  obtain ⟨U, hU⟩ := hS
  rw [isNoetherianOrder_iff]
  refine ⟨{ irrefl := fun _ h ↦ lt_irrefl _ h.2.2
            trans := fun _ _ _ h₁ h₂ ↦ ⟨h₁.1, h₂.2.1, lt_trans h₁.2.2 h₂.2.2⟩ }, ?_⟩
  have hgt : IsNoetherian (Function.onFun ((· > ·) : ℕ → ℕ → Prop) (fun x : ℤ ↦ (U - x).toNat)) :=
    isNoetherian_induced Nat.lt_wfRel.wf (fun x : ℤ ↦ (U - x).toNat)
  refine isNoetherian_subrel hgt ?_
  rintro a b ⟨ha, hb, hab⟩
  have hUa : a ≤ U := hU ha
  have hUb : b ≤ U := hU hb
  change (U - a).toNat > (U - b).toNat
  omega

/-- `[INTLESSER]` (§4): `<` on any finite subset `S ⊆ ℤ` is a Noetherian strict order. -/
theorem isNoetherianOrder_intLesser_finite {S : Set ℤ} (hS : S.Finite) :
    IsNoetherianOrder (fun a b : ℤ ↦ a ∈ S ∧ b ∈ S ∧ a < b) :=
  isNoetherianOrder_intLesser_bddAbove hS.bddAbove

/-- `[INTDIFF]` (§4): `|m - n| > |m' - n'|` on `ℤ × ℤ` is a Noetherian strict order. -/
theorem isNoetherianOrder_intDiff :
    IsNoetherianOrder (fun p q : ℤ × ℤ ↦ (p.1 - p.2).natAbs > (q.1 - q.2).natAbs) :=
  isNoetherianOrder_induced isNoetherianOrder_intGreater.1 (fun p : ℤ × ℤ ↦ (p.1 - p.2).natAbs)

/-- `[INTSUM]` (§4): `m + n > m' + n'` on `ℕ × ℕ` is a Noetherian strict order. -/
theorem isNoetherianOrder_intSum :
    IsNoetherianOrder (fun p q : ℕ × ℕ ↦ p.1 + p.2 > q.1 + q.2) :=
  isNoetherianOrder_induced isNoetherianOrder_intGreater.1 (fun p : ℕ × ℕ ↦ p.1 + p.2)

/-- `[MAXINT]` (§4): `max m n > max m' n'` on `ℕ × ℕ` is a Noetherian strict order. -/
theorem isNoetherianOrder_maxInt :
    IsNoetherianOrder (fun p q : ℕ × ℕ ↦ max p.1 p.2 > max q.1 q.2) :=
  isNoetherianOrder_induced isNoetherianOrder_intGreater.1 (fun p : ℕ × ℕ ↦ max p.1 p.2)

/-- `[MININT]` (§4): `min m n > min m' n'` on `ℕ × ℕ` is a Noetherian strict order. -/
theorem isNoetherianOrder_minInt :
    IsNoetherianOrder (fun p q : ℕ × ℕ ↦ min p.1 p.2 > min q.1 q.2) :=
  isNoetherianOrder_induced isNoetherianOrder_intGreater.1 (fun p : ℕ × ℕ ↦ min p.1 p.2)

/-! ### Finite integer intervals (`[SUPINTERVAL]`, `[SUBINTERVAL]`, `[INTERVAL]`, `[INTERVAL']`,
`[INTERVALSUPSET]`, `[INTERVALSUBSET]`, `[INTERVALMAX]`) -/

/-- A finite integer interval `lo..hi` where `lo ≤ hi + 1`, with `lo = hi + 1` representing an
empty interval (§4). -/
@[ext]
structure IntInterval where
  /-- Left endpoint `a`. -/
  lo : ℤ
  /-- Right endpoint `b`. -/
  hi : ℤ
  /-- Interval validity invariant `a ≤ b + 1`. -/
  valid : lo ≤ hi + 1
  deriving DecidableEq

namespace IntInterval

/-- The length `b + 1 - a` of an integer interval `a..b` (`0` iff empty). -/
def length (I : IntInterval) : ℕ :=
  (I.hi + 1 - I.lo).toNat

/-- Characterization of `IntInterval.length` as an integer identity. -/
theorem length_coe (I : IntInterval) : (I.length : ℤ) = I.hi + 1 - I.lo := by
  have h := I.valid
  change ((I.hi + 1 - I.lo).toNat : ℤ) = I.hi + 1 - I.lo
  omega

/-- An interval has length `0` iff `lo = hi + 1`. -/
theorem length_eq_zero_iff (I : IntInterval) : I.length = 0 ↔ I.lo = I.hi + 1 := by
  have h := I.length_coe
  have hv := I.valid
  omega

/-- The finite set of integers `{k : ℤ | lo ≤ k ≤ hi}` represented by `I`. -/
def toFinset (I : IntInterval) : Finset ℤ :=
  Finset.Icc I.lo I.hi

/-- Membership in `I.toFinset`. -/
theorem mem_toFinset_iff (I : IntInterval) {k : ℤ} :
    k ∈ I.toFinset ↔ I.lo ≤ k ∧ k ≤ I.hi :=
  Finset.mem_Icc

/-- Cardinality of `I.toFinset` equals `I.length`. -/
theorem card_toFinset (I : IntInterval) : I.toFinset.card = I.length := by
  rw [toFinset, Int.card_Icc]
  rfl

/-- `I.toFinset` is empty iff `I.length = 0`. -/
theorem toFinset_eq_empty_iff (I : IntInterval) : I.toFinset = ∅ ↔ I.length = 0 := by
  rw [← Finset.card_eq_zero, card_toFinset]

/-- The set of subintervals of `m..n` (endpoint-contained: `m ≤ lo` and `hi ≤ n`). -/
def SubintervalsOf (m n : ℤ) : Set IntInterval :=
  {I | m ≤ I.lo ∧ I.hi ≤ n}

/-- Membership in `SubintervalsOf m n`. -/
theorem mem_subintervalsOf_iff {m n : ℤ} {I : IntInterval} :
    I ∈ SubintervalsOf m n ↔ m ≤ I.lo ∧ I.hi ≤ n :=
  Iff.rfl

/-- The set of subintervals of any fixed `m..n` is finite. -/
theorem finite_subintervalsOf (m n : ℤ) : (SubintervalsOf m n).Finite := by
  let S : Finset (ℤ × ℤ) := Finset.Icc m (n + 1) ×ˢ Finset.Icc (m - 1) n
  have hinj : Function.Injective (fun I : IntInterval ↦ (I.lo, I.hi)) := by
    intro I J h
    exact IntInterval.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
  refine Set.Finite.of_finite_image ?_ hinj.injOn
  refine S.finite_toSet.subset ?_
  rintro _ ⟨I, ⟨hlo, hhi⟩, rfl⟩
  have hv := I.valid
  simp only [S, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc]
  omega

end IntInterval

/-- Counterexample refuting the literal §4 formula `a < a' ∨ b > b'` for `[SUPINTERVAL]`:
the intervals `0..1` and `1..2` form a 2-cycle, so the relation is not Noetherian. -/
theorem not_isNoetherian_literal_supInterval :
    ¬ IsNoetherian (fun I J : IntInterval ↦ I.lo < J.lo ∨ I.hi > J.hi) := by
  rw [isNoetherian_iff_no_infinite_chain]
  push Not
  let I₀ : IntInterval := ⟨0, 1, by omega⟩
  let I₁ : IntInterval := ⟨1, 2, by omega⟩
  refine ⟨fun n ↦ if n % 2 = 0 then I₀ else I₁, fun n ↦ ?_⟩
  by_cases h : n % 2 = 0
  · have h' : (n + 1) % 2 ≠ 0 := by omega
    simp only [h, h', ↓reduceIte]
    exact Or.inl (by decide)
  · have h' : (n + 1) % 2 = 0 := by omega
    simp only [h, h', ↓reduceIte]
    exact Or.inr (by decide)

/-- Counterexample refuting the literal §4 formula `a > a' ∨ b < b'` for `[SUBINTERVAL]` on
subintervals of `0..2`: `0..1` and `1..2` form a 2-cycle, so the relation is not Noetherian. -/
theorem not_isNoetherian_literal_subInterval :
    ¬ IsNoetherian (fun I J : IntInterval ↦
      I ∈ IntInterval.SubintervalsOf 0 2 ∧ J ∈ IntInterval.SubintervalsOf 0 2 ∧
      (I.lo > J.lo ∨ I.hi < J.hi)) := by
  rw [isNoetherian_iff_no_infinite_chain]
  push Not
  let I₀ : IntInterval := ⟨0, 1, by omega⟩
  let I₁ : IntInterval := ⟨1, 2, by omega⟩
  have h0 : I₀ ∈ IntInterval.SubintervalsOf 0 2 := by
    rw [IntInterval.mem_subintervalsOf_iff]
    dsimp only [I₀]
    omega
  have h1 : I₁ ∈ IntInterval.SubintervalsOf 0 2 := by
    rw [IntInterval.mem_subintervalsOf_iff]
    dsimp only [I₁]
    omega
  refine ⟨fun n ↦ if n % 2 = 0 then I₀ else I₁, fun n ↦ ?_⟩
  by_cases h : n % 2 = 0
  · have h' : (n + 1) % 2 ≠ 0 := by omega
    simp only [h, h', ↓reduceIte]
    exact ⟨h0, h1, Or.inr (by decide)⟩
  · have h' : (n + 1) % 2 = 0 := by omega
    simp only [h, h', ↓reduceIte]
    exact ⟨h1, h0, Or.inl (by decide)⟩

/-- Repaired `[SUPINTERVAL]` (§4): strict containment of integer intervals,
`I.lo ≤ J.lo ∧ J.hi ≤ I.hi ∧ (I.lo < J.lo ∨ J.hi < I.hi)`. -/
def supIntervalRel (I J : IntInterval) : Prop :=
  I.lo ≤ J.lo ∧ J.hi ≤ I.hi ∧ (I.lo < J.lo ∨ J.hi < I.hi)

/-- Characterization of `supIntervalRel`. -/
theorem supIntervalRel_iff {I J : IntInterval} :
    supIntervalRel I J ↔ I.lo ≤ J.lo ∧ J.hi ≤ I.hi ∧ (I.lo < J.lo ∨ J.hi < I.hi) :=
  Iff.rfl

/-- Every strict subinterval has strictly smaller length. -/
theorem supIntervalRel_length_lt {I J : IntInterval} (h : supIntervalRel I J) :
    J.length < I.length := by
  have hI := I.length_coe
  have hJ := J.length_coe
  rcases supIntervalRel_iff.mp h with ⟨hlo, hhi, hstrict⟩
  omega

/-- Repaired `[SUPINTERVAL]` (§4) is a Noetherian strict order on all integer intervals. -/
theorem isNoetherianOrder_supInterval : IsNoetherianOrder supIntervalRel := by
  rw [isNoetherianOrder_iff]
  refine ⟨{ irrefl := fun I h ↦ by
              rcases supIntervalRel_iff.mp h with ⟨_, _, h1 | h2⟩ <;> omega
            trans := fun I J K hIJ hJK ↦ by
              rcases supIntervalRel_iff.mp hIJ with ⟨h1, h2, h3⟩
              rcases supIntervalRel_iff.mp hJK with ⟨h4, h5, h6⟩
              exact supIntervalRel_iff.mpr ⟨le_trans h1 h4, le_trans h5 h2, by omega⟩ }, ?_⟩
  have hgt : IsNoetherian (Function.onFun ((· > ·) : ℕ → ℕ → Prop) IntInterval.length) :=
    isNoetherian_induced Nat.lt_wfRel.wf IntInterval.length
  exact isNoetherian_subrel hgt fun _ _ h ↦ supIntervalRel_length_lt h

/-- Repaired `[SUBINTERVAL]` (§4): strict expansion of subintervals of `m..n`, inverse of
`supIntervalRel` restricted to `SubintervalsOf m n`. -/
def subIntervalRel (m n : ℤ) (I J : IntInterval) : Prop :=
  I ∈ IntInterval.SubintervalsOf m n ∧ J ∈ IntInterval.SubintervalsOf m n ∧ supIntervalRel J I

/-- Characterization of `subIntervalRel`. -/
theorem subIntervalRel_iff {m n : ℤ} {I J : IntInterval} :
    subIntervalRel m n I J ↔
      I ∈ IntInterval.SubintervalsOf m n ∧ J ∈ IntInterval.SubintervalsOf m n ∧
      supIntervalRel J I :=
  Iff.rfl

/-- Repaired `[SUBINTERVAL]` (§4) is a Noetherian strict order on subintervals of `m..n`. -/
theorem isNoetherianOrder_subInterval (m n : ℤ) : IsNoetherianOrder (subIntervalRel m n) := by
  have hs : IsStrictOrder IntInterval (subIntervalRel m n) := {
    irrefl := fun I h ↦ isNoetherianOrder_supInterval.strict.irrefl I (subIntervalRel_iff.mp h).2.2
    trans := fun I J K hIJ hJK ↦ subIntervalRel_iff.mpr
      ⟨(subIntervalRel_iff.mp hIJ).1, (subIntervalRel_iff.mp hJK).2.1,
        isNoetherianOrder_supInterval.strict.trans K J I
          (subIntervalRel_iff.mp hJK).2.2 (subIntervalRel_iff.mp hIJ).2.2⟩
  }
  have hfin : (Relation.dom (subIntervalRel m n)).Finite :=
    (IntInterval.finite_subintervalsOf m n).subset fun _ ⟨_, h⟩ ↦ (subIntervalRel_iff.mp h).1
  have hacyc : Relation.Acyclic (subIntervalRel m n) := by
    constructor
    intro a h
    have hrr : ∀ {x y}, Relation.TransGen (subIntervalRel m n) x y → subIntervalRel m n x y := by
      intro x y hxy
      induction hxy with
      | single h' => exact h'
      | tail _ hstep ih => exact hs.trans _ _ _ ih hstep
    exact hs.irrefl a (hrr h)
  rw [isNoetherianOrder_iff]
  exact ⟨hs, isNoetherian_of_acyclic_of_finite_dom hacyc hfin⟩

/-- `[INTERVAL]` (§4, literal formula): `|a - b| > |a' - b'|` on intervals. -/
def intervalAbsDiffRel (I J : IntInterval) : Prop :=
  (I.lo - I.hi).natAbs > (J.lo - J.hi).natAbs

/-- `[INTERVAL]` (§4, literal formula `|a - b| > |a' - b'|`) is a Noetherian strict order. -/
theorem isNoetherianOrder_intervalAbsDiff : IsNoetherianOrder intervalAbsDiffRel :=
  isNoetherianOrder_induced isNoetherianOrder_intGreater.1
    (fun I : IntInterval ↦ (I.lo - I.hi).natAbs)

/-- Counterexample refuting the §4 parenthetical claim that `[SUPINTERVAL]` is a special case of
`|a - b| > |a' - b'|` on all intervals (including empty intervals): for singleton `1..1` and empty
subinterval `2..1`, `supIntervalRel (1..1) (2..1)` holds yet `|1 - 1| = 0 < 1 = |2 - 1|`. -/
theorem supIntervalRel_not_le_intervalAbsDiff :
    ∃ I J : IntInterval, supIntervalRel I J ∧ ¬ intervalAbsDiffRel I J := by
  let I : IntInterval := ⟨1, 1, by omega⟩
  let J : IntInterval := ⟨2, 1, by omega⟩
  refine ⟨I, J, ?_, ?_⟩
  · rw [supIntervalRel_iff]
    dsimp only [I, J]
    exact ⟨by omega, by omega, Or.inl (by omega)⟩
  change ¬ ((1 - 1 : ℤ).natAbs > (2 - 1 : ℤ).natAbs)
  decide

/-- On nonempty intervals (`J.lo ≤ J.hi`), `[SUPINTERVAL]` is indeed a subrelation of
`|a - b| > |a' - b'|`. -/
theorem supIntervalRel_le_intervalAbsDiff_of_nonempty {I J : IntInterval}
    (h : supIntervalRel I J) (hJ : J.lo ≤ J.hi) : intervalAbsDiffRel I J := by
  rcases supIntervalRel_iff.mp h with ⟨hlo, hhi, hstrict⟩
  change (I.lo - I.hi).natAbs > (J.lo - J.hi).natAbs
  omega

/-- Repaired length-based `[INTERVAL]` (§4): `I.length > J.length` (`b + 1 - a > b' + 1 - a'`). -/
def intervalLenRel (I J : IntInterval) : Prop :=
  I.length > J.length

/-- Length-based `[INTERVAL]` is a Noetherian strict order containing `[SUPINTERVAL]` on all
intervals, including empty ones. -/
theorem isNoetherianOrder_intervalLen :
    IsNoetherianOrder intervalLenRel ∧ supIntervalRel ≤ intervalLenRel :=
  ⟨isNoetherianOrder_induced isNoetherianOrder_intGreater.1 IntInterval.length,
    fun _ _ h ↦ supIntervalRel_length_lt h⟩

/-- `[INTERVAL']` (§4): inverse of `[INTERVAL]` (`|a - b| < |a' - b'|`) on subintervals of `m..n`
is a Noetherian strict order. -/
theorem isNoetherianOrder_intervalAbsDiffInv (m n : ℤ) :
    IsNoetherianOrder (fun I J : IntInterval ↦
      I ∈ IntInterval.SubintervalsOf m n ∧ J ∈ IntInterval.SubintervalsOf m n ∧
      intervalAbsDiffRel J I) := by
  have hs : IsStrictOrder IntInterval (fun I J ↦
      I ∈ IntInterval.SubintervalsOf m n ∧ J ∈ IntInterval.SubintervalsOf m n ∧
      intervalAbsDiffRel J I) := {
    irrefl := fun I h ↦ isNoetherianOrder_intervalAbsDiff.strict.irrefl I h.2.2
    trans := fun I J K hIJ hJK ↦
      ⟨hIJ.1, hJK.2.1, isNoetherianOrder_intervalAbsDiff.strict.trans K J I hJK.2.2 hIJ.2.2⟩
  }
  have hfin : (Relation.dom (fun I J ↦
      I ∈ IntInterval.SubintervalsOf m n ∧ J ∈ IntInterval.SubintervalsOf m n ∧
      intervalAbsDiffRel J I)).Finite :=
    (IntInterval.finite_subintervalsOf m n).subset fun _ ⟨_, h⟩ ↦ h.1
  have hacyc : Relation.Acyclic (fun I J ↦
      I ∈ IntInterval.SubintervalsOf m n ∧ J ∈ IntInterval.SubintervalsOf m n ∧
      intervalAbsDiffRel J I) := by
    constructor
    intro a h
    have hrr : ∀ {x y}, Relation.TransGen (fun I J ↦
        I ∈ IntInterval.SubintervalsOf m n ∧ J ∈ IntInterval.SubintervalsOf m n ∧
        intervalAbsDiffRel J I) x y →
        x ∈ IntInterval.SubintervalsOf m n ∧ y ∈ IntInterval.SubintervalsOf m n ∧
        intervalAbsDiffRel y x := by
      intro x y hxy
      induction hxy with
      | single h' => exact h'
      | tail _ hstep ih => exact hs.trans _ _ _ ih hstep
    exact hs.irrefl a (hrr h)
  rw [isNoetherianOrder_iff]
  exact ⟨hs, isNoetherian_of_acyclic_of_finite_dom hacyc hfin⟩

/-- `[INTERVALSUPSET]` (§4): strict superset on finite sets of intervals is a Noetherian strict
order. -/
theorem isNoetherianOrder_intervalSupset :
    IsNoetherianOrder (fun S T : Finset IntInterval ↦ T ⊂ S) :=
  isNoetherianOrder_supset

/-- `[INTERVALSUBSET]` (§4): strict subset on finite sets of subintervals of `m..n` is a
Noetherian strict order. -/
theorem isNoetherianOrder_intervalSubset (m n : ℤ) :
    IsNoetherianOrder (fun S T : Finset IntInterval ↦
      (∀ I ∈ S, I ∈ IntInterval.SubintervalsOf m n) ∧
      (∀ I ∈ T, I ∈ IntInterval.SubintervalsOf m n) ∧ S ⊂ T) := by
  classical
  have hU : (IntInterval.SubintervalsOf m n).Finite := IntInterval.finite_subintervalsOf m n
  let U : Finset IntInterval := hU.toFinset
  have hcard : ∀ S : Finset IntInterval,
      (∀ I ∈ S, I ∈ IntInterval.SubintervalsOf m n) → S.card ≤ U.card := by
    intro S hS
    exact Finset.card_le_card fun I hI ↦ hU.mem_toFinset.mpr (hS I hI)
  rw [isNoetherianOrder_iff]
  refine ⟨{ irrefl := fun _ h ↦ ssubset_irrefl _ h.2.2
            trans := fun _ _ _ h₁ h₂ ↦ ⟨h₁.1, h₂.2.1, ssubset_trans h₁.2.2 h₂.2.2⟩ }, ?_⟩
  have hgt : IsNoetherian
      (Function.onFun ((· > ·) : ℕ → ℕ → Prop) (fun S : Finset IntInterval ↦ U.card - S.card)) :=
    isNoetherian_induced Nat.lt_wfRel.wf (fun S : Finset IntInterval ↦ U.card - S.card)
  refine isNoetherian_subrel hgt ?_
  rintro S T ⟨hS, hT, hST⟩
  have hSc := hcard S hS
  have hTc := hcard T hT
  have hlt := Finset.card_lt_card hST
  change U.card - S.card > U.card - T.card
  omega

/-- Maximum interval length of a finite set of intervals (`0` for the empty set) (§4). -/
def intervalMaxLen (S : Finset IntInterval) : ℕ :=
  S.sup IntInterval.length

/-- Equation lemma for `intervalMaxLen`. -/
theorem intervalMaxLen_eq (S : Finset IntInterval) :
    intervalMaxLen S = S.sup IntInterval.length := by
  rfl

/-- `[INTERVALMAX]` (§4): decreasing maximum length on finite sets of intervals. -/
def intervalMaxRel (S T : Finset IntInterval) : Prop :=
  intervalMaxLen S > intervalMaxLen T

/-- Characterization of `intervalMaxRel`. -/
theorem intervalMaxRel_iff {S T : Finset IntInterval} :
    intervalMaxRel S T ↔ intervalMaxLen S > intervalMaxLen T :=
  Iff.rfl

/-- `[INTERVALMAX]` (§4) is a Noetherian strict order on finite sets of intervals. -/
theorem isNoetherianOrder_intervalMax : IsNoetherianOrder intervalMaxRel :=
  isNoetherianOrder_induced isNoetherianOrder_intGreater.1 intervalMaxLen

end Papers.arxiv_2504_08126
