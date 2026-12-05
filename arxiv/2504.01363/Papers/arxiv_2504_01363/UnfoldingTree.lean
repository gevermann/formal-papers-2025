module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Gorazd, "Embedding Higman-Thompson
   groups of unfolding trees into the Leavitt path algebras", arXiv:2504.01363,
   https://arxiv.org/abs/2504.01363. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Quiver.Arborescence
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Card
public import TauCeti.Combinatorics.Quiver.BoundedPaths

/-!
# Unfolding trees, cofinite subspaces, and finite maximal bases

This module formalizes Section 2 and Definition 2 of Roman Gorazd, *Embedding Higman-Thompson
groups of unfolding trees into the Leavitt path algebras* (`arXiv:2504.01363`): rooted path spaces
`W(G, r)`, the prefix order, unfolding trees `T(G, r)`, cofinite upward-closed subspaces, finite
maximal independent bases, simple expansions, and structural induction from `{ε_r}`.

## Main declarations

* `RootedPath`: paths in a quiver `V` originating at a fixed vertex `r`.
* `IsPrefix`: the prefix partial order on `RootedPath V r`.
* `UnfoldingTree`: the unfolding tree `T(G, r)` equipped with its `Quiver.Arborescence` instance.
* `IsCofiniteSubspace`, `IsIndependent`, `IsMaximalIndependent`, `MaximalBasis`: cofinite
  subspaces and finite maximal bases of `T(G, r)`.
* `MaximalBasis.simpleExpand`, `MaximalBasis.induction`, `MaximalBasis.exists_refining`,
  `MaximalBasis.exists_common_refinement`, and `MaximalBasis.suffixBasis`.

## Source correspondence

* Section 2 (`arXiv:2504.01363`, lines 110–132): `RootedPath`, `UnfoldingTree`, `IsPrefix`,
  `IsCofiniteSubspace`, `IsIndependent`, `MaximalBasis`.
* Section 3, Definition 2 (`arXiv:2504.01363`, lines 239–243): `MaximalBasis.simpleExpand` and
  `MaximalBasis.induction`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2504_01363

universe u v

section RootedPaths

variable {V : Type u} [Quiver.{v} V] {r : V}

/-- The type of directed paths in a quiver `V` originating at `r`, corresponding to `W(G, r)`. -/
abbrev RootedPath (V : Type u) [Quiver.{v} V] (r : V) : Type max u v :=
  Σ w : V, Quiver.Path r w

namespace RootedPath

/-- The empty path `ε_r` at `r`. -/
@[expose]
def nil (r : V) : RootedPath V r :=
  ⟨r, Quiver.Path.nil⟩

/-- The terminal vertex `T(p)` of a rooted path `p`. -/
@[expose]
def terminus (p : RootedPath V r) : V :=
  p.1

/-- The underlying quiver path from `r` to `p.terminus`. -/
@[expose]
def path (p : RootedPath V r) : Quiver.Path r p.terminus :=
  p.2

/-- The length `|p|` of a rooted path `p`. -/
@[expose]
def length (p : RootedPath V r) : ℕ :=
  p.2.length

/-- Concatenation `p q` of a rooted path `p` with a path `q` starting at `p.terminus`. -/
@[expose]
def append (p : RootedPath V r) {w : V} (q : Quiver.Path p.terminus w) : RootedPath V r :=
  ⟨w, p.2.comp q⟩

/-- Appending a single outgoing edge `e : p.terminus ⟶ w` to a rooted path `p`. -/
@[expose]
def appendEdge (p : RootedPath V r) {w : V} (e : p.terminus ⟶ w) : RootedPath V r :=
  ⟨w, p.2.cons e⟩

theorem nil_def (r : V) : nil r = ⟨r, Quiver.Path.nil⟩ :=
  rfl

theorem terminus_def (p : RootedPath V r) : p.terminus = p.1 :=
  rfl

@[simp]
theorem terminus_mk (w : V) (p : Quiver.Path r w) :
    terminus (⟨w, p⟩ : RootedPath V r) = w :=
  rfl

theorem path_def (p : RootedPath V r) : p.path = p.2 :=
  rfl

@[simp]
theorem path_mk (w : V) (p : Quiver.Path r w) :
    path (⟨w, p⟩ : RootedPath V r) = p :=
  rfl

theorem length_def (p : RootedPath V r) : p.length = p.2.length :=
  rfl

@[simp]
theorem length_mk (w : V) (p : Quiver.Path r w) :
    length (⟨w, p⟩ : RootedPath V r) = p.length :=
  rfl

theorem append_def (p : RootedPath V r) {w : V} (q : Quiver.Path p.terminus w) :
    p.append q = ⟨w, p.2.comp q⟩ :=
  rfl

@[simp]
theorem append_mk (w₁ w₂ : V) (p : Quiver.Path r w₁) (q : Quiver.Path w₁ w₂) :
    append (⟨w₁, p⟩ : RootedPath V r) q = ⟨w₂, p.comp q⟩ :=
  rfl

theorem appendEdge_def (p : RootedPath V r) {w : V} (e : p.terminus ⟶ w) :
    p.appendEdge e = ⟨w, p.2.cons e⟩ :=
  rfl

@[simp]
theorem appendEdge_mk (w₁ w₂ : V) (p : Quiver.Path r w₁) (e : w₁ ⟶ w₂) :
    appendEdge (⟨w₁, p⟩ : RootedPath V r) e = ⟨w₂, p.cons e⟩ :=
  rfl

@[simp]
theorem terminus_nil : (nil r).terminus = r :=
  rfl

@[simp]
theorem path_nil : (nil r).path = Quiver.Path.nil :=
  rfl

@[simp]
theorem length_nil : (nil r).length = 0 :=
  rfl

@[simp]
theorem terminus_append (p : RootedPath V r) {w : V} (q : Quiver.Path p.terminus w) :
    (p.append q).terminus = w :=
  rfl

@[simp]
theorem length_append (p : RootedPath V r) {w : V} (q : Quiver.Path p.terminus w) :
    (p.append q).length = p.length + q.length :=
  Quiver.Path.length_comp p.2 q

@[simp]
theorem terminus_appendEdge (p : RootedPath V r) {w : V} (e : p.terminus ⟶ w) :
    (p.appendEdge e).terminus = w :=
  rfl

@[simp]
theorem length_appendEdge (p : RootedPath V r) {w : V} (e : p.terminus ⟶ w) :
    (p.appendEdge e).length = p.length + 1 :=
  rfl

@[simp]
theorem append_nil (p : RootedPath V r) : p.append Quiver.Path.nil = p := by
  cases p
  rfl

@[simp]
theorem nil_append {w : V} (q : Quiver.Path r w) : (nil r).append q = ⟨w, q⟩ := by
  simp [nil, append]

@[simp]
theorem append_toPath (p : RootedPath V r) {w : V} (e : p.terminus ⟶ w) :
    p.append e.toPath = p.appendEdge e :=
  rfl

theorem path_comp_assoc {w₁ w₂ w₃ w₄ : V}
    (p₁ : Quiver.Path w₁ w₂) (p₂ : Quiver.Path w₂ w₃) (p₃ : Quiver.Path w₃ w₄) :
    (p₁.comp p₂).comp p₃ = p₁.comp (p₂.comp p₃) := by
  induction p₃ with
  | nil => rfl
  | cons p₃ e ih => simp [Quiver.Path.comp_cons, ih]

theorem append_assoc (p : RootedPath V r) {w₁ w₂ : V}
    (q₁ : Quiver.Path p.terminus w₁) (q₂ : Quiver.Path w₁ w₂) :
    (p.append q₁).append q₂ = p.append (q₁.comp q₂) := by
  rcases p with ⟨w, p⟩
  simp only [append, Sigma.mk.injEq, heq_eq_eq, true_and]
  exact path_comp_assoc p q₁ q₂

theorem eq_nil_of_length_zero {p : RootedPath V r} (h : p.length = 0) : p = nil r := by
  rcases p with ⟨w, p⟩
  obtain rfl := Quiver.Path.eq_of_length_zero p h
  obtain rfl := Quiver.Path.eq_nil_of_length_zero p h
  rfl

theorem append_inj_right (p : RootedPath V r) {w : V} {q₁ q₂ : Quiver.Path p.terminus w} :
    p.append q₁ = p.append q₂ ↔ q₁ = q₂ := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have h' : p.2.comp q₁ = p.2.comp q₂ := by
    injection h
  exact Quiver.Path.comp_inj_right.1 h'

theorem appendEdge_inj {p₁ p₂ : RootedPath V r} {w₁ w₂ : V}
    {e₁ : p₁.terminus ⟶ w₁} {e₂ : p₂.terminus ⟶ w₂}
    (h : p₁.appendEdge e₁ = p₂.appendEdge e₂) : p₁ = p₂ ∧ w₁ = w₂ ∧ e₁ ≍ e₂ := by
  rcases p₁ with ⟨u₁, p₁⟩
  rcases p₂ with ⟨u₂, p₂⟩
  simp only [appendEdge, Sigma.mk.injEq] at h
  obtain ⟨rfl, hq⟩ := h
  have hcons := eq_of_heq hq
  obtain rfl := Quiver.Path.obj_eq_of_cons_eq_cons hcons
  have hp := eq_of_heq (Quiver.Path.heq_of_cons_eq_cons hcons)
  subst hp
  exact ⟨rfl, rfl, Quiver.Path.hom_heq_of_cons_eq_cons hcons⟩

end RootedPath

/-- The prefix relation `p ≼ₚ q` on `RootedPath V r`: `q = p s` for some path `s`. -/
def IsPrefix (p q : RootedPath V r) : Prop :=
  ∃ s : Quiver.Path p.terminus q.terminus, q = p.append s

/-- Prefix relation `p ≼ₚ q` on rooted paths. -/
scoped infixl:50 " ≼ₚ " => IsPrefix

theorem isPrefix_def (p q : RootedPath V r) :
    (p ≼ₚ q) = ∃ s : Quiver.Path p.terminus q.terminus, q = p.append s := by
  rfl

theorem isPrefix_iff (p q : RootedPath V r) :
    p ≼ₚ q ↔ ∃ s : Quiver.Path p.terminus q.terminus, q = p.append s := by
  rfl

namespace IsPrefix

theorem exists_append {p q : RootedPath V r} (h : p ≼ₚ q) :
    ∃ s : Quiver.Path p.terminus q.terminus, q = p.append s :=
  h

theorem of_append {p q : RootedPath V r} (s : Quiver.Path p.terminus q.terminus)
    (h : q = p.append s) : p ≼ₚ q :=
  ⟨s, h⟩

theorem mk_iff {wp wq : V} (pp : Quiver.Path r wp)
    (pq : Quiver.Path r wq) :
    (⟨wp, pp⟩ : RootedPath V r) ≼ₚ ⟨wq, pq⟩ ↔ ∃ s : Quiver.Path wp wq, pq = pp.comp s := by
  constructor
  · rintro ⟨s, hs⟩
    injection hs with _ hq
    exact ⟨s, hq⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s, rfl⟩

theorem refl (p : RootedPath V r) : p ≼ₚ p :=
  ⟨Quiver.Path.nil, (p.append_nil).symm⟩

theorem trans {p q t : RootedPath V r} (hpq : p ≼ₚ q) (hqt : q ≼ₚ t) : p ≼ₚ t := by
  rcases p with ⟨wp, pp⟩
  rcases q with ⟨wq, pq⟩
  rcases t with ⟨wt, pt⟩
  obtain ⟨s₁, rfl⟩ := (mk_iff pp pq).1 hpq
  obtain ⟨s₂, rfl⟩ := (mk_iff _ pt).1 hqt
  exact (mk_iff _ _).2 ⟨s₁.comp s₂, RootedPath.path_comp_assoc pp s₁ s₂⟩

theorem length_le {p q : RootedPath V r} (h : p ≼ₚ q) : p.length ≤ q.length := by
  rcases p with ⟨wp, pp⟩
  rcases q with ⟨wq, pq⟩
  obtain ⟨s, rfl⟩ := (mk_iff pp pq).1 h
  simp [RootedPath.length]

theorem antisymm {p q : RootedPath V r} (hpq : p ≼ₚ q) (hqp : q ≼ₚ p) : p = q := by
  have hlen : p.length = q.length := Nat.le_antisymm hpq.length_le hqp.length_le
  rcases p with ⟨wp, pp⟩
  rcases q with ⟨wq, pq⟩
  obtain ⟨s, rfl⟩ := (mk_iff pp pq).1 hpq
  simp only [RootedPath.length, Quiver.Path.length_comp, Nat.left_eq_add] at hlen
  obtain rfl := Quiver.Path.eq_of_length_zero s hlen
  obtain rfl := Quiver.Path.eq_nil_of_length_zero s hlen
  rfl

theorem nil_left (p : RootedPath V r) : RootedPath.nil r ≼ₚ p :=
  ⟨p.2, (RootedPath.nil_append p.2).symm⟩

theorem append_right (p : RootedPath V r) {w : V} (s : Quiver.Path p.terminus w) :
    p ≼ₚ p.append s :=
  ⟨s, rfl⟩

theorem appendEdge_right (p : RootedPath V r) {w : V} (e : p.terminus ⟶ w) :
    p ≼ₚ p.appendEdge e :=
  ⟨e.toPath, rfl⟩

theorem le_appendEdge_iff {p q : RootedPath V r} {w : V} (e : q.terminus ⟶ w) :
    p ≼ₚ q.appendEdge e ↔ p = q.appendEdge e ∨ p ≼ₚ q := by
  constructor
  · intro h
    rcases p with ⟨wp, pp⟩
    rcases q with ⟨wq, pq⟩
    obtain ⟨s, hs⟩ := (mk_iff pp (pq.cons e)).1 h
    cases s with
    | nil =>
      rw [Quiver.Path.comp_nil] at hs
      subst hs
      exact Or.inl rfl
    | @cons b _ s' f =>
      rw [Quiver.Path.comp_cons] at hs
      obtain rfl := Quiver.Path.obj_eq_of_cons_eq_cons hs
      have hpq := eq_of_heq (Quiver.Path.heq_of_cons_eq_cons hs)
      exact Or.inr ((mk_iff pp pq).2 ⟨s', hpq⟩)
  · rintro (rfl | h)
    · exact refl _
    · exact h.trans (appendEdge_right q e)

theorem totality {p₁ p₂ q : RootedPath V r} (h₁ : p₁ ≼ₚ q) (h₂ : p₂ ≼ₚ q) :
    p₁ ≼ₚ p₂ ∨ p₂ ≼ₚ p₁ := by
  rcases q with ⟨w, q⟩
  induction q with
  | nil =>
    have h₁' := RootedPath.eq_nil_of_length_zero (Nat.eq_zero_of_le_zero h₁.length_le)
    have h₂' := RootedPath.eq_nil_of_length_zero (Nat.eq_zero_of_le_zero h₂.length_le)
    rw [h₁', h₂']
    exact Or.inl (refl _)
  | @cons b c q' e ih =>
    have h₁a : p₁ ≼ₚ RootedPath.appendEdge ⟨b, q'⟩ e := h₁
    have h₂a : p₂ ≼ₚ RootedPath.appendEdge ⟨b, q'⟩ e := h₂
    rcases (le_appendEdge_iff (q := (⟨b, q'⟩ : RootedPath V r)) e).1 h₁a with rfl | h₁'
    · exact Or.inr h₂
    · rcases (le_appendEdge_iff (q := (⟨b, q'⟩ : RootedPath V r)) e).1 h₂a with rfl | h₂'
      · exact Or.inl h₁
      · exact ih h₁' h₂'

theorem eq_or_appendEdge_le {p q : RootedPath V r} (h : p ≼ₚ q) :
    p = q ∨ ∃ (w : V) (e : p.terminus ⟶ w), p.appendEdge e ≼ₚ q := by
  rcases p with ⟨wp, pp⟩
  rcases q with ⟨wq, pq⟩
  obtain ⟨s, rfl⟩ := (mk_iff pp pq).1 h
  by_cases hzero : s.length = 0
  · obtain rfl := Quiver.Path.eq_of_length_zero s hzero
    obtain rfl := Quiver.Path.eq_nil_of_length_zero s hzero
    exact Or.inl rfl
  · obtain ⟨w, e, s', rfl, _⟩ := (Quiver.Path.length_ne_zero_iff_eq_comp s).1 hzero
    refine Or.inr ⟨w, e,
      (mk_iff (pp.cons e) (pp.comp (e.toPath.comp s'))).2 ⟨s',
        ?_⟩⟩
    rw [← RootedPath.path_comp_assoc]
    rfl

end IsPrefix

/-- Partial order structure on `RootedPath V r` induced by the prefix order `≼ₚ`. -/
@[instance_reducible]
def rootedPathPartialOrder (V : Type u) [Quiver.{v} V] (r : V) : PartialOrder (RootedPath V r) where
  le := IsPrefix
  le_refl := IsPrefix.refl
  le_trans _ _ _ := IsPrefix.trans
  le_antisymm _ _ := IsPrefix.antisymm

attribute [local instance] rootedPathPartialOrder

/-- The unfolding tree `T(G, r)` of a quiver `V` at a root `r`, whose vertices are rooted paths
from `r` and whose edges append a single quiver arrow. -/
abbrev UnfoldingTree (V : Type u) [Quiver.{v} V] (r : V) : Type max u v :=
  RootedPath V r

/-- Quiver structure on the unfolding tree `T(G, r)` where arrows append a single edge. -/
scoped instance : Quiver (UnfoldingTree V r) where
  Hom p q := { e : p.terminus ⟶ q.terminus // q = p.appendEdge e }

/-- Arborescence structure on the unfolding tree `T(G, r)` rooted at `RootedPath.nil r`. -/
noncomputable scoped instance : Quiver.Arborescence (UnfoldingTree V r) :=
  Quiver.arborescenceMk (RootedPath.nil r) RootedPath.length
    (by
      rintro p q ⟨e, hq⟩
      rw [hq]
      simp)
    (by
      rintro p₁ p₂ q ⟨e₁, h₁⟩ ⟨e₂, h₂⟩
      obtain ⟨rfl, _, he⟩ := RootedPath.appendEdge_inj (h₁.symm.trans h₂)
      have he' : e₁ = e₂ := eq_of_heq he
      subst he'
      exact ⟨rfl, heq_of_eq (Subtype.ext rfl)⟩)
    (by
      intro q
      rcases q with ⟨w, _ | ⟨q', e⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨_, q'⟩, ⟨⟨e, rfl⟩⟩⟩)

end RootedPaths

section CofiniteAndBases

variable {V : Type u} [Quiver.{v} V] {r : V}

/-- A subset `S ⊆ W(G, r)` is a cofinite subspace when `W(G, r) \ S` is finite and `S` is
upward-closed under the prefix order `≼ₚ`. -/
def IsCofiniteSubspace (S : Set (RootedPath V r)) : Prop :=
  Sᶜ.Finite ∧ ∀ ⦃p q : RootedPath V r⦄, p ∈ S → p ≼ₚ q → q ∈ S

theorem isCofiniteSubspace_def (S : Set (RootedPath V r)) :
    IsCofiniteSubspace S = (Sᶜ.Finite ∧ ∀ ⦃p q : RootedPath V r⦄, p ∈ S → p ≼ₚ q → q ∈ S) := by
  rfl

theorem isCofiniteSubspace_iff (S : Set (RootedPath V r)) :
    IsCofiniteSubspace S ↔ Sᶜ.Finite ∧ ∀ ⦃p q : RootedPath V r⦄, p ∈ S → p ≼ₚ q → q ∈ S := by
  rfl

theorem IsCofiniteSubspace.intro {S : Set (RootedPath V r)} (hfin : Sᶜ.Finite)
    (hup : ∀ ⦃p q : RootedPath V r⦄, p ∈ S → p ≼ₚ q → q ∈ S) : IsCofiniteSubspace S :=
  ⟨hfin, hup⟩

theorem IsCofiniteSubspace.compl_finite {S : Set (RootedPath V r)} (h : IsCofiniteSubspace S) :
    Sᶜ.Finite :=
  h.1

theorem IsCofiniteSubspace.upward {S : Set (RootedPath V r)} (h : IsCofiniteSubspace S)
    {p q : RootedPath V r} (hp : p ∈ S) (hpq : p ≼ₚ q) : q ∈ S :=
  h.2 hp hpq

/-- A set of paths is independent when no element is a prefix of another. -/
def IsIndependent (B : Set (RootedPath V r)) : Prop :=
  ∀ ⦃p q : RootedPath V r⦄, p ∈ B → q ∈ B → p ≼ₚ q → p = q

theorem isIndependent_def (B : Set (RootedPath V r)) :
    IsIndependent B = ∀ ⦃p q : RootedPath V r⦄, p ∈ B → q ∈ B → p ≼ₚ q → p = q := by
  rfl

theorem isIndependent_iff (B : Set (RootedPath V r)) :
    IsIndependent B ↔ ∀ ⦃p q : RootedPath V r⦄, p ∈ B → q ∈ B → p ≼ₚ q → p = q := by
  rfl

theorem IsIndependent.eq_of_le {B : Set (RootedPath V r)} (h : IsIndependent B)
    {p q : RootedPath V r} (hp : p ∈ B) (hq : q ∈ B) (hpq : p ≼ₚ q) : p = q :=
  h hp hq hpq

/-- A set of paths is maximal independent when it is independent and every rooted path is
comparable with at least one element of `B`. -/
def IsMaximalIndependent (B : Set (RootedPath V r)) : Prop :=
  IsIndependent B ∧ ∀ q : RootedPath V r, ∃ b ∈ B, b ≼ₚ q ∨ q ≼ₚ b

theorem isMaximalIndependent_iff (B : Set (RootedPath V r)) :
    IsMaximalIndependent B ↔ IsIndependent B ∧ ∀ q : RootedPath V r, ∃ b ∈ B, b ≼ₚ q ∨ q ≼ₚ b := by
  rfl

/-- The subspace `S(B)` generated by `B`, consisting of all paths having a prefix in `B`. -/
def generatedSubspace (B : Set (RootedPath V r)) : Set (RootedPath V r) :=
  { q | ∃ b ∈ B, b ≼ₚ q }

theorem generatedSubspace_def (B : Set (RootedPath V r)) :
    generatedSubspace B = { q | ∃ b ∈ B, b ≼ₚ q } := by
  rfl

theorem mem_generatedSubspace_iff {B : Set (RootedPath V r)} {q : RootedPath V r} :
    q ∈ generatedSubspace B ↔ ∃ b ∈ B, b ≼ₚ q :=
  Iff.rfl

theorem mem_generatedSubspace_self {B : Set (RootedPath V r)} {b : RootedPath V r} (hb : b ∈ B) :
    b ∈ generatedSubspace B :=
  ⟨b, hb, IsPrefix.refl b⟩

theorem mem_generatedSubspace_append {B : Set (RootedPath V r)} {b : RootedPath V r}
    (hb : b ∈ B) {w : V} (s : Quiver.Path b.terminus w) :
    b.append s ∈ generatedSubspace B :=
  ⟨b, hb, IsPrefix.append_right b s⟩

theorem generatedSubspace_upward {B : Set (RootedPath V r)} {p q : RootedPath V r}
    (hp : p ∈ generatedSubspace B) (hpq : p ≼ₚ q) : q ∈ generatedSubspace B := by
  rcases hp with ⟨b, hb, hbp⟩
  exact ⟨b, hb, hbp.trans hpq⟩

theorem finite_rootedPath_length_le [∀ v : V, Finite (Σ w : V, v ⟶ w)] (n : ℕ) :
    { p : RootedPath V r | p.length ≤ n }.Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton (RootedPath.nil r)).subset ?_
    intro p hp
    exact RootedPath.eq_nil_of_length_zero (Nat.eq_zero_of_le_zero hp)
  | succ n ih =>
    have hstep :
        { p : RootedPath V r | p.length ≤ n + 1 } ⊆
          { p : RootedPath V r | p.length ≤ n } ∪
            Set.range (fun x : Σ p : { p : RootedPath V r // p.length ≤ n },
              Σ w : V, p.1.terminus ⟶ w => x.1.1.appendEdge x.2.2) := by
      rintro ⟨w, p⟩ hp
      cases p with
      | nil => exact Or.inl (Nat.zero_le n)
      | @cons b _ p' e =>
        simp only [Set.mem_ofPred_eq, RootedPath.length, Quiver.Path.length_cons,
          Nat.succ_le_succ_iff] at hp
        exact Or.inr ⟨⟨⟨⟨b, p'⟩, hp⟩, ⟨w, e⟩⟩, rfl⟩
    have : Finite { p : RootedPath V r // p.length ≤ n } := ih.to_subtype
    exact (ih.union (Set.finite_range _)).subset hstep

theorem isCofiniteSubspace_generatedSubspace [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    {B : Finset (RootedPath V r)} (hB : IsMaximalIndependent (B : Set (RootedPath V r))) :
    IsCofiniteSubspace (generatedSubspace (B : Set (RootedPath V r))) := by
  refine ⟨?_, fun _ _ hp hpq => generatedSubspace_upward hp hpq⟩
  let N : ℕ := B.sup RootedPath.length
  refine (finite_rootedPath_length_le (r := r) N).subset ?_
  intro q hq
  by_contra hlen
  have hgt : N < q.length := Nat.lt_of_not_ge hlen
  obtain ⟨b, hbB, hcomp⟩ := hB.2 q
  rcases hcomp with hb_le_q | hq_le_b
  · exact hq ⟨b, hbB, hb_le_q⟩
  · have hbN : b.length ≤ N := Finset.le_sup (f := RootedPath.length) hbB
    exact Nat.not_lt_of_ge (hq_le_b.length_le.trans hbN) hgt

/-- A finite maximal basis `B` of `T(G, r)`. -/
@[ext]
structure MaximalBasis (V : Type u) [Quiver.{v} V] (r : V) where
  /-- The underlying finite set of paths. -/
  paths : Finset (RootedPath V r)
  /-- No path in `paths` is a prefix of another. -/
  independent : IsIndependent (paths : Set (RootedPath V r))
  /-- Every rooted path is comparable with at least one path in `paths`. -/
  maximal : ∀ q : RootedPath V r, ∃ b ∈ paths, b ≼ₚ q ∨ q ≼ₚ b

namespace MaximalBasis

theorem isMaximalIndependent (B : MaximalBasis V r) :
    IsMaximalIndependent (B.paths : Set (RootedPath V r)) :=
  ⟨B.independent, B.maximal⟩

theorem isCofiniteSubspace [∀ v : V, Finite (Σ w : V, v ⟶ w)] (B : MaximalBasis V r) :
    IsCofiniteSubspace (generatedSubspace (B.paths : Set (RootedPath V r))) :=
  isCofiniteSubspace_generatedSubspace B.isMaximalIndependent

/-- The trivial maximal basis `{ε_r}` consisting of the empty path at `r`. -/
def root (r : V) : MaximalBasis V r where
  paths := {RootedPath.nil r}
  independent := by
    intro p q hp hq _
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hp hq
    exact hp.trans hq.symm
  maximal q := ⟨RootedPath.nil r, Finset.mem_singleton_self _, Or.inl (IsPrefix.nil_left q)⟩

@[simp]
theorem paths_root (r : V) : (root r).paths = {RootedPath.nil r} := by
  rfl

theorem generatedSubspace_root (r : V) :
    generatedSubspace ((root r).paths : Set (RootedPath V r)) = Set.univ := by
  ext q
  simp only [Set.mem_univ, iff_true]
  exact ⟨RootedPath.nil r, Finset.mem_singleton_self _, IsPrefix.nil_left q⟩

theorem existsUnique_prefix (B : MaximalBasis V r) {q : RootedPath V r}
    (hq : q ∈ generatedSubspace (B.paths : Set (RootedPath V r))) :
    ∃! b, b ∈ B.paths ∧ b ≼ₚ q := by
  rcases hq with ⟨b, hb, hbq⟩
  refine ⟨b, ⟨hb, hbq⟩, ?_⟩
  rintro b' ⟨hb', hb'q⟩
  rcases IsPrefix.totality hb'q hbq with h1 | h2
  · exact B.independent hb' hb h1
  · exact (B.independent hb hb' h2).symm

/-- The unique prefix in `B` of a path `q ∈ S(B)`. -/
noncomputable def prefixOf (B : MaximalBasis V r) {q : RootedPath V r}
    (hq : q ∈ generatedSubspace (B.paths : Set (RootedPath V r))) : RootedPath V r :=
  (B.existsUnique_prefix hq).choose

theorem prefixOf_mem (B : MaximalBasis V r) {q : RootedPath V r}
    (hq : q ∈ generatedSubspace (B.paths : Set (RootedPath V r))) :
    B.prefixOf hq ∈ B.paths :=
  (B.existsUnique_prefix hq).choose_spec.1.1

theorem prefixOf_le (B : MaximalBasis V r) {q : RootedPath V r}
    (hq : q ∈ generatedSubspace (B.paths : Set (RootedPath V r))) :
    B.prefixOf hq ≼ₚ q :=
  (B.existsUnique_prefix hq).choose_spec.1.2

theorem prefixOf_unique (B : MaximalBasis V r) {q b : RootedPath V r}
    (hq : q ∈ generatedSubspace (B.paths : Set (RootedPath V r)))
    (hb : b ∈ B.paths) (hbq : b ≼ₚ q) : b = B.prefixOf hq :=
  (B.existsUnique_prefix hq).choose_spec.2 b ⟨hb, hbq⟩

/-- The unique suffix `s` satisfying `(B.prefixOf hq).append s = q`. -/
noncomputable def suffixOf (B : MaximalBasis V r) {q : RootedPath V r}
    (hq : q ∈ generatedSubspace (B.paths : Set (RootedPath V r))) :
    Quiver.Path (B.prefixOf hq).terminus q.terminus :=
  (B.prefixOf_le hq).exists_append.choose

theorem prefixOf_append_suffixOf (B : MaximalBasis V r) {q : RootedPath V r}
    (hq : q ∈ generatedSubspace (B.paths : Set (RootedPath V r))) :
    (B.prefixOf hq).append (B.suffixOf hq) = q :=
  (B.prefixOf_le hq).exists_append.choose_spec.symm

theorem generatedSubspace_eq_iff (B₁ B₂ : MaximalBasis V r) :
    generatedSubspace (B₁.paths : Set (RootedPath V r)) =
      generatedSubspace (B₂.paths : Set (RootedPath V r)) ↔ B₁.paths = B₂.paths := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  ext b
  constructor
  · intro hb
    have hb₁ : b ∈ generatedSubspace (B₁.paths : Set (RootedPath V r)) := ⟨b, hb, IsPrefix.refl b⟩
    rw [h] at hb₁
    rcases hb₁ with ⟨b₂, hb₂, hb₂b⟩
    have hb₂' : b₂ ∈ generatedSubspace (B₂.paths : Set (RootedPath V r)) :=
      ⟨b₂, hb₂, IsPrefix.refl b₂⟩
    rw [← h] at hb₂'
    rcases hb₂' with ⟨b₁, hb₁', hb₁b₂⟩
    obtain rfl := B₁.independent hb₁' hb (hb₁b₂.trans hb₂b)
    obtain rfl := IsPrefix.antisymm hb₁b₂ hb₂b
    exact hb₂
  · intro hb
    have hb₂ : b ∈ generatedSubspace (B₂.paths : Set (RootedPath V r)) := ⟨b, hb, IsPrefix.refl b⟩
    rw [← h] at hb₂
    rcases hb₂ with ⟨b₁, hb₁, hb₁b⟩
    have hb₁' : b₁ ∈ generatedSubspace (B₁.paths : Set (RootedPath V r)) :=
      ⟨b₁, hb₁, IsPrefix.refl b₁⟩
    rw [h] at hb₁'
    rcases hb₁' with ⟨b₂, hb₂', hb₂b₁⟩
    obtain rfl := B₂.independent hb₂' hb (hb₂b₁.trans hb₁b)
    obtain rfl := IsPrefix.antisymm hb₂b₁ hb₁b
    exact hb₁

/-- Simple expansion `B^p` of a basis `B` at a non-sink leaf `p ∈ B`. -/
noncomputable def simpleExpand [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (B : MaximalBasis V r) (p : RootedPath V r) (hp : p ∈ B.paths)
    (hne : Nonempty (Σ w : V, p.terminus ⟶ w)) : MaximalBasis V r := by
  classical
  have : ∀ v : V, Fintype (Σ w : V, v ⟶ w) := fun v => Fintype.ofFinite _
  refine
    { paths := B.paths.erase p ∪
        Finset.univ.image (fun e : Σ w : V, p.terminus ⟶ w => p.appendEdge e.2)
      independent := ?_
      maximal := ?_ }
  · intro x y hx hy hxy
    simp only [Finset.coe_union, Finset.coe_erase, Finset.coe_image, Finset.coe_univ,
      Set.image_univ, Set.mem_union, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff,
      Set.mem_range] at hx hy
    rcases hx with ⟨hxB, hxp⟩ | ⟨⟨w₁, e₁⟩, rfl⟩
    · rcases hy with ⟨hyB, _⟩ | ⟨⟨w₂, e₂⟩, rfl⟩
      · exact B.independent hxB hyB hxy
      · rcases (IsPrefix.le_appendEdge_iff e₂).1 hxy with h_eq | hxp'
        · exact False.elim (hxp (h_eq.trans
            (B.independent hp (h_eq ▸ hxB) (IsPrefix.appendEdge_right p e₂)).symm))
        · exact False.elim (hxp (B.independent hxB hp hxp'))
    · rcases hy with ⟨hyB, hyp⟩ | ⟨⟨w₂, e₂⟩, rfl⟩
      · exact False.elim
          (hyp (B.independent hp hyB ((IsPrefix.appendEdge_right p e₁).trans hxy)).symm)
      · rcases (IsPrefix.le_appendEdge_iff e₂).1 hxy with h_eq | h_le
        · exact h_eq
        · have hlen := h_le.length_le
          simp at hlen
  · intro q
    obtain ⟨b, hbB, hcomp⟩ := B.maximal q
    by_cases hbp : b = p
    · subst hbp
      rcases hcomp with hbq | hqb
      · rcases hbq.eq_or_appendEdge_le with rfl | ⟨w, e, heq⟩
        · obtain ⟨⟨w, e⟩⟩ := hne
          exact ⟨b.appendEdge e,
            Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨w, e⟩, Finset.mem_univ _, rfl⟩),
            Or.inr (IsPrefix.appendEdge_right b e)⟩
        · exact ⟨b.appendEdge e,
            Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨w, e⟩, Finset.mem_univ _, rfl⟩),
            Or.inl heq⟩
      · obtain ⟨⟨w, e⟩⟩ := hne
        exact ⟨b.appendEdge e,
          Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨w, e⟩, Finset.mem_univ _, rfl⟩),
          Or.inr (hqb.trans (IsPrefix.appendEdge_right b e))⟩
    · exact ⟨b, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hbp, hbB⟩), hcomp⟩

@[simp]
theorem mem_paths_simpleExpand_iff [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (B : MaximalBasis V r) (p : RootedPath V r) (hp : p ∈ B.paths)
    (hne : Nonempty (Σ w : V, p.terminus ⟶ w)) (q : RootedPath V r) :
    q ∈ (B.simpleExpand p hp hne).paths ↔
      (q ≠ p ∧ q ∈ B.paths) ∨ ∃ (w : V) (e : p.terminus ⟶ w), q = p.appendEdge e := by
  classical
  simp only [simpleExpand, Finset.mem_union, Finset.mem_erase, Finset.mem_image, Finset.mem_univ,
    true_and, Sigma.exists]
  exact ⟨fun h => h.imp id (fun ⟨w, e, heq⟩ => ⟨w, e, heq.symm⟩),
    fun h => h.imp id (fun ⟨w, e, heq⟩ => ⟨w, e, heq.symm⟩)⟩

theorem paths_simpleExpand [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (B : MaximalBasis V r) (p : RootedPath V r) (hp : p ∈ B.paths)
    (hne : Nonempty (Σ w : V, p.terminus ⟶ w))
    [DecidableEq (RootedPath V r)] [Fintype (Σ w : V, p.terminus ⟶ w)] :
    (B.simpleExpand p hp hne).paths =
      B.paths.erase p ∪
        Finset.univ.image (fun e : Σ w : V, p.terminus ⟶ w => p.appendEdge e.2) := by
  ext q
  simp only [mem_paths_simpleExpand_iff, Finset.mem_union, Finset.mem_erase, Finset.mem_image,
    Finset.mem_univ, true_and, Sigma.exists]
  exact ⟨fun h => h.imp id (fun ⟨w, e, heq⟩ => ⟨w, e, heq.symm⟩),
    fun h => h.imp id (fun ⟨w, e, heq⟩ => ⟨w, e, heq.symm⟩)⟩

theorem generatedSubspace_simpleExpand [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (B : MaximalBasis V r) (p : RootedPath V r) (hp : p ∈ B.paths)
    (hne : Nonempty (Σ w : V, p.terminus ⟶ w)) :
    generatedSubspace ((B.simpleExpand p hp hne).paths : Set (RootedPath V r)) =
      generatedSubspace (B.paths : Set (RootedPath V r)) \ {p} := by
  ext q
  simp only [simpleExpand, generatedSubspace, Finset.coe_union, Finset.coe_erase,
    Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_ofPred_eq, Set.mem_union,
    Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro ⟨b, ⟨hbB, hbp⟩ | ⟨⟨w, e⟩, rfl⟩, hbq⟩
    · refine ⟨⟨b, hbB, hbq⟩, ?_⟩
      rintro rfl
      exact hbp (B.independent hbB hp hbq)
    · refine ⟨⟨p, hp, (IsPrefix.appendEdge_right p e).trans hbq⟩, ?_⟩
      rintro rfl
      have hlen := hbq.length_le
      simp at hlen
  · rintro ⟨⟨b, hbB, hbq⟩, hqp⟩
    by_cases hbp : b = p
    · subst hbp
      rcases hbq.eq_or_appendEdge_le with rfl | ⟨w, e, heq⟩
      · exact False.elim (hqp rfl)
      · exact ⟨b.appendEdge e, Or.inr ⟨⟨w, e⟩, rfl⟩, heq⟩
    · exact ⟨b, Or.inl ⟨hbB, hbp⟩, hbq⟩

/-- Structural induction on finite maximal bases starting from `{ε_r}` via simple expansions. -/
theorem induction [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    {P : MaximalBasis V r → Prop}
    (hroot : P (root r))
    (hexpand : ∀ (B : MaximalBasis V r) (p : RootedPath V r) (hp : p ∈ B.paths)
      (hne : Nonempty (Σ w : V, p.terminus ⟶ w)), P B → P (B.simpleExpand p hp hne))
    (B : MaximalBasis V r) : P B := by
  classical
  have : ∀ v : V, Fintype (Σ w : V, v ⟶ w) := fun v => Fintype.ofFinite _
  have hfin : ∀ B' : MaximalBasis V r,
      (generatedSubspace (B'.paths : Set (RootedPath V r)))ᶜ.Finite :=
    fun B' => (B'.isCofiniteSubspace).1
  suffices h : ∀ (n : ℕ) (B' : MaximalBasis V r),
      (generatedSubspace (B'.paths : Set (RootedPath V r)))ᶜ.ncard = n → P B' from
    h _ B rfl
  intro n
  induction n with
  | zero =>
    intro B' hn
    have hemp : (generatedSubspace (B'.paths : Set (RootedPath V r)))ᶜ = ∅ :=
      (Set.ncard_eq_zero (hfin B')).1 hn
    have hnil_mem : RootedPath.nil r ∈ generatedSubspace (B'.paths : Set (RootedPath V r)) := by
      rw [← Set.notMem_compl_iff, hemp]
      exact Set.notMem_empty _
    rcases hnil_mem with ⟨b, hbB', hbnil⟩
    have hbeq : b = RootedPath.nil r :=
      IsPrefix.antisymm hbnil (IsPrefix.nil_left b)
    subst hbeq
    have hpaths : B'.paths = {RootedPath.nil r} := by
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨fun hx => (B'.independent hbB' hx (IsPrefix.nil_left x)).symm, fun hx => hx ▸ hbB'⟩
    have hBeq : B' = root r := by
      ext1
      exact hpaths
    rwa [hBeq]
  | succ n ih =>
    intro B' hn
    have hnonempty : B'.paths.Nonempty := by
      obtain ⟨b, hb, _⟩ := B'.maximal (RootedPath.nil r)
      exact ⟨b, hb⟩
    obtain ⟨b₀, hb₀B', hb₀sup⟩ := Finset.exists_mem_eq_sup' hnonempty RootedPath.length
    have hb₀max : ∀ b ∈ B'.paths, b.length ≤ b₀.length := by
      intro b hb
      rw [← hb₀sup]
      exact Finset.le_sup' RootedPath.length hb
    have hb₀_ne_nil : b₀ ≠ RootedPath.nil r := by
      intro hnil
      have hall_nil : ∀ b ∈ B'.paths, b = RootedPath.nil r := by
        intro b hb
        have hlen := hb₀max b hb
        rw [hnil, RootedPath.length_nil] at hlen
        exact RootedPath.eq_nil_of_length_zero (Nat.eq_zero_of_le_zero hlen)
      have hpaths : B'.paths = {RootedPath.nil r} := by
        ext x
        simp only [Finset.mem_singleton]
        exact ⟨hall_nil x, fun hx => hx ▸ (hnil ▸ hb₀B')⟩
      have hBeq : B' = root r := by
        ext1
        exact hpaths
      rw [hBeq] at hn
      have hsub : generatedSubspace ((root r).paths : Set (RootedPath V r)) = Set.univ := by
        ext q
        simp only [Set.mem_univ, iff_true]
        exact ⟨RootedPath.nil r, Finset.mem_singleton_self _, IsPrefix.nil_left q⟩
      rw [hsub, Set.compl_univ, Set.ncard_empty] at hn
      omega
    rcases hb₀B'_decomp : b₀ with ⟨w₀, p₀_path⟩
    cases p₀_path with
    | nil => exact False.elim (hb₀_ne_nil hb₀B'_decomp)
    | @cons u₀ _ p_path e₀ =>
      set p : RootedPath V r := ⟨u₀, p_path⟩
      have hb₀_eq : b₀ = p.appendEdge e₀ := hb₀B'_decomp
      subst hb₀_eq
      have hne : Nonempty (Σ w : V, p.terminus ⟶ w) := ⟨⟨w₀, e₀⟩⟩
      have hall_children : ∀ e : Σ w : V, p.terminus ⟶ w, p.appendEdge e.2 ∈ B'.paths := by
        intro ⟨w, e⟩
        obtain ⟨b, hbB', hcomp⟩ := B'.maximal (p.appendEdge e)
        rcases hcomp with hle | hge
        · rcases (IsPrefix.le_appendEdge_iff e).1 hle with rfl | hbp
          · exact hbB'
          · exfalso
            have hb_lt_b₀ : b ≠ p.appendEdge e₀ := by
              rintro rfl
              have hlen := hbp.length_le
              simp only [p, RootedPath.length, RootedPath.appendEdge,
                Quiver.Path.length_cons] at hlen
              omega
            exact hb_lt_b₀ (B'.independent hbB' hb₀B' (hbp.trans (IsPrefix.appendEdge_right p e₀)))
        · rcases hge with ⟨s, hs⟩
          have hlen := congrArg RootedPath.length hs
          have hmax : b.length ≤ p.length + 1 := hb₀max b hbB'
          rw [RootedPath.length_append, RootedPath.length_appendEdge] at hlen
          have hs0 : s.length = 0 := by omega
          obtain rfl := Quiver.Path.eq_of_length_zero s hs0
          obtain rfl := Quiver.Path.eq_nil_of_length_zero s hs0
          have hb_eq : b = p.appendEdge e := hs
          exact hb_eq ▸ hbB'
      let children : Finset (RootedPath V r) :=
        Finset.univ.image (fun e : Σ w : V, p.terminus ⟶ w => p.appendEdge e.2)
      let B₀_paths : Finset (RootedPath V r) := insert p (B'.paths \ children)
      have hp_not_mem_B' : p ∉ B'.paths := by
        intro hpB'
        have := B'.independent hpB' hb₀B' (IsPrefix.appendEdge_right p e₀)
        have hlen := congrArg RootedPath.length this
        simp only [p, RootedPath.length, RootedPath.appendEdge, Quiver.Path.length_cons] at hlen
        omega
      let B₀ : MaximalBasis V r :=
        { paths := B₀_paths
          independent := by
            intro x y hx hy hxy
            simp only [B₀_paths, Finset.coe_insert, Finset.coe_sdiff, Set.mem_insert_iff,
              Set.mem_sdiff, Finset.mem_coe] at hx hy
            rcases hx with rfl | ⟨hxB', hxch⟩
            · rcases hy with rfl | ⟨hyB', hych⟩
              · rfl
              · exfalso
                rcases hxy.eq_or_appendEdge_le with rfl | ⟨w, e, heq⟩
                · exact hp_not_mem_B' hyB'
                · have hchild_mem : p.appendEdge e ∈ B'.paths := hall_children ⟨w, e⟩
                  obtain rfl := B'.independent hchild_mem hyB' heq
                  exact hych (Finset.mem_image.2 ⟨⟨w, e⟩, Finset.mem_univ _, rfl⟩)
            · rcases hy with rfl | ⟨hyB', _⟩
              · exfalso
                have hx_eq_b₀ := B'.independent hxB' hb₀B'
                  (hxy.trans (IsPrefix.appendEdge_right p e₀))
                subst hx_eq_b₀
                have hlen := hxy.length_le
                simp only [p, RootedPath.length, RootedPath.appendEdge,
                  Quiver.Path.length_cons] at hlen
                omega
              · exact B'.independent hxB' hyB' hxy
          maximal := by
            intro q
            obtain ⟨b, hbB', hcomp⟩ := B'.maximal q
            by_cases hbch : b ∈ children
            · obtain ⟨⟨w, e⟩, _, rfl⟩ := Finset.mem_image.1 hbch
              refine ⟨p, Finset.mem_insert_self _ _, ?_⟩
              rcases hcomp with hle | hge
              · exact Or.inl ((IsPrefix.appendEdge_right p e).trans hle)
              · rcases (IsPrefix.le_appendEdge_iff e).1 hge with rfl | hqp
                · exact Or.inl (IsPrefix.appendEdge_right p e)
                · exact Or.inr hqp
            · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hbB', hbch⟩), hcomp⟩ }
      have hpB₀ : p ∈ B₀.paths := Finset.mem_insert_self _ _
      have hexp_eq : B₀.simpleExpand p hpB₀ hne = B' := by
        ext1
        simp only [simpleExpand, B₀, B₀_paths, children]
        ext x
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_sdiff,
          Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨hxp, rfl | ⟨hx, _⟩⟩ | ⟨e, rfl⟩)
          · exact False.elim (hxp rfl)
          · exact hx
          · exact hall_children e
        · intro hx
          by_cases hxch : ∃ e : Σ w : V, p.terminus ⟶ w, p.appendEdge e.2 = x
          · exact Or.inr hxch
          · refine Or.inl ⟨?_, Or.inr ⟨hx, hxch⟩⟩
            rintro rfl
            exact hp_not_mem_B' hx
      have hsub_eq : generatedSubspace (B'.paths : Set (RootedPath V r)) =
          generatedSubspace (B₀.paths : Set (RootedPath V r)) \ {p} := by
        rw [← hexp_eq]
        exact generatedSubspace_simpleExpand B₀ p hpB₀ hne
      have hp_mem_B₀_sub : p ∈ generatedSubspace (B₀.paths : Set (RootedPath V r)) :=
        ⟨p, hpB₀, IsPrefix.refl p⟩
      have hcompl_eq : (generatedSubspace (B'.paths : Set (RootedPath V r)))ᶜ =
          insert p (generatedSubspace (B₀.paths : Set (RootedPath V r)))ᶜ := by
        rw [hsub_eq, Set.compl_sdiff, Set.union_comm, Set.union_singleton]
      have hncard : (generatedSubspace (B₀.paths : Set (RootedPath V r)))ᶜ.ncard = n := by
        rw [hcompl_eq, Set.ncard_insert_of_notMem (Set.notMem_compl_iff.2 hp_mem_B₀_sub) (hfin B₀)]
          at hn
        exact Nat.succ.inj hn
      rw [← hexp_eq]
      exact hexpand B₀ p hpB₀ hne (ih B₀ hncard)

/-- Existence of a finite maximal basis refining a given finite set of rooted paths. -/
theorem exists_refining [∀ v : V, Finite (Σ w : V, v ⟶ w)] (F : Finset (RootedPath V r)) :
    ∃ B : MaximalBasis V r, ∀ f ∈ F, ∃ b ∈ B.paths, f ≼ₚ b := by
  classical
  let weight : MaximalBasis V r → ℕ := fun B =>
    ∑ f ∈ F, ∑ b ∈ B.paths, if b ≼ₚ f ∧ b ≠ f then f.length - b.length else 0
  suffices h : ∀ (k : ℕ) (B : MaximalBasis V r), weight B = k →
      ∃ B' : MaximalBasis V r, ∀ f ∈ F, ∃ b ∈ B'.paths, f ≼ₚ b from
    h (weight (root r)) (root r) rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro B hk
    by_cases hdone : ∀ f ∈ F, ∃ b ∈ B.paths, f ≼ₚ b
    · exact ⟨B, hdone⟩
    · push Not at hdone
      obtain ⟨f₀, hf₀F, hno⟩ := hdone
      obtain ⟨b₀, hb₀B, hcomp⟩ := B.maximal f₀
      rcases hcomp with hb₀f₀ | hf₀b₀
      · have hne_bf : b₀ ≠ f₀ := by
          rintro rfl
          exact hno b₀ hb₀B (IsPrefix.refl b₀)
        obtain ⟨w, e, heq⟩ := hb₀f₀.eq_or_appendEdge_le.resolve_left hne_bf
        have hne_out : Nonempty (Σ w : V, b₀.terminus ⟶ w) := ⟨⟨w, e⟩⟩
        let B₁ := B.simpleExpand b₀ hb₀B hne_out
        have hle_all : ∀ f ∈ F,
            (∑ b ∈ B₁.paths, if b ≼ₚ f ∧ b ≠ f then f.length - b.length else 0) ≤
              ∑ b ∈ B.paths, if b ≼ₚ f ∧ b ≠ f then f.length - b.length else 0 := by
          intro f _
          dsimp [B₁, simpleExpand]
          have : ∀ v : V, Fintype (Σ w : V, v ⟶ w) := fun v => Fintype.ofFinite _
          have hdisj : Disjoint (B.paths.erase b₀)
              (Finset.univ.image (fun e' : Σ w : V, b₀.terminus ⟶ w => b₀.appendEdge e'.2)) := by
            rw [Finset.disjoint_left]
            intro x hx hximg
            rw [Finset.mem_erase] at hx
            obtain ⟨⟨w', e'⟩, _, rfl⟩ := Finset.mem_image.1 hximg
            exact hx.1 (B.independent hb₀B hx.2 (IsPrefix.appendEdge_right b₀ e')).symm
          have hB_split : ∑ b ∈ B.paths, (if b ≼ₚ f ∧ b ≠ f then f.length - b.length else 0) =
              (if b₀ ≼ₚ f ∧ b₀ ≠ f then f.length - b₀.length else 0) +
                ∑ b ∈ B.paths.erase b₀, (if b ≼ₚ f ∧ b ≠ f then f.length - b.length else 0) :=
            (Finset.add_sum_erase B.paths _ hb₀B).symm
          rw [hB_split]
          simp only [ne_eq]
          rw [Finset.sum_union (by convert hdisj), add_comm]
          refine Nat.add_le_add_right ?_ _
          by_cases hbf : b₀ ≼ₚ f ∧ ¬b₀ = f
          · split_ifs
            obtain ⟨w', e', heq'⟩ := hbf.1.eq_or_appendEdge_le.resolve_left hbf.2
            have hsum_eq :
                ∑ b ∈ Finset.univ.image
                    (fun e'' : Σ w : V, b₀.terminus ⟶ w => b₀.appendEdge e''.2),
                    (if b ≼ₚ f ∧ ¬b = f then f.length - b.length else 0) =
                  if b₀.appendEdge e' ≼ₚ f ∧ ¬b₀.appendEdge e' = f then
                    f.length - (b₀.appendEdge e').length else 0 := by
              refine Finset.sum_eq_single (b₀.appendEdge e') ?_ ?_
              · intro x hx hne_x
                split_ifs with hxf
                · exfalso
                  obtain ⟨⟨w'', e''⟩, _, rfl⟩ := Finset.mem_image.1 hx
                  rcases IsPrefix.totality hxf.1 heq' with h1 | h2
                  · rcases (IsPrefix.le_appendEdge_iff e').1 h1 with h_eq | hle'
                    · exact hne_x h_eq
                    · have := hle'.length_le; simp at this
                  · rcases (IsPrefix.le_appendEdge_iff e'').1 h2 with h_eq | hle'
                    · exact hne_x h_eq.symm
                    · have := hle'.length_le; simp at this
                · rfl
              · intro hnot
                exact False.elim (hnot (Finset.mem_image.2 ⟨⟨w', e'⟩, Finset.mem_univ _, rfl⟩))
            convert hsum_eq.trans_le ?_ using 1
            · congr 1; ext x; simp
            · split_ifs
              · simp only [RootedPath.length_appendEdge]
                omega
              · exact Nat.zero_le _
          · split_ifs
            refine Finset.sum_nonpos fun x hx => ?_
            split_ifs with hxf
            · exfalso
              obtain ⟨⟨w', e'⟩, _, rfl⟩ := Finset.mem_image.1 hx
              have hb₀_le : b₀ ≼ₚ f := (IsPrefix.appendEdge_right b₀ e').trans hxf.1
              have hb₀_ne : b₀ ≠ f := by
                rintro rfl
                have := hxf.1.length_le; simp at this
              exact hbf ⟨hb₀_le, hb₀_ne⟩
            · exact le_rfl
        have hlt_f₀ :
            (∑ b ∈ B₁.paths, if b ≼ₚ f₀ ∧ b ≠ f₀ then f₀.length - b.length else 0) <
              ∑ b ∈ B.paths, if b ≼ₚ f₀ ∧ b ≠ f₀ then f₀.length - b.length else 0 := by
          dsimp [B₁, simpleExpand]
          have : ∀ v : V, Fintype (Σ w : V, v ⟶ w) := fun v => Fintype.ofFinite _
          have hdisj : Disjoint (B.paths.erase b₀)
              (Finset.univ.image (fun e' : Σ w : V, b₀.terminus ⟶ w => b₀.appendEdge e'.2)) := by
            rw [Finset.disjoint_left]
            intro x hx hximg
            rw [Finset.mem_erase] at hx
            obtain ⟨⟨w', e'⟩, _, rfl⟩ := Finset.mem_image.1 hximg
            exact hx.1 (B.independent hb₀B hx.2 (IsPrefix.appendEdge_right b₀ e')).symm
          have hB_split : ∑ b ∈ B.paths, (if b ≼ₚ f₀ ∧ b ≠ f₀ then f₀.length - b.length else 0) =
              (if b₀ ≼ₚ f₀ ∧ b₀ ≠ f₀ then f₀.length - b₀.length else 0) +
                ∑ b ∈ B.paths.erase b₀,
                  (if b ≼ₚ f₀ ∧ b ≠ f₀ then f₀.length - b.length else 0) :=
            (Finset.add_sum_erase B.paths _ hb₀B).symm
          rw [hB_split]
          simp only [ne_eq]
          rw [Finset.sum_union (by convert hdisj), add_comm]
          split_ifs with hbf0
          · refine Nat.add_lt_add_right ?_ _
            have hsum_eq :
                ∑ b ∈ Finset.univ.image
                    (fun e' : Σ w : V, b₀.terminus ⟶ w => b₀.appendEdge e'.2),
                    (if b ≼ₚ f₀ ∧ ¬b = f₀ then f₀.length - b.length else 0) =
                  if b₀.appendEdge e ≼ₚ f₀ ∧ ¬b₀.appendEdge e = f₀ then
                    f₀.length - (b₀.appendEdge e).length else 0 := by
              refine Finset.sum_eq_single (b₀.appendEdge e) ?_ ?_
              · intro x hx hne_x
                split_ifs with hxf
                · exfalso
                  obtain ⟨⟨w'', e''⟩, _, rfl⟩ := Finset.mem_image.1 hx
                  rcases IsPrefix.totality hxf.1 heq with h1 | h2
                  · rcases (IsPrefix.le_appendEdge_iff e).1 h1 with h_eq | hle'
                    · exact hne_x h_eq
                    · have := hle'.length_le; simp at this
                  · rcases (IsPrefix.le_appendEdge_iff e'').1 h2 with h_eq | hle'
                    · exact hne_x h_eq.symm
                    · have := hle'.length_le; simp at this
                · rfl
              · intro hnot
                exact False.elim (hnot (Finset.mem_image.2 ⟨⟨w, e⟩, Finset.mem_univ _, rfl⟩))
            convert hsum_eq.trans_lt ?_ using 1
            · congr 1; ext x; simp
            · have hlen_gt : b₀.length < f₀.length := by
                have := heq.length_le
                simp at this
                omega
              split_ifs
              · simp only [RootedPath.length_appendEdge]
                omega
              · omega
          · exact False.elim (hbf0 ⟨hb₀f₀, hne_bf⟩)
        have hlt : weight B₁ < k := by
          rw [← hk]
          dsimp [weight]
          rw [← Finset.add_sum_erase F _ hf₀F, ← Finset.add_sum_erase F _ hf₀F]
          exact add_lt_add_of_lt_of_le hlt_f₀
            (Finset.sum_le_sum fun f hf => hle_all f (Finset.mem_of_mem_erase hf))
        exact ih (weight B₁) hlt B₁ rfl
      · exact False.elim (hno b₀ hb₀B hf₀b₀)

/-- Common refinement of two finite maximal bases. -/
theorem exists_common_refinement [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (B₁ B₂ : MaximalBasis V r) :
    ∃ C : MaximalBasis V r,
      (∀ b ∈ B₁.paths, ∃ c ∈ C.paths, b ≼ₚ c) ∧
      (∀ b ∈ B₂.paths, ∃ c ∈ C.paths, b ≼ₚ c) := by
  classical
  obtain ⟨C, hC⟩ := exists_refining (B₁.paths ∪ B₂.paths)
  exact ⟨C, fun b hb => hC b (Finset.mem_union_left _ hb),
    fun b hb => hC b (Finset.mem_union_right _ hb)⟩

/-- Restriction of a basis `B` below a path `m` that has a descendant in `B`. -/
noncomputable def suffixBasis (B : MaximalBasis V r) (m : RootedPath V r)
    (hm : ∃ b ∈ B.paths, m ≼ₚ b) : MaximalBasis V m.terminus := by
  classical
  rcases m with ⟨wm, pm⟩
  dsimp only [RootedPath.terminus] at *
  let sPaths : Finset (RootedPath V wm) :=
    B.paths.biUnion fun b =>
      if h : (⟨wm, pm⟩ : RootedPath V r) ≼ₚ b then {⟨b.terminus, h.choose⟩} else ∅
  have hmem : ∀ s : RootedPath V wm,
      s ∈ sPaths ↔ (⟨s.1, pm.comp s.2⟩ : RootedPath V r) ∈ B.paths := by
    intro s
    simp only [sPaths, Finset.mem_biUnion]
    constructor
    · rintro ⟨b, hbB, hif⟩
      split_ifs at hif with hmb
      · rw [Finset.mem_singleton] at hif
        have hms : (⟨s.1, pm.comp s.2⟩ : RootedPath V r) = b := by
          rw [hif]
          exact hmb.choose_spec.symm
        rwa [hms]
      · exact False.elim (Finset.notMem_empty s hif)
    · intro hms
      have hle : (⟨wm, pm⟩ : RootedPath V r) ≼ₚ ⟨s.1, pm.comp s.2⟩ :=
        (IsPrefix.mk_iff pm (pm.comp s.2)).2 ⟨s.2, rfl⟩
      refine ⟨⟨s.1, pm.comp s.2⟩, hms, ?_⟩
      rw [dite_eq_left hle, Finset.mem_singleton]
      ext
      · rfl
      · apply heq_of_eq
        have hspec := hle.choose_spec.symm
        injection hspec with _ hq
        exact Quiver.Path.comp_inj_right.1 hq.symm
  refine
    { paths := sPaths
      independent := ?_
      maximal := ?_ }
  · intro s₁ s₂ hs₁ hs₂ hs₁₂
    rw [Finset.mem_coe, hmem] at hs₁ hs₂
    rcases s₁ with ⟨w₁, ps₁⟩
    rcases s₂ with ⟨w₂, ps₂⟩
    obtain ⟨t, rfl⟩ := (IsPrefix.mk_iff ps₁ ps₂).1 hs₁₂
    have hle : (⟨w₁, pm.comp ps₁⟩ : RootedPath V r) ≼ₚ ⟨w₂, pm.comp (ps₁.comp t)⟩ :=
      (IsPrefix.mk_iff (pm.comp ps₁) (pm.comp (ps₁.comp t))).2
        ⟨t, (RootedPath.path_comp_assoc pm ps₁ t).symm⟩
    have heq := B.independent hs₁ hs₂ hle
    injection heq with hw hq
    subst hw
    exact Sigma.ext rfl (heq_of_eq (Quiver.Path.comp_inj_right.1 (eq_of_heq hq)))
  · intro q
    obtain ⟨b, hbB, hcomp⟩ := B.maximal ⟨q.1, pm.comp q.2⟩
    rcases b with ⟨wb, pb⟩
    rcases hcomp with hle | hge
    · rcases IsPrefix.totality hle ((IsPrefix.mk_iff pm (pm.comp q.2)).2 ⟨q.2, rfl⟩) with hbm | hmb
      · obtain ⟨b₀, hb₀B, hmb₀⟩ := hm
        have hb_eq_b₀ := B.independent hbB hb₀B (hbm.trans hmb₀)
        have hmb_eq : (⟨wm, pm⟩ : RootedPath V r) = ⟨wb, pb⟩ :=
          IsPrefix.antisymm (hb_eq_b₀ ▸ hmb₀) hbm
        refine ⟨RootedPath.nil wm, (hmem _).2 ?_, Or.inl (IsPrefix.nil_left q)⟩
        simpa [RootedPath.nil, Quiver.Path.comp_nil, ← hmb_eq] using hbB
      · obtain ⟨s, rfl⟩ := (IsPrefix.mk_iff pm pb).1 hmb
        refine ⟨⟨wb, s⟩, (hmem _).2 hbB, Or.inl ?_⟩
        obtain ⟨t, ht⟩ := (IsPrefix.mk_iff (pm.comp s) (pm.comp q.2)).1 hle
        rw [RootedPath.path_comp_assoc] at ht
        exact (IsPrefix.mk_iff s q.2).2 ⟨t, Quiver.Path.comp_inj_right.1 ht⟩
    · have hmb : (⟨wm, pm⟩ : RootedPath V r) ≼ₚ ⟨wb, pb⟩ :=
        ((IsPrefix.mk_iff pm (pm.comp q.2)).2 ⟨q.2, rfl⟩).trans hge
      obtain ⟨s, rfl⟩ := (IsPrefix.mk_iff pm pb).1 hmb
      refine ⟨⟨wb, s⟩, (hmem _).2 hbB, Or.inr ?_⟩
      obtain ⟨t, ht⟩ := (IsPrefix.mk_iff (pm.comp q.2) (pm.comp s)).1 hge
      rw [RootedPath.path_comp_assoc] at ht
      exact (IsPrefix.mk_iff q.2 s).2 ⟨t, Quiver.Path.comp_inj_right.1 ht⟩

theorem mem_suffixBasis_iff (B : MaximalBasis V r) (m : RootedPath V r)
    (hm : ∃ b ∈ B.paths, m ≼ₚ b) (s : RootedPath V m.terminus) :
    s ∈ (B.suffixBasis m hm).paths ↔ m.append s.2 ∈ B.paths := by
  classical
  rcases m with ⟨wm, pm⟩
  dsimp only [RootedPath.terminus] at s ⊢
  change s ∈ B.paths.biUnion
    (fun b => if h : (⟨wm, pm⟩ : RootedPath V r) ≼ₚ b then {⟨b.terminus, h.choose⟩} else ∅) ↔
    (⟨s.1, pm.comp s.2⟩ : RootedPath V r) ∈ B.paths
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨b, hbB, hif⟩
    split_ifs at hif with hmb
    · rw [Finset.mem_singleton] at hif
      have hms : (⟨s.1, pm.comp s.2⟩ : RootedPath V r) = b := by
        rw [hif]
        exact hmb.choose_spec.symm
      rwa [hms]
    · exact False.elim (Finset.notMem_empty s hif)
  · intro hms
    have hle : (⟨wm, pm⟩ : RootedPath V r) ≼ₚ ⟨s.1, pm.comp s.2⟩ :=
      (IsPrefix.mk_iff pm (pm.comp s.2)).2 ⟨s.2, rfl⟩
    refine ⟨⟨s.1, pm.comp s.2⟩, hms, ?_⟩
    rw [dite_eq_left hle, Finset.mem_singleton]
    ext
    · rfl
    · apply heq_of_eq
      have hspec := hle.choose_spec.symm
      injection hspec with _ hq
      exact Quiver.Path.comp_inj_right.1 hq.symm

end MaximalBasis

end CofiniteAndBases

end Papers.arxiv_2504_01363
