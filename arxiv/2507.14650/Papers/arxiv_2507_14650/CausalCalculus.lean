module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Ceragioli, Giuseppe Primiero, "A
   Proof System with Causal Labels (Part I): checking Individual Fairness and
   Intersectionality", arXiv:2507.14650, https://arxiv.org/abs/2507.14650. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14650.Classifiers
public import Papers.arxiv_2507_14650.Markov

import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.NormNum

/-!
# Labeled Causal Proof System and Soundness/Completeness Repairs

Formalization of the labeled causal calculus of Section 3 (`main.tex:443-604`) of
Leonardo Ceragioli and Giuseppe Primiero, *"A Proof System with Causal Labels (Part I): checking
Individual Fairness and Intersectionality"* (`arXiv:2507.14650`), including Table 2 (`tab:Correl`),
Equation (3), and Weakening* (Equation 4, `rule:Weak2`), together with the minimal soundness repair
(adding Reverse Chain), the complete edge-overlapping repair, and the end-to-end bridge to
intersectional Individual Fairness.

## Main definitions

* `MediateCause`: inductive rules **Reflexive cause** and **Transitive cause** (`▶^N`,
  Table 2, `main.tex:528-530`).
* `LiteralPathDeriv` and `LiteralWeakeningCond`: verbatim transcription of Table 2's four path
  rules (**Chain**, **Fork**, **Collider**, **Transitivity\***, `main.tex:532-538`) and
  Conditions 1–2 of Equation (4) (`rule:Weak2`, `main.tex:556-559`).
* `SymPathDeriv` and `SymWeakeningCond`: minimal soundness repair adding **Reverse Chain**
  (equivalently symmetry of `◇`) and explicit endpoint distinctness `a ≠ t`.
* `ExactPathDeriv` and `ExactWeakeningCond`: complete repair refining **Transitivity\*** to
  edge-overlapping path composition.
* `PartialContext` and `CausalTNDPQDeriv`: extended **TNDPQ** sequent calculus with causal labels
  (Equations 3–4, `main.tex:458-460,546-560`).
* `CausalModel.toEmpiricalClassifier`: conditional classifier on `(A, X, Vt)` induced by a finite
  `CausalModel` on `(A ⊕ X) ⊕ Unit`.

## Main results

* `isDescendant_iff_exists_mediateCause`: exact correspondence between `MediateCause` and causal
  descendants.
* `symWeakeningCond_implies_dSeparated` and `symWeakeningCond_implies_condIndep`: **Soundness**
  of the minimal repair (Table 2 + Reverse Chain + `a ≠ t`) for Pearl's d-separation and
  Conditional Independence on finite `CausalModel`s.
* `exactWeakeningCond_iff_dSeparated`: **Soundness and Completeness** of the edge-overlapping
  causal-label calculus for Pearl's d-separation.
* `causalTNDPQ_sound`: end-to-end semantic soundness of extended **TNDPQ** Weakening* derivations
  on positive-probability contexts of any finite `CausalModel`.
* `causalWeakening_implies_intersectional_IF`: end-to-end certification of intersectional
  `IndividuallyFair` via `SymWeakeningCond` on a strictly positive finite `CausalModel`.
* `literalPathDeriv_empty_colliders_has_parent`: structural invariant showing that collider-free
  derivations in literal Table 2 can only end at vertices with an incoming causal edge.
-/

public section

namespace Papers.arxiv_2507_14650

open scoped ENNReal

section CausalLabelCalculus

variable {V : Type*} (G : CausalGraph V)

/-- Mediate causal relation `u ▶^N v` derived by **Reflexive cause** and **Transitive cause**
(Table 2, `main.tex:528-530`). -/
inductive MediateCause : V → Set V → V → Prop where
  /-- **Reflexive cause** (`main.tex:528`): `⊢ v ▶^{v} v`. -/
  | refl (v : V) : MediateCause v {v} v
  /-- **Transitive cause** (`main.tex:530`): `u ▶^N v, v ▷ w ⊢ u ▶^{N ∪ {w}} w`. -/
  | trans {u v w : V} {N : Set V} :
      MediateCause u N v → G.ImmediateCause v w → MediateCause u (N ∪ {w}) w

lemma MediateCause.left_mem {G : CausalGraph V} {u v : V} {N : Set V}
    (h : MediateCause G u N v) : u ∈ N := by
  induction h with
  | refl => exact Set.mem_singleton _
  | trans _ _ ih => exact Or.inl ih

lemma MediateCause.right_mem {G : CausalGraph V} {u v : V} {N : Set V}
    (h : MediateCause G u N v) : v ∈ N := by
  induction h with
  | refl => exact Set.mem_singleton _
  | trans _ _ _ => exact Or.inr rfl

lemma MediateCause.nonempty {G : CausalGraph V} {u v : V} {N : Set V}
    (h : MediateCause G u N v) : N.Nonempty :=
  ⟨u, h.left_mem⟩

lemma MediateCause.subset_descendants {G : CausalGraph V} {u v : V} {N : Set V}
    (h : MediateCause G u N v) : ∀ x ∈ N, G.IsDescendant u x := by
  induction h with
  | refl =>
    rintro x rfl
    exact G.isDescendant_refl _
  | trans hprev hvw ih =>
    rintro x (hx | rfl)
    · exact ih x hx
    · exact G.isDescendant_trans (ih _ hprev.right_mem) (G.isDescendant_of_immediateCause hvw)

/-- `v` is a causal descendant of `u` iff some intermediate-node set `N` witnesses
`MediateCause G u N v` (`main.tex:371-372,466`). -/
theorem isDescendant_iff_exists_mediateCause {u v : V} :
    G.IsDescendant u v ↔ ∃ N, MediateCause G u N v := by
  constructor
  · intro h
    rw [G.isDescendant_iff] at h
    induction h with
    | refl => exact ⟨{u}, .refl u⟩
    | tail _ hstep ih =>
      obtain ⟨N, hN⟩ := ih
      exact ⟨N ∪ {_}, .trans hN hstep⟩
  · rintro ⟨N, hN⟩
    exact hN.subset_descendants v hN.right_mem

/-- Literal transcription of the four path-derivation rules (**Chain**, **Fork**, **Collider**,
**Transitivity\***) of Table 2 (`tab:Correl`, `main.tex:523-540`). The subscript
`N : Set (V × Set V)` pairs each collider vertex `c` with its derived descendant-chain set `D`
(footnote 3, `main.tex:470-472`), so vertex membership in the subscript is `c ∈ Prod.fst '' N`
and descendant-set membership is `D ∈ Prod.snd '' N`. -/
inductive LiteralPathDeriv : V → Set V → Set (V × Set V) → V → Prop where
  /-- **Chain** (`main.tex:532`): `u ▷ v, v ▷ w ⊢ u ◇^{v} w`. -/
  | chain {u v w : V} :
      G.ImmediateCause u v → G.ImmediateCause v w → LiteralPathDeriv u {v} ∅ w
  /-- **Fork** (`main.tex:534`): `v ▷ u, v ▷ w ⊢ u ◇^{v} w`. -/
  | fork {u v w : V} :
      G.ImmediateCause v u → G.ImmediateCause v w → LiteralPathDeriv u {v} ∅ w
  /-- **Collider** (`main.tex:536`): `u ▷ v, w ▷ v, v ▶^D z ⊢ u ◇_{v, D} w`. -/
  | collider {u v w z : V} {D : Set V} :
      G.ImmediateCause u v → G.ImmediateCause w v → MediateCause G v D z →
      LiteralPathDeriv u ∅ {(v, D)} w
  /-- **Transitivity\*** (`main.tex:525,538`):
  `x ◇^M_N i, j ◇^O_P y ⊢ x ◇^{M ∪ O}_{N ∪ P} y` when `i ∈ O ∪ P` and `j ∈ M ∪ N`. -/
  | trans {x i j y : V} {M O : Set V} {N P : Set (V × Set V)} :
      LiteralPathDeriv x M N i → LiteralPathDeriv j O P y →
      (i ∈ O ∨ i ∈ Prod.fst '' P) → (j ∈ M ∨ j ∈ Prod.fst '' N) →
      LiteralPathDeriv x (M ∪ O) (N ∪ P) y

/-- Condition 1 of Rule (4) (`rule:Weak2`, `main.tex:557`): neither `a ▷ t` nor `t ▷ a`. -/
def Condition1 (a t : V) : Prop :=
  ¬ G.ImmediateCause a t ∧ ¬ G.ImmediateCause t a

/-- Path-blocking predicate of Condition 2 (`rule:Weak2`, `main.tex:558`):
either `M ∩ Z ≠ ∅` or some collider descendant-chain set `S` in `N` is nonempty and disjoint
from `Z`. -/
def PathBlockedBy (Z : Set V) (M : Set V) (N : Set (V × Set V)) : Prop :=
  (M ∩ Z).Nonempty ∨ ∃ p ∈ N, p.2.Nonempty ∧ Disjoint p.2 Z

lemma pathBlockedBy_union_iff {Z M O : Set V} {N P : Set (V × Set V)} :
    PathBlockedBy Z (M ∪ O) (N ∪ P) ↔ PathBlockedBy Z M N ∨ PathBlockedBy Z O P := by
  simp only [PathBlockedBy, Set.union_inter_distrib_right, Set.union_nonempty, Set.mem_union]
  constructor
  · rintro ((hM | hO) | ⟨p, hpN | hpP, hne, hdisj⟩)
    · exact Or.inl (Or.inl hM)
    · exact Or.inr (Or.inl hO)
    · exact Or.inl (Or.inr ⟨p, hpN, hne, hdisj⟩)
    · exact Or.inr (Or.inr ⟨p, hpP, hne, hdisj⟩)
  · rintro ((hM | ⟨p, hpN, hne, hdisj⟩) | (hO | ⟨p, hpP, hne, hdisj⟩))
    · exact Or.inl (Or.inl hM)
    · exact Or.inr ⟨p, Or.inl hpN, hne, hdisj⟩
    · exact Or.inl (Or.inr hO)
    · exact Or.inr ⟨p, Or.inr hpP, hne, hdisj⟩

/-- Literal Weakening* applicability criterion (Conditions 1 & 2 of Equation 4, `main.tex:556-559`)
evaluated over `LiteralPathDeriv`. -/
def LiteralWeakeningCond (Z : Set V) (a t : V) : Prop :=
  Condition1 G a t ∧ ∀ M N, LiteralPathDeriv G a M N t → PathBlockedBy Z M N

/-- Minimal soundness repair of Table 2: adds the **Reverse Chain** rule
(`w ▷ v, v ▷ u ⊢ u ◇^{v} w`, implicitly used at `main.tex:469` for `3 ◇^{4} t`). -/
inductive SymPathDeriv : V → Set V → Set (V × Set V) → V → Prop where
  /-- **Chain** (`main.tex:532`): `u ▷ v, v ▷ w ⊢ u ◇^{v} w`. -/
  | chain {u v w : V} :
      G.ImmediateCause u v → G.ImmediateCause v w → SymPathDeriv u {v} ∅ w
  /-- **Reverse Chain** (repair of Table 2, matching `main.tex:469`): `w ▷ v, v ▷ u ⊢ u ◇^{v} w`. -/
  | revChain {u v w : V} :
      G.ImmediateCause w v → G.ImmediateCause v u → SymPathDeriv u {v} ∅ w
  /-- **Fork** (`main.tex:534`): `v ▷ u, v ▷ w ⊢ u ◇^{v} w`. -/
  | fork {u v w : V} :
      G.ImmediateCause v u → G.ImmediateCause v w → SymPathDeriv u {v} ∅ w
  /-- **Collider** (`main.tex:536`): `u ▷ v, w ▷ v, v ▶^D z ⊢ u ◇_{v, D} w`. -/
  | collider {u v w z : V} {D : Set V} :
      G.ImmediateCause u v → G.ImmediateCause w v → MediateCause G v D z →
      SymPathDeriv u ∅ {(v, D)} w
  /-- **Transitivity\*** (`main.tex:525,538`). -/
  | trans {x i j y : V} {M O : Set V} {N P : Set (V × Set V)} :
      SymPathDeriv x M N i → SymPathDeriv j O P y →
      (i ∈ O ∨ i ∈ Prod.fst '' P) → (j ∈ M ∨ j ∈ Prod.fst '' N) →
      SymPathDeriv x (M ∪ O) (N ∪ P) y

lemma SymPathDeriv.of_literal {x y : V} {M : Set V} {N : Set (V × Set V)}
    (h : LiteralPathDeriv G x M N y) : SymPathDeriv G x M N y := by
  induction h with
  | chain h1 h2 => exact .chain h1 h2
  | fork h1 h2 => exact .fork h1 h2
  | collider h1 h2 hd => exact .collider h1 h2 hd
  | trans _ _ hi hj ih1 ih2 => exact .trans ih1 ih2 hi hj

/-- Adding Reverse Chain makes `SymPathDeriv` fully symmetric in its endpoints. -/
theorem SymPathDeriv.symm {x y : V} {M : Set V} {N : Set (V × Set V)}
    (h : SymPathDeriv G x M N y) : SymPathDeriv G y M N x := by
  induction h with
  | chain h1 h2 => exact .revChain h1 h2
  | revChain h1 h2 => exact .chain h1 h2
  | fork h1 h2 => exact .fork h2 h1
  | collider h1 h2 hd => exact .collider h2 h1 hd
  | @trans x i j y M O N P _ _ hi hj ih1 ih2 =>
    rw [Set.union_comm M O, Set.union_comm N P]
    exact .trans ih2 ih1 hj hi

/-- Repaired Weakening* applicability criterion using `SymPathDeriv` and distinctness `a ≠ t`. -/
def SymWeakeningCond (Z : Set V) (a t : V) : Prop :=
  a ≠ t ∧ Condition1 G a t ∧ ∀ M N, SymPathDeriv G a M N t → PathBlockedBy Z M N

/-- Exact (sound and complete) repair of Table 2: refines **Transitivity\*** to glue only
edge-overlapping paths `x - x' - ... - j - i` and `j - i - ... - y' - y`. -/
inductive ExactPathDeriv : V → V → Set V → Set (V × Set V) → V → V → Prop where
  /-- **Chain**: `u → v → w`. -/
  | chain {u v w : V} :
      G.ImmediateCause u v → G.ImmediateCause v w → ExactPathDeriv u v {v} ∅ v w
  /-- **Reverse Chain**: `u ← v ← w`. -/
  | revChain {u v w : V} :
      G.ImmediateCause w v → G.ImmediateCause v u → ExactPathDeriv u v {v} ∅ v w
  /-- **Fork**: `u ← v → w`. -/
  | fork {u v w : V} :
      G.ImmediateCause v u → G.ImmediateCause v w → ExactPathDeriv u v {v} ∅ v w
  /-- **Collider**: `u → v ← w` with descendant chain `v ▶^D z`. -/
  | collider {u v w z : V} {D : Set V} :
      G.ImmediateCause u v → G.ImmediateCause w v → MediateCause G v D z →
      ExactPathDeriv u v ∅ {(v, D)} v w
  /-- **Edge-overlapping Transitivity**: glues two paths sharing the boundary edge `(j, i)`. -/
  | trans {x x' j i y' y : V} {M O : Set V} {N P : Set (V × Set V)} :
      ExactPathDeriv x x' M N j i → ExactPathDeriv j i O P y' y →
      ExactPathDeriv x x' (M ∪ O) (N ∪ P) y' y

/-- Every edge-overlapping derivation projects to a valid `SymPathDeriv` with boundary vertices
in its intermediate-node sets. -/
lemma ExactPathDeriv.toSymPathDeriv {x x' y' y : V} {M : Set V} {N : Set (V × Set V)}
    (h : ExactPathDeriv G x x' M N y' y) :
    SymPathDeriv G x M N y ∧
      (x' ∈ M ∨ x' ∈ Prod.fst '' N) ∧ (y' ∈ M ∨ y' ∈ Prod.fst '' N) := by
  induction h with
  | chain h1 h2 => exact ⟨.chain h1 h2, Or.inl rfl, Or.inl rfl⟩
  | revChain h1 h2 => exact ⟨.revChain h1 h2, Or.inl rfl, Or.inl rfl⟩
  | fork h1 h2 => exact ⟨.fork h1 h2, Or.inl rfl, Or.inl rfl⟩
  | @collider u v w z D h1 h2 hd =>
    exact ⟨.collider h1 h2 hd, Or.inr ⟨(v, D), rfl, rfl⟩, Or.inr ⟨(v, D), rfl, rfl⟩⟩
  | trans _ _ ih1 ih2 =>
    refine ⟨.trans ih1.1 ih2.1 ih2.2.1 ih1.2.2, ?_, ?_⟩
    · rcases ih1.2.1 with hM | ⟨p, hp, rfl⟩
      · exact Or.inl (Or.inl hM)
      · exact Or.inr ⟨p, Or.inl hp, rfl⟩
    · rcases ih2.2.2 with hO | ⟨p, hp, rfl⟩
      · exact Or.inl (Or.inr hO)
      · exact Or.inr ⟨p, Or.inr hp, rfl⟩

/-- Exact Weakening* applicability criterion using `ExactPathDeriv`. -/
def ExactWeakeningCond (Z : Set V) (a t : V) : Prop :=
  a ≠ t ∧ Condition1 G a t ∧ ∀ x' y' M N, ExactPathDeriv G a x' M N y' t → PathBlockedBy Z M N

/-- Every single unblocked triple `(u, v, w)` derives an unblocked `ExactPathDeriv`. -/
private lemma exactPathDeriv_of_unblocked_triple {Z : Set V} {u v w : V}
    (h1 : G.underlying.Adj u v) (h2 : G.underlying.Adj v w)
    (hunb : ¬ G.TripleBlocked Z u v w) :
    ∃ M N, ExactPathDeriv G u v M N v w ∧ ¬ PathBlockedBy Z M N := by
  rcases G.isCollider_or_isNonCollider h1 h2 with hc | hn
  · have hanc : G.IsAncestorOfSet Z v := by
      by_contra hnot
      exact hunb ((G.tripleBlocked_of_collider_iff hc).mpr hnot)
    obtain ⟨z, hzZ, hvz⟩ := G.isAncestorOfSet_iff.mp hanc
    obtain ⟨D, hD⟩ := (isDescendant_iff_exists_mediateCause G).mp hvz
    refine ⟨∅, {(v, D)}, .collider (G.isCollider_iff.mp hc).1 (G.isCollider_iff.mp hc).2 hD, ?_⟩
    rintro (⟨x, hx, _⟩ | ⟨p, hp, _, hdisj⟩)
    · exact hx
    · rw [Set.mem_singleton_iff] at hp
      subst hp
      exact Set.disjoint_left.mp hdisj hD.right_mem hzZ
  · have hvNotZ : v ∉ Z := fun hvZ ↦ hunb ((G.tripleBlocked_of_nonCollider_iff hn).mpr hvZ)
    have hnotblock : ¬ PathBlockedBy Z {v} ∅ := by
      rintro (⟨x, rfl, hxZ⟩ | ⟨_, hp, _, _⟩)
      · exact hvNotZ hxZ
      · exact hp
    rcases G.isNonCollider_iff.mp hn with hch | hrc | hfk
    · exact ⟨{v}, ∅, .chain (G.isChain_iff.mp hch).1 (G.isChain_iff.mp hch).2, hnotblock⟩
    · exact ⟨{v}, ∅, .revChain (G.isRevChain_iff.mp hrc).1 (G.isRevChain_iff.mp hrc).2, hnotblock⟩
    · exact ⟨{v}, ∅, .fork (G.isFork_iff.mp hfk).1 (G.isFork_iff.mp hfk).2, hnotblock⟩

/-- Every unblocked walk of length `≥ 2` yields an unblocked `ExactPathDeriv`. -/
private lemma exactPathDeriv_of_unblocked_walk {Z : Set V} :
    ∀ {x y z w : V} (h1 : G.underlying.Adj x y) (h2 : G.underlying.Adj y z)
      (rest : G.underlying.Walk z w),
      ¬ G.WalkBlocked Z (.cons h1 (.cons h2 rest)) →
      ∃ y' M N, ExactPathDeriv G x y M N y' w ∧ ¬ PathBlockedBy Z M N := by
  intro x y z w h1 h2 rest
  induction rest generalizing x y with
  | nil =>
    intro hunb
    rw [CausalGraph.walkBlocked_cons_cons, CausalGraph.walkBlocked_cons_nil, or_false] at hunb
    obtain ⟨M, N, hd, hnb⟩ := exactPathDeriv_of_unblocked_triple G h1 h2 hunb
    exact ⟨y, M, N, hd, hnb⟩
  | @cons z u w hzu rest' ih =>
    intro hunb
    rw [CausalGraph.walkBlocked_cons_cons] at hunb
    push Not at hunb
    obtain ⟨M₁, N₁, hd₁, hnb₁⟩ := exactPathDeriv_of_unblocked_triple G h1 h2 hunb.1
    obtain ⟨y', M₂, N₂, hd₂, hnb₂⟩ := ih h2 hzu hunb.2
    refine ⟨y', M₁ ∪ M₂, N₁ ∪ N₂, .trans hd₁ hd₂, ?_⟩
    rw [pathBlockedBy_union_iff]
    exact not_or.mpr ⟨hnb₁, hnb₂⟩

/-- Every unblocked `ExactPathDeriv G x x' M N y' y` realizes an unblocked undirected walk in
`G.underlying` whose first step is `(x, x')` and whose last step is `(y', y)`. -/
private lemma unblocked_walk_of_exactPathDeriv {Z : Set V} {x x' y' y : V}
    {M : Set V} {N : Set (V × Set V)} (h : ExactPathDeriv G x x' M N y' y)
    (hunb : ¬ PathBlockedBy Z M N) :
    ∃ (h1 : G.underlying.Adj x x') (p : G.underlying.Walk x' y),
      ¬ p.Nil ∧
      p.penultimate = y' ∧
      ¬ G.WalkBlocked Z (.cons h1 p) := by
  induction h with
  | @chain u v w huv hvw =>
    have h1 : G.underlying.Adj u v := G.underlying_adj_iff.mpr (Or.inl huv)
    have h2 : G.underlying.Adj v w := G.underlying_adj_iff.mpr (Or.inl hvw)
    refine ⟨h1, .cons h2 .nil, by simp, rfl, ?_⟩
    rw [CausalGraph.walkBlocked_cons_cons, CausalGraph.walkBlocked_cons_nil, or_false]
    intro hb
    have hnc : G.IsNonCollider u v w :=
      G.isNonCollider_iff.mpr (Or.inl (G.isChain_iff.mpr ⟨huv, hvw⟩))
    have hvZ : v ∈ Z := (G.tripleBlocked_of_nonCollider_iff hnc).mp hb
    exact hunb (Or.inl ⟨v, rfl, hvZ⟩)
  | @revChain u v w hwv hvu =>
    have h1 : G.underlying.Adj u v := G.underlying_adj_iff.mpr (Or.inr hvu)
    have h2 : G.underlying.Adj v w := G.underlying_adj_iff.mpr (Or.inr hwv)
    refine ⟨h1, .cons h2 .nil, by simp, rfl, ?_⟩
    rw [CausalGraph.walkBlocked_cons_cons, CausalGraph.walkBlocked_cons_nil, or_false]
    intro hb
    have hnc : G.IsNonCollider u v w :=
      G.isNonCollider_iff.mpr (Or.inr (Or.inl (G.isRevChain_iff.mpr ⟨hwv, hvu⟩)))
    have hvZ : v ∈ Z := (G.tripleBlocked_of_nonCollider_iff hnc).mp hb
    exact hunb (Or.inl ⟨v, rfl, hvZ⟩)
  | @fork u v w hvu hvw =>
    have h1 : G.underlying.Adj u v := G.underlying_adj_iff.mpr (Or.inr hvu)
    have h2 : G.underlying.Adj v w := G.underlying_adj_iff.mpr (Or.inl hvw)
    refine ⟨h1, .cons h2 .nil, by simp, rfl, ?_⟩
    rw [CausalGraph.walkBlocked_cons_cons, CausalGraph.walkBlocked_cons_nil, or_false]
    intro hb
    have hnc : G.IsNonCollider u v w :=
      G.isNonCollider_iff.mpr (Or.inr (Or.inr (G.isFork_iff.mpr ⟨hvu, hvw⟩)))
    have hvZ : v ∈ Z := (G.tripleBlocked_of_nonCollider_iff hnc).mp hb
    exact hunb (Or.inl ⟨v, rfl, hvZ⟩)
  | @collider u v w z D huv hwv hD =>
    have h1 : G.underlying.Adj u v := G.underlying_adj_iff.mpr (Or.inl huv)
    have h2 : G.underlying.Adj v w := G.underlying_adj_iff.mpr (Or.inr hwv)
    refine ⟨h1, .cons h2 .nil, by simp, rfl, ?_⟩
    rw [CausalGraph.walkBlocked_cons_cons, CausalGraph.walkBlocked_cons_nil, or_false]
    intro hb
    have hcol : G.IsCollider u v w := G.isCollider_iff.mpr ⟨huv, hwv⟩
    have hnotanc : ¬ G.IsAncestorOfSet Z v := (G.tripleBlocked_of_collider_iff hcol).mp hb
    have hdisj : Disjoint D Z := by
      rw [Set.disjoint_left]
      intro d hdD hdZ
      exact hnotanc (G.isAncestorOfSet_iff.mpr ⟨d, hdZ, hD.subset_descendants d hdD⟩)
    exact hunb (Or.inr ⟨(v, D), rfl, hD.nonempty, hdisj⟩)
  | @trans x x' j i y' y M O N P hd1 hd2 ih1 ih2 =>
    rw [pathBlockedBy_union_iff] at hunb
    push Not at hunb
    obtain ⟨hx1, p₁, hp₁_ne, hp₁_pen, hp₁_unb⟩ := ih1 hunb.1
    obtain ⟨hj2, p₂, hp₂_ne, hp₂_pen, hp₂_unb⟩ := ih2 hunb.2
    -- Drop the final edge `(j, i)` of `p₁` and glue it to `(.cons hj2 p₂)`.
    have hsplit : ∀ {u v w : V} (q : G.underlying.Walk u v) (hq : ¬ q.Nil),
        q.penultimate = w →
        ∃ (q₀ : G.underlying.Walk u w) (hlast : G.underlying.Adj w v),
          q = q₀.concat hlast := by
      intro u v w q hq hpen
      induction q with
      | nil => exact absurd SimpleGraph.Walk.Nil.nil hq
      | @cons a b c hab rest ih =>
        cases rest with
        | nil =>
          simp only [SimpleGraph.Walk.penultimate] at hpen
          subst hpen
          exact ⟨.nil, hab, rfl⟩
        | cons hbd rest' =>
          have hne' : ¬ (SimpleGraph.Walk.cons hbd rest').Nil := by simp
          have hpen' : (SimpleGraph.Walk.cons hbd rest').penultimate = w := by
            simpa [SimpleGraph.Walk.penultimate] using hpen
          obtain ⟨q₀, hlast, hqeq⟩ := ih hne' hpen'
          exact ⟨.cons hab q₀, hlast, by simp [SimpleGraph.Walk.concat, hqeq]⟩
    obtain ⟨q₀, hlast, hp₁_eq⟩ := hsplit p₁ hp₁_ne hp₁_pen
    -- Build glued walk `x - x' ... j - i ... y' - y`.
    let p_glued : G.underlying.Walk x' y := q₀.append (.cons hj2 p₂)
    have hp_glued_ne : ¬ p_glued.Nil := by
      cases q₀ with
      | nil => simp [p_glued]
      | cons _ _ => simp [p_glued]
    have hp_glued_pen : p_glued.penultimate = y' := by
      cases p₂ with
      | nil => exact absurd SimpleGraph.Walk.Nil.nil hp₂_ne
      | cons h2 rest2 =>
        have hpen_step : ∀ {a b c d : V} (r : G.underlying.Walk a b)
            (e₁ : G.underlying.Adj b c) (e₂ : G.underlying.Adj c d)
            (s : G.underlying.Walk d y),
            (r.append (.cons e₁ (.cons e₂ s))).penultimate =
              (SimpleGraph.Walk.cons e₂ s).penultimate := by
          intro a b c d r e₁ e₂ s
          induction r with
          | nil => simp [SimpleGraph.Walk.penultimate]
          | @cons u v _ huv tail ih =>
            cases tail with
            | nil => simp [SimpleGraph.Walk.penultimate]
            | cons _ _ =>
              simp only [SimpleGraph.Walk.cons_append]
              rw [show (SimpleGraph.Walk.cons huv _).penultimate = _ from rfl]
              exact ih e₁
        exact (hpen_step q₀ hj2 h2 rest2).trans hp₂_pen
    refine ⟨hx1, p_glued, hp_glued_ne, hp_glued_pen, ?_⟩
    -- Prove `¬ WalkBlocked Z (.cons hx1 (q₀.append (.cons hj2 p₂)))`.
    have hcons_eq : SimpleGraph.Walk.cons hx1 (q₀.append (.cons hj2 p₂)) =
        (SimpleGraph.Walk.cons hx1 q₀).append (.cons hj2 p₂) := rfl
    rw [hcons_eq]
    have hpre_ne : ¬ (SimpleGraph.Walk.cons hx1 q₀).Nil := by simp
    rw [G.walkBlocked_append_cons_iff Z _ hpre_ne hj2 p₂]
    push Not
    -- Note that `.cons hx1 p₁ = (.cons hx1 q₀).append (.cons hlast .nil)` is unblocked!
    have hp₁_full : SimpleGraph.Walk.cons hx1 p₁ =
        (SimpleGraph.Walk.cons hx1 q₀).append (.cons hlast .nil) := by
      rw [hp₁_eq, SimpleGraph.Walk.concat_eq_append]
      rfl
    rw [hp₁_full, G.walkBlocked_append_cons_iff Z _ hpre_ne hlast .nil] at hp₁_unb
    push Not at hp₁_unb
    exact ⟨hp₁_unb.1, hp₁_unb.2.1, hp₂_unb⟩

/-- **Exact Soundness and Completeness Theorem**: for distinct vertices `a ≠ t`, the
edge-overlapping causal-label criterion `ExactWeakeningCond G Z a t` is equivalent to Pearl's
d-separation `G.DSeparated Z a t`. -/
theorem exactWeakeningCond_iff_dSeparated {Z : Set V} {a t : V} (hne : a ≠ t) :
    ExactWeakeningCond G Z a t ↔ G.DSeparated Z a t := by
  constructor
  · rintro ⟨_, hC1, hC2⟩
    rw [G.dSeparated_iff_all_walks_blocked]
    refine ⟨hne, fun w ↦ ?_⟩
    by_contra hunb
    cases w with
    | nil => exact hne rfl
    | cons h1 rest =>
      rename_i b
      cases rest with
      | nil =>
        rcases G.underlying_adj_iff.mp h1 with hat | hta
        · exact hC1.1 hat
        · exact hC1.2 hta
      | cons h2 rest' =>
        obtain ⟨y', M, N, hderiv, hnb⟩ := exactPathDeriv_of_unblocked_walk G h1 h2 rest' hunb
        exact hnb (hC2 b y' M N hderiv)
  · intro hd
    refine ⟨hne, ⟨fun hat ↦ G.not_dSeparated_of_immediateCause hat hd,
        fun hta ↦ G.not_dSeparated_of_immediateCause_symm hta hd⟩,
      fun x' y' M N hderiv ↦ ?_⟩
    by_contra hnb
    obtain ⟨h1, p, _, _, hunb⟩ := unblocked_walk_of_exactPathDeriv G hderiv hnb
    exact hunb ((G.dSeparated_iff_all_walks_blocked.mp hd).2 (.cons h1 p))

/-- `SymWeakeningCond` implies `ExactWeakeningCond` (since every edge-overlapping derivation
projects to a `SymPathDeriv`). -/
theorem symWeakeningCond_implies_exactWeakeningCond {Z : Set V} {a t : V}
    (h : SymWeakeningCond G Z a t) : ExactWeakeningCond G Z a t :=
  ⟨h.1, h.2.1, fun _ _ M N hd ↦ h.2.2 M N hd.toSymPathDeriv.1⟩

/-- **Soundness of the Repaired Table 2 Criterion**: adding Reverse Chain and `a ≠ t` makes
Conditions 1 & 2 of Equation (4) (`rule:Weak2`, `main.tex:556-559`) sound for Pearl's
d-separation. -/
theorem symWeakeningCond_implies_dSeparated {Z : Set V} {a t : V}
    (h : SymWeakeningCond G Z a t) : G.DSeparated Z a t :=
  (exactWeakeningCond_iff_dSeparated G h.1).mp (symWeakeningCond_implies_exactWeakeningCond G h)

/-- End-to-end soundness of `SymWeakeningCond` for Conditional Independence (Definition 3.1) on
any finite `CausalModel`. -/
theorem symWeakeningCond_implies_condIndep {V : Type*} [Fintype V] {Val : V → Type*}
    [∀ v, Fintype (Val v)] [∀ v, Nonempty (Val v)]
    (M : CausalModel V Val) {Z : Finset V} {a t : V}
    (haZ : a ∉ Z) (htZ : t ∉ Z) (hW : SymWeakeningCond M.dag (Z : Set V) a t)
    (z : (v : V) → Val v) :
    M.CondIndepGiven Z a t z :=
  M.dSeparated_implies_condIndep haZ htZ (symWeakeningCond_implies_dSeparated M.dag hW) z

/-- End-to-end soundness of `ExactWeakeningCond` for Conditional Independence (Definition 3.1) on
any finite `CausalModel`. -/
theorem exactWeakeningCond_implies_condIndep {V : Type*} [Fintype V] {Val : V → Type*}
    [∀ v, Fintype (Val v)] [∀ v, Nonempty (Val v)]
    (M : CausalModel V Val) {Z : Finset V} {a t : V}
    (haZ : a ∉ Z) (htZ : t ∉ Z) (hW : ExactWeakeningCond M.dag (Z : Set V) a t)
    (z : (v : V) → Val v) :
    M.CondIndepGiven Z a t z :=
  M.dSeparated_implies_condIndep haZ htZ
    ((exactWeakeningCond_iff_dSeparated M.dag hW.1).mp hW) z

end CausalLabelCalculus

section ExtendedTNDPQ

/-- Partial variable assignment on a finite variable type `V` (used for extended **TNDPQ**
sequents `▷_f, σ |~ t : δ_p`, Equations 3–4, `main.tex:458-460,546-560`). -/
abbrev PartialContext (V : Type*) (Val : V → Type*) := (v : V) → Option (Val v)

/-- The set of variables `Var_σ` occurring in a partial context `σ` (`main.tex:463`). -/
def PartialContext.varSet {V : Type*} {Val : V → Type*} (σ : PartialContext V Val) : Set V :=
  {v | (σ v).isSome}

/-- Finite variable domain `Var_σ : Finset V` of a partial context on finite `V`. -/
def PartialContext.varFinset {V : Type*} [Fintype V] {Val : V → Type*}
    (σ : PartialContext V Val) : Finset V :=
  Finset.univ.filter (fun v ↦ (σ v).isSome)

lemma PartialContext.mem_varFinset_iff {V : Type*} [Fintype V] {Val : V → Type*}
    (σ : PartialContext V Val) (v : V) :
    v ∈ σ.varFinset ↔ v ∈ σ.varSet := by
  simp [PartialContext.varFinset, PartialContext.varSet]

/-- Event that a complete assignment `x` satisfies all variable-value judgments in `σ`. -/
def PartialContext.SatisfiedBy {V : Type*} {Val : V → Type*} (σ : PartialContext V Val)
    (x : (v : V) → Val v) : Prop :=
  ∀ v val, σ v = some val → x v = val

/-- Extended **TNDPQ** proof system with causal labels (Equations 3 & 4, `rule:Weak2`,
`main.tex:458-460,546-560`): starts from semantically valid ground sequents of a finite
`CausalModel` and closes under the causally-guarded **Weakening\*** rule (`SymWeakeningCond`). -/
inductive CausalTNDPQDeriv {V : Type*} [Fintype V] [DecidableEq V] {Val : V → Type*}
    [∀ v, Fintype (Val v)] [∀ v, Nonempty (Val v)]
    (M : CausalModel V Val) (t : V) :
    PartialContext V Val → Val t → ℝ≥0∞ → Prop where
  /-- Ground sequent (Equation 3, `main.tex:459`): valid conditional probability in `M.jointPMF`
  on a positive-probability context `σ` with `t ∉ Var_σ`. -/
  | ground {σ : PartialContext V Val} {δ : Val t} {p : ℝ≥0∞}
      (ht : t ∉ σ.varSet)
      (hpos : by classical exact
        (∑ x : (v : V) → Val v with σ.SatisfiedBy x, M.jointPMF x) ≠ 0)
      (hval : by classical exact M.condProb σ.SatisfiedBy t δ = p) :
      CausalTNDPQDeriv M t σ δ p
  /-- Causally-guarded **Weakening\*** (Equation 4, `rule:Weak2`, `main.tex:546-560`):
  from `▷_f, σ |~ t : δ_p` and `SymWeakeningCond M.dag Var_σ a t` (with `a ∉ Var_σ` and positive
  probability for `σ, a : α`), derive `▷_f, σ, a : α |~ t : δ_p`. -/
  | weakening {σ : PartialContext V Val} {a : V} {α : Val a} {δ : Val t} {p : ℝ≥0∞}
      (hprev : CausalTNDPQDeriv M t σ δ p)
      (ha : a ∉ σ.varSet)
      (ht : t ∉ σ.varSet)
      (hcond : SymWeakeningCond M.dag σ.varSet a t)
      (hpos : by classical exact
        (∑ x : (v : V) → Val v with
          PartialContext.SatisfiedBy (Function.update σ a (some α)) x, M.jointPMF x) ≠ 0) :
      CausalTNDPQDeriv M t (Function.update σ a (some α)) δ p

/-- **End-to-end Soundness of Extended TNDPQ**: every sequent derivable via ground rules and
causally-guarded `Weakening*` evaluates to the true conditional probability `P(t = δ | σ) = p` in
the causal Bayesian network `M`. -/
theorem causalTNDPQ_sound {V : Type*} [Fintype V] [DecidableEq V] {Val : V → Type*}
    [∀ v, Fintype (Val v)] [∀ v, Nonempty (Val v)]
    (M : CausalModel V Val) {t : V} {σ : PartialContext V Val} {δ : Val t} {p : ℝ≥0∞}
    (hderiv : CausalTNDPQDeriv M t σ δ p) :
    by classical exact M.condProb σ.SatisfiedBy t δ = p := by
  classical
  induction hderiv with
  | ground _ _ hval =>
    convert hval
  | @weakening σ a α δ p _ ha ht hcond hpos ih =>
    -- Pick any witnessing full assignment `z` satisfying `(σ, a : α)`.
    have hex_z : ∃ z : (v : V) → Val v,
        PartialContext.SatisfiedBy (Function.update σ a (some α)) z := by
      by_contra hnone
      push Not at hnone
      apply hpos
      have hemp : Finset.univ.filter
          (fun x : (v : V) → Val v ↦
            PartialContext.SatisfiedBy (Function.update σ a (some α)) x) = ∅ := by
        ext x; simp [hnone x]
      rw [hemp, Finset.sum_empty]
    obtain ⟨z, hz⟩ := hex_z
    let Z := σ.varFinset
    have hZ_coe : (Z : Set V) = σ.varSet := by
      ext v; simp [Z, PartialContext.mem_varFinset_iff]
    have haZ : a ∉ Z := by
      rw [← Finset.mem_coe, hZ_coe]; exact ha
    have htZ : t ∉ Z := by
      rw [← Finset.mem_coe, hZ_coe]; exact ht
    have hSat_iff : ∀ x : (v : V) → Val v, σ.SatisfiedBy x ↔ ∀ u ∈ Z, x u = z u := by
      intro x
      constructor
      · intro hx u hu
        have hu' : (σ u).isSome := by
          simpa [Z, PartialContext.varFinset] using hu
        obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp hu'
        have hua : u ≠ a := fun h ↦ ha (h ▸ (by simpa [PartialContext.varSet] using hu'))
        have hzu : z u = val := hz u val (by simp [Function.update_of_ne hua, hval])
        exact (hx u val hval).trans hzu.symm
      · intro hx u val hval
        have huZ : u ∈ Z := by
          simp [Z, PartialContext.varFinset, hval]
        have hua : u ≠ a := fun h ↦ ha (h ▸ (by simp [PartialContext.varSet, hval]))
        have hzu : z u = val := hz u val (by simp [Function.update_of_ne hua, hval])
        exact (hx u huZ).trans hzu
    have hUpd_iff : ∀ x : (v : V) → Val v,
        PartialContext.SatisfiedBy (Function.update σ a (some α)) x ↔
          (∀ u ∈ Z, x u = z u) ∧ x a = α := by
      intro x
      rw [← hSat_iff x]
      constructor
      · intro hx
        refine ⟨fun u val hval ↦ ?_, hx a α (by simp)⟩
        have hua : u ≠ a := fun h ↦ ha (h ▸ (by simp [PartialContext.varSet, hval]))
        exact hx u val (by simp [Function.update_of_ne hua, hval])
      · rintro ⟨hxσ, hxa⟩ u val hval
        by_cases hua : u = a
        · subst hua
          simp only [Function.update_self, Option.some.injEq] at hval
          exact hval ▸ hxa
        · simp only [Function.update_of_ne hua] at hval
          exact hxσ u val hval
    have hCI := (M.condIndepGiven_iff Z a t z).mp
      (symWeakeningCond_implies_condIndep M haZ htZ (hZ_coe ▸ hcond) z)
    have hpos_Z :
        (∑ x : (v : V) → Val v with (∀ u ∈ Z, x u = z u) ∧ x a = α, M.jointPMF x) ≠ 0 := by
      intro hzero
      apply hpos
      refine (Finset.sum_congr ?_ (fun _ _ ↦ rfl)).trans hzero
      ext x; simp [hUpd_iff]
    have hstep := hCI α δ hpos_Z
    have hLHS : M.condProb (PartialContext.SatisfiedBy (Function.update σ a (some α))) t δ =
        M.condProb (fun x ↦ (∀ u ∈ Z, x u = z u) ∧ x a = α) t δ := by
      simp only [CausalModel.condProb_eq_div]
      congr 1 <;> refine Finset.sum_congr ?_ (fun _ _ ↦ rfl) <;>
        (ext x; simp [hUpd_iff])
    have hRHS : M.condProb (fun x ↦ ∀ u ∈ Z, x u = z u) t δ =
        M.condProb σ.SatisfiedBy t δ := by
      simp only [CausalModel.condProb_eq_div]
      congr 1 <;> refine Finset.sum_congr ?_ (fun _ _ ↦ rfl) <;>
        (ext x; simp [hSat_iff])
    rw [hLHS, hstep, hRHS]
    exact ih

/-- Canonical equivalence between complete assignments on `(A ⊕ X) ⊕ Unit` and
`FullAssignment A X (fun a ↦ Val (.inl (.inl a))) (fun x ↦ Val (.inl (.inr x))) × Val (.inr ())`. -/
def classifierAssignEquiv.{u₁, u₂, w} {A : Type u₁} {X : Type u₂}
    {Val : (A ⊕ X) ⊕ Unit → Type w} :
    ((v : (A ⊕ X) ⊕ Unit) → Val v) ≃
      (FullAssignment A X (fun a ↦ Val (.inl (.inl a))) (fun x ↦ Val (.inl (.inr x))) ×
        Val (.inr ())) where
  toFun x := (⟨fun a ↦ x (.inl (.inl a)), fun b ↦ x (.inl (.inr b))⟩, x (.inr ()))
  invFun p v := match v with
    | .inl (.inl a) => p.1.prot a
    | .inl (.inr b) => p.1.nonProt b
    | .inr () => p.2
  left_inv x := by funext v; rcases v with (a | b) | ⟨⟩ <;> rfl
  right_inv p := by rcases p with ⟨⟨_, _⟩, _⟩; rfl

/-- The conditional classifier on `(A, X, Val (.inr ()))` induced by a finite `CausalModel` over
`(A ⊕ X) ⊕ Unit`. -/
noncomputable def CausalModel.toEmpiricalClassifier.{u₁, u₂, w} {A : Type u₁} {X : Type u₂}
    [Fintype A] [Fintype X] {Val : (A ⊕ X) ⊕ Unit → Type w}
    [∀ v, Fintype (Val v)] [∀ v, Nonempty (Val v)]
    (M : CausalModel ((A ⊕ X) ⊕ Unit) Val) :
    Classifier A X (fun a ↦ Val (.inl (.inl a))) (fun x ↦ Val (.inl (.inr x))) (Val (.inr ())) :=
  empiricalClassifier (M.jointPMF.map classifierAssignEquiv)

/-- Variable set `Var_σ ⊆ (A ⊕ X) ⊕ Unit` corresponding to a data point `σ`. -/
def DataPoint.toCausalVarSet {A X : Type*} {ValA : A → Type*} {ValX : X → Type*}
    (σ : DataPoint A X ValA ValX) : Set ((A ⊕ X) ⊕ Unit) :=
  {v | match v with
    | .inl (.inl a) => (σ.prot a).isSome
    | .inl (.inr x) => (σ.nonProt x).isSome
    | .inr () => False}

/-- **End-to-End Certification of Intersectional Individual Fairness via Causal Labels**
(`main.tex:328,546-560`): if `M` is a strictly positive finite causal model over `(A ⊕ X) ⊕ Unit`
and for every data point `σ` with `σ.protDomain ⊆ S` and every unassigned `a ∈ S \ σ.protDomain`,
the causal Weakening* condition `SymWeakeningCond M.dag σ.toCausalVarSet (.inl (.inl a)) (.inr ())`
holds, then `M.toEmpiricalClassifier` is intersectionally Individually Fair regarding `S`. -/
theorem causalWeakening_implies_intersectional_IF.{u₁, u₂, w} {A : Type u₁} {X : Type u₂}
    [Fintype A] [Fintype X] {Val : (A ⊕ X) ⊕ Unit → Type w}
    [∀ v, Fintype (Val v)] [∀ v, Nonempty (Val v)]
    (M : CausalModel ((A ⊕ X) ⊕ Unit) Val)
    (hpos : ∀ x, M.jointPMF x ≠ 0)
    (S : Finset A)
    (hW : ∀ (σ : DataPoint A X (fun a ↦ Val (.inl (.inl a))) (fun x ↦ Val (.inl (.inr x)))) (a : A),
      a ∈ S → a ∉ σ.protDomain → σ.protDomain ⊆ (S : Set A) →
      SymWeakeningCond M.dag σ.toCausalVarSet (.inl (.inl a)) (.inr ())) :
    IndividuallyFair M.toEmpiricalClassifier (S : Set A) := by
  classical
  apply weakening_implies_intersectional_IF M.toEmpiricalClassifier S
  intro σ a haS haDom hsub
  rw [weakeningValid_iff]
  intro α
  have hcond := hW σ a haS haDom hsub
  let P := M.jointPMF.map classifierAssignEquiv
  have hP_eval : ∀ p, P p = M.jointPMF (classifierAssignEquiv.symm p) := by
    intro p
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (classifierAssignEquiv.symm p)]
    · simp
    · intro b _ hne
      split_ifs with heq
      · exact absurd (classifierAssignEquiv.injective (by simpa using heq.symm)) hne
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP_pos : ∀ p, P p ≠ 0 := by
    intro p
    rw [hP_eval]
    exact hpos _
  -- Build a partial context corresponding to `σ` and apply `symWeakeningCond_implies_condIndep`.
  let τ : PartialContext ((A ⊕ X) ⊕ Unit) Val := fun v ↦
    match v with
    | .inl (.inl b) => σ.prot b
    | .inl (.inr x) => σ.nonProt x
    | .inr () => none
  have hτ_var : τ.varSet = σ.toCausalVarSet := by
    ext v
    rcases v with (b | x) | ⟨⟩
    · rfl
    · rfl
    · simp [τ, PartialContext.varSet, DataPoint.toCausalVarSet]
  let z : (v : (A ⊕ X) ⊕ Unit) → Val v := fun v ↦
    match τ v with
    | some val => val
    | none => Classical.arbitrary _
  let Z : Finset ((A ⊕ X) ⊕ Unit) := τ.varFinset
  have hZ_coe : (Z : Set ((A ⊕ X) ⊕ Unit)) = σ.toCausalVarSet := by
    rw [← hτ_var]; ext v; simp [Z, PartialContext.mem_varFinset_iff]
  have haZ : (Sum.inl (Sum.inl a) : (A ⊕ X) ⊕ Unit) ∉ Z := by
    rw [← Finset.mem_coe, hZ_coe]
    simpa [DataPoint.toCausalVarSet, DataPoint.mem_protDomain_iff] using haDom
  have htZ : (Sum.inr () : (A ⊕ X) ⊕ Unit) ∉ Z := by
    rw [← Finset.mem_coe, hZ_coe]
    simp [DataPoint.toCausalVarSet]
  have hCI := (M.condIndepGiven_iff Z (.inl (.inl a)) (.inr ()) z).mp
    (symWeakeningCond_implies_condIndep M haZ htZ (hZ_coe ▸ hcond) z)
  have hmatch_σ : ∀ x, classifierAssignEquiv x ∈ matchesDataPoint (Vt := Val (.inr ())) σ ↔
      ∀ u ∈ Z, x u = z u := by
    intro x
    simp only [mem_matchesDataPoint_iff, classifierAssignEquiv, Equiv.coe_fn_mk,
      Z, PartialContext.varFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hA, hX⟩ u hu
      rcases u with (b | b) | ⟨⟩
      · obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp hu
        simp only [z, τ, hval]
        exact hA b val hval
      · obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp hu
        simp only [z, τ, hval]
        exact hX b val hval
      · simp [τ] at hu
    · intro hx
      refine ⟨fun b val hval ↦ ?_, fun b val hval ↦ ?_⟩
      · have h := hx (.inl (.inl b)) (by simp [τ, hval])
        simpa [z, τ, hval] using h
      · have h := hx (.inl (.inr b)) (by simp [τ, hval])
        simpa [z, τ, hval] using h
  have hmatch_upd : ∀ x,
      classifierAssignEquiv x ∈ matchesDataPoint (Vt := Val (.inr ())) (σ.updateProt a α) ↔
        (∀ u ∈ Z, x u = z u) ∧ x (.inl (.inl a)) = α := by
    intro x
    rw [matchesDataPoint_updateProt haDom α, Set.mem_inter_iff, Set.mem_ofPred_eq, hmatch_σ]
    simp [classifierAssignEquiv, and_comm]
  have hpos_upd : (∑ x with (∀ u ∈ Z, x u = z u) ∧ x (.inl (.inl a)) = α, M.jointPMF x) ≠ 0 := by
    let x₀ := Function.update z (.inl (.inl a)) α
    have hx₀ : x₀ ∈ Finset.univ.filter
        (fun x ↦ (∀ u ∈ Z, x u = z u) ∧ x (.inl (.inl a)) = α) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun u hu ↦ ?_, by simp [x₀]⟩
      have hua : u ≠ .inl (.inl a) := fun h ↦ haZ (h ▸ hu)
      simp [x₀, hua]
    exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr (hpos x₀))
      (Finset.single_le_sum (fun _ _ ↦ bot_le) hx₀))
  have hHasPos_σ : HasPosProb (Vt := Val (.inr ())) P σ := by
    refine ⟨classifierAssignEquiv z, (hmatch_σ z).mpr (fun _ _ ↦ rfl), ?_⟩
    rw [PMF.mem_support_iff]
    exact hP_pos _
  have hHasPos_upd : HasPosProb (Vt := Val (.inr ())) P (σ.updateProt a α) := by
    let x₀ := Function.update z (.inl (.inl a)) α
    refine ⟨classifierAssignEquiv x₀, (hmatch_upd x₀).mpr ⟨fun u hu ↦ ?_, by simp [x₀]⟩, ?_⟩
    · have hua : u ≠ .inl (.inl a) := fun h ↦ haZ (h ▸ hu)
      simp [x₀, hua]
    · rw [PMF.mem_support_iff]
      exact hP_pos _
  have hP_sum : ∀ (E : Set (FullAssignment A X (fun a ↦ Val (.inl (.inl a)))
        (fun x ↦ Val (.inl (.inr x))) × Val (.inr ())))
      (Q : ((v : (A ⊕ X) ⊕ Unit) → Val v) → Prop),
      (∀ x, classifierAssignEquiv x ∈ E ↔ Q x) →
      P.toOuterMeasure E = ∑ x with Q x, M.jointPMF x := by
    intro E Q hEQ
    rw [PMF.toOuterMeasure_apply, ← Equiv.tsum_eq classifierAssignEquiv, tsum_fintype]
    calc ∑ x, E.indicator P (classifierAssignEquiv x)
        = ∑ x, if Q x then M.jointPMF x else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx : Q x
          · have hE : classifierAssignEquiv x ∈ E := (hEQ x).mpr hx
            simp [Set.indicator_of_mem hE, hx, hP_eval]
          · have hE : classifierAssignEquiv x ∉ E := fun h ↦ hx ((hEQ x).mp h)
            simp [Set.indicator_of_notMem hE, hx]
      _ = ∑ x with Q x, M.jointPMF x := by
          rw [Finset.sum_filter]
  ext δ
  change empiricalClassifier P (σ.updateProt a α) δ = empiricalClassifier P σ δ
  rw [empiricalClassifier_apply_of_pos P hHasPos_upd δ,
    empiricalClassifier_apply_of_pos P hHasPos_σ δ]
  have h1 := hP_sum (matchesDataPoint (σ.updateProt a α) ∩ {p | p.2 = δ})
    (fun x ↦ ((∀ u ∈ Z, x u = z u) ∧ x (.inl (.inl a)) = α) ∧ x (.inr ()) = δ)
    (fun x ↦ by rw [Set.mem_inter_iff, hmatch_upd]; rfl)
  have h2 := hP_sum (matchesDataPoint (σ.updateProt a α))
    (fun x ↦ (∀ u ∈ Z, x u = z u) ∧ x (.inl (.inl a)) = α) hmatch_upd
  have h3 := hP_sum (matchesDataPoint σ ∩ {p | p.2 = δ})
    (fun x ↦ (∀ u ∈ Z, x u = z u) ∧ x (.inr ()) = δ)
    (fun x ↦ by rw [Set.mem_inter_iff, hmatch_σ]; rfl)
  have h4 := hP_sum (matchesDataPoint σ) (fun x ↦ ∀ u ∈ Z, x u = z u) hmatch_σ
  rw [h1, h2, h3, h4]
  have hstep := hCI α δ hpos_upd
  rw [CausalModel.condProb_eq_div, CausalModel.condProb_eq_div] at hstep
  convert hstep using 2 <;> refine Finset.sum_congr ?_ (fun _ _ ↦ rfl) <;> (ext x; simp)

end ExtendedTNDPQ

section StructuralLemmas

lemma literalPathDeriv_desc_nonempty {V : Type*} {G : CausalGraph V} {u v : V}
    {M : Set V} {N : Set (V × Set V)} (h : LiteralPathDeriv G u M N v) :
    ∀ p ∈ N, p.2.Nonempty := by
  induction h with
  | chain _ _ => intro _ hp; exact hp.elim
  | fork _ _ => intro _ hp; exact hp.elim
  | collider _ _ hd =>
    intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    exact hd.nonempty
  | trans _ _ _ _ ih1 ih2 =>
    rintro p (hp1 | hp2)
    · exact ih1 p hp1
    · exact ih2 p hp2

/-- Every collider-free (`N = ∅`) derivation in literal Table 2 ends at a node having at least one
incoming immediate causal edge. -/
theorem literalPathDeriv_empty_colliders_has_parent {V : Type*} {G : CausalGraph V}
    {u v : V} {M : Set V} (h : LiteralPathDeriv G u M ∅ v) :
    ∃ p, G.ImmediateCause p v := by
  suffices ∀ u' M' N' v', LiteralPathDeriv G u' M' N' v' → N' = ∅ → ∃ p, G.ImmediateCause p v' from
    this u M ∅ v h rfl
  intro u' M' N' v' hd
  induction hd with
  | chain _ h2 => intro _; exact ⟨_, h2⟩
  | fork _ h2 => intro _; exact ⟨_, h2⟩
  | collider _ _ _ => intro hne; exact absurd (Set.mem_singleton _) (by rw [hne]; simp)
  | trans _ _ _ _ _ ih2 =>
    intro hunion
    have hP : _ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      rw [← Set.mem_empty_iff_false x, ← hunion]
      exact Or.inr hx
    exact ih2 hP

lemma condition1_iff {V : Type*} (G : CausalGraph V) {a t : V} :
    Condition1 G a t ↔ ¬ G.ImmediateCause a t ∧ ¬ G.ImmediateCause t a := Iff.rfl

lemma pathBlockedBy_iff {V : Type*} {Z M : Set V} {N : Set (V × Set V)} :
    PathBlockedBy Z M N ↔ (M ∩ Z).Nonempty ∨ ∃ p ∈ N, p.2.Nonempty ∧ Disjoint p.2 Z := Iff.rfl

lemma literalWeakeningCond_iff {V : Type*} (G : CausalGraph V) {Z : Set V} {a t : V} :
    LiteralWeakeningCond G Z a t ↔
      Condition1 G a t ∧ ∀ M N, LiteralPathDeriv G a M N t → PathBlockedBy Z M N := Iff.rfl

lemma symWeakeningCond_iff {V : Type*} (G : CausalGraph V) {Z : Set V} {a t : V} :
    SymWeakeningCond G Z a t ↔
      a ≠ t ∧ Condition1 G a t ∧ ∀ M N, SymPathDeriv G a M N t → PathBlockedBy Z M N := Iff.rfl

lemma exactWeakeningCond_iff {V : Type*} (G : CausalGraph V) {Z : Set V} {a t : V} :
    ExactWeakeningCond G Z a t ↔
      a ≠ t ∧ Condition1 G a t ∧
        ∀ x' y' M N, ExactPathDeriv G a x' M N y' t → PathBlockedBy Z M N := Iff.rfl

lemma PartialContext.mem_varSet_iff {V : Type*} {Val : V → Type*} (σ : PartialContext V Val)
    (v : V) :
    v ∈ σ.varSet ↔ (σ v).isSome := Iff.rfl

lemma PartialContext.satisfiedBy_iff {V : Type*} {Val : V → Type*} (σ : PartialContext V Val)
    (x : (v : V) → Val v) :
    σ.SatisfiedBy x ↔ ∀ v val, σ v = some val → x v = val := Iff.rfl

end StructuralLemmas

end Papers.arxiv_2507_14650

