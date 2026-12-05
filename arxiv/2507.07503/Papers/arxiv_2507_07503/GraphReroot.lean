module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Gorazd, "Cocompact unfolding trees",
   arXiv:2507.07503, https://arxiv.org/abs/2507.07503. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07503.TreeReroot

import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma

/-!
# Non-Edge-Collapsing Equivalence Relations, Quotients, and Modified Graphs $G^p$

This module formalizes the global-bijection discrepancy and the modified graphs $G^p$ from
Section 1 of Roman Gorazd's *Cocompact unfolding trees* (`arXiv:2507.07503`) under standard Lean
axioms, building on `Quiver.NonEdgeCollapsingRel`, `Quiver.NecQuotient`, and
`Quiver.IsNonRedundant`:

1. **Global star-bijection discrepancy**: `not_exists_global_star_bijection_of_unequal_outdegree`.
2. **Prefix order, modified graphs $G^p$, and unfolding isomorphism**: `UnfoldingPrefix`,
   `instPartialOrderUnfoldingVertex`, `GraphReroot` (Definition `\ref{ch2-def-1}`),
   `GraphReroot.root`, `hasNoSinks_graphReroot`, `GraphRerootReachable`,
   `treeReroot_unfolding_equiv_graphReroot` (Lemma `\ref{ch2-lem0}`), and
   `treeReroot_unfolding_equiv_graphRerootReachable`.

## Source correspondence

Formalizes Section 1 (`main.tex` lines 253–412, including `\label{lem-2}`, and
`\label{ch2-lem0}`) of Roman Gorazd, *Cocompact unfolding trees*
(`arXiv:2507.07503`), using canonical `Quiver.NonEdgeCollapsingRel`, `Quiver.NecQuotient`,
`Quiver.necQuotientEquivOfSurjectiveStarBij`, and
`Quiver.unfolding_iso_iff_exists_necQuotient_iso`.

## Formalization notes

1. In the definition of non-edge-collapsing graph equivalence relations (`main.tex` lines 253–258),
   the paper asks for bijections `\pi_{v,w} : o^{-1}(v) \to o^{-1}(w)` for *any* two vertices
   `v, w \in VG`, which cannot exist when a graph has vertices of unequal out-degrees even for the
   identity relation (`not_exists_global_star_bijection_of_unequal_outdegree`). The bijections
   `\pi_{v,w}` are only needed (and exist) for `v \sim w`, together with target compatibility
   `t(e) \sim t(\pi_{v,w}(e))` and coherence (`\pi_{v,v} = id`, `\pi_{v,w} \circ \pi_{u,v} =
   \pi_{u,w}`).
2. In Lemma `\ref{ch2-lem0}`, preservation of sink-freeness on `G^p` (`hasNoSinks_graphReroot`)
   requires `p = \varepsilon_R` or at least `2` outgoing arrows at `R` (otherwise the copy
   `\varepsilon_R` becomes a sink in `G^p`, while `GraphRerootReachable` restricts to the
   component reachable from `p`).
-/

@[expose] public section

namespace Papers.arxiv_2507_07503

universe u u' v v'

/-! ### 1. Global Outgoing-Star Bijection Counterexample -/

private inductive TwoLoopVertex : Type | zero | one deriving DecidableEq
private instance instFintypeTwoLoopVertex : Fintype TwoLoopVertex :=
  ⟨{.zero, .one}, fun x ↦ by cases x <;> simp⟩
private instance instQuiverTwoLoopVertex : Quiver.{0} TwoLoopVertex where
  Hom | .zero, .zero => Bool | .one, .one => Unit | _, _ => Empty
private instance instFintypeTwoLoopHom (a b : TwoLoopVertex) :
    Fintype (@Quiver.Hom TwoLoopVertex instQuiverTwoLoopVertex a b) :=
  match a, b with
  | .zero, .zero => (inferInstance : Fintype Bool)
  | .one, .one => (inferInstance : Fintype Unit)
  | .zero, .one | .one, .zero => (inferInstance : Fintype Empty)

/-- Counterexample for the global `\pi_{v,w}` phrasing: on a 2-vertex quiver where `zero` has
out-degree `2` and `one` has out-degree `1`, there is no family of bijections `Quiver.Star u ≃
Quiver.Star w` for arbitrary `u, w`, even though `Quiver.NonEdgeCollapsingRel.id` is valid. -/
theorem not_exists_global_star_bijection_of_unequal_outdegree :
    ∃ (V : Type) (_ : Quiver.{0} V) (_ : Fintype V) (_ : ∀ a b : V, Fintype (a ⟶ b)),
      Nonempty (Quiver.NonEdgeCollapsingRel V) ∧
        ¬ Nonempty (∀ u w : V, Quiver.Star u ≃ Quiver.Star w) := by
  refine ⟨TwoLoopVertex, instQuiverTwoLoopVertex, inferInstance, instFintypeTwoLoopHom,
    ⟨Quiver.NonEdgeCollapsingRel.id TwoLoopVertex⟩, fun ⟨π⟩ ↦ ?_⟩
  have hcard := Fintype.card_congr (π .zero .one)
  have h0 : Fintype.card (Quiver.Star TwoLoopVertex.zero) = 2 := by
    simpa using Fintype.card_congr (⟨fun | ⟨.zero, b⟩ => b | ⟨.one, a⟩ => Empty.elim a,
      fun b ↦ ⟨.zero, b⟩, fun | ⟨.zero, _⟩ => rfl | ⟨.one, a⟩ => Empty.elim a, fun _ ↦ rfl⟩ :
        Quiver.Star TwoLoopVertex.zero ≃ Bool)
  have h1 : Fintype.card (Quiver.Star TwoLoopVertex.one) = 1 := by
    simpa using Fintype.card_congr (⟨fun | ⟨.zero, a⟩ => Empty.elim a | ⟨.one, ()⟩ => (),
      fun () ↦ ⟨.one, ()⟩, fun | ⟨.zero, a⟩ => Empty.elim a | ⟨.one, ()⟩ => rfl, fun () ↦ rfl⟩ :
        Quiver.Star TwoLoopVertex.one ≃ Unit)
  omega

/-! ### 2. Prefix Order, Modified Graphs $G^p$, and Lemma `ch2-lem0` -/

private def unfoldingExtendPath {V : Type u} [Quiver.{v} V] {u r : V} (p : Quiver.Path u r) :
    ∀ {z : V} (q : Quiver.Path r z),
      Quiver.Path (⟨r, p⟩ : Quiver.UnfoldingVertex u) ⟨z, p.comp q⟩
  | _, .nil => .nil
  | _, .cons q₀ e => (unfoldingExtendPath p q₀).cons (ULift.up ⟨e, by rw [Quiver.Path.comp_cons]⟩)

private def unfoldingFactorPath {V : Type u} [Quiver.{v} V] {u : V}
    {a b : Quiver.UnfoldingVertex u} :
    Quiver.Path a b → Σ' r : Quiver.Path a.target b.target, b.path = a.path.comp r
  | .nil => ⟨.nil, (Quiver.Path.comp_nil _).symm⟩
  | .cons π₀ g =>
    let ⟨r₀, hr₀⟩ := unfoldingFactorPath π₀
    ⟨r₀.cons g.down.arrow, by rw [g.down.eq_cons, hr₀, Quiver.Path.comp_cons]⟩


/-- Prefix order on the unfolding tree `Quiver.UnfoldingVertex R`: `p` is a prefix of `q` if
`q.path` extends `p.path` by some path `r : Quiver.Path p.target q.target`. -/
def UnfoldingPrefix {V : Type u} [Quiver.{v} V] {R : V}
    (p q : Quiver.UnfoldingVertex R) : Prop :=
  ∃ r : Quiver.Path p.target q.target, q.path = p.path.comp r
/-- Definitional unfolding of `UnfoldingPrefix`. -/
lemma unfoldingPrefix_def {V : Type u} [Quiver.{v} V] {R : V} (p q : Quiver.UnfoldingVertex R) :
    UnfoldingPrefix p q = ∃ r : Quiver.Path p.target q.target, q.path = p.path.comp r := rfl
/-- Characterization of `UnfoldingPrefix`. -/
@[simp, grind =] theorem unfoldingPrefix_iff {V : Type u} [Quiver.{v} V] {R : V}
    {p q : Quiver.UnfoldingVertex R} :
    UnfoldingPrefix p q ↔ ∃ r : Quiver.Path p.target q.target, q.path = p.path.comp r := Iff.rfl

/-- If `p` is a prefix of `q`, then `p.path.length ≤ q.path.length`. -/
theorem unfoldingPrefix_length_le {V : Type u} [Quiver.{v} V] {R : V}
    {p q : Quiver.UnfoldingVertex R} (h : UnfoldingPrefix p q) :
    p.path.length ≤ q.path.length := by
  obtain ⟨r, hr⟩ := h; rw [hr, Quiver.Path.length_comp]; exact Nat.le_add_right _ _

/-- `UnfoldingPrefix` forms a partial order on `Quiver.UnfoldingVertex R`. -/
scoped instance instPartialOrderUnfoldingVertex {V : Type u} [Quiver.{v} V] (R : V) :
    PartialOrder (Quiver.UnfoldingVertex R) where
  le := UnfoldingPrefix
  le_refl p := ⟨.nil, (Quiver.Path.comp_nil _).symm⟩
  le_trans _ _ _ := fun ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦ ⟨r₁.comp r₂, by rw [hr₂, hr₁, Quiver.Path.comp_assoc]⟩
  le_antisymm p q := fun ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦ by
    have hlen : p.path.length = q.path.length :=
      le_antisymm (unfoldingPrefix_length_le ⟨r₁, hr₁⟩) (unfoldingPrefix_length_le ⟨r₂, hr₂⟩)
    have hr1_len : r₁.length = 0 := by
      have hc := congrArg Quiver.Path.length hr₁; rw [Quiver.Path.length_comp] at hc; omega
    have htar : p.target = q.target := Quiver.Path.eq_of_length_zero r₁ hr1_len
    rcases p with ⟨tp, pp⟩; rcases q with ⟨tq, pq⟩; dsimp at htar hr₁ hr1_len; subst htar
    obtain rfl : r₁ = .nil := Quiver.Path.eq_nil_of_length_zero r₁ hr1_len
    simpa using hr₁.symm

/-- The root `Quiver.unfoldingRoot R` is a prefix of every vertex `p : Quiver.UnfoldingVertex R`. -/
theorem unfoldingPrefix_root {V : Type u} [Quiver.{v} V] {R : V}
    (p : Quiver.UnfoldingVertex R) : UnfoldingPrefix (Quiver.unfoldingRoot R) p :=
  ⟨p.path, (Quiver.Path.nil_comp _).symm⟩

/-- Prefix characterization for a one-step path extension `p.path.cons e`. -/
theorem unfoldingPrefix_cons_iff {V : Type u} [Quiver.{v} V] {R : V}
    (q p : Quiver.UnfoldingVertex R) {b : V} (e : p.target ⟶ b) :
    UnfoldingPrefix q ⟨b, p.path.cons e⟩ ↔ q = ⟨b, p.path.cons e⟩ ∨ UnfoldingPrefix q p := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun | Or.inl h => h ▸ ⟨.nil, (Quiver.Path.comp_nil _).symm⟩
                                | Or.inr ⟨r, hr⟩ => ⟨r.cons e, by rw [Quiver.Path.comp_cons, hr]⟩⟩
  cases r with
  | nil => exact Or.inl (Quiver.UnfoldingVertex.ext rfl (heq_of_eq (by simpa using hr.symm)))
  | cons r₀ _ =>
    rw [Quiver.Path.comp_cons] at hr; obtain rfl := Quiver.Path.obj_eq_of_cons_eq_cons hr
    exact Or.inr ⟨r₀, eq_of_heq (Quiver.Path.heq_of_cons_eq_cons hr)⟩

/-- Directed reachability in `Quiver.UnfoldingVertex R` coincides with `UnfoldingPrefix`. -/
theorem nonempty_path_unfolding_iff_prefix {V : Type u} [Quiver.{v} V] {R : V}
    (p q : Quiver.UnfoldingVertex R) : Nonempty (Quiver.Path p q) ↔ UnfoldingPrefix p q := by
  refine ⟨fun ⟨π⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ⟨Quiver.Path.cast rfl ?_ (unfoldingExtendPath p.path r)⟩⟩
  · obtain ⟨r, hr⟩ := unfoldingFactorPath π; exact ⟨r, hr⟩
  · exact Quiver.UnfoldingVertex.ext rfl (heq_of_eq hr.symm)

private lemma path_eq_of_comp_eq {V : Type u} [Quiver.{v} V] {R : V}
    {t₁ : V} (p₁ : Quiver.Path R t₁) {v : V} (r₁ : Quiver.Path t₁ v) :
    ∀ {t₂ : V} (p₂ : Quiver.Path R t₂) (r₂ : Quiver.Path t₂ v),
      p₁.comp r₁ = p₂.comp r₂ → p₁.length = p₂.length →
      (⟨t₁, p₁⟩ : Quiver.UnfoldingVertex R) = ⟨t₂, p₂⟩ := by
  induction r₁ with
  | nil =>
    intro t₂ p₂ r₂ h hlen
    have hr₂ : r₂.length = 0 := by
      have hc := congrArg Quiver.Path.length h
      simp only [Quiver.Path.comp_nil, Quiver.Path.length_comp] at hc; omega
    have ht : t₂ = t₁ := Quiver.Path.eq_of_length_zero r₂ hr₂; subst ht
    obtain rfl : r₂ = .nil := Quiver.Path.eq_nil_of_length_zero r₂ hr₂
    simpa using congrArg (Quiver.UnfoldingVertex.mk t₂) h
  | @cons b₁ _ r₁' _ ih =>
    intro t₂ p₂ r₂
    cases r₂ with
    | nil =>
      intro h hlen
      have hc := congrArg Quiver.Path.length h
      simp only [Quiver.Path.comp_nil, Quiver.Path.length_comp, Quiver.Path.length_cons] at hc
      omega
    | @cons b₂ _ r₂' _ =>
      intro h hlen; rw [Quiver.Path.comp_cons, Quiver.Path.comp_cons] at h
      have hb : b₁ = b₂ := Quiver.Path.obj_eq_of_cons_eq_cons h; subst hb
      exact ih p₂ r₂' (eq_of_heq (Quiver.Path.heq_of_cons_eq_cons h)) hlen

/-- Two prefixes of the same unfolding vertex `p` having equal path lengths are equal. -/
theorem unfoldingPrefix_unique_of_length {V : Type u} [Quiver.{v} V] {R : V}
    {q₁ q₂ p : Quiver.UnfoldingVertex R} (h₁ : UnfoldingPrefix q₁ p) (h₂ : UnfoldingPrefix q₂ p)
    (hlen : q₁.path.length = q₂.path.length) : q₁ = q₂ := by
  obtain ⟨r₁, hr₁⟩ := h₁; obtain ⟨r₂, hr₂⟩ := h₂
  exact path_eq_of_comp_eq q₁.path r₁ q₂.path r₂ (hr₁.symm.trans hr₂) hlen

/-- Transitivity of `UnfoldingPrefix`. -/
theorem unfoldingPrefix_trans {V : Type u} [Quiver.{v} V] {R : V}
    {p q z : Quiver.UnfoldingVertex R} (hpq : UnfoldingPrefix p q) (hqz : UnfoldingPrefix q z) :
    UnfoldingPrefix p z := by
  obtain ⟨r₁, hr₁⟩ := hpq; obtain ⟨r₂, hr₂⟩ := hqz
  exact ⟨r₁.comp r₂, by rw [hr₂, hr₁, Quiver.Path.comp_assoc]⟩

/-- Reflexivity of `UnfoldingPrefix`. -/
theorem unfoldingPrefix_refl {V : Type u} [Quiver.{v} V] {R : V}
    (p : Quiver.UnfoldingVertex R) : UnfoldingPrefix p p :=
  ⟨.nil, (Quiver.Path.comp_nil _).symm⟩

/-- The set of prefixes `{ q // UnfoldingPrefix q p }` of any path `p` is finite. -/
noncomputable instance instFintypeUnfoldingPrefixSubtype {V : Type u} [Quiver.{v} V] {R : V}
    (p : Quiver.UnfoldingVertex R) :
    Fintype { q : Quiver.UnfoldingVertex R // UnfoldingPrefix q p } := by
  classical
  have _ : Finite { q : Quiver.UnfoldingVertex R // UnfoldingPrefix q p } :=
    Finite.of_injective
      (fun q : { q : Quiver.UnfoldingVertex R // UnfoldingPrefix q p } ↦
        (⟨q.1.path.length, Nat.lt_succ_of_le (unfoldingPrefix_length_le q.2)⟩ :
          Fin (p.path.length + 1)))
      fun q₁ q₂ h ↦ Subtype.ext (unfoldingPrefix_unique_of_length q₁.2 q₂.2 (congrArg Fin.val h))
  exact Fintype.ofFinite _

/-- Definition `\ref{ch2-def-1}`: the modified graph `G^p` obtained by adjoining a reversed copy
of the prefix chain `{ q // UnfoldingPrefix q p }` (`pref`) to `V` (`orig`) and attaching each
non-prefix outgoing arrow `d : q.target ⟶ b` from `q` to `b`. -/
inductive GraphReroot {V : Type u} [Quiver.{v} V] {R : V} (p : Quiver.UnfoldingVertex R) :
    Type (max u v)
  | orig : V → GraphReroot p
  | pref : { q : Quiver.UnfoldingVertex R // UnfoldingPrefix q p } → GraphReroot p

namespace GraphReroot
/-- Equivalence between `GraphReroot p` and `V ⊕ { q // UnfoldingPrefix q p }`. -/
def equivSum {V : Type u} [Quiver.{v} V] {R : V} (p : Quiver.UnfoldingVertex R) :
    GraphReroot p ≃ V ⊕ { q : Quiver.UnfoldingVertex R // UnfoldingPrefix q p } where
  toFun | .orig a => Sum.inl a | .pref q => Sum.inr q
  invFun | Sum.inl a => .orig a | Sum.inr q => .pref q
  left_inv := by rintro (a | q) <;> rfl
  right_inv := by rintro (a | q) <;> rfl
/-- The distinguished new root `.pref ⟨p, unfoldingPrefix_refl p⟩` of `GraphReroot p`. -/
def root {V : Type u} [Quiver.{v} V] {R : V} (p : Quiver.UnfoldingVertex R) : GraphReroot p :=
  .pref ⟨p, unfoldingPrefix_refl p⟩
/-- Quiver structure on `GraphReroot p` matching Definition `\ref{ch2-def-1}`. -/
instance instQuiver {V : Type u} [Quiver.{v} V] {R : V} (p : Quiver.UnfoldingVertex R) :
    Quiver.{max u v} (GraphReroot p) where
  Hom
    | .orig a, .orig b => ULift.{max u v} (a ⟶ b)
    | .pref q₁, .pref q₂ => ULift.{u} (Quiver.UnfoldingHom q₂.1 q₁.1)
    | .pref q, .orig b =>
      ULift.{max u v}
        (Subtype (fun d : q.1.target ⟶ b ↦ ¬ UnfoldingPrefix ⟨b, q.1.path.cons d⟩ p))
    | .orig _, .pref _ => PEmpty.{max u v + 1}
/-- Finiteness of vertices in `GraphReroot p`. -/
instance instFinite {V : Type u} [Quiver.{v} V] {R : V} (p : Quiver.UnfoldingVertex R)
    [Finite V] : Finite (GraphReroot p) := by
  classical let _ : Fintype V := Fintype.ofFinite V; exact Finite.of_equiv _ (equivSum p).symm
/-- `Fintype` instance on vertices of `GraphReroot p`. -/
noncomputable instance instFintype {V : Type u} [Quiver.{v} V] {R : V}
    (p : Quiver.UnfoldingVertex R) [Fintype V] : Fintype (GraphReroot p) := by
  classical exact Fintype.ofFinite _
/-- Finiteness of hom-types in `GraphReroot p`. -/
noncomputable instance instFiniteHom {V : Type u} [Quiver.{v} V] {R : V}
    (p : Quiver.UnfoldingVertex R) [∀ a b : V, Finite (a ⟶ b)]
    (x y : GraphReroot p) : Finite (x ⟶ y) := by
  rcases x with a | q₁ <;> rcases y with b | q₂
  · exact Equiv.ulift.finite_iff.mpr inferInstance
  · exact Finite.of_fintype (PEmpty.{max u v + 1})
  · exact Equiv.ulift.finite_iff.mpr
      (@Subtype.finite _ (inferInstance : Finite (q₁.1.target ⟶ b)) _)
  · exact Equiv.ulift.finite_iff.mpr inferInstance
/-- `Fintype` instance on hom-types of `GraphReroot p`. -/
noncomputable instance instFintypeHom {V : Type u} [Quiver.{v} V] {R : V}
    (p : Quiver.UnfoldingVertex R) [∀ a b : V, Finite (a ⟶ b)]
    (x y : GraphReroot p) : Fintype (x ⟶ y) := by classical exact Fintype.ofFinite _
end GraphReroot

/-- If `V` has no sinks and either `p = Quiver.unfoldingRoot R` or `R` has at least `2` outgoing
arrows, then `GraphReroot p` has no sinks. -/
theorem hasNoSinks_graphReroot {V : Type u} [Quiver.{v} V] {R : V}
    (p : Quiver.UnfoldingVertex R) (hNS : Quiver.HasNoSinks V)
    (hp : p = Quiver.unfoldingRoot R ∨ 2 ≤ Nat.card (Quiver.Star R)) :
    Quiver.HasNoSinks (GraphReroot p) := by
  classical
  have hNS' := (Quiver.hasNoSinks_iff_nonempty_star V).mp hNS
  rw [Quiver.hasNoSinks_iff_nonempty_star]
  rintro (a | ⟨⟨v, path⟩, hvp⟩)
  · obtain ⟨⟨b, e⟩⟩ := hNS' a; exact ⟨⟨GraphReroot.orig b, ULift.up e⟩⟩
  · cases path with
    | nil =>
      have hex : ∃ s : Quiver.Star R, ¬ UnfoldingPrefix ⟨s.1, Quiver.Path.nil.cons s.2⟩ p := by
        rcases hp with rfl | hcard
        · obtain ⟨s⟩ := hNS' R
          exact ⟨s, fun h ↦ by have hl := unfoldingPrefix_length_le h; simp at hl⟩
        · by_contra hall; push Not at hall
          have hsub : Subsingleton (Quiver.Star R) := ⟨fun ⟨v₁, a₁⟩ ⟨v₂, a₂⟩ ↦ by
            have heq := unfoldingPrefix_unique_of_length (hall ⟨v₁, a₁⟩) (hall ⟨v₂, a₂⟩) (by simp)
            have htar : v₁ = v₂ := congrArg Quiver.UnfoldingVertex.target heq
            have hcons : Quiver.Path.nil.cons a₁ ≍ Quiver.Path.nil.cons a₂ :=
              (Quiver.UnfoldingVertex.mk.injEq _ _ _ _).mp heq |>.2
            subst htar
            exact congrArg (Sigma.mk v₁) (eq_of_heq (Quiver.Path.hom_heq_of_cons_eq_cons
              (eq_of_heq hcons)))⟩
          have hle : Nat.card (Quiver.Star R) ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr hsub
          omega
      obtain ⟨⟨b, d⟩, hd⟩ := hex; exact ⟨⟨GraphReroot.orig b, ULift.up ⟨d, hd⟩⟩⟩
    | @cons b _ path₀ e =>
      obtain ⟨r, hr⟩ := hvp
      exact ⟨⟨GraphReroot.pref ⟨⟨b, path₀⟩, ⟨e.toPath.comp r, by
        rw [← Quiver.Path.comp_assoc, Quiver.Path.comp_toPath_eq_cons, hr]⟩⟩,
        ULift.up ⟨e, rfl⟩⟩⟩

/-- Reachable subquiver `(G^p)_p` of `GraphReroot p` from the distinguished root
`GraphReroot.root p`. -/
def GraphRerootReachable {V : Type u} [Quiver.{v} V] {R : V}
    (p : Quiver.UnfoldingVertex R) : Type (max u v) :=
  { x : GraphReroot p // Nonempty (Quiver.Path (GraphReroot.root p) x) }

namespace GraphRerootReachable
/-- The root vertex `p` in `GraphRerootReachable p`. -/
def root {V : Type u} [Quiver.{v} V] {R : V} (p : Quiver.UnfoldingVertex R) :
    GraphRerootReachable p := ⟨GraphReroot.root p, ⟨.nil⟩⟩
/-- Quiver instance on `GraphRerootReachable p` inherited from `GraphReroot p`. -/
instance instQuiver {V : Type u} [Quiver.{v} V] {R : V} (p : Quiver.UnfoldingVertex R) :
    Quiver.{max u v} (GraphRerootReachable p) where Hom x y := x.1 ⟶ y.1
/-- Finiteness of vertices in `GraphRerootReachable p`. -/
instance instFinite {V : Type u} [Quiver.{v} V] {R : V} (p : Quiver.UnfoldingVertex R)
    [Finite V] : Finite (GraphRerootReachable p) := Subtype.finite
/-- `Fintype` instance on vertices of `GraphRerootReachable p`. -/
noncomputable instance instFintype {V : Type u} [Quiver.{v} V] {R : V}
    (p : Quiver.UnfoldingVertex R) [Fintype V] : Fintype (GraphRerootReachable p) := by
  classical exact Fintype.ofFinite _
/-- Finiteness of hom-types in `GraphRerootReachable p`. -/
noncomputable instance instFiniteHom {V : Type u} [Quiver.{v} V] {R : V}
    (p : Quiver.UnfoldingVertex R) [∀ a b : V, Finite (a ⟶ b)]
    (x y : GraphRerootReachable p) : Finite (x ⟶ y) := GraphReroot.instFiniteHom p x.1 y.1
/-- `Fintype` instance on hom-types of `GraphRerootReachable p`. -/
noncomputable instance instFintypeHom {V : Type u} [Quiver.{v} V] {R : V}
    (p : Quiver.UnfoldingVertex R) [∀ a b : V, Finite (a ⟶ b)]
    (x y : GraphRerootReachable p) : Fintype (x ⟶ y) := by classical exact Fintype.ofFinite _
/-- Canonical inclusion prefunctor `GraphRerootReachable p ⥤q GraphReroot p`. -/
def incl {V : Type u} [Quiver.{v} V] {R : V} (p : Quiver.UnfoldingVertex R) :
    GraphRerootReachable p ⥤q GraphReroot p where obj x := x.1; map f := f
/-- The inclusion `GraphRerootReachable.incl p` induces a bijection on outgoing stars. -/
theorem incl_star_bijective {V : Type u} [Quiver.{v} V] {R : V}
    (p : Quiver.UnfoldingVertex R) (x : GraphRerootReachable p) :
    Function.Bijective ((incl p).star x) :=
  ⟨fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by
    obtain rfl := congrArg Sigma.fst h; obtain rfl := eq_of_heq (Sigma.ext_iff.mp h).2; rfl,
    fun ⟨y, f⟩ ↦ ⟨⟨⟨y, ⟨x.2.some.cons f⟩⟩, f⟩, rfl⟩⟩
/-- `GraphRerootReachable p` is a rooted graph at `GraphRerootReachable.root p`. -/
theorem isRootedGraph {V : Type u} [Quiver.{v} V] {R : V} (p : Quiver.UnfoldingVertex R) :
    Quiver.IsRootedGraph (GraphRerootReachable p) (root p) := fun x ↦ by
  have aux : ∀ {y : GraphReroot p} (π : Quiver.Path (GraphReroot.root p) y),
      Quiver.Path (root p) ⟨y, ⟨π⟩⟩ := fun π ↦ by
    induction π with | nil => exact .nil | cons _ e ih => exact ih.cons e
  exact ⟨aux x.2.some⟩
/-- The root of `GraphRerootReachable p` has no incoming arrows. -/
theorem isEmpty_hom_root {V : Type u} [Quiver.{v} V] {R : V}
    (p : Quiver.UnfoldingVertex R) (x : GraphRerootReachable p) :
    IsEmpty (x ⟶ root p) := ⟨fun f ↦ by
  rcases x with ⟨_ | q, _⟩
  · exact PEmpty.elim f
  · have hl := congrArg Quiver.Path.length f.down.eq_cons
    have hle := unfoldingPrefix_length_le q.2
    rw [Quiver.Path.length_cons] at hl; dsimp [GraphReroot.root] at hl; omega⟩
/-- If `GraphReroot p` has no sinks, then `GraphRerootReachable p` has no sinks. -/
theorem hasNoSinks {V : Type u} [Quiver.{v} V] {R : V} (p : Quiver.UnfoldingVertex R)
    (hNS : Quiver.HasNoSinks (GraphReroot p)) : Quiver.HasNoSinks (GraphRerootReachable p) := by
  rw [Quiver.hasNoSinks_iff_nonempty_star] at hNS ⊢
  intro x; obtain ⟨⟨y, f⟩⟩ := hNS x.1; exact ⟨⟨⟨y, ⟨x.2.some.cons f⟩⟩, f⟩⟩
end GraphRerootReachable

/-- Vertex map `f_V` from `(Quiver.UnfoldingVertex R)^p` to `GraphReroot p` sending prefixes of
`p` to `.pref` and non-prefixes to `.orig q.target`. -/
noncomputable def graphRerootObj {V : Type u} [Quiver.{v} V] {R : V}
    (p q : Quiver.UnfoldingVertex R) : GraphReroot p := by
  classical exact if h : UnfoldingPrefix q p then .pref ⟨q, h⟩ else .orig q.target
/-- `graphRerootObj p q` on a prefix `q` of `p`. -/
theorem graphRerootObj_pos {V : Type u} [Quiver.{v} V] {R : V}
    {p q : Quiver.UnfoldingVertex R} (h : UnfoldingPrefix q p) :
    graphRerootObj p q = .pref ⟨q, h⟩ := dite_eq_left_of_eq_true (eq_true h)
/-- `graphRerootObj p q` on a non-prefix `q` of `p`. -/
theorem graphRerootObj_neg {V : Type u} [Quiver.{v} V] {R : V}
    {p q : Quiver.UnfoldingVertex R} (h : ¬ UnfoldingPrefix q p) :
    graphRerootObj p q = .orig q.target := dite_eq_right_of_eq_false (eq_false h)

/-- Arrow map `f_E` of `graphRerootPrefunctor p` on re-rooted unfolding-tree arrows. -/
noncomputable def graphRerootMap {V : Type u} [Quiver.{v} V] {R : V}
    (p : Quiver.UnfoldingVertex R) {q₁ q₂ : TreeReroot (Quiver.UnfoldingVertex R)
      (isDirectedTree_unfoldingVertex R) p} (α : q₁ ⟶ q₂) :
    graphRerootObj p q₁ ⟶ graphRerootObj p q₂ := by
  classical
  let q₁' : Quiver.UnfoldingVertex R := q₁
  let q₂' : Quiver.UnfoldingVertex R := q₂
  rcases treeRerootHomEquiv (isDirectedTree_unfoldingVertex R) p q₁' q₂' α with
      ⟨e, he⟩ | ⟨e, he⟩
  · have hq2 : ¬ UnfoldingPrefix q₂' p :=
      fun hpre ↦ he.false ((nonempty_path_unfolding_iff_prefix q₂' p).mpr hpre).some
    have ho2 : graphRerootObj p q₂ = .orig q₂'.target := graphRerootObj_neg hq2
    by_cases hq1 : UnfoldingPrefix q₁' p
    · have ho1 : graphRerootObj p q₁ = .pref ⟨q₁', hq1⟩ := graphRerootObj_pos hq1
      have hnot : ¬ UnfoldingPrefix ⟨q₂'.target, q₁'.path.cons e.down.arrow⟩ p := fun hpre ↦
        hq2 ((Quiver.UnfoldingVertex.ext rfl (heq_of_eq e.down.eq_cons.symm) :
          (⟨q₂'.target, q₁'.path.cons e.down.arrow⟩ : Quiver.UnfoldingVertex R) = q₂') ▸ hpre)
      exact Quiver.homOfEq (ULift.up ⟨e.down.arrow, hnot⟩ :
        (GraphReroot.pref ⟨q₁', hq1⟩ : GraphReroot p) ⟶ .orig q₂'.target) ho1.symm ho2.symm
    · have ho1 : graphRerootObj p q₁ = .orig q₁'.target := graphRerootObj_neg hq1
      exact Quiver.homOfEq (ULift.up e.down.arrow :
        (GraphReroot.orig q₁'.target : GraphReroot p) ⟶ .orig q₂'.target) ho1.symm ho2.symm
  · have hq1 : UnfoldingPrefix q₁' p := (nonempty_path_unfolding_iff_prefix q₁' p).mp he
    have hq2 : UnfoldingPrefix q₂' p :=
      unfoldingPrefix_trans ((nonempty_path_unfolding_iff_prefix q₂' q₁').mp ⟨e.toPath⟩) hq1
    exact Quiver.homOfEq (ULift.up e.down :
      (GraphReroot.pref ⟨q₁', hq1⟩ : GraphReroot p) ⟶ .pref ⟨q₂', hq2⟩)
      (graphRerootObj_pos hq1).symm (graphRerootObj_pos hq2).symm

/-- Canonical prefunctor `f : (Quiver.UnfoldingVertex R)^p ⥤q GraphReroot p` from the proof of
Lemma `\ref{ch2-lem0}`. -/
noncomputable def graphRerootPrefunctor {V : Type u} [Quiver.{v} V] {R : V}
    (p : Quiver.UnfoldingVertex R) :
    TreeReroot (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R) p ⥤q
      GraphReroot p where obj := graphRerootObj p; map := graphRerootMap p
@[simp] theorem graphRerootPrefunctor_obj_root {V : Type u} [Quiver.{v} V] {R : V}
    (p : Quiver.UnfoldingVertex R) :
    (graphRerootPrefunctor p).obj (treeRerootVertex (isDirectedTree_unfoldingVertex R) p p) =
      GraphReroot.root p := graphRerootObj_pos (unfoldingPrefix_refl p)

private lemma graphRerootMap_inl_pos_heq {V : Type u} [Quiver.{v} V] {R : V}
    {p q q₁ : Quiver.UnfoldingVertex R}
    (α : @Quiver.Hom (TreeReroot (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R) p)
      _ q q₁) (e : q ⟶ q₁) (he : IsEmpty (Quiver.Path q₁ p))
    (hα : treeRerootHomEquiv (isDirectedTree_unfoldingVertex R) p q q₁ α = Sum.inl ⟨e, he⟩)
    (hq : UnfoldingPrefix q p) :
    ∃ hnot : ¬ UnfoldingPrefix ⟨q₁.target, q.path.cons e.down.arrow⟩ p,
      graphRerootMap p α ≍ (ULift.up ⟨e.down.arrow, hnot⟩ :
        (GraphReroot.pref ⟨q, hq⟩ : GraphReroot p) ⟶ .orig q₁.target) := by
  have hnot : ¬ UnfoldingPrefix ⟨q₁.target, q.path.cons e.down.arrow⟩ p := fun hpre ↦
    he.false ((nonempty_path_unfolding_iff_prefix q₁ p).mpr
      ((Quiver.UnfoldingVertex.ext rfl (heq_of_eq e.down.eq_cons.symm) :
        (⟨q₁.target, q.path.cons e.down.arrow⟩ : Quiver.UnfoldingVertex R) = q₁) ▸ hpre)).some
  refine ⟨hnot, ?_⟩
  dsimp [graphRerootMap]; rw [hα]; dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hq)]; exact Quiver.homOfEq_heq _ _ _

private lemma graphRerootMap_inl_neg_heq {V : Type u} [Quiver.{v} V] {R : V}
    {p q q₁ : Quiver.UnfoldingVertex R}
    (α : @Quiver.Hom (TreeReroot (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R) p)
      _ q q₁) (e : q ⟶ q₁) (he : IsEmpty (Quiver.Path q₁ p))
    (hα : treeRerootHomEquiv (isDirectedTree_unfoldingVertex R) p q q₁ α = Sum.inl ⟨e, he⟩)
    (hq : ¬ UnfoldingPrefix q p) :
    graphRerootMap p α ≍ (ULift.up e.down.arrow :
      (GraphReroot.orig q.target : GraphReroot p) ⟶ .orig q₁.target) := by
  dsimp [graphRerootMap]; rw [hα]; dsimp only
  rw [dite_eq_right_of_eq_false (eq_false hq)]; exact Quiver.homOfEq_heq _ _ _

private lemma graphRerootMap_inr_heq {V : Type u} [Quiver.{v} V] {R : V}
    {p q q₁ : Quiver.UnfoldingVertex R}
    (α : @Quiver.Hom (TreeReroot (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R) p)
      _ q q₁) (e : q₁ ⟶ q) (he : Nonempty (Quiver.Path q p))
    (hα : treeRerootHomEquiv (isDirectedTree_unfoldingVertex R) p q q₁ α = Sum.inr ⟨e, he⟩)
    (hq : UnfoldingPrefix q p) (hq₁ : UnfoldingPrefix q₁ p) :
    graphRerootMap p α ≍ (ULift.up e.down :
      (GraphReroot.pref ⟨q, hq⟩ : GraphReroot p) ⟶ .pref ⟨q₁, hq₁⟩) := by
  dsimp [graphRerootMap]; rw [hα]; exact Quiver.homOfEq_heq _ _ _

/-- Outgoing-star bijectivity of `graphRerootPrefunctor p` at every vertex `q`. -/
theorem graphRerootPrefunctor_star_bijective {V : Type u} [Quiver.{v} V] {R : V}
    (p : Quiver.UnfoldingVertex R)
    (q : TreeReroot (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R) p) :
    Function.Bijective ((graphRerootPrefunctor p).star q) := by
  classical
  have hsub := (isDirectedTree_treeReroot (isDirectedTree_unfoldingVertex R) p).subsingleton_hom
  constructor
  · rintro ⟨q₁, α₁⟩ ⟨q₂, α₂⟩ h
    have hobj : graphRerootObj p q₁ = graphRerootObj p q₂ := congrArg Sigma.fst h
    have hmap : graphRerootMap p α₁ ≍ graphRerootMap p α₂ := (Sigma.ext_iff.mp h).2
    rcases heq1 : treeRerootHomEquiv (isDirectedTree_unfoldingVertex R) p q q₁ α₁ with
        ⟨e₁, he₁⟩ | ⟨e₁, he₁⟩ <;>
      rcases heq2 : treeRerootHomEquiv (isDirectedTree_unfoldingVertex R) p q q₂ α₂ with
        ⟨e₂, he₂⟩ | ⟨e₂, he₂⟩
    · have hq1 : ¬ UnfoldingPrefix q₁ p :=
        fun hp1 ↦ he₁.false ((nonempty_path_unfolding_iff_prefix q₁ p).mpr hp1).some
      have hq2 : ¬ UnfoldingPrefix q₂ p :=
        fun hp2 ↦ he₂.false ((nonempty_path_unfolding_iff_prefix q₂ p).mpr hp2).some
      have htar : (q₁ : Quiver.UnfoldingVertex R).target =
          (q₂ : Quiver.UnfoldingVertex R).target := by
        rw [graphRerootObj_neg hq1, graphRerootObj_neg hq2, GraphReroot.orig.injEq] at hobj
        exact hobj
      have harr : e₁.down.arrow ≍ e₂.down.arrow := by
        by_cases hq : UnfoldingPrefix q p
        · obtain ⟨hn1, hs1⟩ := graphRerootMap_inl_pos_heq α₁ e₁ he₁ heq1 hq
          obtain ⟨hn2, hs2⟩ := graphRerootMap_inl_pos_heq α₂ e₂ he₂ heq2 hq
          have hm := hs1.symm.trans (hmap.trans hs2)
          rcases q₁ with ⟨t₁, _⟩; rcases q₂ with ⟨t₂, _⟩
          rcases e₁ with ⟨⟨arr₁, _⟩⟩; rcases e₂ with ⟨⟨arr₂, _⟩⟩
          dsimp at htar arr₁ arr₂ hn1 hn2 hm; subst htar
          exact heq_of_eq (congrArg (fun x ↦ x.down.1) (eq_of_heq hm :
            (ULift.up ⟨arr₁, hn1⟩ : (GraphReroot.pref ⟨q, hq⟩ : GraphReroot p) ⟶ .orig t₁) =
              ULift.up ⟨arr₂, hn2⟩))
        · have hm := (graphRerootMap_inl_neg_heq α₁ e₁ he₁ heq1 hq).symm.trans
            (hmap.trans (graphRerootMap_inl_neg_heq α₂ e₂ he₂ heq2 hq))
          rcases q₁ with ⟨t₁, _⟩; rcases q₂ with ⟨t₂, _⟩
          rcases e₁ with ⟨⟨arr₁, _⟩⟩; rcases e₂ with ⟨⟨arr₂, _⟩⟩
          dsimp at htar arr₁ arr₂ hm; subst htar
          exact heq_of_eq (congrArg ULift.down (eq_of_heq hm :
            (ULift.up arr₁ : (GraphReroot.orig (q : Quiver.UnfoldingVertex R).target :
              GraphReroot p) ⟶ .orig t₁) = ULift.up arr₂))
      have hq12 : q₁ = q₂ := Quiver.UnfoldingVertex.ext htar (by
        rw [e₁.down.eq_cons, e₂.down.eq_cons]
        exact Quiver.path_cons_heq (q : Quiver.UnfoldingVertex R).path
          e₁.down.arrow e₂.down.arrow htar harr)
      subst hq12; exact congrArg (Sigma.mk q₁) ((hsub q q₁).allEq α₁ α₂)
    · rw [graphRerootObj_neg (fun hp1 ↦ he₁.false
          ((nonempty_path_unfolding_iff_prefix q₁ p).mpr hp1).some),
        graphRerootObj_pos (unfoldingPrefix_trans
          ((nonempty_path_unfolding_iff_prefix q₂ q).mp ⟨e₂.toPath⟩)
          ((nonempty_path_unfolding_iff_prefix q p).mp he₂))] at hobj; cases hobj
    · rw [graphRerootObj_pos (unfoldingPrefix_trans
          ((nonempty_path_unfolding_iff_prefix q₁ q).mp ⟨e₁.toPath⟩)
          ((nonempty_path_unfolding_iff_prefix q p).mp he₁)),
        graphRerootObj_neg (fun hp2 ↦ he₂.false
          ((nonempty_path_unfolding_iff_prefix q₂ p).mpr hp2).some)] at hobj; cases hobj
    · have hqp : UnfoldingPrefix q p := (nonempty_path_unfolding_iff_prefix q p).mp he₁
      rw [graphRerootObj_pos (unfoldingPrefix_trans
            ((nonempty_path_unfolding_iff_prefix q₁ q).mp ⟨e₁.toPath⟩) hqp),
        graphRerootObj_pos (unfoldingPrefix_trans
            ((nonempty_path_unfolding_iff_prefix q₂ q).mp ⟨e₂.toPath⟩) hqp),
        GraphReroot.pref.injEq] at hobj
      have hq12 : q₁ = q₂ := congrArg Subtype.val hobj
      subst hq12; exact congrArg (Sigma.mk q₁) ((hsub q q₁).allEq α₁ α₂)
  · rintro ⟨y, β⟩
    by_cases hqp : UnfoldingPrefix q p
    · have hoq : graphRerootObj p q = .pref ⟨q, hqp⟩ := graphRerootObj_pos hqp
      rcases y with b | ⟨q₂', hq₂'⟩
      · let hβ : (GraphReroot.pref ⟨q, hqp⟩ : GraphReroot p) ⟶ .orig b :=
          Quiver.homOfEq β hoq rfl
        let q₂u : Quiver.UnfoldingVertex R :=
          ⟨b, (q : Quiver.UnfoldingVertex R).path.cons hβ.down.1⟩
        let q₂ : TreeReroot (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R) p := q₂u
        have hq2_empty : IsEmpty (Quiver.Path q₂u p) :=
          ⟨fun π ↦ hβ.down.2 ((nonempty_path_unfolding_iff_prefix q₂u p).mp ⟨π⟩)⟩
        let e : ULift.{u} (Quiver.UnfoldingHom q q₂u) := ULift.up ⟨hβ.down.1, rfl⟩
        let α : q ⟶ q₂ := (treeRerootHomEquiv (isDirectedTree_unfoldingVertex R) p q q₂u).symm
          (Sum.inl ⟨e, hq2_empty⟩)
        obtain ⟨hn, hs⟩ := graphRerootMap_inl_pos_heq α e hq2_empty
          (Equiv.apply_symm_apply _ _) hqp
        refine ⟨⟨q₂, α⟩, Sigma.ext (graphRerootObj_neg hβ.down.2) ?_⟩
        dsimp only [Prefunctor.star, graphRerootPrefunctor, hβ]
        exact hs.trans ((heq_of_eq (rfl : (ULift.up ⟨hβ.down.1, hn⟩ :
          (GraphReroot.pref ⟨q, hqp⟩ : GraphReroot p) ⟶ .orig b) = hβ)).trans
          (Quiver.homOfEq_heq hoq rfl β))
      · let hβ : (GraphReroot.pref ⟨q, hqp⟩ : GraphReroot p) ⟶ .pref ⟨q₂', hq₂'⟩ :=
          Quiver.homOfEq β hoq rfl
        let q₂ : TreeReroot (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R) p := q₂'
        have hq_ne := (nonempty_path_unfolding_iff_prefix q p).mpr hqp
        let e : ULift.{u} (Quiver.UnfoldingHom q₂' q) := ULift.up hβ.down
        let α : q ⟶ q₂ := (treeRerootHomEquiv (isDirectedTree_unfoldingVertex R) p q q₂').symm
          (Sum.inr ⟨e, hq_ne⟩)
        have hs := graphRerootMap_inr_heq α e hq_ne (Equiv.apply_symm_apply _ _) hqp hq₂'
        refine ⟨⟨q₂, α⟩, Sigma.ext (graphRerootObj_pos hq₂') ?_⟩
        dsimp only [Prefunctor.star, graphRerootPrefunctor, e, hβ]
        exact hs.trans (Quiver.homOfEq_heq hoq rfl β)
    · have hoq : graphRerootObj p q = .orig (q : Quiver.UnfoldingVertex R).target :=
        graphRerootObj_neg hqp
      rcases y with b | ⟨_, _⟩
      · let hβ : (GraphReroot.orig (q : Quiver.UnfoldingVertex R).target : GraphReroot p) ⟶
            .orig b := Quiver.homOfEq β hoq rfl
        let q₂u : Quiver.UnfoldingVertex R :=
          ⟨b, (q : Quiver.UnfoldingVertex R).path.cons hβ.down⟩
        let q₂ : TreeReroot (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R) p := q₂u
        have hq2 : ¬ UnfoldingPrefix q₂u p := fun hpre ↦
          hqp (unfoldingPrefix_trans ⟨hβ.down.toPath, rfl⟩ hpre)
        have hq2_empty : IsEmpty (Quiver.Path q₂u p) :=
          ⟨fun π ↦ hq2 ((nonempty_path_unfolding_iff_prefix q₂u p).mp ⟨π⟩)⟩
        let e : ULift.{u} (Quiver.UnfoldingHom q q₂u) := ULift.up ⟨hβ.down, rfl⟩
        let α : q ⟶ q₂ := (treeRerootHomEquiv (isDirectedTree_unfoldingVertex R) p q q₂u).symm
          (Sum.inl ⟨e, hq2_empty⟩)
        have hs := graphRerootMap_inl_neg_heq α e hq2_empty (Equiv.apply_symm_apply _ _) hqp
        refine ⟨⟨q₂, α⟩, Sigma.ext (graphRerootObj_neg hq2) ?_⟩
        dsimp only [Prefunctor.star, graphRerootPrefunctor, e, hβ]
        exact hs.trans (Quiver.homOfEq_heq hoq rfl β)
      · exact PEmpty.elim (Quiver.homOfEq β hoq rfl)

/-- Lemma `\ref{ch2-lem0}` for `GraphReroot p`: the re-rooted unfolding tree
`(Quiver.UnfoldingVertex R)^p` is rooted-quiver isomorphic to the unfolding tree of
`(GraphReroot p, GraphReroot.root p)`. -/
noncomputable def treeReroot_unfolding_equiv_graphReroot {V : Type u} [Quiver.{v} V] {R : V}
    (p : Quiver.UnfoldingVertex R) :
    Quiver.RootedEquiv
      (TreeReroot (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R) p)
      (treeRerootVertex (isDirectedTree_unfoldingVertex R) p p)
      (Quiver.UnfoldingVertex (GraphReroot.root p))
      (Quiver.unfoldingRoot (GraphReroot.root p)) :=
  (isDirectedTree_treeReroot (isDirectedTree_unfoldingVertex R) p).unfoldingEquiv.trans
    ((Quiver.unfoldingEquivOfStarBij (graphRerootPrefunctor p)
      (graphRerootPrefunctor_star_bijective p) _).trans
      (Quiver.unfoldingRootCast (graphRerootPrefunctor_obj_root p)))

/-- Lemma `\ref{ch2-lem0}` for `GraphRerootReachable p`: the re-rooted unfolding tree
`(Quiver.UnfoldingVertex R)^p` is rooted-quiver isomorphic to the unfolding tree of the reachable
component `(GraphRerootReachable p, GraphRerootReachable.root p)`. -/
noncomputable def treeReroot_unfolding_equiv_graphRerootReachable {V : Type u} [Quiver.{v} V]
    {R : V} (p : Quiver.UnfoldingVertex R) :
    Quiver.RootedEquiv
      (TreeReroot (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R) p)
      (treeRerootVertex (isDirectedTree_unfoldingVertex R) p p)
      (Quiver.UnfoldingVertex (GraphRerootReachable.root p))
      (Quiver.unfoldingRoot (GraphRerootReachable.root p)) :=
  (treeReroot_unfolding_equiv_graphReroot p).trans
    (Quiver.unfoldingEquivOfStarBij (GraphRerootReachable.incl p)
      (GraphRerootReachable.incl_star_bijective p) (GraphRerootReachable.root p)).symm

end Papers.arxiv_2507_07503
