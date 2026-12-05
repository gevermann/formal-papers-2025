module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Gorazd, "Cocompact unfolding trees",
   arXiv:2507.07503, https://arxiv.org/abs/2507.07503. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.GraphAlgebra.HereditaryIdeal
public import Papers.arxiv_2507_07503.ActualLabelling

/-!
# Actual-Labelling Re-Rooting Invariance and Degree-2 Root Dichotomy

This module formalizes the graph re-rooting invariance of actual labellings, the sink
counterexample, and the degree-2 root dichotomy from Section 3 (`main.tex` lines 1306–1346) of
Roman Gorazd's *Cocompact unfolding trees* (`arXiv:2507.07503`) under standard Lean axioms:

1. **Isomorphism transport**: `equivStarEquiv`, `PreActualLabelling.ofEquiv`,
   `equiv_hasPreActualLabelling_iff`, `ActualLabelling.ofRootedEquiv`, and
   `rootedEquiv_hasActualLabelling_iff`.
2. **Actual-labelling invariance under graph re-rooting**: `GraphReroot.instFiniteStar`,
   `GraphRerootReachable.instFiniteStar`, `actualLabellingGraphRerootReachable`,
   `hasActualLabelling_graphRerootReachable_of_hasActualLabelling`,
   `graphRerootReachableRootEquiv`, `card_star_graphRerootReachable_root_of_length_pos`,
   `hasActualLabelling_of_hasActualLabelling_graphRerootReachable`,
   `hasActualLabelling_of_hasActualLabelling_graphReroot`, and
   `hasActualLabelling_iff_graphRerootReachable`.
3. **Sink counterexample and degree-2 root dichotomy**: `outTargetMultiset_eq_of_equiv`,
   `not_hasActualLabelling_iff_graphRerootReachable_with_sink`,
   `actualLabellingOfRootTwoNonRootOne`,
   `hasActualLabelling_or_exists_graphRerootReachable_two_lt_card_star`, and
   `hasActualLabelling_or_exists_graphRerootReachable_two_lt_fintype_card_star`.

## Formalization notes

In the unlabelled re-rooting lemma (`main.tex` lines 1306–1310), the statement omits the standing
sink-freeness assumption (`Quiver.HasNoSinks V`) even though its proof (`main.tex` line 1314)
explicitly uses that `G` has no sinks to obtain an outgoing arrow from `T(r)`. Without
`Quiver.HasNoSinks V`, a finite rooted quiver `(V, R)` with `t⁻¹(R) = ∅` and a sink vertex can
fail to admit an actual labelling while `GraphRerootReachable r` admits one
(`not_hasActualLabelling_iff_graphRerootReachable_with_sink`).
-/

public section

namespace Papers.arxiv_2507_07503

universe u u' v v' w

/-! ### 1. Isomorphism Transport -/

/-- Outgoing-star equivalence induced by a `Quiver.Equiv`. -/
@[expose] def equivStarEquiv {V : Type u} {W : Type u'} [Quiver.{v} V] [Quiver.{v'} W]
    (e : Quiver.Equiv V W) (u : V) : Quiver.Star u ≃ Quiver.Star (e.objEquiv u) where
  toFun s := ⟨e.objEquiv s.1, e.homEquiv s.2⟩
  invFun t :=
    ⟨e.objEquiv.symm t.1,
      e.homEquiv.symm (Quiver.homOfEq t.2 rfl (e.objEquiv.apply_symm_apply t.1).symm)⟩
  left_inv := fun ⟨b, f⟩ ↦ Sigma.ext (e.objEquiv.symm_apply_apply b) <| by
    have h : ∀ (b₁ : V) (_ : b₁ = b) (ht : e.objEquiv b = e.objEquiv b₁),
        e.homEquiv.symm (Quiver.homOfEq (e.homEquiv f) rfl ht) ≍ f := by
      rintro _ rfl ht; rw [Subsingleton.elim ht rfl]; simp
    exact h _ (e.objEquiv.symm_apply_apply b) (e.objEquiv.apply_symm_apply (e.objEquiv b)).symm
  right_inv := fun ⟨d, g⟩ ↦ Sigma.ext (e.objEquiv.apply_symm_apply d) <|
    (e.homEquiv.apply_symm_apply _ ▸ Quiver.homOfEq_heq rfl _ _ :
      e.homEquiv (e.homEquiv.symm (Quiver.homOfEq g rfl (e.objEquiv.apply_symm_apply d).symm)) ≍ g)
/-- Transport of a `PreActualLabelling` along a `Quiver.Equiv`. -/
noncomputable def PreActualLabelling.ofEquiv {V : Type u} {W : Type u'}
    [Quiver.{v} V] [Quiver.{v'} W] [∀ u : V, Finite (Quiver.Star u)]
    [∀ w : W, Finite (Quiver.Star w)] {X : Type w} [Finite X]
    (e : Quiver.Equiv V W) (L : PreActualLabelling V X) : PreActualLabelling W X where
  label y := L.label (e.objEquiv.symm y)
  prevLabel y := L.prevLabel (e.objEquiv.symm y)
  multiset := L.multiset
  out_add_prev y := by
    rw [(outTargetMultiset_map_of_starEquiv (equivStarEquiv e.symm y)
      L.label (fun z ↦ L.label (e.objEquiv.symm z)) fun _ ↦ rfl).symm,
      e.symm_objEquiv, L.out_add_prev]
  incoming_eq g := L.incoming_eq (e.symm.homEquiv g)
/-- `HasPreActualLabelling` is invariant under `Quiver.Equiv`. -/
theorem equiv_hasPreActualLabelling_iff {V : Type u} {W : Type u'}
    [Quiver.{v} V] [Quiver.{v'} W] [∀ u : V, Finite (Quiver.Star u)]
    [∀ w : W, Finite (Quiver.Star w)] (e : Quiver.Equiv V W) :
    HasPreActualLabelling V ↔ HasPreActualLabelling W :=
  ⟨fun ⟨_, _, ⟨L⟩⟩ ↦ hasPreActualLabelling_of_nonempty (L.ofEquiv e),
   fun ⟨_, _, ⟨L⟩⟩ ↦ hasPreActualLabelling_of_nonempty (L.ofEquiv e.symm)⟩
/-- Transport of an `ActualLabelling` along a `Quiver.RootedEquiv`. -/
noncomputable def ActualLabelling.ofRootedEquiv {V : Type u} {W : Type u'}
    [Quiver.{v} V] [Quiver.{v'} W] [∀ u : V, Finite (Quiver.Star u)]
    [∀ w : W, Finite (Quiver.Star w)] {R : V} {S : W} {X : Type w} [Finite X]
    (e : Quiver.RootedEquiv V R W S) (L : ActualLabelling V R X) : ActualLabelling W S X :=
  have inv_ne {w : W} (hw : w ≠ S) : e.objEquiv.symm w ≠ R :=
    fun h ↦ hw (by simpa [e.map_root] using congrArg e.objEquiv h)
  { no_incoming_root y := ⟨fun g ↦ (L.no_incoming_root (e.objEquiv.symm y)).false
      (Quiver.homOfEq (e.symm.toEquiv.homEquiv g) rfl e.symm_apply_root)⟩
    label y := L.label (e.objEquiv.symm y)
    prevLabel y := L.prevLabel ⟨e.objEquiv.symm y.1, inv_ne y.2⟩
    multiset := L.multiset
    out_add_prev y := by
      rw [(outTargetMultiset_map_of_starEquiv (equivStarEquiv e.toEquiv.symm y.1)
        L.label (fun z ↦ L.label (e.objEquiv.symm z)) fun _ ↦ rfl).symm, e.toEquiv.symm_objEquiv]
      exact L.out_add_prev ⟨e.objEquiv.symm y.1, inv_ne y.2⟩
    incoming_eq y₂ g := L.incoming_eq ⟨e.objEquiv.symm y₂.1, inv_ne y₂.2⟩
      (e.toEquiv.symm.homEquiv g)
    root_multiset := by
      rw [(outTargetMultiset_map_of_starEquiv (equivStarEquiv e.toEquiv.symm S)
        L.label (fun z ↦ L.label (e.objEquiv.symm z)) fun _ ↦ rfl).symm, e.toEquiv.symm_objEquiv,
        e.symm_apply_root, L.root_multiset] }
/-- `HasActualLabelling` is invariant under `Quiver.RootedEquiv`. -/
theorem rootedEquiv_hasActualLabelling_iff {V : Type u} {W : Type u'}
    [Quiver.{v} V] [Quiver.{v'} W] [∀ u : V, Finite (Quiver.Star u)]
    [∀ w : W, Finite (Quiver.Star w)] {R : V} {S : W} (e : Quiver.RootedEquiv V R W S) :
    HasActualLabelling V R ↔ HasActualLabelling W S :=
  ⟨fun ⟨_, _, ⟨L⟩⟩ ↦ hasActualLabelling_of_nonempty (L.ofRootedEquiv e),
   fun ⟨_, _, ⟨L⟩⟩ ↦ hasActualLabelling_of_nonempty (L.ofRootedEquiv e.symm)⟩

/-! ### 2. Star Finiteness and Re-Rooting Invariance on $G^r$ -/

/-- Outgoing-star equivalence at `.orig u` in `GraphReroot r`. -/
@[expose] def GraphReroot.origStarEquiv {V : Type u} [Quiver.{v} V] {R : V}
    (r : Quiver.UnfoldingVertex R) (u : V) :
    Quiver.Star (GraphReroot.orig u : GraphReroot r) ≃ Quiver.Star u where
  toFun | ⟨.orig b, e⟩ => ⟨b, e.down⟩ | ⟨.pref _, emp⟩ => PEmpty.elim emp
  invFun s := ⟨.orig s.1, ULift.up s.2⟩
  left_inv | ⟨.orig _, _⟩ => rfl | ⟨.pref _, emp⟩ => PEmpty.elim emp
  right_inv := fun ⟨_, _⟩ ↦ rfl
/-- Outgoing stars of `GraphReroot r` are finite whenever outgoing stars of `V` are finite. -/
instance GraphReroot.instFiniteStar {V : Type u} [Quiver.{v} V] [∀ u : V, Finite (Quiver.Star u)]
    {R : V} (r : Quiver.UnfoldingVertex R) (x : GraphReroot r) : Finite (Quiver.Star x) := by
  rcases x with u | q
  · exact Finite.of_equiv _ (GraphReroot.origStarEquiv r u).symm
  · let qT : TreeReroot (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R) r := q.1
    exact Finite.of_equiv (Quiver.Star qT)
      ((Equiv.ofBijective _ (graphRerootPrefunctor_star_bijective r qT)).trans
        (Quiver.starTransport (graphRerootObj_pos q.2)))
/-- Outgoing stars of `GraphRerootReachable r` are finite whenever outgoing stars of `V` are
finite. -/
instance GraphRerootReachable.instFiniteStar {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Quiver.Star u)] {R : V} (r : Quiver.UnfoldingVertex R)
    (x : GraphRerootReachable r) : Finite (Quiver.Star x) :=
  Finite.of_equiv _ (Equiv.ofBijective _ (GraphRerootReachable.incl_star_bijective r x)).symm
/-- Restriction of an actual labelling on `GraphReroot r` to `GraphRerootReachable r`. -/
noncomputable def actualLabellingGraphRerootReachableOfGraphReroot {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Quiver.Star u)] {R : V} {r : Quiver.UnfoldingVertex R}
    {X : Type w} [Finite X] (L : ActualLabelling (GraphReroot r) (GraphReroot.root r) X) :
    ActualLabelling (GraphRerootReachable r) (GraphRerootReachable.root r) X where
  no_incoming_root := GraphRerootReachable.isEmpty_hom_root r
  label x := L.label x.1; prevLabel x := L.prevLabel ⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩
  multiset := L.multiset
  out_add_prev x := by
    rw [(outTargetMultiset_map_of_starEquiv
      (Equiv.ofBijective _ (GraphRerootReachable.incl_star_bijective r x.1))
      L.label (fun z : GraphRerootReachable r ↦ L.label z.1) fun _ ↦ rfl).symm]
    exact L.out_add_prev ⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩
  incoming_eq x f := L.incoming_eq ⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩ f
  root_multiset := by
    rw [(outTargetMultiset_map_of_starEquiv
      (Equiv.ofBijective _ (GraphRerootReachable.incl_star_bijective r
        (GraphRerootReachable.root r)))
      L.label (fun z : GraphRerootReachable r ↦ L.label z.1) fun _ ↦ rfl).symm]
    exact L.root_multiset
/-- Any actual labelling on `GraphReroot r` restricts to `GraphRerootReachable r`. -/
theorem hasActualLabelling_graphRerootReachable_of_graphReroot {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Quiver.Star u)] {R : V} (r : Quiver.UnfoldingVertex R)
    (hL : HasActualLabelling (GraphReroot r) (GraphReroot.root r)) :
    HasActualLabelling (GraphRerootReachable r) (GraphRerootReachable.root r) :=
  let ⟨_, _, ⟨L⟩⟩ := hL
  hasActualLabelling_of_nonempty (actualLabellingGraphRerootReachableOfGraphReroot L)
private lemma orig_ne_root_of_reachable {V : Type u} [Quiver.{v} V] {R : V}
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R)) {r : Quiver.UnfoldingVertex R} {u : V}
    (hu : Nonempty (Quiver.Path (GraphReroot.root r) (.orig u))) : u ≠ R := by
  rintro rfl; rcases hu with ⟨_ | @⟨b, _, _, f⟩⟩
  rcases b with a | q
  · exact (hNoIn a).false f.down
  · exact (hNoIn q.1.target).false f.down.1
private def rawLabelOfActualLabelling {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Quiver.Star u)] {R : V} {X : Type w} [Finite X]
    (L : ActualLabelling V R X) (r : Quiver.UnfoldingVertex R) : GraphReroot r → X
  | .orig u => L.label u | .pref q => L.label q.1.target
private lemma rawLabel_graphRerootObj {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Quiver.Star u)] {R : V} {X : Type w} [Finite X]
    (L : ActualLabelling V R X) (r q : Quiver.UnfoldingVertex R) :
    rawLabelOfActualLabelling L r (graphRerootObj r q) = L.label q.target := by
  by_cases h : UnfoldingPrefix q r
  · rw [graphRerootObj_pos h]; rfl
  · rw [graphRerootObj_neg h]; rfl
private noncomputable def unfoldingActualLabellingLocal {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Quiver.Star u)] {R : V} {X : Type w} [Finite X]
    (L : ActualLabelling V R X) :
    ActualLabelling (Quiver.UnfoldingVertex R) (Quiver.unfoldingRoot R) X :=
  have hne {p : Quiver.UnfoldingVertex R} (hp : p ≠ Quiver.unfoldingRoot R) : p.target ≠ R := by
    rcases p with ⟨_, _ | @⟨b, _, _, e⟩⟩
    · exact (hp rfl).elim
    · exact fun hR ↦ (L.no_incoming_root b).false (hR ▸ e)
  have hmap (p : Quiver.UnfoldingVertex R) :
      (outTargetMultiset p).map (fun q : Quiver.UnfoldingVertex R ↦ L.label q.target) =
        (outTargetMultiset p.target).map L.label :=
    outTargetMultiset_map_of_starEquiv (unfoldingStarEquiv p).symm
      (fun q : Quiver.UnfoldingVertex R ↦ L.label q.target) L.label fun _ ↦ rfl
  { no_incoming_root := (isDirectedTree_unfoldingVertex R).no_incoming_root
    label := fun p ↦ L.label p.target, prevLabel := fun p ↦ L.prevLabel ⟨p.1.target, hne p.2⟩
    multiset := L.multiset
    out_add_prev := fun p ↦ by rw [hmap p.1]; exact L.out_add_prev ⟨p.1.target, hne p.2⟩
    incoming_eq := fun p e ↦ L.incoming_eq ⟨p.1.target, hne p.2⟩ e.down.arrow
    root_multiset := (hmap (Quiver.unfoldingRoot R)).trans L.root_multiset }
/-- Expansion of an actual labelling `L : ActualLabelling V R X` to `GraphRerootReachable r`
sharing `L.multiset` and assigning `q.target`'s label to every prefix `q` of `r`. -/
noncomputable def actualLabellingGraphRerootReachable {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Quiver.Star u)] {R : V} {X : Type w} [Finite X]
    (L : ActualLabelling V R X) (r : Quiver.UnfoldingVertex R) :
    ActualLabelling (GraphRerootReachable r) (GraphRerootReachable.root r) X :=
  let hT := isDirectedTree_unfoldingVertex R; let Lunf := unfoldingActualLabellingLocal L
  let Ltr := actualLabellingTreeReroot hT Lunf r
  have hmap_incl (z : GraphRerootReachable r) :
      (outTargetMultiset z).map (fun w : GraphRerootReachable r ↦
          rawLabelOfActualLabelling L r w.1) =
        (outTargetMultiset z.1).map (rawLabelOfActualLabelling L r) :=
    (outTargetMultiset_map_of_starEquiv
      (Equiv.ofBijective _ (GraphRerootReachable.incl_star_bijective r z))
      (rawLabelOfActualLabelling L r) (fun w : GraphRerootReachable r ↦
        rawLabelOfActualLabelling L r w.1) fun _ ↦ rfl).symm
  have hmap_pref (q : Quiver.UnfoldingVertex R) (hq : UnfoldingPrefix q r) :
      (outTargetMultiset (GraphReroot.pref ⟨q, hq⟩ : GraphReroot r)).map
          (rawLabelOfActualLabelling L r) =
        (outTargetMultiset (treeRerootVertex hT r q)).map Ltr.label :=
    outTargetMultiset_map_of_starEquiv
      ((Equiv.ofBijective _ (graphRerootPrefunctor_star_bijective r
        (treeRerootVertex hT r q))).trans (Quiver.starTransport (graphRerootObj_pos hq)))
      (rawLabelOfActualLabelling L r) Ltr.label fun s ↦
        (rawLabel_graphRerootObj L r s.1).trans (actualLabellingTreeReroot_label hT Lunf r s.1).symm
  { no_incoming_root := GraphRerootReachable.isEmpty_hom_root r
    label := fun z ↦ rawLabelOfActualLabelling L r z.1
    prevLabel := fun z ↦ match hz : z.1.1 with
      | .orig u => L.prevLabel ⟨u, orig_ne_root_of_reachable L.no_incoming_root (hz ▸ z.1.2)⟩
      | .pref q => Ltr.prevLabel ⟨treeRerootVertex hT r q.1, fun hqr ↦ z.2 <| Subtype.ext <| by
          rw [hz]; exact congrArg GraphReroot.pref (Subtype.ext hqr)⟩
    multiset := L.multiset
    out_add_prev := fun ⟨⟨x, hx⟩, hne⟩ ↦ by
      rw [hmap_incl ⟨x, hx⟩]; rcases x with u | q
      · rw [outTargetMultiset_map_of_starEquiv (GraphReroot.origStarEquiv r u).symm
          (rawLabelOfActualLabelling L r) L.label fun _ ↦ rfl]
        exact L.out_add_prev ⟨u, orig_ne_root_of_reachable L.no_incoming_root hx⟩
      · have hout := Ltr.out_add_prev ⟨treeRerootVertex hT r q.1, fun hqr ↦ hne (Subtype.ext
          (congrArg GraphReroot.pref (Subtype.ext hqr)))⟩
        rw [hmap_pref q.1 q.2]; rwa [actualLabellingTreeReroot_multiset,
          actualLabellingTreeReroot_label] at hout
    incoming_eq := fun {y} ⟨⟨zx, hz⟩, hne⟩ f ↦ by
      rcases y with ⟨yx, hy⟩; rcases zx with u | q <;> rcases yx with a | q₀
      · exact L.incoming_eq ⟨u, orig_ne_root_of_reachable L.no_incoming_root hz⟩ f.down
      · exact L.incoming_eq ⟨u, orig_ne_root_of_reachable L.no_incoming_root hz⟩ f.down.1
      · exact PEmpty.elim f
      · have hq_ne : treeRerootVertex hT r q.1 ≠ treeRerootVertex hT r r :=
          fun hqr ↦ hne (Subtype.ext (congrArg GraphReroot.pref (Subtype.ext hqr)))
        let α : treeRerootVertex hT r q₀.1 ⟶ treeRerootVertex hT r q.1 :=
          (treeRerootHomEquiv hT r q₀.1 q.1).symm
            (Sum.inr ⟨ULift.up f.down, (nonempty_path_unfolding_iff_prefix q₀.1 r).mpr q₀.2⟩)
        exact (actualLabellingTreeReroot_label hT Lunf r (treeRerootVertex hT r q₀.1)).symm.trans
          (Ltr.incoming_eq ⟨treeRerootVertex hT r q.1, hq_ne⟩ α)
    root_multiset := by
      have hrm := Ltr.root_multiset
      rw [actualLabellingTreeReroot_multiset, actualLabellingTreeReroot_label] at hrm
      exact (hmap_incl (GraphRerootReachable.root r)).trans
        ((hmap_pref r (unfoldingPrefix_refl r)).trans hrm) }
/-- Label of `.orig u` under `actualLabellingGraphRerootReachable`. -/
@[simp] theorem actualLabellingGraphRerootReachable_label_orig {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Quiver.Star u)] {R : V} {X : Type w} [Finite X]
    (L : ActualLabelling V R X) (r : Quiver.UnfoldingVertex R) {u : V}
    (hu : Nonempty (Quiver.Path (GraphReroot.root r) (.orig u))) :
    (actualLabellingGraphRerootReachable L r).label ⟨.orig u, hu⟩ = L.label u := by rfl
/-- Label of `.pref q` under `actualLabellingGraphRerootReachable`. -/
@[simp] theorem actualLabellingGraphRerootReachable_label_pref {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Quiver.Star u)] {R : V} {X : Type w} [Finite X]
    (L : ActualLabelling V R X) (r : Quiver.UnfoldingVertex R)
    {q : { q : Quiver.UnfoldingVertex R // UnfoldingPrefix q r }}
    (hq : Nonempty (Quiver.Path (GraphReroot.root r) (.pref q))) :
    (actualLabellingGraphRerootReachable L r).label ⟨.pref q, hq⟩ = L.label q.1.target := by rfl
/-- `actualLabellingGraphRerootReachable` preserves `L.multiset`. -/
@[simp] theorem actualLabellingGraphRerootReachable_multiset {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Quiver.Star u)] {R : V} {X : Type w} [Finite X]
    (L : ActualLabelling V R X) (r : Quiver.UnfoldingVertex R) :
    (actualLabellingGraphRerootReachable L r).multiset = L.multiset := by rfl
/-- Forward direction of re-rooting invariance: if `(V, R)` admits an actual labelling, then
`(GraphRerootReachable r, GraphRerootReachable.root r)` admits an actual labelling for every
`r : Quiver.UnfoldingVertex R`. -/
theorem hasActualLabelling_graphRerootReachable_of_hasActualLabelling {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Quiver.Star u)] {R : V} (r : Quiver.UnfoldingVertex R)
    (hL : HasActualLabelling V R) :
    HasActualLabelling (GraphRerootReachable r) (GraphRerootReachable.root r) :=
  let ⟨_, _, ⟨L⟩⟩ := hL
  hasActualLabelling_of_nonempty (actualLabellingGraphRerootReachable L r)

section GraphRerootBaseEquiv
private def firstArrowSplit {V : Type u} [Quiver.{v} V] [DecidableEq V] {a : V} :
    ∀ {b : V}, Quiver.Path a b → a ≠ b → Σ c : V, (a ⟶ c) × Quiver.Path c b
  | _, .nil, hab => (hab rfl).elim
  | b, @Quiver.Path.cons _ _ _ c _ π' f, _ =>
    if h : a = c then ⟨b, h ▸ f, .nil⟩
    else let s := firstArrowSplit π' h; ⟨s.1, s.2.1, s.2.2.cons f⟩
private lemma eq_unfoldingRoot_of_prefix_root {V : Type u} [Quiver.{v} V] {R : V}
    {q : Quiver.UnfoldingVertex R} (hq : UnfoldingPrefix q (Quiver.unfoldingRoot R)) :
    q = Quiver.unfoldingRoot R :=
  unfoldingPrefix_unique_of_length hq (unfoldingPrefix_refl _)
    (Nat.eq_zero_of_le_zero (unfoldingPrefix_length_le hq))
private lemma unfoldingPrefix_cons_root_false {V : Type u} [Quiver.{v} V] {R : V}
    {q : Quiver.UnfoldingVertex R} {b : V} (d : q.target ⟶ b)
    (hp : UnfoldingPrefix ⟨b, q.path.cons d⟩ (Quiver.unfoldingRoot R)) : False := by
  have hl := unfoldingPrefix_length_le hp
  have hr : (Quiver.unfoldingRoot R).path.length = 0 := by rw [Quiver.unfoldingRoot_path]; rfl
  rw [Quiver.Path.length_cons] at hl; change q.path.length + 1 ≤ _ at hl; omega
private lemma unfoldingHom_to_unfoldingRoot_false {V : Type u} [Quiver.{v} V] {R : V}
    {q : Quiver.UnfoldingVertex R}
    (h : Quiver.UnfoldingHom q (Quiver.unfoldingRoot R)) : False := by
  have hl := congrArg Quiver.Path.length h.eq_cons
  have hr : (Quiver.unfoldingRoot R).path.length = 0 := by rw [Quiver.unfoldingRoot_path]; rfl
  change _ = (q.path.cons h.arrow).length at hl; rw [Quiver.Path.length_cons] at hl; omega
/-- At the trivial walk `Quiver.unfoldingRoot R`, `GraphRerootReachable` is rooted-quiver
isomorphic to `(V, R)` whenever `(V, R)` is rooted with no incoming arrows at `R`. -/
noncomputable def graphRerootReachableRootEquiv {V : Type u} [Quiver.{v} V] {R : V}
    (hRoot : Quiver.IsRootedGraph V R) (hNoIn : ∀ u : V, IsEmpty (u ⟶ R)) :
    Quiver.RootedEquiv (GraphRerootReachable (Quiver.unfoldingRoot R))
      (GraphRerootReachable.root (Quiver.unfoldingRoot R)) V R := by
  classical
  let r₀ := Quiver.unfoldingRoot R
  have hreach (w : V) (hw : w ≠ R) : Nonempty (Quiver.Path (GraphReroot.root r₀) (.orig w)) := by
    let s := firstArrowSplit (hRoot w).some hw.symm
    let e₀ : GraphReroot.root r₀ ⟶ .orig s.1 :=
      ULift.up ⟨s.2.1, unfoldingPrefix_cons_root_false (q := r₀) s.2.1⟩
    exact ⟨e₀.toPath.comp ((⟨GraphReroot.orig, fun f ↦ ULift.up f⟩ : V ⥤q GraphReroot r₀).mapPath
      s.2.2)⟩
  let toV : GraphRerootReachable r₀ → V := fun x ↦
    match x.1 with | .orig w => w | .pref q => q.1.target
  let invV : V → GraphRerootReachable r₀ := fun w ↦
    if hw : w = R then GraphRerootReachable.root r₀ else ⟨.orig w, hreach w hw⟩
  have hleft : Function.LeftInverse invV toV := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
    rcases x with w | q
    · simp [toV, invV, orig_ne_root_of_reachable hNoIn hx]
    · have hq : q.1 = r₀ := eq_unfoldingRoot_of_prefix_root q.2
      have htar : q.1.target = R :=
        (congrArg Quiver.UnfoldingVertex.target hq).trans (Quiver.unfoldingRoot_target R)
      simp only [toV, invV, htar, ↓reduceDIte]
      exact congrArg GraphReroot.pref (Subtype.ext hq.symm)
  have hright : Function.RightInverse invV toV := fun w ↦ by
    by_cases hw : w = R
    · simp only [invV, hw, ↓reduceDIte]; exact Quiver.unfoldingRoot_target R
    · simp [toV, invV, hw]
  refine ⟨⟨⟨toV, invV, hleft, hright⟩, fun {x y} ↦ ?_⟩, rfl⟩
  rcases x with ⟨_ | q₁, hx⟩ <;> rcases y with ⟨b | q₂, hy⟩
  · exact Equiv.ulift
  · have htar₂ : q₂.1.target = R :=
      (congrArg Quiver.UnfoldingVertex.target (eq_unfoldingRoot_of_prefix_root q₂.2)).trans
        (Quiver.unfoldingRoot_target R)
    exact ⟨PEmpty.elim, fun f ↦ ((hNoIn _).false (Quiver.homOfEq f rfl htar₂)).elim,
      fun f ↦ PEmpty.elim f, fun f ↦ ((hNoIn _).false (Quiver.homOfEq f rfl htar₂)).elim⟩
  · exact ⟨fun f ↦ f.down.1, fun d ↦ ULift.up ⟨d, unfoldingPrefix_cons_root_false (q := q₁.1) d⟩,
      fun ⟨⟨_, _⟩⟩ ↦ rfl, fun _ ↦ rfl⟩
  · have htar₂ : q₂.1.target = R :=
      (congrArg Quiver.UnfoldingVertex.target (eq_unfoldingRoot_of_prefix_root q₂.2)).trans
        (Quiver.unfoldingRoot_target R)
    have hemp (f : (GraphReroot.pref q₁ : GraphReroot r₀) ⟶ .pref q₂) : False := by
      have h := f.down; rw [eq_unfoldingRoot_of_prefix_root q₁.2] at h
      exact unfoldingHom_to_unfoldingRoot_false h
    exact ⟨fun f ↦ (hemp f).elim, fun f ↦ ((hNoIn _).false (Quiver.homOfEq f rfl htar₂)).elim,
      fun f ↦ (hemp f).elim, fun f ↦ ((hNoIn _).false (Quiver.homOfEq f rfl htar₂)).elim⟩
end GraphRerootBaseEquiv

section GraphRerootInductiveStep
variable {V : Type u} [Quiver.{v} V] {R : V}
private lemma not_unfoldingPrefix_cons_self (r : Quiver.UnfoldingVertex R) {b : V}
    (d : r.target ⟶ b) : ¬ UnfoldingPrefix ⟨b, r.path.cons d⟩ r := fun h ↦ by
  have hl := unfoldingPrefix_length_le h; simp at hl
private lemma prefix_cons_step {u₀ v : V} (path₀ : Quiver.Path R u₀) (e : u₀ ⟶ v) :
    UnfoldingPrefix (⟨u₀, path₀⟩ : Quiver.UnfoldingVertex R) ⟨v, path₀.cons e⟩ :=
  ⟨e.toPath, (Quiver.Path.comp_toPath_eq_cons path₀ e).symm⟩
private def origHomRoot {r : Quiver.UnfoldingVertex R} {b : V} (d : r.target ⟶ b) :
    GraphReroot.root r ⟶ .orig b := ULift.up ⟨d, not_unfoldingPrefix_cons_self r d⟩
private lemma origReachRoot {r : Quiver.UnfoldingVertex R} {b : V} (d : r.target ⟶ b) :
    Nonempty (Quiver.Path (GraphReroot.root r) (.orig b)) := ⟨(origHomRoot d).toPath⟩
private def rootBackStepHom {u₀ v : V} (path₀ : Quiver.Path R u₀) (e : u₀ ⟶ v) :
    GraphReroot.root ⟨v, path₀.cons e⟩ ⟶ .pref ⟨⟨u₀, path₀⟩, prefix_cons_step path₀ e⟩ :=
  ULift.up ⟨e, rfl⟩
private def rootBackStep {u₀ v : V} (path₀ : Quiver.Path R u₀) (e : u₀ ⟶ v) :
    GraphRerootReachable (⟨v, path₀.cons e⟩ : Quiver.UnfoldingVertex R) :=
  ⟨.pref ⟨⟨u₀, path₀⟩, prefix_cons_step path₀ e⟩, ⟨(rootBackStepHom path₀ e).toPath⟩⟩
/-- Explicit outgoing-star equivalence at the root of `GraphRerootReachable ⟨v, path₀.cons e⟩`:
its outgoing arrows consist of `Quiver.Star v` together with the unique reversed step to `path₀`. -/
def graphRerootRootConsStarEquiv {u₀ v : V} (path₀ : Quiver.Path R u₀) (e : u₀ ⟶ v) :
    Quiver.Star (GraphRerootReachable.root (⟨v, path₀.cons e⟩ : Quiver.UnfoldingVertex R)) ≃
      Quiver.Star v ⊕ PUnit.{1} where
  toFun | ⟨⟨.orig b, _⟩, f⟩ => .inl ⟨b, f.down.1⟩ | ⟨⟨.pref _, _⟩, _⟩ => .inr .unit
  invFun
    | .inl ⟨b, d⟩ => ⟨⟨.orig b, origReachRoot d⟩, origHomRoot d⟩
    | .inr _ => ⟨rootBackStep path₀ e, rootBackStepHom path₀ e⟩
  left_inv := fun ⟨⟨y, _⟩, f⟩ ↦ by
    rcases y with b | ⟨⟨qt, qpath⟩, hq⟩
    · rcases f with ⟨⟨_, _⟩⟩; rfl
    · rcases f with ⟨⟨arr, harr⟩⟩
      change path₀.cons e = qpath.cons arr at harr
      have htu : u₀ = qt := Quiver.Path.obj_eq_of_cons_eq_cons harr; subst htu
      have hpeq : path₀ = qpath := eq_of_heq (Quiver.Path.heq_of_cons_eq_cons harr); subst hpeq
      have haeq : e = arr := eq_of_heq (Quiver.Path.hom_heq_of_cons_eq_cons harr); subst haeq; rfl
  right_inv := fun | .inl ⟨_, _⟩ => rfl | .inr .unit => rfl
/-- For any positive-length walk `r`, the root of `GraphRerootReachable r` has outgoing degree
`Nat.card (Quiver.Star r.target) + 1`. -/
theorem card_star_graphRerootReachable_root_of_length_pos [∀ u : V, Finite (Quiver.Star u)]
    {r : Quiver.UnfoldingVertex R} (hr : 0 < r.path.length) :
    Nat.card (Quiver.Star (GraphRerootReachable.root r)) = Nat.card (Quiver.Star r.target) + 1 := by
  rcases r with ⟨v, _ | @⟨u₀, _, path₀, e⟩⟩
  · simp at hr
  · let _ := Fintype.ofFinite (Quiver.Star v)
    let _ := Fintype.ofFinite (Quiver.Star (GraphRerootReachable.root ⟨v, path₀.cons e⟩))
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_congr (graphRerootRootConsStarEquiv path₀ e), Fintype.card_sum,
      Fintype.card_punit]
/-- `Fintype.card` form of `card_star_graphRerootReachable_root_of_length_pos`. -/
theorem fintype_card_star_graphRerootReachable_root_of_length_pos
    [∀ a b : V, Fintype (a ⟶ b)] [Fintype V] {r : Quiver.UnfoldingVertex R}
    (hr : 0 < r.path.length) :
    Fintype.card (Quiver.Star (GraphRerootReachable.root r)) =
      Fintype.card (Quiver.Star r.target) + 1 := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact card_star_graphRerootReachable_root_of_length_pos hr
private def embedGraphRerootStep {u₀ v : V} (path₀ : Quiver.Path R u₀) (e : u₀ ⟶ v) :
    GraphReroot (⟨u₀, path₀⟩ : Quiver.UnfoldingVertex R) →
      GraphReroot (⟨v, path₀.cons e⟩ : Quiver.UnfoldingVertex R)
  | .orig a => .orig a
  | .pref ⟨q, hq⟩ => .pref ⟨q, unfoldingPrefix_trans hq (prefix_cons_step path₀ e)⟩
private lemma embedGraphRerootStep_ne_root {u₀ v : V} (path₀ : Quiver.Path R u₀) (e : u₀ ⟶ v) :
    ∀ x : GraphReroot (⟨u₀, path₀⟩ : Quiver.UnfoldingVertex R),
      embedGraphRerootStep path₀ e x ≠
        GraphReroot.root (⟨v, path₀.cons e⟩ : Quiver.UnfoldingVertex R)
  | .orig _, h => nomatch h
  | .pref ⟨q, hq⟩, h => by
    have hle := unfoldingPrefix_length_le hq
    have hq_eq : q = ⟨v, path₀.cons e⟩ := congrArg Subtype.val (GraphReroot.pref.inj h)
    rw [hq_eq] at hle; simp at hle
private lemma cons_eq_cons_iff_star {u₀ v b : V} (path₀ : Quiver.Path R u₀) (e : u₀ ⟶ v)
    (d : u₀ ⟶ b) :
    (⟨b, path₀.cons d⟩ : Quiver.UnfoldingVertex R) = ⟨v, path₀.cons e⟩ ↔
      (⟨b, d⟩ : Quiver.Star u₀) = ⟨v, e⟩ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by cases h; rfl⟩
  have hb : b = v := congrArg Quiver.UnfoldingVertex.target h; subst hb
  exact congrArg (Sigma.mk b) (eq_of_heq (Quiver.Path.hom_heq_of_cons_eq_cons
    (eq_of_heq ((Quiver.UnfoldingVertex.mk.injEq _ _ _ _).mp h).2)))
private noncomputable def liftHomOrSpecial {u₀ v : V} (path₀ : Quiver.Path R u₀) (e : u₀ ⟶ v)
    {x y : GraphReroot (⟨u₀, path₀⟩ : Quiver.UnfoldingVertex R)} (α : x ⟶ y) :
    (embedGraphRerootStep path₀ e x ⟶ embedGraphRerootStep path₀ e y) ⊕
      PLift (x = GraphReroot.root ⟨u₀, path₀⟩ ∧ y = .orig v ∧
        α ≍ (origHomRoot e : GraphReroot.root ⟨u₀, path₀⟩ ⟶ .orig v)) := by
  classical
  let r₀ : Quiver.UnfoldingVertex R := ⟨u₀, path₀⟩
  let r : Quiver.UnfoldingVertex R := ⟨v, path₀.cons e⟩
  rcases x with a | ⟨q, hq⟩ <;> rcases y with b | ⟨q', hq'⟩
  · exact .inl α
  · exact PEmpty.elim α
  · rcases α with ⟨⟨d, hd⟩⟩
    by_cases hspec : (⟨b, q.path.cons d⟩ : Quiver.UnfoldingVertex R) = r
    · have hlen : q.path.length + 1 = path₀.length + 1 := by
        simpa [r] using congrArg (fun z : Quiver.UnfoldingVertex R ↦ z.path.length) hspec
      have hqr₀ := unfoldingPrefix_unique_of_length hq (unfoldingPrefix_refl r₀) (Nat.succ.inj hlen)
      rcases q with ⟨qt, qpath⟩
      cases (congrArg Quiver.UnfoldingVertex.target hqr₀ : qt = u₀)
      cases (eq_of_heq ((Quiver.UnfoldingVertex.mk.injEq _ _ _ _).mp hqr₀).2 : qpath = path₀)
      have hst := (cons_eq_cons_iff_star path₀ e d).mp hspec
      cases (congrArg Sigma.fst hst : b = v); cases (eq_of_heq (Sigma.ext_iff.mp hst).2 : d = e)
      exact .inr ⟨⟨congrArg GraphReroot.pref (Subtype.ext rfl), rfl, heq_of_eq rfl⟩⟩
    · exact .inl (ULift.up ⟨d, fun hpre ↦
        ((unfoldingPrefix_cons_iff ⟨b, q.path.cons d⟩ r₀ e).mp hpre).elim hspec hd⟩)
  · exact .inl α
private lemma reachable_embed_or_orig_target {u₀ v : V} (path₀ : Quiver.Path R u₀) (e : u₀ ⟶ v)
    {z : GraphReroot (⟨u₀, path₀⟩ : Quiver.UnfoldingVertex R)}
    (hz : Nonempty (Quiver.Path (GraphReroot.root ⟨u₀, path₀⟩) z)) :
    Nonempty (Quiver.Path (GraphReroot.root ⟨v, path₀.cons e⟩)
      (embedGraphRerootStep path₀ e z)) ∨ z = .orig v := by
  obtain ⟨π⟩ := hz; induction π with
  | nil => exact .inl ⟨(rootBackStepHom path₀ e).toPath⟩
  | @cons x y _ α ih =>
    rcases ih with ⟨⟨πx⟩⟩ | rfl
    · rcases liftHomOrSpecial path₀ e α with α' | ⟨⟨_, rfl, _⟩⟩
      · exact .inl ⟨πx.cons α'⟩
      · exact .inr rfl
    · rcases y with w | ⟨_, _⟩
      · exact .inl (origReachRoot α.down)
      · exact PEmpty.elim α
private noncomputable def starEmbedNonRootEquiv {u₀ v : V} (path₀ : Quiver.Path R u₀)
    (e : u₀ ⟶ v) {z : GraphRerootReachable (⟨u₀, path₀⟩ : Quiver.UnfoldingVertex R)}
    (hz_ne : z ≠ GraphRerootReachable.root ⟨u₀, path₀⟩)
    (hreach : Nonempty (Quiver.Path (GraphReroot.root ⟨v, path₀.cons e⟩)
      (embedGraphRerootStep path₀ e z.1))) :
    let ez : GraphRerootReachable (⟨v, path₀.cons e⟩ : Quiver.UnfoldingVertex R) :=
      ⟨embedGraphRerootStep path₀ e z.1, hreach⟩
    Quiver.Star z ≃ Quiver.Star ez := by
  intro ez; let r₀ : Quiver.UnfoldingVertex R := ⟨u₀, path₀⟩
  rcases z with ⟨a | ⟨q, hq⟩, hz⟩
  · exact
      { toFun := fun | ⟨⟨.orig b, _⟩, α⟩ => ⟨⟨.orig b, ⟨hreach.some.cons α⟩⟩, α⟩
                     | ⟨⟨.pref _, _⟩, emp⟩ => PEmpty.elim emp
        invFun := fun | ⟨⟨.orig b, _⟩, β⟩ => ⟨⟨.orig b, ⟨hz.some.cons β⟩⟩, β⟩
                      | ⟨⟨.pref _, _⟩, emp⟩ => PEmpty.elim emp
        left_inv := fun | ⟨⟨.orig _, _⟩, _⟩ => rfl | ⟨⟨.pref _, _⟩, emp⟩ => PEmpty.elim emp
        right_inv := fun | ⟨⟨.orig _, _⟩, _⟩ => rfl | ⟨⟨.pref _, _⟩, emp⟩ => PEmpty.elim emp }
  · have hq_ne : q ≠ r₀ := fun hqr ↦
      hz_ne (Subtype.ext (congrArg GraphReroot.pref (Subtype.ext hqr)))
    have hnot_eq_r {b : V} (d : q.target ⟶ b) :
        (⟨b, q.path.cons d⟩ : Quiver.UnfoldingVertex R) ≠ ⟨v, path₀.cons e⟩ := fun hs ↦ by
      have hlen : q.path.length + 1 = path₀.length + 1 := by
        simpa using congrArg (fun x : Quiver.UnfoldingVertex R ↦ x.path.length) hs
      exact hq_ne
        (unfoldingPrefix_unique_of_length hq (unfoldingPrefix_refl r₀) (Nat.succ.inj hlen))
    exact
      { toFun := fun
          | ⟨⟨.orig b, _⟩, ⟨⟨d, hd⟩⟩⟩ =>
            let f : GraphReroot.pref ⟨q, unfoldingPrefix_trans hq (prefix_cons_step path₀ e)⟩ ⟶
                .orig b :=
              ULift.up ⟨d, fun hp ↦ ((unfoldingPrefix_cons_iff _ r₀ e).mp hp).elim (hnot_eq_r d) hd⟩
            ⟨⟨.orig b, ⟨hreach.some.cons f⟩⟩, f⟩
          | ⟨⟨.pref ⟨q', hq'⟩, _⟩, ⟨hα⟩⟩ =>
            let f : GraphReroot.pref ⟨q, unfoldingPrefix_trans hq (prefix_cons_step path₀ e)⟩ ⟶
                .pref ⟨q', unfoldingPrefix_trans hq' (prefix_cons_step path₀ e)⟩ := ULift.up hα
            ⟨⟨.pref ⟨q', unfoldingPrefix_trans hq' (prefix_cons_step path₀ e)⟩,
              ⟨hreach.some.cons f⟩⟩, f⟩
        invFun := fun
          | ⟨⟨.orig b, _⟩, ⟨⟨d, hd⟩⟩⟩ =>
            let f : (GraphReroot.pref ⟨q, hq⟩ : GraphReroot r₀) ⟶ .orig b :=
              ULift.up ⟨d, fun hp₀ ↦ hd ((unfoldingPrefix_cons_iff _ r₀ e).mpr (.inr hp₀))⟩
            ⟨⟨.orig b, ⟨hz.some.cons f⟩⟩, f⟩
          | ⟨⟨.pref ⟨q', _⟩, _⟩, ⟨hβ⟩⟩ =>
            have hq'r₀ : UnfoldingPrefix q' r₀ := unfoldingPrefix_trans
              ⟨hβ.arrow.toPath, hβ.eq_cons.trans (Quiver.Path.comp_toPath_eq_cons _ _).symm⟩ hq
            let f : (GraphReroot.pref ⟨q, hq⟩ : GraphReroot r₀) ⟶ .pref ⟨q', hq'r₀⟩ := ULift.up hβ
            ⟨⟨.pref ⟨q', hq'r₀⟩, ⟨hz.some.cons f⟩⟩, f⟩
        left_inv := fun | ⟨⟨.orig _, _⟩, ⟨⟨_, _⟩⟩⟩ | ⟨⟨.pref ⟨_, _⟩, _⟩, ⟨_⟩⟩ => rfl
        right_inv := fun | ⟨⟨.orig _, _⟩, ⟨⟨_, _⟩⟩⟩ | ⟨⟨.pref ⟨_, _⟩, _⟩, ⟨_⟩⟩ => rfl }
private lemma starEmbedNonRootEquiv_fst_coe {u₀ v : V} (path₀ : Quiver.Path R u₀)
    (e : u₀ ⟶ v) {z : GraphRerootReachable (⟨u₀, path₀⟩ : Quiver.UnfoldingVertex R)}
    (hz_ne : z ≠ GraphRerootReachable.root ⟨u₀, path₀⟩)
    (hreach : Nonempty (Quiver.Path (GraphReroot.root ⟨v, path₀.cons e⟩)
      (embedGraphRerootStep path₀ e z.1))) (s : Quiver.Star z) :
    ((starEmbedNonRootEquiv path₀ e hz_ne hreach) s).1.1 = embedGraphRerootStep path₀ e s.1.1 := by
  rcases z with ⟨a | ⟨q, hq⟩, hz⟩ <;> rcases s with ⟨⟨b | ⟨q', hq'⟩, _⟩, α⟩
  · rfl
  · exact PEmpty.elim α
  · rcases α with ⟨⟨_, _⟩⟩; rfl
  · rcases α with ⟨_⟩; rfl
private noncomputable def starRootStepEquiv {u₀ v : V} (path₀ : Quiver.Path R u₀) (e : u₀ ⟶ v) :
    Quiver.Star (GraphRerootReachable.root (⟨u₀, path₀⟩ : Quiver.UnfoldingVertex R)) ≃
      Quiver.Star (rootBackStep path₀ e) ⊕ PUnit.{1} := by
  classical
  let r₀ : Quiver.UnfoldingVertex R := ⟨u₀, path₀⟩
  let r : Quiver.UnfoldingVertex R := ⟨v, path₀.cons e⟩
  let p₀ := rootBackStep path₀ e; let specHom : GraphReroot.root r₀ ⟶ .orig v := origHomRoot e
  refine
    { toFun := fun
        | ⟨⟨.orig b, _⟩, ⟨⟨d, hd⟩⟩⟩ =>
          if hst : (⟨b, d⟩ : Quiver.Star u₀) = ⟨v, e⟩ then .inr .unit
          else
            let f : p₀.1 ⟶ .orig b := ULift.up ⟨d, fun hp ↦
              ((unfoldingPrefix_cons_iff _ r₀ e).mp hp).elim
                (hst ∘ (cons_eq_cons_iff_star path₀ e d).mp) hd⟩
            .inl ⟨(⟨.orig b, ⟨p₀.2.some.cons f⟩⟩ : GraphRerootReachable r), f⟩
        | ⟨⟨.pref ⟨q', hq'⟩, _⟩, ⟨hα⟩⟩ =>
          let f : p₀.1 ⟶ .pref ⟨q', unfoldingPrefix_trans hq' (prefix_cons_step path₀ e)⟩ :=
            ULift.up hα
          .inl ⟨(⟨.pref ⟨q', unfoldingPrefix_trans hq' (prefix_cons_step path₀ e)⟩,
            ⟨p₀.2.some.cons f⟩⟩ : GraphRerootReachable r), f⟩
      invFun := fun
        | .inl ⟨⟨.orig b, _⟩, ⟨⟨d, _⟩⟩⟩ =>
          ⟨(⟨.orig b, origReachRoot d⟩ : GraphRerootReachable r₀), origHomRoot d⟩
        | .inl ⟨⟨.pref ⟨q', _⟩, _⟩, ⟨hβ⟩⟩ =>
          have hq'r₀ : UnfoldingPrefix q' r₀ :=
            ⟨hβ.arrow.toPath, hβ.eq_cons.trans (Quiver.Path.comp_toPath_eq_cons _ _).symm⟩
          let f : GraphReroot.root r₀ ⟶ .pref ⟨q', hq'r₀⟩ := ULift.up hβ
          ⟨(⟨.pref ⟨q', hq'r₀⟩, ⟨f.toPath⟩⟩ : GraphRerootReachable r₀), f⟩
        | .inr _ => ⟨(⟨.orig v, ⟨specHom.toPath⟩⟩ : GraphRerootReachable r₀), specHom⟩
      left_inv := fun ⟨⟨y, _⟩, α⟩ ↦ ?_, right_inv := fun x ↦ ?_ }
  · rcases y with b | ⟨q', hq'⟩
    · rcases α with ⟨⟨d, hd⟩⟩; dsimp only; split_ifs with hst <;> try cases hst
      all_goals rfl
    · rcases α with ⟨_⟩; rfl
  · rcases x with ⟨⟨b | ⟨q', hq'⟩, _⟩, β⟩ | ⟨⟩
    · rcases β with ⟨⟨d, hd⟩⟩
      have hst : (⟨b, d⟩ : Quiver.Star u₀) ≠ ⟨v, e⟩ := fun hs ↦ by
        cases hs; exact hd (unfoldingPrefix_refl r)
      dsimp only [origHomRoot]; split_ifs with hst'
      · exact (hst hst').elim
      · rfl
    · rcases β with ⟨_⟩; rfl
    · dsimp only [specHom, origHomRoot]; split_ifs with hst
      · rfl
      · exact (hst rfl).elim
private lemma outTargetMultiset_map_of_starSumPUnit {A B α : Type*} [Quiver A] [Quiver B]
    {a : A} {b : B} [Finite (Quiver.Star a)] [Finite (Quiver.Star b)]
    (eqv : Quiver.Star a ≃ Quiver.Star b ⊕ PUnit.{1}) (fa : A → α) (fb : B → α) (c : α)
    (hl : ∀ s : Quiver.Star b, fa (eqv.symm (.inl s)).1 = fb s.1)
    (hr : fa (eqv.symm (.inr .unit)).1 = c) :
    (outTargetMultiset a).map fa = (outTargetMultiset b).map fb + {c} := by
  let _ := Fintype.ofFinite (Quiver.Star a); let _ := Fintype.ofFinite (Quiver.Star b)
  have huniv : (Finset.univ : Finset (Quiver.Star a)) =
      (Finset.univ : Finset (Quiver.Star b ⊕ PUnit.{1})).map eqv.symm.toEmbedding := by ext; simp
  rw [outTargetMultiset_eq_univ_map a, outTargetMultiset_eq_univ_map b, huniv, Finset.map_val,
    ← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.map_map, Multiset.map_map,
    Multiset.map_map, Multiset.map_disjSum]
  exact congrArg₂ (· + ·) (Multiset.map_congr rfl fun s _ ↦ hl s) (by simp [hr])
private noncomputable def starRootConsOrigEquiv {u₀ v : V} (path₀ : Quiver.Path R u₀) (e : u₀ ⟶ v)
    (q : Quiver.UnfoldingVertex R) (ov : GraphRerootReachable q) (hov : ov.1 = .orig v) :
    Quiver.Star (GraphRerootReachable.root (⟨v, path₀.cons e⟩ : Quiver.UnfoldingVertex R)) ≃
      Quiver.Star ov ⊕ PUnit.{1} :=
  match ov, hov with
  | ⟨_, hx⟩, rfl => (graphRerootRootConsStarEquiv path₀ e).trans (Equiv.sumCongr
      ((Equiv.ofBijective _ (GraphRerootReachable.incl_star_bijective q ⟨.orig v, hx⟩)).trans
        (GraphReroot.origStarEquiv q v)).symm (Equiv.refl _))
/-- One-step descent of an actual labelling from `GraphRerootReachable ⟨v, path₀.cons e⟩` to
`GraphRerootReachable ⟨u₀, path₀⟩` on a sink-free quiver. -/
noncomputable def actualLabellingGraphRerootReachableStep [∀ u : V, Finite (Quiver.Star u)]
    (hNS : Quiver.HasNoSinks V) {u₀ v : V} (path₀ : Quiver.Path R u₀) (e : u₀ ⟶ v)
    {X : Type w} [Finite X]
    (L : ActualLabelling (GraphRerootReachable (⟨v, path₀.cons e⟩ : Quiver.UnfoldingVertex R))
      (GraphRerootReachable.root ⟨v, path₀.cons e⟩) X) :
    ActualLabelling (GraphRerootReachable (⟨u₀, path₀⟩ : Quiver.UnfoldingVertex R))
      (GraphRerootReachable.root ⟨u₀, path₀⟩) X := by
  classical
  let r₀ : Quiver.UnfoldingVertex R := ⟨u₀, path₀⟩
  let r : Quiver.UnfoldingVertex R := ⟨v, path₀.cons e⟩
  let p₀ := rootBackStep path₀ e
  have hp₀_ne : p₀ ≠ GraphRerootReachable.root r :=
    embedGraphRerootStep_ne_root path₀ e (GraphReroot.root r₀) ∘ congrArg Subtype.val
  have hp₀_prev : L.prevLabel ⟨p₀, hp₀_ne⟩ = L.label (GraphRerootReachable.root r) :=
    (L.incoming_eq ⟨p₀, hp₀_ne⟩ (rootBackStepHom path₀ e)).symm
  let lbl₀ : GraphRerootReachable r₀ → X := fun z ↦
    if h : Nonempty (Quiver.Path (GraphReroot.root r) (embedGraphRerootStep path₀ e z.1)) then
      L.label ⟨embedGraphRerootStep path₀ e z.1, h⟩
    else L.label (GraphRerootReachable.root r)
  let prev₀ : { z : GraphRerootReachable r₀ // z ≠ GraphRerootReachable.root r₀ } → X := fun z ↦
    if h : Nonempty (Quiver.Path (GraphReroot.root r) (embedGraphRerootStep path₀ e z.1.1)) then
      L.prevLabel ⟨⟨embedGraphRerootStep path₀ e z.1.1, h⟩,
        fun hr ↦ embedGraphRerootStep_ne_root path₀ e z.1.1 (congrArg Subtype.val hr)⟩
    else L.label p₀
  have hlbl_pos (z : GraphRerootReachable r₀)
      (h : Nonempty (Quiver.Path (GraphReroot.root r) (embedGraphRerootStep path₀ e z.1))) :
      lbl₀ z = L.label ⟨embedGraphRerootStep path₀ e z.1, h⟩ := dite_eq_left_of_eq_true (eq_true h)
  have hprev_pos (z : { z : GraphRerootReachable r₀ // z ≠ GraphRerootReachable.root r₀ })
      (h : Nonempty (Quiver.Path (GraphReroot.root r) (embedGraphRerootStep path₀ e z.1.1))) :
      prev₀ z = L.prevLabel ⟨⟨embedGraphRerootStep path₀ e z.1.1, h⟩,
        fun hr ↦ embedGraphRerootStep_ne_root path₀ e z.1.1 (congrArg Subtype.val hr)⟩ :=
    dite_eq_left_of_eq_true (eq_true h)
  have hov_reach_eq (hv_reach : Nonempty (Quiver.Path (GraphReroot.root r) (.orig v))) :
      L.label ⟨.orig v, hv_reach⟩ = L.label (GraphRerootReachable.root r) ∧
        L.prevLabel ⟨⟨.orig v, hv_reach⟩, fun h ↦ nomatch congrArg Subtype.val h⟩ =
          L.label p₀ := by
    let ov : GraphRerootReachable r := ⟨.orig v, hv_reach⟩
    have hov_ne : ov ≠ GraphRerootReachable.root r := fun h ↦ nomatch congrArg Subtype.val h
    obtain ⟨⟨w, f⟩⟩ := (Quiver.hasNoSinks_iff_nonempty_star V).mp hNS v
    let ow : GraphRerootReachable r := ⟨.orig w, origReachRoot f⟩
    have how_ne : ow ≠ GraphRerootReachable.root r := fun h ↦ nomatch congrArg Subtype.val h
    have hl_eq : L.label ov = L.label (GraphRerootReachable.root r) :=
      (L.incoming_eq ⟨ow, how_ne⟩ (ULift.up f : ov ⟶ ow)).trans
        (L.incoming_eq ⟨ow, how_ne⟩ (origHomRoot f)).symm
    have hroot_sum : (outTargetMultiset (GraphRerootReachable.root r)).map L.label =
        (outTargetMultiset ov).map L.label + {L.label p₀} :=
      outTargetMultiset_map_of_starSumPUnit (starRootConsOrigEquiv path₀ e r ov rfl) L.label L.label
        (L.label p₀) (fun | ⟨⟨.orig _, _⟩, _⟩ => congrArg L.label (Subtype.ext rfl)
                           | ⟨⟨.pref ⟨_, _⟩, _⟩, β⟩ => PEmpty.elim β)
        (congrArg L.label (Subtype.ext rfl))
    have heq_mult : (outTargetMultiset ov).map L.label + {L.label p₀} =
        (outTargetMultiset ov).map L.label + {L.prevLabel ⟨ov, hov_ne⟩} := by
      rw [← hroot_sum, L.root_multiset, ← hl_eq, ← L.out_add_prev ⟨ov, hov_ne⟩]
    exact ⟨hl_eq, (Multiset.singleton_inj.mp (add_left_cancel heq_mult)).symm⟩
  have hlbl_orig_v (z : GraphRerootReachable r₀) (hz : z.1 = .orig v) :
      lbl₀ z = L.label (GraphRerootReachable.root r) := by
    by_cases h : Nonempty (Quiver.Path (GraphReroot.root r) (embedGraphRerootStep path₀ e z.1))
    · have hv' : Nonempty (Quiver.Path (GraphReroot.root r) (.orig v)) := by
        simpa [hz, embedGraphRerootStep] using h
      rw [hlbl_pos z h, show (⟨embedGraphRerootStep path₀ e z.1, h⟩ : GraphRerootReachable r) =
        ⟨.orig v, hv'⟩ from Subtype.ext (by simp [hz, embedGraphRerootStep])]
      exact (hov_reach_eq hv').1
    · exact dite_eq_right_of_eq_false (eq_false h)
  have hprev_orig_v (z : { z : GraphRerootReachable r₀ // z ≠ GraphRerootReachable.root r₀ })
      (hz : z.1.1 = .orig v) : prev₀ z = L.label p₀ := by
    by_cases h : Nonempty (Quiver.Path (GraphReroot.root r) (embedGraphRerootStep path₀ e z.1.1))
    · have hv' : Nonempty (Quiver.Path (GraphReroot.root r) (.orig v)) := by
        simpa [hz, embedGraphRerootStep] using h
      rw [hprev_pos z h, show (⟨⟨embedGraphRerootStep path₀ e z.1.1, h⟩, fun hr ↦
          embedGraphRerootStep_ne_root path₀ e z.1.1 (congrArg Subtype.val hr)⟩ :
          { w : GraphRerootReachable r // w ≠ GraphRerootReachable.root r }) =
          ⟨⟨.orig v, hv'⟩, fun hr ↦ nomatch congrArg Subtype.val hr⟩ from
        Subtype.ext (Subtype.ext (by simp [hz, embedGraphRerootStep]))]
      exact (hov_reach_eq hv').2
    · exact dite_eq_right_of_eq_false (eq_false h)
  refine ⟨GraphRerootReachable.isEmpty_hom_root r₀, lbl₀, prev₀, L.multiset,
    fun z ↦ ?_, fun {x} z α ↦ ?_, ?_⟩
  · by_cases hzv : z.1.1 = .orig v
    · rw [hprev_orig_v z hzv, hlbl_orig_v z.1 hzv, ← L.root_multiset]
      rcases z with ⟨⟨zx, hz⟩, hne⟩; cases hzv
      let z_sub : GraphRerootReachable r₀ := ⟨.orig v, hz⟩
      refine (outTargetMultiset_map_of_starSumPUnit (starRootConsOrigEquiv path₀ e r₀ z_sub rfl)
        L.label lbl₀ (L.label p₀) (fun s ↦ ?_) (congrArg L.label (Subtype.ext rfl))).symm
      rcases s with ⟨⟨b | ⟨_, _⟩, hy⟩, β⟩
      · rw [hlbl_pos ⟨.orig b, hy⟩ (origReachRoot β.down)]; exact congrArg L.label (Subtype.ext rfl)
      · exact PEmpty.elim β
    · have hreach := (reachable_embed_or_orig_target path₀ e z.1.2).resolve_right hzv
      let ez : GraphRerootReachable r := ⟨embedGraphRerootStep path₀ e z.1.1, hreach⟩
      have hez_ne : ez ≠ GraphRerootReachable.root r :=
        fun hr ↦ embedGraphRerootStep_ne_root path₀ e z.1.1 (congrArg Subtype.val hr)
      rw [hlbl_pos z.1 hreach, hprev_pos z hreach]
      have hmap : (outTargetMultiset z.1).map lbl₀ = (outTargetMultiset ez).map L.label :=
        (outTargetMultiset_map_of_starEquiv (u := z.1) (u' := ez)
          (starEmbedNonRootEquiv path₀ e z.2 hreach) L.label lbl₀ fun s ↦ by
            have hcoe := starEmbedNonRootEquiv_fst_coe path₀ e z.2 hreach s
            exact ((hlbl_pos s.1 (hcoe ▸ ((starEmbedNonRootEquiv path₀ e z.2 hreach) s).1.2)).trans
              (congrArg L.label (Subtype.ext hcoe.symm))).symm).symm
      rw [hmap]; exact L.out_add_prev ⟨ez, hez_ne⟩
  · by_cases hxv : x.1 = .orig v
    · rw [hlbl_orig_v x hxv]
      let α0 : x.1 ⟶ z.1.1 := α
      rcases hx1 : x.1 with a | ⟨_, _⟩
      · obtain rfl : a = v := GraphReroot.orig.inj (hx1.symm.trans hxv)
        rcases hz1 : z.1.1 with b | ⟨_, _⟩
        · let fw_root := origHomRoot (r := r) (Quiver.homOfEq α0 hx1 hz1).down
          have hzb_reach : Nonempty (Quiver.Path (GraphReroot.root r)
              (embedGraphRerootStep path₀ e z.1.1)) := by rw [hz1]; exact ⟨fw_root.toPath⟩
          rw [hprev_pos z hzb_reach]
          let ow : GraphRerootReachable r := ⟨.orig b, ⟨fw_root.toPath⟩⟩
          have how_ne : ow ≠ GraphRerootReachable.root r := fun h ↦ nomatch congrArg Subtype.val h
          rw [show (⟨⟨embedGraphRerootStep path₀ e z.1.1, hzb_reach⟩, fun hr ↦
              embedGraphRerootStep_ne_root path₀ e z.1.1 (congrArg Subtype.val hr)⟩ :
              { w : GraphRerootReachable r // w ≠ GraphRerootReachable.root r }) = ⟨ow, how_ne⟩ from
            Subtype.ext (Subtype.ext (by simp [hz1, embedGraphRerootStep, ow]))]
          exact L.incoming_eq ⟨ow, how_ne⟩ fw_root
        · exact PEmpty.elim (Quiver.homOfEq α0 hx1 hz1)
      · nomatch hx1.symm.trans hxv
    · have hx_reach := (reachable_embed_or_orig_target path₀ e x.2).resolve_right hxv
      rw [hlbl_pos x hx_reach]
      rcases liftHomOrSpecial path₀ e α with α' | ⟨⟨hx_root, hz_v, _⟩⟩
      · have hz_reach : Nonempty (Quiver.Path (GraphReroot.root r)
            (embedGraphRerootStep path₀ e z.1.1)) := ⟨hx_reach.some.cons α'⟩
        rw [hprev_pos z hz_reach]
        exact L.incoming_eq ⟨⟨embedGraphRerootStep path₀ e z.1.1, hz_reach⟩,
          fun hr ↦ embedGraphRerootStep_ne_root path₀ e z.1.1 (congrArg Subtype.val hr)⟩ α'
      · rw [hprev_orig_v z hz_v]
        exact congrArg L.label (Subtype.ext (congrArg (embedGraphRerootStep path₀ e) hx_root))
  · have hr₀_reach : Nonempty (Quiver.Path (GraphReroot.root r)
        (embedGraphRerootStep path₀ e (GraphRerootReachable.root r₀).1)) := p₀.2
    rw [hlbl_pos (GraphRerootReachable.root r₀) hr₀_reach,
      show (⟨embedGraphRerootStep path₀ e (GraphRerootReachable.root r₀).1, hr₀_reach⟩ :
        GraphRerootReachable r) = p₀ from Subtype.ext rfl, ← L.out_add_prev ⟨p₀, hp₀_ne⟩, hp₀_prev]
    let eqvRoot := starRootStepEquiv path₀ e
    refine outTargetMultiset_map_of_starSumPUnit eqvRoot
      lbl₀ L.label (L.label (GraphRerootReachable.root r)) (fun s ↦ ?_)
      (hlbl_orig_v (eqvRoot.symm (.inr .unit)).1 rfl)
    rcases s with ⟨⟨b | ⟨q', hq'⟩, hty⟩, β⟩
    · rcases β with ⟨⟨d, hd⟩⟩
      exact (hlbl_pos (eqvRoot.symm (.inl ⟨⟨.orig b, hty⟩, ULift.up ⟨d, hd⟩⟩)).1 hty).trans
        (congrArg L.label (Subtype.ext rfl))
    · rcases β with ⟨hβ⟩
      exact (hlbl_pos (eqvRoot.symm (.inl ⟨⟨.pref ⟨q', hq'⟩, hty⟩, ULift.up hβ⟩)).1 hty).trans
        (congrArg L.label (Subtype.ext rfl))
end GraphRerootInductiveStep

/-- Backward direction of re-rooting invariance: on a rooted sink-free quiver `(V, R)` with no
incoming arrows at `R`, if `(GraphRerootReachable r, GraphRerootReachable.root r)` admits an actual
labelling for some `r : Quiver.UnfoldingVertex R`, then `(V, R)` admits an actual labelling. -/
theorem hasActualLabelling_of_hasActualLabelling_graphRerootReachable {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Quiver.Star u)] {R : V}
    (hRoot : Quiver.IsRootedGraph V R) (hNS : Quiver.HasNoSinks V)
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R)) (r : Quiver.UnfoldingVertex R)
    (hL : HasActualLabelling (GraphRerootReachable r) (GraphRerootReachable.root r)) :
    HasActualLabelling V R := by
  rcases r with ⟨v, path⟩; induction path with
  | nil =>
    exact (rootedEquiv_hasActualLabelling_iff (graphRerootReachableRootEquiv hRoot hNoIn)).mp hL
  | @cons u₀ w path₀ e ih =>
    obtain ⟨_, _, ⟨L⟩⟩ := hL
    exact ih (hasActualLabelling_of_nonempty
      (actualLabellingGraphRerootReachableStep hNS path₀ e L))
/-- Variant of `hasActualLabelling_of_hasActualLabelling_graphRerootReachable` starting from an
actual labelling on the unpruned `GraphReroot r`. -/
theorem hasActualLabelling_of_hasActualLabelling_graphReroot {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Quiver.Star u)] {R : V}
    (hRoot : Quiver.IsRootedGraph V R) (hNS : Quiver.HasNoSinks V)
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R)) (r : Quiver.UnfoldingVertex R)
    (hL : HasActualLabelling (GraphReroot r) (GraphReroot.root r)) : HasActualLabelling V R :=
  hasActualLabelling_of_hasActualLabelling_graphRerootReachable hRoot hNS hNoIn r
    (hasActualLabelling_graphRerootReachable_of_graphReroot r hL)
/-- Re-rooting invariance of actual labellings: for any rooted sink-free quiver `(V, R)` with no
incoming arrows at `R` and any `r : Quiver.UnfoldingVertex R`, `(V, R)` admits an actual labelling
if and only if `(GraphRerootReachable r, GraphRerootReachable.root r)` admits an actual
labelling. -/
theorem hasActualLabelling_iff_graphRerootReachable {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Quiver.Star u)] {R : V}
    (hRoot : Quiver.IsRootedGraph V R) (hNS : Quiver.HasNoSinks V)
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R)) (r : Quiver.UnfoldingVertex R) :
    HasActualLabelling V R ↔
      HasActualLabelling (GraphRerootReachable r) (GraphRerootReachable.root r) :=
  ⟨hasActualLabelling_graphRerootReachable_of_hasActualLabelling r,
   hasActualLabelling_of_hasActualLabelling_graphRerootReachable hRoot hNS hNoIn r⟩

/-! ### 3. Sink Counterexample and Degree-2 Root Dichotomy -/

/-- Expression for `outTargetMultiset a` along an indexing equivalence `ι ≃ Quiver.Star a`. -/
theorem outTargetMultiset_eq_of_equiv {A : Type*} [Quiver A] {a : A}
    [Finite (Quiver.Star a)] {ι : Type*} [Fintype ι] (eqv : ι ≃ Quiver.Star a) :
    outTargetMultiset a = Finset.univ.val.map fun i ↦ (eqv i).1 := by
  let _ := Fintype.ofFinite (Quiver.Star a)
  have h : (Finset.univ : Finset (Quiver.Star a)) = Finset.univ.map eqv.toEmbedding := by
    ext s
    exact ⟨fun _ ↦ Finset.mem_map.mpr ⟨eqv.symm s, Finset.mem_univ _, eqv.apply_symm_apply s⟩,
      fun _ ↦ Finset.mem_univ s⟩
  rw [outTargetMultiset_eq_univ_map, h, Finset.map_val, Multiset.map_map]; rfl

section SinkCounterexample
private inductive SinkRerootQuiver : Type | v0 | v1 | v2 deriving DecidableEq
private instance instFintypeSinkRerootQuiver : Fintype SinkRerootQuiver :=
  ⟨{.v0, .v1, .v2}, fun x ↦ by cases x <;> simp⟩
private instance instQuiverSinkRerootQuiver : Quiver.{0} SinkRerootQuiver where
  Hom | .v0, .v1 => Bool | .v0, .v2 => Unit | .v1, .v2 => Unit | _, _ => Empty
private noncomputable instance instFintypeSinkRerootHom (a b : SinkRerootQuiver) :
    Fintype (@Quiver.Hom SinkRerootQuiver instQuiverSinkRerootQuiver a b) :=
  match a, b with
  | .v0, .v1 => (inferInstance : Fintype Bool)
  | .v0, .v2 | .v1, .v2 => (inferInstance : Fintype Unit)
  | .v0, .v0 | .v1, .v0 | .v1, .v1 | .v2, .v0 | .v2, .v1 | .v2, .v2 =>
    (inferInstance : Fintype Empty)
private noncomputable def sinkRerootWalk : Quiver.UnfoldingVertex SinkRerootQuiver.v0 :=
  ⟨.v2, Quiver.Path.nil.cons (() : SinkRerootQuiver.v0 ⟶ .v2)⟩
private lemma sinkReroot_star_card_eq {u : SinkRerootQuiver} {ι : Type} [Fintype ι]
    (eqv : Quiver.Star u ≃ ι) : Nat.card (Quiver.Star u) = Fintype.card ι :=
  Nat.card_eq_fintype_card.trans (Fintype.card_congr eqv)
private noncomputable def sinkRerootLayer : GraphReroot sinkRerootWalk → Fin 4
  | .orig .v0 => 0 | .orig .v1 => 2 | .orig .v2 => 3
  | .pref ⟨⟨.v2, _⟩, _⟩ => 0 | .pref ⟨⟨.v0, _⟩, _⟩ => 1 | .pref ⟨⟨.v1, _⟩, _⟩ => 0
private lemma sinkReroot_pref_cases (q : { q : Quiver.UnfoldingVertex SinkRerootQuiver.v0 //
    UnfoldingPrefix q sinkRerootWalk }) :
    q.1 = sinkRerootWalk ∨ q.1 = Quiver.unfoldingRoot SinkRerootQuiver.v0 :=
  ((unfoldingPrefix_cons_iff q.1 (Quiver.unfoldingRoot SinkRerootQuiver.v0)
    (b := SinkRerootQuiver.v2) (() : SinkRerootQuiver.v0 ⟶ .v2)).mp q.2).imp
    id eq_unfoldingRoot_of_prefix_root
/-- Without `Quiver.HasNoSinks V`, actual-labelling equivalence under `GraphRerootReachable`
fails: there exists a 3-vertex rooted quiver `(V, R)` with `∀ x, IsEmpty (x ⟶ R)` and a walk `r`
such that `GraphRerootReachable r` admits an actual labelling while `(V, R)` does not. -/
theorem not_hasActualLabelling_iff_graphRerootReachable_with_sink :
    ∃ (V : Type) (_ : Quiver.{0} V) (_ : Fintype V) (_ : ∀ a b : V, Fintype (a ⟶ b))
      (R : V) (r : Quiver.UnfoldingVertex R),
      Quiver.IsRootedGraph V R ∧ (∀ x : V, IsEmpty (x ⟶ R)) ∧
      HasActualLabelling (GraphRerootReachable r) (GraphRerootReachable.root r) ∧
      ¬ HasActualLabelling V R := by
  have hNoIn : ∀ x : SinkRerootQuiver, IsEmpty (x ⟶ .v0) := fun | .v0 | .v1 | .v2 => ⟨Empty.elim⟩
  have hRoot : Quiver.IsRootedGraph SinkRerootQuiver .v0 := fun
    | .v0 => ⟨.nil⟩ | .v1 => ⟨Quiver.Path.nil.cons true⟩ | .v2 => ⟨Quiver.Path.nil.cons ()⟩
  have hc0 : Nat.card (Quiver.Star SinkRerootQuiver.v0) = 3 := sinkReroot_star_card_eq
    ({ toFun := fun | ⟨.v0, e⟩ => Empty.elim e | ⟨.v1, b⟩ => .inl b | ⟨.v2, ()⟩ => .inr ()
       invFun := fun | .inl b => ⟨.v1, b⟩ | .inr () => ⟨.v2, ()⟩
       left_inv := fun | ⟨.v0, e⟩ => Empty.elim e | ⟨.v1, _⟩ => rfl | ⟨.v2, ()⟩ => rfl
       right_inv := fun | .inl _ => rfl | .inr () => rfl } :
      Quiver.Star SinkRerootQuiver.v0 ≃ Bool ⊕ Unit)
  have hc1 : Nat.card (Quiver.Star SinkRerootQuiver.v1) = 1 := sinkReroot_star_card_eq
    ({ toFun := fun | ⟨.v0, e⟩ | ⟨.v1, e⟩ => Empty.elim e | ⟨.v2, ()⟩ => ()
       invFun := fun () ↦ ⟨.v2, ()⟩
       left_inv := fun | ⟨.v0, e⟩ | ⟨.v1, e⟩ => Empty.elim e | ⟨.v2, ()⟩ => rfl
       right_inv := fun () ↦ rfl } : Quiver.Star SinkRerootQuiver.v1 ≃ Unit)
  have hNotV : ¬ HasActualLabelling SinkRerootQuiver .v0 := by
    rintro ⟨X, _, ⟨L⟩⟩
    have hl01 : L.label .v0 = L.label .v1 :=
      (L.incoming_eq (u := .v0) ⟨.v2, by decide⟩ ()).trans
        (L.incoming_eq (u := .v1) ⟨.v2, by decide⟩ ()).symm
    have h0 := L.card_multiset_root; have h1 := L.card_multiset_nonroot ⟨.v1, by decide⟩
    rw [hc0] at h0; rw [hc1, ← hl01, h0] at h1; omega
  let M : Fin 4 → Multiset (Fin 4) | 0 => {1} | 1 => {2, 2, 0} | 2 => {3, 1} | 3 => {2}
  let prevF : Fin 4 → Fin 4 | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2
  have hLr : HasActualLabelling (GraphRerootReachable sinkRerootWalk)
      (GraphRerootReachable.root sinkRerootWalk) := by
    refine hasActualLabelling_of_nonempty (X := Fin 4)
      ⟨GraphRerootReachable.isEmpty_hom_root sinkRerootWalk, fun z ↦ sinkRerootLayer z.1,
        fun z ↦ prevF (sinkRerootLayer z.1.1), M,
        fun ⟨⟨zx, hz⟩, hne⟩ ↦ ?_, fun {y} ⟨⟨zx, hz⟩, hne⟩ f ↦ ?_, ?_⟩
    · rcases zx with (_ | _ | _) | q
      · exact (orig_ne_root_of_reachable hNoIn hz rfl).elim
      · let zv1 : GraphRerootReachable sinkRerootWalk := ⟨.orig .v1, hz⟩
        let f12 : zv1.1 ⟶ .orig .v2 := ULift.up (() : SinkRerootQuiver.v1 ⟶ .v2)
        let eqv : Unit ≃ Quiver.Star zv1 :=
          ⟨fun () ↦ ⟨⟨.orig .v2, ⟨hz.some.cons f12⟩⟩, f12⟩, fun _ ↦ (), fun () ↦ rfl,
            fun ⟨⟨y, _⟩, α⟩ ↦ by
              rcases y with (_ | _ | _) | _ <;>
                first | exact Empty.elim α.down | exact PEmpty.elim α | (rcases α with ⟨⟨⟩⟩; rfl)⟩
        change (outTargetMultiset zv1).map (fun w : GraphRerootReachable sinkRerootWalk ↦
          sinkRerootLayer w.1) + {1} = {3, 1}
        rw [outTargetMultiset_eq_of_equiv eqv]; rfl
      · let zv2 : GraphRerootReachable sinkRerootWalk := ⟨.orig .v2, hz⟩
        have _ : IsEmpty (Quiver.Star zv2) := ⟨fun ⟨⟨y, _⟩, α⟩ ↦ by
          rcases y with (_ | _ | _) | _ <;> first | exact Empty.elim α.down | exact PEmpty.elim α⟩
        let _ := Fintype.ofFinite (Quiver.Star zv2)
        change (outTargetMultiset zv2).map (fun w : GraphRerootReachable sinkRerootWalk ↦
          sinkRerootLayer w.1) + {2} = {2}
        rw [outTargetMultiset_eq_univ_map, Finset.univ_eq_empty]; rfl
      · rcases sinkReroot_pref_cases q with hqr | hq0
        · exact (hne (Subtype.ext (congrArg GraphReroot.pref (Subtype.ext hqr)))).elim
        · obtain rfl : q = ⟨Quiver.unfoldingRoot SinkRerootQuiver.v0,
            unfoldingPrefix_root sinkRerootWalk⟩ := Subtype.ext hq0
          have hnot_b (b : Bool) : ¬ UnfoldingPrefix
              (⟨.v1, (Quiver.unfoldingRoot SinkRerootQuiver.v0).path.cons b⟩ :
                Quiver.UnfoldingVertex SinkRerootQuiver.v0) sinkRerootWalk := fun hp ↦ by
            rcases (unfoldingPrefix_cons_iff _ (Quiver.unfoldingRoot SinkRerootQuiver.v0)
              (b := SinkRerootQuiver.v2) (() : SinkRerootQuiver.v0 ⟶ .v2)).mp hp with
              heq | hp0
            · nomatch congrArg Quiver.UnfoldingVertex.target heq
            · have hl := unfoldingPrefix_length_le hp0
              have h1 : (⟨.v1, (Quiver.unfoldingRoot SinkRerootQuiver.v0).path.cons b⟩ :
                  Quiver.UnfoldingVertex SinkRerootQuiver.v0).path.length = 1 := rfl
              have h0 : (Quiver.unfoldingRoot SinkRerootQuiver.v0).path.length = 0 := rfl; omega
          let eps : GraphRerootReachable sinkRerootWalk :=
            ⟨.pref ⟨Quiver.unfoldingRoot SinkRerootQuiver.v0,
              unfoldingPrefix_root sinkRerootWalk⟩, hz⟩
          let eqv : Bool ≃ Quiver.Star eps :=
            { toFun := fun b ↦
                let f : eps.1 ⟶ .orig .v1 := ULift.up ⟨b, hnot_b b⟩
                ⟨⟨.orig .v1, ⟨hz.some.cons f⟩⟩, f⟩
              invFun := fun
                | ⟨⟨.orig .v0, _⟩, ⟨⟨e, _⟩⟩⟩ => Empty.elim e | ⟨⟨.orig .v1, _⟩, ⟨⟨b, _⟩⟩⟩ => b
                | ⟨⟨.orig .v2, _⟩, ⟨⟨(), hn⟩⟩⟩ => (hn (unfoldingPrefix_refl sinkRerootWalk)).elim
                | ⟨⟨.pref _, _⟩, ⟨h⟩⟩ => False.elim (unfoldingHom_to_unfoldingRoot_false h)
              left_inv := fun _ ↦ rfl
              right_inv := fun ⟨⟨y, _⟩, α⟩ ↦ by
                rcases y with (_ | _ | _) | ⟨_, _⟩
                · exact Empty.elim α.down.1
                · rcases α with ⟨⟨_, _⟩⟩; rfl
                · exact (α.down.2 (unfoldingPrefix_refl sinkRerootWalk)).elim
                · exact (unfoldingHom_to_unfoldingRoot_false α.down).elim }
          change (outTargetMultiset eps).map (fun w : GraphRerootReachable sinkRerootWalk ↦
            sinkRerootLayer w.1) + {0} = {2, 2, 0}
          rw [outTargetMultiset_eq_of_equiv eqv, Multiset.map_map]
          have hc : Multiset.map ((fun w : GraphRerootReachable sinkRerootWalk ↦
              sinkRerootLayer w.1) ∘ fun b : Bool ↦ (eqv b).1) (Finset.univ : Finset Bool).val =
              Multiset.map (fun _ : Bool ↦ (2 : Fin 4)) (Finset.univ : Finset Bool).val :=
            Multiset.map_congr rfl fun _ _ ↦ rfl
          rw [hc]; decide
    · rcases y with ⟨yx, hy⟩; rcases zx with (_ | _ | _) | q
      · exact (orig_ne_root_of_reachable hNoIn hz rfl).elim
      · rcases yx with (_ | _ | _) | qy
        · exact (orig_ne_root_of_reachable hNoIn hy rfl).elim
        · exact Empty.elim f.down
        · exact Empty.elim f.down
        · rcases sinkReroot_pref_cases qy with hqyr | hqy0
          · obtain rfl : qy = ⟨sinkRerootWalk, unfoldingPrefix_refl _⟩ := Subtype.ext hqyr
            exact Empty.elim f.down.1
          · obtain rfl : qy = ⟨Quiver.unfoldingRoot SinkRerootQuiver.v0,
              unfoldingPrefix_root _⟩ := Subtype.ext hqy0; rfl
      · rcases yx with (_ | _ | _) | qy
        · exact (orig_ne_root_of_reachable hNoIn hy rfl).elim
        · rfl
        · exact Empty.elim f.down
        · rcases sinkReroot_pref_cases qy with hqyr | hqy0
          · obtain rfl : qy = ⟨sinkRerootWalk, unfoldingPrefix_refl _⟩ := Subtype.ext hqyr
            exact Empty.elim f.down.1
          · obtain rfl : qy = ⟨Quiver.unfoldingRoot SinkRerootQuiver.v0,
              unfoldingPrefix_root _⟩ := Subtype.ext hqy0
            exact (f.down.2 (unfoldingPrefix_refl sinkRerootWalk)).elim
      · rcases sinkReroot_pref_cases q with hqr | hq0
        · exact (hne (Subtype.ext (congrArg GraphReroot.pref (Subtype.ext hqr)))).elim
        · obtain rfl : q = ⟨Quiver.unfoldingRoot SinkRerootQuiver.v0,
            unfoldingPrefix_root _⟩ := Subtype.ext hq0
          rcases yx with _ | qy
          · exact PEmpty.elim f
          · rcases sinkReroot_pref_cases qy with hqyr | hqy0
            · obtain rfl : qy = ⟨sinkRerootWalk, unfoldingPrefix_refl _⟩ := Subtype.ext hqyr; rfl
            · obtain rfl : qy = ⟨Quiver.unfoldingRoot SinkRerootQuiver.v0,
                unfoldingPrefix_root _⟩ := Subtype.ext hqy0
              exact (unfoldingHom_to_unfoldingRoot_false f.down).elim
    · let rt := GraphRerootReachable.root sinkRerootWalk
      let backHom : rt.1 ⟶ .pref ⟨Quiver.unfoldingRoot SinkRerootQuiver.v0,
          unfoldingPrefix_root sinkRerootWalk⟩ :=
        ULift.up ⟨(() : SinkRerootQuiver.v0 ⟶ .v2), rfl⟩
      let eqvRoot : Unit ≃ Quiver.Star rt :=
        ⟨fun () ↦ ⟨⟨.pref ⟨Quiver.unfoldingRoot SinkRerootQuiver.v0,
            unfoldingPrefix_root sinkRerootWalk⟩, ⟨backHom.toPath⟩⟩, backHom⟩,
          fun _ ↦ (), fun () ↦ rfl, fun ⟨⟨y, _⟩, α⟩ ↦ by
            rcases y with (_ | _ | _) | ⟨⟨qt, qpath⟩, hq⟩
            · exact Empty.elim α.down.1
            · exact Empty.elim α.down.1
            · exact Empty.elim α.down.1
            · rcases α with ⟨⟨arr, harr⟩⟩
              change Quiver.Path.nil.cons (() : SinkRerootQuiver.v0 ⟶ .v2) =
                qpath.cons arr at harr
              have htu : SinkRerootQuiver.v0 = qt := Quiver.Path.obj_eq_of_cons_eq_cons harr
              subst htu
              have hpeq : Quiver.Path.nil = qpath :=
                eq_of_heq (Quiver.Path.heq_of_cons_eq_cons harr)
              subst hpeq
              have haeq : (() : SinkRerootQuiver.v0 ⟶ .v2) = arr :=
                eq_of_heq (Quiver.Path.hom_heq_of_cons_eq_cons harr)
              subst haeq; rfl⟩
      change (outTargetMultiset rt).map (fun w : GraphRerootReachable sinkRerootWalk ↦
        sinkRerootLayer w.1) = {1}
      rw [outTargetMultiset_eq_of_equiv eqvRoot]; rfl
  exact ⟨SinkRerootQuiver, instQuiverSinkRerootQuiver, instFintypeSinkRerootQuiver,
    instFintypeSinkRerootHom, .v0, sinkRerootWalk, hRoot, hNoIn, hLr, hNotV⟩
end SinkCounterexample

section DegreeTwoRoot
/-- Constant 1-label actual labelling on `(V, R)` when `R` has no incoming arrows, outgoing degree
`2`, and every non-root vertex has outgoing degree `1`. -/
noncomputable def actualLabellingOfRootTwoNonRootOne {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Quiver.Star u)] {R : V} (hNoIn : ∀ u : V, IsEmpty (u ⟶ R))
    (hRootTwo : Nat.card (Quiver.Star R) = 2)
    (hNonRootOne : ∀ v : V, v ≠ R → Nat.card (Quiver.Star v) = 1) : ActualLabelling V R Unit :=
  have hunit (s t : Multiset Unit) (h : s.card = t.card) : s = t := by
    ext ⟨⟩; rw [Multiset.count_eq_card_filter_eq, Multiset.count_eq_card_filter_eq]; simpa using h
  { no_incoming_root := hNoIn, label := fun _ ↦ (), prevLabel := fun _ ↦ ()
    multiset := fun _ ↦ {(), ()}
    out_add_prev := fun ⟨v, hv⟩ ↦ hunit _ _ (by
      rw [Multiset.card_add, Multiset.card_map, card_outTargetMultiset, hNonRootOne v hv]; rfl)
    incoming_eq := fun _ _ ↦ rfl
    root_multiset := hunit _ _ (by
      rw [Multiset.card_map, card_outTargetMultiset, hRootTwo]; rfl) }
/-- Degree-2 root dichotomy: if `(V, R)` is rooted and sink-free with `∀ u, IsEmpty (u ⟶ R)` and
`Nat.card (Quiver.Star R) = 2`, then either every non-root vertex has out-degree `1` and `(V, R)`
admits an actual labelling, or there exists a positive-length walk `r` such that
`GraphRerootReachable r` is sink-free, its root has out-degree `> 2`, and `HasActualLabelling V R`
is equivalent to `HasActualLabelling (GraphRerootReachable r) (GraphRerootReachable.root r)`. -/
theorem hasActualLabelling_or_exists_graphRerootReachable_two_lt_card_star
    {V : Type u} [Quiver.{v} V] [∀ u : V, Finite (Quiver.Star u)] {R : V}
    (hRoot : Quiver.IsRootedGraph V R) (hNS : Quiver.HasNoSinks V)
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R)) (hRootTwo : Nat.card (Quiver.Star R) = 2) :
    ((∀ v : V, v ≠ R → Nat.card (Quiver.Star v) = 1) ∧ HasActualLabelling V R) ∨
      ∃ r : Quiver.UnfoldingVertex R,
        0 < r.path.length ∧ 2 < Nat.card (Quiver.Star (GraphRerootReachable.root r)) ∧
        Quiver.HasNoSinks (GraphRerootReachable r) ∧
        (HasActualLabelling V R ↔
          HasActualLabelling (GraphRerootReachable r) (GraphRerootReachable.root r)) := by
  by_cases hall : ∀ v : V, v ≠ R → Nat.card (Quiver.Star v) = 1
  · exact .inl ⟨hall, hasActualLabelling_of_nonempty
      (actualLabellingOfRootTwoNonRootOne hNoIn hRootTwo hall)⟩
  · push Not at hall; obtain ⟨v, hvR, hvne1⟩ := hall
    have hv_pos : 0 < Nat.card (Quiver.Star v) := by
      let _ := Fintype.ofFinite (Quiver.Star v)
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_pos_iff.mpr ((Quiver.hasNoSinks_iff_nonempty_star V).mp hNS v)
    obtain ⟨π⟩ := hRoot v
    have hπ_pos : 0 < π.length := by cases π with | nil => exact (hvR rfl).elim | cons _ _ => simp
    let r : Quiver.UnfoldingVertex R := ⟨v, π⟩
    refine .inr ⟨r, hπ_pos, ?_,
      GraphRerootReachable.hasNoSinks r (hasNoSinks_graphReroot r hNS (.inr (by omega))),
      hasActualLabelling_iff_graphRerootReachable hRoot hNS hNoIn r⟩
    rw [card_star_graphRerootReachable_root_of_length_pos hπ_pos]
    change 2 < Nat.card (Quiver.Star v) + 1; omega
/-- `Fintype.card` form of `hasActualLabelling_or_exists_graphRerootReachable_two_lt_card_star`. -/
theorem hasActualLabelling_or_exists_graphRerootReachable_two_lt_fintype_card_star
    {V : Type u} [Quiver.{v} V] [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] {R : V}
    (hRoot : Quiver.IsRootedGraph V R) (hNS : Quiver.HasNoSinks V)
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R)) (hRootTwo : Fintype.card (Quiver.Star R) = 2) :
    ((∀ v : V, v ≠ R → Fintype.card (Quiver.Star v) = 1) ∧ HasActualLabelling V R) ∨
      ∃ r : Quiver.UnfoldingVertex R,
        0 < r.path.length ∧ 2 < Fintype.card (Quiver.Star (GraphRerootReachable.root r)) ∧
        Quiver.HasNoSinks (GraphRerootReachable r) ∧
        (HasActualLabelling V R ↔
          HasActualLabelling (GraphRerootReachable r) (GraphRerootReachable.root r)) := by
  rcases hasActualLabelling_or_exists_graphRerootReachable_two_lt_card_star
      hRoot hNS hNoIn (Nat.card_eq_fintype_card.trans hRootTwo) with
    ⟨hall, hL⟩ | ⟨r, hlen, hcard, hNSr, hiff⟩
  · exact .inl ⟨fun v hv ↦ Nat.card_eq_fintype_card.symm.trans (hall v hv), hL⟩
  · refine .inr ⟨r, hlen, ?_, hNSr, hiff⟩; rwa [← Nat.card_eq_fintype_card]
end DegreeTwoRoot

end Papers.arxiv_2507_07503
