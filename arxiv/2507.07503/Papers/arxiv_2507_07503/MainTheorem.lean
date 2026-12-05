module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Gorazd, "Cocompact unfolding trees",
   arXiv:2507.07503, https://arxiv.org/abs/2507.07503. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07503.FocalCycles
public import Papers.arxiv_2507_07503.LabellingRefinement
public import Papers.arxiv_2507_07503.StronglyConnected

import Mathlib.Data.Fintype.Option

/-!
# Main Cocompactness Characterization and Section 3C Counterexamples

This module completes Section 3C (`main.tex` lines 1292–1395) of Roman Gorazd's
*Cocompact unfolding trees* (`arXiv:2507.07503`) under standard Lean axioms:

1. **Custom Theorem 1.2 (`hasActualLabelling_of_two_lt_card_star`)**: every finite sink-free rooted
   quiver `(V, R)` with `t⁻¹(R) = ∅`, `2 < Nat.card (Quiver.Star R)`, and cocompact unfolding
   tree admits an actual labelling, combining the strongly connected theorem (`StronglyConnected`)
   and the focal unfolding cycle theorem (`FocalCycles`).
2. **Custom Theorem 1.3 (`hasActualLabelling_of_isEmpty_incoming_root_of_isCocompact`)**: removes
   the `2 < Nat.card (Quiver.Star R)` hypothesis via the degree-2 root dichotomy and re-rooting
   invariance (`RerootInvariance`).
3. **Root incoming-emptiness and Main Theorem (`isEmpty_hom_root_of_isCocompact`,
   `isCocompactRootedTree_unfolding_iff_hasActualLabelling`,
   `isCocompact_unfoldingUnderlyingGraph_iff_hasActualLabelling`)**: proves that cocompactness of
   the unfolding tree of a finite sink-free rooted quiver `(V, R)` forces `t⁻¹(R) = ∅` (via the
   root-expansion graph `RootExpansion V R`) and is equivalent to existence of an actual labelling.
4. **Section 3C TikZ sink example (`main.tex` lines 1374–1395)**: formalizes the exact 4-vertex
   TikZ quiver (`TikzSinkOriginal`, proving it fails actual labelling *and* cocompactness since its
   root has unique undirected degree `3`), together with the repaired variant adding one arrow
   `S ⟶ z` (`TikzSinkRepaired`, which is rooted, has `t⁻¹(S) = ∅`, admits no actual labelling,
   and has a cocompact unfolding tree via an explicit 4-label actual labelling).

## Formalization notes
1. `main.tex` lines 1293 and 1348 write "without edges" where "without sinks" is intended (cf.
   lines 1118 and 1370).
2. In the TikZ sink diagram at `main.tex` lines 1376–1393, vertex `S` only has `3` arrows to `y`
   and no arrow to `z`, giving `unfoldingRoot S` unique undirected degree `3` (vs. `1, 4, 5` at all
   non-root vertices), so its unfolding tree is not cocompact (`tikzSinkOriginal_properties`).
   Adding a single arrow `S ⟶ z` (`TikzSinkRepaired`) realizes the intended sink counterexample
   (`tikzSinkRepaired_properties`).
-/

public section

namespace Papers.arxiv_2507_07503

universe u v

/-! ### 1. Custom Theorems 1.2 and 1.3 -/

section CustomTheorems

variable {V : Type u} [Quiver.{v} V]

private lemma isCocompactRootedTree_complRoot_quot {R : V}
    (rel : Quiver.NonEdgeCollapsingRel V)
    (hcoc : IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R)) :
    IsCocompactRootedTree (Quiver.UnfoldingVertex (Quiver.NecQuotient.mk rel R))
      (isDirectedTree_unfoldingVertex (Quiver.NecQuotient.mk rel R)) := by
  rw [isCocompactRootedTree_iff_isCocompact_underlyingGraph] at hcoc ⊢
  exact (Quiver.unfoldingEquivOfNecQuotient rel R).toEquiv.underlyingGraphIso.isCocompact_iff.mp
    hcoc

/-- **Custom Theorem 1.2** (`main.tex` lines 1292–1299): if `(V, R)` is a finite sink-free rooted
quiver with no incoming arrows at `R`, outgoing root degree `2 < Nat.card (Quiver.Star R)`, and a
cocompact unfolding tree, then `(V, R)` admits an actual labelling. -/
theorem hasActualLabelling_of_two_lt_card_star
    [Finite V] [∀ a b : V, Finite (a ⟶ b)] {R : V}
    (hRoot : Quiver.IsRootedGraph V R) (hNS : Quiver.HasNoSinks V)
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R))
    (hcardR : 2 < Nat.card (Quiver.Star R))
    (hcoc : IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R)) :
    HasActualLabelling V R := by
  by_cases hFocal : ∃ (N : ℕ) (hN : 1 ≤ N) (k : Fin N → ℕ), (∀ i, 1 ≤ k i) ∧
      Nonempty (Quiver.RootedEquiv (Quiver.UnfoldingVertex R) (Quiver.unfoldingRoot R)
        (Quiver.UnfoldingVertex (Quiver.FocalCycleQuiver.root (hN := hN) (k := k)))
        (Quiver.unfoldingRoot _))
  · exact hasActualLabelling_of_unfolding_equiv_focalCycle_of_isRootedGraph hRoot hFocal
  · obtain ⟨rel, hmk_root, hNoInQ, ⟨eStarR⟩, hNR_raw⟩ :=
      Quiver.exists_rootPreserving_nonRedundant_necQuotient R hNoIn
    let RQ := Quiver.NecQuotient.mk rel R
    have hRootQ : Quiver.IsRootedGraph (Quiver.NecQuotient rel) RQ :=
      Quiver.NecQuotient.isRootedGraph rel hRoot
    have hNSQ : Quiver.HasNoSinks (Quiver.NecQuotient rel) :=
      Quiver.NecQuotient.hasNoSinks rel hNS
    have hNRQ :
        Quiver.IsNonRedundant (Quiver.ComplSubquiver ({RQ} : Set (Quiver.NecQuotient rel))) := by
      rw [Quiver.isNonRedundant_iff_unfolding_injective]
      intro a b ⟨e⟩
      let ea := Quiver.unfoldingEquivOfStarBij _ (complRoot_incl_star_bijective hNoInQ) a
      let eb := Quiver.unfoldingEquivOfStarBij _ (complRoot_incl_star_bijective hNoInQ) b
      exact Subtype.ext (hNR_raw a.1 b.1 (Set.mem_singleton_iff.not.mp a.2)
        (Set.mem_singleton_iff.not.mp b.2) ⟨(ea.symm.trans e).trans eb⟩)
    have hcocQ := isCocompactRootedTree_complRoot_quot rel hcoc
    have hNotFocalQ : ∀ (N : ℕ) (hN : 1 ≤ N) (k : Fin N → ℕ), (∀ i, 1 ≤ k i) →
        IsEmpty (Quiver.RootedEquiv (Quiver.UnfoldingVertex RQ) (Quiver.unfoldingRoot RQ)
          (Quiver.UnfoldingVertex (Quiver.FocalCycleQuiver.root (hN := hN) (k := k)))
          (Quiver.unfoldingRoot _)) := fun N hN k hk ↦
      ⟨fun e ↦ hFocal ⟨N, hN, k, hk, ⟨(Quiver.unfoldingEquivOfNecQuotient rel R).trans e⟩⟩⟩
    have hscQ := isStronglyConnected_complRoot_of_not_focalCycle
      hRootQ hNSQ hNoInQ hNRQ hcocQ hNotFocalQ
    exact hasActualLabelling_of_necQuotient hRoot rel
      (hasActualLabelling_of_stronglyConnected_complRoot
        hRootQ hNSQ hNoInQ hscQ hNRQ (by rwa [Nat.card_congr eStarR]) hcocQ)

private lemma isCocompactRootedTree_graphRerootReachable {R : V}
    (hcoc : IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R))
    (r : Quiver.UnfoldingVertex R) :
    IsCocompactRootedTree (Quiver.UnfoldingVertex (GraphRerootReachable.root r))
      (isDirectedTree_unfoldingVertex (GraphRerootReachable.root r)) := by
  rw [isCocompactRootedTree_iff_isCocompact_underlyingGraph] at hcoc ⊢
  have hre : (TauCeti.Quiver.underlyingGraph (TreeReroot (Quiver.UnfoldingVertex R)
      (isDirectedTree_unfoldingVertex R) r)).IsCocompact := by
    rwa [underlyingGraph_treeReroot]
  exact (treeReroot_unfolding_equiv_graphRerootReachable
    r).toEquiv.underlyingGraphIso.isCocompact_iff.mp hre

/-- **Custom Theorem 1.3** (`main.tex` lines 1347–1353): if `(V, R)` is a finite sink-free rooted
quiver with no incoming arrows at `R` and a cocompact unfolding tree, then `(V, R)` admits an
actual labelling. -/
theorem hasActualLabelling_of_isEmpty_incoming_root_of_isCocompact
    [Finite V] [∀ a b : V, Finite (a ⟶ b)] {R : V}
    (hRoot : Quiver.IsRootedGraph V R) (hNS : Quiver.HasNoSinks V)
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R))
    (hcoc : IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R)) :
    HasActualLabelling V R := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : ∀ a b : V, Fintype (a ⟶ b) := fun a b ↦ Fintype.ofFinite (a ⟶ b)
  have hge2 : 2 ≤ Nat.card (Quiver.Star R) := by
    rw [Nat.card_eq_fintype_card]; exact two_le_card_star_root_of_isCocompact hNS hcoc
  rcases eq_or_lt_of_le hge2 with h2 | hgt2
  · rcases hasActualLabelling_or_exists_graphRerootReachable_two_lt_card_star
        hRoot hNS hNoIn h2.symm with
      ⟨_, hL⟩ | ⟨r, _, hcard_r, hNS_r, hiff⟩
    · exact hL
    · exact hiff.mpr (hasActualLabelling_of_two_lt_card_star
        (GraphRerootReachable.isRootedGraph r) hNS_r (GraphRerootReachable.isEmpty_hom_root r)
        hcard_r (isCocompactRootedTree_graphRerootReachable hcoc r))
  · exact hasActualLabelling_of_two_lt_card_star hRoot hNS hNoIn hgt2 hcoc

end CustomTheorems

/-! ### 2. Root Expansion, Root Incoming-Emptiness, and Main Theorem -/

section RootExpansionAndMain

/-- Root-expansion quiver `RootExpansion V R` (`\bar{G}` in `main.tex` lines 1363–1365),
adjoining a fresh root `.root` with no incoming arrows and outgoing arrows copied from `R`. -/
inductive RootExpansion (V : Type u) (_R : V) : Type u
  /-- Fresh root vertex with no incoming arrows. -/
  | root : RootExpansion V _R
  /-- Copy of an original vertex in `V`. -/
  | orig : V → RootExpansion V _R
  deriving DecidableEq

namespace RootExpansion

/-- Equivalence between `RootExpansion V R` and `Option V`. -/
@[expose] def equivOption (V : Type u) (R : V) : RootExpansion V R ≃ Option V where
  toFun | .root => none | .orig v => some v
  invFun | none => .root | some v => .orig v
  left_inv | .root | .orig _ => rfl
  right_inv | none | some _ => rfl

/-- Quiver structure on `RootExpansion V R`: `.root` mimics the outgoing star of `R` into
`.orig w` and receives no incoming arrows. -/
instance instQuiver {V : Type u} {R : V} [Quiver.{v} V] :
    Quiver.{v} (RootExpansion V R) where
  Hom
    | .root, .orig w => R ⟶ w
    | .orig u, .orig w => u ⟶ w
    | _, .root => PEmpty.{v + 1}

/-- Finiteness of `RootExpansion V R` inherited from `V`. -/
instance instFinite {V : Type u} {R : V} [Finite V] : Finite (RootExpansion V R) :=
  Finite.of_equiv (Option V) (equivOption V R).symm

/-- Finiteness of hom-types of `RootExpansion V R`. -/
instance instFiniteHom {V : Type u} {R : V} [Quiver.{v} V] [∀ a b : V, Finite (a ⟶ b)]
    (a b : RootExpansion V R) : Finite (a ⟶ b) := by
  rcases a with _ | u <;> rcases b with _ | w
  · exact Finite.of_fintype PEmpty.{v + 1}
  · exact ‹∀ x y : V, Finite (x ⟶ y)› R w
  · exact Finite.of_fintype PEmpty.{v + 1}
  · exact ‹∀ x y : V, Finite (x ⟶ y)› u w

/-- The fresh root `.root` has no incoming arrows in `RootExpansion V R`. -/
theorem isEmpty_hom_root {V : Type u} {R : V} [Quiver.{v} V] (x : RootExpansion V R) :
    IsEmpty (x ⟶ (RootExpansion.root : RootExpansion V R)) :=
  ⟨fun e ↦ by cases x <;> exact PEmpty.elim e⟩

/-- Canonical prefunctor `RootExpansion V R ⥤q V` identifying `.root` with `R` and `.orig u` with
`u`. -/
@[expose] def proj {V : Type u} [Quiver.{v} V] (R : V) : RootExpansion V R ⥤q V where
  obj
    | .root => R
    | .orig u => u
  map {a b} e := match a, b, e with
    | .root, .orig _, e => e
    | .orig _, .orig _, e => e
    | .root, .root, e => PEmpty.elim e
    | .orig _, .root, e => PEmpty.elim e

/-- The prefunctor `RootExpansion.proj` induces a bijection on outgoing stars at every vertex. -/
theorem proj_star_bijective {V : Type u} [Quiver.{v} V] (R : V)
    (x : RootExpansion V R) : Function.Bijective ((proj R).star x) := by
  cases x with
  | root =>
    refine ⟨fun ⟨a, ea⟩ ⟨b, eb⟩ h ↦ ?_, fun ⟨w, e⟩ ↦ ⟨⟨.orig w, e⟩, rfl⟩⟩
    rcases a with _ | ua <;> rcases b with _ | ub
    · exact PEmpty.elim ea
    · exact PEmpty.elim ea
    · exact PEmpty.elim eb
    · dsimp only [Prefunctor.star, proj] at h
      obtain ⟨rfl, he⟩ := Sigma.mk.inj h
      obtain rfl := eq_of_heq he; rfl
  | orig u =>
    refine ⟨fun ⟨a, ea⟩ ⟨b, eb⟩ h ↦ ?_, fun ⟨w, e⟩ ↦ ⟨⟨.orig w, e⟩, rfl⟩⟩
    rcases a with _ | ua <;> rcases b with _ | ub
    · exact PEmpty.elim ea
    · exact PEmpty.elim ea
    · exact PEmpty.elim eb
    · dsimp only [Prefunctor.star, proj] at h
      obtain ⟨rfl, he⟩ := Sigma.mk.inj h
      obtain rfl := eq_of_heq he; rfl

private def pathFromRootOfNonempty {V : Type u} {R : V} [Quiver.{v} V] {w : V} :
    ∀ p : Quiver.Path R w, 0 < p.length →
      Quiver.Path (RootExpansion.root : RootExpansion V R) (.orig w)
  | .nil, h => (Nat.lt_irrefl 0 h).elim
  | .cons .nil e, _ =>
    Quiver.Path.nil.cons (e : (RootExpansion.root : RootExpansion V R) ⟶ .orig _)
  | .cons (.cons q₀ f₀) e, _ =>
    (pathFromRootOfNonempty (.cons q₀ f₀) (by simp)).cons
      (e : (.orig _ : RootExpansion V R) ⟶ .orig _)

/-- If `(V, R)` is rooted and `R` has at least one incoming arrow `u ⟶ R`, then
`(RootExpansion V R, .root)` is a rooted quiver. -/
theorem isRootedGraph {V : Type u} {R : V} [Quiver.{v} V] (hRoot : Quiver.IsRootedGraph V R)
    {u : V} (euR : u ⟶ R) : Quiver.IsRootedGraph (RootExpansion V R) .root
  | .root => ⟨.nil⟩
  | .orig w => by
    by_cases hw : w = R
    · have hloop : Nonempty (Quiver.Path (RootExpansion.root : RootExpansion V R) (.orig R)) := by
        cases (hRoot u).some with
        | nil =>
          exact ⟨Quiver.Path.nil.cons (euR : (RootExpansion.root : RootExpansion V R) ⟶ .orig R)⟩
        | cons q f =>
          have hpath_u := pathFromRootOfNonempty (q.cons f) (by simp)
          exact ⟨hpath_u.cons (euR : (.orig u : RootExpansion V R) ⟶ .orig R)⟩
      exact hw ▸ hloop
    · obtain ⟨p⟩ := hRoot w
      have hpos : 0 < p.length := by
        cases p with
        | nil => exact (hw rfl).elim
        | cons _ _ => simp
      exact ⟨pathFromRootOfNonempty p hpos⟩

/-- If `V` has no sinks, then `RootExpansion V R` has no sinks. -/
theorem hasNoSinks {V : Type u} {R : V} [Quiver.{v} V] (hNS : Quiver.HasNoSinks V) :
    Quiver.HasNoSinks (RootExpansion V R) :=
  (Quiver.hasNoSinks_iff_nonempty_star (RootExpansion V R)).mpr fun
    | .root => let ⟨⟨w, e⟩⟩ := (Quiver.hasNoSinks_iff_nonempty_star V).mp hNS R; ⟨⟨.orig w, e⟩⟩
    | .orig u => let ⟨⟨w, e⟩⟩ := (Quiver.hasNoSinks_iff_nonempty_star V).mp hNS u; ⟨⟨.orig w, e⟩⟩

end RootExpansion

/-- **Root incoming-emptiness lemma** (`main.tex` lines 1358–1368, generalizing `|o⁻¹(R)| > 1`
automatically from cocompactness): if `(V, R)` is a finite sink-free rooted quiver with a cocompact
unfolding tree, then `R` has no incoming arrows (`t⁻¹(R) = ∅`). -/
theorem isEmpty_hom_root_of_isCocompact {V : Type u} [Quiver.{v} V]
    [Finite V] [∀ a b : V, Finite (a ⟶ b)] {R : V}
    (hRoot : Quiver.IsRootedGraph V R) (hNS : Quiver.HasNoSinks V)
    (hcoc : IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R)) :
    ∀ u : V, IsEmpty (u ⟶ R) := by
  intro u; refine ⟨fun euR ↦ ?_⟩
  have hcoc_exp : IsCocompactRootedTree
      (Quiver.UnfoldingVertex (RootExpansion.root : RootExpansion V R))
      (isDirectedTree_unfoldingVertex (RootExpansion.root : RootExpansion V R)) := by
    rw [isCocompactRootedTree_iff_isCocompact_underlyingGraph] at hcoc ⊢
    exact (Quiver.unfoldingEquivOfStarBij (RootExpansion.proj R)
      (RootExpansion.proj_star_bijective R) .root).toEquiv.underlyingGraphIso
      |>.isCocompact_iff.mpr hcoc
  obtain ⟨X, _, ⟨L⟩⟩ := hasActualLabelling_of_isEmpty_incoming_root_of_isCocompact
    (RootExpansion.isRootedGraph hRoot euR) (RootExpansion.hasNoSinks hNS)
    RootExpansion.isEmpty_hom_root hcoc_exp
  obtain ⟨⟨w, ew⟩⟩ := (Quiver.hasNoSinks_iff_nonempty_star V).mp hNS R
  have hw_ne : (RootExpansion.orig w : RootExpansion V R) ≠ .root := fun h ↦ nomatch h
  have hl_eq : L.label (.orig R : RootExpansion V R) = L.label .root :=
    (L.incoming_eq ⟨.orig w, hw_ne⟩
      (ew : (RootExpansion.orig R : RootExpansion V R) ⟶ .orig w)).trans
      (L.incoming_eq ⟨.orig w, hw_ne⟩
        (ew : (RootExpansion.root : RootExpansion V R) ⟶ .orig w)).symm
  have hcard_R := L.card_multiset_root
  have hcard_someR := L.card_multiset_nonroot
    ⟨(RootExpansion.orig R : RootExpansion V R), fun h ↦ nomatch h⟩
  have hstar_none : Nat.card (Quiver.Star (RootExpansion.root : RootExpansion V R)) =
      Nat.card (Quiver.Star R) :=
    Nat.card_congr (Equiv.ofBijective ((RootExpansion.proj R).star .root)
      (RootExpansion.proj_star_bijective R .root))
  have hstar_some : Nat.card (Quiver.Star (.orig R : RootExpansion V R)) =
      Nat.card (Quiver.Star R) :=
    Nat.card_congr (Equiv.ofBijective ((RootExpansion.proj R).star (.orig R))
      (RootExpansion.proj_star_bijective R (.orig R)))
  rw [hstar_none] at hcard_R
  rw [hstar_some, hl_eq, hcard_R] at hcard_someR
  omega

/-- **Main Theorem** (`main.tex` lines 1370–1372): for any finite sink-free rooted quiver `(V, R)`,
its unfolding tree `Quiver.UnfoldingVertex R` is cocompact if and only if `(V, R)` admits an
actual labelling. -/
theorem isCocompactRootedTree_unfolding_iff_hasActualLabelling {V : Type u} [Quiver.{v} V]
    [Finite V] [∀ a b : V, Finite (a ⟶ b)] {R : V}
    (hRoot : Quiver.IsRootedGraph V R) (hNS : Quiver.HasNoSinks V) :
    IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R) ↔
      HasActualLabelling V R :=
  ⟨fun hcoc ↦ hasActualLabelling_of_isEmpty_incoming_root_of_isCocompact hRoot hNS
      (isEmpty_hom_root_of_isCocompact hRoot hNS hcoc) hcoc,
   isCocompactRootedTree_unfolding_of_hasActualLabelling⟩

/-- **Main Theorem (undirected simple-graph form)**: for any finite sink-free rooted quiver
`(V, R)`, `Quiver.unfoldingUnderlyingGraph R` is cocompact (`SimpleGraph.IsCocompact`) if and
only if `(V, R)` admits an actual labelling. -/
theorem isCocompact_unfoldingUnderlyingGraph_iff_hasActualLabelling {V : Type u} [Quiver.{v} V]
    [Finite V] [∀ a b : V, Finite (a ⟶ b)] {R : V}
    (hRoot : Quiver.IsRootedGraph V R) (hNS : Quiver.HasNoSinks V) :
    (Quiver.unfoldingUnderlyingGraph R).IsCocompact ↔ HasActualLabelling V R := by
  rw [Quiver.unfoldingUnderlyingGraph_def,
    ← isCocompactRootedTree_iff_isCocompact_underlyingGraph (isDirectedTree_unfoldingVertex R)]
  exact isCocompactRootedTree_unfolding_iff_hasActualLabelling hRoot hNS

end RootExpansionAndMain

/-! ### 3. Section 3C TikZ Sink Counterexample and Repaired Witness -/

section TikzSinkCounterexample

private def unfoldingPathOfPath {V : Type u} [Quiver.{v} V] {R : V} :
    ∀ {v : V} (p : Quiver.Path R v), Quiver.Path (Quiver.unfoldingRoot R) ⟨v, p⟩
  | _, .nil => .nil
  | _, .cons q e => (unfoldingPathOfPath q).cons (ULift.up ⟨e, rfl⟩)

private lemma length_unfoldingPathOfPath {V : Type u} [Quiver.{v} V] {R : V}
    {v : V} (p : Quiver.Path R v) : (unfoldingPathOfPath p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [unfoldingPathOfPath, ih]

private lemma length_eq_of_aut_fix_root {V : Type u} [Quiver.{v} V] {R : V}
    (g : Quiver.unfoldingUnderlyingGraph R ≃g Quiver.unfoldingUnderlyingGraph R)
    (hg : g (Quiver.unfoldingRoot R) = Quiver.unfoldingRoot R)
    (p : Quiver.UnfoldingVertex R) : (g p).path.length = p.path.length := by
  have hTU := isDirectedTree_unfoldingVertex R
  let g' := ((simpleGraphIsoOfEq (Quiver.unfoldingUnderlyingGraph_def R).symm).trans g).trans
    (simpleGraphIsoOfEq (Quiver.unfoldingUnderlyingGraph_def R))
  let e := directedTreeEquivOfUnderlyingGraphIso hTU hTU g' hg
  have hgp_eq : e.toEquiv.toPrefunctor.obj p = g p := rfl
  have hroot_eq : e.toEquiv.toPrefunctor.obj (Quiver.unfoldingRoot R) =
      Quiver.unfoldingRoot R := hg
  have hlen_cast : ∀ {a b a' b' : Quiver.UnfoldingVertex R} (ha : a = a') (hb : b = b')
      (q : Quiver.Path a b), (Quiver.Path.cast ha hb q).length = q.length := by
    intro a b a' b' ha hb q; subst ha hb; rfl
  have hmap : Quiver.Path.cast hroot_eq hgp_eq
      (e.toEquiv.toPrefunctor.mapPath (unfoldingPathOfPath p.path)) =
      unfoldingPathOfPath (g p).path :=
    (hTU.subsingleton_path (Quiver.unfoldingRoot R) (g p)).allEq _ _
  have hlen := congrArg Quiver.Path.length hmap
  rw [hlen_cast hroot_eq hgp_eq, Prefunctor.length_mapPath,
    length_unfoldingPathOfPath, length_unfoldingPathOfPath] at hlen
  exact hlen.symm

/-- Quiver matching the literal 4-vertex TikZ diagram at `main.tex` lines 1376–1393:
`S →³ y`, `x →² y`, `x → z`, `y →³ x`, `y → z`. -/
inductive TikzSinkOriginal : Type
  /-- Root vertex `S` (`3` arrows to `y`). -/
  | S : TikzSinkOriginal
  /-- Vertex `x` (`2` arrows to `y`, `1` to `z`). -/
  | x : TikzSinkOriginal
  /-- Vertex `y` (`3` arrows to `x`, `1` to `z`). -/
  | y : TikzSinkOriginal
  /-- Sink vertex `z` (`0` outgoing arrows). -/
  | z : TikzSinkOriginal
  deriving DecidableEq

/-- `Fintype` instance on `TikzSinkOriginal`. -/
instance instFintypeTikzSinkOriginal : Fintype TikzSinkOriginal :=
  ⟨{.S, .x, .y, .z}, fun v ↦ by cases v <;> simp⟩

/-- Quiver instance on `TikzSinkOriginal`. -/
instance instQuiverTikzSinkOriginal : Quiver.{0} TikzSinkOriginal where
  Hom
    | .S, .y => Fin 3
    | .x, .y => Fin 2
    | .x, .z => Unit
    | .y, .x => Fin 3
    | .y, .z => Unit
    | _, _ => Empty

/-- `Fintype` instance on hom-types of `TikzSinkOriginal`. -/
instance instFintypeHomTikzSinkOriginal (a b : TikzSinkOriginal) :
    Fintype (@Quiver.Hom TikzSinkOriginal instQuiverTikzSinkOriginal a b) :=
  match a, b with
  | .S, .y | .y, .x => (inferInstance : Fintype (Fin 3))
  | .x, .y => (inferInstance : Fintype (Fin 2))
  | .x, .z | .y, .z => (inferInstance : Fintype Unit)
  | .S, .S | .S, .x | .S, .z | .x, .S | .x, .x
  | .y, .S | .y, .y | .z, _ => (inferInstance : Fintype Empty)

private lemma tikzOriginal_star_S :
    Fintype.card (Quiver.Star (TikzSinkOriginal.S)) = 3 := by
  let e : Quiver.Star (TikzSinkOriginal.S) ≃ Fin 3 :=
    ⟨fun | ⟨.y, i⟩ => i | ⟨.S, e⟩ | ⟨.x, e⟩ | ⟨.z, e⟩ => Empty.elim e,
     fun i ↦ ⟨.y, i⟩,
     fun | ⟨.y, _⟩ => rfl | ⟨.S, e⟩ | ⟨.x, e⟩ | ⟨.z, e⟩ => Empty.elim e, fun _ ↦ rfl⟩
  exact Fintype.card_congr e

private lemma tikzOriginal_star_x :
    Fintype.card (Quiver.Star (TikzSinkOriginal.x)) = 3 := by
  let e : Quiver.Star (TikzSinkOriginal.x) ≃ Fin 2 ⊕ Unit :=
    ⟨fun | ⟨.y, i⟩ => .inl i | ⟨.z, ()⟩ => .inr () | ⟨.S, e⟩ | ⟨.x, e⟩ => Empty.elim e,
     fun | .inl i => ⟨.y, i⟩ | .inr () => ⟨.z, ()⟩,
     fun | ⟨.y, _⟩ => rfl | ⟨.z, ()⟩ => rfl | ⟨.S, e⟩ | ⟨.x, e⟩ => Empty.elim e,
     fun | .inl _ | .inr () => rfl⟩
  exact (Fintype.card_congr e).trans (by decide)

private lemma tikzOriginal_star_y :
    Fintype.card (Quiver.Star (TikzSinkOriginal.y)) = 4 := by
  let e : Quiver.Star (TikzSinkOriginal.y) ≃ Fin 3 ⊕ Unit :=
    ⟨fun | ⟨.x, i⟩ => .inl i | ⟨.z, ()⟩ => .inr () | ⟨.S, e⟩ | ⟨.y, e⟩ => Empty.elim e,
     fun | .inl i => ⟨.x, i⟩ | .inr () => ⟨.z, ()⟩,
     fun | ⟨.x, _⟩ => rfl | ⟨.z, ()⟩ => rfl | ⟨.S, e⟩ | ⟨.y, e⟩ => Empty.elim e,
     fun | .inl _ | .inr () => rfl⟩
  exact (Fintype.card_congr e).trans (by decide)

private lemma tikzOriginal_star_z :
    Fintype.card (Quiver.Star (TikzSinkOriginal.z)) = 0 := by
  have _ : IsEmpty (Quiver.Star (TikzSinkOriginal.z)) :=
    ⟨fun ⟨v, e⟩ ↦ by cases v <;> exact Empty.elim e⟩
  exact Fintype.card_eq_zero

private def tikzOriginalPair : ℕ →
    Quiver.Path TikzSinkOriginal.S .y × Quiver.Path TikzSinkOriginal.S .x
  | 0 =>
    let py := Quiver.Path.nil.cons ((0 : Fin 3) : TikzSinkOriginal.S ⟶ .y)
    (py, py.cons ((0 : Fin 3) : TikzSinkOriginal.y ⟶ .x))
  | n + 1 =>
    let px := (tikzOriginalPair n).2
    let py' := px.cons ((0 : Fin 2) : TikzSinkOriginal.x ⟶ .y)
    (py', py'.cons ((0 : Fin 3) : TikzSinkOriginal.y ⟶ .x))

private lemma length_tikzOriginalPair (n : ℕ) : (tikzOriginalPair n).1.length = 2 * n + 1 ∧
    (tikzOriginalPair n).2.length = 2 * n + 2 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => simp only [tikzOriginalPair, Quiver.Path.length_cons]; omega

/-- The literal TikZ graph at `main.tex` lines 1376–1393 (`S →³ y`, `x →² y`, `x → z`, `y →³ x`,
`y → z`) is rooted with `t⁻¹(S) = ∅`, admits no actual labelling, and does *not* have a cocompact
unfolding tree because `unfoldingRoot .S` is the unique vertex of undirected degree `3`. -/
theorem tikzSinkOriginal_properties :
    Quiver.IsRootedGraph TikzSinkOriginal .S ∧
      (∀ u : TikzSinkOriginal, IsEmpty (u ⟶ .S)) ∧
      ¬ HasActualLabelling TikzSinkOriginal .S ∧
      ¬ IsCocompactRootedTree (Quiver.UnfoldingVertex (TikzSinkOriginal.S))
        (isDirectedTree_unfoldingVertex TikzSinkOriginal.S) := by
  let eSY : TikzSinkOriginal.S ⟶ .y := (0 : Fin 3)
  let eYX : TikzSinkOriginal.y ⟶ .x := (0 : Fin 3)
  let eYZ : TikzSinkOriginal.y ⟶ .z := ()
  have hRoot : Quiver.IsRootedGraph TikzSinkOriginal .S
    | .S => ⟨.nil⟩
    | .y => ⟨Quiver.Path.nil.cons eSY⟩
    | .x => ⟨(Quiver.Path.nil.cons eSY).cons eYX⟩
    | .z => ⟨(Quiver.Path.nil.cons eSY).cons eYZ⟩
  have hNoIn : ∀ u : TikzSinkOriginal, IsEmpty (u ⟶ .S) := fun u ↦
    ⟨fun e ↦ by cases u <;> exact Empty.elim e⟩
  have hNotAct : ¬ HasActualLabelling TikzSinkOriginal .S := fun ⟨X, _, ⟨L⟩⟩ ↦ by
    have hlxy : L.label .x = L.label .y :=
      (L.incoming_eq (u := .x) ⟨.z, by decide⟩ ()).trans
        (L.incoming_eq (u := .y) ⟨.z, by decide⟩ ()).symm
    have hx := L.card_multiset_nonroot ⟨.x, by decide⟩
    have hy := L.card_multiset_nonroot ⟨.y, by decide⟩
    rw [Nat.card_eq_fintype_card, tikzOriginal_star_x] at hx
    rw [Nat.card_eq_fintype_card, tikzOriginal_star_y, ← hlxy, hx] at hy
    omega
  refine ⟨hRoot, hNoIn, hNotAct, fun hcoc ↦ ?_⟩
  rw [isCocompactRootedTree_iff_isCocompact_underlyingGraph] at hcoc
  rw [← Quiver.unfoldingUnderlyingGraph_def, SimpleGraph.isCocompact_iff] at hcoc
  have hdeg_root : (Quiver.unfoldingUnderlyingGraph TikzSinkOriginal.S).degree
      (Quiver.unfoldingRoot TikzSinkOriginal.S) = 3 := by
    rw [Quiver.degree_unfoldingUnderlyingGraph_root, tikzOriginal_star_S]
  have hdeg_ne : ∀ q : Quiver.UnfoldingVertex TikzSinkOriginal.S,
      q ≠ Quiver.unfoldingRoot TikzSinkOriginal.S →
      (Quiver.unfoldingUnderlyingGraph TikzSinkOriginal.S).degree q ≠ 3 := by
    rintro ⟨v, path⟩ hne
    cases path with
    | nil => exact (hne rfl).elim
    | @cons b _ path₀ a =>
      rw [Quiver.degree_unfoldingUnderlyingGraph_cons ⟨b, path₀⟩ a]; dsimp only
      rcases v with _ | _ | _ | _
      · exact False.elim ((hNoIn b).false a)
      · rw [tikzOriginal_star_x]; omega
      · rw [tikzOriginal_star_y]; omega
      · rw [tikzOriginal_star_z]; omega
  have hfix : ∀ g : Quiver.unfoldingUnderlyingGraph TikzSinkOriginal.S ≃g
      Quiver.unfoldingUnderlyingGraph TikzSinkOriginal.S,
      g (Quiver.unfoldingRoot TikzSinkOriginal.S) = Quiver.unfoldingRoot TikzSinkOriginal.S :=
    fun g ↦ by
      by_contra hne
      have hdeg := hdeg_ne (g (Quiver.unfoldingRoot TikzSinkOriginal.S)) hne
      rw [g.degree_eq, hdeg_root] at hdeg; exact hdeg rfl
  let seq (n : ℕ) : Quiver.UnfoldingVertex TikzSinkOriginal.S :=
    ⟨.y, (tikzOriginalPair n).1⟩
  have hinj : Function.Injective (fun n : ℕ ↦ Quotient.mk'' (seq n) :
      ℕ → MulAction.orbitRel.Quotient
        (Quiver.unfoldingUnderlyingGraph TikzSinkOriginal.S ≃g
          Quiver.unfoldingUnderlyingGraph TikzSinkOriginal.S)
        (Quiver.UnfoldingVertex TikzSinkOriginal.S)) := fun m n hmn ↦ by
    obtain ⟨g, hg⟩ := Quotient.exact hmn
    change g (seq n) = seq m at hg
    have heq := length_eq_of_aut_fix_root g (hfix g) (seq n)
    rw [hg] at heq
    have hm := (length_tikzOriginalPair m).1
    have hn := (length_tikzOriginalPair n).1
    change (tikzOriginalPair m).1.length = (tikzOriginalPair n).1.length at heq
    omega
  have := Infinite.of_injective _ hinj
  exact not_finite (MulAction.orbitRel.Quotient
    (Quiver.unfoldingUnderlyingGraph TikzSinkOriginal.S ≃g
      Quiver.unfoldingUnderlyingGraph TikzSinkOriginal.S)
    (Quiver.UnfoldingVertex TikzSinkOriginal.S))

/-- Repaired 4-vertex sink example adding one arrow `S ⟶ z` to `TikzSinkOriginal`:
`S →³ y`, `S → z`, `x →² y`, `x → z`, `y →³ x`, `y → z`. -/
inductive TikzSinkRepaired : Type
  /-- Root vertex `S` (`3` arrows to `y`, `1` to `z`). -/
  | S : TikzSinkRepaired
  /-- Vertex `x` (`2` arrows to `y`, `1` to `z`). -/
  | x : TikzSinkRepaired
  /-- Vertex `y` (`3` arrows to `x`, `1` to `z`). -/
  | y : TikzSinkRepaired
  /-- Sink vertex `z` (`0` outgoing arrows). -/
  | z : TikzSinkRepaired
  deriving DecidableEq

/-- `Fintype` instance on `TikzSinkRepaired`. -/
instance instFintypeTikzSinkRepaired : Fintype TikzSinkRepaired :=
  ⟨{.S, .x, .y, .z}, fun v ↦ by cases v <;> simp⟩

/-- Quiver instance on `TikzSinkRepaired`. -/
instance instQuiverTikzSinkRepaired : Quiver.{0} TikzSinkRepaired where
  Hom
    | .S, .y => Fin 3
    | .S, .z => Unit
    | .x, .y => Fin 2
    | .x, .z => Unit
    | .y, .x => Fin 3
    | .y, .z => Unit
    | _, _ => Empty

/-- `Fintype` instance on hom-types of `TikzSinkRepaired`. -/
instance instFintypeHomTikzSinkRepaired (a b : TikzSinkRepaired) :
    Fintype (@Quiver.Hom TikzSinkRepaired instQuiverTikzSinkRepaired a b) :=
  match a, b with
  | .S, .y | .y, .x => (inferInstance : Fintype (Fin 3))
  | .x, .y => (inferInstance : Fintype (Fin 2))
  | .S, .z | .x, .z | .y, .z => (inferInstance : Fintype Unit)
  | .S, .S | .S, .x | .x, .S | .x, .x
  | .y, .S | .y, .y | .z, _ => (inferInstance : Fintype Empty)

private def tikzRepairedLastSrc : ∀ {v : TikzSinkRepaired}, Quiver.Path .S v → TikzSinkRepaired
  | _, .nil => .S
  | _, @Quiver.Path.cons _ _ _ a _ _ _ => a

private def tikzRepairedLbl (p : Quiver.UnfoldingVertex TikzSinkRepaired.S) : Fin 4 :=
  match p.target with
  | .S => 0
  | .x => 0
  | .y => 1
  | .z => match tikzRepairedLastSrc p.path with | .y => 3 | _ => 2

private def tikzRepairedPrev (p : { q : Quiver.UnfoldingVertex TikzSinkRepaired.S //
    q ≠ Quiver.unfoldingRoot TikzSinkRepaired.S }) : Fin 4 :=
  match p.1.target with
  | .S => 0
  | .x => 1
  | .y => 0
  | .z => match tikzRepairedLastSrc p.1.path with | .y => 1 | _ => 0

private def tikzRepairedMultiset : Fin 4 → Multiset (Fin 4)
  | 0 => {1, 1, 1, 2}
  | 1 => {0, 0, 0, 0, 3}
  | 2 => {0}
  | 3 => {1}

private def tikzRepaired_star_S :
    Quiver.Star TikzSinkRepaired.S ≃ Fin 3 ⊕ Unit where
  toFun | ⟨.y, i⟩ => .inl i | ⟨.z, ()⟩ => .inr () | ⟨.S, e⟩ | ⟨.x, e⟩ => Empty.elim e
  invFun | .inl i => ⟨.y, i⟩ | .inr () => ⟨.z, ()⟩
  left_inv | ⟨.y, _⟩ | ⟨.z, ()⟩ => rfl | ⟨.S, e⟩ | ⟨.x, e⟩ => Empty.elim e
  right_inv | .inl _ | .inr () => rfl

private def tikzRepaired_star_x :
    Quiver.Star TikzSinkRepaired.x ≃ Fin 2 ⊕ Unit where
  toFun | ⟨.y, i⟩ => .inl i | ⟨.z, ()⟩ => .inr () | ⟨.S, e⟩ | ⟨.x, e⟩ => Empty.elim e
  invFun | .inl i => ⟨.y, i⟩ | .inr () => ⟨.z, ()⟩
  left_inv | ⟨.y, _⟩ | ⟨.z, ()⟩ => rfl | ⟨.S, e⟩ | ⟨.x, e⟩ => Empty.elim e
  right_inv | .inl _ | .inr () => rfl

private def tikzRepaired_star_y :
    Quiver.Star TikzSinkRepaired.y ≃ Fin 3 ⊕ Unit where
  toFun | ⟨.x, i⟩ => .inl i | ⟨.z, ()⟩ => .inr () | ⟨.S, e⟩ | ⟨.y, e⟩ => Empty.elim e
  invFun | .inl i => ⟨.x, i⟩ | .inr () => ⟨.z, ()⟩
  left_inv | ⟨.x, _⟩ | ⟨.z, ()⟩ => rfl | ⟨.S, e⟩ | ⟨.y, e⟩ => Empty.elim e
  right_inv | .inl _ | .inr () => rfl

private lemma tikzRepaired_star_z : IsEmpty (Quiver.Star TikzSinkRepaired.z) :=
  ⟨fun ⟨v, e⟩ ↦ by cases v <;> exact Empty.elim e⟩

/-- The repaired 4-vertex sink graph (`S →³ y, S → z, x →² y, x → z, y →³ x, y → z`) is rooted
with `t⁻¹(S) = ∅`, admits no actual labelling, and has a cocompact unfolding tree (via an explicit
4-label actual labelling on its unfolding tree). -/
theorem tikzSinkRepaired_properties :
    Quiver.IsRootedGraph TikzSinkRepaired .S ∧
      (∀ u : TikzSinkRepaired, IsEmpty (u ⟶ .S)) ∧
      ¬ HasActualLabelling TikzSinkRepaired .S ∧
      IsCocompactRootedTree (Quiver.UnfoldingVertex TikzSinkRepaired.S)
        (isDirectedTree_unfoldingVertex TikzSinkRepaired.S) := by
  let eSY : TikzSinkRepaired.S ⟶ .y := (0 : Fin 3)
  let eYX : TikzSinkRepaired.y ⟶ .x := (0 : Fin 3)
  have hRoot : Quiver.IsRootedGraph TikzSinkRepaired .S
    | .S => ⟨.nil⟩
    | .y => ⟨Quiver.Path.nil.cons eSY⟩
    | .x => ⟨(Quiver.Path.nil.cons eSY).cons eYX⟩
    | .z => ⟨Quiver.Path.nil.cons (() : TikzSinkRepaired.S ⟶ .z)⟩
  have hNoIn : ∀ u : TikzSinkRepaired, IsEmpty (u ⟶ .S) := fun u ↦
    ⟨fun e ↦ by cases u <;> exact Empty.elim e⟩
  have hNotAct : ¬ HasActualLabelling TikzSinkRepaired .S := fun ⟨X, _, ⟨L⟩⟩ ↦ by
    have hlxy : L.label .x = L.label .y :=
      (L.incoming_eq (u := .x) ⟨.z, by decide⟩ ()).trans
        (L.incoming_eq (u := .y) ⟨.z, by decide⟩ ()).symm
    have hx := L.card_multiset_nonroot ⟨.x, by decide⟩
    have hy := L.card_multiset_nonroot ⟨.y, by decide⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_congr tikzRepaired_star_x] at hx
    rw [Nat.card_eq_fintype_card, Fintype.card_congr tikzRepaired_star_y, ← hlxy, hx] at hy
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique] at hy
    omega
  let L : ActualLabelling (Quiver.UnfoldingVertex TikzSinkRepaired.S)
      (Quiver.unfoldingRoot TikzSinkRepaired.S) (Fin 4) :=
    { no_incoming_root := (isDirectedTree_unfoldingVertex TikzSinkRepaired.S).no_incoming_root
      label := tikzRepairedLbl
      prevLabel := tikzRepairedPrev
      multiset := tikzRepairedMultiset
      out_add_prev := fun ⟨p, hp⟩ ↦ by
        rcases p with ⟨v, path⟩
        have hmap (f : TikzSinkRepaired → Fin 4)
            (hf : ∀ s : Quiver.Star v, tikzRepairedLbl ⟨s.1, path.cons s.2⟩ = f s.1) :
            (outTargetMultiset (⟨v, path⟩ : Quiver.UnfoldingVertex TikzSinkRepaired.S)).map
              tikzRepairedLbl = (outTargetMultiset v).map f :=
          outTargetMultiset_map_of_starEquiv (unfoldingStarEquiv ⟨v, path⟩).symm
            tikzRepairedLbl f hf
        rcases v with _ | _ | _ | _
        · cases path with
          | nil => exact (hp rfl).elim
          | cons _ e => exact False.elim ((hNoIn _).false e)
        · rw [hmap (fun | .y => 1 | .z => 2 | _ => 0) fun ⟨w, e⟩ ↦ by
              rcases w with _ | _ | _ | _ <;> first | exact Empty.elim e | rfl]
          rw [outTargetMultiset_eq_of_equiv tikzRepaired_star_x.symm, Multiset.map_map]
          change _ + {(1 : Fin 4)} = tikzRepairedMultiset 0
          decide
        · rw [hmap (fun | .x => 0 | .z => 3 | _ => 0) fun ⟨w, e⟩ ↦ by
              rcases w with _ | _ | _ | _ <;> first | exact Empty.elim e | rfl]
          rw [outTargetMultiset_eq_of_equiv tikzRepaired_star_y.symm, Multiset.map_map]
          change _ + {(0 : Fin 4)} = tikzRepairedMultiset 1
          decide
        · let qz : Quiver.UnfoldingVertex TikzSinkRepaired.S := ⟨.z, path⟩
          have _ : IsEmpty (Quiver.Star qz) :=
            ⟨fun s ↦ tikzRepaired_star_z.false (unfoldingStarEquiv qz s)⟩
          let _ := Fintype.ofFinite (Quiver.Star qz)
          change (outTargetMultiset qz).map tikzRepairedLbl +
              {tikzRepairedPrev ⟨qz, hp⟩} = tikzRepairedMultiset (tikzRepairedLbl qz)
          rw [outTargetMultiset_eq_univ_map, Finset.univ_eq_empty]
          cases path with
          | @cons a _ _ e =>
            rcases a with _ | _ | _ | _ <;> first | exact Empty.elim e | rfl
      incoming_eq := fun {p₀} q α ↦ by
        rcases q with ⟨⟨qv, qpath⟩, hq⟩
        obtain ⟨arr, hqeq⟩ := α.down
        dsimp only at hqeq
        rcases p₀ with ⟨pv, ppath⟩
        have hlast : tikzRepairedLastSrc qpath = pv := by rw [hqeq]; rfl
        rcases qv with _ | _ | _ | _
        · exact False.elim ((hNoIn pv).false arr)
        · rcases pv with _ | _ | _ | _
          · exact Empty.elim arr
          · exact Empty.elim arr
          · rfl
          · exact Empty.elim arr
        · rcases pv with _ | _ | _ | _
          · rfl
          · rfl
          · exact Empty.elim arr
          · exact Empty.elim arr
        · dsimp only [tikzRepairedLbl, tikzRepairedPrev]
          rw [hlast]
          rcases pv with _ | _ | _ | _ <;>
            first | exact Empty.elim arr | rfl
      root_multiset := by
        have hmap : (outTargetMultiset (Quiver.unfoldingRoot TikzSinkRepaired.S)).map
            tikzRepairedLbl = (outTargetMultiset TikzSinkRepaired.S).map
              (fun | .y => 1 | .z => 2 | _ => 0) :=
          outTargetMultiset_map_of_starEquiv
            (unfoldingStarEquiv (Quiver.unfoldingRoot TikzSinkRepaired.S)).symm
            tikzRepairedLbl (fun | .y => 1 | .z => 2 | _ => 0) fun ⟨w, e⟩ ↦ by
              rcases w with _ | _ | _ | _ <;> first | exact Empty.elim e | rfl
        rw [hmap, outTargetMultiset_eq_of_equiv tikzRepaired_star_S.symm, Multiset.map_map]
        decide }
  exact ⟨hRoot, hNoIn, hNotAct,
    isCocompactRootedTree_of_hasActualLabelling (isDirectedTree_unfoldingVertex _)
      (hasActualLabelling_of_nonempty L)⟩

end TikzSinkCounterexample

end Papers.arxiv_2507_07503
