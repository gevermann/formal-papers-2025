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
public import Mathlib.Combinatorics.Quiver.ConnectedComponent
public import Papers.arxiv_2507_07503.HalfTreeAut

/-!
# Reroot-Orbit Labels, Predecessor Agreement, and Label Multisets

Second part of Section 3A (`main.tex` lines 602–860) of Roman Gorazd's *Cocompact unfolding trees*
(`arXiv:2507.07503`) under standard Lean axioms:

1. Reroot orbits and predecessor agreement: `RerootOrbit`, `rerootLabel`,
   `rerootLabel_eq_of_common_target`, `exists_path_reroot_iso_of_shared_root_child`.
2. Predecessor labels, label multisets, and singleton propagation: `predRerootLabel`,
   `vertexLabelMultiset`, `vertexLabelMultiset_eq_of_rerootLabel_eq`,
   `subsingleton_rerootLabel_of_eq_of_ne`, `subsingleton_rerootLabel_of_hom`.

## Formalization notes
None.
-/

public section
namespace Papers.arxiv_2507_07503
universe u v

/-- Local `Finite` instance on outgoing stars in a complement subquiver. -/
local instance instFiniteStarComplSubquiverRL {V : Type u} [Quiver.{v} V]
    [∀ u : V, Finite (Quiver.Star u)] (H : Set V) (u : Quiver.ComplSubquiver H) :
    Finite (Quiver.Star u) := Quiver.ComplSubquiver.finite_star u

/-! ### 3. Reroot-Orbit Labels, Predecessor Agreement, and Root-Child Corollary -/

section RerootLabels
variable {V : Type u} [Quiver.{v} V]
/-- Isomorphism classes of re-rooted unfolding trees of `(V, R)`. -/
abbrev RerootOrbit (R : V) : Type (max u v) :=
  MulAction.orbitRel.Quotient
    (Quiver.unfoldingUnderlyingGraph R ≃g Quiver.unfoldingUnderlyingGraph R)
    (Quiver.UnfoldingVertex R)
/-- Equal `RerootOrbit R` classes characterize automorphisms of
`Quiver.unfoldingUnderlyingGraph R`. -/
theorem rerootOrbit_mk_eq_iff_aut {R : V} (p q : Quiver.UnfoldingVertex R) :
    (Quotient.mk'' p : RerootOrbit R) = Quotient.mk'' q ↔
      ∃ g : Quiver.unfoldingUnderlyingGraph R ≃g Quiver.unfoldingUnderlyingGraph R, g p = q := by
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g.symm, g.symm_apply_eq.mpr hg.symm⟩,
    fun ⟨g, hg⟩ ↦ ⟨g.symm, g.symm_apply_eq.mpr hg.symm⟩⟩
/-- Equal `RerootOrbit R` classes characterize isomorphic re-rooted unfolding trees. -/
theorem rerootOrbit_mk_eq_iff {R : V} (p q : Quiver.UnfoldingVertex R) :
    (Quotient.mk'' p : RerootOrbit R) = Quotient.mk'' q ↔
      Nonempty (Quiver.RootedEquiv (UnfoldingTreeReroot p) (unfoldingTreeRerootRoot p)
        (UnfoldingTreeReroot q) (unfoldingTreeRerootRoot q)) := by
  rw [rerootOrbit_mk_eq_iff_aut]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨rerootIsoOfUnfoldingAut g hg⟩,
    fun ⟨φ⟩ ↦ ⟨(unfoldingAutOfRerootIso φ).1, (unfoldingAutOfRerootIso φ).2⟩⟩
/-- Finiteness of `RerootOrbit R` when the unfolding tree of `(V, R)` is cocompact. -/
theorem finite_rerootOrbit_of_isCocompact {R : V}
    (hcoc : IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R)) :
    Finite (RerootOrbit R) :=
  (SimpleGraph.isCocompact_iff _).mp (by
    rw [Quiver.unfoldingUnderlyingGraph_def]
    exact (isCocompactRootedTree_iff_isCocompact_underlyingGraph
      (isDirectedTree_unfoldingVertex R)).mp hcoc)
/-- Reroot-type vertex label `l(v) ⊆ RerootOrbit R` of all unfolding paths terminating at `v`. -/
@[expose] def rerootLabel (R : V) (v : V) : Set (RerootOrbit R) :=
  { o | ∃ p : Quiver.UnfoldingVertex R, p.target = v ∧ Quotient.mk'' p = o }
/-- Definitional unfolding of `rerootLabel`. -/
lemma rerootLabel_def (R : V) (v : V) :
    rerootLabel R v = { o | ∃ p : Quiver.UnfoldingVertex R, p.target = v ∧ Quotient.mk'' p = o } :=
  rfl
/-- Membership characterization for `rerootLabel R v`. -/
@[simp, grind =] theorem mem_rerootLabel_iff {R v : V} {o : RerootOrbit R} :
    o ∈ rerootLabel R v ↔ ∃ p : Quiver.UnfoldingVertex R, p.target = v ∧ Quotient.mk'' p = o :=
  Iff.rfl
/-- In a rooted graph `(V, R)`, every vertex label `rerootLabel R v` is nonempty. -/
theorem rerootLabel_nonempty {R : V} (hRoot : Quiver.IsRootedGraph V R) (v : V) :
    (rerootLabel R v).Nonempty :=
  let ⟨p⟩ := hRoot v; ⟨Quotient.mk'' ⟨v, p⟩, ⟨v, p⟩, rfl, rfl⟩
/-- When `R` has no incoming arrows, `rerootLabel R R` is `{⟦unfoldingRoot R⟧}`. -/
theorem rerootLabel_root_eq_singleton {R : V} (hNoIn : ∀ u : V, IsEmpty (u ⟶ R)) :
    rerootLabel R R = {Quotient.mk'' (Quiver.unfoldingRoot R)} := by
  ext o; simp only [mem_rerootLabel_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ h ▸ ⟨Quiver.unfoldingRoot R, rfl, rfl⟩⟩
  rintro ⟨⟨t, path⟩, ht, rfl⟩; dsimp at ht; cases ht
  cases path with | nil => rfl | @cons b _ _ e => exact ((hNoIn b).false e).elim
private def loopPow {v : V} (r : Quiver.Path v v) : ℕ → Quiver.Path v v
  | 0 => .nil | n + 1 => (loopPow r n).comp r
private lemma loopPow_add {v : V} (r : Quiver.Path v v) (m n : ℕ) :
    loopPow r (m + n) = (loopPow r m).comp (loopPow r n) := by
  induction n with
  | zero => simp [loopPow]
  | succ n ih => rw [Nat.add_succ, loopPow, loopPow, ih, Quiver.Path.comp_assoc]
private lemma exists_reroot_iso_ending_with_hom [∀ u : V, Finite (Quiver.Star u)] {R : V}
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R))
    (hsc : Quiver.IsStronglyConnected (Quiver.ComplSubquiver ({R} : Set V)))
    (hcoc : IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R))
    {u z : V} (hu : u ≠ R) (e : u ⟶ z) (p : Quiver.UnfoldingVertex R) (hp : p.target = z) :
    ∃ (q : Quiver.UnfoldingVertex R) (hq : q.target = u),
      (Quotient.mk'' p : RerootOrbit R) = Quotient.mk'' ⟨z, q.path.cons (hq ▸ e)⟩ := by
  have hz : z ≠ R := fun hR ↦ (hNoIn u).false (hR ▸ e)
  rcases p with ⟨tp, pp⟩; dsimp at hp; cases hp
  have _ : Finite (RerootOrbit R) := finite_rerootOrbit_of_isCocompact hcoc
  obtain ⟨rC⟩ := (Quiver.isStronglyConnected_iff _).mp hsc
    ⟨z, Set.mem_singleton_iff.not.mpr hz⟩ ⟨u, Set.mem_singleton_iff.not.mpr hu⟩
  let r₀ : Quiver.Path z u := (Quiver.ComplSubquiver.incl ({R} : Set V)).mapPath rC
  let r : Quiver.Path z z := r₀.cons e
  let seq : ℕ → RerootOrbit R := fun n ↦ Quotient.mk'' ⟨z, pp.comp (loopPow r n)⟩
  obtain ⟨a, b, hab_ne, hab_eq⟩ := Finite.exists_ne_map_eq_of_infinite seq
  obtain ⟨n, m, hm_pos, hseq_eq⟩ : ∃ n m : ℕ, 0 < m ∧ seq n = seq (m + n) := by
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · exact ⟨a, b - a, by omega, by rwa [Nat.sub_add_cancel (Nat.le_of_lt hlt)]⟩
    · exact ⟨b, a - b, by omega, by rw [Nat.sub_add_cancel (Nat.le_of_lt hgt)]; exact hab_eq.symm⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
  have hiso_pow : Nonempty (Quiver.RootedEquiv
      (UnfoldingTreeReroot ⟨z, pp.comp (loopPow r n)⟩)
      (unfoldingTreeRerootRoot ⟨z, pp.comp (loopPow r n)⟩)
      (UnfoldingTreeReroot ⟨z, (pp.comp (loopPow r (k + 1))).comp (loopPow r n)⟩)
      (unfoldingTreeRerootRoot ⟨z, (pp.comp (loopPow r (k + 1))).comp (loopPow r n)⟩)) := by
    rw [← rerootOrbit_mk_eq_iff]; dsimp only [seq] at hseq_eq
    rwa [loopPow_add, ← Quiver.Path.comp_assoc] at hseq_eq
  have hiso_base := reroot_iso_of_comp_right
    (p₁ := ⟨z, pp⟩) (p₂ := ⟨z, pp.comp (loopPow r (k + 1))⟩) rfl rfl (loopPow r n) hiso_pow
  let q : Quiver.UnfoldingVertex R := ⟨u, (pp.comp (loopPow r k)).comp r₀⟩
  have hpath : pp.comp (loopPow r (k + 1)) = q.path.cons e := by
    simp [q, r, loopPow, Quiver.Path.comp_cons, Quiver.Path.comp_assoc]
  exact ⟨q, rfl, (rerootOrbit_mk_eq_iff _ _).mpr (by rwa [← hpath])⟩
/-- Predecessor label invariance away from the root: non-root vertices `w₁, w₂` emitting arrows
into a common target `v` have equal reroot labels `rerootLabel R w₁ = rerootLabel R w₂`. -/
theorem rerootLabel_eq_of_common_target [∀ u : V, Finite (Quiver.Star u)] {R : V}
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R))
    (hsc : Quiver.IsStronglyConnected (Quiver.ComplSubquiver ({R} : Set V)))
    (hcoc : IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R))
    {w₁ w₂ v : V} (hw₁ : w₁ ≠ R) (hw₂ : w₂ ≠ R) (e₁ : w₁ ⟶ v) (e₂ : w₂ ⟶ v) :
    rerootLabel R w₁ = rerootLabel R w₂ := by
  have hsub {a b : V} (hb : b ≠ R) (fa : a ⟶ v) (fb : b ⟶ v) :
      rerootLabel R a ⊆ rerootLabel R b := by
    rintro o ⟨⟨ta, pa⟩, hp, rfl⟩; dsimp at hp; cases hp
    obtain ⟨⟨tb, qb⟩, hq, heq⟩ := exists_reroot_iso_ending_with_hom hNoIn hsc hcoc hb fb
      ⟨v, pa.cons fa⟩ rfl
    dsimp at hq; cases hq
    exact ⟨⟨b, qb⟩, rfl, ((rerootOrbit_mk_eq_iff ⟨a, pa⟩ ⟨b, qb⟩).mpr (reroot_iso_of_cons
      (p₁ := ⟨a, pa⟩) (p₂ := ⟨b, qb⟩) fa fb ((rerootOrbit_mk_eq_iff _ _).mp heq))).symm⟩
  exact Set.Subset.antisymm (hsub hw₂ e₁ e₂) (hsub hw₁ e₂ e₁)
/-- Shared root-child corollary: if `e₁ : R ⟶ v` and `e₂ : w₂ ⟶ v` share a target `v`, there is an
unfolding path `q` ending at `w₂` with `UnfoldingVertex R ≃rq UnfoldingTreeReroot q`. -/
theorem exists_path_reroot_iso_of_shared_root_child [∀ u : V, Finite (Quiver.Star u)] {R : V}
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R))
    (hsc : Quiver.IsStronglyConnected (Quiver.ComplSubquiver ({R} : Set V)))
    (hcoc : IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R))
    {v w₂ : V} (e₁ : R ⟶ v) (e₂ : w₂ ⟶ v) :
    ∃ q : Quiver.UnfoldingVertex R, q.target = w₂ ∧
      Nonempty (Quiver.RootedEquiv (Quiver.UnfoldingVertex R) (Quiver.unfoldingRoot R)
        (UnfoldingTreeReroot q) (unfoldingTreeRerootRoot q)) := by
  let hTU := isDirectedTree_unfoldingVertex R
  by_cases hw₂ : w₂ = R
  · cases hw₂; exact ⟨Quiver.unfoldingRoot R, rfl, ⟨treeRerootRootEquiv hTU⟩⟩
  · obtain ⟨⟨tq, qp⟩, hq, heq⟩ := exists_reroot_iso_ending_with_hom hNoIn hsc hcoc hw₂ e₂
      ⟨v, (Quiver.unfoldingRoot R).path.cons e₁⟩ rfl
    dsimp at hq; cases hq
    obtain ⟨φ⟩ := reroot_iso_of_cons (p₁ := Quiver.unfoldingRoot R) (p₂ := ⟨w₂, qp⟩)
      e₁ e₂ ((rerootOrbit_mk_eq_iff _ _).mp heq)
    exact ⟨⟨w₂, qp⟩, rfl, ⟨(treeRerootRootEquiv hTU).trans φ⟩⟩
end RerootLabels

/-! ### 4. Predecessor Labels, Label Multisets, and Singleton Propagation -/

section PredecessorAndMultiset
variable {V : Type u} [Quiver.{v} V]
/-- Arrows cannot target a root `R` with empty incoming star. -/
theorem star_target_ne_root {R u : V} (hNoIn : ∀ a : V, IsEmpty (a ⟶ R))
    (s : Quiver.Star u) : s.1 ≠ R := fun h ↦ (hNoIn u).false (h ▸ s.2)
/-- In a non-redundant complement `V \ {R}`, equal unfolding trees imply equal vertices. -/
theorem eq_of_unfoldingEquiv_of_ne_root {R : V} (hNoIn : ∀ u : V, IsEmpty (u ⟶ R))
    (hNR : Quiver.IsNonRedundant (Quiver.ComplSubquiver ({R} : Set V))) {a b : V}
    (ha : a ≠ R) (hb : b ≠ R)
    (hiso : Nonempty (Quiver.RootedEquiv (Quiver.UnfoldingVertex a) (Quiver.unfoldingRoot a)
      (Quiver.UnfoldingVertex b) (Quiver.unfoldingRoot b))) : a = b := by
  obtain ⟨e⟩ := hiso
  let aC : Quiver.ComplSubquiver ({R} : Set V) := ⟨a, Set.mem_singleton_iff.not.mpr ha⟩
  let bC : Quiver.ComplSubquiver ({R} : Set V) := ⟨b, Set.mem_singleton_iff.not.mpr hb⟩
  exact congrArg Subtype.val ((Quiver.isNonRedundant_iff_unfolding_injective _).mp hNR aC bC
    ⟨((Quiver.unfoldingEquivOfStarBij _ (complRoot_incl_star_bijective hNoIn) aC).trans e).trans
      (Quiver.unfoldingEquivOfStarBij _ (complRoot_incl_star_bijective hNoIn) bC).symm⟩)
/-- Half-tree automorphisms matching forward edges preserve edge target vertices. -/
theorem target_eq_of_halfTree_aut {R : V} (hNoIn : ∀ u : V, IsEmpty (u ⟶ R))
    (hNR : Quiver.IsNonRedundant (Quiver.ComplSubquiver ({R} : Set V)))
    (g : Quiver.unfoldingUnderlyingGraph R ≃g Quiver.unfoldingUnderlyingGraph R)
    {p q : Quiver.UnfoldingVertex R} (hpq : g p = q)
    (s : Quiver.Star p.target) (t : Quiver.Star q.target)
    (hst : g ⟨s.1, p.path.cons s.2⟩ = ⟨t.1, q.path.cons t.2⟩) : s.1 = t.1 := by
  have hquot : Quotient.mk (halfTreeSetoid R) (fwdOrientedEdge p s) =
      Quotient.mk (halfTreeSetoid R) (fwdOrientedEdge q t) := Quotient.sound ⟨by
    have hiso := rootedSubgraphIsoOfGraphIsoHalfTree g p ⟨s.1, p.path.cons s.2⟩
    rwa [hpq, hst] at hiso⟩
  exact eq_of_unfoldingEquiv_of_ne_root hNoIn hNR (star_target_ne_root hNoIn s)
    (star_target_ne_root hNoIn t) ((halfTreeQuot_fwd_iff_unfoldingEquiv p q s t).mp hquot)
private lemma unfoldingEquiv_of_star_target_equiv {a b : V}
    (π : Quiver.Star a ≃ Quiver.Star b) (hπ : ∀ s : Quiver.Star a, (π s).1 = s.1) :
    Nonempty (Quiver.RootedEquiv (Quiver.UnfoldingVertex a) (Quiver.unfoldingRoot a)
      (Quiver.UnfoldingVertex b) (Quiver.unfoldingRoot b)) := by
  let ra := Quiver.unfoldingRoot a; let rb := Quiver.unfoldingRoot b
  let ea := (Quiver.unfoldingNeighborSetRootEquiv a).symm
  let eb := π.trans (Quiver.unfoldingNeighborSetRootEquiv b).symm
  let φ := fun s : Quiver.Star a ↦ forwardHalfTreeIsoCongr ra rb s (π s) (hπ s).symm
  let g := glueIndexedHalfTrees (Quiver.isTree_unfoldingUnderlyingGraph a)
    (Quiver.isTree_unfoldingUnderlyingGraph b) ra rb ea eb φ
  exact ⟨directedTreeEquivOfUnderlyingGraphIso (isDirectedTree_unfoldingVertex a)
    (isDirectedTree_unfoldingVertex b) (((simpleGraphIsoOfEq
      (Quiver.unfoldingUnderlyingGraph_def a).symm).trans g).trans
      (simpleGraphIsoOfEq (Quiver.unfoldingUnderlyingGraph_def b)))
    (glueIndexedHalfTrees_center _ _ ra rb ea eb φ)⟩
/-- Every vertex in `Quiver.ComplSubquiver ({R} : Set V)` has at least one incoming arrow when `V`
has no sinks, `t⁻¹(R) = ∅`, and `V \ {R}` is strongly connected. -/
theorem nonempty_costar_complRoot {R : V} (hNS : Quiver.HasNoSinks V)
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R))
    (hsc : Quiver.IsStronglyConnected (Quiver.ComplSubquiver ({R} : Set V)))
    (v : Quiver.ComplSubquiver ({R} : Set V)) : Nonempty (Quiver.Costar v) := by
  obtain ⟨⟨z, e₀⟩⟩ := (Quiver.hasNoSinks_iff_nonempty_star V).mp hNS v.1
  have hz : z ∉ ({R} : Set V) := Set.mem_singleton_iff.not.mpr (star_target_ne_root hNoIn ⟨z, e₀⟩)
  obtain ⟨p⟩ := hsc ⟨z, hz⟩ v
  generalize hz_eq : (⟨z, hz⟩ : Quiver.ComplSubquiver ({R} : Set V)) = zC at p
  cases p with
  | nil => exact ⟨⟨v, Quiver.ComplSubquiver.ofHom v.2 v.2 ((congrArg Subtype.val hz_eq).symm ▸ e₀)⟩⟩
  | @cons u _ _ f => exact ⟨⟨u, f⟩⟩
/-- Predecessor reroot-type label `l_p(v)` for `v : Quiver.ComplSubquiver ({R} : Set V)`. -/
@[expose] def predRerootLabel (R : V) (v : Quiver.ComplSubquiver ({R} : Set V)) :
    Set (RerootOrbit R) :=
  ⋃ (u : Quiver.ComplSubquiver ({R} : Set V)) (_ : u ⟶ v), rerootLabel R u.1
/-- Definitional unfolding of `predRerootLabel`. -/
lemma predRerootLabel_def (R : V) (v : Quiver.ComplSubquiver ({R} : Set V)) :
    predRerootLabel R v =
      ⋃ (u : Quiver.ComplSubquiver ({R} : Set V)) (_ : u ⟶ v), rerootLabel R u.1 := rfl
/-- Membership characterization for `predRerootLabel R v`. -/
@[simp, grind =] theorem mem_predRerootLabel_iff {R : V}
    {v : Quiver.ComplSubquiver ({R} : Set V)} {o : RerootOrbit R} :
    o ∈ predRerootLabel R v ↔
      ∃ (u : Quiver.ComplSubquiver ({R} : Set V)) (_ : u ⟶ v), o ∈ rerootLabel R u.1 := by
  simp [predRerootLabel]
/-- Along any non-root arrow `e : u.1 ⟶ v.1`, `predRerootLabel R v = rerootLabel R u.1`. -/
theorem predRerootLabel_eq_of_hom [∀ u : V, Finite (Quiver.Star u)] {R : V}
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R))
    (hsc : Quiver.IsStronglyConnected (Quiver.ComplSubquiver ({R} : Set V)))
    (hcoc : IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R))
    {u v : Quiver.ComplSubquiver ({R} : Set V)} (e : u.1 ⟶ v.1) :
    predRerootLabel R v = rerootLabel R u.1 := by
  ext o; rw [mem_predRerootLabel_iff]
  refine ⟨fun ⟨u', e', ho⟩ ↦ ?_, fun ho ↦ ⟨u, e, ho⟩⟩
  rwa [rerootLabel_eq_of_common_target hNoIn hsc hcoc
    (Set.mem_singleton_iff.not.mp u'.2) (Set.mem_singleton_iff.not.mp u.2) e' e] at ho
/-- Combined outgoing-target and predecessor label multiset `M_v` at `v ∈ V \ {R}`. -/
@[expose] noncomputable def vertexLabelMultiset (R : V) (v : Quiver.ComplSubquiver ({R} : Set V))
    [Finite (Quiver.Star v.1)] : Multiset (Set (RerootOrbit R)) :=
  (outTargetMultiset v.1).map (rerootLabel R) + {predRerootLabel R v}
/-- Definitional unfolding of `vertexLabelMultiset`. -/
lemma vertexLabelMultiset_def (R : V) (v : Quiver.ComplSubquiver ({R} : Set V))
    [Finite (Quiver.Star v.1)] : vertexLabelMultiset R v =
      (outTargetMultiset v.1).map (rerootLabel R) + {predRerootLabel R v} := rfl
private noncomputable def starSplitEquiv {α : Type*} [DecidableEq α] (a₀ : α) :
    Unit ⊕ { a : α // a ≠ a₀ } ≃ α where
  toFun | .inl _ => a₀ | .inr a => a.1
  invFun a := if h : a = a₀ then .inl () else .inr ⟨a, h⟩
  left_inv | .inl () => by simp | .inr ⟨_, ha⟩ => by simp [ha]
  right_inv a := by by_cases h : a = a₀ <;> simp [h]
private lemma multiset_univ_split {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) :
    (Finset.univ : Finset α).val =
      {a₀} + (Finset.univ : Finset { a : α // a ≠ a₀ }).val.map Subtype.val := by
  have huniv : (Finset.univ : Finset α) = (Finset.univ : Finset (Unit ⊕ { a : α // a ≠ a₀ })).map
      (starSplitEquiv a₀).toEmbedding := by ext; simp
  rw [huniv, Finset.map_val, ← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.map_disjSum]
  rfl
private noncomputable def sumInrEquivOfMapInl {α β : Type*} (σ : Unit ⊕ α ≃ Unit ⊕ β)
    (h : σ (.inl ()) = .inl ()) : { e : α ≃ β // ∀ a, σ (.inr a) = .inr (e a) } := by
  have hinr (a : α) : ∃ b, σ (.inr a) = .inr b := by
    rcases hs : σ (.inr a) with ⟨⟩ | b
    · exact False.elim (nomatch σ.injective (hs.trans h.symm))
    · exact ⟨b, rfl⟩
  have hsymm : σ.symm (.inl ()) = .inl () := σ.symm_apply_eq.mpr h.symm
  have hinl (b : β) : ∃ a, σ.symm (.inr b) = .inr a := by
    rcases hs : σ.symm (.inr b) with ⟨⟩ | a
    · exact False.elim (nomatch σ.symm.injective (hs.trans hsymm.symm))
    · exact ⟨a, rfl⟩
  exact ⟨{ toFun := fun a ↦ (hinr a).choose, invFun := fun b ↦ (hinl b).choose
           left_inv := fun a ↦ Sum.inr.inj ((hinl _).choose_spec.symm.trans
             (σ.symm_apply_eq.mpr (hinr a).choose_spec.symm))
           right_inv := fun b ↦ Sum.inr.inj ((hinr _).choose_spec.symm.trans
             ((congrArg σ (hinl b).choose_spec).symm.trans (σ.apply_symm_apply _))) },
         fun a ↦ (hinr a).choose_spec⟩
private lemma exists_swapped_edge_match [∀ u : V, Finite (Quiver.Star u)] {R : V}
    (hRoot : Quiver.IsRootedGraph V R) (hNoIn : ∀ u : V, IsEmpty (u ⟶ R))
    (hNR : Quiver.IsNonRedundant (Quiver.ComplSubquiver ({R} : Set V)))
    {v w : Quiver.ComplSubquiver ({R} : Set V)} (hvw : v ≠ w)
    (hl : rerootLabel R v.1 = rerootLabel R w.1) :
    ∃ (e₀ : Quiver.Star v.1) (d₀ : Quiver.Star w.1)
      (π : { s : Quiver.Star v.1 // s ≠ e₀ } ≃ { t : Quiver.Star w.1 // t ≠ d₀ }),
      (∀ s, (π s).1.1 = s.1.1) ∧ e₀.1 ≠ d₀.1 ∧
      ∀ (p₀ : Quiver.UnfoldingVertex R) (ep : p₀.target ⟶ v.1)
        (q₀ : Quiver.UnfoldingVertex R) (eq : q₀.target ⟶ w.1),
        (Quotient.mk'' ⟨v.1, p₀.path.cons ep⟩ : RerootOrbit R) =
          Quotient.mk'' ⟨w.1, q₀.path.cons eq⟩ →
        Quotient.mk (halfTreeSetoid R) (backOrientedEdge p₀ ep) =
            Quotient.mk (halfTreeSetoid R) (fwdOrientedEdge ⟨w.1, q₀.path.cons eq⟩ d₀) ∧
          Quotient.mk (halfTreeSetoid R) (fwdOrientedEdge ⟨v.1, p₀.path.cons ep⟩ e₀) =
            Quotient.mk (halfTreeSetoid R) (backOrientedEdge q₀ eq) ∧
          (Quotient.mk'' p₀ : RerootOrbit R) =
            Quotient.mk'' ⟨d₀.1, (q₀.path.cons eq).cons d₀.2⟩ ∧
          (Quotient.mk'' ⟨e₀.1, (p₀.path.cons ep).cons e₀.2⟩ : RerootOrbit R) =
            Quotient.mk'' q₀ := by
  classical
  have hvR : v.1 ≠ R := Set.mem_singleton_iff.not.mp v.2
  have hwR : w.1 ≠ R := Set.mem_singleton_iff.not.mp w.2
  have hvw1 : v.1 ≠ w.1 := fun h ↦ hvw (Subtype.ext h)
  obtain ⟨pv_raw⟩ := hRoot v.1; obtain ⟨pp₀, ⟨ep₀, _⟩⟩ := pathSplitLast pv_raw hvR
  let p_init : Quiver.UnfoldingVertex R := ⟨v.1, pp₀.path.cons ep₀⟩
  obtain ⟨⟨tw, qw_raw⟩, htw, hqw_orb⟩ : Quotient.mk'' p_init ∈ rerootLabel R w.1 := by
    rw [← hl]; exact ⟨p_init, rfl, rfl⟩
  dsimp at htw; cases htw; obtain ⟨qp₀, ⟨eq₀, rfl⟩⟩ := pathSplitLast qw_raw hwR
  let q_init : Quiver.UnfoldingVertex R := ⟨w.1, qp₀.path.cons eq₀⟩
  let T := Quiver.unfoldingUnderlyingGraph R
  obtain ⟨g₀, hg₀⟩ := (rerootOrbit_mk_eq_iff_aut p_init q_init).mp hqw_orb.symm
  let eqNp₀ := Quiver.unfoldingNeighborSetConsEquiv pp₀ ep₀
  let eqNq₀ := Quiver.unfoldingNeighborSetConsEquiv qp₀ eq₀
  let σ := eqNp₀.symm.trans ((autNeighborEquiv g₀ hg₀).trans eqNq₀)
  have hσ_fwd_target (s : Quiver.Star v.1) (t : Quiver.Star w.1) (hst : σ (.inr s) = .inr t) :
      t.1 = s.1 :=
    (target_eq_of_halfTree_aut hNoIn hNR g₀ hg₀ s t
      (congrArg Subtype.val (eqNq₀.injective (by simpa [σ] using hst) :
        autNeighborEquiv g₀ hg₀ (eqNp₀.symm (.inr s)) = eqNq₀.symm (.inr t)))).symm
  rcases hd₀ : σ (.inl ()) with ⟨⟩ | d₀
  · exfalso; obtain ⟨π₀, hπ₀_eq⟩ := sumInrEquivOfMapInl σ hd₀
    exact hvw1 (eq_of_unfoldingEquiv_of_ne_root hNoIn hNR hvR hwR
      (unfoldingEquiv_of_star_target_equiv π₀ fun s ↦ hσ_fwd_target s (π₀ s) (hπ₀_eq s)))
  · rcases he₀ : σ.symm (.inl ()) with ⟨⟩ | e₀
    · exfalso; have := congrArg σ he₀; rw [σ.apply_symm_apply, hd₀] at this; cases this
    · have hσ_e₀ : σ (.inr e₀) = .inl () := (congrArg σ he₀).symm.trans (σ.apply_symm_apply _)
      let τ := σ.trans (Equiv.swap (.inl ()) (.inr d₀))
      obtain ⟨e_full, he_full⟩ := sumInrEquivOfMapInl τ (by simp [τ, hd₀])
      have he_e0 : e_full e₀ = d₀ := Sum.inr.inj (by
        have h := he_full e₀; dsimp [τ] at h; rw [hσ_e₀, Equiv.swap_apply_left] at h; exact h.symm)
      let π : { s : Quiver.Star v.1 // s ≠ e₀ } ≃ { t : Quiver.Star w.1 // t ≠ d₀ } :=
        e_full.subtypeEquiv fun s ↦ not_congr (by rw [← he_e0]; exact e_full.injective.eq_iff.symm)
      have hπ_tar (s : { s : Quiver.Star v.1 // s ≠ e₀ }) : (π s).1.1 = s.1.1 :=
        hσ_fwd_target s.1 (e_full s.1) ((Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ s.2 (Sum.inr.inj (σ.injective (h.trans hσ_e₀.symm))))
          (fun h ↦ nomatch σ.injective (h.trans hd₀.symm))).symm.trans (he_full s.1))
      have hed_ne : e₀.1 ≠ d₀.1 := fun hed ↦ hvw1 (eq_of_unfoldingEquiv_of_ne_root hNoIn hNR hvR hwR
        (unfoldingEquiv_of_star_target_equiv e_full fun s ↦ by
          by_cases hs : s = e₀; · subst hs; rw [he_e0]; exact hed.symm
          · exact hπ_tar ⟨s, hs⟩))
      refine ⟨e₀, d₀, π, hπ_tar, hed_ne, fun p₀ ep q₀ eq hpq_orb ↦ ?_⟩
      let p : Quiver.UnfoldingVertex R := ⟨v.1, p₀.path.cons ep⟩
      let q : Quiver.UnfoldingVertex R := ⟨w.1, q₀.path.cons eq⟩
      obtain ⟨g, hg⟩ := (rerootOrbit_mk_eq_iff_aut p q).mp hpq_orb
      let _ : Fintype (Quiver.Star v.1) := Fintype.ofFinite _
      let _ : Fintype (Quiver.Star w.1) := Fintype.ofFinite _
      let _ : Fintype (T.neighborSet p) :=
        Fintype.ofEquiv _ (Quiver.unfoldingNeighborSetConsEquiv p₀ ep).symm
      let _ : Fintype (T.neighborSet q) :=
        Fintype.ofEquiv _ (Quiver.unfoldingNeighborSetConsEquiv q₀ eq).symm
      have hmult := neighborHalfTreeMultiset_eq_of_aut g p q hg
      rw [neighborHalfTreeMultiset_cons p₀ ep, neighborHalfTreeMultiset_cons q₀ eq,
        multiset_univ_split e₀, multiset_univ_split d₀, Multiset.map_add, Multiset.map_add,
        Multiset.map_singleton, Multiset.map_singleton, Multiset.map_map, Multiset.map_map] at hmult
      have huniv : (Finset.univ : Finset { t : Quiver.Star w.1 // t ≠ d₀ }) =
          (Finset.univ : Finset { s : Quiver.Star v.1 // s ≠ e₀ }).map π.toEmbedding := by
        ext; simp
      have hrest_eq : (Finset.univ : Finset { s : Quiver.Star v.1 // s ≠ e₀ }).val.map
          ((fun s ↦ Quotient.mk (halfTreeSetoid R) (fwdOrientedEdge p s)) ∘ Subtype.val) =
        (Finset.univ : Finset { t : Quiver.Star w.1 // t ≠ d₀ }).val.map
          ((fun t ↦ Quotient.mk (halfTreeSetoid R) (fwdOrientedEdge q t)) ∘ Subtype.val) := by
        rw [huniv, Finset.map_val, Multiset.map_map]
        exact Multiset.map_congr rfl fun s _ ↦
          halfTreeQuot_fwd_eq_of_star_eq p q s.1 (π s).1 (hπ_tar s).symm
      rw [hrest_eq, ← add_assoc, ← add_assoc] at hmult
      have hpair_eq := add_right_cancel hmult
      have hfwd_ne : Quotient.mk (halfTreeSetoid R) (fwdOrientedEdge p e₀) ≠
          Quotient.mk (halfTreeSetoid R) (fwdOrientedEdge q d₀) := fun hfq ↦
        hed_ne (eq_of_unfoldingEquiv_of_ne_root hNoIn hNR (star_target_ne_root hNoIn e₀)
          (star_target_ne_root hNoIn d₀) ((halfTreeQuot_fwd_iff_unfoldingEquiv p q e₀ d₀).mp hfq))
      have he0_mem : Quotient.mk (halfTreeSetoid R) (fwdOrientedEdge p e₀) ∈
          ({Quotient.mk (halfTreeSetoid R) (backOrientedEdge q₀ eq)} +
            {Quotient.mk (halfTreeSetoid R) (fwdOrientedEdge q d₀)} :
            Multiset (HalfTreeQuot R)) := by
        rw [← hpair_eq, Multiset.mem_add]; exact Or.inr (Multiset.mem_singleton_self _)
      rw [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_singleton] at he0_mem
      have h_fwd_back := he0_mem.resolve_right hfwd_ne
      have h_back_fwd : Quotient.mk (halfTreeSetoid R) (backOrientedEdge p₀ ep) =
          Quotient.mk (halfTreeSetoid R) (fwdOrientedEdge q d₀) := by
        rw [h_fwd_back, add_comm {Quotient.mk (halfTreeSetoid R) (backOrientedEdge q₀ eq)}]
          at hpair_eq
        exact Multiset.singleton_inj.mp (add_right_cancel hpair_eq)
      obtain ⟨φ_pb⟩ := Quotient.exact h_back_fwd; obtain ⟨φ_fe⟩ := Quotient.exact h_fwd_back
      let ι := Unit ⊕ Unit ⊕ { s : Quiver.Star v.1 // s ≠ e₀ }
      let ep_idx : ι ≃ T.neighborSet p :=
        (Equiv.sumCongr (Equiv.refl Unit) (starSplitEquiv e₀)).trans
          (Quiver.unfoldingNeighborSetConsEquiv p₀ ep).symm
      let eq_idx : ι ≃ T.neighborSet q :=
        (Equiv.sumAssoc _ _ _).symm.trans ((Equiv.sumCongr (Equiv.sumComm _ _) π).trans
          ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl Unit)
            (starSplitEquiv d₀)).trans (Quiver.unfoldingNeighborSetConsEquiv q₀ eq).symm)))
      let φ_gl : ∀ i : ι, RootedSubgraphIso T
          (SimpleGraph.orientedHalfTree T p (ep_idx i).1) (ep_idx i).1
          T (SimpleGraph.orientedHalfTree T q (eq_idx i).1) (eq_idx i).1 := fun
        | .inl _ => φ_pb | .inr (.inl _) => φ_fe
        | .inr (.inr s) => forwardHalfTreeIsoCongr p q s.1 (π s).1 (hπ_tar s).symm
      let hTree := Quiver.isTree_unfoldingUnderlyingGraph R
      let g' : T ≃g T := glueIndexedHalfTrees hTree hTree p q ep_idx eq_idx φ_gl
      have hbranch {i : ι} (hself := SimpleGraph.self_mem_orientedHalfTree T p (ep_idx i).1) :
          g' (ep_idx i).1 = ((φ_gl i).toEquiv ⟨(ep_idx i).1, hself⟩).1 :=
        glueIndexedHalfTrees_apply_branch hTree hTree p q ep_idx eq_idx φ_gl i hself
      exact ⟨h_back_fwd, h_fwd_back,
        (rerootOrbit_mk_eq_iff_aut _ _).mpr ⟨g', (hbranch (i := .inl ())).trans (φ_pb.map_root _)⟩,
        (rerootOrbit_mk_eq_iff_aut _ _).mpr
          ⟨g', (hbranch (i := .inr (.inl ()))).trans (φ_fe.map_root _)⟩⟩
/-- Multiset invariance on non-redundant strongly connected complements: equal `rerootLabel`s imply
equal `vertexLabelMultiset`s. -/
theorem vertexLabelMultiset_eq_of_rerootLabel_eq
    [Finite V] [∀ a b : V, Finite (a ⟶ b)] {R : V}
    (hRoot : Quiver.IsRootedGraph V R) (hNS : Quiver.HasNoSinks V)
    (hNoIn : ∀ u : V, IsEmpty (u ⟶ R))
    (hsc : Quiver.IsStronglyConnected (Quiver.ComplSubquiver ({R} : Set V)))
    (hNR : Quiver.IsNonRedundant (Quiver.ComplSubquiver ({R} : Set V)))
    (hcoc : IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R))
    {v w : Quiver.ComplSubquiver ({R} : Set V)} (hl : rerootLabel R v.1 = rerootLabel R w.1) :
    vertexLabelMultiset R v = vertexLabelMultiset R w := by
  classical
  by_cases hvw : v = w; · subst hvw; rfl
  obtain ⟨e₀, d₀, π, hπ_tar, _, hswap⟩ := exists_swapped_edge_match hRoot hNoIn hNR hvw hl
  have hmem_pred_of_parent (u : Quiver.ComplSubquiver ({R} : Set V))
      (q₀ : Quiver.UnfoldingVertex R) (eq : q₀.target ⟶ u.1) :
      Quotient.mk'' q₀ ∈ predRerootLabel R u := by
    by_cases huq : q₀.target = R
    · rcases q₀ with ⟨tuq, _ | @⟨b, _, _, f⟩⟩
      · dsimp at eq; obtain ⟨⟨_, f_pred⟩⟩ := nonempty_costar_complRoot hNS hNoIn hsc u
        obtain ⟨q', hq', ⟨φ⟩⟩ :=
          exists_path_reroot_iso_of_shared_root_child hNoIn hsc hcoc eq f_pred
        rw [predRerootLabel_eq_of_hom hNoIn hsc hcoc f_pred]
        exact ⟨q', hq', (rerootOrbit_mk_eq_iff _ _).mpr
          ⟨(treeRerootRootEquiv (isDirectedTree_unfoldingVertex R)).symm.trans φ |>.symm⟩⟩
      · dsimp at huq; cases huq; exact ((hNoIn b).false f).elim
    · exact (predRerootLabel_eq_of_hom hNoIn hsc hcoc
        (u := ⟨q₀.target, Set.mem_singleton_iff.not.mpr huq⟩) eq).symm ▸ ⟨q₀, rfl, rfl⟩
  have hswap_lbl (u₁ u₂ : Quiver.ComplSubquiver ({R} : Set V)) (c₀ : Quiver.Star u₁.1)
      (hl₁₂ : rerootLabel R u₁.1 = rerootLabel R u₂.1)
      (hsw : ∀ (p₀ : Quiver.UnfoldingVertex R) (ep : p₀.target ⟶ u₁.1)
         (q₀ : Quiver.UnfoldingVertex R) (eq : q₀.target ⟶ u₂.1),
        (Quotient.mk'' ⟨u₁.1, p₀.path.cons ep⟩ : RerootOrbit R) =
          Quotient.mk'' ⟨u₂.1, q₀.path.cons eq⟩ →
        (Quotient.mk'' ⟨c₀.1, (p₀.path.cons ep).cons c₀.2⟩ : RerootOrbit R) = Quotient.mk'' q₀) :
      rerootLabel R c₀.1 = predRerootLabel R u₂ := by
    have hu₁ : u₁.1 ≠ R := Set.mem_singleton_iff.not.mp u₁.2
    have hu₂ : u₂.1 ≠ R := Set.mem_singleton_iff.not.mp u₂.2
    refine Set.Subset.antisymm (by
      rintro o ⟨p_ext, hp_ext, rfl⟩
      obtain ⟨⟨tu, pv_raw⟩, hpu, heq_ext⟩ :=
        exists_reroot_iso_ending_with_hom hNoIn hsc hcoc hu₁ c₀.2 p_ext hp_ext
      dsimp at hpu; cases hpu; obtain ⟨pp₀, ⟨ep, rfl⟩⟩ := pathSplitLast pv_raw hu₁
      obtain ⟨⟨tw, qw_raw⟩, htw, hqw⟩ : Quotient.mk'' (⟨u₁.1, pp₀.path.cons ep⟩ :
          Quiver.UnfoldingVertex R) ∈ rerootLabel R u₂.1 := by rw [← hl₁₂]; exact ⟨_, rfl, rfl⟩
      dsimp at htw; cases htw; obtain ⟨qp₀, ⟨eq, rfl⟩⟩ := pathSplitLast qw_raw hu₂
      rw [heq_ext, hsw pp₀ ep qp₀ eq hqw.symm]; exact hmem_pred_of_parent u₂ qp₀ eq) fun o ho ↦ by
      obtain ⟨⟨uwC, ew⟩⟩ := nonempty_costar_complRoot hNS hNoIn hsc u₂
      rw [predRerootLabel_eq_of_hom hNoIn hsc hcoc ew] at ho
      rcases ho with ⟨⟨tu, qp₀⟩, hq₀, rfl⟩; dsimp at hq₀; cases hq₀
      obtain ⟨⟨tv, pv_raw⟩, htv, hpv⟩ : Quotient.mk'' (⟨u₂.1, qp₀.cons ew⟩ :
          Quiver.UnfoldingVertex R) ∈ rerootLabel R u₁.1 := by rw [hl₁₂]; exact ⟨_, rfl, rfl⟩
      dsimp at htv; cases htv; obtain ⟨pp₀, ⟨ep, rfl⟩⟩ := pathSplitLast pv_raw hu₁
      exact ⟨⟨c₀.1, (pp₀.path.cons ep).cons c₀.2⟩, rfl, hsw pp₀ ep ⟨uwC.1, qp₀⟩ ew hpv⟩
  have h_e0_pw := hswap_lbl v w e₀ hl fun p₀ ep q₀ eq h ↦ (hswap p₀ ep q₀ eq h).2.2.2
  have h_d0_pv := hswap_lbl w v d₀ hl.symm
    fun q₀ eq p₀ ep h ↦ (hswap p₀ ep q₀ eq h.symm).2.2.1.symm
  let _ : Fintype (Quiver.Star v.1) := Fintype.ofFinite _
  let _ : Fintype (Quiver.Star w.1) := Fintype.ofFinite _
  rw [vertexLabelMultiset_def, vertexLabelMultiset_def, outTargetMultiset_eq_univ_map v.1,
    outTargetMultiset_eq_univ_map w.1, multiset_univ_split e₀, multiset_univ_split d₀]
  simp only [Multiset.map_add, Multiset.map_singleton, Multiset.map_map, Function.comp_def]
  have huniv : (Finset.univ : Finset { t : Quiver.Star w.1 // t ≠ d₀ }) =
      (Finset.univ : Finset { s : Quiver.Star v.1 // s ≠ e₀ }).map π.toEmbedding := by ext; simp
  have hrest : (Finset.univ : Finset { s : Quiver.Star v.1 // s ≠ e₀ }).val.map
      (fun x ↦ rerootLabel R x.1.1) =
    (Finset.univ : Finset { t : Quiver.Star w.1 // t ≠ d₀ }).val.map
      (fun x ↦ rerootLabel R x.1.1) := by
    rw [huniv, Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun s _ ↦ congrArg (rerootLabel R) (hπ_tar s).symm
  rw [hrest, h_e0_pw, h_d0_pv]; simp only [add_left_comm, add_comm]
/-- Distinct vertices sharing a reroot label have singleton reroot labels. -/
theorem subsingleton_rerootLabel_of_eq_of_ne [∀ u : V, Finite (Quiver.Star u)] {R : V}
    (hRoot : Quiver.IsRootedGraph V R) (hNoIn : ∀ u : V, IsEmpty (u ⟶ R))
    (hNR : Quiver.IsNonRedundant (Quiver.ComplSubquiver ({R} : Set V)))
    {v w : V} (hvw : v ≠ w) (hl : rerootLabel R v = rerootLabel R w) :
    (rerootLabel R v).Subsingleton := by
  by_cases hvR : v = R
  · subst hvR; rw [rerootLabel_root_eq_singleton hNoIn]; exact Set.subsingleton_singleton
  · by_cases hwR : w = R
    · subst hwR; rw [hl, rerootLabel_root_eq_singleton hNoIn]; exact Set.subsingleton_singleton
    · obtain ⟨_, d₀, _, _, _, hswap⟩ := exists_swapped_edge_match hRoot hNoIn hNR
        (v := ⟨v, Set.mem_singleton_iff.not.mpr hvR⟩) (w := ⟨w, Set.mem_singleton_iff.not.mpr hwR⟩)
        (fun h ↦ hvw (congrArg Subtype.val h)) hl
      rintro o₁ ⟨⟨tv₁, pv₁⟩, hp₁, rfl⟩ o₂ ⟨⟨tv₂, pv₂⟩, hp₂, rfl⟩
      dsimp at hp₁ hp₂; cases hp₁; cases hp₂
      obtain ⟨pp₁, ⟨ep₁, rfl⟩⟩ := pathSplitLast pv₁ hvR
      obtain ⟨pp₂, ⟨ep₂, rfl⟩⟩ := pathSplitLast pv₂ hvR
      obtain ⟨⟨tw₁, qw₁⟩, htw₁, hqw₁⟩ : Quotient.mk'' (⟨v, pp₁.path.cons ep₁⟩ :
          Quiver.UnfoldingVertex R) ∈ rerootLabel R w := by rw [← hl]; exact ⟨_, rfl, rfl⟩
      obtain ⟨⟨tw₂, qw₂⟩, htw₂, hqw₂⟩ : Quotient.mk'' (⟨v, pp₂.path.cons ep₂⟩ :
          Quiver.UnfoldingVertex R) ∈ rerootLabel R w := by rw [← hl]; exact ⟨_, rfl, rfl⟩
      dsimp at htw₁ htw₂; cases htw₁; cases htw₂
      obtain ⟨qp₁, ⟨eq₁, rfl⟩⟩ := pathSplitLast qw₁ hwR
      obtain ⟨qp₂, ⟨eq₂, rfl⟩⟩ := pathSplitLast qw₂ hwR
      obtain ⟨φ_back⟩ := Quotient.exact ((hswap pp₁ ep₁ qp₁ eq₁ hqw₁.symm).1.trans
        ((halfTreeQuot_fwd_eq_of_star_eq ⟨w, qp₁.path.cons eq₁⟩ ⟨w, qp₂.path.cons eq₂⟩
          d₀ d₀ rfl).trans (hswap pp₂ ep₂ qp₂ eq₂ hqw₂.symm).1.symm))
      exact (rerootOrbit_mk_eq_iff_aut ⟨v, pp₁.path.cons ep₁⟩ ⟨v, pp₂.path.cons ep₂⟩).mpr
        ⟨glueConsHalfTrees pp₁ pp₂ ep₁ ep₂ φ_back,
          glueConsHalfTrees_center pp₁ pp₂ ep₁ ep₂ φ_back⟩
/-- Forward propagation of singleton reroot labels along non-root arrows `e : u ⟶ z`. -/
theorem subsingleton_rerootLabel_of_hom [∀ a : V, Finite (Quiver.Star a)] {R : V}
    (hNoIn : ∀ a : V, IsEmpty (a ⟶ R))
    (hsc : Quiver.IsStronglyConnected (Quiver.ComplSubquiver ({R} : Set V)))
    (hcoc : IsCocompactRootedTree (Quiver.UnfoldingVertex R) (isDirectedTree_unfoldingVertex R))
    {u z : V} (hu : u ≠ R) (e : u ⟶ z) (hsub : (rerootLabel R u).Subsingleton) :
    (rerootLabel R z).Subsingleton := by
  rintro o₁ ⟨p₁_ext, hp₁_ext, rfl⟩ o₂ ⟨p₂_ext, hp₂_ext, rfl⟩
  obtain ⟨⟨tu₁, p₁⟩, htu₁, heq₁⟩ :=
    exists_reroot_iso_ending_with_hom hNoIn hsc hcoc hu e p₁_ext hp₁_ext
  obtain ⟨⟨tu₂, p₂⟩, htu₂, heq₂⟩ :=
    exists_reroot_iso_ending_with_hom hNoIn hsc hcoc hu e p₂_ext hp₂_ext
  dsimp at htu₁ htu₂; cases htu₁; cases htu₂
  have hp₁_len : 0 < p₁.length := by cases p₁ with | nil => exact (hu rfl).elim | cons _ _ => simp
  have hp₂_len : 0 < p₂.length := by cases p₂ with | nil => exact (hu rfl).elim | cons _ _ => simp
  obtain ⟨φ, hφ⟩ := exists_reroot_iso_fixing_subtree (p := ⟨u, p₁⟩) (q := ⟨u, p₂⟩) (v := u)
    hp₁_len hp₂_len rfl rfl ((rerootOrbit_mk_eq_iff _ _).mp
      (hsub ⟨⟨u, p₁⟩, rfl, rfl⟩ ⟨⟨u, p₂⟩, rfl, rfl⟩))
  let g := (unfoldingAutOfRerootIso φ).1
  have hstep : g ⟨z, p₁.cons e⟩ = ⟨z, p₂.cons e⟩ := by
    have h1 := hφ ⟨z, Quiver.Path.nil.cons e⟩
    dsimp only at h1
    rw [← unfoldingAutOfRerootIso_apply φ, unfoldingAppend_nil_cons,
      unfoldingAppend_nil_cons] at h1
    exact h1
  exact heq₁.trans (((rerootOrbit_mk_eq_iff_aut _ _).mpr ⟨g, hstep⟩).trans heq₂.symm)
end PredecessorAndMultiset

end Papers.arxiv_2507_07503
