module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodolfo E. Maza, "Continuity of Functions
   on Bare Representation of Graphs under Star Topology", arXiv:2507.13968 (v1),
   https://arxiv.org/abs/2507.13968. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Papers.arxiv_2507_13968.StarTopology
import Mathlib.Tactic.FinCases

/-!
# Continuous Maps Between Bare Representations of Graphs

This module formalizes continuous maps between bare representations $B(G) \to B(H)$ under the star
topology under standard Lean axioms, following Section 4 (Example 4.1 through Theorem 4.16) of
Rodolfo E. Maza, *Continuity of Functions on Bare Representation of Graphs under Star Topology*
(`arXiv:2507.13968v1`).

## Main declarations

* `continuous_preserves_incidence`, `continuous_bareRep_iff_preserves_incidence`:
  pointwise incidence-preservation criterion for continuity of `BareRep G → BareRep H`.
* `homBareMap`, `homBareContinuousMap`, `isoBareHomeomorph`, `IsVertexMap`, `IsEdgeMap`,
  `IsIncidenceMap`, `vertRestrict`, `CollapsesMonoEdges`, `IsFaithfulIncidenceMap`,
  `danglingIncidenceMapK2`, `isFaithfulIncidenceMap_iff_exists_hom`,
  `isIncidenceMap_and_forall_isIndepSet_iff_exists_hom`:
  homomorphism maps, incidence maps, dangling-edge counterexample on $K_2$, and characterizations.
* `weakHomBareMap`, `continuous_weakHomBareMap`, `isWeakHom_vertRestrict`,
  `eq_weakHomBareMap_of_collapsesMonoEdges`,
  `exists_continuous_surjective_k2_to_k1_and_isEmpty_hom`:
  continuous bare maps from weak homomorphisms, uniqueness, and $K_2 \to K_1$ separation.
* `vertexIdBareMap`, `continuous_vertexIdBareMap`, `surjective_vertexIdBareMap`,
  `isQuotientMap_vertexIdBareMap`, `fig2Graph`, `fig2GraphContractIso`, `IsVertexIdSeq`,
  `IsContractionMap`, `IsSubdivision`, `subdivideEdgeCollapseToEdgeMap`,
  `connected_of_continuous_surjective_bareRep`:
  vertex-identification quotient maps, contraction maps, subdivisions, and connectedness transfer.
* `modifyToVertexBareMap`, `exists_continuous_isVertexMap`,
  `exists_injective_continuous_k1_to_k2_not_isVertexMap`,
  `exists_injective_continuous_sum_not_isVertexMap`,
  `exists_injective_hom_of_injective_continuous_of_no_isolated`,
  `exists_injective_hom_of_injective_continuous_isVertexMap`, `isoOfBareHomeomorph`,
  `nonempty_iso_iff_nonempty_bareRep_homeomorph`,
  `IsContractionMap.preimage_vert_eq_induce_and_connected`:
  vertex-map modification, injective continuous maps, bare homeomorphisms, and contraction fibers.

## Source correspondence

Corresponds to Section 4 (`Main.tex`, lines 412–673):
Example 4.1 (`homBareMap`, `continuous_homBareMap`, `homBareContinuousMap`, `isoBareHomeomorph`),
Definition 4.2 & Remark 4.3 (`IsVertexMap`, `IsEdgeMap`, `IsIncidenceMap`, `CollapsesMonoEdges`,
`IsFaithfulIncidenceMap`, `danglingIncidenceMapK2`, `isFaithfulIncidenceMap_iff_exists_hom`),
Theorem 4.4 & Example 4.5 (`weakHomBareMap`, `continuous_weakHomBareMap`,
`eq_weakHomBareMap_of_collapsesMonoEdges`, `exists_continuous_surjective_k2_to_k1_and_isEmpty_hom`),
Definition 4.6, Figure 2, Theorem 4.7, Corollaries 4.8–4.9, Remarks 4.10–4.11 (`vertexIdBareMap`,
`continuous_vertexIdBareMap`, `surjective_vertexIdBareMap`, `isQuotientMap_vertexIdBareMap`,
`fig2Graph`, `fig2GraphContractIso`, `IsVertexIdSeq`, `IsContractionMap`, `IsSubdivision`,
`subdivideEdgeCollapseToEdgeMap`, `connected_of_continuous_surjective_bareRep`), and
Theorems 4.12–4.14, Corollary 4.15, Theorem 4.16 (`continuous_preserves_incidence`,
`modifyToVertexBareMap`, `exists_continuous_isVertexMap`,
`exists_injective_hom_of_injective_continuous_of_no_isolated`, `isoOfBareHomeomorph`,
`IsContractionMap.preimage_vert_eq_induce_and_connected`).
-/

public section

namespace Papers.arxiv_2507_13968

universe u v w

/-! ### Incidence Preservation Criterion for Continuity -/

section IncidenceCriterion

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- **Incidence Preservation Criterion**: if `f : BareRep G → BareRep H` is continuous and
`v ∈ e.1`, then `f (.vert v) = f (.edge e)` or `f (.vert v) = .vert w` and `f (.edge e) = .edge e'`
with `w ∈ e'.1`. -/
theorem continuous_preserves_incidence {f : BareRep G → BareRep H} (hf : Continuous f)
    {v : V} {e : G.edgeSet} (hve : v ∈ e.1) :
    f (.vert v) = f (.edge e) ∨
      ∃ (w : W) (e' : H.edgeSet), f (.vert v) = .vert w ∧ f (.edge e) = .edge e' ∧ w ∈ e'.1 := by
  have he_star : (.edge e : BareRep G) ∈ openStar G v := edge_mem_openStar_iff.mpr hve
  cases hfv : f (.vert v) with
  | vert w =>
    have hU : IsOpen (f ⁻¹' openStar H w) := (isOpen_openStar H w).preimage hf
    have hvU : (.vert v : BareRep G) ∈ f ⁻¹' openStar H w :=
      Set.mem_preimage.mpr (hfv.symm ▸ vert_mem_openStar_self H w)
    have heU : f (.edge e) ∈ openStar H w := isOpen_bareRep_iff.mp hU v hvU he_star
    cases hfe : f (.edge e) with
    | vert w' => exact Or.inl (congrArg BareRep.vert (vert_mem_openStar_iff.mp (hfe ▸ heU)).symm)
    | edge e' => exact Or.inr ⟨w, e', rfl, rfl, edge_mem_openStar_iff.mp (hfe ▸ heU)⟩
  | edge e' =>
    have hU : IsOpen (f ⁻¹' ({.edge e'} : Set (BareRep H))) :=
      (isOpen_singleton_edge H e').preimage hf
    exact Or.inl (isOpen_bareRep_iff.mp hU v hfv he_star).symm

/-- Continuity of `f : BareRep G → BareRep H` under the star topology is equivalent to pointwise
preservation or collapse of vertex-edge incidences. -/
theorem continuous_bareRep_iff_preserves_incidence {f : BareRep G → BareRep H} :
    Continuous f ↔
      ∀ (v : V) (e : G.edgeSet), v ∈ e.1 →
        (f (.vert v) = f (.edge e) ∨
          ∃ (w : W) (e' : H.edgeSet),
            f (.vert v) = .vert w ∧ f (.edge e) = .edge e' ∧ w ∈ e'.1) := by
  refine ⟨fun hf v e hve ↦ continuous_preserves_incidence hf hve, fun h ↦ ?_⟩
  rw [continuous_bareRep_iff_forall_openStar]; intro w
  rw [isOpen_bareRep_iff]; intro v hv x hxv
  cases x with
  | vert _ => exact (vert_mem_openStar_iff.mp hxv) ▸ hv
  | edge e =>
    change f (.edge e) ∈ openStar H w
    rcases h v e (edge_mem_openStar_iff.mp hxv) with hEq | ⟨w', e', hfv, hfe, hw'⟩
    · exact hEq ▸ hv
    · have hw_eq : w' = w := vert_mem_openStar_iff.mp (hfv ▸ Set.mem_preimage.mp hv)
      exact hfe.symm ▸ edge_mem_openStar_iff.mpr (hw_eq ▸ hw')

end IncidenceCriterion

/-! ### Graph Homomorphisms, Incidence Maps, and Dangling-Edge Counterexample -/

section HomomorphismMaps

variable {U V W : Type*}

/-- Map `BareRep G → BareRep H` induced by a graph homomorphism `f : G →g H`. -/
@[nolint defsWithUnderscore]
def homBareMap {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) : BareRep G → BareRep H
  | .vert v => .vert (f v)
  | .edge e => .edge ⟨Sym2.map f e.1, f.map_mem_edgeSet e.2⟩

/-- Definitional unfolding of `homBareMap`. -/
lemma homBareMap_def {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) (x : BareRep G) :
    homBareMap f x =
      match x with
      | .vert v => .vert (f v)
      | .edge e => .edge ⟨Sym2.map f e.1, f.map_mem_edgeSet e.2⟩ := by rfl

/-- Evaluation of `homBareMap f` on `.vert v`. -/
@[simp, grind =] lemma homBareMap_vert {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (v : V) : homBareMap f (.vert v) = .vert (f v) := by rfl

/-- Evaluation of `homBareMap f` on `.edge e`. -/
@[simp, grind =] lemma homBareMap_edge {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (e : G.edgeSet) :
    homBareMap f (.edge e) = .edge ⟨Sym2.map f e.1, f.map_mem_edgeSet e.2⟩ := by rfl

/-- `homBareMap` sends the identity graph homomorphism to `id`. -/
@[simp] lemma homBareMap_id (G : SimpleGraph V) :
    homBareMap (SimpleGraph.Hom.id : G →g G) = id := by ext x; cases x <;> simp

/-- `homBareMap` preserves composition of graph homomorphisms. -/
lemma homBareMap_comp {G : SimpleGraph U} {H : SimpleGraph V} {K : SimpleGraph W}
    (g : H →g K) (f : G →g H) :
    homBareMap (g.comp f) = homBareMap g ∘ homBareMap f := by
  ext x; cases x <;> simp [Sym2.map_map]

/-- Preimage of `openStar H w` under `homBareMap f`. -/
lemma preimage_openStar_homBareMap {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (w : W) :
    homBareMap f ⁻¹' openStar H w = ⋃ (v : V) (_ : f v = w), openStar G v := by
  ext x; simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
  cases x with
  | vert _ => simp [eq_comm]
  | edge e =>
    rcases e with ⟨e1, _⟩; induction e1 using Sym2.ind with | _ a b =>
    simp only [homBareMap_edge, edge_mem_openStar_iff, Sym2.map_mk, Sym2.mem_iff]
    exact ⟨by rintro (rfl | rfl) <;> [exact ⟨a, rfl, Or.inl rfl⟩; exact ⟨b, rfl, Or.inr rfl⟩],
      by rintro ⟨v, rfl, rfl | rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]⟩

/-- For injective `f : G →g H`, the preimage of `openStar H (f v)` under `homBareMap f` is
`openStar G v`. -/
lemma preimage_openStar_homBareMap_of_injective {G : SimpleGraph V} {H : SimpleGraph W}
    {f : G →g H} (hf : Function.Injective f) (v : V) :
    homBareMap f ⁻¹' openStar H (f v) = openStar G v := by
  rw [preimage_openStar_homBareMap]; ext x; simp [hf.eq_iff]

/-- Every graph homomorphism `f : G →g H` induces a continuous map `BareRep G → BareRep H`. -/
theorem continuous_homBareMap {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) :
    Continuous (homBareMap f) := by
  rw [continuous_bareRep_iff_forall_openStar]; intro w; rw [preimage_openStar_homBareMap]
  exact isOpen_iUnion fun v ↦ isOpen_iUnion fun _ ↦ isOpen_openStar G v

/-- Bundled continuous map `C(BareRep G, BareRep H)` induced by `f : G →g H`. -/
@[nolint defsWithUnderscore]
def homBareContinuousMap {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) :
    C(BareRep G, BareRep H) := ⟨homBareMap f, continuous_homBareMap f⟩

/-- Underlying function of `homBareContinuousMap f`. -/
@[simp] lemma coe_homBareContinuousMap {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) :
    ⇑(homBareContinuousMap f) = homBareMap f := by rfl

/-- Pointwise evaluation of `homBareContinuousMap f`. -/
@[simp] lemma homBareContinuousMap_apply {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    (x : BareRep G) : homBareContinuousMap f x = homBareMap f x := by rfl

/-- Homeomorphism `BareRep G ≃ₜ BareRep H` induced by a graph isomorphism `e : G ≃g H`. -/
@[nolint defsWithUnderscore]
def isoBareHomeomorph {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    BareRep G ≃ₜ BareRep H where
  toFun := homBareMap e.toHom
  invFun := homBareMap e.symm.toHom
  left_inv x := by
    have hcomp : e.symm.toHom.comp e.toHom = SimpleGraph.Hom.id := by
      ext v; exact e.symm_apply_apply v
    rw [← Function.comp_apply (f := homBareMap e.symm.toHom), ← homBareMap_comp, hcomp,
      homBareMap_id, id_eq]
  right_inv y := by
    have hcomp : e.toHom.comp e.symm.toHom = SimpleGraph.Hom.id := by
      ext w; exact e.apply_symm_apply w
    rw [← Function.comp_apply (f := homBareMap e.toHom), ← homBareMap_comp, hcomp,
      homBareMap_id, id_eq]
  continuous_toFun := continuous_homBareMap e.toHom
  continuous_invFun := continuous_homBareMap e.symm.toHom

/-- Forward evaluation of `isoBareHomeomorph e`. -/
@[simp] lemma isoBareHomeomorph_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (x : BareRep G) : isoBareHomeomorph e x = homBareMap e.toHom x := by rfl

/-- Inverse evaluation of `isoBareHomeomorph e`. -/
@[simp] lemma isoBareHomeomorph_symm_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (y : BareRep H) : (isoBareHomeomorph e).symm y = homBareMap e.symm.toHom y := by rfl

/-- `isoBareHomeomorph` sends `SimpleGraph.Iso.refl` to `id`. -/
@[simp] lemma coe_isoBareHomeomorph_refl (G : SimpleGraph V) :
    ⇑(isoBareHomeomorph (SimpleGraph.Iso.refl : G ≃g G)) = id := homBareMap_id G

/-- `isoBareHomeomorph` respects composition (`trans`) of graph isomorphisms. -/
lemma isoBareHomeomorph_trans {G : SimpleGraph U} {H : SimpleGraph V} {K : SimpleGraph W}
    (e₁ : G ≃g H) (e₂ : H ≃g K) :
    isoBareHomeomorph (e₁.trans e₂) = (isoBareHomeomorph e₁).trans (isoBareHomeomorph e₂) := by
  ext x
  change homBareMap (e₂.toHom.comp e₁.toHom) x = homBareMap e₂.toHom (homBareMap e₁.toHom x)
  rw [homBareMap_comp]; rfl

end HomomorphismMaps

section IncidenceMaps

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A map `f : BareRep G → BareRep H` is a **vertex map** if it sends vertices to vertices. -/
@[nolint defsWithUnderscore]
def IsVertexMap (f : BareRep G → BareRep H) : Prop := ∀ v : V, ∃ w : W, f (.vert v) = .vert w

/-- Definitional unfolding of `IsVertexMap`. -/
lemma isVertexMap_def (f : BareRep G → BareRep H) :
    IsVertexMap f = (∀ v : V, ∃ w : W, f (.vert v) = .vert w) := by rfl

/-- Characterization of `IsVertexMap`. -/
@[simp, grind =] lemma isVertexMap_iff {f : BareRep G → BareRep H} :
    IsVertexMap f ↔ ∀ v : V, ∃ w : W, f (.vert v) = .vert w := Iff.rfl

/-- `f` is a vertex map if and only if `f` maps `vertSet G` into `vertSet H`. -/
lemma isVertexMap_iff_mapsTo_vertSet {f : BareRep G → BareRep H} :
    IsVertexMap f ↔ Set.MapsTo f (vertSet G) (vertSet H) :=
  ⟨fun hf _ hx ↦ by
    rcases mem_vertSet_iff.mp hx with ⟨v, rfl⟩
    rcases hf v with ⟨w, hw⟩; exact hw ▸ vert_mem_vertSet w,
    fun hm v ↦ mem_vertSet_iff.mp (hm (vert_mem_vertSet v))⟩

/-- A map `f : BareRep G → BareRep H` is an **edge map** if it sends edges to edges. -/
@[nolint defsWithUnderscore] def IsEdgeMap (f : BareRep G → BareRep H) : Prop :=
  ∀ e : G.edgeSet, ∃ e' : H.edgeSet, f (.edge e) = .edge e'

/-- Definitional unfolding of `IsEdgeMap`. -/
lemma isEdgeMap_def (f : BareRep G → BareRep H) :
    IsEdgeMap f = (∀ e : G.edgeSet, ∃ e' : H.edgeSet, f (.edge e) = .edge e') := by rfl

/-- Characterization of `IsEdgeMap`. -/
@[simp, grind =] lemma isEdgeMap_iff {f : BareRep G → BareRep H} :
    IsEdgeMap f ↔ ∀ e : G.edgeSet, ∃ e' : H.edgeSet, f (.edge e) = .edge e' := Iff.rfl

/-- `f` is an edge map if and only if `f` maps `edgeRepSet G` into `edgeRepSet H`. -/
lemma isEdgeMap_iff_mapsTo_edgeRepSet {f : BareRep G → BareRep H} :
    IsEdgeMap f ↔ Set.MapsTo f (edgeRepSet G) (edgeRepSet H) :=
  ⟨fun hf _ hx ↦ by
    rcases mem_edgeRepSet_iff.mp hx with ⟨e, rfl⟩
    rcases hf e with ⟨e', he'⟩; exact he' ▸ edge_mem_edgeRepSet e',
    fun hm e ↦ mem_edgeRepSet_iff.mp (hm (edge_mem_edgeRepSet e))⟩

/-- An **incidence map** is a continuous map that is both a vertex map and an edge map. -/
@[nolint defsWithUnderscore] def IsIncidenceMap (f : BareRep G → BareRep H) : Prop :=
  Continuous f ∧ IsVertexMap f ∧ IsEdgeMap f

/-- Definitional unfolding of `IsIncidenceMap`. -/
lemma isIncidenceMap_def (f : BareRep G → BareRep H) :
    IsIncidenceMap f = (Continuous f ∧ IsVertexMap f ∧ IsEdgeMap f) := by rfl

/-- Characterization of `IsIncidenceMap`. -/
@[simp, grind =] lemma isIncidenceMap_iff {f : BareRep G → BareRep H} :
    IsIncidenceMap f ↔ Continuous f ∧ IsVertexMap f ∧ IsEdgeMap f := Iff.rfl

/-- Underlying vertex function `V → W` extracted from a vertex map `f : BareRep G → BareRep H`. -/
@[nolint defsWithUnderscore]
noncomputable def vertRestrict {f : BareRep G → BareRep H} (hf : IsVertexMap f) : V → W :=
  fun v ↦ (hf v).choose

/-- Embedding `vertRestrict hf v` into `BareRep H` recovers `f (.vert v)`. -/
@[simp, grind =] lemma vert_vertRestrict {f : BareRep G → BareRep H} (hf : IsVertexMap f) (v : V) :
    BareRep.vert (vertRestrict hf v) = f (.vert v) := (hf v).choose_spec.symm

/-- Every `homBareMap g` is a vertex map. -/
lemma isVertexMap_homBareMap (g : G →g H) : IsVertexMap (homBareMap g) := fun v ↦ ⟨g v, rfl⟩

/-- Every `homBareMap g` is an edge map. -/
lemma isEdgeMap_homBareMap (g : G →g H) : IsEdgeMap (homBareMap g) :=
  fun e ↦ ⟨⟨Sym2.map g e.1, g.map_mem_edgeSet e.2⟩, rfl⟩

/-- Restricting `homBareMap g` to vertices recovers `⇑g`. -/
@[simp] lemma vertRestrict_homBareMap (g : G →g H) (hg : IsVertexMap (homBareMap g)) :
    vertRestrict hg = ⇑g := by ext v; exact BareRep.vert.inj (vert_vertRestrict hg v)

/-- `f` **collapses monochromatic edges** if edges between equally mapped vertices map to that
common vertex image. -/
@[nolint defsWithUnderscore] def CollapsesMonoEdges (f : BareRep G → BareRep H) : Prop :=
  ∀ ⦃u v : V⦄ (h : G.Adj u v), f (.vert u) = f (.vert v) → f (.edge ⟨s(u, v), h⟩) = f (.vert u)

/-- Definitional unfolding of `CollapsesMonoEdges`. -/
lemma collapsesMonoEdges_def (f : BareRep G → BareRep H) :
    CollapsesMonoEdges f =
      (∀ ⦃u v : V⦄ (h : G.Adj u v),
        f (.vert u) = f (.vert v) → f (.edge ⟨s(u, v), h⟩) = f (.vert u)) := by rfl

/-- Characterization of `CollapsesMonoEdges`. -/
@[simp, grind =] lemma collapsesMonoEdges_iff {f : BareRep G → BareRep H} :
    CollapsesMonoEdges f ↔
      ∀ ⦃u v : V⦄ (h : G.Adj u v),
        f (.vert u) = f (.vert v) → f (.edge ⟨s(u, v), h⟩) = f (.vert u) := Iff.rfl

/-- A **faithful incidence map** is an incidence map that collapses monochromatic edges. -/
@[nolint defsWithUnderscore] def IsFaithfulIncidenceMap (f : BareRep G → BareRep H) : Prop :=
  IsIncidenceMap f ∧ CollapsesMonoEdges f

/-- Definitional unfolding of `IsFaithfulIncidenceMap`. -/
lemma isFaithfulIncidenceMap_def (f : BareRep G → BareRep H) :
    IsFaithfulIncidenceMap f = (IsIncidenceMap f ∧ CollapsesMonoEdges f) := by rfl

/-- Characterization of `IsFaithfulIncidenceMap`. -/
@[simp, grind =] lemma isFaithfulIncidenceMap_iff {f : BareRep G → BareRep H} :
    IsFaithfulIncidenceMap f ↔ IsIncidenceMap f ∧ CollapsesMonoEdges f := Iff.rfl

/-- An incidence map is faithful if and only if no two adjacent vertices have the same image. -/
lemma isFaithfulIncidenceMap_iff_adj_ne {f : BareRep G → BareRep H} :
    IsFaithfulIncidenceMap f ↔
      IsIncidenceMap f ∧ ∀ ⦃u v : V⦄, G.Adj u v → f (.vert u) ≠ f (.vert v) := by
  refine ⟨fun ⟨hinc, hcol⟩ ↦ ⟨hinc, fun u v hadj heq ↦ ?_⟩,
    fun ⟨hinc, hne⟩ ↦ ⟨hinc, fun u v hadj heq ↦ False.elim (hne hadj heq)⟩⟩
  have hedge_eq := hcol hadj heq
  rcases hinc.2.1 u with ⟨w, hw⟩; rcases hinc.2.2 ⟨s(u, v), hadj⟩ with ⟨e', he'⟩
  rw [hw, he'] at hedge_eq; cases hedge_eq

/-- Every graph homomorphism `g : G →g H` induces an incidence map `homBareMap g`. -/
theorem isIncidenceMap_homBareMap (g : G →g H) : IsIncidenceMap (homBareMap g) :=
  ⟨continuous_homBareMap g, isVertexMap_homBareMap g, isEdgeMap_homBareMap g⟩

/-- Every graph homomorphism `g : G →g H` induces a faithful incidence map `homBareMap g`. -/
theorem isFaithfulIncidenceMap_homBareMap (g : G →g H) : IsFaithfulIncidenceMap (homBareMap g) :=
  isFaithfulIncidenceMap_iff_adj_ne.mpr
    ⟨isIncidenceMap_homBareMap g, fun _ _ hadj heq ↦ (g.map_adj hadj).ne (BareRep.vert.inj heq)⟩

/-- Dangling-edge incidence map on $K_2$, sending both vertices to `.vert 0` and the edge to
`.edge ⟨s(0, 1), _⟩`. -/
@[expose, nolint defsWithUnderscore] def danglingIncidenceMapK2 :
    BareRep (SimpleGraph.completeGraph (Fin 2)) → BareRep (SimpleGraph.completeGraph (Fin 2))
  | .vert _ => .vert 0
  | .edge _ => .edge ⟨s(0, 1), by decide⟩

/-- `danglingIncidenceMapK2` is an incidence map. -/
theorem isIncidenceMap_danglingIncidenceMapK2 : IsIncidenceMap danglingIncidenceMapK2 := by
  refine ⟨?_, fun _ ↦ ⟨0, rfl⟩, fun _ ↦ ⟨⟨s(0, 1), by decide⟩, rfl⟩⟩
  rw [continuous_bareRep_iff_preserves_incidence]
  exact fun _ _ _ ↦ Or.inr ⟨0, ⟨s(0, 1), by decide⟩, rfl, rfl, Sym2.mem_mk_left 0 1⟩

/-- The vertex fiber of `.vert 0` under `danglingIncidenceMapK2` is not independent in $K_2$. -/
theorem not_isIndepSet_preimage_danglingIncidenceMapK2 :
    ¬ (SimpleGraph.completeGraph (Fin 2)).IsIndepSet
        {u : Fin 2 | danglingIncidenceMapK2 (.vert u) = .vert 0} :=
  fun hind ↦ hind (x := 0) rfl (y := 1) rfl (by decide) (by decide)

/-- `danglingIncidenceMapK2` is not induced on vertices by any homomorphism $K_2 \to_g K_2$. -/
theorem not_exists_hom_danglingIncidenceMapK2 :
    ¬ ∃ g : SimpleGraph.completeGraph (Fin 2) →g SimpleGraph.completeGraph (Fin 2),
        ∀ u, danglingIncidenceMapK2 (.vert u) = .vert (g u) := by
  rintro ⟨g, hg⟩
  have h01 : g 0 = g 1 := (BareRep.vert.inj (hg 0).symm).trans (BareRep.vert.inj (hg 1))
  exact (g.map_adj (by decide : (SimpleGraph.completeGraph (Fin 2)).Adj 0 1)).ne h01

/-- `danglingIncidenceMapK2` is not surjective on `BareRep (completeGraph (Fin 2))`. -/
theorem not_surjective_danglingIncidenceMapK2 :
    ¬ Function.Surjective danglingIncidenceMapK2 := by
  intro hsurj; rcases hsurj (.vert 1) with ⟨x, hx⟩; cases x <;> simp [danglingIncidenceMapK2] at hx

/-- Under a faithful incidence map, every vertex fiber is an independent set in `G`. -/
theorem IsFaithfulIncidenceMap.isIndepSet_vert_fiber {f : BareRep G → BareRep H}
    (hf : IsFaithfulIncidenceMap f) (w : W) : G.IsIndepSet {u : V | f (.vert u) = .vert w} :=
  fun _ hu _ hv _ hadj ↦ (isFaithfulIncidenceMap_iff_adj_ne.mp hf).2 hadj (hu.trans hv.symm)

private lemma edge_image_eq_of_continuous_isVertexMap_ne {f : BareRep G → BareRep H}
    (hcont : Continuous f) (hvert : IsVertexMap f) {u v : V} (hadj : G.Adj u v)
    (hne : vertRestrict hvert u ≠ vertRestrict hvert v) :
    ∃ hadj' : H.Adj (vertRestrict hvert u) (vertRestrict hvert v),
      f (.edge ⟨s(u, v), hadj⟩) =
        .edge ⟨s(vertRestrict hvert u, vertRestrict hvert v), H.mem_edgeSet.mpr hadj'⟩ := by
  let e : G.edgeSet := ⟨s(u, v), hadj⟩
  have hu_inc := continuous_preserves_incidence hcont (e := e) (Sym2.mem_mk_left u v)
  have hv_inc := continuous_preserves_incidence hcont (e := e) (Sym2.mem_mk_right u v)
  cases hfe : f (.edge e) with
  | vert w =>
    rw [hfe, ← vert_vertRestrict hvert u] at hu_inc
    rw [hfe, ← vert_vertRestrict hvert v] at hv_inc
    have huw := hu_inc.elim BareRep.vert.inj fun ⟨_, _, _, h2, _⟩ ↦ nomatch h2
    have hvw := hv_inc.elim BareRep.vert.inj fun ⟨_, _, _, h2, _⟩ ↦ nomatch h2
    exact False.elim (hne (huw.trans hvw.symm))
  | edge e' =>
    rw [hfe, ← vert_vertRestrict hvert u] at hu_inc
    rw [hfe, ← vert_vertRestrict hvert v] at hv_inc
    have hu_mem : vertRestrict hvert u ∈ e'.1 :=
      hu_inc.elim (fun h ↦ nomatch h) fun ⟨_, _, hw₁, he₁, hm⟩ ↦
        (BareRep.vert.inj hw₁).symm ▸ (BareRep.edge.inj he₁) ▸ hm
    have hv_mem : vertRestrict hvert v ∈ e'.1 :=
      hv_inc.elim (fun h ↦ nomatch h) fun ⟨_, _, hw₂, he₂, hm⟩ ↦
        (BareRep.vert.inj hw₂).symm ▸ (BareRep.edge.inj he₂) ▸ hm
    rcases e' with ⟨e1, he1⟩; induction e1 using Sym2.ind with | _ a b =>
    have hpair : s(vertRestrict hvert u, vertRestrict hvert v) = s(a, b) := by
      rcases Sym2.mem_iff.mp hu_mem with h1 | h1 <;> rcases Sym2.mem_iff.mp hv_mem with h2 | h2
      · exact False.elim (hne (h1.trans h2.symm))
      · rw [h1, h2]
      · rw [h1, h2, Sym2.eq_swap]
      · exact False.elim (hne (h1.trans h2.symm))
    exact ⟨H.mem_edgeSet.mp (hpair.symm ▸ he1), congrArg BareRep.edge (Subtype.ext hpair.symm)⟩

/-- `f` is a faithful incidence map if and only if `f = homBareMap g` for some `g : G →g H`. -/
theorem isFaithfulIncidenceMap_iff_exists_hom {f : BareRep G → BareRep H} :
    IsFaithfulIncidenceMap f ↔ ∃ g : G →g H, f = homBareMap g := by
  refine ⟨fun hf ↦ ?_, by rintro ⟨g, rfl⟩; exact isFaithfulIncidenceMap_homBareMap g⟩
  rcases isFaithfulIncidenceMap_iff_adj_ne.mp hf with ⟨⟨hcont, hvert, _⟩, hne⟩
  have hne' : ∀ {u v : V}, G.Adj u v → vertRestrict hvert u ≠ vertRestrict hvert v := by
    intro u v hadj heq; apply hne hadj
    rw [← vert_vertRestrict hvert u, ← vert_vertRestrict hvert v, heq]
  let g : G →g H :=
    ⟨vertRestrict hvert, fun hadj ↦
      (edge_image_eq_of_continuous_isVertexMap_ne hcont hvert hadj (hne' hadj)).1⟩
  refine ⟨g, ?_⟩
  ext x; cases x with
  | vert u => exact (vert_vertRestrict hvert u).symm
  | edge e =>
    rcases e with ⟨e1, he1⟩; induction e1 using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeSet.mp he1
    rcases edge_image_eq_of_continuous_isVertexMap_ne hcont hvert hadj (hne' hadj) with ⟨_, hfe⟩
    exact hfe.trans (congrArg BareRep.edge (Subtype.ext (Sym2.map_mk g u v).symm))

/-- An incidence map has independent vertex fibers if and only if it is induced by a graph
homomorphism `g : G →g H`. -/
theorem isIncidenceMap_and_forall_isIndepSet_iff_exists_hom {f : BareRep G → BareRep H} :
    (IsIncidenceMap f ∧ ∀ w : W, G.IsIndepSet {u : V | f (.vert u) = .vert w}) ↔
      ∃ g : G →g H, f = homBareMap g := by
  rw [← isFaithfulIncidenceMap_iff_exists_hom]
  refine ⟨fun ⟨hinc, hind⟩ ↦ isFaithfulIncidenceMap_iff_adj_ne.mpr ⟨hinc, fun u v hadj heq ↦ ?_⟩,
    fun hf ↦ ⟨hf.1, hf.isIndepSet_vert_fiber⟩⟩
  rcases hinc.2.1 v with ⟨w, hw⟩; exact hind w (heq.trans hw) hw hadj.ne hadj

end IncidenceMaps

/-! ### Weak Graph Homomorphisms and Continuous Vertex Maps -/

section WeakHomomorphisms

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma weakHom_map_mem_edgeSet_of_not_isDiag {f : V → W} (hf : IsWeakHom G H f)
    {e : Sym2 V} (he : e ∈ G.edgeSet) (hnd : ¬ (Sym2.map f e).IsDiag) :
    Sym2.map f e ∈ H.edgeSet := by
  induction e using Sym2.ind with | _ u v =>
  rw [Sym2.map_mk, H.mem_edgeSet]; rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at hnd
  exact (isWeakHom_iff.mp hf (G.mem_edgeSet.mp he)).resolve_left hnd

/-- Continuous vertex map `BareRep G → BareRep H` induced by `hf : IsWeakHom G H f`, collapsing
monochromatic edges to their shared vertex image. -/
@[nolint defsWithUnderscore]
noncomputable def weakHomBareMap {f : V → W} (hf : IsWeakHom G H f) : BareRep G → BareRep H
  | .vert u => .vert (f u)
  | .edge e =>
    let _ := Classical.propDecidable (Sym2.map f e.1).IsDiag
    if hd : (Sym2.map f e.1).IsDiag then .vert ((Sym2.map f e.1).diagElem hd)
    else .edge ⟨Sym2.map f e.1, by exact weakHom_map_mem_edgeSet_of_not_isDiag hf e.2 hd⟩

/-- Evaluation of `weakHomBareMap hf` on `.vert u`. -/
@[simp, grind =] lemma weakHomBareMap_vert {f : V → W} (hf : IsWeakHom G H f) (u : V) :
    weakHomBareMap hf (.vert u) = .vert (f u) := by rfl

/-- Evaluation of `weakHomBareMap hf` on a monochromatic edge (`f u = f v`). -/
lemma weakHomBareMap_edge_of_eq {f : V → W} (hf : IsWeakHom G H f) {u v : V}
    (hadj : G.Adj u v) (heq : f u = f v) :
    weakHomBareMap hf (.edge ⟨s(u, v), hadj⟩) = .vert (f u) := by
  have hd : s(f u, f v).IsDiag := Sym2.mk_isDiag_iff.mpr heq
  dsimp [weakHomBareMap]; exact dite_eq_left hd

/-- Evaluation of `weakHomBareMap hf` on a non-monochromatic edge (`f u ≠ f v`). -/
lemma weakHomBareMap_edge_of_ne {f : V → W} (hf : IsWeakHom G H f) {u v : V}
    (hadj : G.Adj u v) (hne : f u ≠ f v) :
    weakHomBareMap hf (.edge ⟨s(u, v), hadj⟩) =
      .edge ⟨s(f u, f v), (isWeakHom_iff.mp hf hadj).resolve_left hne⟩ := by
  have hnd : ¬ s(f u, f v).IsDiag := Sym2.mk_isDiag_iff.not.mpr hne
  dsimp [weakHomBareMap]; exact dite_eq_right hnd

/-- Every `weakHomBareMap hf` is a vertex map. -/
lemma isVertexMap_weakHomBareMap {f : V → W} (hf : IsWeakHom G H f) :
    IsVertexMap (weakHomBareMap hf) := fun u ↦ ⟨f u, rfl⟩

/-- Every `weakHomBareMap hf` collapses monochromatic edges. -/
lemma collapsesMonoEdges_weakHomBareMap {f : V → W} (hf : IsWeakHom G H f) :
    CollapsesMonoEdges (weakHomBareMap hf) :=
  fun _ _ hadj heq ↦ weakHomBareMap_edge_of_eq hf hadj (BareRep.vert.inj heq)

/-- Preimage of `openStar H w` under `weakHomBareMap hf`. -/
lemma preimage_openStar_weakHomBareMap {f : V → W} (hf : IsWeakHom G H f) (w : W) :
    weakHomBareMap hf ⁻¹' openStar H w = ⋃ (u : V) (_ : f u = w), openStar G u := by
  classical
  ext x; simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
  cases x with
  | vert _ => simp [eq_comm]
  | edge e =>
    rcases e with ⟨e1, he1⟩; induction e1 using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := G.mem_edgeSet.mp he1
    by_cases heq : f a = f b
    · change weakHomBareMap hf (.edge ⟨s(a, b), hab⟩) ∈ openStar H w ↔ _
      rw [weakHomBareMap_edge_of_eq hf hab heq]
      simp only [vert_mem_openStar_iff, edge_mem_openStar_iff, Sym2.mem_iff]
      exact ⟨fun h ↦ ⟨a, h, Or.inl rfl⟩, by rintro ⟨_, rfl, rfl | rfl⟩ <;> [rfl; exact heq]⟩
    · change weakHomBareMap hf (.edge ⟨s(a, b), hab⟩) ∈ openStar H w ↔ _
      rw [weakHomBareMap_edge_of_ne hf hab heq]
      simp only [edge_mem_openStar_iff, Sym2.mem_iff]
      exact ⟨by rintro (rfl | rfl) <;> [exact ⟨a, rfl, Or.inl rfl⟩; exact ⟨b, rfl, Or.inr rfl⟩],
        by rintro ⟨_, rfl, rfl | rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]⟩

/-- **Continuity of Weak Homomorphism Maps**: `weakHomBareMap hf` is continuous for every
`hf : IsWeakHom G H f`. -/
theorem continuous_weakHomBareMap {f : V → W} (hf : IsWeakHom G H f) :
    Continuous (weakHomBareMap hf) := by
  rw [continuous_bareRep_iff_forall_openStar]; intro w; rw [preimage_openStar_weakHomBareMap hf w]
  exact isOpen_iUnion fun u ↦ isOpen_iUnion fun _ ↦ isOpen_openStar G u

/-- The vertex restriction of any continuous vertex map is a weak graph homomorphism. -/
theorem isWeakHom_vertRestrict {g : BareRep G → BareRep H}
    (hg_cont : Continuous g) (hg_vert : IsVertexMap g) :
    IsWeakHom G H (vertRestrict hg_vert) := by
  classical
  rw [isWeakHom_iff]; intro u v hadj
  by_cases heq : vertRestrict hg_vert u = vertRestrict hg_vert v
  · exact Or.inl heq
  · exact Or.inr (edge_image_eq_of_continuous_isVertexMap_ne hg_cont hg_vert hadj heq).1

/-- Any continuous vertex map collapsing monochromatic edges equals `weakHomBareMap` of its vertex
restriction. -/
theorem eq_weakHomBareMap_of_collapsesMonoEdges {g : BareRep G → BareRep H}
    (hg_cont : Continuous g) (hg_vert : IsVertexMap g) (hg_col : CollapsesMonoEdges g) :
    g = weakHomBareMap (isWeakHom_vertRestrict hg_cont hg_vert) := by
  classical
  ext x; cases x with
  | vert u => exact (vert_vertRestrict hg_vert u).symm
  | edge e =>
    rcases e with ⟨e1, he1⟩; induction e1 using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeSet.mp he1
    by_cases heq : vertRestrict hg_vert u = vertRestrict hg_vert v
    · have hg_uv : g (.vert u) = g (.vert v) := by
        rw [← vert_vertRestrict hg_vert u, ← vert_vertRestrict hg_vert v, heq]
      change g (.edge ⟨s(u, v), hadj⟩) =
        weakHomBareMap (isWeakHom_vertRestrict hg_cont hg_vert) (.edge ⟨s(u, v), hadj⟩)
      rw [hg_col hadj hg_uv, weakHomBareMap_edge_of_eq _ hadj heq, vert_vertRestrict]
    · rcases edge_image_eq_of_continuous_isVertexMap_ne hg_cont hg_vert hadj heq with ⟨_, hge⟩
      change g (.edge ⟨s(u, v), hadj⟩) =
        weakHomBareMap (isWeakHom_vertRestrict hg_cont hg_vert) (.edge ⟨s(u, v), hadj⟩)
      exact hge.trans (weakHomBareMap_edge_of_ne _ hadj heq).symm

private lemma eq_of_continuous_isVertexMap_collapsesMonoEdges {f₁ f₂ : BareRep G → BareRep H}
    (hc₁ : Continuous f₁) (hv₁ : IsVertexMap f₁) (hm₁ : CollapsesMonoEdges f₁)
    (hc₂ : Continuous f₂) (hv₂ : IsVertexMap f₂) (hm₂ : CollapsesMonoEdges f₂)
    (hvert : ∀ u : V, f₁ (.vert u) = f₂ (.vert u)) : f₁ = f₂ := by
  have hvr : vertRestrict hv₁ = vertRestrict hv₂ := by
    ext u; apply BareRep.vert.inj; rw [vert_vertRestrict, vert_vertRestrict, hvert]
  rw [eq_weakHomBareMap_of_collapsesMonoEdges hc₁ hv₁ hm₁,
    eq_weakHomBareMap_of_collapsesMonoEdges hc₂ hv₂ hm₂]
  congr 1

/-- On a strong graph homomorphism `g : G →g H`, `weakHomBareMap` agrees with `homBareMap g`. -/
lemma weakHomBareMap_of_hom (g : G →g H) : weakHomBareMap (isWeakHom_of_hom g) = homBareMap g :=
  eq_of_continuous_isVertexMap_collapsesMonoEdges (continuous_weakHomBareMap _)
    (isVertexMap_weakHomBareMap _) (collapsesMonoEdges_weakHomBareMap _)
    (continuous_homBareMap g) (isVertexMap_homBareMap g) (isFaithfulIncidenceMap_homBareMap g).2
    (fun _ ↦ rfl)

/-- There exists a continuous surjection `BareRep (completeGraph (Fin 2)) →
BareRep (completeGraph (Fin 1))`, whereas `completeGraph (Fin 2) →g completeGraph (Fin 1)` is
empty. -/
theorem exists_continuous_surjective_k2_to_k1_and_isEmpty_hom :
    (∃ f : BareRep (SimpleGraph.completeGraph (Fin 2)) →
        BareRep (SimpleGraph.completeGraph (Fin 1)),
      Continuous f ∧ Function.Surjective f) ∧
    IsEmpty (SimpleGraph.completeGraph (Fin 2) →g SimpleGraph.completeGraph (Fin 1)) := by
  refine ⟨⟨fun _ ↦ .vert 0, continuous_const, ?_⟩,
    ⟨fun g ↦ (g.map_adj (by decide : (SimpleGraph.completeGraph (Fin 2)).Adj 0 1)).ne
      (Subsingleton.elim _ _)⟩⟩
  rintro (w | ⟨e1, he1⟩)
  · exact ⟨.vert 0, congrArg BareRep.vert (Subsingleton.elim 0 w)⟩
  · induction e1 using Sym2.ind with | _ a b =>
    exact (((SimpleGraph.completeGraph (Fin 1)).mem_edgeSet.mp he1).ne (Subsingleton.elim a b)).elim

end WeakHomomorphisms

/-! ### Vertex-Identification, Edge Contractions, and Subdivisions -/

section VertexIdentificationAndContractions

variable {V : Type*}

/-- The quotient projection `SimpleGraph.contractProj s(u, v)` onto `G.contractEdge s(u, v)` is a
weak graph homomorphism. -/
theorem isWeakHom_contractProj (G : SimpleGraph V) (u v : V) :
    IsWeakHom G (G.contractEdge s(u, v)) (SimpleGraph.contractProj s(u, v)) := by
  classical
  rw [isWeakHom_iff]; intro x y hxy
  exact if heq : SimpleGraph.contractProj s(u, v) x = SimpleGraph.contractProj s(u, v) y then
    Or.inl heq
  else Or.inr (SimpleGraph.contractEdge_adj_iff.mpr ⟨heq, x, y, hxy, rfl, rfl⟩)

/-- The **vertex-identification map** `φ_{u,v} : BareRep G → BareRep (G.contractEdge s(u, v))`
identifying `u` and `v` in `G` (an **edge contraction map** when `G.Adj u v`). -/
@[nolint defsWithUnderscore] noncomputable def vertexIdBareMap (G : SimpleGraph V) (u v : V) :
    BareRep G → BareRep (G.contractEdge s(u, v)) :=
  weakHomBareMap (isWeakHom_contractProj G u v)

/-- Definitional unfolding of `vertexIdBareMap`. -/
lemma vertexIdBareMap_def (G : SimpleGraph V) (u v : V) :
    vertexIdBareMap G u v = weakHomBareMap (isWeakHom_contractProj G u v) := by rfl

/-- Evaluation of `vertexIdBareMap G u v` on `.vert x`. -/
@[simp, grind =] lemma vertexIdBareMap_vert (G : SimpleGraph V) (u v x : V) :
    vertexIdBareMap G u v (.vert x) = .vert (SimpleGraph.contractProj s(u, v) x) := by rfl

/-- When `s(x, y) = s(u, v)`, `vertexIdBareMap G u v` collapses `.edge ⟨s(x, y), hadj⟩` to
`.vert (SimpleGraph.contractProj s(u, v) u)`. -/
lemma vertexIdBareMap_edge_self {G : SimpleGraph V} {u v x y : V} (hadj : G.Adj x y)
    (heq : s(x, y) = s(u, v)) :
    vertexIdBareMap G u v (.edge ⟨s(x, y), hadj⟩) =
      .vert (SimpleGraph.contractProj s(u, v) u) := by
  have hxy := SimpleGraph.contractProj_eq_iff.mpr (Or.inr heq)
  have hxu : SimpleGraph.contractProj s(u, v) x = SimpleGraph.contractProj s(u, v) u :=
    (Sym2.eq_iff.mp heq).elim (fun ⟨h, _⟩ ↦ h ▸ rfl) fun ⟨h, _⟩ ↦
      h ▸ SimpleGraph.contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)
  rw [vertexIdBareMap, weakHomBareMap_edge_of_eq _ hadj hxy, hxu]

/-- When `s(x, y) ≠ s(u, v)`, `vertexIdBareMap G u v` projects `.edge ⟨s(x, y), hadj⟩` to the
corresponding edge in `G.contractEdge s(u, v)`. -/
lemma vertexIdBareMap_edge_of_ne {G : SimpleGraph V} {u v x y : V} (hadj : G.Adj x y)
    (hne : s(x, y) ≠ s(u, v)) :
    vertexIdBareMap G u v (.edge ⟨s(x, y), hadj⟩) =
      .edge ⟨s(SimpleGraph.contractProj s(u, v) x, SimpleGraph.contractProj s(u, v) y),
        SimpleGraph.contractEdge_adj_iff.mpr
          ⟨fun hp ↦ hne ((SimpleGraph.contractProj_eq_iff.mp hp).resolve_left hadj.ne),
            x, y, hadj, rfl, rfl⟩⟩ :=
  weakHomBareMap_edge_of_ne (isWeakHom_contractProj G u v) hadj
    fun hp ↦ hne ((SimpleGraph.contractProj_eq_iff.mp hp).resolve_left hadj.ne)

/-- For `x ≠ u` and `x ≠ v`, the preimage under `vertexIdBareMap G u v` of the open star at
`contractProj s(u, v) x` is `openStar G x`. -/
theorem preimage_openStar_vertexIdBareMap_of_ne {G : SimpleGraph V} {u v x : V}
    (hxu : x ≠ u) (hxv : x ≠ v) :
    vertexIdBareMap G u v ⁻¹'
        openStar (G.contractEdge s(u, v)) (SimpleGraph.contractProj s(u, v) x) = openStar G x := by
  rw [vertexIdBareMap, preimage_openStar_weakHomBareMap]
  have hfiber : ∀ y : V,
      SimpleGraph.contractProj s(u, v) y = SimpleGraph.contractProj s(u, v) x ↔ y = x := fun y ↦ by
    rw [SimpleGraph.contractProj_eq_iff]
    refine ⟨fun h ↦ h.elim id fun hpair ↦ ?_, Or.inl⟩
    rcases Sym2.eq_iff.mp hpair with ⟨_, hxv'⟩ | ⟨_, hxu'⟩ <;>
      [exact (hxv hxv').elim; exact (hxu hxu').elim]
  ext z; simp [hfiber]

/-- The preimage under `vertexIdBareMap G u v` of the open star at `contractProj s(u, v) u` is
`openStar G u ∪ openStar G v`. -/
theorem preimage_openStar_vertexIdBareMap_merged (G : SimpleGraph V) (u v : V) :
    vertexIdBareMap G u v ⁻¹'
        openStar (G.contractEdge s(u, v)) (SimpleGraph.contractProj s(u, v) u) =
      openStar G u ∪ openStar G v := by
  rw [vertexIdBareMap, preimage_openStar_weakHomBareMap]
  have hfiber : ∀ y : V,
      SimpleGraph.contractProj s(u, v) y = SimpleGraph.contractProj s(u, v) u ↔
        y = u ∨ y = v := fun y ↦ by
    rw [SimpleGraph.contractProj_eq_iff]
    refine ⟨fun h ↦ h.elim Or.inl fun hpair ↦ ?_,
      by rintro (rfl | rfl) <;> [exact Or.inl rfl; exact Or.inr Sym2.eq_swap]⟩
    rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
  ext z; simp only [Set.mem_iUnion, exists_prop, Set.mem_union, hfiber]
  exact ⟨by rintro ⟨_, rfl | rfl, hz⟩ <;> [exact Or.inl hz; exact Or.inr hz],
    by rintro (hz | hz) <;> [exact ⟨u, Or.inl rfl, hz⟩; exact ⟨v, Or.inr rfl, hz⟩]⟩

/-- **Continuity of Vertex-Identification**: `vertexIdBareMap G u v` is continuous. -/
theorem continuous_vertexIdBareMap (G : SimpleGraph V) (u v : V) :
    Continuous (vertexIdBareMap G u v) :=
  continuous_weakHomBareMap (isWeakHom_contractProj G u v)

/-- **Surjectivity of Vertex-Identification**: `vertexIdBareMap G u v` is surjective. -/
theorem surjective_vertexIdBareMap (G : SimpleGraph V) (u v : V) :
    Function.Surjective (vertexIdBareMap G u v) := by
  rintro (c | ⟨e1, he1⟩)
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep c; exact ⟨.vert x, rfl⟩
  · induction e1 using Sym2.ind with | _ c₁ c₂ =>
    obtain ⟨hcne, x, y, hxy, rfl, rfl⟩ :=
      SimpleGraph.contractEdge_adj_iff.mp ((G.contractEdge s(u, v)).mem_edgeSet.mp he1)
    exact ⟨.edge ⟨s(x, y), hxy⟩, vertexIdBareMap_edge_of_ne hxy
      fun heq ↦ hcne (SimpleGraph.contractProj_eq_iff.mpr (Or.inr heq))⟩

/-- Every vertex-identification map `vertexIdBareMap G u v` is a topological quotient map. -/
theorem isQuotientMap_vertexIdBareMap (G : SimpleGraph V) (u v : V) :
    Topology.IsQuotientMap (vertexIdBareMap G u v) where
  surjective := surjective_vertexIdBareMap G u v
  eq_coinduced := by
    ext s; rw [isOpen_coinduced]
    refine ⟨fun hs ↦ hs.preimage (continuous_vertexIdBareMap G u v), fun hpre ↦ ?_⟩
    rw [isOpen_bareRep_iff]; intro c hc z hzc
    cases z with
    | vert _ => exact (vert_mem_openStar_iff.mp hzc) ▸ hc
    | edge e' =>
      have hc_mem : c ∈ e'.1 := edge_mem_openStar_iff.mp hzc
      rcases e' with ⟨e1, he1⟩; induction e1 using Sym2.ind with | _ c₁ c₂ =>
      obtain ⟨hcne, x, y, hxy, rfl, rfl⟩ :=
        SimpleGraph.contractEdge_adj_iff.mp ((G.contractEdge s(u, v)).mem_edgeSet.mp he1)
      have himg := vertexIdBareMap_edge_of_ne hxy
        fun heq ↦ hcne (SimpleGraph.contractProj_eq_iff.mpr (Or.inr heq))
      rcases Sym2.mem_iff.mp hc_mem with rfl | rfl
      · exact himg ▸ isOpen_bareRep_iff.mp hpre x hc
          (edge_mem_openStar_iff.mpr (Sym2.mem_mk_left x y))
      · exact himg ▸ isOpen_bareRep_iff.mp hpre y hc
          (edge_mem_openStar_iff.mpr (Sym2.mem_mk_right x y))

/-- Five-vertex graph on `Fin 5` (`0 = a, 1 = b, 2 = v, 3 = c, 4 = u`) with edges
`{0, 1}, {1, 2}, {2, 3}, {1, 4}` illustrating vertex identification of `u = 4` and `v = 2`. -/
@[expose, nolint defsWithUnderscore] def fig2Graph : SimpleGraph (Fin 5) where
  Adj i j := s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(1, 4)
  symm.symm _ _ h := by rwa [Sym2.eq_swap]
  loopless.irrefl i := by fin_cases i <;> decide

/-- Decidable adjacency instance on `fig2Graph`. -/
@[nolint defsWithUnderscore] instance instDecidableRelFig2GraphAdj :
    DecidableRel fig2Graph.Adj := by intro i j; dsimp [fig2Graph]; infer_instance

/-- Definitional unfolding of adjacency in `fig2Graph`. -/
lemma fig2Graph_def (i j : Fin 5) :
    fig2Graph.Adj i j =
      (s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(1, 4)) := by rfl

/-- Adjacency characterization in `fig2Graph`. -/
@[simp, grind =] lemma fig2Graph_adj (i j : Fin 5) :
    fig2Graph.Adj i j ↔
      s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(1, 4) := Iff.rfl

/-- Identifying `4` and `2` in `fig2Graph` merges both edges `{1, 4}` (`bu`) and `{1, 2}` (`bv`)
onto a single redirected edge in `fig2Graph.contractEdge s(4, 2)`. -/
theorem vertexIdBareMap_fig2Graph_edges_merged :
    vertexIdBareMap fig2Graph 4 2 (.edge ⟨s(1, 4), by decide⟩) =
      vertexIdBareMap fig2Graph 4 2 (.edge ⟨s(1, 2), by decide⟩) ∧
    ∃ e' : (fig2Graph.contractEdge s(4, 2)).edgeSet,
      vertexIdBareMap fig2Graph 4 2 (.edge ⟨s(1, 4), by decide⟩) = .edge e' := by
  have h14 : fig2Graph.Adj 1 4 := by decide
  have h12 : fig2Graph.Adj 1 2 := by decide
  have h42 : SimpleGraph.contractProj s(4, 2) (4 : Fin 5) =
      SimpleGraph.contractProj s(4, 2) (2 : Fin 5) :=
    SimpleGraph.contractProj_eq_iff.mpr (Or.inr rfl)
  rw [vertexIdBareMap_edge_of_ne h14 (by decide), vertexIdBareMap_edge_of_ne h12 (by decide)]
  exact ⟨congrArg BareRep.edge (Subtype.ext (by simp [h42])), ⟨_, rfl⟩⟩

/-- Identifying vertices `4` and `2` in `fig2Graph` yields a graph canonically isomorphic to
`SimpleGraph.pathGraph 4`. -/
@[nolint defsWithUnderscore]
def fig2GraphContractIso : fig2Graph.contractEdge s(4, 2) ≃g SimpleGraph.pathGraph 4 where
  toFun := Quotient.lift (![0, 1, 2, 3, 2] : Fin 5 → Fin 4) fun x y hxy ↦ by
    rcases SimpleGraph.edgeSetoid_rel_iff.mp hxy with rfl | hpair
    · rfl
    · fin_cases x <;> fin_cases y <;> revert hpair <;> decide
  invFun a := SimpleGraph.contractProj s(4, 2) (Fin.castLE (by decide) a)
  left_inv c := by
    induction c using Quotient.ind with | _ x =>
    change SimpleGraph.contractProj s(4, 2) (Fin.castLE (by decide) (![0, 1, 2, 3, 2] x)) =
      SimpleGraph.contractProj s(4, 2) x
    rw [SimpleGraph.contractProj_eq_iff]; fin_cases x <;> decide
  right_inv a := by fin_cases a <;> rfl
  map_rel_iff' := by
    intro c₁ c₂
    induction c₁ using Quotient.ind with | _ x =>
    induction c₂ using Quotient.ind with | _ y =>
    change (SimpleGraph.pathGraph 4).Adj (![0, 1, 2, 3, 2] x) (![0, 1, 2, 3, 2] y) ↔
      (fig2Graph.contractEdge s(4, 2)).Adj
        (SimpleGraph.contractProj s(4, 2) x) (SimpleGraph.contractProj s(4, 2) y)
    rw [SimpleGraph.contractEdge_adj_iff]
    have hdec : ∀ i j : Fin 5,
        ((SimpleGraph.pathGraph 4).Adj (![0, 1, 2, 3, 2] i) (![0, 1, 2, 3, 2] j) ↔
          ((i = j ∨ s(i, j) = s(4, 2)) → False) ∧
            ∃ a b : Fin 5, fig2Graph.Adj a b ∧
              (a = i ∨ s(a, i) = s(4, 2)) ∧ (b = j ∨ s(b, j) = s(4, 2))) := by decide
    simpa [SimpleGraph.contractProj_eq_iff] using hdec x y

end VertexIdentificationAndContractions

/-! ### Sequences of Vertex-Identifications, Contraction Maps, and Subdivisions -/

section SequencesAndSubdivisions

/-- `IsVertexIdSeq G H` holds when `H` is obtained from `G` (up to graph isomorphism)
by finitely many distinct-vertex identifications. -/
inductive IsVertexIdSeq : ∀ {V : Type u} {W : Type v}, SimpleGraph V → SimpleGraph W → Prop
  | iso {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
      IsVertexIdSeq G H
  | step {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} {u v : V}
      (hne : u ≠ v) (hseq : IsVertexIdSeq (G.contractEdge s(u, v)) H) : IsVertexIdSeq G H

/-- **Continuous Surjection from Vertex-Identification Sequences**: if `IsVertexIdSeq G H`, there
exists a continuous surjective map `BareRep G → BareRep H`. -/
theorem IsVertexIdSeq.exists_continuous_surjective {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (h : IsVertexIdSeq G H) :
    ∃ f : BareRep G → BareRep H, Continuous f ∧ Function.Surjective f := by
  induction h with
  | iso e =>
    exact ⟨isoBareHomeomorph e, (isoBareHomeomorph e).continuous, (isoBareHomeomorph e).surjective⟩
  | step _ _ ih =>
    rcases ih with ⟨g, hg_cont, hg_surj⟩
    exact ⟨g ∘ vertexIdBareMap _ _ _, hg_cont.comp (continuous_vertexIdBareMap _ _ _),
      hg_surj.comp (surjective_vertexIdBareMap _ _ _)⟩

/-- `IsContractionMap G H f` characterizes **contraction maps** `f : BareRep G → BareRep H` as
compositions of finitely many single-edge contraction maps (`G.Adj u v`) followed by an
isomorphism-induced bare homeomorphism. -/
inductive IsContractionMap :
    ∀ {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W),
      (BareRep G → BareRep H) → Prop
  | iso {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
      IsContractionMap G H (isoBareHomeomorph e)
  | step {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} {u v : V}
      (hadj : G.Adj u v) {g : BareRep (G.contractEdge s(u, v)) → BareRep H}
      (hg : IsContractionMap (G.contractEdge s(u, v)) H g) :
      IsContractionMap G H (g ∘ vertexIdBareMap G u v)

/-- The identity map `id : BareRep G → BareRep G` is a contraction map. -/
theorem IsContractionMap.id {V : Type u} (G : SimpleGraph V) : IsContractionMap G G id :=
  coe_isoBareHomeomorph_refl G ▸ IsContractionMap.iso (SimpleGraph.Iso.refl : G ≃g G)

/-- Every single-edge contraction map `vertexIdBareMap G u v` (`G.Adj u v`) is a contraction map. -/
theorem IsContractionMap.single {V : Type u} {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    IsContractionMap G (G.contractEdge s(u, v)) (vertexIdBareMap G u v) :=
  IsContractionMap.step hadj (IsContractionMap.id (G.contractEdge s(u, v)))

private def contractEdgeIsoOfIso {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) : G.contractEdge s(u, v) ≃g H.contractEdge s(e u, e v) where
  toFun := Quotient.lift (fun x ↦ SimpleGraph.contractProj s(e u, e v) (e x)) fun _ _ hxy ↦
    (SimpleGraph.edgeSetoid_rel_iff.mp hxy).elim (fun h ↦ h ▸ rfl) fun hp ↦
      SimpleGraph.contractProj_eq_iff.mpr (Or.inr (by simpa using congrArg (Sym2.map e) hp))
  invFun := Quotient.lift (fun y ↦ SimpleGraph.contractProj s(u, v) (e.symm y)) fun _ _ hxy ↦
    (SimpleGraph.edgeSetoid_rel_iff.mp hxy).elim (fun h ↦ h ▸ rfl) fun hp ↦
      SimpleGraph.contractProj_eq_iff.mpr (Or.inr (by simpa using congrArg (Sym2.map e.symm) hp))
  left_inv c := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    exact congrArg (SimpleGraph.contractProj s(u, v)) (e.symm_apply_apply x)
  right_inv d := by
    obtain ⟨y, rfl⟩ := Quotient.exists_rep d
    exact congrArg (SimpleGraph.contractProj s(e u, e v)) (e.apply_symm_apply y)
  map_rel_iff' {c₁ c₂} := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c₁
    obtain ⟨y, rfl⟩ := Quotient.exists_rep c₂
    change (H.contractEdge s(e u, e v)).Adj (SimpleGraph.contractProj s(e u, e v) (e x))
        (SimpleGraph.contractProj s(e u, e v) (e y)) ↔
      (G.contractEdge s(u, v)).Adj
        (SimpleGraph.contractProj s(u, v) x) (SimpleGraph.contractProj s(u, v) y)
    have hpe : ∀ a b : V,
        SimpleGraph.contractProj s(e u, e v) (e a) = SimpleGraph.contractProj s(e u, e v) (e b) ↔
          SimpleGraph.contractProj s(u, v) a = SimpleGraph.contractProj s(u, v) b := fun a b ↦ by
      rw [SimpleGraph.contractProj_eq_iff, SimpleGraph.contractProj_eq_iff, e.injective.eq_iff]
      exact or_congr_right ⟨fun h ↦ Sym2.map.injective e.injective (by simpa using h),
        fun h ↦ by simpa using congrArg (Sym2.map e) h⟩
    rw [SimpleGraph.contractEdge_adj_iff, SimpleGraph.contractEdge_adj_iff, ne_eq, hpe]
    exact and_congr_right'
      ⟨fun ⟨a', b', hab', ha', hb'⟩ ↦ ⟨e.symm a', e.symm b', e.symm.toHom.map_adj hab',
          (hpe _ _).mp (by simpa using ha'), (hpe _ _).mp (by simpa using hb')⟩,
        fun ⟨a, b, hab, ha, hb⟩ ↦
          ⟨e a, e b, e.toHom.map_adj hab, (hpe a x).mpr ha, (hpe b y).mpr hb⟩⟩

private lemma vertexIdBareMap_comp_isoBareHomeomorph {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u v : V) :
    vertexIdBareMap H (e u) (e v) ∘ isoBareHomeomorph e =
      isoBareHomeomorph (contractEdgeIsoOfIso e u v) ∘ vertexIdBareMap G u v := by
  refine eq_of_continuous_isVertexMap_collapsesMonoEdges
    ((continuous_vertexIdBareMap _ _ _).comp (isoBareHomeomorph e).continuous)
    (fun z ↦ ⟨SimpleGraph.contractProj s(e u, e v) (e z), rfl⟩)
    (fun a b hab heq ↦ ?_)
    ((isoBareHomeomorph _).continuous.comp (continuous_vertexIdBareMap _ _ _))
    (fun z ↦ ⟨SimpleGraph.contractProj s(e u, e v) (e z), rfl⟩)
    (fun a b hab heq ↦ ?_) (fun _ ↦ rfl)
  · exact collapsesMonoEdges_weakHomBareMap (isWeakHom_contractProj H (e u) (e v))
      (e.toHom.map_adj hab) heq
  · have hproj : SimpleGraph.contractProj s(u, v) a = SimpleGraph.contractProj s(u, v) b :=
      (contractEdgeIsoOfIso e u v).injective (BareRep.vert.inj heq)
    exact congrArg (isoBareHomeomorph (contractEdgeIsoOfIso e u v))
      (collapsesMonoEdges_weakHomBareMap (isWeakHom_contractProj G u v) hab
        (congrArg BareRep.vert hproj))

private lemma IsContractionMap.comp_isoBareHomeomorph {V : Type v} {W : Type w}
    {H : SimpleGraph V} {K : SimpleGraph W} {g : BareRep H → BareRep K}
    (hg : IsContractionMap H K g) :
    ∀ {U : Type u} {G : SimpleGraph U} (e : G ≃g H),
      IsContractionMap G K (g ∘ isoBareHomeomorph e) := by
  induction hg with
  | iso e₂ =>
    intro U G e
    have hcomp : (isoBareHomeomorph e₂ : BareRep _ → BareRep _) ∘ isoBareHomeomorph e =
        isoBareHomeomorph (e.trans e₂) := by ext x; rw [isoBareHomeomorph_trans]; rfl
    exact hcomp ▸ IsContractionMap.iso (e.trans e₂)
  | @step _ _ H' _ u' v' hadj' g' _ ih =>
    intro U G e
    obtain ⟨u, rfl⟩ : ∃ u, e u = u' := ⟨e.symm u', e.apply_symm_apply u'⟩
    obtain ⟨v, rfl⟩ : ∃ v, e v = v' := ⟨e.symm v', e.apply_symm_apply v'⟩
    have hadj : G.Adj u v := (e.map_rel_iff).mp hadj'
    have hassoc : (g' ∘ vertexIdBareMap H' (e u) (e v)) ∘ isoBareHomeomorph e =
        (g' ∘ isoBareHomeomorph (contractEdgeIsoOfIso e u v)) ∘ vertexIdBareMap G u v := by
      rw [Function.comp_assoc, vertexIdBareMap_comp_isoBareHomeomorph, ← Function.comp_assoc]
    exact hassoc ▸ IsContractionMap.step hadj (ih (contractEdgeIsoOfIso e u v))

/-- Contraction maps are closed under composition. -/
theorem IsContractionMap.comp {U : Type u} {V : Type v} {W : Type w}
    {G : SimpleGraph U} {H : SimpleGraph V} {K : SimpleGraph W}
    {g : BareRep H → BareRep K} {f : BareRep G → BareRep H}
    (hg : IsContractionMap H K g) (hf : IsContractionMap G H f) :
    IsContractionMap G K (g ∘ f) := by
  induction hf with
  | iso e => exact hg.comp_isoBareHomeomorph e
  | step hadj _ ih => rw [← Function.comp_assoc]; exact IsContractionMap.step hadj (ih hg)

/-- Every contraction map is continuous in the star topology. -/
theorem IsContractionMap.continuous {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} {f : BareRep G → BareRep H}
    (hf : IsContractionMap G H f) : Continuous f := by
  induction hf with
  | iso e => exact (isoBareHomeomorph e).continuous
  | step _ _ ih => exact ih.comp (continuous_vertexIdBareMap _ _ _)

/-- Every contraction map is surjective. -/
theorem IsContractionMap.surjective {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} {f : BareRep G → BareRep H}
    (hf : IsContractionMap G H f) : Function.Surjective f := by
  induction hf with
  | iso e => exact (isoBareHomeomorph e).surjective
  | step _ _ ih => exact ih.comp (surjective_vertexIdBareMap _ _ _)

/-- Every contraction map is a vertex map. -/
theorem IsContractionMap.isVertexMap {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} {f : BareRep G → BareRep H}
    (hf : IsContractionMap G H f) : IsVertexMap f := by
  induction hf with
  | iso e => exact fun v ↦ ⟨e v, rfl⟩
  | step _ _ ih => exact fun v ↦ ih (SimpleGraph.contractProj _ v)

/-- Every contraction map collapses monochromatic edges. -/
theorem IsContractionMap.collapsesMonoEdges {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} {f : BareRep G → BareRep H}
    (hf : IsContractionMap G H f) : CollapsesMonoEdges f := by
  classical
  induction hf with
  | iso e => exact fun _ _ hxy heq ↦ False.elim (hxy.ne (e.injective (BareRep.vert.inj heq)))
  | @step _ _ G' _ u v _ g _ ih =>
    intro x y hxy heq
    by_cases hpair : s(x, y) = s(u, v)
    · have hxu : SimpleGraph.contractProj s(u, v) u = SimpleGraph.contractProj s(u, v) x := by
        rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact SimpleGraph.contractProj_eq_iff.mpr (Or.inr rfl)
      change g (vertexIdBareMap G' u v (.edge ⟨s(x, y), hxy⟩)) =
        g (.vert (SimpleGraph.contractProj s(u, v) x))
      rw [vertexIdBareMap_edge_self hxy hpair, hxu]
    · change g (vertexIdBareMap G' u v (.edge ⟨s(x, y), hxy⟩)) =
        g (.vert (SimpleGraph.contractProj s(u, v) x))
      rw [vertexIdBareMap_edge_of_ne hxy hpair]; exact ih _ heq

/-- Every contraction map is surjective on vertices. -/
theorem IsContractionMap.vert_surjective {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} {f : BareRep G → BareRep H}
    (hf : IsContractionMap G H f) (w : W) :
    ∃ v : V, f (.vert v) = .vert w := by
  induction hf with
  | iso e =>
    refine ⟨e.symm w, ?_⟩; change BareRep.vert (e (e.symm w)) = .vert w; rw [e.apply_symm_apply]
  | step _ _ ih =>
    obtain ⟨c, hc⟩ := ih w; obtain ⟨v, rfl⟩ := Quotient.exists_rep c; exact ⟨v, hc⟩

/-- Adjacency characterization along a contraction map `f : BareRep G → BareRep H`. -/
theorem IsContractionMap.adj_iff {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} {f : BareRep G → BareRep H}
    (hf : IsContractionMap G H f) {w₁ w₂ : W} :
    H.Adj w₁ w₂ ↔
      w₁ ≠ w₂ ∧ ∃ u v : V, G.Adj u v ∧ f (.vert u) = .vert w₁ ∧ f (.vert v) = .vert w₂ := by
  refine ⟨fun hadj ↦ ⟨hadj.ne, ?_⟩, ?_⟩
  · induction hf with
    | iso e =>
      refine ⟨e.symm w₁, e.symm w₂, e.symm.toHom.map_adj hadj, ?_, ?_⟩
      · change BareRep.vert (e (e.symm w₁)) = .vert w₁; rw [e.apply_symm_apply]
      · change BareRep.vert (e (e.symm w₂)) = .vert w₂; rw [e.apply_symm_apply]
    | step _ _ ih =>
      obtain ⟨c₁, c₂, hadj_c, hc₁, hc₂⟩ := ih hadj
      obtain ⟨_, u, v, huv, rfl, rfl⟩ := SimpleGraph.contractEdge_adj_iff.mp hadj_c
      exact ⟨u, v, huv, hc₁, hc₂⟩
  · rintro ⟨hne, u, v, huv, hu, hv⟩
    have hweak := isWeakHom_iff.mp (isWeakHom_vertRestrict hf.continuous hf.isVertexMap) huv
    have hu' := BareRep.vert.inj ((vert_vertRestrict hf.isVertexMap u).trans hu)
    have hv' := BareRep.vert.inj ((vert_vertRestrict hf.isVertexMap v).trans hv)
    rw [hu', hv'] at hweak; exact hweak.resolve_left hne

/-- `IsSubdivision G H` holds when `G` is obtained from `H` (up to graph isomorphism)
by finitely many elementary edge subdivisions (`SimpleGraph.subdivideEdge`). -/
inductive IsSubdivision : ∀ {V : Type u} {W : Type v}, SimpleGraph V → SimpleGraph W → Prop
  | iso {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
      IsSubdivision G H
  | step {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} {u v : W}
      (hadj : H.Adj u v) (hsub : IsSubdivision G (H.subdivideEdge s(u, v))) : IsSubdivision G H

/-- **Contraction Map from a Subdivision**: if `IsSubdivision G H`, there exists a contraction map
`BareRep G → BareRep H`. -/
theorem IsSubdivision.exists_isContractionMap {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (h : IsSubdivision G H) :
    ∃ f : BareRep G → BareRep H, IsContractionMap G H f := by
  induction h with
  | iso e => exact ⟨isoBareHomeomorph e, IsContractionMap.iso e⟩
  | @step _ _ H' u v hadj _ ih =>
    rcases ih with ⟨f₁, hf₁⟩
    have hadj_sub : (H'.subdivideEdge s(u, v)).Adj (Sum.inl u) (Sum.inr ()) :=
      (SimpleGraph.subdivideEdge_adj_inl_inr H' s(u, v) u ()).mpr (Sym2.mem_mk_left u v)
    let iso_rec : (H'.subdivideEdge s(u, v)).contractEdge s(Sum.inl u, Sum.inr ()) ≃g H' :=
      SimpleGraph.subdivideEdgeQuotientIso hadj
        (SimpleGraph.edgeSetoid s(Sum.inl u, Sum.inr ())) (fun _ _ ↦ SimpleGraph.edgeSetoid_rel_iff)
    exact ⟨_, (IsContractionMap.step hadj_sub (IsContractionMap.iso iso_rec)).comp hf₁⟩

/-- **Continuous Surjection from a Subdivision**: if `IsSubdivision G H`, there exists a continuous
surjective map `BareRep G → BareRep H`. -/
theorem IsSubdivision.exists_continuous_surjective {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (h : IsSubdivision G H) :
    ∃ f : BareRep G → BareRep H, Continuous f ∧ Function.Surjective f := by
  rcases h.exists_isContractionMap with ⟨f, hf⟩; exact ⟨f, hf.continuous, hf.surjective⟩

private lemma subdivideEdge_map_elim_mem_edgeSet {W : Type*} {H : SimpleGraph W} {u v : W}
    {e : Sym2 (W ⊕ Unit)} (he : e ∈ (H.subdivideEdge s(u, v)).edgeSet) (h : Sum.inr () ∉ e) :
    Sym2.map (Sum.elim id fun _ ↦ u) e ∈ H.edgeSet := by
  induction e using Sym2.ind with | _ a b =>
  cases a with
  | inl x =>
    cases b with
    | inl y => exact H.mem_edgeSet.mpr (((H.subdivideEdge s(u, v)).mem_edgeSet.mp he).1)
    | inr p => cases p; exact False.elim (h (Sym2.mem_mk_right _ _))
  | inr p => cases p; exact False.elim (h (Sym2.mem_mk_left _ _))

/-- Non-vertex continuous surjection `BareRep (H.subdivideEdge s(u, v)) → BareRep H` sending
`Sum.inr ()` and its two incident half-edges to `.edge ⟨s(u, v), hadj⟩`. -/
@[nolint defsWithUnderscore]
noncomputable def subdivideEdgeCollapseToEdgeMap {W : Type*} {H : SimpleGraph W} {u v : W}
    (hadj : H.Adj u v) : BareRep (H.subdivideEdge s(u, v)) → BareRep H
  | .vert (Sum.inl x) => .vert x
  | .vert (Sum.inr ()) => .edge ⟨s(u, v), hadj⟩
  | .edge e =>
    let _ := Classical.propDecidable (Sum.inr () ∈ e.1)
    if h : Sum.inr () ∈ e.1 then .edge ⟨s(u, v), hadj⟩
    else .edge ⟨Sym2.map (Sum.elim id fun _ ↦ u) e.1,
      by exact subdivideEdge_map_elim_mem_edgeSet e.2 h⟩

/-- `subdivideEdgeCollapseToEdgeMap hadj` is continuous in the star topology. -/
theorem continuous_subdivideEdgeCollapseToEdgeMap {W : Type*} {H : SimpleGraph W} {u v : W}
    (hadj : H.Adj u v) : Continuous (subdivideEdgeCollapseToEdgeMap hadj) := by
  classical
  rw [continuous_bareRep_iff_preserves_incidence]
  rintro a ⟨e1, he1⟩ hae
  by_cases hinr : Sum.inr () ∈ e1
  · have hfe : subdivideEdgeCollapseToEdgeMap hadj (.edge ⟨e1, he1⟩) = .edge ⟨s(u, v), hadj⟩ := by
      dsimp [subdivideEdgeCollapseToEdgeMap]; exact dite_eq_left hinr
    cases a with
    | inr p => cases p; exact Or.inl hfe.symm
    | inl x =>
      induction e1 using Sym2.ind with | _ b₁ b₂ =>
      have hb_adj := (H.subdivideEdge s(u, v)).mem_edgeSet.mp he1
      have hx : x ∈ s(u, v) := by
        rcases Sym2.mem_iff.mp hinr with hb | hb <;> subst hb <;>
          rcases Sym2.mem_iff.mp hae with ha | ha <;> cases ha
        · exact (SimpleGraph.subdivideEdge_adj_inr_inl H s(u, v) () x).mp hb_adj
        · exact (SimpleGraph.subdivideEdge_adj_inl_inr H s(u, v) x ()).mp hb_adj
      exact Or.inr ⟨x, ⟨s(u, v), hadj⟩, rfl, hfe, hx⟩
  · induction e1 using Sym2.ind with | _ b₁ b₂ =>
    cases b₁ with
    | inr p => cases p; exact False.elim (hinr (Sym2.mem_mk_left _ _))
    | inl x =>
      cases b₂ with
      | inr p => cases p; exact False.elim (hinr (Sym2.mem_mk_right _ _))
      | inl y =>
        have hb_adj := (H.subdivideEdge s(u, v)).mem_edgeSet.mp he1
        have hfe : subdivideEdgeCollapseToEdgeMap hadj (.edge ⟨s(Sum.inl x, Sum.inl y), he1⟩) =
            .edge ⟨s(x, y), H.mem_edgeSet.mpr hb_adj.1⟩ := by
          dsimp [subdivideEdgeCollapseToEdgeMap]; exact dite_eq_right hinr
        rcases Sym2.mem_iff.mp hae with rfl | rfl
        · exact Or.inr ⟨x, ⟨s(x, y), H.mem_edgeSet.mpr hb_adj.1⟩, rfl, hfe, Sym2.mem_mk_left x y⟩
        · exact Or.inr ⟨y, ⟨s(x, y), H.mem_edgeSet.mpr hb_adj.1⟩, rfl, hfe, Sym2.mem_mk_right x y⟩

/-- `subdivideEdgeCollapseToEdgeMap hadj` is surjective onto `BareRep H`. -/
theorem surjective_subdivideEdgeCollapseToEdgeMap {W : Type*} {H : SimpleGraph W} {u v : W}
    (hadj : H.Adj u v) : Function.Surjective (subdivideEdgeCollapseToEdgeMap hadj) := by
  classical
  rintro (w | ⟨e1, he1⟩)
  · exact ⟨.vert (Sum.inl w), rfl⟩
  · induction e1 using Sym2.ind with | _ x y =>
    by_cases heq : s(x, y) = s(u, v)
    · exact ⟨.vert (Sum.inr ()), congrArg BareRep.edge (Subtype.ext heq.symm)⟩
    · have he_sub : s(Sum.inl x, Sum.inl y) ∈ (H.subdivideEdge s(u, v)).edgeSet :=
        (H.subdivideEdge s(u, v)).mem_edgeSet.mpr ⟨H.mem_edgeSet.mp he1, heq⟩
      have hnot : Sum.inr () ∉ (s(Sum.inl x, Sum.inl y) : Sym2 (W ⊕ Unit)) := by simp
      refine ⟨.edge ⟨s(Sum.inl x, Sum.inl y), he_sub⟩, ?_⟩
      dsimp [subdivideEdgeCollapseToEdgeMap]; exact dite_eq_right hnot

/-- `subdivideEdgeCollapseToEdgeMap hadj` is not a vertex map. -/
theorem not_isVertexMap_subdivideEdgeCollapseToEdgeMap {W : Type*} {H : SimpleGraph W} {u v : W}
    (hadj : H.Adj u v) : ¬ IsVertexMap (subdivideEdgeCollapseToEdgeMap hadj) := by
  intro hv; rcases hv (Sum.inr ()) with ⟨_, hw⟩; cases hw

/-- If `G` is connected and `BareRep G → BareRep H` is a continuous surjection, then `H` is
connected. -/
theorem connected_of_continuous_surjective_bareRep {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {f : BareRep G → BareRep H}
    (hG : G.Connected) (hf : Continuous f) (hsurj : Function.Surjective f) : H.Connected := by
  rw [connected_iff_connectedSpace_bareRep] at hG ⊢; exact hsurj.connectedSpace hf

end SequencesAndSubdivisions

/-! ### Modification to Vertex Maps, Injective Continuous Maps, Homeomorphisms, and Fibers -/

section ModificationInjectiveAndFibers

variable {V W : Type*}

/-- No edge singleton `{.edge e}` is closed in `BareRep G` under the star topology. -/
theorem not_isClosed_singleton_edge (G : SimpleGraph V) (e : G.edgeSet) :
    ¬ IsClosed ({.edge e} : Set (BareRep G)) := by
  rcases e with ⟨e1, he1⟩; induction e1 using Sym2.ind with | _ a b =>
  intro hc
  have ha : (.vert a : BareRep G) ∈ ({.edge ⟨s(a, b), he1⟩} : Set (BareRep G))ᶜ := by simp
  exact isOpen_bareRep_iff.mp hc.isOpen_compl a ha
    (edge_mem_openStar_iff.mpr (Sym2.mem_mk_left a b)) rfl

variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- Constructive modification of any continuous map `f : BareRep G → BareRep H` into a continuous
vertex map redirecting vertices mapped to `.edge e'` onto `e'.1.out.1`. -/
@[nolint defsWithUnderscore]
noncomputable def modifyToVertexBareMap {f : BareRep G → BareRep H} (_hf : Continuous f) :
    BareRep G → BareRep H
  | .vert u => .vert (match f (.vert u) with | .vert w => w | .edge e' => e'.1.out.1)
  | .edge e =>
    match f (.edge e) with
    | .vert w => .vert w
    | .edge e' =>
      let φ : V → W := fun u ↦ match f (.vert u) with | .vert w => w | .edge e₁ => e₁.1.out.1
      let _ := Classical.propDecidable
        ((∃ u ∈ e.1, f (.vert u) ∈ edgeRepSet H) ∧ (Sym2.map φ e.1).IsDiag)
      if hc : (∃ u ∈ e.1, f (.vert u) ∈ edgeRepSet H) ∧ (Sym2.map φ e.1).IsDiag then
        .vert ((Sym2.map φ e.1).diagElem hc.2)
      else .edge e'

/-- `modifyToVertexBareMap hf` is a vertex map. -/
theorem isVertexMap_modifyToVertexBareMap {f : BareRep G → BareRep H} (hf : Continuous f) :
    IsVertexMap (modifyToVertexBareMap hf) :=
  fun u ↦ ⟨match f (.vert u) with | .vert w => w | .edge e' => e'.1.out.1, rfl⟩

/-- `modifyToVertexBareMap hf` agrees with `f` outside open stars of vertices mapped to edges. -/
theorem modifyToVertexBareMap_eq_of_notMem {f : BareRep G → BareRep H} (hf : Continuous f)
    {p : BareRep G} (hp : p ∉ ⋃ (u : V) (_ : f (.vert u) ∈ edgeRepSet H), openStar G u) :
    modifyToVertexBareMap hf p = f p := by
  simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hp
  cases p with
  | vert u =>
    dsimp [modifyToVertexBareMap]; cases hfu : f (.vert u) with
    | vert _ => rfl
    | edge e' => exact (hp u (hfu ▸ edge_mem_edgeRepSet e') (vert_mem_openStar_self G u)).elim
  | edge e =>
    dsimp [modifyToVertexBareMap]; cases hfe : f (.edge e) with
    | vert _ => rfl
    | edge _ =>
      exact dite_eq_right fun ⟨⟨u, hue, hfu⟩, _⟩ ↦ hp u hfu (edge_mem_openStar_iff.mpr hue)

/-- `modifyToVertexBareMap hf` is continuous whenever `f` is continuous. -/
theorem continuous_modifyToVertexBareMap {f : BareRep G → BareRep H} (hf : Continuous f) :
    Continuous (modifyToVertexBareMap hf) := by
  classical
  rw [continuous_bareRep_iff_preserves_incidence]; intro v e hve
  have hinc := continuous_preserves_incidence hf hve
  let φ : V → W := fun u ↦ match f (.vert u) with | .vert w => w | .edge e₁ => e₁.1.out.1
  change .vert (φ v) = modifyToVertexBareMap hf (.edge e) ∨ _
  dsimp [modifyToVertexBareMap]; cases hfe : f (.edge e) with
  | vert w =>
    rw [hfe] at hinc; rcases hinc with hfv | ⟨_, _, _, h2, _⟩
    · exact Or.inl (congrArg BareRep.vert (by dsimp [φ]; rw [hfv]))
    · cases h2
  | edge e' =>
    rw [hfe] at hinc
    have hφv_mem : φ v ∈ e'.1 := by
      rcases hinc with hfv | ⟨w, _, hfv, he₁, hw⟩
      · exact (show φ v = e'.1.out.1 by dsimp [φ]; rw [hfv]) ▸ Sym2.out_fst_mem e'.1
      · cases BareRep.edge.inj he₁; exact (show φ v = w by dsimp [φ]; rw [hfv]) ▸ hw
    split_ifs with hc
    · left; rcases e with ⟨e1, _⟩; induction e1 using Sym2.ind with | _ a b =>
      have hdiag : φ a = φ b := Sym2.mk_isDiag_iff.mp (by simpa using hc.2)
      rw [show (Sym2.map φ s(a, b)).diagElem hc.2 = φ a from Sym2.diagElem_mk _]
      rcases Sym2.mem_iff.mp hve with rfl | rfl <;> [rfl; exact congrArg BareRep.vert hdiag.symm]
    · exact Or.inr ⟨φ v, e', rfl, rfl, hφv_mem⟩

/-- **Existence of a Continuous Vertex Map**: every continuous map `BareRep G → BareRep H` implies
the existence of a continuous vertex map `BareRep G → BareRep H`. -/
theorem exists_continuous_isVertexMap {f : BareRep G → BareRep H} (hf : Continuous f) :
    ∃ g : BareRep G → BareRep H, Continuous g ∧ IsVertexMap g :=
  ⟨modifyToVertexBareMap hf, continuous_modifyToVertexBareMap hf,
    isVertexMap_modifyToVertexBareMap hf⟩

/-- Connected one-vertex counterexample ($K_1 \to K_2$): sending the isolated vertex of $K_1$ to the
edge of $K_2$ is injective and continuous, yet is not a vertex map. -/
theorem exists_injective_continuous_k1_to_k2_not_isVertexMap :
    ∃ f : BareRep (SimpleGraph.completeGraph (Fin 1)) →
        BareRep (SimpleGraph.completeGraph (Fin 2)),
      Function.Injective f ∧ Continuous f ∧ ¬ IsVertexMap f := by
  have hno : ∀ e : (SimpleGraph.completeGraph (Fin 1)).edgeSet, False := fun ⟨e1, he1⟩ ↦ by
    induction e1 using Sym2.ind with | _ a b =>
    exact ((SimpleGraph.completeGraph (Fin 1)).mem_edgeSet.mp he1).ne (Subsingleton.elim a b)
  refine ⟨fun _ ↦ .edge ⟨s(0, 1), by decide⟩, ?_, continuous_const,
    fun hv ↦ by rcases hv 0 with ⟨_, hw⟩; cases hw⟩
  rintro (u | e1) (v | e2) _ <;>
    [exact congrArg BareRep.vert (Subsingleton.elim u v); exact (hno e2).elim;
      exact (hno e1).elim; exact (hno e1).elim]

private def sumK2K1ToP3Map :
    BareRep (SimpleGraph.completeGraph (Fin 2) ⊕g SimpleGraph.completeGraph (Fin 1)) →
      BareRep p3ExampleGraph
  | .vert (Sum.inl 0) => .vert 0
  | .vert (Sum.inl 1) => .vert 1
  | .vert (Sum.inr _) => .edge ⟨s(0, 2), by decide⟩
  | .edge _ => .edge ⟨s(0, 1), by decide⟩

private lemma sumK2K1_edge_eq
    (e : (SimpleGraph.completeGraph (Fin 2) ⊕g SimpleGraph.completeGraph (Fin 1)).edgeSet) :
    e.1 = s(Sum.inl 0, Sum.inl 1) := by
  rcases e with ⟨e1, he1⟩; induction e1 using Sym2.ind with | _ a b =>
  have hab :=
    (SimpleGraph.completeGraph (Fin 2) ⊕g SimpleGraph.completeGraph (Fin 1)).mem_edgeSet.mp he1
  rcases a with u | u <;> rcases b with v | v
  · fin_cases u <;> fin_cases v <;>
      [exact (hab.ne rfl).elim; rfl; exact Sym2.eq_swap; exact (hab.ne rfl).elim]
  · exact (SimpleGraph.not_adj_sum_inl_inr u v hab).elim
  · exact (SimpleGraph.not_adj_sum_inl_inr v u hab.symm).elim
  · exact ((SimpleGraph.sum_adj_inr.mp hab).ne (Subsingleton.elim u v)).elim

/-- Multi-vertex counterexample with edges ($K_2 \oplus_g K_1 \to P_3$): embedding $K_2$ onto one
edge of `p3ExampleGraph` while sending the isolated vertex of $K_1$ to the other edge is injective
and continuous, yet is not a vertex map. -/
theorem exists_injective_continuous_sum_not_isVertexMap :
    ∃ f : BareRep (SimpleGraph.completeGraph (Fin 2) ⊕g SimpleGraph.completeGraph (Fin 1)) →
        BareRep p3ExampleGraph,
      Function.Injective f ∧ Continuous f ∧ ¬ IsVertexMap f := by
  refine ⟨sumK2K1ToP3Map, ?_, ?_, fun hv ↦ by rcases hv (Sum.inr 0) with ⟨_, hw⟩; cases hw⟩
  · rintro ((u | u) | e₁) ((v | v) | e₂) hxy
    · fin_cases u <;> fin_cases v <;> simp [sumK2K1ToP3Map] at hxy ⊢
    · fin_cases u <;> simp [sumK2K1ToP3Map] at hxy
    · fin_cases u <;> simp [sumK2K1ToP3Map] at hxy
    · fin_cases v <;> simp [sumK2K1ToP3Map] at hxy
    · exact congrArg (BareRep.vert ∘ Sum.inr) (Subsingleton.elim u v)
    · simp [sumK2K1ToP3Map] at hxy
    · fin_cases v <;> simp [sumK2K1ToP3Map] at hxy
    · simp [sumK2K1ToP3Map] at hxy
    · exact congrArg BareRep.edge
        (Subtype.ext ((sumK2K1_edge_eq e₁).trans (sumK2K1_edge_eq e₂).symm))
  · rw [continuous_bareRep_iff_preserves_incidence]; intro v e hve; rw [sumK2K1_edge_eq e] at hve
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact Or.inr ⟨0, ⟨s(0, 1), by decide⟩, rfl, rfl, Sym2.mem_mk_left 0 1⟩
    · exact Or.inr ⟨1, ⟨s(0, 1), by decide⟩, rfl, rfl, Sym2.mem_mk_right 0 1⟩

/-- Every injective continuous vertex map `f : BareRep G → BareRep H` is induced by an injective
graph homomorphism `g : G →g H`. -/
theorem exists_injective_hom_of_injective_continuous_isVertexMap {f : BareRep G → BareRep H}
    (hinj : Function.Injective f) (hf : Continuous f) (hv : IsVertexMap f) :
    ∃ g : G →g H, Function.Injective g ∧ f = homBareMap g := by
  have hedge : IsEdgeMap f := fun ⟨e1, he1⟩ ↦ by
    induction e1 using Sym2.ind with | _ u v =>
    exact (continuous_preserves_incidence hf (e := ⟨s(u, v), he1⟩) (Sym2.mem_mk_left u v)).elim
      (fun hEq ↦ nomatch hinj hEq) fun ⟨_, e', _, hfe, _⟩ ↦ ⟨e', hfe⟩
  obtain ⟨g, rfl⟩ := isFaithfulIncidenceMap_iff_exists_hom.mp (isFaithfulIncidenceMap_iff_adj_ne.mpr
    ⟨⟨hf, hv, hedge⟩, fun _ _ hadj heq ↦ hadj.ne (BareRep.vert.inj (hinj heq))⟩)
  exact ⟨g, fun u v huv ↦ BareRep.vert.inj (hinj (congrArg BareRep.vert huv)), rfl⟩

/-- If `G` has no isolated vertices, every injective continuous map `f : BareRep G → BareRep H` is
a faithful incidence map. -/
theorem isIncidenceMap_of_injective_continuous_of_no_isolated {f : BareRep G → BareRep H}
    (hiso : ∀ u : V, ¬ IsIsolated G u) (hinj : Function.Injective f) (hf : Continuous f) :
    IsFaithfulIncidenceMap f := by
  have hv : IsVertexMap f := fun u ↦ by
    have hnot : ¬ ∀ v, ¬ G.Adj u v := fun hall ↦ hiso u (isIsolated_iff.mpr hall)
    push Not at hnot; rcases hnot with ⟨v, huv⟩
    exact (continuous_preserves_incidence hf (e := ⟨s(u, v), G.mem_edgeSet.mpr huv⟩)
      (Sym2.mem_mk_left u v)).elim (fun hEq ↦ nomatch hinj hEq) fun ⟨w, _, hfu, _, _⟩ ↦ ⟨w, hfu⟩
  obtain ⟨g, _, rfl⟩ := exists_injective_hom_of_injective_continuous_isVertexMap hinj hf hv
  exact isFaithfulIncidenceMap_homBareMap g

/-- **Injective Continuous Maps without Isolated Vertices**: if `G` has no isolated vertices, every
injective continuous map `f : BareRep G → BareRep H` is induced by an injective graph homomorphism
`g : G →g H`. -/
theorem exists_injective_hom_of_injective_continuous_of_no_isolated {f : BareRep G → BareRep H}
    (hiso : ∀ u : V, ¬ IsIsolated G u) (hinj : Function.Injective f) (hf : Continuous f) :
    ∃ g : G →g H, Function.Injective g ∧ f = homBareMap g :=
  exists_injective_hom_of_injective_continuous_isVertexMap hinj hf
    (isIncidenceMap_of_injective_continuous_of_no_isolated hiso hinj hf).1.2.1

/-- A singleton `{x}` in `BareRep G` is closed if and only if `x ∈ vertSet G`. -/
theorem isClosed_singleton_iff_mem_vertSet {x : BareRep G} :
    IsClosed ({x} : Set (BareRep G)) ↔ x ∈ vertSet G := by
  cases x with
  | vert v => simp [isClosed_singleton_vert G v]
  | edge e => simp [not_isClosed_singleton_edge G e]

/-- Every homeomorphism `e : BareRep G ≃ₜ BareRep H` sends vertices to vertices. -/
theorem isVertexMap_homeomorph (e : BareRep G ≃ₜ BareRep H) : IsVertexMap e := fun u ↦ by
  have hpre : e.symm ⁻¹' ({.vert u} : Set (BareRep G)) = {e (.vert u)} := by
    ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, e.apply_symm_apply], fun h ↦ by rw [h, e.symm_apply_apply]⟩
  exact mem_vertSet_iff.mp (isClosed_singleton_iff_mem_vertSet.mp
    (hpre ▸ (isClosed_singleton_vert G u).preimage e.symm.continuous))

/-- **Graph Isomorphism from Bare Homeomorphism**: every homeomorphism `e : BareRep G ≃ₜ BareRep H`
canonically induces a graph isomorphism `G ≃g H` without isolated-vertex or finiteness
assumptions. -/
@[nolint defsWithUnderscore]
noncomputable def isoOfBareHomeomorph (e : BareRep G ≃ₜ BareRep H) : G ≃g H where
  toFun := vertRestrict (isVertexMap_homeomorph e)
  invFun := vertRestrict (isVertexMap_homeomorph e.symm)
  left_inv u := by
    apply BareRep.vert.inj; rw [vert_vertRestrict, vert_vertRestrict, e.symm_apply_apply]
  right_inv w := by
    apply BareRep.vert.inj; rw [vert_vertRestrict, vert_vertRestrict, e.apply_symm_apply]
  map_rel_iff' {u₁ u₂} := by
    let hv := isVertexMap_homeomorph e; let hv_symm := isVertexMap_homeomorph e.symm
    change H.Adj (vertRestrict hv u₁) (vertRestrict hv u₂) ↔ G.Adj u₁ u₂
    obtain ⟨g, _, hg⟩ :=
      exists_injective_hom_of_injective_continuous_isVertexMap e.injective e.continuous hv
    obtain ⟨g', _, hg'⟩ := exists_injective_hom_of_injective_continuous_isVertexMap
      e.symm.injective e.symm.continuous hv_symm
    have hgu : ∀ u : V, vertRestrict hv u = g u := fun u ↦
      BareRep.vert.inj ((vert_vertRestrict hv u).trans (congrFun hg (.vert u)))
    have hleft : ∀ u : V, g' (g u) = u := fun u ↦ BareRep.vert.inj (by
      rw [show BareRep.vert (g' (g u)) = e.symm (e (.vert u)) by
        rw [hg, homBareMap_vert, hg', homBareMap_vert], e.symm_apply_apply])
    rw [hgu u₁, hgu u₂]
    exact ⟨fun hadj ↦ by simpa [hleft] using g'.map_adj hadj, fun hadj ↦ g.map_adj hadj⟩

/-- Embedding `isoOfBareHomeomorph e u` as a vertex of `BareRep H` equals `e (.vert u)`. -/
@[simp] lemma vert_isoOfBareHomeomorph_apply (e : BareRep G ≃ₜ BareRep H) (u : V) :
    BareRep.vert (isoOfBareHomeomorph e u) = e (.vert u) :=
  vert_vertRestrict (isVertexMap_homeomorph e) u

/-- `homBareMap (isoOfBareHomeomorph e).toHom` equals the underlying function of `e`. -/
theorem homBareMap_isoOfBareHomeomorph (e : BareRep G ≃ₜ BareRep H) :
    homBareMap (isoOfBareHomeomorph e).toHom = ⇑e :=
  eq_of_continuous_isVertexMap_collapsesMonoEdges
    (continuous_homBareMap _) (isVertexMap_homBareMap _) (isFaithfulIncidenceMap_homBareMap _).2
    e.continuous (isVertexMap_homeomorph e)
    (fun _ _ hadj heq ↦ (hadj.ne (BareRep.vert.inj (e.injective heq))).elim)
    (vert_isoOfBareHomeomorph_apply e)

/-- Applying `isoBareHomeomorph` to `isoOfBareHomeomorph e` recovers `e`. -/
@[simp] lemma isoBareHomeomorph_isoOfBareHomeomorph (e : BareRep G ≃ₜ BareRep H) :
    isoBareHomeomorph (isoOfBareHomeomorph e) = e := by
  ext x; exact congrFun (homBareMap_isoOfBareHomeomorph e) x

/-- Applying `isoOfBareHomeomorph` to `isoBareHomeomorph φ` recovers `φ`. -/
@[simp] lemma isoOfBareHomeomorph_isoBareHomeomorph (φ : G ≃g H) :
    isoOfBareHomeomorph (isoBareHomeomorph φ) = φ := by
  ext u; exact BareRep.vert.inj (vert_isoOfBareHomeomorph_apply (isoBareHomeomorph φ) u)

/-- Two simple graphs are isomorphic if and only if their bare representations are homeomorphic. -/
theorem nonempty_iso_iff_nonempty_bareRep_homeomorph :
    Nonempty (G ≃g H) ↔ Nonempty (BareRep G ≃ₜ BareRep H) :=
  ⟨fun ⟨φ⟩ ↦ ⟨isoBareHomeomorph φ⟩, fun ⟨e⟩ ↦ ⟨isoOfBareHomeomorph e⟩⟩

/-- For continuous `f` collapsing monochromatic edges, `f ⁻¹' {.vert w}` equals the bare
representation of the subgraph induced by `{u : V | f (.vert u) = .vert w}`. -/
theorem preimage_singleton_vert_eq_subgraphBareSet_induce {f : BareRep G → BareRep H}
    (hf_cont : Continuous f) (hf_col : CollapsesMonoEdges f) (w : W) :
    f ⁻¹' ({.vert w} : Set (BareRep H)) =
      subgraphBareSet
        (SimpleGraph.Subgraph.induce (⊤ : G.Subgraph) {u : V | f (.vert u) = .vert w}) := by
  ext x; cases x with
  | vert _ => simp
  | edge e =>
    rcases e with ⟨e1, he1⟩; induction e1 using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := G.mem_edgeSet.mp he1
    simp only [Set.mem_preimage, Set.mem_singleton_iff, edge_mem_subgraphBareSet_iff,
      SimpleGraph.Subgraph.mem_edgeSet, SimpleGraph.Subgraph.induce_adj, Set.mem_ofPred_eq,
      SimpleGraph.Subgraph.top_adj]
    refine ⟨fun hfe ↦ ?_, fun ⟨ha, hb, _⟩ ↦ (hf_col hab (ha.trans hb.symm)).trans ha⟩
    have ha_inc := continuous_preserves_incidence hf_cont (e := ⟨s(a, b), he1⟩)
      (Sym2.mem_mk_left a b)
    have hb_inc := continuous_preserves_incidence hf_cont (e := ⟨s(a, b), he1⟩)
      (Sym2.mem_mk_right a b)
    rw [hfe] at ha_inc hb_inc
    exact ⟨(ha_inc.elim id fun ⟨_, _, _, h2, _⟩ ↦ nomatch h2),
      (hb_inc.elim id fun ⟨_, _, _, h2, _⟩ ↦ nomatch h2), hab⟩

end ModificationInjectiveAndFibers

section ContractionFibers

private lemma connected_induce_preimage_contractProj {V : Type u} {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) {T : Set (Quotient (SimpleGraph.edgeSetoid s(u, v)))}
    (hT : ((G.contractEdge s(u, v)).induce T).Connected) :
    (G.induce (SimpleGraph.contractProj s(u, v) ⁻¹' T)).Connected := by
  let S : Set V := SimpleGraph.contractProj s(u, v) ⁻¹' T
  have hrel : ∀ {x y : V} (hx : x ∈ S) (hy : y ∈ S),
      SimpleGraph.contractProj s(u, v) x = SimpleGraph.contractProj s(u, v) y →
      (G.induce S).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := fun hx hy hxy ↦
    (SimpleGraph.contractProj_eq_iff.mp hxy).elim (fun h ↦ by cases h; rfl) fun hp ↦ by
      rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        [exact SimpleGraph.Adj.reachable hadj; exact SimpleGraph.Adj.reachable hadj.symm]
  rw [SimpleGraph.connected_iff] at hT ⊢
  rcases hT with ⟨hpreT, ⟨⟨c₀, hc₀⟩⟩⟩
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, by
    induction c₀ using Quotient.ind with | _ x₀ => exact ⟨⟨x₀, hc₀⟩⟩⟩
  obtain ⟨p⟩ := hpreT ⟨SimpleGraph.contractProj s(u, v) x, hx⟩
    ⟨SimpleGraph.contractProj s(u, v) y, hy⟩
  have hwalk : ∀ {c₁ c₂ : T} (_ : ((G.contractEdge s(u, v)).induce T).Walk c₁ c₂) {a b : V}
      (ha : a ∈ S) (hb : b ∈ S),
      SimpleGraph.contractProj s(u, v) a = c₁.1 →
      SimpleGraph.contractProj s(u, v) b = c₂.1 → (G.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro c₁ c₂ q; induction q with
    | nil => intro a b ha hb ha_eq hb_eq; exact hrel ha hb (ha_eq.trans hb_eq.symm)
    | @cons d₁ d₂ _ hd _ ih =>
      intro a b ha hb ha_eq hb_eq
      obtain ⟨_, x₁, y₁, hx₁y₁, hx₁_eq, hy₁_eq⟩ := SimpleGraph.contractEdge_adj_iff.mp hd
      have hx₁S : x₁ ∈ S := Set.mem_preimage.mpr (hx₁_eq.symm ▸ d₁.2)
      have hy₁S : y₁ ∈ S := Set.mem_preimage.mpr (hy₁_eq.symm ▸ d₂.2)
      have hadj_S : (G.induce S).Adj ⟨x₁, hx₁S⟩ ⟨y₁, hy₁S⟩ := hx₁y₁
      exact (hrel ha hx₁S (ha_eq.trans hx₁_eq.symm)).trans
        (hadj_S.reachable.trans (ih hy₁S hb hy₁_eq hb_eq))
  exact hwalk p hx hy rfl rfl

/-- **Connected Induced-Subgraph Fibers of Contraction Maps**: for any contraction map
`f : BareRep G → BareRep H` and `w : W`, `f ⁻¹' {.vert w}` equals the bare representation of the
subgraph induced by `S := {u : V | f (.vert u) = .vert w}`, and `G.induce S` is connected. -/
theorem IsContractionMap.preimage_vert_eq_induce_and_connected {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} {f : BareRep G → BareRep H}
    (hf : IsContractionMap G H f) (w : W) :
    let S : Set V := {u : V | f (.vert u) = .vert w}
    f ⁻¹' ({.vert w} : Set (BareRep H)) =
      subgraphBareSet (SimpleGraph.Subgraph.induce (⊤ : G.Subgraph) S) ∧
    (G.induce S).Connected := by
  refine ⟨preimage_singleton_vert_eq_subgraphBareSet_induce hf.continuous hf.collapsesMonoEdges w,
    ?_⟩
  induction hf with
  | iso e =>
    have hset : {u : _ | isoBareHomeomorph e (.vert u) = .vert w} = {e.symm w} := by
      ext u; simp only [Set.mem_ofPred_eq, isoBareHomeomorph_apply, homBareMap_vert,
        BareRep.vert.injEq, Set.mem_singleton_iff]
      change e u = w ↔ u = e.symm w
      exact ⟨fun h ↦ by rw [← h, e.symm_apply_apply], fun h ↦ by rw [h, e.apply_symm_apply]⟩
    rw [hset, SimpleGraph.connected_iff]
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨e.symm w, rfl⟩⟩⟩
    exact (show (⟨a, ha⟩ : ({e.symm w} : Set _)) = ⟨b, hb⟩ from Subtype.ext (ha.trans hb.symm)) ▸
      .refl _
  | step hadj _ ih => exact connected_induce_preimage_contractProj hadj (ih w)

/-- Existential form of `IsContractionMap.preimage_vert_eq_induce_and_connected`. -/
theorem IsContractionMap.exists_connected_induce_preimage_vert {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} {f : BareRep G → BareRep H}
    (hf : IsContractionMap G H f) (w : W) :
    ∃ S : Set V,
      f ⁻¹' ({.vert w} : Set (BareRep H)) =
        subgraphBareSet (SimpleGraph.Subgraph.induce (⊤ : G.Subgraph) S) ∧
      (G.induce S).Connected :=
  ⟨{u : V | f (.vert u) = .vert w}, hf.preimage_vert_eq_induce_and_connected w⟩

end ContractionFibers

end Papers.arxiv_2507_13968
