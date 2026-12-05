module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared DeLeo, "Graph shadows and
   edge-regular graphs", arXiv:2504.08587, https://arxiv.org/abs/2504.08587. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceRegular.Defs
public import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Graph Shadow Constructions and Neighbor Counting API

Foundational definitions, graph-isomorphism invariance, degeneracies, and exact degree and
common-neighbor counting formulas for the single-distance `(m, x)`-shadow, multi-distance
`(m, X)`-shadow, and generalized `(H, x)`-shadow of a simple graph (`arXiv:2504.08587`, dated
`2025-04-11`).

## Main declarations

* `Papers.arxiv_2504_08587.genShadowGraph`: generalized `(H, x)`-shadow on `V × W`, with
  `genShadowGraphCongr`, `genShadowGraphPermH`, and exact degree/common-neighbor formulas.
* `Papers.arxiv_2504_08587.shadowGraph`: single-distance `(m, x)`-shadow on `V × Fin m`,
  identified with `genShadowGraph G (⊤ : SimpleGraph (Fin m)) x`, together with
  `shadowGraphOneIso` (`m = 1`), `shadowGraph_zero_eq_boxProd`, `shadowGraphZeroIsoBoxProd`
  (`x = 0`), and counting specializations.
* `Papers.arxiv_2504_08587.multiShadowGraph`: multi-distance `(m, X)`-shadow on `V × Fin m`,
  with `multiShadowGraph_singleton`, `multiShadowGraphCongr`, and exact degree and
  common-neighbor formulas.
* Distance-sphere / neighbor-set bridges (`distSphereFinset_one`, `distSphere_one_coe`,
  `card_distSphere_one`, `ncard_distSphere_one_inter_one`, `ncard_distSphere_zero_inter_self`,
  `ncard_distSphere_zero_inter_one_self`, `ncard_distSphere_zero_inter_zero_of_ne`,
  `ncard_distSphere_inter_symm`, `ncard_distSphere_inter_self`).

## Source correspondence

Corresponds to the graph-shadow definitions and structural counting identities of
`main.tex`:
* `\label{def: Shadow}`: `shadowGraph`, `shadowGraph_def`, `shadowGraph_adj`,
  `shadowGraphCongr`, `shadowGraphOneIso`.
* `\label{prop:Cartesian}`: `shadowGraph_zero_eq_boxProd`, `shadowGraphZeroIsoBoxProd`.
* `\label{def: MultiShadow}`: `multiShadowGraph`, `multiShadowGraph_def`, `multiShadowGraph_adj`,
  `multiShadowGraph_singleton`, `multiShadowGraphCongr`.
* `\label{def: GeneralizedShadow}` and following ordering-independence remark:
  `genShadowGraph`, `genShadowGraph_def`, `genShadowGraph_adj`, `genShadowGraphCongr`,
  `genShadowGraphPermH`, `genShadowGraph_top_fin`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_08587

open SimpleGraph

/-! ### Generalized shadow graph -/

section GeneralizedShadow

/-- The generalized `(H, x)`-shadow of `G` on `V × W`: vertices `(u.1, u.2)` and `(v.1, v.2)`
in the same `H`-fiber (`u.2 = v.2`) are adjacent iff `G.Adj u.1 v.1`, while vertices in
`H`-adjacent fibers (`H.Adj u.2 v.2`) are adjacent iff `G.edist u.1 v.1 = x`. -/
def genShadowGraph {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (x : ℕ) :
    SimpleGraph (V × W) where
  Adj u v := (u.2 = v.2 ∧ G.Adj u.1 v.1) ∨ (H.Adj u.2 v.2 ∧ G.edist u.1 v.1 = x)
  symm.symm u v h := by
    rcases h with ⟨h2, h1⟩ | ⟨h2, h1⟩
    · exact Or.inl ⟨h2.symm, h1.symm⟩
    · exact Or.inr ⟨h2.symm, SimpleGraph.edist_comm.trans h1⟩
  loopless.irrefl u h := by
    rcases h with ⟨_, h1⟩ | ⟨h2, _⟩
    · exact G.irrefl h1
    · exact H.irrefl h2

/-- Definitional unfolding of adjacency in `genShadowGraph`. -/
theorem genShadowGraph_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (x : ℕ)
    (u v : V × W) :
    (genShadowGraph G H x).Adj u v =
      ((u.2 = v.2 ∧ G.Adj u.1 v.1) ∨ (H.Adj u.2 v.2 ∧ G.edist u.1 v.1 = x)) := rfl

/-- Characterization of adjacency in `genShadowGraph`. -/
@[simp, grind =]
theorem genShadowGraph_adj {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {x : ℕ}
    {u v : V × W} :
    (genShadowGraph G H x).Adj u v ↔
      (u.2 = v.2 ∧ G.Adj u.1 v.1) ∨ (H.Adj u.2 v.2 ∧ G.edist u.1 v.1 = x) := Iff.rfl

/-- Adjacency in the same fiber of `genShadowGraph G H x` reduces to adjacency in `G`. -/
theorem genShadowGraph_adj_same {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {x : ℕ}
    {u v : V} {i : W} : (genShadowGraph G H x).Adj (u, i) (v, i) ↔ G.Adj u v := by
  simp

/-- Adjacency across distinct fibers of `genShadowGraph G H x` requires `H.Adj` and distance `x`. -/
theorem genShadowGraph_adj_ne {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {x : ℕ}
    {u v : V} {i j : W} (hij : i ≠ j) :
    (genShadowGraph G H x).Adj (u, i) (v, j) ↔ H.Adj i j ∧ G.edist u v = x := by
  simp [hij]

/-- Classical `DecidableRel` instance for adjacency in `genShadowGraph`. -/
noncomputable instance instDecidableRelGenShadowGraphAdj {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) (x : ℕ) :
    DecidableRel (genShadowGraph G H x).Adj :=
  fun _ _ ↦ Classical.propDecidable _

/-- Graph isomorphisms `G ≃g G'` and `H ≃g H'` induce an isomorphism of generalized shadows
`genShadowGraph G H x ≃g genShadowGraph G' H' x`. -/
def genShadowGraphCongr {V V' W W' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (eG : G ≃g G') (eH : H ≃g H') (x : ℕ) :
    genShadowGraph G H x ≃g genShadowGraph G' H' x where
  toEquiv := Equiv.prodCongr eG.toEquiv eH.toEquiv
  map_rel_iff' {a b} := by
    simp only [Equiv.prodCongr_apply, RelIso.coe_fn_toEquiv, Prod.map_fst, Prod.map_snd,
      genShadowGraph_adj, eH.injective.eq_iff, eG.map_adj_iff, eH.map_adj_iff, eG.edist_eq]

@[simp, grind =]
theorem genShadowGraphCongr_apply {V V' W W' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (eG : G ≃g G') (eH : H ≃g H') (x : ℕ)
    (u : V × W) : genShadowGraphCongr eG eH x u = (eG u.1, eH u.2) := rfl

@[simp, grind =]
theorem genShadowGraphCongr_symm_apply {V V' W W' : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {H : SimpleGraph W} {H' : SimpleGraph W'} (eG : G ≃g G')
    (eH : H ≃g H') (x : ℕ) (u : V' × W') :
    (genShadowGraphCongr eG eH x).symm u = (eG.symm u.1, eH.symm u.2) := rfl

/-- Permuting or relabeling the fiber graph `H` via `eH : H ≃g H'` preserves the isomorphism
class of `genShadowGraph G H x`. -/
def genShadowGraphPermH {V W W' : Type*} (G : SimpleGraph V) {H : SimpleGraph W}
    {H' : SimpleGraph W'} (eH : H ≃g H') (x : ℕ) :
    genShadowGraph G H x ≃g genShadowGraph G H' x :=
  genShadowGraphCongr Iso.refl eH x

@[simp, grind =]
theorem genShadowGraphPermH_apply {V W W' : Type*} (G : SimpleGraph V) {H : SimpleGraph W}
    {H' : SimpleGraph W'} (eH : H ≃g H') (x : ℕ) (u : V × W) :
    genShadowGraphPermH G eH x u = (u.1, eH u.2) := rfl

@[simp, grind =]
theorem genShadowGraphPermH_symm_apply {V W W' : Type*} (G : SimpleGraph V) {H : SimpleGraph W}
    {H' : SimpleGraph W'} (eH : H ≃g H') (x : ℕ) (u : V × W') :
    (genShadowGraphPermH G eH x).symm u = (u.1, eH.symm u.2) := rfl

end GeneralizedShadow

/-! ### Single-distance shadow graph -/

section SingleShadow

/-- The single-distance `(m, x)`-shadow graph of `G` on `V × Fin m`: vertices in the same copy
(`u.2 = v.2`) are adjacent iff `G.Adj u.1 v.1`, while vertices in distinct copies (`u.2 ≠ v.2`)
are adjacent iff `G.edist u.1 v.1 = x`. -/
def shadowGraph {V : Type*} (G : SimpleGraph V) (m x : ℕ) : SimpleGraph (V × Fin m) where
  Adj u v := (u.2 = v.2 ∧ G.Adj u.1 v.1) ∨ (u.2 ≠ v.2 ∧ G.edist u.1 v.1 = x)
  symm.symm u v h := by
    rcases h with ⟨h2, h1⟩ | ⟨h2, h1⟩
    · exact Or.inl ⟨h2.symm, h1.symm⟩
    · exact Or.inr ⟨h2.symm, SimpleGraph.edist_comm.trans h1⟩
  loopless.irrefl u h := by
    rcases h with ⟨_, h1⟩ | ⟨h2, _⟩
    · exact G.irrefl h1
    · exact h2 rfl

/-- Definitional unfolding of adjacency in `shadowGraph`. -/
theorem shadowGraph_def {V : Type*} (G : SimpleGraph V) (m x : ℕ) (u v : V × Fin m) :
    (shadowGraph G m x).Adj u v =
      ((u.2 = v.2 ∧ G.Adj u.1 v.1) ∨ (u.2 ≠ v.2 ∧ G.edist u.1 v.1 = x)) := rfl

/-- Characterization of adjacency in `shadowGraph`. -/
@[simp, grind =]
theorem shadowGraph_adj {V : Type*} {G : SimpleGraph V} {m x : ℕ} {u v : V × Fin m} :
    (shadowGraph G m x).Adj u v ↔
      (u.2 = v.2 ∧ G.Adj u.1 v.1) ∨ (u.2 ≠ v.2 ∧ G.edist u.1 v.1 = x) := Iff.rfl

/-- Adjacency within the same copy of `shadowGraph G m x` reduces to adjacency in `G`. -/
theorem shadowGraph_adj_same {V : Type*} {G : SimpleGraph V} {m x : ℕ} {u v : V} {i : Fin m} :
    (shadowGraph G m x).Adj (u, i) (v, i) ↔ G.Adj u v := by
  simp

/-- Adjacency across distinct copies of `shadowGraph G m x` reduces to `G.edist u v = x`. -/
theorem shadowGraph_adj_ne {V : Type*} {G : SimpleGraph V} {m x : ℕ} {u v : V}
    {i j : Fin m} (hij : i ≠ j) :
    (shadowGraph G m x).Adj (u, i) (v, j) ↔ G.edist u v = x := by
  simp [hij]

/-- Classical `DecidableRel` instance for adjacency in `shadowGraph`. -/
noncomputable instance instDecidableRelShadowGraphAdj {V : Type*}
    (G : SimpleGraph V) (m x : ℕ) : DecidableRel (shadowGraph G m x).Adj :=
  fun _ _ ↦ Classical.propDecidable _

/-- The `(m, x)`-shadow graph coincides with the generalized shadow against the complete graph
`⊤ : SimpleGraph (Fin m)`. -/
theorem genShadowGraph_top_fin {V : Type*} (G : SimpleGraph V) (m x : ℕ) :
    genShadowGraph G (⊤ : SimpleGraph (Fin m)) x = shadowGraph G m x := by
  ext u v
  simp only [genShadowGraph_adj, shadowGraph_adj, top_adj]

/-- A graph isomorphism `e : G ≃g H` induces an isomorphism
`shadowGraph G m x ≃g shadowGraph H m x`. -/
def shadowGraphCongr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (m x : ℕ) : shadowGraph G m x ≃g shadowGraph H m x where
  toEquiv := Equiv.prodCongr e.toEquiv (Equiv.refl (Fin m))
  map_rel_iff' {a b} := by
    simp only [Equiv.prodCongr_apply, Equiv.coe_refl, RelIso.coe_fn_toEquiv, Prod.map_fst,
      Prod.map_snd, id_eq, shadowGraph_adj, e.map_adj_iff, e.edist_eq]

@[simp, grind =]
theorem shadowGraphCongr_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (m x : ℕ) (u : V × Fin m) :
    shadowGraphCongr e m x u = (e u.1, u.2) := rfl

@[simp, grind =]
theorem shadowGraphCongr_symm_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (m x : ℕ) (u : W × Fin m) :
    (shadowGraphCongr e m x).symm u = (e.symm u.1, u.2) := rfl

/-- The `(1, x)`-shadow of `G` is isomorphic to `G`. -/
def shadowGraphOneIso {V : Type*} (G : SimpleGraph V) (x : ℕ) : shadowGraph G 1 x ≃g G where
  toEquiv := Equiv.prodUnique V (Fin 1)
  map_rel_iff' {a b} := by
    have hfin : a.2 = b.2 := Subsingleton.elim _ _
    simp [shadowGraph_adj, hfin]

@[simp, grind =]
theorem shadowGraphOneIso_apply {V : Type*} (G : SimpleGraph V) (x : ℕ) (u : V × Fin 1) :
    shadowGraphOneIso G x u = u.1 := rfl

@[simp, grind =]
theorem shadowGraphOneIso_symm_apply {V : Type*} (G : SimpleGraph V) (x : ℕ) (v : V) :
    (shadowGraphOneIso G x).symm v = (v, 0) := rfl

/-- The `0`-distance shadow `shadowGraph G m 0` equals the Cartesian product `G □ ⊤`. -/
theorem shadowGraph_zero_eq_boxProd {V : Type*} (G : SimpleGraph V) (m : ℕ) :
    shadowGraph G m 0 = G □ (⊤ : SimpleGraph (Fin m)) := by
  ext u v
  simp only [shadowGraph_adj, boxProd_adj, top_adj, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff]
  tauto

/-- Isomorphism between the `0`-distance shadow `shadowGraph G m 0` and `G □ ⊤`. -/
def shadowGraphZeroIsoBoxProd {V : Type*} (G : SimpleGraph V) (m : ℕ) :
    shadowGraph G m 0 ≃g G □ (⊤ : SimpleGraph (Fin m)) where
  toEquiv := Equiv.refl (V × Fin m)
  map_rel_iff' := by
    intro a b
    rw [← shadowGraph_zero_eq_boxProd]
    rfl

@[simp, grind =]
theorem shadowGraphZeroIsoBoxProd_apply {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (u : V × Fin m) : shadowGraphZeroIsoBoxProd G m u = u := rfl

@[simp, grind =]
theorem shadowGraphZeroIsoBoxProd_symm_apply {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (u : V × Fin m) : (shadowGraphZeroIsoBoxProd G m).symm u = u := rfl

end SingleShadow

/-! ### Multi-distance shadow graph -/

section MultiShadow

/-- The multi-distance `(m, X)`-shadow graph of `G` on `V × Fin m`: vertices in the same copy
(`u.2 = v.2`) are adjacent iff `G.Adj u.1 v.1`, while vertices in distinct copies (`u.2 ≠ v.2`)
are adjacent iff `G.edist u.1 v.1 = k` for some `k ∈ X`. -/
def multiShadowGraph {V : Type*} (G : SimpleGraph V) (m : ℕ) (X : Finset ℕ) :
    SimpleGraph (V × Fin m) where
  Adj u v :=
    (u.2 = v.2 ∧ G.Adj u.1 v.1) ∨ (u.2 ≠ v.2 ∧ ∃ k ∈ X, G.edist u.1 v.1 = k)
  symm.symm u v h := by
    rcases h with ⟨h2, h1⟩ | ⟨h2, k, hk, h1⟩
    · exact Or.inl ⟨h2.symm, h1.symm⟩
    · exact Or.inr ⟨h2.symm, k, hk, SimpleGraph.edist_comm.trans h1⟩
  loopless.irrefl u h := by
    rcases h with ⟨_, h1⟩ | ⟨h2, _⟩
    · exact G.irrefl h1
    · exact h2 rfl

/-- Definitional unfolding of adjacency in `multiShadowGraph`. -/
theorem multiShadowGraph_def {V : Type*} (G : SimpleGraph V) (m : ℕ) (X : Finset ℕ)
    (u v : V × Fin m) :
    (multiShadowGraph G m X).Adj u v =
      ((u.2 = v.2 ∧ G.Adj u.1 v.1) ∨ (u.2 ≠ v.2 ∧ ∃ k ∈ X, G.edist u.1 v.1 = k)) := rfl

/-- Characterization of adjacency in `multiShadowGraph`. -/
@[simp, grind =]
theorem multiShadowGraph_adj {V : Type*} {G : SimpleGraph V} {m : ℕ} {X : Finset ℕ}
    {u v : V × Fin m} :
    (multiShadowGraph G m X).Adj u v ↔
      (u.2 = v.2 ∧ G.Adj u.1 v.1) ∨ (u.2 ≠ v.2 ∧ ∃ k ∈ X, G.edist u.1 v.1 = k) := Iff.rfl

/-- Adjacency within the same copy of `multiShadowGraph G m X` reduces to adjacency in `G`. -/
theorem multiShadowGraph_adj_same {V : Type*} {G : SimpleGraph V} {m : ℕ} {X : Finset ℕ}
    {u v : V} {i : Fin m} : (multiShadowGraph G m X).Adj (u, i) (v, i) ↔ G.Adj u v := by
  simp

/-- Adjacency across distinct copies of `multiShadowGraph G m X` means `G.edist u v ∈ X`. -/
theorem multiShadowGraph_adj_ne {V : Type*} {G : SimpleGraph V} {m : ℕ} {X : Finset ℕ}
    {u v : V} {i j : Fin m} (hij : i ≠ j) :
    (multiShadowGraph G m X).Adj (u, i) (v, j) ↔ ∃ k ∈ X, G.edist u v = k := by
  simp [hij]

/-- Classical `DecidableRel` instance for adjacency in `multiShadowGraph`. -/
noncomputable instance instDecidableRelMultiShadowGraphAdj {V : Type*}
    (G : SimpleGraph V) (m : ℕ) (X : Finset ℕ) :
    DecidableRel (multiShadowGraph G m X).Adj :=
  fun _ _ ↦ Classical.propDecidable _

/-- A singleton-distance multi-shadow equals the corresponding single-distance shadow. -/
theorem multiShadowGraph_singleton {V : Type*} (G : SimpleGraph V) (m x : ℕ) :
    multiShadowGraph G m {x} = shadowGraph G m x := by
  ext u v
  simp only [multiShadowGraph_adj, shadowGraph_adj, Finset.mem_singleton, exists_eq_left]

/-- A graph isomorphism `e : G ≃g H` induces `multiShadowGraph G m X ≃g multiShadowGraph H m X`. -/
def multiShadowGraphCongr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (m : ℕ) (X : Finset ℕ) :
    multiShadowGraph G m X ≃g multiShadowGraph H m X where
  toEquiv := Equiv.prodCongr e.toEquiv (Equiv.refl (Fin m))
  map_rel_iff' {a b} := by
    simp only [Equiv.prodCongr_apply, Equiv.coe_refl, RelIso.coe_fn_toEquiv, Prod.map_fst,
      Prod.map_snd, id_eq, multiShadowGraph_adj, e.map_adj_iff, e.edist_eq]

@[simp, grind =]
theorem multiShadowGraphCongr_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (m : ℕ) (X : Finset ℕ) (u : V × Fin m) :
    multiShadowGraphCongr e m X u = (e u.1, u.2) := rfl

@[simp, grind =]
theorem multiShadowGraphCongr_symm_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (m : ℕ) (X : Finset ℕ) (u : W × Fin m) :
    (multiShadowGraphCongr e m X).symm u = (e.symm u.1, u.2) := rfl

end MultiShadow

/-! ### Distance-sphere and neighbor-set bridges -/

section SphereBridges

variable {V : Type*} [Fintype V]

/-- The finite distance sphere of radius `1` equals `G.neighborFinset v`. -/
theorem distSphereFinset_one (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.distSphereFinset v 1 = G.neighborFinset v := by
  ext w
  simp [SimpleGraph.mem_distSphereFinset, SimpleGraph.edist_eq_one_iff_adj]

/-- The distance sphere of radius `1` as a `Set` equals `G.neighborSet v`. -/
theorem distSphere_one_coe (G : SimpleGraph V) (v : V) :
    (G.distSphereFinset v 1 : Set V) = G.neighborSet v := by
  rw [SimpleGraph.coe_distSphereFinset, SimpleGraph.distSphere_one]

/-- The distance sphere of radius `1` has cardinality `G.degree v`. -/
theorem card_distSphere_one (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.distSphereFinset v 1).card = G.degree v := by
  rw [distSphereFinset_one, SimpleGraph.card_neighborFinset_eq_degree]

/-- The `Set.ncard` intersection of radius-`1` spheres equals
`Fintype.card (G.commonNeighbors u v)`. -/
theorem ncard_distSphere_one_inter_one (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    ((G.distSphereFinset u 1 : Set V) ∩ G.distSphereFinset v 1).ncard =
      Fintype.card (G.commonNeighbors u v) := by
  rw [distSphere_one_coe, distSphere_one_coe]
  exact (Set.fintypeCard_eq_ncard (G.commonNeighbors u v)).symm

/-- The radius-`0` sphere intersected with itself has `ncard` equal to `1`. -/
theorem ncard_distSphere_zero_inter_self (G : SimpleGraph V) (v : V) :
    ((G.distSphereFinset v 0 : Set V) ∩ G.distSphereFinset v 0).ncard = 1 := by
  rw [SimpleGraph.distSphereFinset_zero, Set.inter_self, Finset.coe_singleton, Set.ncard_singleton]

/-- The radius-`0` and radius-`1` spheres around the same vertex are disjoint. -/
theorem ncard_distSphere_zero_inter_one_self (G : SimpleGraph V) (v : V) :
    ((G.distSphereFinset v 0 : Set V) ∩ G.distSphereFinset v 1).ncard = 0 := by
  rw [SimpleGraph.distSphereFinset_zero, Finset.coe_singleton, distSphere_one_coe,
    Set.singleton_inter_eq_empty.mpr G.notMem_neighborSet_self, Set.ncard_empty]

/-- Radius-`0` spheres centered at distinct vertices are disjoint. -/
theorem ncard_distSphere_zero_inter_zero_of_ne (G : SimpleGraph V) {u v : V} (h : u ≠ v) :
    ((G.distSphereFinset u 0 : Set V) ∩ G.distSphereFinset v 0).ncard = 0 := by
  rw [SimpleGraph.distSphereFinset_zero, SimpleGraph.distSphereFinset_zero, Finset.coe_singleton,
    Finset.coe_singleton, Set.singleton_inter_eq_empty.mpr (by simpa using h), Set.ncard_empty]

/-- Symmetry of distance-sphere intersection cardinality. -/
theorem ncard_distSphere_inter_symm (G : SimpleGraph V) (u v : V) (x y : ℕ) :
    ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v y).ncard =
      ((G.distSphereFinset v y : Set V) ∩ G.distSphereFinset u x).ncard := by
  rw [Set.inter_comm]

/-- Self-intersection of a distance sphere has `ncard` equal to its `Finset.card`. -/
theorem ncard_distSphere_inter_self (G : SimpleGraph V) (v : V) (x : ℕ) :
    ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset v x).ncard =
      (G.distSphereFinset v x).card := by
  rw [Set.inter_self, Set.ncard_coe_finset]

end SphereBridges

/-! ### Degree and common-neighbor counting for `genShadowGraph` -/

section GenShadowCounting

variable {V W : Type*} [Fintype V] [Fintype W]

omit [Fintype W] in
private lemma neighborSet_genShadowGraph (G : SimpleGraph V) (H : SimpleGraph W) (x : ℕ)
    (v : V) (i : W) :
    (genShadowGraph G H x).neighborSet (v, i) =
      (G.neighborSet v ×ˢ ({i} : Set W)) ∪
        ((G.distSphereFinset v x : Set V) ×ˢ H.neighborSet i) := by
  ext ⟨u, j⟩
  simp only [SimpleGraph.mem_neighborSet, genShadowGraph_adj, Set.mem_union, Set.mem_prod,
    Set.mem_singleton_iff, Finset.mem_coe, SimpleGraph.mem_distSphereFinset]
  tauto

/-- Vertex degree in `genShadowGraph G H x`. -/
theorem degree_genShadowGraph (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (x : ℕ) (v : V) (i : W) :
    (genShadowGraph G H x).degree (v, i) =
      G.degree v + H.degree i * (G.distSphereFinset v x).card := by
  rw [← SimpleGraph.ncard_neighborSet, neighborSet_genShadowGraph]
  have hdisj : Disjoint (G.neighborSet v ×ˢ ({i} : Set W))
      ((G.distSphereFinset v x : Set V) ×ˢ H.neighborSet i) := by
    rw [Set.disjoint_left]
    rintro ⟨u, j⟩ ⟨_, hj⟩ ⟨_, hji⟩
    rw [Set.mem_singleton_iff] at hj
    subst hj
    exact H.irrefl hji
  rw [Set.ncard_union_eq hdisj, Set.ncard_prod, Set.ncard_prod, Set.ncard_singleton, mul_one,
    SimpleGraph.ncard_neighborSet, SimpleGraph.ncard_neighborSet, Set.ncard_coe_finset, mul_comm]

/-- Common neighbors of two vertices in the same fiber of `genShadowGraph G H x`. -/
theorem card_commonNeighbors_genShadowGraph_same (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (x : ℕ) (u v : V) (i : W) :
    Fintype.card ((genShadowGraph G H x).commonNeighbors (u, i) (v, i)) =
      Fintype.card (G.commonNeighbors u v) +
        H.degree i * ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard := by
  have hset : (genShadowGraph G H x).commonNeighbors (u, i) (v, i) =
      (G.commonNeighbors u v ×ˢ ({i} : Set W)) ∪
        (((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x) ×ˢ H.neighborSet i) := by
    ext ⟨w, k⟩
    simp only [SimpleGraph.mem_commonNeighbors, genShadowGraph_adj, Set.mem_union, Set.mem_prod,
      Set.mem_singleton_iff, Set.mem_inter_iff, Finset.mem_coe, SimpleGraph.mem_distSphereFinset]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hi1, hadj1⟩ | ⟨hadjH1, hd1⟩, ⟨hi2, hadj2⟩ | ⟨hadjH2, hd2⟩⟩
      · exact Or.inl ⟨⟨hadj1, hadj2⟩, hi1.symm⟩
      · exact (H.ne_of_adj hadjH2 hi1).elim
      · exact (H.ne_of_adj hadjH1 hi2).elim
      · exact Or.inr ⟨⟨hd1, hd2⟩, hadjH1⟩
    · rintro (⟨⟨hadj1, hadj2⟩, rfl⟩ | ⟨⟨hd1, hd2⟩, hadjH⟩)
      · exact ⟨Or.inl ⟨rfl, hadj1⟩, Or.inl ⟨rfl, hadj2⟩⟩
      · exact ⟨Or.inr ⟨hadjH, hd1⟩, Or.inr ⟨hadjH, hd2⟩⟩
  have hdisj : Disjoint (G.commonNeighbors u v ×ˢ ({i} : Set W))
      (((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x) ×ˢ H.neighborSet i) := by
    rw [Set.disjoint_left]
    rintro ⟨w, k⟩ ⟨_, hk⟩ ⟨_, hki⟩
    rw [Set.mem_singleton_iff] at hk
    subst hk
    exact H.irrefl hki
  rw [Set.fintypeCard_eq_ncard, hset, Set.ncard_union_eq hdisj, Set.ncard_prod, Set.ncard_prod,
    Set.ncard_singleton, mul_one, ← Set.fintypeCard_eq_ncard (G.commonNeighbors u v),
    SimpleGraph.ncard_neighborSet, mul_comm]

/-- Common neighbors of two vertices in `H`-adjacent fibers of `genShadowGraph G H x`. -/
theorem card_commonNeighbors_genShadowGraph_adj (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel H.Adj] (x : ℕ) (v w : V) {i j : W} (hij : H.Adj i j) :
    Fintype.card ((genShadowGraph G H x).commonNeighbors (v, i) (w, j)) =
      ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w x).ncard +
        ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w 1).ncard +
        Fintype.card (H.commonNeighbors i j) *
          ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard := by
  have hne : i ≠ j := H.ne_of_adj hij
  let s₁ := ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w x) ×ˢ ({i} : Set W)
  let s₂ := ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w 1) ×ˢ ({j} : Set W)
  let s₃ := ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x) ×ˢ H.commonNeighbors i j
  have hset : (genShadowGraph G H x).commonNeighbors (v, i) (w, j) = s₁ ∪ s₂ ∪ s₃ := by
    ext ⟨u, k⟩
    simp only [s₁, s₂, s₃, SimpleGraph.mem_commonNeighbors, genShadowGraph_adj, Set.mem_union,
      Set.mem_prod, Set.mem_inter_iff, distSphere_one_coe, SimpleGraph.mem_neighborSet,
      Finset.mem_coe, SimpleGraph.mem_distSphereFinset, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hi, hvu⟩ | ⟨hik, hdx1⟩, ⟨hj, hwu⟩ | ⟨hjk, hdx2⟩⟩
      · exact (hne (hi.trans hj.symm)).elim
      · exact Or.inl (Or.inl ⟨⟨hvu, hdx2⟩, hi.symm⟩)
      · exact Or.inl (Or.inr ⟨⟨hdx1, hwu⟩, hj.symm⟩)
      · exact Or.inr ⟨⟨hdx1, hdx2⟩, ⟨hik, hjk⟩⟩
    · rintro ((⟨⟨hvu, hdx2⟩, rfl⟩ | ⟨⟨hdx1, hwu⟩, rfl⟩) | ⟨⟨hdx1, hdx2⟩, ⟨hik, hjk⟩⟩)
      · exact ⟨Or.inl ⟨rfl, hvu⟩, Or.inr ⟨hij.symm, hdx2⟩⟩
      · exact ⟨Or.inr ⟨hij, hdx1⟩, Or.inl ⟨rfl, hwu⟩⟩
      · exact ⟨Or.inr ⟨hik, hdx1⟩, Or.inr ⟨hjk, hdx2⟩⟩
  have h12 : Disjoint s₁ s₂ := by
    rw [Set.disjoint_left]
    rintro ⟨u, k⟩ ⟨_, hk1⟩ ⟨_, hk2⟩
    exact hne ((Set.mem_singleton_iff.mp hk1).symm.trans (Set.mem_singleton_iff.mp hk2))
  have h123 : Disjoint (s₁ ∪ s₂) s₃ := by
    rw [Set.disjoint_left]
    rintro ⟨u, k⟩ (⟨_, hk⟩ | ⟨_, hk⟩) ⟨_, hik, hjk⟩
    · rw [Set.mem_singleton_iff.mp hk] at hik; exact H.irrefl hik
    · rw [Set.mem_singleton_iff.mp hk] at hjk; exact H.irrefl hjk
  rw [Set.fintypeCard_eq_ncard, hset, Set.ncard_union_eq h123, Set.ncard_union_eq h12]
  simp only [s₁, s₂, s₃, Set.ncard_prod, Set.ncard_singleton, mul_one]
  rw [← Set.fintypeCard_eq_ncard (H.commonNeighbors i j),
    mul_comm _ (Fintype.card (H.commonNeighbors i j))]

/-- Common neighbors of two vertices in distinct non-`H`-adjacent fibers of
`genShadowGraph G H x`. -/
theorem card_commonNeighbors_genShadowGraph_ne_not_adj (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel H.Adj] (x : ℕ) (v w : V) {i j : W} (hne : i ≠ j) (hnadj : ¬ H.Adj i j) :
    Fintype.card ((genShadowGraph G H x).commonNeighbors (v, i) (w, j)) =
      Fintype.card (H.commonNeighbors i j) *
        ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard := by
  have hset : (genShadowGraph G H x).commonNeighbors (v, i) (w, j) =
      ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x) ×ˢ H.commonNeighbors i j := by
    ext ⟨u, k⟩
    simp only [SimpleGraph.mem_commonNeighbors, genShadowGraph_adj, Set.mem_prod,
      Set.mem_inter_iff, Finset.mem_coe, SimpleGraph.mem_distSphereFinset]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hi, _⟩ | ⟨hik, hdx1⟩, ⟨hj, _⟩ | ⟨hjk, hdx2⟩⟩
      · exact (hne (hi.trans hj.symm)).elim
      · exact (hnadj (hi ▸ hjk.symm)).elim
      · exact (hnadj (hj ▸ hik)).elim
      · exact ⟨⟨hdx1, hdx2⟩, ⟨hik, hjk⟩⟩
    · rintro ⟨⟨hdx1, hdx2⟩, ⟨hik, hjk⟩⟩
      exact ⟨Or.inr ⟨hik, hdx1⟩, Or.inr ⟨hjk, hdx2⟩⟩
  rw [Set.fintypeCard_eq_ncard, hset, Set.ncard_prod,
    ← Set.fintypeCard_eq_ncard (H.commonNeighbors i j), mul_comm]

end GenShadowCounting

/-! ### Degree and common-neighbor counting for `shadowGraph` -/

section SingleShadowCounting

variable {V : Type*} [Fintype V]

/-- Vertex degree in `shadowGraph G m x`. -/
theorem degree_shadowGraph (G : SimpleGraph V) [DecidableRel G.Adj] (m x : ℕ)
    (v : V) (i : Fin m) :
    (shadowGraph G m x).degree (v, i) = G.degree v + (m - 1) * (G.distSphereFinset v x).card := by
  rw [← SimpleGraph.ncard_neighborSet, ← genShadowGraph_top_fin, SimpleGraph.ncard_neighborSet,
    degree_genShadowGraph, complete_graph_degree, Fintype.card_fin]

/-- Common neighbors of two vertices in the same copy of `shadowGraph G m x`. -/
theorem card_commonNeighbors_shadowGraph_same (G : SimpleGraph V) [DecidableRel G.Adj]
    (m x : ℕ) (u v : V) (i : Fin m) :
    Fintype.card ((shadowGraph G m x).commonNeighbors (u, i) (v, i)) =
      Fintype.card (G.commonNeighbors u v) +
        (m - 1) * ((G.distSphereFinset u x : Set V) ∩ G.distSphereFinset v x).ncard := by
  rw [Set.fintypeCard_eq_ncard, SimpleGraph.commonNeighbors, ← genShadowGraph_top_fin,
    ← SimpleGraph.commonNeighbors,
    ← Set.fintypeCard_eq_ncard
      ((genShadowGraph G (⊤ : SimpleGraph (Fin m)) x).commonNeighbors (u, i) (v, i)),
    card_commonNeighbors_genShadowGraph_same, complete_graph_degree, Fintype.card_fin]

/-- Common neighbors of two vertices in distinct copies of `shadowGraph G m x`. -/
theorem card_commonNeighbors_shadowGraph_ne (G : SimpleGraph V) (m x : ℕ)
    (v w : V) {i j : Fin m} (hij : i ≠ j) :
    Fintype.card ((shadowGraph G m x).commonNeighbors (v, i) (w, j)) =
      ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w x).ncard +
        ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w 1).ncard +
        (m - 2) * ((G.distSphereFinset v x : Set V) ∩ G.distSphereFinset w x).ncard := by
  rw [Set.fintypeCard_eq_ncard, SimpleGraph.commonNeighbors, ← genShadowGraph_top_fin,
    ← SimpleGraph.commonNeighbors,
    ← Set.fintypeCard_eq_ncard
      ((genShadowGraph G (⊤ : SimpleGraph (Fin m)) x).commonNeighbors (v, i) (w, j)),
    card_commonNeighbors_genShadowGraph_adj G (⊤ : SimpleGraph (Fin m)) x v w
      ((top_adj i j).mpr hij),
    SimpleGraph.card_commonNeighbors_top hij, Fintype.card_fin]

end SingleShadowCounting

/-! ### Degree and common-neighbor counting for `multiShadowGraph` -/

section MultiShadowCounting

variable {V : Type*} [Fintype V]

private noncomputable def multiSphereSet (G : SimpleGraph V) (v : V) (X : Finset ℕ) : Set V :=
  ⋃ k ∈ X, (G.distSphereFinset v k : Set V)

private lemma mem_multiSphereSet {G : SimpleGraph V} {v u : V} {X : Finset ℕ} :
    u ∈ multiSphereSet G v X ↔ ∃ k ∈ X, G.edist v u = k := by
  simp [multiSphereSet, SimpleGraph.mem_distSphereFinset]

private lemma multiSphereSet_singleton (G : SimpleGraph V) (v : V) (x : ℕ) :
    multiSphereSet G v {x} = (G.distSphereFinset v x : Set V) := by
  simp [multiSphereSet]

private lemma ncard_multiSphereSet (G : SimpleGraph V) (v : V) (X : Finset ℕ) :
    (multiSphereSet G v X).ncard = ∑ k ∈ X, (G.distSphereFinset v k).card := by
  classical
  have hset : multiSphereSet G v X =
      ((X.biUnion (G.distSphereFinset v) : Finset V) : Set V) := by
    ext u
    simp [mem_multiSphereSet, SimpleGraph.mem_distSphereFinset]
  rw [hset, Set.ncard_coe_finset, Finset.card_biUnion]
  intro k₁ _ k₂ _ hne
  refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
  rw [SimpleGraph.mem_distSphereFinset] at hu₁ hu₂
  exact Nat.cast_injective (hu₁.symm.trans hu₂)

private lemma ncard_multiSphereSet_inter (G : SimpleGraph V) (u v : V) (X Y : Finset ℕ) :
    (multiSphereSet G u X ∩ multiSphereSet G v Y).ncard =
      ∑ k ∈ X, ∑ l ∈ Y,
        ((G.distSphereFinset u k : Set V) ∩ G.distSphereFinset v l).ncard := by
  classical
  have hset : multiSphereSet G u X ∩ multiSphereSet G v Y =
      (((X ×ˢ Y).biUnion fun p ↦
        G.distSphereFinset u p.1 ∩ G.distSphereFinset v p.2 : Finset V) : Set V) := by
    ext z
    simp only [Set.mem_inter_iff, mem_multiSphereSet, Finset.mem_coe, Finset.mem_biUnion,
      Finset.mem_product, Finset.mem_inter, SimpleGraph.mem_distSphereFinset, Prod.exists]
    exact ⟨fun ⟨⟨k, hk, hku⟩, ⟨l, hl, hlv⟩⟩ ↦ ⟨k, l, ⟨hk, hl⟩, hku, hlv⟩,
      fun ⟨k, l, ⟨hk, hl⟩, hku, hlv⟩ ↦ ⟨⟨k, hk, hku⟩, ⟨l, hl, hlv⟩⟩⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_biUnion]
  · rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.coe_inter, Set.ncard_coe_finset]
  · rintro ⟨k₁, l₁⟩ _ ⟨k₂, l₂⟩ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
    simp only [Finset.mem_inter, SimpleGraph.mem_distSphereFinset] at hz₁ hz₂
    ext
    · exact Nat.cast_injective (hz₁.1.symm.trans hz₂.1)
    · exact Nat.cast_injective (hz₁.2.symm.trans hz₂.2)

private lemma ncard_top_neighborSet_fin (m : ℕ) (i : Fin m) :
    ((⊤ : SimpleGraph (Fin m)).neighborSet i).ncard = m - 1 := by
  rw [SimpleGraph.ncard_neighborSet, complete_graph_degree, Fintype.card_fin]

/-- Vertex degree in `multiShadowGraph G m X`. -/
theorem degree_multiShadowGraph (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ)
    (X : Finset ℕ) (v : V) (i : Fin m) :
    (multiShadowGraph G m X).degree (v, i) =
      G.degree v + (m - 1) * ∑ k ∈ X, (G.distSphereFinset v k).card := by
  have hset : (multiShadowGraph G m X).neighborSet (v, i) =
      (G.neighborSet v ×ˢ ({i} : Set (Fin m))) ∪
        (multiSphereSet G v X ×ˢ (⊤ : SimpleGraph (Fin m)).neighborSet i) := by
    ext ⟨u, j⟩
    simp only [SimpleGraph.mem_neighborSet, multiShadowGraph_adj, Set.mem_union, Set.mem_prod,
      Set.mem_singleton_iff, mem_multiSphereSet, top_adj]
    tauto
  have hdisj : Disjoint (G.neighborSet v ×ˢ ({i} : Set (Fin m)))
      (multiSphereSet G v X ×ˢ (⊤ : SimpleGraph (Fin m)).neighborSet i) := by
    rw [Set.disjoint_left]
    rintro ⟨u, j⟩ ⟨_, hj⟩ ⟨_, hji⟩
    rw [Set.mem_singleton_iff] at hj
    subst hj
    exact (⊤ : SimpleGraph (Fin m)).irrefl hji
  rw [← SimpleGraph.ncard_neighborSet, hset, Set.ncard_union_eq hdisj, Set.ncard_prod,
    Set.ncard_prod, Set.ncard_singleton, mul_one, SimpleGraph.ncard_neighborSet,
    ncard_multiSphereSet, ncard_top_neighborSet_fin, mul_comm]

/-- Common neighbors of two vertices in the same copy of `multiShadowGraph G m X`. -/
theorem card_commonNeighbors_multiShadowGraph_same (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (X : Finset ℕ) (u v : V) (i : Fin m) :
    Fintype.card ((multiShadowGraph G m X).commonNeighbors (u, i) (v, i)) =
      Fintype.card (G.commonNeighbors u v) +
        (m - 1) * ∑ k ∈ X, ∑ l ∈ X,
          ((G.distSphereFinset u k : Set V) ∩ G.distSphereFinset v l).ncard := by
  have hset : (multiShadowGraph G m X).commonNeighbors (u, i) (v, i) =
      (G.commonNeighbors u v ×ˢ ({i} : Set (Fin m))) ∪
        ((multiSphereSet G u X ∩ multiSphereSet G v X) ×ˢ
          (⊤ : SimpleGraph (Fin m)).neighborSet i) := by
    ext ⟨w, k⟩
    simp only [SimpleGraph.mem_commonNeighbors, multiShadowGraph_adj, Set.mem_union, Set.mem_prod,
      Set.mem_singleton_iff, Set.mem_inter_iff, mem_multiSphereSet, SimpleGraph.mem_neighborSet,
      top_adj]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hi1, hadj1⟩ | ⟨hne1, hk1⟩, ⟨hi2, hadj2⟩ | ⟨hne2, hk2⟩⟩
      · exact Or.inl ⟨⟨hadj1, hadj2⟩, hi1.symm⟩
      · exact (hne2 hi1).elim
      · exact (hne1 hi2).elim
      · exact Or.inr ⟨⟨hk1, hk2⟩, hne1⟩
    · rintro (⟨⟨hadj1, hadj2⟩, rfl⟩ | ⟨⟨hk1, hk2⟩, hne⟩)
      · exact ⟨Or.inl ⟨rfl, hadj1⟩, Or.inl ⟨rfl, hadj2⟩⟩
      · exact ⟨Or.inr ⟨hne, hk1⟩, Or.inr ⟨hne, hk2⟩⟩
  have hdisj : Disjoint (G.commonNeighbors u v ×ˢ ({i} : Set (Fin m)))
      ((multiSphereSet G u X ∩ multiSphereSet G v X) ×ˢ
        (⊤ : SimpleGraph (Fin m)).neighborSet i) := by
    rw [Set.disjoint_left]
    rintro ⟨w, k⟩ ⟨_, hk⟩ ⟨_, hki⟩
    rw [Set.mem_singleton_iff] at hk
    subst hk
    exact (⊤ : SimpleGraph (Fin m)).irrefl hki
  rw [Set.fintypeCard_eq_ncard, hset, Set.ncard_union_eq hdisj, Set.ncard_prod, Set.ncard_prod,
    Set.ncard_singleton, mul_one, ← Set.fintypeCard_eq_ncard (G.commonNeighbors u v),
    ncard_multiSphereSet_inter, ncard_top_neighborSet_fin, mul_comm]

/-- Common neighbors of two vertices in distinct copies of `multiShadowGraph G m X`. -/
theorem card_commonNeighbors_multiShadowGraph_ne (G : SimpleGraph V) (m : ℕ) (X : Finset ℕ)
    (v w : V) {i j : Fin m} (hij : i ≠ j) :
    Fintype.card ((multiShadowGraph G m X).commonNeighbors (v, i) (w, j)) =
      (∑ k ∈ X, ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w k).ncard) +
        (∑ l ∈ X, ((G.distSphereFinset v l : Set V) ∩ G.distSphereFinset w 1).ncard) +
        (m - 2) * ∑ k ∈ X, ∑ l ∈ X,
          ((G.distSphereFinset v k : Set V) ∩ G.distSphereFinset w l).ncard := by
  let s₁ := ((G.distSphereFinset v 1 : Set V) ∩ multiSphereSet G w X) ×ˢ ({i} : Set (Fin m))
  let s₂ := (multiSphereSet G v X ∩ (G.distSphereFinset w 1 : Set V)) ×ˢ ({j} : Set (Fin m))
  let s₃ := (multiSphereSet G v X ∩ multiSphereSet G w X) ×ˢ
    (⊤ : SimpleGraph (Fin m)).commonNeighbors i j
  have hset : (multiShadowGraph G m X).commonNeighbors (v, i) (w, j) = s₁ ∪ s₂ ∪ s₃ := by
    ext ⟨u, k⟩
    simp only [s₁, s₂, s₃, SimpleGraph.mem_commonNeighbors, multiShadowGraph_adj, Set.mem_union,
      Set.mem_prod, Set.mem_inter_iff, distSphere_one_coe, SimpleGraph.mem_neighborSet,
      mem_multiSphereSet, Set.mem_singleton_iff, top_adj]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hi, hvu⟩ | ⟨hik, hk1⟩, ⟨hj, hwu⟩ | ⟨hjk, hk2⟩⟩
      · exact (hij (hi.trans hj.symm)).elim
      · exact Or.inl (Or.inl ⟨⟨hvu, hk2⟩, hi.symm⟩)
      · exact Or.inl (Or.inr ⟨⟨hk1, hwu⟩, hj.symm⟩)
      · exact Or.inr ⟨⟨hk1, hk2⟩, ⟨hik, hjk⟩⟩
    · rintro ((⟨⟨hvu, hk2⟩, rfl⟩ | ⟨⟨hk1, hwu⟩, rfl⟩) | ⟨⟨hk1, hk2⟩, ⟨hik, hjk⟩⟩)
      · exact ⟨Or.inl ⟨rfl, hvu⟩, Or.inr ⟨hij.symm, hk2⟩⟩
      · exact ⟨Or.inr ⟨hij, hk1⟩, Or.inl ⟨rfl, hwu⟩⟩
      · exact ⟨Or.inr ⟨hik, hk1⟩, Or.inr ⟨hjk, hk2⟩⟩
  have h12 : Disjoint s₁ s₂ := by
    rw [Set.disjoint_left]
    rintro ⟨u, k⟩ ⟨_, hk1⟩ ⟨_, hk2⟩
    exact hij ((Set.mem_singleton_iff.mp hk1).symm.trans (Set.mem_singleton_iff.mp hk2))
  have h123 : Disjoint (s₁ ∪ s₂) s₃ := by
    rw [Set.disjoint_left]
    rintro ⟨u, k⟩ (⟨_, hk⟩ | ⟨_, hk⟩) ⟨_, hik, hjk⟩
    · exact hik (Set.mem_singleton_iff.mp hk).symm
    · exact hjk (Set.mem_singleton_iff.mp hk).symm
  have hleft : ((G.distSphereFinset v 1 : Set V) ∩ multiSphereSet G w X).ncard =
      ∑ k ∈ X, ((G.distSphereFinset v 1 : Set V) ∩ G.distSphereFinset w k).ncard := by
    have h0 := ncard_multiSphereSet_inter G v w {1} X
    simpa [multiSphereSet_singleton] using h0
  have hright : (multiSphereSet G v X ∩ (G.distSphereFinset w 1 : Set V)).ncard =
      ∑ l ∈ X, ((G.distSphereFinset v l : Set V) ∩ G.distSphereFinset w 1).ncard := by
    have h0 := ncard_multiSphereSet_inter G v w X {1}
    simpa [multiSphereSet_singleton] using h0
  rw [Set.fintypeCard_eq_ncard, hset, Set.ncard_union_eq h123, Set.ncard_union_eq h12]
  simp only [s₁, s₂, s₃, Set.ncard_prod, Set.ncard_singleton, mul_one, hleft, hright,
    ncard_multiSphereSet_inter]
  rw [← Set.fintypeCard_eq_ncard ((⊤ : SimpleGraph (Fin m)).commonNeighbors i j),
    SimpleGraph.card_commonNeighbors_top hij, Fintype.card_fin, mul_comm _ (m - 2)]

end MultiShadowCounting

end Papers.arxiv_2504_08587
