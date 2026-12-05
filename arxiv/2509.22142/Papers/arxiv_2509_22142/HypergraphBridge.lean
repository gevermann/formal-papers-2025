module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaxia Guan, Xian'an Jin, Tianlong Ma,
   Weihua Yang, "On the coefficients of interior and exterior polynomials of polymatroids",
   arXiv:2509.22142, https://arxiv.org/abs/2509.22142. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22142.Defs
public import PaperLib.Combinatorics.Polymatroid.Hypergraphical
public import PaperLib.Combinatorics.Hypergraph.ExteriorPolynomial
public import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Hypergraph–Polymatroid Bridges for `arxiv-2509.22142`

Bridges between multi-hypergraphs `MultiHypergraph V E` and hypergraphical polymatroids
`H.toPolymatroid` for Guan–Jin–Ma–Yang (`arXiv:2509.22142`), covering Section 2 (`L144–176`) and
the Section 3 hypergraphical corollaries (`L423–440`, `L449–451`):
- `leviVertSet`, `leviSub`, `ncard_edgeSet_leviSub`, `natCard_connectedComponent_leviSub`.
- `isBase_toPolymatroid_iff_isHypertree`,
  `eq_natCast_toNat_and_isHypertree_of_isBase_toPolymatroid`,
  `interiorPoly_toPolymatroid_eq`, `exteriorPoly_toPolymatroid_eq`.
- `toPolymatroid_r_add_one`, `excess_toPolymatroid_add`, `lt_eRCut_toPolymatroid_iff`,
  `mem_hyperplanesOfCorank_toPolymatroid_iff`, `sdiff_mem_hyperplanesOfCorank_toPolymatroid_iff`.
- `isAcyclic_leviSub_iff_sum_rk_eq`, `rk_toPolymatroid_add_le_sum_iff`, `IsUnicyclicGraph`,
  `HasTwoCycles`, `lt_eRPrimeCut_toPolymatroid_iff`, `isCircuit_toPolymatroid_iff_leviSub`,
  `isCircuit_toPolymatroid_iff_unicyclic_length`, `mem_circuitsOfCard_toPolymatroid_iff`,
  `two_mul_add_two_le_egirth_leviGraph_iff`.
-/

public section

open Set
open scoped Finset

namespace Papers.arxiv_2509_22142

section LeviSub
variable {V E : Type*}

/-- Vertex subset of `H.verts ⊕ H.edges` retaining all `H.verts` and hyperedges in `J`. -/
def leviVertSet (H : MultiHypergraph V E) (J : Finset E) : Set (H.verts ⊕ H.edges) :=
  {u : H.verts ⊕ H.edges | match u with | Sum.inl _ => True | Sum.inr e => e.1 ∈ J}
/-- Definitional unfolding of `leviVertSet`. -/
lemma leviVertSet_def (H : MultiHypergraph V E) (J : Finset E) :
    leviVertSet H J =
      {u : H.verts ⊕ H.edges | match u with | Sum.inl _ => True | Sum.inr e => e.1 ∈ J} := by rfl
/-- Every vertex node `Sum.inl v` belongs to `leviVertSet H J`. -/
@[simp] lemma inl_mem_leviVertSet (H : MultiHypergraph V E) (J : Finset E)
    (v : H.verts) : Sum.inl v ∈ leviVertSet H J := trivial
/-- Hyperedge node `Sum.inr e` belongs to `leviVertSet H J` iff `e.1 ∈ J`. -/
@[simp, grind =] lemma inr_mem_leviVertSet_iff (H : MultiHypergraph V E) (J : Finset E)
    (e : H.edges) : Sum.inr e ∈ leviVertSet H J ↔ e.1 ∈ J := by rfl
/-- Cardinality of `leviVertSet H J` when `J ⊆ H.edges`. -/
lemma natCard_leviVertSet {H : MultiHypergraph V E} {J : Finset E} (hJ : J ⊆ H.edges) :
    Nat.card (leviVertSet H J) = #H.verts + J.card := by
  let ev : H.verts ⊕ J ≃ leviVertSet H J :=
    { toFun | Sum.inl v => ⟨Sum.inl v, trivial⟩ | Sum.inr e => ⟨Sum.inr ⟨e.1, hJ e.2⟩, e.2⟩
      invFun | ⟨Sum.inl v, _⟩ => Sum.inl v | ⟨Sum.inr e, he⟩ => Sum.inr ⟨e.1, he⟩
      left_inv := fun x ↦ by cases x <;> rfl, right_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl }
  rw [Nat.card_congr ev.symm, Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_coe, Fintype.card_coe]

/-- Spanning bipartite Levi subgraph of `H` induced on `H.verts` and hyperedge subset `J`. -/
def leviSub (H : MultiHypergraph V E) (J : Finset E) : SimpleGraph (leviVertSet H J) :=
  H.leviGraph.induce (leviVertSet H J)
/-- Definitional unfolding of `leviSub`. -/
lemma leviSub_def (H : MultiHypergraph V E) (J : Finset E) :
    leviSub H J = H.leviGraph.induce (leviVertSet H J) := by rfl
/-- Adjacency in `leviSub H J` restricts adjacency in `H.leviGraph`. -/
@[simp, grind =] lemma leviSub_adj {H : MultiHypergraph V E} {J : Finset E}
    {x y : leviVertSet H J} : (leviSub H J).Adj x y ↔ H.leviGraph.Adj x.1 y.1 := by rfl

private lemma ncard_edgeSet_induce_leviVertSet {H : MultiHypergraph V E}
    {G : SimpleGraph (H.verts ⊕ H.edges)} (hG : G ≤ H.leviGraph) {J : Finset E}
    (hJ : J ⊆ H.edges) :
    (G.induce (leviVertSet H J)).edgeSet.ncard =
      ∑ e ∈ J.attach, (G.neighborSet (Sum.inr ⟨e.1, hJ e.2⟩)).ncard := by
  have hmem : ∀ (e : J) (z : G.neighborSet (Sum.inr ⟨e.1, hJ e.2⟩)), z.1 ∈ leviVertSet H J := by
    rintro ⟨_, _⟩ ⟨_ | _, hz⟩ <;>
      [trivial; exact False.elim (H.not_leviGraph_adj_inr_inr _ _ (hG hz))]
  let f : (e : J) × G.neighborSet (Sum.inr ⟨e.1, hJ e.2⟩) → (G.induce (leviVertSet H J)).edgeSet :=
    fun ⟨e, z⟩ ↦ ⟨s(⟨Sum.inr ⟨e.1, hJ e.2⟩, e.2⟩, ⟨z.1, hmem e z⟩), z.2⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨⟨_, _⟩, ⟨z₁, hz₁⟩⟩ ⟨⟨_, _⟩, ⟨z₂, hz₂⟩⟩ heq ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
    · rcases z₁ with _ | _ <;> [skip; exact False.elim (H.not_leviGraph_adj_inr_inr _ _ (hG hz₁))]
      rcases z₂ with _ | _ <;> [skip; exact False.elim (H.not_leviGraph_adj_inr_inr _ _ (hG hz₂))]
      rcases Sym2.eq_iff.mp (Subtype.mk.inj heq) with ⟨h1, h2⟩ | ⟨h1, _⟩ <;>
        [(cases h1; cases h2; rfl); cases h1]
    · induction m using Sym2.ind with | _ a b =>
      have hab : G.Adj a.1 b.1 := hm
      rcases a with ⟨v | e, ha⟩ <;> rcases b with ⟨w | e', hb⟩
      · exact False.elim (H.not_leviGraph_adj_inl_inl _ _ (hG hab))
      · exact ⟨⟨⟨e'.1, hb⟩, ⟨Sum.inl v, hab.symm⟩⟩, Subtype.ext Sym2.eq_swap⟩
      · exact ⟨⟨⟨e.1, ha⟩, ⟨Sum.inl w, hab⟩⟩, rfl⟩
      · exact False.elim (H.not_leviGraph_adj_inr_inr _ _ (hG hab))
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective f hbij).symm, Nat.card_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ Nat.card_coe_set_eq _

/-- Edge count of `leviSub H J` when `J ⊆ H.edges`. -/
lemma ncard_edgeSet_leviSub {H : MultiHypergraph V E} {J : Finset E} (hJ : J ⊆ H.edges) :
    (leviSub H J).edgeSet.ncard = ∑ e ∈ J, #(H.inc e) := by
  rw [leviSub_def, ncard_edgeSet_induce_leviVertSet le_rfl hJ]
  exact (Finset.sum_congr rfl fun e _ ↦
    H.ncard_neighborSet_leviGraph_inr ⟨e.1, hJ e.2⟩).trans (Finset.sum_attach J fun e ↦ #(H.inc e))

private lemma reachable_inl_leviSub_of_vertReachable {H : MultiHypergraph V E} {J : Finset E}
    {u v : V} (hu : u ∈ H.verts) (hv : v ∈ H.verts)
    (hr : (H.edgeSub (J : Set E)).VertReachable u v) :
    (leviSub H J).Reachable ⟨Sum.inl ⟨u, hu⟩, trivial⟩ ⟨Sum.inl ⟨v, hv⟩, trivial⟩ := by
  have hrel := hr.2.2; clear hr
  induction hrel with
  | refl => exact .refl _
  | @tail z w _ hadj ih =>
    rcases hadj with ⟨A, hA, hzA, hwA⟩
    rcases H.edgeSub_edgeSet _ ▸ hA with ⟨e, ⟨heJ, heE⟩, rfl⟩
    have hzV := H.inc_subset_verts heE hzA
    have h1 : (leviSub H J).Adj ⟨Sum.inl ⟨z, hzV⟩, trivial⟩ ⟨Sum.inr ⟨e, heE⟩, heJ⟩ := hzA
    have h2 : (leviSub H J).Adj ⟨Sum.inr ⟨e, heE⟩, heJ⟩ ⟨Sum.inl ⟨w, hv⟩, trivial⟩ := hwA
    exact (ih hzV).trans (h1.reachable.trans h2.reachable)

/-- Connected-component count of `leviSub H J` equals `H.edgeCompCount (J : Set E)` when every
`e ∈ J` has `(H.inc e).Nonempty`. -/
lemma natCard_connectedComponent_leviSub {H : MultiHypergraph V E} {J : Finset E}
    (hinc : ∀ e ∈ J, (H.inc e).Nonempty) :
    Nat.card (leviSub H J).ConnectedComponent = H.edgeCompCount (J : Set E) := by
  let G := H.edgeSub (J : Set E)
  let φ0 : leviVertSet H J → Set V
    | ⟨Sum.inl v, _⟩ => G.componentOf v.1
    | ⟨Sum.inr e, _⟩ => ⋃ u ∈ (H.inc e.1 : Set V), G.componentOf u
  have hφ0_inr : ∀ (e : H.edges) (heJ : e.1 ∈ J) {v : V}, v ∈ H.inc e.1 →
      φ0 ⟨Sum.inr e, heJ⟩ = G.componentOf v := fun e heJ v hv ↦
    Set.Subset.antisymm (Set.iUnion₂_subset fun u hu ↦
      ((G.componentOf_eq_componentOf_iff (Finset.mem_coe.mpr (H.inc_subset_verts e.2 hv))).mpr
        (Hypergraph.VertReachable.of_mem_edgeSet
          (H.edgeSub_edgeSet _ ▸ ⟨e.1, ⟨heJ, e.2⟩, rfl⟩) hv hu)).symm.subset)
      (Set.subset_biUnion_of_mem hv)
  have hφ0_mem : ∀ x : leviVertSet H J, φ0 x ∈ G.components := by
    rintro ⟨v | e, hu⟩
    · exact G.componentOf_mem_components (Finset.mem_coe.mpr v.2)
    · obtain ⟨v, hv⟩ := hinc e.1 hu
      exact hφ0_inr e hu hv ▸
        G.componentOf_mem_components (Finset.mem_coe.mpr (H.inc_subset_verts e.2 hv))
  have hφ0_reach : ∀ {x y : leviVertSet H J}, (leviSub H J).Reachable x y → φ0 x = φ0 y := by
    rintro x y ⟨w⟩; induction w with
    | nil => rfl
    | @cons a b _ hadj _ ih =>
      refine (?_ : φ0 a = φ0 b).trans ih
      rcases a with ⟨_ | e, ha⟩ <;> rcases b with ⟨_ | e', hb⟩ <;>
        [exact False.elim hadj; exact (hφ0_inr e' hb hadj).symm;
         exact hφ0_inr e ha hadj; exact False.elim hadj]
  let Φ : (leviSub H J).ConnectedComponent → G.components :=
    Quot.lift (fun x ↦ ⟨φ0 x, hφ0_mem x⟩) fun _ _ hr ↦ Subtype.ext (hφ0_reach hr)
  have hbij : Function.Bijective Φ :=
    ⟨fun c₁ c₂ heq ↦ Quot.induction_on₂ c₁ c₂ (fun x y hxy ↦ by
      have hrep : ∀ z : leviVertSet H J, ∃ v : H.verts,
          (leviSub H J).Reachable z ⟨Sum.inl v, trivial⟩ := by
        rintro ⟨v | e, hz⟩
        · exact ⟨v, .refl _⟩
        · obtain ⟨v, hv⟩ := hinc e.1 hz
          exact ⟨⟨v, H.inc_subset_verts e.2 hv⟩, SimpleGraph.Adj.reachable hv⟩
      obtain ⟨v₁, hr₁⟩ := hrep x; obtain ⟨v₂, hr₂⟩ := hrep y
      have hvr := (G.componentOf_eq_componentOf_iff (Finset.mem_coe.mpr v₁.2)).mp
        ((hφ0_reach hr₁).symm.trans ((Subtype.mk.inj hxy).trans (hφ0_reach hr₂)))
      exact SimpleGraph.ConnectedComponent.sound
        (hr₁.trans ((reachable_inl_leviSub_of_vertReachable v₁.2 v₂.2 hvr).trans hr₂.symm))) heq,
     fun ⟨_, u, hu, rfl⟩ ↦
      ⟨(leviSub H J).connectedComponentMk ⟨Sum.inl ⟨u, Finset.mem_coe.mp hu⟩, trivial⟩, rfl⟩⟩
  rw [H.edgeCompCount_def, Hypergraph.componentCount_def, ← Nat.card_coe_set_eq,
    Nat.card_congr (Equiv.ofBijective Φ hbij)]

end LeviSub

section HypertreesAndPolynomials
variable {V E : Type*}

private lemma verts_nonempty_of_edgeCompCount_eq_one {H : MultiHypergraph V E}
    (hconn : H.edgeCompCount (H.edges : Set E) = 1) : H.verts.Nonempty := by
  have hle := H.edgeCompCount_le_card_verts (H.edges : Set E); exact Finset.card_pos.mp (by omega)
private lemma toPolymatroid_toFinset_ground (H : MultiHypergraph V E) :
    H.toPolymatroid.finite_ground.toFinset = H.edges := by
  ext e; simp [MultiHypergraph.toPolymatroid_ground]
private lemma toPolymatroid_toBasePolymatroid_E (H : MultiHypergraph V E) :
    H.toPolymatroid.toBasePolymatroid.E = H.edges := by
  rw [Polymatroid.toBasePolymatroid_E, toPolymatroid_toFinset_ground]
private lemma natCard_connectedComponent_le_of_le {α : Type*} [Finite α]
    {G₁ G₂ : SimpleGraph α} (hle : G₁ ≤ G₂) :
    Nat.card G₂.ConnectedComponent ≤ Nat.card G₁.ConnectedComponent :=
  Nat.card_le_card_of_surjective
    (Quot.lift G₂.connectedComponentMk fun _ _ hr ↦
      SimpleGraph.ConnectedComponent.sound (hr.mono hle))
    fun c ↦ Quot.inductionOn c fun x ↦ ⟨G₁.connectedComponentMk x, rfl⟩

private lemma rk_toPolymatroid_add_one_le_edgeUnionCard {H : MultiHypergraph V E}
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty) {S : Finset E} (hS : S ⊆ H.edges)
    (hSne : S.Nonempty) : H.toPolymatroid.rk (S : Set E) + 1 ≤ H.edgeUnionCard S := by
  classical
  let G := H.edgeSub (S : Set E); let U := S.biUnion H.inc
  have hU_sub : U ⊆ H.verts := Finset.biUnion_subset.mpr fun e he ↦ H.inc_subset_verts (hS he)
  obtain ⟨e₀, he₀⟩ := hSne; obtain ⟨v₀, hv₀_inc⟩ := hinc e₀ (hS he₀)
  have hv₀U : v₀ ∈ U := Finset.mem_biUnion.mpr ⟨e₀, he₀, hv₀_inc⟩
  have hiso : ∀ {v : V}, v ∈ H.verts \ U → G.componentOf v = {v} := fun {v} hv ↦ by
    rcases Finset.mem_sdiff.mp hv with ⟨hvV, hvU⟩; ext w
    rw [Hypergraph.mem_componentOf_iff, Set.mem_singleton_iff]
    refine ⟨fun hr ↦ ?_, ?_⟩
    · cases hr.symm.2.2 with
      | refl => rfl
      | tail _ hadj =>
        rcases hadj with ⟨A, hA, _, hvA⟩; rcases H.edgeSub_edgeSet _ ▸ hA with ⟨e, ⟨heS, _⟩, rfl⟩
        exact False.elim (hvU (Finset.mem_biUnion.mpr ⟨e, heS, hvA⟩))
    · rintro rfl; exact Hypergraph.VertReachable.refl (Finset.mem_coe.mpr hvV)
  let W : Finset V := insert v₀ (H.verts \ U)
  have hW_sub : ∀ x ∈ W, x ∈ G.vertexSet := fun x hx ↦
    (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ Finset.mem_coe.mpr (hU_sub hv₀U))
      fun hx' ↦ Finset.mem_coe.mpr (Finset.mem_sdiff.mp hx').1
  have hinj : Set.InjOn G.componentOf (W : Set V) := fun x hx y hy hxy ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rcases Finset.mem_insert.mp hy with rfl | hy' <;> [rfl; rw [hiso hy'] at hxy]
      exact Set.mem_singleton_iff.mp (hxy ▸ G.mem_componentOf_self (hW_sub x hx))
    · rw [hiso hx'] at hxy
      exact (Set.mem_singleton_iff.mp (hxy.symm ▸ G.mem_componentOf_self (hW_sub y hy))).symm
  have hWC_sub : ((W.image G.componentOf : Finset (Set V)) : Set (Set V)) ⊆ G.components := by
    intro C hC; rcases Finset.mem_image.mp hC with ⟨x, hx, rfl⟩
    exact G.componentOf_mem_components (hW_sub x hx)
  have hle := Set.ncard_le_ncard hWC_sub
    (G.finite_components (H.edgeSub_vertexSet _ ▸ H.verts.finite_toSet))
  rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hinj,
    Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_sdiff.mp h).2 hv₀U),
    ← Hypergraph.componentCount_def, ← H.edgeCompCount_def] at hle
  have := Finset.card_sdiff_add_card_eq_card hU_sub
  have := H.toPolymatroid_rk_add_edgeCompCount (S : Set E)
  rw [H.edgeUnionCard_eq_card_biUnion]; change H.toPolymatroid.rk (S : Set E) + 1 ≤ #U; omega

/-- **Hypertree–Base Equivalence**: for a connected multi-hypergraph `H` with nonempty hyperedges,
`fun e ↦ (f e : ℤ)` is an integer base of `H.toPolymatroid.toBasePolymatroid` iff `f` is a
spanning hypertree of `H`. -/
lemma isBase_toPolymatroid_iff_isHypertree {H : MultiHypergraph V E}
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    (hconn : H.edgeCompCount (H.edges : Set E) = 1) (f : E → ℕ) :
    H.toPolymatroid.toBasePolymatroid.IsBase (fun e ↦ (f e : ℤ)) ↔ H.IsHypertree f := by
  have hV := verts_nonempty_of_edgeCompCount_eq_one hconn
  have hrk_all : H.toPolymatroid.rk (H.edges : Set E) + 1 = #H.verts :=
    hconn ▸ H.toPolymatroid_rk_add_edgeCompCount (H.edges : Set E)
  rw [BasePolymatroid.isBase_def, toPolymatroid_toBasePolymatroid_E]
  refine ⟨fun ⟨hzero, hsub, hground⟩ ↦ ?_, fun hf ↦ ?_⟩
  · rw [H.isHypertree_iff_polymatroid hV]
    rw [Polymatroid.toBasePolymatroid_rk, ← Nat.cast_sum, Nat.cast_inj] at hground
    refine ⟨fun e he ↦ Int.ofNat_eq_zero.mp (hzero e he), by omega, fun S hS hSne ↦ ?_⟩
    have hle := hsub S hS; rw [Polymatroid.toBasePolymatroid_rk, ← Nat.cast_sum, Nat.cast_le] at hle
    exact (Nat.add_le_add_right hle 1).trans
      (rk_toPolymatroid_add_one_le_edgeUnionCard hinc hS hSne)
  · rcases (H.isHypertree_iff_polymatroid hV f).mp hf with ⟨hzero, hsum_all, _⟩
    rcases hf with ⟨T, ⟨hT_le, hT_tree⟩, rfl⟩
    refine ⟨fun e he ↦ by rw [hzero e he, Nat.cast_zero], fun S hS ↦ ?_,
      by rw [Polymatroid.toBasePolymatroid_rk, ← Nat.cast_sum, Nat.cast_inj]; omega⟩
    rw [Polymatroid.toBasePolymatroid_rk, ← Nat.cast_sum, Nat.cast_le]
    have hdeg_pos : ∀ e : H.edges, 1 ≤ (T.neighborSet (Sum.inr e)).ncard := fun e ↦ by
      obtain ⟨v₀, hv₀⟩ := hV; obtain ⟨w⟩ := hT_tree.connected (Sum.inr e) (Sum.inl ⟨v₀, hv₀⟩)
      exact (Set.ncard_pos (Set.toFinite _)).mpr
        ⟨w.snd, w.adj_snd (SimpleGraph.Walk.not_nil_of_ne (by simp))⟩
    have hT_edges : (T.induce (leviVertSet H S)).edgeSet.ncard =
        (∑ e ∈ S, H.trimmedEdgeDeg T e) + S.card := by
      rw [ncard_edgeSet_induce_leviVertSet hT_le hS]
      have h1 : ∑ e ∈ S.attach, (T.neighborSet (Sum.inr ⟨e.1, hS e.2⟩)).ncard =
          ∑ e ∈ S.attach, (H.trimmedEdgeDeg T e.1 + 1) := Finset.sum_congr rfl fun e _ ↦ by
        rw [H.trimmedEdgeDeg_of_mem (hS e.2)]; have := hdeg_pos ⟨e.1, hS e.2⟩; omega
      rw [h1, Finset.sum_add_distrib, Finset.sum_attach S (H.trimmedEdgeDeg T),
        Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_one]
    have hacyc :=
      (hT_tree.isAcyclic.induce (leviVertSet H S)).ncard_edgeSet_add_card_connectedComponent
    have hcc := natCard_connectedComponent_le_of_le
      (G₁ := T.induce (leviVertSet H S)) (G₂ := leviSub H S) fun _ _ h ↦ hT_le h
    rw [natCard_leviVertSet hS, hT_edges] at hacyc
    rw [natCard_connectedComponent_leviSub (fun e he ↦ hinc e (hS he))] at hcc
    have := H.toPolymatroid_rk_add_edgeCompCount (S : Set E); omega

/-- Every integer base `a` of `H.toPolymatroid.toBasePolymatroid` arises by `ℤ`-casting the
spanning hypertree `fun e ↦ (a e).toNat`. -/
lemma eq_natCast_toNat_and_isHypertree_of_isBase_toPolymatroid {H : MultiHypergraph V E}
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    (hconn : H.edgeCompCount (H.edges : Set E) = 1) {a : E → ℤ}
    (ha : H.toPolymatroid.toBasePolymatroid.IsBase a) :
    (fun e ↦ ((a e).toNat : ℤ)) = a ∧ H.IsHypertree (fun e ↦ (a e).toNat) := by
  have heq : (fun e ↦ ((a e).toNat : ℤ)) = a :=
    funext fun e ↦ Int.toNat_of_nonneg (Polymatroid.toBasePolymatroid_isBase_nonneg ha e)
  exact ⟨heq, (isBase_toPolymatroid_iff_isHypertree hinc hconn _).mp (heq.symm ▸ ha)⟩

private def natCastVecEmb (E : Type*) : (E → ℕ) ↪ (E → ℤ) :=
  ⟨fun f e ↦ (f e : ℤ), fun _ _ h ↦ funext fun e ↦ Int.ofNat.inj (congrFun h e)⟩
private lemma basesFinset_toPolymatroid_eq_map_hypertrees {H : MultiHypergraph V E}
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    (hconn : H.edgeCompCount (H.edges : Set E) = 1) :
    H.toPolymatroid.toBasePolymatroid.basesFinset = H.hypertrees.map (natCastVecEmb E) := by
  ext a; rw [BasePolymatroid.mem_basesFinset_iff, Finset.mem_map]
  refine ⟨fun ha ↦ ?_, fun ⟨f, hf, ha⟩ ↦
    ha ▸ (isBase_toPolymatroid_iff_isHypertree hinc hconn f).mpr (H.mem_hypertrees_iff.mp hf)⟩
  obtain ⟨heq, hf⟩ := eq_natCast_toNat_and_isHypertree_of_isBase_toPolymatroid hinc hconn ha
  exact ⟨fun e ↦ (a e).toNat, H.mem_hypertrees_iff.mpr hf, heq⟩
private lemma isBase_elemStep_iff_isHypertree_elemTransfer {H : MultiHypergraph V E}
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    (hconn : H.edgeCompCount (H.edges : Set E) = 1) {f : E → ℕ} {e₁ e₂ : E} (hne : e₁ ≠ e₂) :
    H.toPolymatroid.toBasePolymatroid.IsBase
        (BasePolymatroid.elemStep (fun k ↦ (f k : ℤ)) e₁ e₂) ↔
      1 ≤ f e₁ ∧ H.IsHypertree (MultiHypergraph.elemTransfer f e₁ e₂) := by
  have heq : ∀ (hf₁ : 1 ≤ f e₁), (fun k ↦ (MultiHypergraph.elemTransfer f e₁ e₂ k : ℤ)) =
      BasePolymatroid.elemStep (fun k ↦ (f k : ℤ)) e₁ e₂ := fun hf₁ ↦ funext fun k ↦ by
    by_cases hk1 : k = e₁
    · subst hk1; rw [MultiHypergraph.elemTransfer_apply_first hne,
        BasePolymatroid.elemStep_apply_left _ hne]; omega
    · by_cases hk2 : k = e₂
      · subst hk2; rw [MultiHypergraph.elemTransfer_apply_second hne,
          BasePolymatroid.elemStep_apply_right _ hne, Nat.cast_add, Nat.cast_one]
      · rw [MultiHypergraph.elemTransfer_apply_other hk1 hk2,
          BasePolymatroid.elemStep_apply_of_ne _ hk1 hk2]
  refine ⟨fun hstep ↦ ?_, fun ⟨hf₁, htr⟩ ↦
    heq hf₁ ▸ (isBase_toPolymatroid_iff_isHypertree hinc hconn _).mpr htr⟩
  have hnn := Polymatroid.toBasePolymatroid_isBase_nonneg hstep e₁
  rw [BasePolymatroid.elemStep_apply_left _ hne] at hnn; have hf₁ : 1 ≤ f e₁ := by omega
  exact ⟨hf₁, (isBase_toPolymatroid_iff_isHypertree hinc hconn _).mp (heq hf₁ ▸ hstep)⟩

/-- Internal activity on `H.toPolymatroid.toBasePolymatroid` matches `H.IsInternallyActive`. -/
lemma isInternallyActive_toPolymatroid_iff [LinearOrder E] {H : MultiHypergraph V E}
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    (hconn : H.edgeCompCount (H.edges : Set E) = 1) (f : E → ℕ) (e : E) :
    H.toPolymatroid.toBasePolymatroid.IsInternallyActive (fun x ↦ (f x : ℤ)) e ↔
      H.IsInternallyActive f e := by
  rw [BasePolymatroid.isInternallyActive_iff, toPolymatroid_toBasePolymatroid_E,
    H.isInternallyActive_iff, H.isInternallyPassive_iff]
  refine and_congr_right fun he ↦ ⟨fun hall ⟨_, hfe, e', he', hlt, htr⟩ ↦
    hall e' he' hlt ((isBase_elemStep_iff_isHypertree_elemTransfer hinc hconn
      (ne_of_gt hlt)).mpr ⟨hfe, htr⟩), fun hnot e' he' hlt hstep ↦ ?_⟩
  obtain ⟨hfe, htr⟩ :=
    (isBase_elemStep_iff_isHypertree_elemTransfer hinc hconn (ne_of_gt hlt)).mp hstep
  exact hnot ⟨he, hfe, e', he', hlt, htr⟩

/-- External activity on `H.toPolymatroid.toBasePolymatroid` matches `H.IsExternallyActive`. -/
lemma isExternallyActive_toPolymatroid_iff [LinearOrder E] {H : MultiHypergraph V E}
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    (hconn : H.edgeCompCount (H.edges : Set E) = 1) (f : E → ℕ) (e : E) :
    H.toPolymatroid.toBasePolymatroid.IsExternallyActive (fun x ↦ (f x : ℤ)) e ↔
      H.IsExternallyActive f e := by
  rw [BasePolymatroid.isExternallyActive_iff, toPolymatroid_toBasePolymatroid_E,
    H.isExternallyActive_iff, H.isExternallyPassive_iff]
  refine and_congr_right fun he ↦ ⟨fun hall ⟨_, e', he', hlt, hfe', htr⟩ ↦
    hall e' he' hlt ((isBase_elemStep_iff_isHypertree_elemTransfer hinc hconn
      (ne_of_lt hlt)).mpr ⟨hfe', htr⟩), fun hnot e' he' hlt hstep ↦ ?_⟩
  obtain ⟨hfe', htr⟩ :=
    (isBase_elemStep_iff_isHypertree_elemTransfer hinc hconn (ne_of_lt hlt)).mp hstep
  exact hnot ⟨he, e', he', hlt, hfe', htr⟩

private lemma card_sdiff_filter_eq {S : Finset E} {P Q : E → Prop} (hPQ : ∀ x ∈ S, Q x ↔ ¬ P x) :
    S.card - #(@Finset.filter E P (Classical.decPred _) S) =
      #(@Finset.filter E Q (Classical.decPred _) S) := by
  classical
  rw [Subsingleton.elim (Classical.decPred P) inferInstance,
    Subsingleton.elim (Classical.decPred Q) inferInstance, Finset.filter_congr hPQ,
    ← Finset.card_filter_add_card_filter_not (s := S) (p := P)]; omega

/-- The polymatroid interior polynomial of `H.toPolymatroid` coincides with `H.interiorPoly`. -/
theorem interiorPoly_toPolymatroid_eq [LinearOrder E] {H : MultiHypergraph V E}
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    (hconn : H.edgeCompCount (H.edges : Set E) = 1) :
    H.toPolymatroid.toBasePolymatroid.interiorPoly = H.interiorPoly := by
  rw [BasePolymatroid.interiorPoly_eq_interiorPolyOrd, BasePolymatroid.interiorPolyOrd_def,
    basesFinset_toPolymatroid_eq_map_hypertrees hinc hconn, Finset.sum_map, H.interiorPoly_def]
  refine Finset.sum_congr rfl fun f _ ↦ congrArg (Polynomial.X ^ ·) ?_
  have hflt : H.toPolymatroid.toBasePolymatroid.intActFinset (fun x ↦ (f x : ℤ)) =
      @Finset.filter E (H.IsInternallyActive f) (Classical.decPred _) H.edges := by
    ext x; rw [BasePolymatroid.mem_intActFinset_iff, @Finset.mem_filter _ _ (Classical.decPred _),
      isInternallyActive_toPolymatroid_iff hinc hconn f x]; exact ⟨fun hx ↦ ⟨hx.1, hx⟩, And.right⟩
  change H.toPolymatroid.toBasePolymatroid.intInact (fun x ↦ (f x : ℤ)) = H.internalPassivity f
  rw [BasePolymatroid.intInact_def, BasePolymatroid.intAct_def, hflt,
    toPolymatroid_toBasePolymatroid_E, H.internalPassivity_def]
  exact card_sdiff_filter_eq fun _ _ ↦ by rw [H.isInternallyActive_iff]; tauto

/-- The polymatroid exterior polynomial of `H.toPolymatroid` coincides with `H.exteriorPoly`. -/
theorem exteriorPoly_toPolymatroid_eq [LinearOrder E] {H : MultiHypergraph V E}
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    (hconn : H.edgeCompCount (H.edges : Set E) = 1) :
    H.toPolymatroid.toBasePolymatroid.exteriorPoly = H.exteriorPoly := by
  rw [BasePolymatroid.exteriorPoly_eq_exteriorPolyOrd, BasePolymatroid.exteriorPolyOrd_def,
    basesFinset_toPolymatroid_eq_map_hypertrees hinc hconn, Finset.sum_map, H.exteriorPoly_def]
  refine Finset.sum_congr rfl fun f _ ↦ congrArg (Polynomial.X ^ ·) ?_
  have hflt : H.toPolymatroid.toBasePolymatroid.extActFinset (fun x ↦ (f x : ℤ)) =
      @Finset.filter E (H.IsExternallyActive f) (Classical.decPred _) H.edges := by
    ext x; rw [BasePolymatroid.mem_extActFinset_iff, @Finset.mem_filter _ _ (Classical.decPred _),
      isExternallyActive_toPolymatroid_iff hinc hconn f x]; exact ⟨fun hx ↦ ⟨hx.1, hx⟩, And.right⟩
  change H.toPolymatroid.toBasePolymatroid.extInact (fun x ↦ (f x : ℤ)) = H.externalPassivity f
  rw [BasePolymatroid.extInact_def, BasePolymatroid.extAct_def, hflt,
    toPolymatroid_toBasePolymatroid_E, H.externalPassivity_def]
  exact card_sdiff_filter_eq fun _ _ ↦ by rw [H.isExternallyActive_iff]; tauto

end HypertreesAndPolynomials

section RankExcessAndCuts
variable {V E : Type*}

/-- Total rank identity `H.toPolymatroid.r + 1 = #H.verts` for a connected multi-hypergraph `H`. -/
lemma toPolymatroid_r_add_one {H : MultiHypergraph V E}
    (hconn : H.edgeCompCount (H.edges : Set E) = 1) : H.toPolymatroid.r + 1 = #H.verts := by
  rw [Polymatroid.r_def, H.toPolymatroid_ground, ← hconn, H.toPolymatroid_rk_add_edgeCompCount]
/-- Subtraction-free singleton rank sum over any subset `J ⊆ H.edges` of nonempty hyperedges. -/
lemma sum_rk_singleton_toPolymatroid_add_card {H : MultiHypergraph V E} {J : Finset E}
    (hJ : J ⊆ H.edges) (hinc : ∀ e ∈ J, (H.inc e).Nonempty) :
    (∑ e ∈ J, H.toPolymatroid.rk {e}) + J.card = ∑ e ∈ J, #(H.inc e) := by
  have h1 : ∑ e ∈ J, #(H.inc e) = ∑ e ∈ J, (H.toPolymatroid.rk {e} + 1) :=
    Finset.sum_congr rfl fun e he ↦ (H.toPolymatroid_rk_singleton_add_one (hJ he) (hinc e he)).symm
  rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
/-- Subtraction-free excess identity for `H.toPolymatroid`:
`excess H.toPolymatroid + #H.verts + #H.edges = (∑ e ∈ H.edges, #(H.inc e)) + 1`. -/
lemma excess_toPolymatroid_add {H : MultiHypergraph V E}
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty) (hconn : H.edgeCompCount (H.edges : Set E) = 1) :
    excess H.toPolymatroid + #H.verts + #H.edges = (∑ e ∈ H.edges, #(H.inc e)) + 1 := by
  have hex := excess_add_r H.toPolymatroid; rw [toPolymatroid_toFinset_ground] at hex
  have := toPolymatroid_r_add_one hconn
  have := sum_rk_singleton_toPolymatroid_add_card Finset.Subset.rfl hinc; omega

/-- Strict lower bound `(i : ℕ∞) < eRCut H.toPolymatroid 2` in terms of `edgeCompCount`. -/
lemma lt_eRCut_toPolymatroid_iff {H : MultiHypergraph V E}
    (hconn : H.edgeCompCount (H.edges : Set E) = 1) {i : ℕ} :
    (i : ℕ∞) < eRCut H.toPolymatroid 2 ↔
      ∀ H' : Finset E, H' ⊆ H.edges → H'.card ≤ i →
        ¬ 3 ≤ H.edgeCompCount ((H.edges : Set E) \ (H' : Set E)) := by
  have := toPolymatroid_r_add_one hconn; rw [lt_eRCut_iff, H.toPolymatroid_ground]
  refine ⟨fun h H' hH' hcard ↦ ?_, fun h I hIE hIcard ↦ ?_⟩
  · have := h (H' : Set E) (Finset.coe_subset.mpr hH') (by rwa [Set.ncard_coe_finset])
    have := H.toPolymatroid_rk_add_edgeCompCount ((H.edges : Set E) \ (H' : Set E)); omega
  · have hIfin : I.Finite := H.edges.finite_toSet.subset hIE
    have hnot := h hIfin.toFinset (by simpa [Set.Finite.toFinset_subset] using hIE)
      (by rwa [← Set.ncard_coe_finset, hIfin.coe_toFinset])
    rw [hIfin.coe_toFinset] at hnot
    have := H.toPolymatroid_rk_add_edgeCompCount ((H.edges : Set E) \ I); omega

/-- Membership characterization for `hyperplanesOfCorank H.toPolymatroid j` via `edgeCompCount`. -/
lemma mem_hyperplanesOfCorank_toPolymatroid_iff {H : MultiHypergraph V E}
    (hconn : H.edgeCompCount (H.edges : Set E) = 1) {j : ℕ} {F : Finset E} :
    F ∈ hyperplanesOfCorank H.toPolymatroid j ↔
      F ⊆ H.edges ∧ H.edgeCompCount (F : Set E) = 2 ∧
        (∀ e ∈ (H.edges : Set E) \ (F : Set E), H.edgeCompCount (insert e (F : Set E)) = 1) ∧
        F.card + j = #H.edges := by
  have hV := verts_nonempty_of_edgeCompCount_eq_one hconn
  have := toPolymatroid_r_add_one hconn; have := H.toPolymatroid_rk_add_edgeCompCount (F : Set E)
  rw [mem_hyperplanesOfCorank_iff, toPolymatroid_toFinset_ground, isFlat_iff_forall,
    H.toPolymatroid_ground, Finset.coe_subset]
  refine ⟨fun ⟨hFE, ⟨_, hflat⟩, _, hcard⟩ ↦ ⟨hFE, by omega, fun e he ↦ ?_, hcard⟩,
    fun ⟨hFE, hcc2, hmin, hcard⟩ ↦ ⟨hFE, ⟨Finset.coe_subset.mpr hFE, fun e he ↦ ?_⟩,
      by omega, hcard⟩⟩
  · have := hflat e he; have := H.toPolymatroid_rk_add_edgeCompCount (insert e (F : Set E))
    have := H.one_le_edgeCompCount_of_nonempty hV (insert e (F : Set E)); omega
  · have := H.toPolymatroid_rk_add_edgeCompCount (insert e (F : Set E)); have := hmin e he; omega
/-- Cut-complement characterization of `H.edges \ H' ∈ hyperplanesOfCorank H.toPolymatroid j`
for `H' ⊆ H.edges` (matching the minimal `2`-cut formulation in `L425`). -/
lemma sdiff_mem_hyperplanesOfCorank_toPolymatroid_iff [DecidableEq E] {H : MultiHypergraph V E}
    (hconn : H.edgeCompCount (H.edges : Set E) = 1) {j : ℕ} {H' : Finset E} (hH' : H' ⊆ H.edges) :
    H.edges \ H' ∈ hyperplanesOfCorank H.toPolymatroid j ↔
      H.edgeCompCount ((H.edges : Set E) \ (H' : Set E)) = 2 ∧
        (∀ e ∈ H', H.edgeCompCount (((H.edges : Set E) \ (H' : Set E)) ∪ {e}) = 1) ∧
        H'.card = j := by
  rw [mem_hyperplanesOfCorank_toPolymatroid_iff hconn, Finset.coe_sdiff]
  have hcomp : (H.edges : Set E) \ ((H.edges : Set E) \ (H' : Set E)) = (H' : Set E) := by
    ext e; simp only [Set.mem_sdiff, Finset.mem_coe]
    exact ⟨fun ⟨_, h2⟩ ↦ by tauto, fun he ↦ ⟨hH' he, fun h2 ↦ h2.2 he⟩⟩
  have := Finset.card_sdiff_add_card_eq_card hH'; rw [hcomp]
  refine ⟨fun ⟨_, hcc2, hmin, hj⟩ ↦ ⟨hcc2, fun e he ↦ ?_, by omega⟩,
    fun ⟨hcc2, hmin, hj⟩ ↦ ⟨Finset.sdiff_subset, hcc2, fun e he ↦ ?_, by omega⟩⟩
  · rw [Set.union_comm, ← Set.insert_eq]; exact hmin e (Finset.mem_coe.mpr he)
  · rw [Set.insert_eq, Set.union_comm]; exact hmin e (Finset.mem_coe.mp he)

end RankExcessAndCuts

section CyclesAndGirth
variable {V E : Type*}

private lemma natCard_connectedComponent_eq_of_reachable_eq {α : Type*}
    {G₁ G₂ : SimpleGraph α} (h : G₁.Reachable = G₂.Reachable) :
    Nat.card G₁.ConnectedComponent = Nat.card G₂.ConnectedComponent :=
  Nat.card_congr
    { toFun := Quot.lift G₂.connectedComponentMk fun _ _ hr ↦
        SimpleGraph.ConnectedComponent.sound (h ▸ hr)
      invFun := Quot.lift G₁.connectedComponentMk fun _ _ hr ↦
        SimpleGraph.ConnectedComponent.sound (h.symm ▸ hr)
      left_inv := fun c ↦ Quot.inductionOn c fun _ ↦ rfl
      right_inv := fun c ↦ Quot.inductionOn c fun _ ↦ rfl }
private lemma natCard_le_ncard_edgeSet_add_card_connectedComponent {α : Type*} [Finite α]
    (G : SimpleGraph α) : Nat.card α ≤ G.edgeSet.ncard + Nat.card G.ConnectedComponent := by
  have := Fintype.ofFinite α; have := Fintype.ofFinite G.ConnectedComponent
  rw [← G.sum_connectedComponent_ncard_supp, ← G.sum_connectedComponent_ncard_edgeSet,
    ← Fintype.card_eq_nat_card, Fintype.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have hc : Nat.card c.supp ≤ Nat.card c.toSimpleGraph.edgeSet + 1 :=
    c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  rwa [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hc
private lemma isAcyclic_iff_ncard_edgeSet_add_card_connectedComponent_eq {α : Type*} [Finite α]
    {G : SimpleGraph α} :
    G.IsAcyclic ↔ G.edgeSet.ncard + Nat.card G.ConnectedComponent = Nat.card α := by
  refine ⟨SimpleGraph.IsAcyclic.ncard_edgeSet_add_card_connectedComponent, fun heq ↦ ?_⟩
  obtain ⟨F, hFG, hF_acyc, hF_reach⟩ := G.exists_isAcyclic_reachable_eq_le
  have hF_eq := hF_acyc.ncard_edgeSet_add_card_connectedComponent
  rw [natCard_connectedComponent_eq_of_reachable_eq hF_reach] at hF_eq
  rwa [← SimpleGraph.edgeSet_inj.mp
    (Set.eq_of_subset_of_ncard_le (SimpleGraph.edgeSet_mono hFG) (by omega) (Set.toFinite _))]

/-- Cyclomatic lower bound `#H.verts + J.card ≤ |E(leviSub H J)| + c(leviSub H J)`. -/
lemma card_verts_add_card_le_leviSub {H : MultiHypergraph V E} {J : Finset E} (hJ : J ⊆ H.edges) :
    #H.verts + J.card ≤
      (leviSub H J).edgeSet.ncard + Nat.card (leviSub H J).ConnectedComponent := by
  rw [← natCard_leviVertSet hJ]; exact natCard_le_ncard_edgeSet_add_card_connectedComponent _
/-- `leviSub H J` is acyclic iff `|E(leviSub H J)| + c(leviSub H J) = #H.verts + J.card`. -/
lemma isAcyclic_leviSub_iff_ncard_add_eq {H : MultiHypergraph V E} {J : Finset E}
    (hJ : J ⊆ H.edges) :
    (leviSub H J).IsAcyclic ↔
      (leviSub H J).edgeSet.ncard + Nat.card (leviSub H J).ConnectedComponent =
        #H.verts + J.card := by
  rw [isAcyclic_iff_ncard_edgeSet_add_card_connectedComponent_eq, natCard_leviVertSet hJ]
/-- Subtraction-free nullity balance relating `leviSub H J` and `H.toPolymatroid`. -/
lemma leviSub_ncard_add_rk_eq {H : MultiHypergraph V E} {J : Finset E} (hJ : J ⊆ H.edges)
    (hinc : ∀ e ∈ J, (H.inc e).Nonempty) :
    (leviSub H J).edgeSet.ncard + Nat.card (leviSub H J).ConnectedComponent +
        H.toPolymatroid.rk (J : Set E) =
      #H.verts + J.card + ∑ e ∈ J, H.toPolymatroid.rk {e} := by
  have := ncard_edgeSet_leviSub hJ; have := natCard_connectedComponent_leviSub hinc
  have := H.toPolymatroid_rk_add_edgeCompCount (J : Set E)
  have := sum_rk_singleton_toPolymatroid_add_card hJ hinc; omega
/-- Polymatroid nullity defect `H.toPolymatroid.rk J + k ≤ ∑ e ∈ J, H.toPolymatroid.rk {e}` via
cyclomatic excess of `leviSub H J`. -/
lemma rk_toPolymatroid_add_le_sum_iff {H : MultiHypergraph V E} {J : Finset E}
    (hJ : J ⊆ H.edges) (hinc : ∀ e ∈ J, (H.inc e).Nonempty) {k : ℕ} :
    H.toPolymatroid.rk (J : Set E) + k ≤ ∑ e ∈ J, H.toPolymatroid.rk {e} ↔
      #H.verts + J.card + k ≤
        (leviSub H J).edgeSet.ncard + Nat.card (leviSub H J).ConnectedComponent := by
  have := leviSub_ncard_add_rk_eq hJ hinc; omega
/-- Acyclicity of `leviSub H J` iff `∑ e ∈ J, H.toPolymatroid.rk {e} = H.toPolymatroid.rk J`. -/
lemma isAcyclic_leviSub_iff_sum_rk_eq {H : MultiHypergraph V E} {J : Finset E}
    (hJ : J ⊆ H.edges) (hinc : ∀ e ∈ J, (H.inc e).Nonempty) :
    (leviSub H J).IsAcyclic ↔
      ∑ e ∈ J, H.toPolymatroid.rk {e} = H.toPolymatroid.rk (J : Set E) := by
  have := leviSub_ncard_add_rk_eq hJ hinc; rw [isAcyclic_leviSub_iff_ncard_add_eq hJ]; omega

/-- A simple graph `G` is *unicyclic* if it contains at least one cycle and all cycles of `G` have
the same unordered edge set. -/
def IsUnicyclicGraph {α : Type*} (G : SimpleGraph α) : Prop :=
  (∃ (u : α) (c : G.Walk u u), c.IsCycle) ∧
    ∀ ⦃u₁ : α⦄ (c₁ : G.Walk u₁ u₁) ⦃u₂ : α⦄ (c₂ : G.Walk u₂ u₂),
      c₁.IsCycle → c₂.IsCycle → {e | e ∈ c₁.edges} = {e | e ∈ c₂.edges}
/-- Definitional unfolding of `IsUnicyclicGraph`. -/
lemma isUnicyclicGraph_def {α : Type*} (G : SimpleGraph α) :
    IsUnicyclicGraph G ↔
      (∃ (u : α) (c : G.Walk u u), c.IsCycle) ∧
        ∀ ⦃u₁ : α⦄ (c₁ : G.Walk u₁ u₁) ⦃u₂ : α⦄ (c₂ : G.Walk u₂ u₂),
          c₁.IsCycle → c₂.IsCycle → {e | e ∈ c₁.edges} = {e | e ∈ c₂.edges} := by rfl
/-- A simple graph `G` has *at least two cycles* if it contains two cycles with distinct unordered
edge sets. -/
def HasTwoCycles {α : Type*} (G : SimpleGraph α) : Prop :=
  ∃ (u₁ : α) (c₁ : G.Walk u₁ u₁) (u₂ : α) (c₂ : G.Walk u₂ u₂),
    c₁.IsCycle ∧ c₂.IsCycle ∧ {e | e ∈ c₁.edges} ≠ {e | e ∈ c₂.edges}
/-- Definitional unfolding of `HasTwoCycles`. -/
lemma hasTwoCycles_def {α : Type*} (G : SimpleGraph α) :
    HasTwoCycles G ↔
      ∃ (u₁ : α) (c₁ : G.Walk u₁ u₁) (u₂ : α) (c₂ : G.Walk u₂ u₂),
        c₁.IsCycle ∧ c₂.IsCycle ∧ {e | e ∈ c₁.edges} ≠ {e | e ∈ c₂.edges} := by rfl

private lemma cycle_edges_eq_of_ncard_le_add_one {α : Type*} [Finite α] {G : SimpleGraph α}
    (hle : G.edgeSet.ncard + Nat.card G.ConnectedComponent ≤ Nat.card α + 1)
    {u₁ u₂ : α} {c₁ : G.Walk u₁ u₁} {c₂ : G.Walk u₂ u₂}
    (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle) : {e | e ∈ c₁.edges} = {e | e ∈ c₂.edges} := by
  have hsub : ∀ {v₁ v₂ : α} {p₁ : G.Walk v₁ v₁} {p₂ : G.Walk v₂ v₂},
      p₁.IsCycle → p₂.IsCycle → ∀ e ∈ p₁.edges, e ∈ p₂.edges := by
    intro _ _ p₁ p₂ hp₁ hp₂ e he
    have hreach : (G.deleteEdges {e}).Reachable = G.Reachable := funext₂ fun _ _ ↦ propext
      ⟨fun hr ↦ hr.mono (G.deleteEdges_le {e}), fun hr ↦ hr.reachable_deleteEdges_of_not_isBridge
        fun hb ↦ hb.notMem_edges_of_isCycle hp₁ he⟩
    have := natCard_le_ncard_edgeSet_add_card_connectedComponent G
    have hne : G.edgeSet.ncard + Nat.card G.ConnectedComponent ≠ Nat.card α :=
      mt isAcyclic_iff_ncard_edgeSet_add_card_connectedComponent_eq.mpr fun ha ↦ ha p₁ hp₁
    have hdel : (G.deleteEdges {e}).edgeSet.ncard + 1 = G.edgeSet.ncard := by
      rw [SimpleGraph.edgeSet_deleteEdges]
      exact Set.ncard_sdiff_singleton_add_one (p₁.edges_subset_edgeSet he) (toFinite _)
    have := natCard_connectedComponent_eq_of_reachable_eq hreach
    have hdel_acyc : (G.deleteEdges {e}).IsAcyclic :=
      isAcyclic_iff_ncard_edgeSet_add_card_connectedComponent_eq.mpr (by omega)
    by_contra he_not
    have hp₂_sub : ∀ x ∈ p₂.edges, x ∈ (G.deleteEdges {e}).edgeSet := fun x hx ↦ by
      rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨p₂.edges_subset_edgeSet hx, fun hxe ↦ he_not (hxe ▸ hx)⟩
    exact hdel_acyc (p₂.transfer _ hp₂_sub) (hp₂.transfer hp₂_sub)
  ext e; exact ⟨hsub hc₁ hc₂ e, hsub hc₂ hc₁ e⟩
private lemma exists_fundamental_cycle {α : Type*} {G F : SimpleGraph α} (hFG : F ≤ G)
    (hreach : F.Reachable = G.Reachable) {e : Sym2 α} (he : e ∈ G.edgeSet \ F.edgeSet) :
    ∃ (u : α) (c : G.Walk u u), c.IsCycle ∧ e ∈ c.edges ∧
      ∀ x ∈ c.edges, x = e ∨ x ∈ F.edgeSet := by
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := he.1
  obtain ⟨p, hp⟩ := (hreach ▸ huv.symm.reachable : F.Reachable v u).exists_isPath
  have hpG : ∀ x ∈ p.edges, x ∈ G.edgeSet := fun x hx ↦
    SimpleGraph.edgeSet_mono hFG (p.edges_subset_edgeSet hx)
  refine ⟨u, .cons huv (p.transfer G hpG),
    (SimpleGraph.Walk.cons_isCycle_iff _ huv).mpr ⟨hp.transfer hpG, ?_⟩, by simp, fun x hx ↦ ?_⟩
  · rw [SimpleGraph.Walk.edges_transfer]; exact fun hm ↦ he.2 (p.edges_subset_edgeSet hm)
  · exact (List.mem_cons.mp (SimpleGraph.Walk.edges_cons _ _ ▸ hx)).imp id fun hxq ↦
      p.edges_subset_edgeSet (SimpleGraph.Walk.edges_transfer p hpG ▸ hxq)

/-- Cyclomatic characterization of `HasTwoCycles` on finite graphs: cyclomatic number `≥ 2`. -/
lemma hasTwoCycles_iff_ncard_edgeSet_add {α : Type*} [Finite α] {G : SimpleGraph α} :
    HasTwoCycles G ↔ Nat.card α + 2 ≤ G.edgeSet.ncard + Nat.card G.ConnectedComponent := by
  refine ⟨fun ⟨_, c₁, _, c₂, hc₁, hc₂, hne⟩ ↦ by_contra fun hlt ↦
    hne (cycle_edges_eq_of_ncard_le_add_one (by omega) hc₁ hc₂), fun hge2 ↦ ?_⟩
  obtain ⟨F, hFG, hF_acyc, hF_reach⟩ := G.exists_isAcyclic_reachable_eq_le
  have hF_eq := hF_acyc.ncard_edgeSet_add_card_connectedComponent
  rw [natCard_connectedComponent_eq_of_reachable_eq hF_reach] at hF_eq
  have := Set.ncard_sdiff_add_ncard_of_subset (SimpleGraph.edgeSet_mono hFG) (Set.toFinite _)
  have hgt1 : 1 < (G.edgeSet \ F.edgeSet).ncard := by omega
  obtain ⟨e₁, e₂, he₁, he₂, hne12⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp hgt1
  obtain ⟨u₁, c₁, hc₁, he₁_c₁, _⟩ := exists_fundamental_cycle hFG hF_reach he₁
  obtain ⟨u₂, c₂, hc₂, _, hsub₂⟩ := exists_fundamental_cycle hFG hF_reach he₂
  refine ⟨u₁, c₁, u₂, c₂, hc₁, hc₂, fun heq ↦ ?_⟩
  have he₁_c₂ : e₁ ∈ c₂.edges := by have hm : e₁ ∈ {x | x ∈ c₁.edges} := he₁_c₁; rwa [heq] at hm
  exact (hsub₂ e₁ he₁_c₂).elim hne12 he₁.2
/-- Cyclomatic characterization of `IsUnicyclicGraph` on finite graphs: cyclomatic number `= 1`. -/
lemma isUnicyclicGraph_iff_ncard_edgeSet_add {α : Type*} [Finite α] {G : SimpleGraph α} :
    IsUnicyclicGraph G ↔ G.edgeSet.ncard + Nat.card G.ConnectedComponent = Nat.card α + 1 := by
  have := natCard_le_ncard_edgeSet_add_card_connectedComponent G
  refine ⟨fun ⟨⟨_, c, hc⟩, huniq⟩ ↦ ?_, fun heq1 ↦ ?_⟩
  · have hne0 : G.edgeSet.ncard + Nat.card G.ConnectedComponent ≠ Nat.card α :=
      mt isAcyclic_iff_ncard_edgeSet_add_card_connectedComponent_eq.mpr fun ha ↦ ha c hc
    have hnot2 : ¬ HasTwoCycles G := fun ⟨_, c₁, _, c₂, hc₁, hc₂, hne⟩ ↦ hne (huniq c₁ c₂ hc₁ hc₂)
    rw [hasTwoCycles_iff_ncard_edgeSet_add] at hnot2; omega
  · have hnot_acyc : ¬ G.IsAcyclic := by
      rw [isAcyclic_iff_ncard_edgeSet_add_card_connectedComponent_eq]; omega
    exact ⟨SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hnot_acyc,
      fun _ c₁ _ c₂ hc₁ hc₂ ↦ cycle_edges_eq_of_ncard_le_add_one (by omega) hc₁ hc₂⟩

/-- Strict lower bound `(i : ℕ∞) < eRPrimeCut H.toPolymatroid 2` via absence of two distinct
cycles in `leviSub H J` for `J.card ≤ i`. -/
lemma lt_eRPrimeCut_toPolymatroid_iff {H : MultiHypergraph V E}
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty) {i : ℕ} :
    (i : ℕ∞) < eRPrimeCut H.toPolymatroid 2 ↔
      ∀ J : Finset E, J ⊆ H.edges → J.card ≤ i → ¬ HasTwoCycles (leviSub H J) := by
  rw [lt_eRPrimeCut_iff, H.toPolymatroid_ground]; refine forall_congr' fun J ↦ ?_
  rw [Finset.coe_subset]; refine imp_congr_right fun hJE ↦ imp_congr_right fun _ ↦ ?_
  rw [← not_le, rk_toPolymatroid_add_le_sum_iff hJE (fun e he ↦ hinc e (hJE he)),
    hasTwoCycles_iff_ncard_edgeSet_add, natCard_leviVertSet hJE]

private def sumRightOpt {α β : Type*} : α ⊕ β → Option β | .inl _ => none | .inr b => some b
private lemma two_mul_filterMap_sumRightOpt_add (H : MultiHypergraph V E) :
    ∀ {u v : H.verts ⊕ H.edges} (w : H.leviGraph.Walk u v),
      2 * (w.support.tail.filterMap sumRightOpt).length +
        (if u.isRight then 1 else 0) = w.length + (if v.isRight then 1 else 0)
  | _, _, .nil => by simp
  | u, _, .cons (v := z) hadj q => by
    have ih := two_mul_filterMap_sumRightOpt_add H q
    have hadj_sum : (if u.isRight then 1 else 0) + (if z.isRight then 1 else 0) = 1 := by
      cases u <;> cases z <;> [exact False.elim hadj; rfl; rfl; exact False.elim hadj]
    have hz_len : ∀ L : List (H.verts ⊕ H.edges),
        ((z :: L).filterMap sumRightOpt).length =
          (if z.isRight then 1 else 0) + (L.filterMap sumRightOpt).length := fun L ↦ by
      cases z <;> simp [sumRightOpt, List.filterMap_cons, add_comm]
    cases q <;> simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.tail_cons, List.filterMap_nil, List.length_nil, hz_len,
      SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at ih ⊢ <;> omega
private lemma isCycle_exists_rightFinset {H : MultiHypergraph V E} {u : H.verts ⊕ H.edges}
    {c : H.leviGraph.Walk u u} (hc : c.IsCycle) :
    ∃ R : Finset H.edges,
      c.length = 2 * R.card ∧ ∀ e : H.edges, e ∈ R ↔ Sum.inr e ∈ c.support := by
  classical
  have hsum := two_mul_filterMap_sumRightOpt_add H c
  have hnodup : (c.support.tail.filterMap sumRightOpt).Nodup :=
    hc.support_nodup.filterMap fun x y _ hx hy ↦ by
      cases x <;> cases hx; cases y <;> cases hy; rfl
  refine ⟨(c.support.tail.filterMap sumRightOpt).toFinset, ?_, fun e ↦ ?_⟩
  · rw [List.toFinset_card_of_nodup hnodup]; omega
  · rw [List.mem_toFinset, List.mem_filterMap]
    have hutail : u ∈ c.support.tail := c.end_mem_tail_support hc.not_nil
    have hsupp : Sum.inr e ∈ c.support ↔ Sum.inr e ∈ c.support.tail := by
      cases c with
      | nil => exact False.elim (hc.ne_nil rfl)
      | cons _ _ =>
        rw [SimpleGraph.Walk.support_cons, List.mem_cons, List.tail_cons]
        exact ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ hutail) id, Or.inr⟩
    rw [hsupp]; refine ⟨fun ⟨x, hx, hopt⟩ ↦ ?_, fun hm ↦ ⟨Sum.inr e, hm, rfl⟩⟩
    cases x <;> cases hopt; exact hx
private lemma isCycle_induce {α : Type*} {G : SimpleGraph α} {s : Set α} {u : α}
    {c : G.Walk u u} (hc : c.IsCycle) (hs : ∀ x ∈ c.support, x ∈ s) : (c.induce s hs).IsCycle :=
  (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (SimpleGraph.Embedding.induce (G := G) s).injective).mp ((c.map_induce hs).symm ▸ hc)

private lemma leviSub_isCycle_exists_subset {H : MultiHypergraph V E} {J : Finset E}
    {u : leviVertSet H J} {c : (leviSub H J).Walk u u} (hc : c.IsCycle) :
    ∃ S : Finset E, S ⊆ J ∧ c.length = 2 * S.card ∧
      ∀ K : Finset E, S ⊆ K → ¬ (leviSub H K).IsAcyclic := by
  let emb : leviSub H J ↪g H.leviGraph := SimpleGraph.Embedding.induce (leviVertSet H J)
  have hc' : (c.map emb.toHom).IsCycle := hc.map emb.injective
  obtain ⟨R, hlen, hR⟩ := isCycle_exists_rightFinset hc'
  refine ⟨R.map ⟨Subtype.val, Subtype.val_injective⟩, fun e he ↦ ?_, ?_, fun K hSK hacyc ↦ ?_⟩
  · rcases Finset.mem_map.mp he with ⟨x, hxR, rfl⟩
    have hsupp := (hR x).mp hxR; rw [SimpleGraph.Walk.support_map, List.mem_map] at hsupp
    rcases hsupp with ⟨⟨_ | _, hxJ⟩, _, hxeq⟩ <;> cases hxeq; exact hxJ
  · rw [Finset.card_map, ← SimpleGraph.Walk.length_map emb.toHom, hlen]
  · have hsK : ∀ x ∈ (c.map emb.toHom).support, x ∈ leviVertSet H K := by
      rintro (_ | e) hx <;> [trivial; exact hSK (Finset.mem_map.mpr ⟨e, (hR e).mpr hx, rfl⟩)]
    exact hacyc ((c.map emb.toHom).induce _ hsK) (isCycle_induce hc' hsK)

/-- Characterization of polymatroid circuits `IsCircuit H.toPolymatroid (C : Set E)` via unicyclic
`leviSub H C` and acyclicity of every single-hyperedge deletion `leviSub H (C.erase e)`. -/
lemma isCircuit_toPolymatroid_iff_leviSub [DecidableEq E] {H : MultiHypergraph V E}
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty) {C : Finset E} :
    IsCircuit H.toPolymatroid (C : Set E) ↔
      C ⊆ H.edges ∧ IsUnicyclicGraph (leviSub H C) ∧
        ∀ e ∈ C, (leviSub H (C.erase e)).IsAcyclic := by
  rw [isCircuit_finset_iff, H.toPolymatroid_ground, Finset.coe_subset]
  refine and_congr_right fun hCE ↦ ?_
  have := leviSub_ncard_add_rk_eq hCE (fun e he ↦ hinc e (hCE he))
  have huni : (H.toPolymatroid.rk (C : Set E) + 1 = ∑ i ∈ C, H.toPolymatroid.rk {i}) ↔
      IsUnicyclicGraph (leviSub H C) := by
    rw [isUnicyclicGraph_iff_ncard_edgeSet_add, natCard_leviVertSet hCE]; omega
  rw [huni]; refine and_congr_right fun _ ↦ forall₂_congr fun e _ ↦ ?_
  have her : C.erase e ⊆ H.edges := (Finset.erase_subset e C).trans hCE
  rw [isAcyclic_leviSub_iff_sum_rk_eq her (fun x hx ↦ hinc x (her hx)), eq_comm]

/-- Characterization of polymatroid circuits `IsCircuit H.toPolymatroid (C : Set E)` matching
paper `L425`: `leviSub H C` is unicyclic and its unique cycle has length `2 * C.card`. -/
lemma isCircuit_toPolymatroid_iff_unicyclic_length {H : MultiHypergraph V E}
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty) {C : Finset E} :
    IsCircuit H.toPolymatroid (C : Set E) ↔
      C ⊆ H.edges ∧ IsUnicyclicGraph (leviSub H C) ∧
        ∀ ⦃u : leviVertSet H C⦄ (c : (leviSub H C).Walk u u), c.IsCycle →
          c.length = 2 * C.card := by
  classical
  rw [isCircuit_toPolymatroid_iff_leviSub hinc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun herase _ c hc ↦ ?_,
    fun hlen e heC _ d hd ↦ ?_⟩
  · obtain ⟨S, hSC, hlen, hnot_acyc⟩ := leviSub_isCycle_exists_subset hc
    have hCS : C ⊆ S := fun e heC ↦ by_contra fun heS ↦
      hnot_acyc (C.erase e)
        (fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxe ↦ heS (hxe ▸ hx), hSC hx⟩) (herase e heC)
    rw [hlen, Finset.Subset.antisymm hSC hCS]
  · have hle_set : leviVertSet H (C.erase e) ≤ leviVertSet H C := by
      rintro (_ | _) h <;> [trivial; exact Finset.erase_subset e C h]
    let incEmb : leviSub H (C.erase e) ↪g leviSub H C := H.leviGraph.induceHomOfLE hle_set
    have hc_len : d.length = 2 * C.card := by
      simpa using hlen (d.map incEmb.toHom) (hd.map incEmb.injective)
    obtain ⟨S, hSer, hd_len, _⟩ := leviSub_isCycle_exists_subset hd
    have := Finset.card_le_card hSer; have := Finset.card_erase_add_one heC; omega

/-- Membership characterization for `circuitsOfCard H.toPolymatroid j` (`C_j(P_H)` in `L425`). -/
lemma mem_circuitsOfCard_toPolymatroid_iff {H : MultiHypergraph V E}
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty) {j : ℕ} {C : Finset E} :
    C ∈ circuitsOfCard H.toPolymatroid j ↔
      C ⊆ H.edges ∧ C.card = j ∧ IsUnicyclicGraph (leviSub H C) ∧
        ∀ ⦃u : leviVertSet H C⦄ (c : (leviSub H C).Walk u u), c.IsCycle → c.length = 2 * j := by
  rw [mem_circuitsOfCard_iff, isCircuit_toPolymatroid_iff_unicyclic_length hinc]
  exact ⟨fun ⟨⟨hCE, huni, hlen⟩, hj⟩ ↦ ⟨hCE, hj, huni, hj ▸ hlen⟩,
    fun ⟨hCE, hj, huni, hlen⟩ ↦ ⟨⟨hCE, huni, hj.symm ▸ hlen⟩, hj⟩⟩

/-- **Levi-Graph Girth Characterization** (`L450`): for `k ≤ #H.edges`, the Levi incidence graph
`H.leviGraph` has extended girth at least `2 * k + 2` iff every `k`-element hyperedge subset
`J ⊆ H.edges` satisfies `∑ e ∈ J, H.toPolymatroid.rk {e} = H.toPolymatroid.rk J`. -/
theorem two_mul_add_two_le_egirth_leviGraph_iff {H : MultiHypergraph V E}
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty) {k : ℕ} (hk : k ≤ #H.edges) :
    (2 * k + 2 : ℕ∞) ≤ H.leviGraph.egirth ↔
      ∀ J ⊆ H.edges, J.card = k →
        ∑ e ∈ J, H.toPolymatroid.rk {e} = H.toPolymatroid.rk (J : Set E) := by
  classical
  have hrhs : (∀ J ⊆ H.edges, J.card = k →
        ∑ e ∈ J, H.toPolymatroid.rk {e} = H.toPolymatroid.rk (J : Set E)) ↔
      ∀ J ⊆ H.edges, J.card = k → (leviSub H J).IsAcyclic :=
    forall₂_congr fun J hJE ↦ imp_congr_right fun _ ↦
      (isAcyclic_leviSub_iff_sum_rk_eq hJE (fun e he ↦ hinc e (hJE he))).symm
  rw [hrhs, SimpleGraph.le_egirth]
  refine ⟨fun hgirth J _ hJcard _ c hc ↦ ?_, fun hacyc _ w hw ↦ ?_⟩
  · obtain ⟨S, hSJ, hlen, _⟩ := leviSub_isCycle_exists_subset hc
    let embJ : leviSub H J ↪g H.leviGraph := SimpleGraph.Embedding.induce (leviVertSet H J)
    have hg : (2 * k + 2 : ℕ∞) ≤ ((c.map embJ.toHom).length : ℕ∞) :=
      hgirth _ _ (hc.map embJ.injective)
    rw [SimpleGraph.Walk.length_map] at hg
    have hg_nat : 2 * k + 2 ≤ c.length := by exact_mod_cast hg
    have := hJcard ▸ Finset.card_le_card hSJ; omega
  · obtain ⟨R, hlen_eq, hR⟩ := isCycle_exists_rightFinset hw
    by_contra hlt
    have hlt_nat : w.length < 2 * k + 2 := not_le.mp
      (mt ENat.natCast_le_natCast.mpr (by simpa using hlt))
    obtain ⟨T, hRT, hTcard⟩ := Finset.exists_superset_card_eq (s := R) (n := k) (by omega)
      (by rwa [Fintype.card_coe])
    let J : Finset E := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hJE : J ⊆ H.edges := fun e he ↦ by rcases Finset.mem_map.mp he with ⟨x, _, rfl⟩; exact x.2
    have hsJ : ∀ x ∈ w.support, x ∈ leviVertSet H J := by
      rintro (_ | e) hx <;> [trivial; exact Finset.mem_map.mpr ⟨e, hRT ((hR e).mpr hx), rfl⟩]
    exact hacyc J hJE (by rw [Finset.card_map, hTcard]) (w.induce _ hsJ) (isCycle_induce hw hsJ)

end CyclesAndGirth

end Papers.arxiv_2509_22142
