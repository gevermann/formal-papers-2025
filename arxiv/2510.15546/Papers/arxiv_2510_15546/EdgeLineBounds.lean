module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, Amel Jadlaoui, "Hodge
   Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations",
   arXiv:2510.15546, https://arxiv.org/abs/2510.15546. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur and Amel Jadlaoui, "Hodge Laplacians on Weighted Simplicial Complexes: Forms,
Closures, and Bounded Realizations", arXiv:2510.15546, https://arxiv.org/abs/2510.15546.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2510_15546/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Papers.arxiv_2510_15546.EdgeIsospectrality
public import Papers.arxiv_2510_15546.TopDegree
public import Papers.arxiv_2510_15546.TopDegreeExamples

/-!
# Edge-Laplacian Line-Graph Bounds and Unweighted Boundedness

Formalizes the first half of Section 7.2 (`subsec:application-line`: `eq:line-degree`,
`tab:lattices-combined` line-graph degrees, and `prop:top-bounded-ESA`) of Ennaceur and Jadlaoui
(`arXiv:2510.15546`) under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2510_15546`:

* `finite_neighborSet_lineGraph`, `lineGraphLocallyFinite`, `ncard_neighborSet_lineGraph_mk`,
  `lineGraph_degree_mk`, `lineGraph_degree_eq_of_edge`, `lineGraph_degree_le_of_degree_le`,
  `lineGraph_degree_eq_of_isRegularOfDeg`, `degree_le_of_lineGraph_degree_le`,
  `periodicLattices_lineGraph_degree`: line-graph local finiteness, exact degree identity
  `deg_{L(G)}({u, v}) = deg u + deg v - 2` (`eq:line-degree`), `Δ(L(G)) ≤ 2(Δ(G) - 1)`, and
  Table 1 line-graph degrees `(6, 10, 10, 14, 22, 6, 6, 14)` across all eight periodic lattices.
* `topHodgeBoundedOp_eq_weightedHodgeBoundedOp`, `prop_top_bounded_ESA`,
  `prop_top_bounded_ESA_of_degree_le`: essential self-adjointness and norm bounds
  `‖Δ_1‖ = ‖\widetilde{Δ}_1‖ ≤ Δ(L(G)) + 2` and `≤ 2 Δ(G)` (`prop:top-bounded-ESA`).

## Source correspondence

Corresponds to `0712_v26.tex`:
* `eq:line-degree` (lines 1508–1514) and `tab:lattices-combined` (lines 1573–1596):
  `lineGraph_degree_mk`, `lineGraph_degree_le_of_degree_le`, `periodicLattices_lineGraph_degree`.
* `prop:top-bounded-ESA` (lines 1516–1558): `prop_top_bounded_ESA`,
  `prop_top_bounded_ESA_of_degree_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset SimpleGraph
open scoped ENNReal InnerProductSpace LinearPMap

namespace Papers.arxiv_2510_15546

/-! ### 1. Line-graph local finiteness and degree identity (`eq:line-degree`) -/

section LineGraphDegrees

variable {V : Type*}

private noncomputable def lineGraphNeighborMap (G : SimpleGraph V) (u v : V)
    (he : s(u, v) ∈ G.edgeSet) :
    { x : G.neighborSet u // x.1 ≠ v } ⊕ { y : G.neighborSet v // y.1 ≠ u } →
      (G.lineGraph).neighborSet ⟨s(u, v), he⟩
  | Sum.inl ⟨⟨x, hx⟩, hxv⟩ =>
      ⟨⟨s(u, x), G.mem_edgeSet.mpr hx⟩, (SimpleGraph.lineGraph_adj_iff_exists).mpr
        ⟨fun h ↦ hxv (by
          have h' : s(u, v) = s(u, x) := Subtype.ext_iff.mp h
          rw [Sym2.eq_iff] at h'
          rcases h' with ⟨_, hvx⟩ | ⟨hux, _⟩
          · exact hvx.symm
          · exact (G.loopless.irrefl u (hux ▸ hx)).elim),
         u, show u ∈ (⟨s(u, v), he⟩ : G.edgeSet).1 from Sym2.mem_mk_left u v,
         show u ∈ (⟨s(u, x), G.mem_edgeSet.mpr hx⟩ : G.edgeSet).1 from Sym2.mem_mk_left u x⟩⟩
  | Sum.inr ⟨⟨y, hy⟩, hyu⟩ =>
      ⟨⟨s(v, y), G.mem_edgeSet.mpr hy⟩, (SimpleGraph.lineGraph_adj_iff_exists).mpr
        ⟨fun h ↦ hyu (by
          have h' : s(u, v) = s(v, y) := Subtype.ext_iff.mp h
          rw [Sym2.eq_iff] at h'
          rcases h' with ⟨huv, _⟩ | ⟨huy, _⟩
          · exact ((G.mem_edgeSet.mp he).ne huv).elim
          · exact huy.symm),
         v, show v ∈ (⟨s(u, v), he⟩ : G.edgeSet).1 from Sym2.mem_mk_right u v,
         show v ∈ (⟨s(v, y), G.mem_edgeSet.mpr hy⟩ : G.edgeSet).1 from Sym2.mem_mk_left v y⟩⟩

private lemma lineGraphNeighborMap_bijective (G : SimpleGraph V) (u v : V)
    (he : s(u, v) ∈ G.edgeSet) :
    Function.Bijective (lineGraphNeighborMap G u v he) := by
  have huv : u ≠ v := (G.mem_edgeSet.mp he).ne
  refine ⟨?_, ?_⟩
  · intro a b hab
    have heq : (lineGraphNeighborMap G u v he a).1.1 =
        (lineGraphNeighborMap G u v he b).1.1 := congr_arg (fun z ↦ z.1.1) hab
    rcases a with ⟨⟨x₁, hx₁⟩, h₁⟩ | ⟨⟨y₁, hy₁⟩, h₁⟩ <;>
      rcases b with ⟨⟨x₂, hx₂⟩, h₂⟩ | ⟨⟨y₂, hy₂⟩, h₂⟩ <;>
      dsimp only [lineGraphNeighborMap] at heq <;>
      rw [Sym2.eq_iff] at heq
    · rcases heq with ⟨_, rfl⟩ | ⟨hux, _⟩
      · rfl
      · exact (G.loopless.irrefl u (hux ▸ hx₂)).elim
    · rcases heq with ⟨huv', _⟩ | ⟨_, hxv⟩
      · exact (huv huv').elim
      · exact (h₁ hxv).elim
    · rcases heq with ⟨hvu', _⟩ | ⟨_, hyu⟩
      · exact (huv hvu'.symm).elim
      · exact (h₁ hyu).elim
    · rcases heq with ⟨_, rfl⟩ | ⟨hvy, _⟩
      · rfl
      · exact (G.loopless.irrefl v (hvy ▸ hy₂)).elim
  · rintro ⟨⟨e', he'⟩, hadj⟩
    obtain ⟨hne, w, hw₁, hw₂⟩ := (SimpleGraph.lineGraph_adj_iff_exists).mp hadj
    induction e' using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := G.mem_edgeSet.mp he'
    rcases Sym2.mem_iff.mp hw₁ with rfl | rfl
    · rcases Sym2.mem_iff.mp hw₂ with rfl | rfl
      · exact ⟨Sum.inl ⟨⟨b, hab⟩, fun h ↦ hne (Subtype.ext (by
          change s(w, v) = s(w, b); rw [show b = v from h]))⟩, rfl⟩
      · exact ⟨Sum.inl ⟨⟨a, hab.symm⟩, fun h ↦ hne (Subtype.ext (by
          change s(w, v) = s(a, w); rw [show a = v from h, Sym2.eq_swap]))⟩,
          Subtype.ext (Subtype.ext (Sym2.eq_swap))⟩
    · rcases Sym2.mem_iff.mp hw₂ with rfl | rfl
      · exact ⟨Sum.inr ⟨⟨b, hab⟩, fun h ↦ hne (Subtype.ext (by
          change s(u, w) = s(w, b); rw [show b = u from h, Sym2.eq_swap]))⟩, rfl⟩
      · exact ⟨Sum.inr ⟨⟨a, hab.symm⟩, fun h ↦ hne (Subtype.ext (by
          change s(u, w) = s(a, w); rw [show a = u from h]))⟩,
          Subtype.ext (Subtype.ext (Sym2.eq_swap))⟩

private noncomputable def lineGraphNeighborEquiv (G : SimpleGraph V) (u v : V)
    (he : s(u, v) ∈ G.edgeSet) :
    { x : G.neighborSet u // x.1 ≠ v } ⊕ { y : G.neighborSet v // y.1 ≠ u } ≃
      (G.lineGraph).neighborSet ⟨s(u, v), he⟩ :=
  Equiv.ofBijective (lineGraphNeighborMap G u v he) (lineGraphNeighborMap_bijective G u v he)

/-- If `G` is locally finite, every edge of `G` has finitely many neighbors in `G.lineGraph`. -/
theorem finite_neighborSet_lineGraph (G : SimpleGraph V) [G.LocallyFinite] (e : G.edgeSet) :
    ((G.lineGraph).neighborSet e).Finite := by
  rcases e with ⟨z, hz⟩
  induction z using Sym2.ind with | _ u v =>
  let _ : Finite ((G.lineGraph).neighborSet ⟨s(u, v), hz⟩) :=
    (Equiv.finite_iff (lineGraphNeighborEquiv G u v hz)).mp inferInstance
  exact Set.toFinite _

/-- Locally finite instance on `G.lineGraph` induced by `[G.LocallyFinite]`. -/
@[instance_reducible]
def lineGraphLocallyFinite (G : SimpleGraph V) [G.LocallyFinite] : G.lineGraph.LocallyFinite :=
  fun e ↦
    let _ := (finite_neighborSet_lineGraph G e).to_subtype
    Fintype.ofFinite ((G.lineGraph).neighborSet e)

/-- Any edge endpoints have degree at least `1`. -/
theorem one_le_degree_of_adj {G : SimpleGraph V} [G.LocallyFinite] {u v : V} (h : G.Adj u v) :
    1 ≤ G.degree u := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩

/-- Exact `ncard` line-graph degree identity `((G.lineGraph).neighborSet ⟨s(u, v), he⟩).ncard =
G.degree u + G.degree v - 2` (`eq:line-degree`), requiring only `[G.LocallyFinite]`. -/
theorem ncard_neighborSet_lineGraph_mk {G : SimpleGraph V} [G.LocallyFinite] {u v : V}
    (he : s(u, v) ∈ G.edgeSet) :
    ((G.lineGraph).neighborSet ⟨s(u, v), he⟩).ncard = G.degree u + G.degree v - 2 := by
  classical
  have huv : G.Adj u v := G.mem_edgeSet.mp he
  have h1u : 1 ≤ G.degree u := one_le_degree_of_adj huv
  have h1v : 1 ≤ G.degree v := one_le_degree_of_adj huv.symm
  have hcard : ∀ (a b : V), G.Adj a b →
      Nat.card { x : G.neighborSet a // x.1 ≠ b } = G.degree a - 1 := fun a b hab ↦ by
    let e : { x : G.neighborSet a // x.1 ≠ b } ≃ (G.neighborFinset a \ {b} : Finset V) :=
      { toFun := fun x ↦ ⟨x.1.1, Finset.mem_sdiff.mpr
          ⟨(G.mem_neighborFinset a _).mpr x.1.2, Finset.notMem_singleton.mpr x.2⟩⟩
        invFun := fun x ↦ ⟨⟨x.1, (G.mem_neighborFinset a _).mp (Finset.mem_sdiff.mp x.2).1⟩,
          Finset.notMem_singleton.mp (Finset.mem_sdiff.mp x.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
      Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
        ((G.mem_neighborFinset a b).mpr hab)),
      Finset.card_singleton, G.card_neighborFinset_eq_degree]
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (lineGraphNeighborEquiv G u v he),
    Nat.card_sum, hcard u v huv, hcard v u huv.symm]
  omega

/-- **Equation (`eq:line-degree`)**: exact line-graph degree identity
`deg_{L(G)}({u, v}) = deg u + deg v - 2`. -/
theorem lineGraph_degree_mk (G : SimpleGraph V) [G.LocallyFinite] [G.lineGraph.LocallyFinite]
    {u v : V} (he : s(u, v) ∈ G.edgeSet) :
    (G.lineGraph).degree ⟨s(u, v), he⟩ = G.degree u + G.degree v - 2 := by
  rw [← G.lineGraph.ncard_neighborSet, ncard_neighborSet_lineGraph_mk he]

/-- Every edge `e : G.edgeSet` has endpoints `u, v` with `(G.lineGraph).degree e =
G.degree u + G.degree v - 2`. -/
theorem lineGraph_degree_eq_of_edge (G : SimpleGraph V) [G.LocallyFinite]
    [G.lineGraph.LocallyFinite] (e : G.edgeSet) :
    ∃ u v : V, s(u, v) = e.1 ∧ G.Adj u v ∧
      (G.lineGraph).degree e = G.degree u + G.degree v - 2 := by
  rcases e with ⟨z, hz⟩
  induction z using Sym2.ind with | _ u v =>
  exact ⟨u, v, rfl, G.mem_edgeSet.mp hz, lineGraph_degree_mk G hz⟩

/-- If every vertex degree in `G` is bounded by `D` (`1 ≤ D`), every edge in `G.lineGraph` has
degree at most `2 * (D - 1)` (`eq:line-degree`). -/
theorem lineGraph_degree_le_of_degree_le (G : SimpleGraph V) [G.LocallyFinite]
    [G.lineGraph.LocallyFinite] {D : ℕ} (hD : ∀ v : V, G.degree v ≤ D) (hD1 : 1 ≤ D)
    (e : G.edgeSet) : (G.lineGraph).degree e ≤ 2 * (D - 1) := by
  obtain ⟨u, v, -, -, heq⟩ := lineGraph_degree_eq_of_edge G e
  have hu := hD u
  have hv := hD v
  omega

/-- On a `d`-regular graph, every edge of `G.lineGraph` has exact degree `2 * (d - 1)`. -/
theorem lineGraph_degree_eq_of_isRegularOfDeg (G : SimpleGraph V) [G.LocallyFinite]
    [G.lineGraph.LocallyFinite] {d : ℕ} (hG : IsRegularOfDeg G d) (e : G.edgeSet) :
    (G.lineGraph).degree e = 2 * (d - 1) := by
  obtain ⟨u, v, -, huv, heq⟩ := lineGraph_degree_eq_of_edge G e
  have hreg := hG.isRegularOfDegree
  have h1 : 1 ≤ d := by rw [← hreg u]; exact one_le_degree_of_adj huv
  rw [heq, hreg u, hreg v]
  omega

/-- Converse vertex degree bound: if every edge of `G.lineGraph` has `ncard ≤ L`, then every
vertex of `G` has degree at most `L + 1`. -/
theorem degree_le_of_lineGraph_ncard_le {G : SimpleGraph V} [G.LocallyFinite] {L : ℕ}
    (hL : ∀ e : G.edgeSet, ((G.lineGraph).neighborSet e).ncard ≤ L) (v : V) :
    G.degree v ≤ L + 1 := by
  classical
  by_cases hv : G.degree v = 0
  · omega
  · have hpos : (G.neighborFinset v).Nonempty :=
      Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; omega)
    obtain ⟨w, hw⟩ := hpos
    have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    have hw1 : 1 ≤ G.degree w := one_le_degree_of_adj hvw.symm
    have hle := hL ⟨s(v, w), G.mem_edgeSet.mpr hvw⟩
    rw [ncard_neighborSet_lineGraph_mk (G.mem_edgeSet.mpr hvw)] at hle
    omega

/-- Converse vertex degree bound: if every edge of `G.lineGraph` has degree at most `L`, then
every vertex of `G` has degree at most `L + 1`. -/
theorem degree_le_of_lineGraph_degree_le (G : SimpleGraph V) [G.LocallyFinite]
    [G.lineGraph.LocallyFinite] {L : ℕ} (hL : ∀ e : G.edgeSet, (G.lineGraph).degree e ≤ L)
    (v : V) : G.degree v ≤ L + 1 :=
  degree_le_of_lineGraph_ncard_le (fun e ↦ by rw [G.lineGraph.ncard_neighborSet]; exact hL e) v

/-- **Table 1 (`tab:lattices-combined`)**: exact line-graph degrees
`(6, 10, 10, 14, 22, 6, 6, 14)` across all eight periodic lattices. -/
theorem periodicLattices_lineGraph_degree :
    (∀ [squareLatticeGraph.LocallyFinite] [squareLatticeGraph.lineGraph.LocallyFinite]
      (e : squareLatticeGraph.edgeSet), squareLatticeGraph.lineGraph.degree e = 6) ∧
    (∀ [triangularLatticeGraph.LocallyFinite] [triangularLatticeGraph.lineGraph.LocallyFinite]
      (e : triangularLatticeGraph.edgeSet), triangularLatticeGraph.lineGraph.degree e = 10) ∧
    (∀ [cubicLatticeGraph.LocallyFinite] [cubicLatticeGraph.lineGraph.LocallyFinite]
      (e : cubicLatticeGraph.edgeSet), cubicLatticeGraph.lineGraph.degree e = 10) ∧
    (∀ [bccLatticeGraph.LocallyFinite] [bccLatticeGraph.lineGraph.LocallyFinite]
      (e : bccLatticeGraph.edgeSet), bccLatticeGraph.lineGraph.degree e = 14) ∧
    (∀ [fccLatticeGraph.LocallyFinite] [fccLatticeGraph.lineGraph.LocallyFinite]
      (e : fccLatticeGraph.edgeSet), fccLatticeGraph.lineGraph.degree e = 22) ∧
    (∀ [kagomeLatticeGraph.LocallyFinite] [kagomeLatticeGraph.lineGraph.LocallyFinite]
      (e : kagomeLatticeGraph.edgeSet), kagomeLatticeGraph.lineGraph.degree e = 6) ∧
    (∀ [diamondLatticeGraph.LocallyFinite] [diamondLatticeGraph.lineGraph.LocallyFinite]
      (e : diamondLatticeGraph.edgeSet), diamondLatticeGraph.lineGraph.degree e = 6) ∧
    (∀ [hypercubic4LatticeGraph.LocallyFinite]
      [hypercubic4LatticeGraph.lineGraph.LocallyFinite]
      (e : hypercubic4LatticeGraph.edgeSet), hypercubic4LatticeGraph.lineGraph.degree e = 14) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro _ _ e
  · exact lineGraph_degree_eq_of_isRegularOfDeg _ isRegularOfDeg_squareLatticeGraph e
  · exact lineGraph_degree_eq_of_isRegularOfDeg _ isRegularOfDeg_triangularLatticeGraph e
  · exact lineGraph_degree_eq_of_isRegularOfDeg _ isRegularOfDeg_cubicLatticeGraph e
  · exact lineGraph_degree_eq_of_isRegularOfDeg _ isRegularOfDeg_bccLatticeGraph e
  · exact lineGraph_degree_eq_of_isRegularOfDeg _ isRegularOfDeg_fccLatticeGraph e
  · exact lineGraph_degree_eq_of_isRegularOfDeg _ isRegularOfDeg_kagomeLatticeGraph e
  · exact lineGraph_degree_eq_of_isRegularOfDeg _ isRegularOfDeg_diamondLatticeGraph e
  · exact lineGraph_degree_eq_of_isRegularOfDeg _ isRegularOfDeg_hypercubic4LatticeGraph e

end LineGraphDegrees

/-! ### 2. Unweighted boundedness & essential self-adjointness (`prop:top-bounded-ESA`) -/

section UnweightedTopBoundedESA

variable {V : Type*}

/-- On a locally finite `1`-complex satisfying `(A1)` and `(A2)`, `topHodgeBoundedOp` coincides
with `weightedHodgeBoundedOp`. -/
theorem topHodgeBoundedOp_eq_weightedHodgeBoundedOp (S : WeightedFlagComplex V 1)
    (hlf : S.graph.IsLocallyFinite)
    (hA1 : BddAbove (Set.range (schurDegree (topWeightedKernel S))))
    (hA2 : BddAbove (Set.range fun σ ↦ |topDiagPotential S σ|))
    (hdn : HasBoundedRawDownDeg S 1) (hup : HasBoundedRawUpDeg S 1) :
    topHodgeBoundedOp S (summable_topWeightedKernel_of_isLocallyFinite S hlf) hA1 hA2 =
      weightedHodgeBoundedOp S 1 le_rfl hlf.hasFiniteUpDegrees hdn hup := by
  refine DFunLike.coe_injective <|
    (topHodgeBoundedOp S (summable_topWeightedKernel_of_isLocallyFinite S hlf)
      hA1 hA2).continuous.ext_on (dense_compactSkewCore S 1 le_rfl)
      (weightedHodgeBoundedOp S 1 le_rfl hlf.hasFiniteUpDegrees hdn hup).continuous
      fun u hu ↦ ?_
  let u₀ : compactSkewCore S 1 le_rfl := ⟨u, hu⟩
  change topHodgeBoundedOp S (summable_topWeightedKernel_of_isLocallyFinite S hlf) hA1 hA2 u₀.1 =
    weightedHodgeBoundedOp S 1 le_rfl hlf.hasFiniteUpDegrees hdn hup u₀.1
  rw [topHodgeBoundedOp_apply_core, weightedHodgeBoundedOp_apply]
  have htop : (topHodgeOp S (summable_topWeightedKernel_of_isLocallyFinite S hlf) hA1 hA2) u₀ =
      hodgeBlockOp S 1 le_rfl hlf u₀ := by
    have heq := topHodgeOp_eq_hodgeBlockOp S hlf hA1 hA2
    have happ : ∀ (A B : WeightedL2Cochain S 1 le_rfl →ₗ.[ℂ] WeightedL2Cochain S 1 le_rfl)
        (h : A = B) (x : A.domain), A x = B ⟨x.1, h ▸ x.2⟩ := by
      rintro _ B rfl _; rfl
    exact happ _ _ heq u₀
  let u' : (normHodgeBlockPMap S 1 le_rfl hlf).domain :=
    ⟨(unweightedToWeightedEquiv S 1 le_rfl).symm u₀.1, by
      rw [normHodgeBlockPMap_domain, mem_compactUnweightedSkewCore_iff_weighted]
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact u₀.2⟩
  have hnorm_p : normHodgeBlockPMap S 1 le_rfl hlf u' =
      (unweightedToWeightedEquiv S 1 le_rfl).symm (hodgeBlockOp S 1 le_rfl hlf u₀) := by
    have hdef := normHodgeBlockPMap_def S 1 le_rfl hlf
    have happ : ∀ (A B : skewL2Subspace S.graph.toSimpleGraph 1 →ₗ.[ℂ]
        skewL2Subspace S.graph.toSimpleGraph 1) (h : A = B) (x : A.domain),
        A x = B ⟨x.1, h ▸ x.2⟩ := by rintro _ B rfl _; rfl
    rw [happ _ _ hdef u', LinearPMap.unitaryConj_apply]
    refine congr_arg (unweightedToWeightedEquiv S 1 le_rfl).symm
      (congr_arg (hodgeBlockOp S 1 le_rfl hlf) (Subtype.ext ?_))
    change (unweightedToWeightedEquiv S 1 le_rfl).symm.symm
      ((unweightedToWeightedEquiv S 1 le_rfl).symm u₀.1) = u₀.1
    rw [LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.apply_symm_apply]
  rw [htop, show (unweightedToWeightedEquiv S 1 le_rfl).symm u₀.1 = u'.1 from rfl,
    normHodgeBoundedOp_apply_core S 1 le_rfl hlf hdn hup u', hnorm_p,
    LinearIsometryEquiv.apply_symm_apply]

/-- Transport of line-graph finiteness and `ncard ≤ L` to `lineComplex G 1`. -/
theorem lineComplexOne_neighborSet_finite_and_ncard_le (G : SimpleGraph V) [G.LocallyFinite]
    {L : ℕ} (hL : ∀ e : G.edgeSet, ((G.lineGraph).neighborSet e).ncard ≤ L) :
    (∀ σ : UnorientedSimplex G 1, ((lineComplex G 1).neighborSet σ).Finite) ∧
      (∀ σ : UnorientedSimplex G 1, ((lineComplex G 1).neighborSet σ).ncard ≤ L) := by
  let iso := lineComplexOneIsoLineGraph G
  have heq : ∀ σ : UnorientedSimplex G 1,
      (lineComplex G 1).neighborSet σ ≃ (G.lineGraph).neighborSet (iso σ) := fun σ ↦
    { toFun := fun τ ↦ ⟨iso τ.1, iso.map_adj_iff.mpr τ.2⟩
      invFun := fun e ↦ ⟨iso.symm e.1, by
        have h := iso.symm.map_adj_iff.mpr e.2
        rwa [iso.symm_apply_apply] at h⟩
      left_inv := fun τ ↦ Subtype.ext (iso.symm_apply_apply τ.1)
      right_inv := fun e ↦ Subtype.ext (iso.apply_symm_apply e.1) }
  refine ⟨fun σ ↦ ?_, fun σ ↦ ?_⟩
  · let _ : Finite ((lineComplex G 1).neighborSet σ) :=
      (Equiv.finite_iff (heq σ)).mpr (finite_neighborSet_lineGraph G (iso σ)).to_subtype
    exact Set.toFinite _
  · rw [← Nat.card_coe_set_eq, Nat.card_congr (heq σ), Nat.card_coe_set_eq]
    exact hL (iso σ)

private lemma lineComplexOne_neighborSet_transport {H₁ H₂ : SimpleGraph V} (h : H₁ = H₂)
    [H₂.LocallyFinite] {L : ℕ}
    (hL : ∀ e : H₂.edgeSet, ((H₂.lineGraph).neighborSet e).ncard ≤ L) :
    (∀ σ : UnorientedSimplex H₁ 1, ((lineComplex H₁ 1).neighborSet σ).Finite) ∧
      (∀ σ : UnorientedSimplex H₁ 1, ((lineComplex H₁ 1).neighborSet σ).ncard ≤ L) := by
  subst h
  exact lineComplexOne_neighborSet_finite_and_ncard_le H₁ hL

/-- On `WeightedFlagComplex.unit G 1 le_rfl`, `[G.LocallyFinite]` implies `IsLocallyFinite`. -/
theorem isLocallyFinite_unit (G : SimpleGraph V) [G.LocallyFinite] :
    (WeightedFlagComplex.unit G 1 le_rfl).graph.IsLocallyFinite := by
  intro x
  rw [WeightedFlagComplex.unit_graph, WeightedGraph.unit_toSimpleGraph]
  exact Set.toFinite _

private lemma normalizedDegree_unit_eq_degree (G : SimpleGraph V) [G.LocallyFinite] (x : V) :
    (WeightedFlagComplex.unit G 1 le_rfl).graph.normalizedDegree x = G.degree x := by
  rw [WeightedFlagComplex.unit_graph, WeightedGraph.normalizedDegree_def,
    WeightedGraph.unit_m₀, inv_one, one_mul,
    tsum_eq_sum (s := G.neighborFinset x) fun y hy ↦
      WeightedGraph.unit_m₁_of_not_adj fun hadj ↦ hy ((G.mem_neighborFinset x y).mpr hadj)]
  have h1 : ∀ y ∈ G.neighborFinset x, (WeightedGraph.unit G).m₁ x y = 1 := fun y hy ↦
    WeightedGraph.unit_m₁_of_adj ((G.mem_neighborFinset x y).mp hy)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul,
    mul_one]

/-- When every edge of `G.lineGraph` has `ncard ≤ L`, `normalizedDegree` on
`WeightedFlagComplex.unit G 1 le_rfl` is bounded above by `(L : ℝ) + 1`. -/
theorem bddAbove_normalizedDegree_unit_of_lineGraph_ncard_le (G : SimpleGraph V) [G.LocallyFinite]
    {L : ℕ} (hL : ∀ e : G.edgeSet, ((G.lineGraph).neighborSet e).ncard ≤ L) :
    BddAbove (Set.range (WeightedFlagComplex.unit G 1 le_rfl).graph.normalizedDegree) := by
  refine ⟨(L : ℝ) + 1, ?_⟩
  rintro _ ⟨v, rfl⟩
  rw [normalizedDegree_unit_eq_degree]
  exact_mod_cast degree_le_of_lineGraph_ncard_le hL v

/-- When every edge of `G.lineGraph` has degree at most `L`, `normalizedDegree` on
`WeightedFlagComplex.unit G 1 le_rfl` is bounded above. -/
theorem bddAbove_normalizedDegree_unit_of_lineGraph_degree_le (G : SimpleGraph V)
    [G.LocallyFinite] [G.lineGraph.LocallyFinite] {L : ℕ}
    (hL : ∀ e : G.edgeSet, (G.lineGraph).degree e ≤ L) :
    BddAbove (Set.range (WeightedFlagComplex.unit G 1 le_rfl).graph.normalizedDegree) :=
  bddAbove_normalizedDegree_unit_of_lineGraph_ncard_le G fun e ↦ by
    rw [G.lineGraph.ncard_neighborSet]; exact hL e

/-- **Proposition `prop:top-bounded-ESA`**: on any locally finite unweighted graph `G` with
bounded line-graph degree `deg_{L(G)}(e) ≤ L`, the top-degree Hodge Laplacian `Δ₁` is essentially
self-adjoint on the compact skew core, `hodgeBlockOp.closure` equals `weightedHodgeBoundedOp`,
and `‖Δ₁‖ = ‖\widetilde{Δ}_1‖ ≤ L + 2`. -/
theorem prop_top_bounded_ESA (G : SimpleGraph V) [G.LocallyFinite] [G.lineGraph.LocallyFinite]
    {L : ℕ} (hL : ∀ e : G.edgeSet, (G.lineGraph).degree e ≤ L) :
    let S := WeightedFlagComplex.unit G 1 le_rfl
    let hlf := isLocallyFinite_unit G
    let hbd := bddAbove_normalizedDegree_unit_of_lineGraph_degree_le G hL
    let hdn := (hasBoundedRawDownDeg_one_iff S).mpr hbd
    let hup := hasBoundedRawUpDeg_of_ge S le_rfl
    (∀ σ, topDiagPotential S σ = 2) ∧
    schurDegreeSup (topWeightedKernel S) ≤ (L : ℝ) ∧
    sSup (Set.range fun σ ↦ |topDiagPotential S σ|) ≤ 2 ∧
    (hodgeBlockOp S 1 le_rfl hlf).IsEssentiallySelfAdjoint ∧
    (normHodgeBlockPMap S 1 le_rfl hlf).IsEssentiallySelfAdjoint ∧
    (hodgeBlockOp S 1 le_rfl hlf).closure =
      ((weightedHodgeBoundedOp S 1 le_rfl hlf.hasFiniteUpDegrees hdn hup :
        _ →ₗ[ℂ] _).toPMap ⊤) ∧
    ‖weightedHodgeBoundedOp S 1 le_rfl hlf.hasFiniteUpDegrees hdn hup‖ =
      ‖normHodgeBoundedOp S 1 le_rfl hlf.hasFiniteUpDegrees hdn hup‖ ∧
    ‖normHodgeBoundedOp S 1 le_rfl hlf.hasFiniteUpDegrees hdn hup‖ ≤ (L : ℝ) + 2 := by
  intro S hlf hbd hdn hup
  have hV : ∀ σ, topDiagPotential S σ = 2 := fun σ ↦ by rw [topDiagPotential_unit]; norm_num
  have hL' : ∀ e : G.edgeSet, ((G.lineGraph).neighborSet e).ncard ≤ L := fun e ↦ by
    rw [G.lineGraph.ncard_neighborSet]; exact hL e
  have htr := lineComplexOne_neighborSet_transport (WeightedGraph.unit_toSimpleGraph G) hL'
  have hlo : ∀ τ : UnorientedSimplex S.graph.toSimpleGraph (1 - 1),
      (1 : ℝ) ≤ S.weightOnUnoriented τ := fun τ ↦ by
    obtain ⟨x, rfl⟩ := OrderedClique.toUnoriented_surjective _ _ τ
    rw [WeightedFlagComplex.weightOnUnoriented_toUnoriented_eq,
      WeightedFlagComplex.unit_weightOnClique le_rfl (by omega)]
  have hhi : ∀ σ : UnorientedSimplex S.graph.toSimpleGraph 1,
      S.weightOnUnoriented σ ≤ (1 : ℝ) := fun σ ↦ by
    obtain ⟨x, rfl⟩ := OrderedClique.toUnoriented_surjective _ _ σ
    rw [WeightedFlagComplex.weightOnUnoriented_toUnoriented_eq,
      WeightedFlagComplex.unit_weightOnClique le_rfl le_rfl]
  have hschur : schurDegreeSup (topWeightedKernel S) ≤ (L : ℝ) := by
    simpa [div_one] using
      schurDegreeSup_topWeightedKernel_le_of_line_degree S zero_lt_one zero_le_one hlo hhi
        htr.1 htr.2
  have hVsup : BddAbove (Set.range fun σ ↦ |topDiagPotential S σ|) ∧
      sSup (Set.range fun σ ↦ |topDiagPotential S σ|) ≤ 2 := by
    simpa [div_one, one_add_one_eq_two] using
      topDiagPotential_sup_le_of_bounds S zero_lt_one zero_le_one hlo hhi
  have hA1 : BddAbove (Set.range (schurDegree (topWeightedKernel S))) := by
    refine ⟨(L : ℝ), ?_⟩
    rintro _ ⟨σ, rfl⟩
    simpa [div_one] using
      schurDegree_topWeightedKernel_le_of_line_degree S zero_lt_one zero_le_one hlo hhi
        (htr.1 σ) (htr.2 σ)
  have hesa_h := isEssentiallySelfAdjoint_hodgeBlockOp_top S hlf hA1 hVsup.1
  have hesa_n := isEssentiallySelfAdjoint_normHodgeBlockPMap S 1 le_rfl hlf hdn hup
  have htop_eq := topHodgeBoundedOp_eq_weightedHodgeBoundedOp S hlf hA1 hVsup.1 hdn hup
  have hcl : (hodgeBlockOp S 1 le_rfl hlf).closure =
      ((weightedHodgeBoundedOp S 1 le_rfl hlf.hasFiniteUpDegrees hdn hup :
        _ →ₗ[ℂ] _).toPMap ⊤) := by
    rw [closure_hodgeBlockOp_top_eq S hlf hA1 hVsup.1, htop_eq]
  have hnorm_eq := opNorm_weightedHodgeBoundedOp_eq S 1 le_rfl hlf.hasFiniteUpDegrees hdn hup
  have hnorm_le :
      ‖normHodgeBoundedOp S 1 le_rfl hlf.hasFiniteUpDegrees hdn hup‖ ≤ (L : ℝ) + 2 := by
    rw [← hnorm_eq, ← htop_eq]
    exact (opNorm_topHodgeBoundedOp_le S _ hA1 hVsup.1).trans (add_le_add hschur hVsup.2)
  exact ⟨hV, hschur, hVsup.2, hesa_h, hesa_n, hcl, hnorm_eq, hnorm_le⟩

/-- Vertex-degree corollary of `prop:top-bounded-ESA`: if `∀ v, G.degree v ≤ D` (without requiring
regularity or `D ≥ 2`), then `Δ₁` and `\widetilde{Δ}_1` are essentially self-adjoint with norm
at most `2 * D`. -/
theorem prop_top_bounded_ESA_of_degree_le (G : SimpleGraph V) [G.LocallyFinite] {D : ℕ}
    (hD : ∀ v : V, G.degree v ≤ D) :
    let S := WeightedFlagComplex.unit G 1 le_rfl
    let hlf := isLocallyFinite_unit G
    have hbd : BddAbove (Set.range S.graph.normalizedDegree) := ⟨(D : ℝ), by
      rintro _ ⟨v, rfl⟩; rw [normalizedDegree_unit_eq_degree]; exact_mod_cast hD v⟩
    let hdn := (hasBoundedRawDownDeg_one_iff S).mpr hbd
    let hup := hasBoundedRawUpDeg_of_ge S le_rfl
    (hodgeBlockOp S 1 le_rfl hlf).IsEssentiallySelfAdjoint ∧
    (normHodgeBlockPMap S 1 le_rfl hlf).IsEssentiallySelfAdjoint ∧
    ‖weightedHodgeBoundedOp S 1 le_rfl hlf.hasFiniteUpDegrees hdn hup‖ =
      ‖normHodgeBoundedOp S 1 le_rfl hlf.hasFiniteUpDegrees hdn hup‖ ∧
    ‖normHodgeBoundedOp S 1 le_rfl hlf.hasFiniteUpDegrees hdn hup‖ ≤ 2 * (D : ℝ) := by
  let _ := lineGraphLocallyFinite G
  intro S hlf hbd hdn hup
  by_cases hD0 : D = 0
  · subst hD0
    have hL : ∀ e : G.edgeSet, (G.lineGraph).degree e ≤ 0 := fun e ↦ by
      obtain ⟨u, _, -, huv, _⟩ := lineGraph_degree_eq_of_edge G e
      have h1 := one_le_degree_of_adj huv
      have hu := hD u
      omega
    have hres := prop_top_bounded_ESA G hL
    have hnorm0 : ‖normHodgeBoundedOp S 1 le_rfl hlf.hasFiniteUpDegrees hdn hup‖ ≤ 0 := by
      rw [opNorm_normHodgeBoundedOp_one_eq_zero S hlf.hasFiniteUpDegrees hbd]
      refine (opNorm_normHodgeBoundedOp_zero_le S hlf.hasFiniteUpDegrees hbd).trans ?_
      have hs : sSup (Set.range S.graph.normalizedDegree) ≤ 0 := by
        rcases isEmpty_or_nonempty V with hE | ⟨v₀⟩
        · let _ : IsEmpty V := hE; rw [Set.range_eq_empty, Real.sSup_empty]
        · let _ : Nonempty V := v₀
          refine csSup_le (Set.range_nonempty _) ?_
          rintro _ ⟨v, rfl⟩
          rw [normalizedDegree_unit_eq_degree]
          have hv : G.degree v = 0 := Nat.le_zero.mp (hD v)
          simp [hv]
      linarith
    refine ⟨hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2.2.1, by simpa using hnorm0⟩
  · have hD1 : 1 ≤ D := Nat.pos_of_ne_zero hD0
    have hL : ∀ e : G.edgeSet, (G.lineGraph).degree e ≤ 2 * (D - 1) :=
      lineGraph_degree_le_of_degree_le G hD hD1
    have hres := prop_top_bounded_ESA G hL
    refine ⟨hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2.2.1, ?_⟩
    refine hres.2.2.2.2.2.2.2.trans_eq ?_
    have hcast : ((2 * (D - 1) : ℕ) : ℝ) + 2 = 2 * (D : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub hD1]; push_cast; ring
    exact hcast

end UnweightedTopBoundedESA

end Papers.arxiv_2510_15546

end
