module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuga Kanaya, Kenjiro Takazawa, "On the
   Equivalence of the Graph-Structural and Optimization-Based Characterizations of Popular
   Matchings", arXiv:2508.00349 (v2), https://arxiv.org/abs/2508.00349. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DulmageMendelsohn
public import PaperLib.Optimization.IntegerProgramming.LeftMatchingLP

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries and House Allocation (HA) Instances

Formalizes Sections 2.1 and 2.2 of Yuga Kanaya and Kenjiro Takazawa, *On the Equivalence of the
Graph-Structural and Optimization-Based Characterizations of Popular Matchings*
(`arXiv:2508.00349v2`), under standard Lean axioms:

1. **Section 2.1 (`thm_konig`, `lem_dm`, `lem_int_mm`)**: König's min-max theorem, the
   Dulmage–Mendelsohn properties, Egerváry's LP integrality lemma, `w`-vertex covers,
   maximum-weight matchings, and alternating cycles.
2. **Section 2.2 (`HouseAllocation`)**: Canonical HA problem carrier, `f(a)`, `H_f`, `s(a)`,
   majority margin `Δ(M, N)`, `IsPopular`, `GraphChar`, `weight`, and `OptChar`.

## Source correspondence

- `\label{THMkonig}` (`main.tex:318–322`): `Papers.arxiv_2508_00349.thm_konig`
- `\label{LEMDM}` (`main.tex:341–352`): `Papers.arxiv_2508_00349.lem_dm`
- `\label{LEMintmm}` (`main.tex:412–418`): `Papers.arxiv_2508_00349.lem_int_mm`
- Section 2.2 (`main.tex:421–531`): `Papers.arxiv_2508_00349.HouseAllocation`
-/

public section

open SimpleGraph Optimization

namespace Papers.arxiv_2508_00349

/-! ### 1. Section 2.1: Maximum Matchings, Alternating Cycles, and Matching LPs -/

section Basics

/-- König's min-max theorem for finite bipartite graphs. -/
theorem thm_konig {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsBipartite) :
    G.matchingNumber = G.vertexCoverNum ∧
      ∃ (M : G.Subgraph) (C : Finset V),
        M.IsMaxMatching ∧ G.IsVertexCover (C : Set V) ∧ M.edgeSet.ncard = C.card :=
  ⟨hG.matchingNumber_eq_vertexCoverNum, hG.exists_isMaxMatching_isVertexCover_card_eq⟩

/-- Dulmage–Mendelsohn properties for a maximum matching `M` in a bipartite graph. -/
theorem lem_dm {V : Type*} {G : SimpleGraph V} (hG : G.IsBipartite) {M : G.Subgraph}
    (hM : M.IsMaxMatching) (v : V) :
    ((M.IsOddVertex v ∨ M.IsUnreachableVertex v) → v ∈ M.verts) ∧
      (M.IsOddVertex v → ∀ w : V, M.Adj v w → M.IsEvenVertex w) ∧
      (M.IsUnreachableVertex v → ∀ w : V, M.Adj v w → M.IsUnreachableVertex w) ∧
      (∀ M' : G.Subgraph, M'.IsMaxMatching →
        (M.IsEvenVertex v ↔ M'.IsEvenVertex v) ∧
        (M.IsOddVertex v ↔ M'.IsOddVertex v) ∧
        (M.IsUnreachableVertex v ↔ M'.IsUnreachableVertex v)) :=
  ⟨hM.mem_verts_of_isOdd_or_isUnreachable,
   fun hv _ hvw ↦ hG.isEvenVertex_of_isOddVertex_adj hv hvw,
   fun hv _ hvw ↦ hG.isUnreachableVertex_of_adj hM.isMatching hv hvw,
   fun _ hM' ↦ ⟨hG.isEvenVertex_iff_of_isMaxMatching hM hM' v,
     hG.isOddVertex_iff_of_isMaxMatching hM hM' v,
     hG.isUnreachableVertex_iff_of_isMaxMatching hM hM' v⟩⟩

/-- Predicate stating that an edge-weight vector `w : BipartiteEdge G → ℝ` is integer-valued. -/
def IsIntegralEdgeWeight {U V : Type*} {G : SimpleGraph (U ⊕ V)}
    (w : BipartiteEdge G → ℝ) : Prop :=
  ∀ e : BipartiteEdge G, ∃ k : ℤ, w e = (k : ℝ)

@[simp, grind =] lemma isIntegralEdgeWeight_iff {U V : Type*} {G : SimpleGraph (U ⊕ V)}
    {w : BipartiteEdge G → ℝ} :
    IsIntegralEdgeWeight w ↔ ∀ e : BipartiteEdge G, ∃ k : ℤ, w e = (k : ℝ) := by
  rw [IsIntegralEdgeWeight]

/-- Predicate stating that a bipartite dual potential pair `(yU, yV)` is integer-valued. -/
def IsIntegralPotentials {U V : Type*} (yU : U → ℝ) (yV : V → ℝ) : Prop :=
  (∀ u : U, ∃ k : ℤ, yU u = (k : ℝ)) ∧ ∀ v : V, ∃ k : ℤ, yV v = (k : ℝ)

@[simp, grind =] lemma isIntegralPotentials_iff {U V : Type*} {yU : U → ℝ} {yV : V → ℝ} :
    IsIntegralPotentials yU yV ↔
      (∀ u : U, ∃ k : ℤ, yU u = (k : ℝ)) ∧ ∀ v : V, ∃ k : ℤ, yV v = (k : ℝ) := by
  rw [IsIntegralPotentials]

/-- Predicate stating that `(yU, yV)` takes values in `{0, 1}`. -/
def IsZeroOnePotentials {U V : Type*} (yU : U → ℝ) (yV : V → ℝ) : Prop :=
  (∀ u : U, yU u = 0 ∨ yU u = 1) ∧ ∀ v : V, yV v = 0 ∨ yV v = 1

@[simp, grind =] lemma isZeroOnePotentials_iff {U V : Type*} {yU : U → ℝ} {yV : V → ℝ} :
    IsZeroOnePotentials yU yV ↔
      (∀ u : U, yU u = 0 ∨ yU u = 1) ∧ ∀ v : V, yV v = 0 ∨ yV v = 1 := by
  rw [IsZeroOnePotentials]

/-- Predicate stating that `(yU, yV)` takes values in `{0, 1, 2}`. -/
def IsZeroOneTwoPotentials {U V : Type*} (yU : U → ℝ) (yV : V → ℝ) : Prop :=
  (∀ u : U, yU u = 0 ∨ yU u = 1 ∨ yU u = 2) ∧ ∀ v : V, yV v = 0 ∨ yV v = 1 ∨ yV v = 2

@[simp, grind =] lemma isZeroOneTwoPotentials_iff {U V : Type*} {yU : U → ℝ} {yV : V → ℝ} :
    IsZeroOneTwoPotentials yU yV ↔
      (∀ u : U, yU u = 0 ∨ yU u = 1 ∨ yU u = 2) ∧
        ∀ v : V, yV v = 0 ∨ yV v = 1 ∨ yV v = 2 := by
  rw [IsZeroOneTwoPotentials]

/-- A `w`-vertex cover of `(G, w)` is a feasible solution of the general dual LP. -/
def IsWVertexCover {U V : Type*} (G : SimpleGraph (U ⊕ V)) (w : BipartiteEdge G → ℝ)
    (yU : U → ℝ) (yV : V → ℝ) : Prop :=
  IsBipartiteMatchingLPDualFeasible G w yU yV

@[simp, grind =] lemma isWVertexCover_iff {U V : Type*} {G : SimpleGraph (U ⊕ V)}
    {w : BipartiteEdge G → ℝ} {yU : U → ℝ} {yV : V → ℝ} :
    IsWVertexCover G w yU yV ↔ IsBipartiteMatchingLPDualFeasible G w yU yV := by
  rw [IsWVertexCover]

/-- A `w`-vertex cover is minimum if it minimizes `∑ u, yU u + ∑ v, yV v`. -/
def IsMinWVertexCover {U V : Type*} [Fintype U] [Fintype V] (G : SimpleGraph (U ⊕ V))
    (w : BipartiteEdge G → ℝ) (yU : U → ℝ) (yV : V → ℝ) : Prop :=
  IsBipartiteMatchingLPDualOptimal G w yU yV

@[simp, grind =] lemma isMinWVertexCover_iff {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph (U ⊕ V)} {w : BipartiteEdge G → ℝ} {yU : U → ℝ} {yV : V → ℝ} :
    IsMinWVertexCover G w yU yV ↔ IsBipartiteMatchingLPDualOptimal G w yU yV := by
  rw [IsMinWVertexCover]

/-- Egerváry's integrality lemma: the bipartite matching LP has a `{0, 1}`
optimal solution, and if `w` is integral then its dual LP also has an integral optimal solution. -/
theorem lem_int_mm {U V : Type*} [Fintype U] [Fintype V] (G : SimpleGraph (U ⊕ V))
    (w : BipartiteEdge G → ℝ) :
    (∃ x : BipartiteEdge G → ℝ,
      IsBipartiteMatchingLPPrimalOptimal G w x ∧ ∀ e, x e = 0 ∨ x e = 1) ∧
    (IsIntegralEdgeWeight w →
      ∃ (yU : U → ℝ) (yV : V → ℝ),
        IsBipartiteMatchingLPDualOptimal G w yU yV ∧ IsIntegralPotentials yU yV) := by
  refine ⟨?_, fun hw ↦ ?_⟩
  · obtain ⟨M, _, hP⟩ := exists_isBipartiteMatchingLPPrimalOptimal_indicator G w
    exact ⟨matchingIndicator G M, hP, matchingIndicator_zero_or_one G M⟩
  · choose wZ hwZ using isIntegralEdgeWeight_iff.mp hw
    have hw_eq : w = fun e ↦ (wZ e : ℝ) := funext hwZ
    rw [hw_eq]
    obtain ⟨yU, yV, hD⟩ := exists_int_isBipartiteMatchingLPDualOptimal G wZ
    exact ⟨fun u ↦ (yU u : ℝ), fun v ↦ (yV v : ℝ), hD,
      isIntegralPotentials_iff.mpr ⟨fun u ↦ ⟨yU u, rfl⟩, fun v ↦ ⟨yV v, rfl⟩⟩⟩

/-- Total weight `w(M) = ∑_{e ∈ M} w(e)` of a subgraph `M` in `(G, w)`. -/
noncomputable def matchingEdgeWeight {U V : Type*} [Fintype U] [Fintype V]
    (G : SimpleGraph (U ⊕ V)) (w : BipartiteEdge G → ℝ) (M : G.Subgraph) : ℝ :=
  matchingWeight w (matchingIndicator G M)

lemma matchingEdgeWeight_def {U V : Type*} [Fintype U] [Fintype V] (G : SimpleGraph (U ⊕ V))
    (w : BipartiteEdge G → ℝ) (M : G.Subgraph) :
    matchingEdgeWeight G w M = matchingWeight w (matchingIndicator G M) := by
  rw [matchingEdgeWeight]

/-- `M` is a maximum-weight matching in `(G, w)`. -/
def IsMaxWeightMatching {U V : Type*} [Fintype U] [Fintype V] (G : SimpleGraph (U ⊕ V))
    (w : BipartiteEdge G → ℝ) (M : G.Subgraph) : Prop :=
  M.IsMatching ∧ ∀ N : G.Subgraph, N.IsMatching →
    matchingEdgeWeight G w N ≤ matchingEdgeWeight G w M

@[simp, grind =] lemma isMaxWeightMatching_iff {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph (U ⊕ V)} {w : BipartiteEdge G → ℝ} {M : G.Subgraph} :
    IsMaxWeightMatching G w M ↔
      M.IsMatching ∧ ∀ N : G.Subgraph, N.IsMatching →
        matchingEdgeWeight G w N ≤ matchingEdgeWeight G w M := by
  rw [IsMaxWeightMatching]

/-- `M` is a maximum-weight left-perfect (`A`-perfect) matching in `(G, w)`. -/
def IsMaxWeightAPerfectMatching {U V : Type*} [Fintype U] [Fintype V] (G : SimpleGraph (U ⊕ V))
    (w : BipartiteEdge G → ℝ) (M : G.Subgraph) : Prop :=
  IsLeftPerfectMatching G M ∧ ∀ N : G.Subgraph, IsLeftPerfectMatching G N →
    matchingEdgeWeight G w N ≤ matchingEdgeWeight G w M

@[simp, grind =] lemma isMaxWeightAPerfectMatching_iff {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph (U ⊕ V)} {w : BipartiteEdge G → ℝ} {M : G.Subgraph} :
    IsMaxWeightAPerfectMatching G w M ↔
      IsLeftPerfectMatching G M ∧ ∀ N : G.Subgraph, IsLeftPerfectMatching G N →
        matchingEdgeWeight G w N ≤ matchingEdgeWeight G w M := by
  rw [IsMaxWeightAPerfectMatching]

/-- A matching `M` is maximum-weight iff `χ_M` is primal optimal for the bipartite matching LP. -/
theorem isMaxWeightMatching_iff_primalOptimal {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph (U ⊕ V)} {w : BipartiteEdge G → ℝ} {M : G.Subgraph} :
    IsMaxWeightMatching G w M ↔
      M.IsMatching ∧ IsBipartiteMatchingLPPrimalOptimal G w (matchingIndicator G M) := by
  rw [isMaxWeightMatching_iff]
  simp only [matchingEdgeWeight_def]
  refine ⟨fun ⟨hM, hmax⟩ ↦ ⟨hM, isBipartiteMatchingLPPrimalOptimal_iff.mpr
    ⟨isBipartiteMatchingLPFeasible_matchingIndicator hM, fun x' hx' ↦ ?_⟩⟩,
    fun ⟨hM, hP⟩ ↦ ⟨hM, fun N hN ↦
      hP.weight_le (isBipartiteMatchingLPFeasible_matchingIndicator hN)⟩⟩
  obtain ⟨M₀, hM₀, hP₀⟩ := exists_isBipartiteMatchingLPPrimalOptimal_indicator G w
  exact (hP₀.weight_le hx').trans (hmax M₀ hM₀)

/-- On a bipartite graph `G`, a left-perfect matching `M` is maximum-weight among left-perfect
matchings iff `χ_M` is primal optimal for the left-perfect bipartite matching LP. -/
theorem isMaxWeightAPerfectMatching_iff_primalOptimal {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph (U ⊕ V)}
    (hG : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    {w : BipartiteEdge G → ℝ} {M : G.Subgraph} :
    IsMaxWeightAPerfectMatching G w M ↔
      IsLeftPerfectMatching G M ∧
        IsLeftPerfectMatchingLPPrimalOptimal G w (matchingIndicator G M) := by
  rw [isMaxWeightAPerfectMatching_iff]
  simp only [matchingEdgeWeight_def]
  refine ⟨fun ⟨hM, hmax⟩ ↦ ?_, fun ⟨hM, hP⟩ ↦ ⟨hM, fun N hN ↦
    hP.weight_le (isLeftPerfectMatchingLPFeasible_matchingIndicator hG hN)⟩⟩
  have hfeas := isLeftPerfectMatchingLPFeasible_matchingIndicator hG hM
  refine ⟨hM, isLeftPerfectMatchingLPPrimalOptimal_iff.mpr ⟨hfeas, fun x' hx' ↦ ?_⟩⟩
  obtain ⟨M₀, hM₀, hP₀⟩ := exists_isLeftPerfectMatchingLPPrimalOptimal_indicator G w ⟨_, hfeas⟩
  exact (hP₀.weight_le hx').trans (hmax M₀ hM₀)

/-- Incident sum of `matchingIndicator G M` at a left vertex `u` is `1` if matched and `0` if
unmatched. -/
theorem leftIncidentSum_matchingIndicator {U V : Type*} [Fintype V] {G : SimpleGraph (U ⊕ V)}
    (hG : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    {M : G.Subgraph} (hM : M.IsMatching) (u : U) :
    (Sum.inl u ∈ M.verts → leftIncidentSum G (matchingIndicator G M) u = 1) ∧
    (Sum.inl u ∉ M.verts → leftIncidentSum G (matchingIndicator G M) u = 0) := by
  classical
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · obtain ⟨w', hw', huniq⟩ := hM hu
    rcases hG.mem_of_adj (M.adj_sub hw') with ⟨_, ⟨v, rfl⟩⟩ | ⟨⟨v, hv⟩, _⟩
    · rw [leftIncidentSum_def, Finset.sum_eq_single v]
      · simp [M.adj_sub hw', hw']
      · intro v' _ hne; split_ifs with h
        · exact matchingIndicator_eq_zero_iff.mpr fun hm ↦ hne (Sum.inr.inj (huniq _ hm))
        · rfl
      · simp
    · cases hv
  · rw [leftIncidentSum_def]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs with h
    · exact matchingIndicator_eq_zero_iff.mpr fun hm ↦ hu (M.edge_vert hm)
    · rfl

/-- Incident sum of `matchingIndicator G M` at a right vertex `v` is `1` if matched and `0` if
unmatched. -/
theorem rightIncidentSum_matchingIndicator {U V : Type*} [Fintype U] {G : SimpleGraph (U ⊕ V)}
    (hG : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    {M : G.Subgraph} (hM : M.IsMatching) (v : V) :
    (Sum.inr v ∈ M.verts → rightIncidentSum G (matchingIndicator G M) v = 1) ∧
    (Sum.inr v ∉ M.verts → rightIncidentSum G (matchingIndicator G M) v = 0) := by
  classical
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨w', hw', huniq⟩ := hM hv
    rcases hG.mem_of_adj (M.adj_sub hw') with ⟨⟨u, hu⟩, _⟩ | ⟨_, ⟨u, rfl⟩⟩
    · cases hu
    · rw [rightIncidentSum_def, Finset.sum_eq_single u]
      · simp [(M.adj_sub hw').symm, hw'.symm]
      · intro u' _ hne; split_ifs with h
        · exact matchingIndicator_eq_zero_iff.mpr fun hm ↦ hne (Sum.inl.inj (huniq _ hm.symm))
        · rfl
      · simp
  · rw [rightIncidentSum_def]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    split_ifs with h
    · exact matchingIndicator_eq_zero_iff.mpr fun hm ↦ hv (M.edge_vert hm.symm)
    · rfl

/-- Sum of `matchingIndicator G M` over all bipartite edges equals `M.edgeSet.ncard`. -/
theorem sum_matchingIndicator_eq_ncard_edgeSet {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph (U ⊕ V)}
    (hG : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (M : G.Subgraph) :
    matchingEdgeWeight G (fun _ ↦ 1) M = (M.edgeSet.ncard : ℝ) := by
  classical
  let _ := Fintype.ofFinite (BipartiteEdge G)
  rw [matchingEdgeWeight_def, matchingWeight_eq_sum]
  simp only [one_mul]
  let S : Finset (BipartiteEdge G) := Finset.univ.filter fun e ↦ M.Adj (.inl e.1.1) (.inr e.1.2)
  have hsum : (∑ e : BipartiteEdge G, matchingIndicator G M e) = (S.card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun e : BipartiteEdge G ↦ M.Adj (.inl e.1.1) (.inr e.1.2))]
    have h1 : ∑ e ∈ S, matchingIndicator G M e = (S.card : ℝ) := by
      rw [Finset.sum_congr rfl fun e he ↦ matchingIndicator_eq_one_iff.mpr
        (Finset.mem_filter.mp he).2]
      simp [S]
    have h0 : ∑ e ∈ Finset.univ.filter (fun e : BipartiteEdge G ↦
        ¬ M.Adj (.inl e.1.1) (.inr e.1.2)), matchingIndicator G M e = 0 :=
      Finset.sum_eq_zero fun e he ↦
        matchingIndicator_eq_zero_iff.mpr (Finset.mem_filter.mp he).2
    rw [h1, h0, add_zero]
  rw [hsum]
  let f : S → M.edgeSet := fun ⟨e, he⟩ ↦ ⟨s(.inl e.1.1, .inr e.1.2), (Finset.mem_filter.mp he).2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun ⟨e₁, _⟩ ⟨e₂, _⟩ hfeq ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · have hsym := congrArg Subtype.val hfeq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Subtype.ext (Subtype.ext (Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)))
      · cases h1
    · induction e using Sym2.ind with | _ a b =>
      rcases hG.mem_of_adj (M.adj_sub he) with ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ | ⟨⟨v, rfl⟩, ⟨u, rfl⟩⟩
      · exact ⟨⟨⟨(u, v), M.adj_sub he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩, rfl⟩
      · exact ⟨⟨⟨(u, v), (M.adj_sub he).symm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm⟩⟩, Subtype.ext Sym2.eq_swap⟩
  have hcard : S.card = M.edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Fintype.card_coe]
    exact (Fintype.card_of_bijective hf).trans Nat.card_eq_fintype_card.symm
  exact_mod_cast hcard

/-- If `w e = c` on every edge of `M`, then `matchingEdgeWeight G w M = c * M.edgeSet.ncard`. -/
theorem matchingEdgeWeight_eq_const_mul_ncard {U V : Type*} [Fintype U] [Fintype V]
    {G : SimpleGraph (U ⊕ V)}
    (hG : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (M : G.Subgraph) {w : BipartiteEdge G → ℝ} {c : ℝ}
    (hc : ∀ e : BipartiteEdge G, M.Adj (.inl e.1.1) (.inr e.1.2) → w e = c) :
    matchingEdgeWeight G w M = c * (M.edgeSet.ncard : ℝ) := by
  classical
  let _ := Fintype.ofFinite (BipartiteEdge G)
  have hcongr : matchingEdgeWeight G w M = matchingEdgeWeight G (fun _ ↦ c) M := by
    rw [matchingEdgeWeight_def, matchingEdgeWeight_def, matchingWeight_eq_sum,
      matchingWeight_eq_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hm : M.Adj (.inl e.1.1) (.inr e.1.2)
    · rw [hc e hm]
    · rw [matchingIndicator_eq_zero_iff.mpr hm, mul_zero, mul_zero]
  have hmul : matchingEdgeWeight G (fun _ ↦ c) M = c * matchingEdgeWeight G (fun _ ↦ 1) M := by
    rw [matchingEdgeWeight_def, matchingEdgeWeight_def, matchingWeight_eq_sum,
      matchingWeight_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcongr, hmul, sum_matchingIndicator_eq_ncard_edgeSet hG M]

/-- For a left-perfect matching `M` on a bipartite graph `G : SimpleGraph (U ⊕ V)`,
`M.edgeSet.ncard = Fintype.card U`. -/
theorem ncard_edgeSet_of_isLeftPerfectMatching {U V : Type*} [Fintype U] [Finite V]
    {G : SimpleGraph (U ⊕ V)}
    (hG : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    {M : G.Subgraph} (hM : IsLeftPerfectMatching G M) :
    M.edgeSet.ncard = Fintype.card U := by
  classical
  let _ := Fintype.ofFinite V
  have hx := isLeftPerfectMatchingLPFeasible_matchingIndicator hG hM
  have h1 : (Fintype.card U : ℝ) = ∑ u : U, leftIncidentSum G (matchingIndicator G M) u := by
    rw [Finset.sum_congr rfl fun u _ ↦ hx.sum_left_eq u]; simp
  have h2 : ∑ u : U, leftIncidentSum G (matchingIndicator G M) u =
      matchingEdgeWeight G (fun _ ↦ 1) M := by
    rw [matchingEdgeWeight_def, matchingWeight_def]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [leftIncidentSum_def]
      exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
  rw [h2, sum_matchingIndicator_eq_ncard_edgeSet hG M] at h1
  exact_mod_cast h1.symm

/-- A closed walk `c : H.Walk v v` is an **alternating cycle** with respect to `M` if `c` is a
simple cycle whose consecutive edges (including across the basepoint `v`) alternate between `M`
and `E(H) \ M`. -/
def IsAlternatingCycle {V : Type*} {H : SimpleGraph V} (M : H.Subgraph) {v : V}
    (c : H.Walk v v) : Prop :=
  c.IsCycle ∧ M.IsAlternatingWalk c ∧
    (M.Adj (c.getVert (c.length - 1)) v ↔ ¬ M.Adj v (c.getVert 1))

@[simp, grind =] lemma isAlternatingCycle_iff {V : Type*} {H : SimpleGraph V} {M : H.Subgraph}
    {v : V} {c : H.Walk v v} :
    IsAlternatingCycle M c ↔ c.IsCycle ∧ M.IsAlternatingWalk c ∧
      (M.Adj (c.getVert (c.length - 1)) v ↔ ¬ M.Adj v (c.getVert 1)) := by
  rw [IsAlternatingCycle]

end Basics

/-! ### 2. Section 2.2: The House Allocation (HA) Problem -/

/-- An instance of the House Allocation (HA) problem on applicant set `A` and house set `H`
(after last-resort augmentation `l : A → H`). -/
@[ext]
structure HouseAllocation (A H : Type*) where
  /-- Underlying bipartite acceptability graph `G = (A, H; E)` including last resorts. -/
  G : SimpleGraph (A ⊕ H)
  /-- Every edge of `G` joins an applicant in `A` and a house in `H`. -/
  isBipartite : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)
  /-- Last-resort dummy house `l(a)` attached to each applicant `a ∈ A`. -/
  lastResort : A → H
  /-- Each last resort `l(a)` is adjacent exclusively to `a`. -/
  adj_lastResort_iff : ∀ a' a : A, G.Adj (.inl a') (.inr (lastResort a)) ↔ a' = a
  /-- Every applicant has at least one non-last-resort neighbor in `G`. -/
  exists_nonLastResort_adj : ∀ a : A, ∃ h : H, h ≠ lastResort a ∧ G.Adj (.inl a) (.inr h)
  /-- No house is isolated in `G`. -/
  exists_applicant_adj : ∀ h : H, ∃ a : A, G.Adj (.inl a) (.inr h)
  /-- Strict preference `h₁ ≻_a h₂` of applicant `a` over adjacent houses. -/
  prefers : A → H → H → Prop
  /-- Irreflexivity of `≻_a` on `Γ(a)`. -/
  prefers_irrefl : ∀ (a : A) {h : H}, G.Adj (.inl a) (.inr h) → ¬ prefers a h h
  /-- Transitivity of `≻_a` on `Γ(a)`. -/
  prefers_trans : ∀ (a : A) {h₁ h₂ h₃ : H},
    G.Adj (.inl a) (.inr h₁) → G.Adj (.inl a) (.inr h₂) → G.Adj (.inl a) (.inr h₃) →
    prefers a h₁ h₂ → prefers a h₂ h₃ → prefers a h₁ h₃
  /-- Totality of `≻_a` on distinct houses in `Γ(a)`. -/
  prefers_total : ∀ (a : A) {h₁ h₂ : H},
    G.Adj (.inl a) (.inr h₁) → G.Adj (.inl a) (.inr h₂) → h₁ ≠ h₂ →
    prefers a h₁ h₂ ∨ prefers a h₂ h₁
  /-- `l(a)` is strictly least preferred by `a` among all houses in `Γ(a)`. -/
  prefers_lastResort : ∀ (a : A) {h : H},
    G.Adj (.inl a) (.inr h) → h ≠ lastResort a → prefers a h (lastResort a)

namespace HouseAllocation

section General
variable {A H : Type*} (I : HouseAllocation A H)

lemma adj_lastResort (a : A) : I.G.Adj (.inl a) (.inr (I.lastResort a)) :=
  (I.adj_lastResort_iff a a).mpr rfl

lemma lastResort_injective : Function.Injective I.lastResort := fun a₁ a₂ h ↦
  (I.adj_lastResort_iff a₁ a₂).mp (h ▸ I.adj_lastResort a₁)

lemma prefers_asymm {a : A} {h₁ h₂ : H} (hadj₁ : I.G.Adj (.inl a) (.inr h₁))
    (hadj₂ : I.G.Adj (.inl a) (.inr h₂)) (hp : I.prefers a h₁ h₂) : ¬ I.prefers a h₂ h₁ :=
  fun hp' ↦ I.prefers_irrefl a hadj₁ (I.prefers_trans a hadj₁ hadj₂ hadj₁ hp hp')

/-- Every HA instance admits an `A`-perfect matching (matching each `a` to `l(a)`). -/
theorem exists_isLeftPerfectMatching : ∃ M : I.G.Subgraph, IsLeftPerfectMatching I.G M := by
  let rel : A ⊕ H → A ⊕ H → Prop
    | .inl a, .inr h | .inr h, .inl a => h = I.lastResort a
    | _, _ => False
  let M : I.G.Subgraph :=
    { verts := Set.range Sum.inl ∪ Set.range (Sum.inr ∘ I.lastResort)
      Adj := rel
      adj_sub := by
        rintro (a | h) (a' | h') hr
        · cases hr
        · exact hr ▸ I.adj_lastResort a
        · exact (hr ▸ I.adj_lastResort a').symm
        · cases hr
      edge_vert := by
        rintro (a | h) (a' | h') hr
        · cases hr
        · exact Or.inl ⟨a, rfl⟩
        · exact Or.inr ⟨a', congrArg Sum.inr hr.symm⟩
        · cases hr
      symm.symm := by rintro (a | h) (a' | h') hr <;> exact hr }
  refine ⟨M, isLeftPerfectMatching_iff.mpr ⟨?_, fun a ↦ Or.inl ⟨a, rfl⟩⟩⟩
  rintro (a | h) hv
  · refine ⟨.inr (I.lastResort a), rfl, ?_⟩
    rintro (a' | h') hr <;> [cases hr; exact congrArg Sum.inr hr]
  · rcases hv with ⟨a, ha⟩ | ⟨a, ha⟩
    · cases ha
    · cases Sum.inr.inj ha
      refine ⟨.inl a, rfl, ?_⟩
      rintro (a' | h') hr <;> [exact congrArg Sum.inl (I.lastResort_injective hr).symm; cases hr]

private lemma exists_matched_house {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (a : A) : ∃ h : H, M.Adj (.inl a) (.inr h) := by
  obtain ⟨w, hw, _⟩ := hM.isMatching (hM.inl_mem_verts a)
  rcases I.isBipartite.mem_of_adj (M.adj_sub hw) with ⟨_, ⟨h, rfl⟩⟩ | ⟨⟨h, hh⟩, _⟩
  · exact ⟨h, hw⟩
  · cases hh

/-- The house `M(a)` matched to applicant `a` under an `A`-perfect matching `M`. -/
noncomputable def matchedHouse {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M) (a : A) : H :=
  (I.exists_matched_house hM a).choose

lemma m_adj_matchedHouse {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M) (a : A) :
    M.Adj (.inl a) (.inr (I.matchedHouse hM a)) :=
  (I.exists_matched_house hM a).choose_spec

lemma g_adj_matchedHouse {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M) (a : A) :
    I.G.Adj (.inl a) (.inr (I.matchedHouse hM a)) :=
  M.adj_sub (I.m_adj_matchedHouse hM a)

@[simp] lemma matchedHouse_eq_iff {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    {a : A} {h : H} : I.matchedHouse hM a = h ↔ M.Adj (.inl a) (.inr h) := by
  refine ⟨fun heq ↦ heq ▸ I.m_adj_matchedHouse hM a, fun hadj ↦ ?_⟩
  exact Sum.inr.inj (hM.isMatching.eq_of_adj_left (I.m_adj_matchedHouse hM a) hadj)

/-- Integer edge-weight vector `w_M ∈ {0, 1, 2}^E` for HA (`\eqref{EQweightHA}`). -/
noncomputable def weightZ {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (e : BipartiteEdge I.G) : ℤ := by
  classical
  exact if I.prefers e.1.1 e.1.2 (I.matchedHouse hM e.1.1) then 2
    else if e.1.2 = I.matchedHouse hM e.1.1 then 1 else 0

/-- Real edge-weight vector `w_M : BipartiteEdge I.G → ℝ` for HA (`\eqref{EQweightHA}`). -/
noncomputable def weight {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (e : BipartiteEdge I.G) : ℝ :=
  (I.weightZ hM e : ℝ)

lemma weight_eq_coe_weightZ {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (e : BipartiteEdge I.G) : I.weight hM e = (I.weightZ hM e : ℝ) := by rw [weight]

lemma weightZ_eq_two_iff {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (e : BipartiteEdge I.G) :
    I.weightZ hM e = 2 ↔ I.prefers e.1.1 e.1.2 (I.matchedHouse hM e.1.1) := by
  rw [weightZ]; split_ifs with h1 <;> simp [h1]

lemma weightZ_eq_one_iff {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (e : BipartiteEdge I.G) :
    I.weightZ hM e = 1 ↔ e.1.2 = I.matchedHouse hM e.1.1 := by
  rw [weightZ]
  split_ifs with h1 h2
  · refine ⟨fun h ↦ by omega, fun heq ↦ ?_⟩
    exact absurd (heq ▸ h1) (I.prefers_irrefl e.1.1 (I.g_adj_matchedHouse hM e.1.1))
  · simp [h2]
  · simp [h2]

lemma weightZ_eq_zero_iff {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (e : BipartiteEdge I.G) :
    I.weightZ hM e = 0 ↔ I.prefers e.1.1 (I.matchedHouse hM e.1.1) e.1.2 := by
  rw [weightZ]
  have hm_adj := I.g_adj_matchedHouse hM e.1.1
  split_ifs with h1 h2
  · exact ⟨fun h ↦ by omega, fun hp ↦ absurd hp (I.prefers_asymm e.2 hm_adj h1)⟩
  · exact ⟨fun h ↦ by omega, fun hp ↦ absurd (h2 ▸ hp) (I.prefers_irrefl e.1.1 hm_adj)⟩
  · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    exact (I.prefers_total e.1.1 e.2 hm_adj h2).resolve_left h1

lemma weight_eq_two_iff {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (e : BipartiteEdge I.G) :
    I.weight hM e = 2 ↔ I.prefers e.1.1 e.1.2 (I.matchedHouse hM e.1.1) := by
  rw [weight_eq_coe_weightZ, ← I.weightZ_eq_two_iff hM e]; norm_cast

lemma weight_eq_one_iff {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (e : BipartiteEdge I.G) :
    I.weight hM e = 1 ↔ e.1.2 = I.matchedHouse hM e.1.1 := by
  rw [weight_eq_coe_weightZ, ← I.weightZ_eq_one_iff hM e]; norm_cast

lemma weight_eq_zero_iff {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (e : BipartiteEdge I.G) :
    I.weight hM e = 0 ↔ I.prefers e.1.1 (I.matchedHouse hM e.1.1) e.1.2 := by
  rw [weight_eq_coe_weightZ, ← I.weightZ_eq_zero_iff hM e]; norm_cast

lemma weight_cases {M : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (e : BipartiteEdge I.G) :
    I.weight hM e = 0 ∨ I.weight hM e = 1 ∨ I.weight hM e = 2 := by
  rw [weight_eq_coe_weightZ, weightZ]
  split_ifs <;> norm_num

private lemma exists_max_in_finset (a : A) {S : Finset H} (hS : S.Nonempty)
    (hadj : ∀ h ∈ S, I.G.Adj (.inl a) (.inr h)) :
    ∃ h₀ ∈ S, ∀ h ∈ S, h ≠ h₀ → I.prefers a h₀ h := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hS
  | @insert h₁ T hnot ih =>
    rcases T.eq_empty_or_nonempty with rfl | hT
    · exact ⟨h₁, Finset.mem_singleton_self h₁, fun h hh hne ↦
        absurd (Finset.mem_singleton.mp hh) hne⟩
    · obtain ⟨h₀, hh₀T, hmax⟩ := ih hT (fun h hh ↦ hadj h (Finset.mem_insert_of_mem hh))
      have hh₁_adj := hadj h₁ (Finset.mem_insert_self h₁ T)
      have hh₀_adj := hadj h₀ (Finset.mem_insert_of_mem hh₀T)
      have hne₁₀ : h₁ ≠ h₀ := fun heq ↦ hnot (heq ▸ hh₀T)
      rcases I.prefers_total a hh₁_adj hh₀_adj hne₁₀ with h10 | h01
      · refine ⟨h₁, Finset.mem_insert_self h₁ T, fun h hh hne ↦ ?_⟩
        rcases Finset.mem_insert.mp hh with rfl | hhT
        · exact absurd rfl hne
        · by_cases hh₀ : h = h₀
          · exact hh₀ ▸ h10
          · exact I.prefers_trans a hh₁_adj hh₀_adj (hadj h (Finset.mem_insert_of_mem hhT))
              h10 (hmax h hhT hh₀)
      · refine ⟨h₀, Finset.mem_insert_of_mem hh₀T, fun h hh hne ↦ ?_⟩
        rcases Finset.mem_insert.mp hh with rfl | hhT
        · exact h01
        · exact hmax h hhT hne

end General

section FirstSecondHouses
variable {A H : Type*} [Finite H] (I : HouseAllocation A H)

private lemma exists_firstHouse (a : A) :
    ∃ h₀ : H, I.G.Adj (.inl a) (.inr h₀) ∧
      ∀ h : H, I.G.Adj (.inl a) (.inr h) → h ≠ h₀ → I.prefers a h₀ h := by
  classical
  let _ := Fintype.ofFinite H
  let S := Finset.univ.filter fun h : H ↦ I.G.Adj (.inl a) (.inr h)
  have hS : S.Nonempty := ⟨I.lastResort a, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, I.adj_lastResort a⟩⟩
  obtain ⟨h₀, hh₀, hmax⟩ := I.exists_max_in_finset a hS fun _ hh ↦ (Finset.mem_filter.mp hh).2
  exact ⟨h₀, (Finset.mem_filter.mp hh₀).2, fun h hadj hne ↦
    hmax h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩) hne⟩

/-- Most preferred house `f(a) ∈ Γ(a)` of applicant `a`. -/
noncomputable def firstHouse (a : A) : H := (I.exists_firstHouse a).choose

lemma g_adj_firstHouse (a : A) : I.G.Adj (.inl a) (.inr (I.firstHouse a)) :=
  (I.exists_firstHouse a).choose_spec.1

lemma prefers_firstHouse_of_ne (a : A) {h : H} (hadj : I.G.Adj (.inl a) (.inr h))
    (hne : h ≠ I.firstHouse a) : I.prefers a (I.firstHouse a) h :=
  (I.exists_firstHouse a).choose_spec.2 h hadj hne

lemma firstHouse_eq_iff {a : A} {h : H} :
    I.firstHouse a = h ↔ I.G.Adj (.inl a) (.inr h) ∧
      ∀ h' : H, I.G.Adj (.inl a) (.inr h') → h' ≠ h → I.prefers a h h' := by
  refine ⟨fun heq ↦ heq ▸ (I.exists_firstHouse a).choose_spec, fun ⟨hadj, hmax⟩ ↦ ?_⟩
  by_contra hne
  exact I.prefers_asymm (I.g_adj_firstHouse a) hadj
    (I.prefers_firstHouse_of_ne a hadj (Ne.symm hne))
    (hmax (I.firstHouse a) (I.g_adj_firstHouse a) hne)

lemma firstHouse_ne_lastResort (a a' : A) : I.firstHouse a ≠ I.lastResort a' := by
  intro heq
  have ha' : a = a' := (I.adj_lastResort_iff a a').mp (heq ▸ I.g_adj_firstHouse a)
  subst ha'
  obtain ⟨h, hne, hhadj⟩ := I.exists_nonLastResort_adj a
  exact I.prefers_asymm hhadj (I.adj_lastResort a) (I.prefers_lastResort a hhadj hne)
    (heq ▸ I.prefers_firstHouse_of_ne a hhadj (heq.symm ▸ hne))

/-- Set `H_f = {f(a) | a ∈ A}` of all first-choice houses. -/
noncomputable def firstHouseSet : Set H := Set.range I.firstHouse

@[simp, grind =] lemma mem_firstHouseSet_iff {h : H} :
    h ∈ I.firstHouseSet ↔ ∃ a : A, I.firstHouse a = h := by rw [firstHouseSet]; rfl

lemma lastResort_notMem_firstHouseSet (a : A) : I.lastResort a ∉ I.firstHouseSet :=
  fun ⟨a', ha'⟩ ↦ I.firstHouse_ne_lastResort a' a ha'

private lemma exists_secondHouse (a : A) :
    ∃ h₀ : H, I.G.Adj (.inl a) (.inr h₀) ∧ h₀ ∉ I.firstHouseSet ∧
      ∀ h : H, I.G.Adj (.inl a) (.inr h) → h ∉ I.firstHouseSet → h ≠ h₀ →
        I.prefers a h₀ h := by
  classical
  let _ := Fintype.ofFinite H
  let S := Finset.univ.filter fun h : H ↦ I.G.Adj (.inl a) (.inr h) ∧ h ∉ I.firstHouseSet
  have hS : S.Nonempty := ⟨I.lastResort a, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, I.adj_lastResort a, I.lastResort_notMem_firstHouseSet a⟩⟩
  obtain ⟨h₀, hh₀, hmax⟩ := I.exists_max_in_finset a hS fun _ hh ↦ (Finset.mem_filter.mp hh).2.1
  have hm := (Finset.mem_filter.mp hh₀).2
  exact ⟨h₀, hm.1, hm.2, fun h hadj hnf hne ↦
    hmax h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hnf⟩) hne⟩

/-- Most preferred non-first-choice house `s(a) ∈ Γ(a) \ H_f` of applicant `a`. -/
noncomputable def secondHouse (a : A) : H := (I.exists_secondHouse a).choose

lemma g_adj_secondHouse (a : A) : I.G.Adj (.inl a) (.inr (I.secondHouse a)) :=
  (I.exists_secondHouse a).choose_spec.1

lemma secondHouse_notMem_firstHouseSet (a : A) : I.secondHouse a ∉ I.firstHouseSet :=
  (I.exists_secondHouse a).choose_spec.2.1

lemma secondHouse_ne_firstHouse (a a' : A) : I.secondHouse a ≠ I.firstHouse a' :=
  fun heq ↦ I.secondHouse_notMem_firstHouseSet a (I.mem_firstHouseSet_iff.mpr ⟨a', heq.symm⟩)

lemma prefers_secondHouse_of_ne (a : A) {h : H} (hadj : I.G.Adj (.inl a) (.inr h))
    (hnf : h ∉ I.firstHouseSet) (hne : h ≠ I.secondHouse a) :
    I.prefers a (I.secondHouse a) h :=
  (I.exists_secondHouse a).choose_spec.2.2 h hadj hnf hne

lemma secondHouse_eq_iff {a : A} {h : H} :
    I.secondHouse a = h ↔ I.G.Adj (.inl a) (.inr h) ∧ h ∉ I.firstHouseSet ∧
      ∀ h' : H, I.G.Adj (.inl a) (.inr h') → h' ∉ I.firstHouseSet → h' ≠ h →
        I.prefers a h h' := by
  refine ⟨fun heq ↦ heq ▸ (I.exists_secondHouse a).choose_spec, fun ⟨hadj, hnf, hmax⟩ ↦ ?_⟩
  by_contra hne
  exact I.prefers_asymm (I.g_adj_secondHouse a) hadj
    (I.prefers_secondHouse_of_ne a hadj hnf (Ne.symm hne))
    (hmax (I.secondHouse a) (I.g_adj_secondHouse a) (I.secondHouse_notMem_firstHouseSet a) hne)

/-- Graph-structural characterization of popular matchings in HA. -/
def GraphChar (M : I.G.Subgraph) : Prop :=
  M.IsMatching ∧ (∀ h ∈ I.firstHouseSet, Sum.inr h ∈ M.verts) ∧
    ∀ a : A, M.Adj (.inl a) (.inr (I.firstHouse a)) ∨ M.Adj (.inl a) (.inr (I.secondHouse a))

@[simp, grind =] lemma graphChar_iff {M : I.G.Subgraph} :
    I.GraphChar M ↔ M.IsMatching ∧ (∀ h ∈ I.firstHouseSet, Sum.inr h ∈ M.verts) ∧
      ∀ a : A, M.Adj (.inl a) (.inr (I.firstHouse a)) ∨
        M.Adj (.inl a) (.inr (I.secondHouse a)) := by
  rw [GraphChar]

lemma GraphChar.isLeftPerfectMatching {M : I.G.Subgraph} (hG : I.GraphChar M) :
    IsLeftPerfectMatching I.G M := by
  rw [graphChar_iff] at hG
  exact isLeftPerfectMatching_iff.mpr
    ⟨hG.1, fun a ↦ (hG.2.2 a).elim M.edge_vert M.edge_vert⟩

end FirstSecondHouses

section PopularAndOpt
variable {A H : Type*} (I : HouseAllocation A H)

/-- Majority margin `Δ(M, N)` between two `A`-perfect matchings in the HA problem. -/
noncomputable def voteDiff [Fintype A] {M N : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (hN : IsLeftPerfectMatching I.G N) : ℤ :=
  let _ := Classical.propDecidable
  ((Finset.univ.filter fun a : A ↦
      I.prefers a (I.matchedHouse hM a) (I.matchedHouse hN a)).card : ℤ) -
    ((Finset.univ.filter fun a : A ↦
      I.prefers a (I.matchedHouse hN a) (I.matchedHouse hM a)).card : ℤ)

lemma voteDiff_eq [Fintype A] {M N : I.G.Subgraph} (hM : IsLeftPerfectMatching I.G M)
    (hN : IsLeftPerfectMatching I.G N)
    [DecidablePred fun a : A ↦ I.prefers a (I.matchedHouse hM a) (I.matchedHouse hN a)]
    [DecidablePred fun a : A ↦ I.prefers a (I.matchedHouse hN a) (I.matchedHouse hM a)] :
    I.voteDiff hM hN =
      ((Finset.univ.filter fun a : A ↦
          I.prefers a (I.matchedHouse hM a) (I.matchedHouse hN a)).card : ℤ) -
        ((Finset.univ.filter fun a : A ↦
          I.prefers a (I.matchedHouse hN a) (I.matchedHouse hM a)).card : ℤ) := by
  dsimp [voteDiff]; congr

/-- Popularity of an `A`-perfect matching `M` in the HA problem (`Δ(M, N) - Δ(N, M) ≥ 0`). -/
def IsPopular [Fintype A] (M : I.G.Subgraph) : Prop :=
  ∃ hM : IsLeftPerfectMatching I.G M,
    ∀ (N : I.G.Subgraph) (hN : IsLeftPerfectMatching I.G N),
      0 ≤ I.voteDiff hM hN - I.voteDiff hN hM

@[simp, grind =] lemma isPopular_iff [Fintype A] {M : I.G.Subgraph} :
    I.IsPopular M ↔ ∃ hM : IsLeftPerfectMatching I.G M,
      ∀ (N : I.G.Subgraph) (hN : IsLeftPerfectMatching I.G N),
        0 ≤ I.voteDiff hM hN - I.voteDiff hN hM := by
  rw [IsPopular]

/-- Optimization-based characterization of popular matchings in HA. -/
def OptChar [Fintype A] [Fintype H] (M : I.G.Subgraph) : Prop :=
  ∃ hM : IsLeftPerfectMatching I.G M, IsMaxWeightAPerfectMatching I.G (I.weight hM) M

@[simp, grind =] lemma optChar_iff [Fintype A] [Fintype H] {M : I.G.Subgraph} :
    I.OptChar M ↔ ∃ hM : IsLeftPerfectMatching I.G M,
      IsMaxWeightAPerfectMatching I.G (I.weight hM) M := by
  rw [OptChar]

end PopularAndOpt
end HouseAllocation

end Papers.arxiv_2508_00349
