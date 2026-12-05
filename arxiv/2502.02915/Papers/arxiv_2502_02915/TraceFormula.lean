module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Luo, "On a trace formula for counting
   Eulerian cycles", arXiv:2502.02915, https://arxiv.org/abs/2502.02915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02915.BestSerreBridge
public import Papers.arxiv_2502_02915.TwistedMatrices

/-!
# Character Orthogonality and Homological Trace Formulas for Circuit and Eulerian Cycle Counts

Proves the character orthogonality relation on edge-subset 1-chain submodules (`L:orth`), the
general homological circuit and closed-walk trace formulas (`T:counting0` and `T:counting`), the
orientation-independent main trace formula for undirected Eulerian cycles (`T:main`), the
non-Eulerian failure analysis (`R:nonEulerian`), and the directed Eulerian cycle trace formula for
`t ≥ 3` (`T:directed_eulerian`).

## Main declarations

* `twistedVertexAdjMatrix_indep`, `twistedEdgeAdjMatrix_indep`, `twistedVertexAdjZModTwo`,
  `twistedEdgeAdjZModTwo`: orientation independence of twisted vertex and edge adjacency matrices,
  and canonical orientation-free matrices at `t = 2`.
* `coTreeEdges`, `orientationCoTreeEquiv`, `card_coTreeEdges_eq_genus`,
  `submodChain_coTree_zmodTwo_eq`, `card_edgeSubmodChain_coTree`: undirected co-tree edge set
  `E^c(T)` and its `ZMod 2` submodule `M_2(E^c(T))`.
* `sigmaZModTwo`, `sigmaZModTwo_coTree`, `sigmaO`, `sigmaO_coTree`: coordinate-sum weights `σ(γ)`.
* `orthogonality_submodChain`, `orthogonality_closedWalk`: character orthogonality (`L:orth`).
* `circuitCount_eq_trace_sum`, `closedWalkCount_eq_trace_sum`: trace formulas over `M_t(F)`
  (`T:counting0`).
* `circuitCountFull_eq_trace_sum`, `closedWalkCountFull_eq_trace_sum`: trace formulas over
  `M_t(E_o^c(T))` for `α ∈ H_1(Γ, ZMod t)` (`T:counting`).
* `ec_eq_trace_twistedEdgeAdjZModTwo`, `ec_eq_trace_twistedVertexAdjZModTwo`, `ec_trace_formula`:
  main undirected Eulerian cycle trace formula (`T:main`).
* `nonEulerian_ec_and_trace_coTree`: behavior of the co-tree trace formula on non-Eulerian graphs
  (`R:nonEulerian`).
* `ecDir_eq_trace_twistedEdgeAdjMatrix`, `ecDir_eq_trace_twistedVertexAdjMatrix`: directed
  Eulerian cycle trace formula for `t ≥ 3` (`T:directed_eulerian`).

## Source correspondence

Source file: `CountingEuerian.tex`:
* Section 1 (`\label{T:main}`, lines 150–160) & Section 4 (lines 438–455): `sigmaZModTwo`,
  `ec_eq_trace_twistedEdgeAdjZModTwo`, `ec_eq_trace_twistedVertexAdjZModTwo`, `ec_trace_formula`.
* Section 3:
  `orthogonality_closedWalk`, `circuitCount_eq_trace_sum`, `closedWalkCount_eq_trace_sum`,
  `circuitCountFull_eq_trace_sum`, `closedWalkCountFull_eq_trace_sum`.
* Section 4:
  `nonEulerian_ec_and_trace_coTree`, `sigmaO`, `ecDir_eq_trace_twistedEdgeAdjMatrix`,
  `ecDir_eq_trace_twistedVertexAdjMatrix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_02915

open Complex Finset Matrix TauCeti TauCeti.SerreGraph

/-! ### Orientation Independence, Co-Tree Edges `E^c(T)`, and Coordinate-Sum Weights `σ(γ)` -/

/-- `twistedVertexAdjMatrix` is independent of the chosen reference orientation `O`. -/
theorem twistedVertexAdjMatrix_indep (Γ : SerreGraph) {O₁ O₂ : Set Γ.E}
    (hO₁ : Γ.IsOrientation O₁) (hO₂ : Γ.IsOrientation O₂) (t : ℕ)
    [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E] (γ : Chain₁ Γ (ZMod t)) :
    twistedVertexAdjMatrix Γ hO₁ t γ = twistedVertexAdjMatrix Γ hO₂ t γ := by
  ext u v
  simp only [twistedVertexAdjMatrix_apply]
  refine Finset.sum_congr rfl fun d _ => twistChar_indep Γ hO₁ hO₂ t γ _

/-- `twistedEdgeAdjMatrix` is independent of the chosen reference orientation `O`. -/
theorem twistedEdgeAdjMatrix_indep (Γ : SerreGraph) {O₁ O₂ : Set Γ.E}
    (hO₁ : Γ.IsOrientation O₁) (hO₂ : Γ.IsOrientation O₂) (t : ℕ)
    [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E] (γ : Chain₁ Γ (ZMod t)) :
    twistedEdgeAdjMatrix Γ hO₁ t γ = twistedEdgeAdjMatrix Γ hO₂ t γ := by
  ext d₁ d₂
  simp only [twistedEdgeAdjMatrix_apply]
  split_ifs with h
  · exact twistChar_indep Γ hO₁ hO₂ t γ _
  · rfl

/-- Orientation-free twisted vertex adjacency matrix `A_γ` at `t = 2` (`R:caset2`, `T:main`). -/
noncomputable def twistedVertexAdjZModTwo (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    [DecidableEq Γ.E] (γ : Chain₁ Γ (ZMod 2)) : Matrix Γ.V Γ.V ℂ :=
  twistedVertexAdjMatrix Γ (exists_isOrientation Γ).choose_spec 2 γ

/-- Unfolding characterization of `twistedVertexAdjZModTwo` for any orientation `O`. -/
@[simp]
theorem twistedVertexAdjMatrix_two_eq (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E] (γ : Chain₁ Γ (ZMod 2)) :
    twistedVertexAdjMatrix Γ hO 2 γ = twistedVertexAdjZModTwo Γ γ :=
  twistedVertexAdjMatrix_indep Γ hO (exists_isOrientation Γ).choose_spec 2 γ

/-- Orientation-free twisted edge adjacency matrix `W_{1,γ}` at `t = 2` (`R:caset2`, `T:main`). -/
noncomputable def twistedEdgeAdjZModTwo (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    [DecidableEq Γ.E] (γ : Chain₁ Γ (ZMod 2)) : Matrix Γ.E Γ.E ℂ :=
  twistedEdgeAdjMatrix Γ (exists_isOrientation Γ).choose_spec 2 γ

/-- Unfolding characterization of `twistedEdgeAdjZModTwo` for any orientation `O`. -/
@[simp]
theorem twistedEdgeAdjMatrix_two_eq (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E] (γ : Chain₁ Γ (ZMod 2)) :
    twistedEdgeAdjMatrix Γ hO 2 γ = twistedEdgeAdjZModTwo Γ γ :=
  twistedEdgeAdjMatrix_indep Γ hO (exists_isOrientation Γ).choose_spec 2 γ

/-- The set `E^c(T)` of undirected edges of `Γ` outside a spanning tree `T`. -/
def coTreeEdges (Γ : SerreGraph) (T : Γ.SpanningTree) : Set Γ.Edge :=
  {q : Γ.Edge | ∀ d ∈ T.darts, Γ.edge d ≠ q}

/-- Unfolding characterization of `coTreeEdges`. -/
theorem coTreeEdges_def (Γ : SerreGraph) (T : Γ.SpanningTree) :
    coTreeEdges Γ T = {q : Γ.Edge | ∀ d ∈ T.darts, Γ.edge d ≠ q} := (rfl)

/-- For any dart `d`, `Γ.edge d ∈ coTreeEdges Γ T` iff `d ∉ T.darts`. -/
@[simp]
theorem mem_coTreeEdges_edge_iff (Γ : SerreGraph) (T : Γ.SpanningTree) (d : Γ.E) :
    Γ.edge d ∈ coTreeEdges Γ T ↔ d ∉ T.darts := by
  refine ⟨fun h hd => h d hd rfl, fun hd e he heq => ?_⟩
  rcases (Γ.edge_eq_iff e d).mp heq with rfl | rfl
  · exact hd he
  · exact hd (by simpa using T.rev_mem (Γ.rev d) he)

/-- Bijection between oriented co-tree darts `O \ T.darts` and undirected co-tree edges
`coTreeEdges Γ T`. -/
noncomputable def orientationCoTreeEquiv (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (T : Γ.SpanningTree) : ↥(O \ T.darts) ≃ ↥(coTreeEdges Γ T) where
  toFun e := ⟨Γ.edge e.1, (mem_coTreeEdges_edge_iff Γ T e.1).mpr e.2.2⟩
  invFun q :=
    let e := (orientationEdgeEquiv Γ hO).symm q.1
    ⟨e.1, e.2, fun hT =>
      q.2 e.1 hT (edge_orientationEdgeEquiv_symm Γ hO q.1)⟩
  left_inv e := by
    apply Subtype.ext
    have h : (orientationEdgeEquiv Γ hO).symm (Γ.edge e.1) = ⟨e.1, e.2.1⟩ := by
      rw [← orientationEdgeEquiv_apply Γ hO ⟨e.1, e.2.1⟩, Equiv.symm_apply_apply]
    exact congrArg (Subtype.val : O → Γ.E) h
  right_inv q := Subtype.ext (edge_orientationEdgeEquiv_symm Γ hO q.1)

/-- Cardinality of `coTreeEdges Γ T` equals `genus Γ`. -/
theorem card_coTreeEdges_eq_genus (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.Edge]
    (T : Γ.SpanningTree) [Fintype ↥(coTreeEdges Γ T)] :
    Fintype.card ↥(coTreeEdges Γ T) = genus Γ := by
  obtain ⟨O, hO⟩ := exists_isOrientation Γ
  let _ : Fintype ↥(O \ T.darts) := Fintype.ofEquiv _ (orientationCoTreeEquiv Γ hO T).symm
  rw [← Fintype.card_congr (orientationCoTreeEquiv Γ hO T), card_coTree_eq_genus Γ hO T]

/-- Over `ZMod 2`, `submodChain Γ (ZMod 2) (O \ T.darts)` equals
`edgeSubmodChain Γ (coTreeEdges Γ T)` (`R:caset2`). -/
theorem submodChain_coTree_zmodTwo_eq (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    [DecidableEq Γ.E] (T : Γ.SpanningTree) :
    submodChain Γ (ZMod 2) (O \ T.darts) = edgeSubmodChain Γ (coTreeEdges Γ T) := by
  rw [submodChain_zmodTwo_eq_edgeSubmodChain]
  congr 1; ext q; simp only [Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨d, ⟨_, hdT⟩, rfl⟩
    exact (mem_coTreeEdges_edge_iff Γ T d).mpr hdT
  · intro hq
    let e := (orientationCoTreeEquiv Γ hO T).symm ⟨q, hq⟩
    exact ⟨e.1, e.2,
      congrArg Subtype.val ((orientationCoTreeEquiv Γ hO T).apply_symm_apply ⟨q, hq⟩)⟩

/-- Cardinality of `M_2(E^c(T))` equals `2 ^ genus Γ`. -/
theorem card_edgeSubmodChain_coTree (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E] [Fintype Γ.Edge]
    [DecidableEq Γ.E] (T : Γ.SpanningTree) :
    Fintype.card (edgeSubmodChain Γ (coTreeEdges Γ T)) = 2 ^ genus Γ := by
  classical
  obtain ⟨O, hO⟩ := exists_isOrientation Γ
  let _ : Fintype ↥(O \ T.darts) := Fintype.ofFinite _
  let eqv := (LinearEquiv.ofEq _ _ (submodChain_coTree_zmodTwo_eq Γ hO T)).toEquiv
  rw [← Fintype.card_congr eqv, card_submodChain Γ hO (ZMod 2) Set.sdiff_subset,
    ZMod.card 2, card_coTree_eq_genus Γ hO T]

/-- Orientation-free `ZMod 2` coordinate sum `σ(γ) = ∑_{q ∈ E} γ_q` (`T:main`, line 150). -/
noncomputable def sigmaZModTwo (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.E] [Fintype Γ.Edge]
    (γ : Chain₁ Γ (ZMod 2)) : ZMod 2 :=
  ∑ q : Γ.Edge, chain₁ZModTwoEquivEdge Γ γ q

/-- Unfolding characterization of `sigmaZModTwo`. -/
theorem sigmaZModTwo_def (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.E] [Fintype Γ.Edge]
    (γ : Chain₁ Γ (ZMod 2)) :
    sigmaZModTwo Γ γ = ∑ q : Γ.Edge, chain₁ZModTwoEquivEdge Γ γ q := (rfl)

@[simp]
theorem sigmaZModTwo_zero (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.E] [Fintype Γ.Edge] :
    sigmaZModTwo Γ 0 = 0 := by
  simp [sigmaZModTwo_def]

theorem sigmaZModTwo_add (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.E] [Fintype Γ.Edge]
    (γ₁ γ₂ : Chain₁ Γ (ZMod 2)) :
    sigmaZModTwo Γ (γ₁ + γ₂) = sigmaZModTwo Γ γ₁ + sigmaZModTwo Γ γ₂ := by
  simp [sigmaZModTwo_def, Finset.sum_add_distrib]

/-- `sigmaZModTwo Γ γ` agrees with `⟨γ, 𝟙⟩` under any orientation `O`. -/
theorem sigmaZModTwo_eq_chainPair_allOnes (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    [Fintype Γ.E] [DecidableEq Γ.E] [Fintype Γ.Edge] (γ : Chain₁ Γ (ZMod 2)) :
    sigmaZModTwo Γ γ = chainPair Γ hO (ZMod 2) γ (allOnes Γ) := by
  classical
  let _ : Fintype O := Fintype.ofFinite O
  rw [sigmaZModTwo_def, chainPair_apply, ← Equiv.sum_comp (orientationEdgeEquiv Γ hO)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [orientationEdgeEquiv_apply, chain₁ZModTwoEquivEdge_edge_eq_chainEquivFun Γ hO,
    chainEquivFun_allOnes, mul_one]

/-- On `M_2(E^c(T))`, `sigmaZModTwo` equals the co-tree coordinate sum `∑_{q ∈ E^c(T)} γ_q`
(Section 1, line 150). -/
theorem sigmaZModTwo_coTree (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.E] [Fintype Γ.Edge]
    (T : Γ.SpanningTree) [Fintype ↥(coTreeEdges Γ T)]
    {γ : Chain₁ Γ (ZMod 2)} (hγ : γ ∈ edgeSubmodChain Γ (coTreeEdges Γ T)) :
    sigmaZModTwo Γ γ = ∑ q : ↥(coTreeEdges Γ T), chain₁ZModTwoEquivEdge Γ γ q.1 := by
  classical
  rw [sigmaZModTwo_def]
  have hsub : (∑ q : ↥(coTreeEdges Γ T), chain₁ZModTwoEquivEdge Γ γ q.1) =
      ∑ q ∈ Finset.univ.filter (· ∈ coTreeEdges Γ T), chain₁ZModTwoEquivEdge Γ γ q :=
    (Finset.sum_subtype _ (fun _ => by simp) _).symm
  rw [hsub]
  refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_).symm
  exact (mem_edgeSubmodChain_iff Γ (coTreeEdges Γ T) γ).mp hγ q (by simpa using hq)

/-- Oriented `ZMod t` coordinate sum `σ_O(γ) = ∑_{e ∈ O} γ_e` (`T:directed_eulerian`, line 470). -/
noncomputable def sigmaO (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O) (t : ℕ)
    [Fintype Γ.E] [DecidableEq Γ.E] (γ : Chain₁ Γ (ZMod t)) : ZMod t := by
  classical
  let _ : Fintype O := Fintype.ofFinite O
  exact ∑ e : O, chainEquivFun Γ hO (ZMod t) γ e

/-- `sigmaO` agrees with `⟨γ, 𝟙_o⟩`. -/
theorem sigmaO_eq_chainPair_allOnesO (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [Fintype Γ.E] [DecidableEq Γ.E] (γ : Chain₁ Γ (ZMod t)) :
    sigmaO Γ hO t γ = chainPair Γ hO (ZMod t) γ (allOnesO Γ hO (ZMod t)) := by
  classical
  let _ : Fintype O := Fintype.ofFinite O
  rw [chainPair_apply]
  change (∑ e : O, _) = _
  simp only [chainEquivFun_allOnesO, mul_one]

/-- On `M_t(O \ T.darts)`, `sigmaO` equals the co-tree coordinate sum
`∑_{e ∈ O \ T.darts} γ_e` (`T:directed_eulerian`, line 470). -/
theorem sigmaO_coTree (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O) (t : ℕ)
    [Fintype Γ.E] [DecidableEq Γ.E] (T : Γ.SpanningTree) [Fintype ↥(O \ T.darts)]
    {γ : Chain₁ Γ (ZMod t)} (hγ : γ ∈ submodChain Γ (ZMod t) (O \ T.darts)) :
    sigmaO Γ hO t γ = ∑ e : ↥(O \ T.darts), chainEquivFun Γ hO (ZMod t) γ ⟨e.1, e.2.1⟩ := by
  classical
  let _ : Fintype O := Fintype.ofFinite O
  rw [sigmaO_eq_chainPair_allOnesO, chainPair_apply]
  simp only [chainEquivFun_allOnesO, mul_one]
  have hsub : (∑ e : ↥(O \ T.darts), chainEquivFun Γ hO (ZMod t) γ ⟨e.1, e.2.1⟩) =
      ∑ e ∈ Finset.univ.filter (fun e : O => e.1 ∈ O \ T.darts),
        chainEquivFun Γ hO (ZMod t) γ e := by
    refine Finset.sum_bij (fun x _ => ⟨x.1, x.2.1⟩)
      (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : O → Γ.E) h))
      (fun y hy => ⟨⟨y.1, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hsub]
  refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_).symm
  have hnot : e.1 ∉ O \ T.darts := by simpa using he
  exact (mem_submodChain_iff Γ hO (ZMod t) Set.sdiff_subset γ).mp hγ e hnot

/-- At `t = 2`, `sigmaO` agrees with `sigmaZModTwo`. -/
@[simp]
theorem sigmaO_two_eq_sigmaZModTwo (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    [Fintype Γ.E] [DecidableEq Γ.E] [Fintype Γ.Edge] (γ : Chain₁ Γ (ZMod 2)) :
    sigmaO Γ hO 2 γ = sigmaZModTwo Γ γ := by
  rw [sigmaO_eq_chainPair_allOnesO, allOnesO_zmodTwo_eq_allOnes,
    sigmaZModTwo_eq_chainPair_allOnes Γ hO]

/-! ### Character Orthogonality (`L:orth`) and Trace Formulas (`T:counting0`, `T:counting`) -/

private theorem sum_rootPow_mul_eq_zero (t : ℕ) [NeZero t] {c : ZMod t} (hc : c ≠ 0) :
    (∑ x : ZMod t, rootPow t (x * c)) = 0 := by
  have hprim := isPrimitiveRoot_rootOfUnity (NeZero.ne t)
  have hne1 : rootPow t c ≠ 1 := by
    intro h1
    rw [rootPow_def] at h1
    have hdvd : t ∣ c.val := hprim.dvd_of_pow_eq_one c.val h1
    have hlt : c.val < t := c.val_lt
    have hz : c.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact hc ((ZMod.val_eq_zero c).mp hz)
  have hshift : (∑ x : ZMod t, rootPow t (x * c)) * rootPow t c =
      ∑ x : ZMod t, rootPow t (x * c) := by
    rw [Finset.sum_mul]
    have hstep : ∀ x : ZMod t, rootPow t (x * c) * rootPow t c = rootPow t ((x + 1) * c) :=
      fun x => by rw [add_one_mul, rootPow_add]
    simp_rw [hstep]
    exact Equiv.sum_comp (Equiv.addRight (1 : ZMod t)) (fun y => rootPow t (y * c))
  have hsub : (∑ x : ZMod t, rootPow t (x * c)) * (rootPow t c - 1) = 0 := by
    rw [mul_sub, mul_one, hshift, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hne1)

/-- General character orthogonality on `submodChain Γ (ZMod t) F` (`F ⊆ O`): for
`α ∈ submodChain Γ (ZMod t) F` and arbitrary `β : Chain₁ Γ (ZMod t)`,
`∑_{γ ∈ M_t(F)} ε_t^{-⟨γ, α⟩} χ_γ(β) = t^|F|` if `β|_F = α`, and `0` otherwise. -/
theorem orthogonality_submodChain (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [NeZero t] [Fintype Γ.E] [DecidableEq Γ.E] {F : Set Γ.E} (hFO : F ⊆ O) [Fintype F]
    {α : Chain₁ Γ (ZMod t)} (hα : α ∈ submodChain Γ (ZMod t) F) (β : Chain₁ Γ (ZMod t))
    [Decidable (chainRestrict Γ hO (ZMod t) F β = α)] :
    (∑ γ : submodChain Γ (ZMod t) F,
        rootPow t (-chainPair Γ hO (ZMod t) γ.1 α) * twistChar Γ hO t γ.1 β) =
      if chainRestrict Γ hO (ZMod t) F β = α then (t : ℂ) ^ Fintype.card F else 0 := by
  classical
  let _ : Fintype O := Fintype.ofFinite O
  let δ : F → ZMod t := fun e =>
    chainEquivFun Γ hO (ZMod t) β ⟨e.1, Set.mem_of_subset_of_mem hFO e.2⟩ -
      chainEquivFun Γ hO (ZMod t) α ⟨e.1, Set.mem_of_subset_of_mem hFO e.2⟩
  have hterm : ∀ γ : submodChain Γ (ZMod t) F,
      rootPow t (-chainPair Γ hO (ZMod t) γ.1 α) * twistChar Γ hO t γ.1 β =
        ∏ e : F, rootPow t (submodChainEquivFun Γ hO (ZMod t) hFO γ e * δ e) := fun γ => by
    rw [twistChar_def, ← rootPow_add, ← chainPair_chainRestrict_right Γ hO (ZMod t) hFO γ.2 β]
    have hpair : -chainPair Γ hO (ZMod t) γ.1 α +
        chainPair Γ hO (ZMod t) γ.1 (chainRestrict Γ hO (ZMod t) F β) =
        ∑ e : F, submodChainEquivFun Γ hO (ZMod t) hFO γ e * δ e := by
      rw [← sub_eq_neg_add, ← map_sub, chainPair_apply]
      have hsub : (∑ e : F, submodChainEquivFun Γ hO (ZMod t) hFO γ e * δ e) =
          ∑ e ∈ Finset.univ.filter (fun e : O => e.1 ∈ F),
            chainEquivFun Γ hO (ZMod t) γ.1 e *
              chainEquivFun Γ hO (ZMod t) (chainRestrict Γ hO (ZMod t) F β - α) e := by
        refine Finset.sum_bij (fun x _ => ⟨x.1, Set.mem_of_subset_of_mem hFO x.2⟩)
          (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
          (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : O → Γ.E) h))
          (fun y hy => ⟨⟨y.1, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
          (fun x _ => by
            have hmem : (⟨x.1, Set.mem_of_subset_of_mem hFO x.2⟩ : O).1 ∈ F := x.2
            rw [submodChainEquivFun_apply, map_sub, Pi.sub_apply,
              chainEquivFun_chainRestrict_of_mem Γ hO (ZMod t) β hmem])
      rw [hsub]
      refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_).symm
      have hnot : e.1 ∉ F := by simpa using he
      rw [(mem_submodChain_iff Γ hO (ZMod t) hFO γ.1).mp γ.2 e hnot, zero_mul]
    rw [hpair]
    have hprod_sum : ∀ s : Finset F, ∀ f : F → ZMod t,
        rootPow t (∑ e ∈ s, f e) = ∏ e ∈ s, rootPow t (f e) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, rootPow_add, ih]
    exact hprod_sum Finset.univ _
  simp_rw [hterm]
  rw [← Equiv.sum_comp (submodChainEquivFun Γ hO (ZMod t) hFO).symm.toEquiv]
  have hsymm : ∀ a : F → ZMod t,
      (submodChainEquivFun Γ hO (ZMod t) hFO)
        ((submodChainEquivFun Γ hO (ZMod t) hFO).symm.toEquiv a) = a :=
    (submodChainEquivFun Γ hO (ZMod t) hFO).apply_symm_apply
  simp_rw [hsymm]
  rw [← Fintype.prod_sum (fun (e : F) (x : ZMod t) => rootPow t (x * δ e))]
  by_cases hres : chainRestrict Γ hO (ZMod t) F β = α
  · rw [ite_eq_left hres]
    have hzero : ∀ e : F, δ e = 0 := fun e => by
      dsimp only [δ]
      have hmem : (⟨e.1, Set.mem_of_subset_of_mem hFO e.2⟩ : O).1 ∈ F := e.2
      rw [← hres, chainEquivFun_chainRestrict_of_mem Γ hO (ZMod t) β hmem, sub_self]
    simp_rw [hzero, mul_zero, rootPow_zero]
    simp [ZMod.card t]
  · rw [ite_eq_right hres]
    have hex : ∃ e : F, δ e ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hres
      apply (chainEquivFun Γ hO (ZMod t)).injective; ext e
      by_cases heF : e.1 ∈ F
      · rw [chainEquivFun_chainRestrict_of_mem Γ hO (ZMod t) β heF]
        exact sub_eq_zero.mp (hall ⟨e.1, heF⟩)
      · rw [chainEquivFun_chainRestrict_of_notMem Γ hO (ZMod t) β heF,
          (mem_submodChain_iff Γ hO (ZMod t) hFO α).mp hα e heF]
    obtain ⟨e₀, he₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ e₀) (sum_rootPow_mul_eq_zero t he₀)

/-- **Lemma `L:orth`**: Character orthogonality for closed walks `w : ClosedWalk Γ l` over
`M_t(F)` (`F ⊆ O`). -/
theorem orthogonality_closedWalk (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [NeZero t] [Fintype Γ.E] [DecidableEq Γ.E] {F : Set Γ.E} (hFO : F ⊆ O) [Fintype F]
    {α : Chain₁ Γ (ZMod t)} (hα : α ∈ submodChain Γ (ZMod t) F) {l : ℕ} (w : ClosedWalk Γ l)
    [Decidable (chainRestrict Γ hO (ZMod t) F (modCast Γ t (walkAb Γ w.toList)) = α)] :
    (∑ γ : submodChain Γ (ZMod t) F,
        rootPow t (-chainPair Γ hO (ZMod t) γ.1 α) *
          twistChar Γ hO t γ.1 (modCast Γ t (walkAb Γ w.toList))) =
      if chainRestrict Γ hO (ZMod t) F (modCast Γ t (walkAb Γ w.toList)) = α then
        (t : ℂ) ^ Fintype.card F
      else 0 :=
  orthogonality_submodChain Γ hO t hFO hα (modCast Γ t (walkAb Γ w.toList))

/-- **Theorem `T:counting0` (Circuit Form)**: for `F ⊆ O`, `α ∈ M_t(F)`, and `1 ≤ l`,
`N_{t,F}(α, l) = (1 / t^|F|) ∑_{γ ∈ M_t(F)} ε_t^{-⟨γ, α⟩} Tr(W_{1,γ}^l)`. -/
theorem circuitCount_eq_trace_sum (Γ : SerreGraph) [Fintype Γ.V] {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (t : ℕ) [NeZero t] [Fintype Γ.E] [DecidableEq Γ.V]
    [DecidableEq Γ.E] {F : Set Γ.E} (hFO : F ⊆ O) [Fintype F]
    {α : Chain₁ Γ (ZMod t)} (hα : α ∈ submodChain Γ (ZMod t) F) {l : ℕ} (hl : 1 ≤ l) :
    (circuitCount Γ t hO F α l : ℂ) =
      1 / (t : ℂ) ^ Fintype.card F *
        ∑ γ : submodChain Γ (ZMod t) F,
          rootPow t (-chainPair Γ hO (ZMod t) γ.1 α) *
            ((twistedEdgeAdjMatrix Γ hO t γ.1) ^ l).trace := by
  classical
  have hinner : (∑ γ : submodChain Γ (ZMod t) F,
        rootPow t (-chainPair Γ hO (ZMod t) γ.1 α) *
          ((twistedEdgeAdjMatrix Γ hO t γ.1) ^ l).trace) =
      (circuitCount Γ t hO F α l : ℂ) * (t : ℂ) ^ Fintype.card F := by
    simp_rw [trace_twistedEdgeAdjMatrix_pow Γ hO t _ hl, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [orthogonality_submodChain Γ hO t hFO hα]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, circuitCount_def]
  rw [hinner]
  have ht0 : (t : ℂ) ^ Fintype.card F ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne t))
  field_simp [ht0]

/-- **Theorem `T:counting0` (Closed-Walk Form)**: for `F ⊆ O`, `α ∈ M_t(F)`, and `1 ≤ l`,
`N~_{t,F}(α, l) = (1 / t^|F|) ∑_{γ ∈ M_t(F)} ε_t^{-⟨γ, α⟩} Tr(A_γ^l)`. -/
theorem closedWalkCount_eq_trace_sum (Γ : SerreGraph) [Fintype Γ.V] {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (t : ℕ) [NeZero t] [Fintype Γ.E] [DecidableEq Γ.V]
    [DecidableEq Γ.E] {F : Set Γ.E} (hFO : F ⊆ O) [Fintype F]
    {α : Chain₁ Γ (ZMod t)} (hα : α ∈ submodChain Γ (ZMod t) F) {l : ℕ} (hl : 1 ≤ l) :
    (closedWalkCount Γ t hO F α l : ℂ) =
      1 / (t : ℂ) ^ Fintype.card F *
        ∑ γ : submodChain Γ (ZMod t) F,
          rootPow t (-chainPair Γ hO (ZMod t) γ.1 α) *
            ((twistedVertexAdjMatrix Γ hO t γ.1) ^ l).trace := by
  classical
  have hinner : (∑ γ : submodChain Γ (ZMod t) F,
        rootPow t (-chainPair Γ hO (ZMod t) γ.1 α) *
          ((twistedVertexAdjMatrix Γ hO t γ.1) ^ l).trace) =
      (closedWalkCount Γ t hO F α l : ℂ) * (t : ℂ) ^ Fintype.card F := by
    simp_rw [trace_twistedVertexAdjMatrix_pow Γ hO t _ hl, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [orthogonality_submodChain Γ hO t hFO hα]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, closedWalkCount_def]
  rw [hinner]
  have ht0 : (t : ℂ) ^ Fintype.card F ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne t))
  field_simp [ht0]

/-- **Theorem `T:counting` (Circuit Form)**: for a spanning tree `T`, `α ∈ H_1(Γ, ZMod t)`, and
`1 ≤ l`, `N_t(α, l) = (1 / t^g) ∑_{γ ∈ M_t(E_o^c(T))} ε_t^{-⟨γ, α⟩} Tr(W_{1,γ}^l)`. -/
theorem circuitCountFull_eq_trace_sum (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] [DecidableEq Γ.E] {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (T : Γ.SpanningTree) (t : ℕ) [NeZero t]
    {α : Chain₁ Γ (ZMod t)} (hα : α ∈ Homology₁ Γ (ZMod t)) {l : ℕ} (hl : 1 ≤ l) :
    (circuitCountFull Γ t α l : ℂ) =
      1 / (t : ℂ) ^ genus Γ *
        ∑ γ : submodChain Γ (ZMod t) (O \ T.darts),
          rootPow t (-chainPair Γ hO (ZMod t) γ.1 α) *
            ((twistedEdgeAdjMatrix Γ hO t γ.1) ^ l).trace := by
  classical
  let _ : Fintype ↥(O \ T.darts) := Fintype.ofFinite _
  have hmem : chainRestrict Γ hO (ZMod t) (O \ T.darts) α ∈
      submodChain Γ (ZMod t) (O \ T.darts) := by
    have h := chainRestrict_mem_submodChain Γ hO (ZMod t) (O \ T.darts) α
    rwa [Set.inter_eq_left.mpr Set.sdiff_subset] at h
  rw [← circuitCount_coTree_eq Γ t hO T hα l,
    circuitCount_eq_trace_sum Γ hO t Set.sdiff_subset hmem hl, card_coTree_eq_genus Γ hO T]
  congr 1
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [chainPair_chainRestrict_right Γ hO (ZMod t) Set.sdiff_subset γ.2 α]

/-- **Theorem `T:counting` (Closed-Walk Form)**: for a spanning tree `T`, `α ∈ H_1(Γ, ZMod t)`,
and `1 ≤ l`, `N~_t(α, l) = (1 / t^g) ∑_{γ ∈ M_t(E_o^c(T))} ε_t^{-⟨γ, α⟩} Tr(A_γ^l)`. -/
theorem closedWalkCountFull_eq_trace_sum (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] [DecidableEq Γ.E] {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (T : Γ.SpanningTree) (t : ℕ) [NeZero t]
    {α : Chain₁ Γ (ZMod t)} (hα : α ∈ Homology₁ Γ (ZMod t)) {l : ℕ} (hl : 1 ≤ l) :
    (closedWalkCountFull Γ t α l : ℂ) =
      1 / (t : ℂ) ^ genus Γ *
        ∑ γ : submodChain Γ (ZMod t) (O \ T.darts),
          rootPow t (-chainPair Γ hO (ZMod t) γ.1 α) *
            ((twistedVertexAdjMatrix Γ hO t γ.1) ^ l).trace := by
  classical
  let _ : Fintype ↥(O \ T.darts) := Fintype.ofFinite _
  have hmem : chainRestrict Γ hO (ZMod t) (O \ T.darts) α ∈
      submodChain Γ (ZMod t) (O \ T.darts) := by
    have h := chainRestrict_mem_submodChain Γ hO (ZMod t) (O \ T.darts) α
    rwa [Set.inter_eq_left.mpr Set.sdiff_subset] at h
  rw [← closedWalkCount_coTree_eq Γ t hO T hα l,
    closedWalkCount_eq_trace_sum Γ hO t Set.sdiff_subset hmem hl, card_coTree_eq_genus Γ hO T]
  congr 1
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [chainPair_chainRestrict_right Γ hO (ZMod t) Set.sdiff_subset γ.2 α]

/-! ### Main Theorem (`T:main`), `R:nonEulerian`, and Directed Version (`T:directed_eulerian`) -/

/-- **Theorem `T:main` (Edge Adjacency Form)**: for an Eulerian Serre graph `Γ` with `1 ≤ m` edges
and a spanning tree `T`,
`ec(Γ) = (1 / (m * 2^g)) ∑_{γ ∈ M_2(E^c(T))} (-1)^{σ(γ)} Tr(W_{1,γ}^m)`. -/
theorem ec_eq_trace_twistedEdgeAdjZModTwo (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] [DecidableEq Γ.E]
    (heul : Nonempty (EulerianCircuit Γ)) (hm : 1 ≤ Fintype.card Γ.Edge) (T : Γ.SpanningTree) :
    (ec Γ : ℂ) =
      1 / ((Fintype.card Γ.Edge : ℂ) * (2 : ℂ) ^ genus Γ) *
        ∑ γ : edgeSubmodChain Γ (coTreeEdges Γ T),
          (-1 : ℂ) ^ (sigmaZModTwo Γ γ.1).val *
            ((twistedEdgeAdjZModTwo Γ γ.1) ^ Fintype.card Γ.Edge).trace := by
  obtain ⟨O, hO⟩ := exists_isOrientation Γ
  have hconn : Γ.Connected := Γ.nonempty_spanningTree_iff.mp ⟨T⟩
  have hall : allOnes Γ ∈ Homology₁ Γ (ZMod 2) :=
    ((tfae_eulerian Γ hconn hO).out 1 3).mp heul
  rw [ec_eq_circuitCountFull_div Γ ℂ hm,
    circuitCountFull_eq_trace_sum Γ hO T 2 hall hm]
  let eqv := (LinearEquiv.ofEq _ _ (submodChain_coTree_zmodTwo_eq Γ hO T)).toEquiv
  have hsum : (∑ γ : submodChain Γ (ZMod 2) (O \ T.darts),
        rootPow 2 (-chainPair Γ hO (ZMod 2) γ.1 (allOnes Γ)) *
          ((twistedEdgeAdjMatrix Γ hO 2 γ.1) ^ Fintype.card Γ.Edge).trace) =
      ∑ γ : edgeSubmodChain Γ (coTreeEdges Γ T),
        (-1 : ℂ) ^ (sigmaZModTwo Γ γ.1).val *
          ((twistedEdgeAdjZModTwo Γ γ.1) ^ Fintype.card Γ.Edge).trace := by
    rw [← Equiv.sum_comp eqv]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have hval : (eqv γ).1 = γ.1 := rfl
    rw [hval, CharTwo.neg_eq, ← sigmaZModTwo_eq_chainPair_allOnes Γ hO, rootPow_two,
      twistedEdgeAdjMatrix_two_eq Γ hO]
  rw [hsum]
  ring

/-- **Theorem `T:main` (Vertex Adjacency Form)**: for an Eulerian Serre graph `Γ` with `1 ≤ m`
edges and a spanning tree `T`,
`ec(Γ) = (1 / (m * 2^g)) ∑_{γ ∈ M_2(E^c(T))} (-1)^{σ(γ)} Tr(A_γ^m)`. -/
theorem ec_eq_trace_twistedVertexAdjZModTwo (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] [DecidableEq Γ.E]
    (heul : Nonempty (EulerianCircuit Γ)) (hm : 1 ≤ Fintype.card Γ.Edge) (T : Γ.SpanningTree) :
    (ec Γ : ℂ) =
      1 / ((Fintype.card Γ.Edge : ℂ) * (2 : ℂ) ^ genus Γ) *
        ∑ γ : edgeSubmodChain Γ (coTreeEdges Γ T),
          (-1 : ℂ) ^ (sigmaZModTwo Γ γ.1).val *
            ((twistedVertexAdjZModTwo Γ γ.1) ^ Fintype.card Γ.Edge).trace := by
  obtain ⟨O, hO⟩ := exists_isOrientation Γ
  have hconn : Γ.Connected := Γ.nonempty_spanningTree_iff.mp ⟨T⟩
  have hall : allOnes Γ ∈ Homology₁ Γ (ZMod 2) :=
    ((tfae_eulerian Γ hconn hO).out 1 3).mp heul
  rw [ec_eq_closedWalkCountFull_div Γ ℂ hm,
    closedWalkCountFull_eq_trace_sum Γ hO T 2 hall hm]
  let eqv := (LinearEquiv.ofEq _ _ (submodChain_coTree_zmodTwo_eq Γ hO T)).toEquiv
  have hsum : (∑ γ : submodChain Γ (ZMod 2) (O \ T.darts),
        rootPow 2 (-chainPair Γ hO (ZMod 2) γ.1 (allOnes Γ)) *
          ((twistedVertexAdjMatrix Γ hO 2 γ.1) ^ Fintype.card Γ.Edge).trace) =
      ∑ γ : edgeSubmodChain Γ (coTreeEdges Γ T),
        (-1 : ℂ) ^ (sigmaZModTwo Γ γ.1).val *
          ((twistedVertexAdjZModTwo Γ γ.1) ^ Fintype.card Γ.Edge).trace := by
    rw [← Equiv.sum_comp eqv]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have hval : (eqv γ).1 = γ.1 := rfl
    rw [hval, CharTwo.neg_eq, ← sigmaZModTwo_eq_chainPair_allOnes Γ hO, rootPow_two,
      twistedVertexAdjMatrix_two_eq Γ hO]
  rw [hsum]
  ring

/-- **Theorem `T:main` (Combined Statement)**: both twisted edge and twisted vertex adjacency trace
sums compute `ec(Γ)`. -/
theorem ec_trace_formula (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] [DecidableEq Γ.E]
    (heul : Nonempty (EulerianCircuit Γ)) (hm : 1 ≤ Fintype.card Γ.Edge) (T : Γ.SpanningTree) :
    (ec Γ : ℂ) =
        1 / ((Fintype.card Γ.Edge : ℂ) * (2 : ℂ) ^ genus Γ) *
          ∑ γ : edgeSubmodChain Γ (coTreeEdges Γ T),
            (-1 : ℂ) ^ (sigmaZModTwo Γ γ.1).val *
              ((twistedEdgeAdjZModTwo Γ γ.1) ^ Fintype.card Γ.Edge).trace ∧
      (ec Γ : ℂ) =
        1 / ((Fintype.card Γ.Edge : ℂ) * (2 : ℂ) ^ genus Γ) *
          ∑ γ : edgeSubmodChain Γ (coTreeEdges Γ T),
            (-1 : ℂ) ^ (sigmaZModTwo Γ γ.1).val *
              ((twistedVertexAdjZModTwo Γ γ.1) ^ Fintype.card Γ.Edge).trace :=
  ⟨ec_eq_trace_twistedEdgeAdjZModTwo Γ heul hm T,
    ec_eq_trace_twistedVertexAdjZModTwo Γ heul hm T⟩

/-- **Remark `R:nonEulerian`**: if `Γ` is non-Eulerian, then `ec Γ = 0`,
`N_2(𝟙, m) = N~_2(𝟙, m) = 0`, `𝟙 ∉ H_1(Γ, ZMod 2)`, and for every spanning tree `T`,
`ρ_T⁻¹(𝟙_T) ≠ 𝟙`, while the co-tree trace sums in `T:main` compute `N_2(ρ_T⁻¹(𝟙_T), m)` and
`N~_2(ρ_T⁻¹(𝟙_T), m)`. -/
theorem nonEulerian_ec_and_trace_coTree (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] [DecidableEq Γ.E]
    (hneul : ¬Nonempty (EulerianCircuit Γ)) (hm : 1 ≤ Fintype.card Γ.Edge)
    {O : Set Γ.E} (hO : Γ.IsOrientation O) (T : Γ.SpanningTree) :
    let αT := ((rhoT Γ hO T (ZMod 2)).symm (allOnesT Γ O T)).1
    ec Γ = 0 ∧
      circuitCountFull Γ 2 (allOnes Γ) (Fintype.card Γ.Edge) = 0 ∧
      closedWalkCountFull Γ 2 (allOnes Γ) (Fintype.card Γ.Edge) = 0 ∧
      allOnes Γ ∉ Homology₁ Γ (ZMod 2) ∧
      αT ≠ allOnes Γ ∧
      (circuitCountFull Γ 2 αT (Fintype.card Γ.Edge) : ℂ) =
        1 / (2 : ℂ) ^ genus Γ *
          ∑ γ : edgeSubmodChain Γ (coTreeEdges Γ T),
            (-1 : ℂ) ^ (sigmaZModTwo Γ γ.1).val *
              ((twistedEdgeAdjZModTwo Γ γ.1) ^ Fintype.card Γ.Edge).trace ∧
      (closedWalkCountFull Γ 2 αT (Fintype.card Γ.Edge) : ℂ) =
        1 / (2 : ℂ) ^ genus Γ *
          ∑ γ : edgeSubmodChain Γ (coTreeEdges Γ T),
            (-1 : ℂ) ^ (sigmaZModTwo Γ γ.1).val *
              ((twistedVertexAdjZModTwo Γ γ.1) ^ Fintype.card Γ.Edge).trace := by
  intro αT
  have hconn : Γ.Connected := Γ.nonempty_spanningTree_iff.mp ⟨T⟩
  have hnotH : allOnes Γ ∉ Homology₁ Γ (ZMod 2) := fun h =>
    hneul (((tfae_eulerian Γ hconn hO).out 3 1).mp h)
  have hec0 : ec Γ = 0 := by
    have _ : IsEmpty (EulerianCircuit Γ) := not_nonempty_iff.mp hneul
    have hcard := card_eulerianCircuit_eq_card_mul_ec Γ hm
    rw [Fintype.card_eq_zero] at hcard
    exact (Nat.mul_eq_zero.mp hcard.symm).resolve_left (Nat.ne_of_gt hm)
  have hc0 : circuitCountFull Γ 2 (allOnes Γ) (Fintype.card Γ.Edge) = 0 :=
    circuitCountFull_eq_zero_of_notMem_homology₁ Γ 2 hnotH _
  have hw0 : closedWalkCountFull Γ 2 (allOnes Γ) (Fintype.card Γ.Edge) = 0 :=
    closedWalkCountFull_eq_zero_of_notMem_homology₁ Γ 2 hnotH _
  have hαT_mem : αT ∈ Homology₁ Γ (ZMod 2) :=
    ((rhoT Γ hO T (ZMod 2)).symm (allOnesT Γ O T)).2
  have hne_all : αT ≠ allOnes Γ := fun heq => hnotH (heq ▸ hαT_mem)
  let eqv := (LinearEquiv.ofEq _ _ (submodChain_coTree_zmodTwo_eq Γ hO T)).toEquiv
  have hallT : allOnesT Γ O T = allOnesOT Γ O T (ZMod 2) :=
    funext fun e => (allOnesT_def Γ O T e).trans (allOnesOT_def Γ O T (ZMod 2) e).symm
  have hpair_αT : ∀ γ : submodChain Γ (ZMod 2) (O \ T.darts),
      chainPair Γ hO (ZMod 2) γ.1 αT = sigmaZModTwo Γ γ.1 := fun γ => by
    have h1 := chainPair_chainRestrict_right Γ hO (ZMod 2) Set.sdiff_subset γ.2 αT
    rw [← h1]
    dsimp only [αT]
    rw [hallT, chainRestrict_rhoT_symm_allOnesOT, allOnesOTChain_def,
      chainPair_chainRestrict_right Γ hO (ZMod 2) Set.sdiff_subset γ.2,
      allOnesO_zmodTwo_eq_allOnes, sigmaZModTwo_eq_chainPair_allOnes Γ hO]
  refine ⟨hec0, hc0, hw0, hnotH, hne_all, ?_, ?_⟩
  · rw [circuitCountFull_eq_trace_sum Γ hO T 2 hαT_mem hm]
    congr 1; rw [← Equiv.sum_comp eqv]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have hval : (eqv γ).1 = γ.1 := rfl
    rw [hval, CharTwo.neg_eq, hpair_αT γ, rootPow_two, twistedEdgeAdjMatrix_two_eq Γ hO]
  · rw [closedWalkCountFull_eq_trace_sum Γ hO T 2 hαT_mem hm]
    congr 1; rw [← Equiv.sum_comp eqv]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have hval : (eqv γ).1 = γ.1 := rfl
    rw [hval, CharTwo.neg_eq, hpair_αT γ, rootPow_two, twistedVertexAdjMatrix_two_eq Γ hO]

/-- **Theorem `T:directed_eulerian` (Edge Adjacency Form)**: for `3 ≤ t`, `1 ≤ m`, spanning tree
`T`, and Eulerian orientation `O`,
`ec(Γ, O) = (1 / (m * t^g)) ∑_{γ ∈ M_t(O \ T.darts)} ε_t^{-σ_O(γ)} Tr(W_{1,γ}^m)`. -/
theorem ecDir_eq_trace_twistedEdgeAdjMatrix (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] [DecidableEq Γ.E]
    (hm : 1 ≤ Fintype.card Γ.Edge) (T : Γ.SpanningTree) {O : Set Γ.E}
    (hO : IsEulerianOrientation Γ O) {t : ℕ} (ht : 3 ≤ t) :
    let _ : NeZero t := ⟨by omega⟩
    (ecDir Γ O : ℂ) =
      1 / ((Fintype.card Γ.Edge : ℂ) * (t : ℂ) ^ genus Γ) *
        ∑ γ : submodChain Γ (ZMod t) (O \ T.darts),
          rootPow t (-sigmaO Γ hO.1 t γ.1) *
            ((twistedEdgeAdjMatrix Γ hO.1 t γ.1) ^ Fintype.card Γ.Edge).trace := by
  classical
  let _ : Fintype O := Fintype.ofFinite O
  let _ : NeZero t := ⟨by omega⟩
  dsimp only
  have ⟨hOr, hbal⟩ := (isEulerianOrientation_iff_balanced Γ O).mp hO
  have hall : allOnesO Γ hO.1 (ZMod t) ∈ Homology₁ Γ (ZMod t) :=
    allOnesO_mem_homology₁_of_balanced Γ hO.1 (ZMod t) hbal
  rw [ecDir_eq_circuitCountFull_div Γ hO.1 ht ℂ hm,
    circuitCountFull_eq_trace_sum Γ hO.1 T t hall hm]
  have hsum : (∑ γ : submodChain Γ (ZMod t) (O \ T.darts),
        rootPow t (-chainPair Γ hO.1 (ZMod t) γ.1 (allOnesO Γ hO.1 (ZMod t))) *
          ((twistedEdgeAdjMatrix Γ hO.1 t γ.1) ^ Fintype.card Γ.Edge).trace) =
      ∑ γ : submodChain Γ (ZMod t) (O \ T.darts),
        rootPow t (-sigmaO Γ hO.1 t γ.1) *
          ((twistedEdgeAdjMatrix Γ hO.1 t γ.1) ^ Fintype.card Γ.Edge).trace := by
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [sigmaO_eq_chainPair_allOnesO]
  rw [hsum]
  ring

/-- **Theorem `T:directed_eulerian` (Vertex Adjacency Form)**: for `3 ≤ t`, `1 ≤ m`, spanning tree
`T`, and Eulerian orientation `O`,
`ec(Γ, O) = (1 / (m * t^g)) ∑_{γ ∈ M_t(O \ T.darts)} ε_t^{-σ_O(γ)} Tr(A_γ^m)`. -/
theorem ecDir_eq_trace_twistedVertexAdjMatrix (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] [DecidableEq Γ.E]
    (hm : 1 ≤ Fintype.card Γ.Edge) (T : Γ.SpanningTree) {O : Set Γ.E}
    (hO : IsEulerianOrientation Γ O) {t : ℕ} (ht : 3 ≤ t) :
    let _ : NeZero t := ⟨by omega⟩
    (ecDir Γ O : ℂ) =
      1 / ((Fintype.card Γ.Edge : ℂ) * (t : ℂ) ^ genus Γ) *
        ∑ γ : submodChain Γ (ZMod t) (O \ T.darts),
          rootPow t (-sigmaO Γ hO.1 t γ.1) *
            ((twistedVertexAdjMatrix Γ hO.1 t γ.1) ^ Fintype.card Γ.Edge).trace := by
  classical
  let _ : Fintype O := Fintype.ofFinite O
  let _ : NeZero t := ⟨by omega⟩
  dsimp only
  have ⟨hOr, hbal⟩ := (isEulerianOrientation_iff_balanced Γ O).mp hO
  have hall : allOnesO Γ hO.1 (ZMod t) ∈ Homology₁ Γ (ZMod t) :=
    allOnesO_mem_homology₁_of_balanced Γ hO.1 (ZMod t) hbal
  rw [ecDir_eq_closedWalkCountFull_div Γ hO.1 ht ℂ hm,
    closedWalkCountFull_eq_trace_sum Γ hO.1 T t hall hm]
  have hsum : (∑ γ : submodChain Γ (ZMod t) (O \ T.darts),
        rootPow t (-chainPair Γ hO.1 (ZMod t) γ.1 (allOnesO Γ hO.1 (ZMod t))) *
          ((twistedVertexAdjMatrix Γ hO.1 t γ.1) ^ Fintype.card Γ.Edge).trace) =
      ∑ γ : submodChain Γ (ZMod t) (O \ T.darts),
        rootPow t (-sigmaO Γ hO.1 t γ.1) *
          ((twistedVertexAdjMatrix Γ hO.1 t γ.1) ^ Fintype.card Γ.Edge).trace := by
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [sigmaO_eq_chainPair_allOnesO]
  rw [hsum]
  ring

end Papers.arxiv_2502_02915
