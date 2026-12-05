module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, Rahul Ilango, Bruno Loff,
   "Communication Complexity is NP-hard", arXiv:2507.10426, https://arxiv.org/abs/2507.10426.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10426.ProtocolUpperBound
public import Papers.arxiv_2507_10426.NPMembership
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Reductions and `NP`-Completeness (`main.tex:35-38, 58, 192-197`)

Proves the polynomial-time Karp reductions from `Cslib.Complexity.VertexCover` to
`OnePartitionProblem` and `CommComplexity`, completing the `NP`-hardness and `NP`-completeness
theorems of `arXiv:2507.10426`:

* `polyTimeReducible_VertexCover_OnePartitionProblem`, `OnePartitionProblem_npHard`, and
  `OnePartitionProblem_npComplete` (`main.tex:37, 58-62`): deciding `χ₁(f) ≤ k` given `(f, k)` is
  `NP`-complete.
* `polyTimeReducible_VertexCover_CommComplexity`, `CommComplexity_npHard`, and
  `CommComplexity_npComplete` (`main.tex:35-37, 192-197`): deciding `CC(f) ≤ k` given `(f, k)` is
  `NP`-hard and `NP`-complete.
* `completeGraph_fin3_nonvacuity_witness`: non-degenerate joint witness on `K₃` verifying
  intended-domain satisfiability across all definitions and headline theorems.
-/

public section

namespace Papers.arxiv_2507_10426

open Cslib Cslib.Communication Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Explicit `Fin` sum and product splittings -/

private def finSumSplit {a b : ℕ} : Fin (a + b) ≃ Fin a ⊕ Fin b where
  toFun k := if h : k.val < a then .inl ⟨k.val, h⟩ else .inr ⟨k.val - a, by omega⟩
  invFun
    | .inl i => ⟨i.val, by omega⟩
    | .inr j => ⟨a + j.val, by omega⟩
  left_inv k := by
    dsimp only
    split_ifs with h <;> ext <;> simp; omega
  right_inv s := by
    rcases s with i | j
    · simp [i.isLt]
    · have h : ¬a + j.val < a := by omega
      simp [h]

@[simp]
private theorem finSumSplit_apply {a b : ℕ} (k : Fin (a + b)) :
    finSumSplit k = if h : k.val < a then .inl ⟨k.val, h⟩ else .inr ⟨k.val - a, by omega⟩ := rfl

private def finMulSplit {a b : ℕ} (hb : 0 < b) : Fin (b * a) ≃ Fin a × Fin b where
  toFun k :=
    (⟨k.val / b, (Nat.div_lt_iff_lt_mul hb).mpr (k.isLt.trans_eq (Nat.mul_comm b a))⟩,
     ⟨k.val % b, Nat.mod_lt _ hb⟩)
  invFun p := ⟨b * p.1.val + p.2.val, by
    calc b * p.1.val + p.2.val
        < b * p.1.val + b := Nat.add_lt_add_left p.2.isLt _
      _ = b * (p.1.val + 1) := by ring
      _ ≤ b * a := Nat.mul_le_mul_left b (Nat.succ_le_of_lt p.1.isLt)⟩
  left_inv k := by
    ext; dsimp only; exact Nat.div_add_mod k.val b
  right_inv := fun ⟨i, j⟩ ↦ by
    ext <;> dsimp only
    · rw [Nat.mul_add_div hb, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

@[simp]
private theorem finMulSplit_apply {a b : ℕ} (hb : 0 < b) (k : Fin (b * a)) :
    finMulSplit hb k =
      (⟨k.val / b, (Nat.div_lt_iff_lt_mul hb).mpr (k.isLt.trans_eq (Nat.mul_comm b a))⟩,
       ⟨k.val % b, Nat.mod_lt _ hb⟩) := rfl

/-! ### Polynomial-time reductions from `VertexCover` (`main.tex:35-38, 58-62, 192-197`) -/

/-- Canonical `SimpleGraph (Fin n)` (`n = G.distinctVertices.length`) induced by an encoded
`G : Cslib.Complexity.Graph`. -/
public def finSimpleGraph (G : Graph) : SimpleGraph (Fin G.distinctVertices.length) :=
  G.induced.comap G.vertexEquiv

public instance instDecidableRelFinSimpleGraph (G : Graph) :
    DecidableRel (finSimpleGraph G).Adj := fun i j ↦
  decidable_of_iff
    (G.adjBool (G.distinctVertices.getD i.val 0) (G.distinctVertices.getD j.val 0) = true)
    (by
      rw [Graph.adjBool_eq_true_iff, finSimpleGraph, SimpleGraph.comap_adj, Graph.induced_adj,
        G.vertexEquiv_apply, G.vertexEquiv_apply])

/-- `minVertexCoverSize (finSimpleGraph G) = G.vertexCoverNum`. -/
public theorem minVertexCoverSize_finSimpleGraph (G : Graph) :
    minVertexCoverSize (finSimpleGraph G) = G.vertexCoverNum := by
  classical
  apply le_antisymm
  · obtain ⟨S, hS_cov, hS_card⟩ := G.vertexCoverNum_mem_VertexCover
    let S' : Finset (Fin G.distinctVertices.length) := S.map G.vertexEquiv.symm.toEmbedding
    have hcov' : (finSimpleGraph G).IsVertexCover (S' : Set _) := by
      intro i j hadj
      rw [finSimpleGraph, SimpleGraph.comap_adj] at hadj
      rcases hS_cov hadj with hi | hj
      · left; exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨_, hi, by simp⟩)
      · right; exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨_, hj, by simp⟩)
    have hle := hcov'.vertexCoverNum_le
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_map, hS_card] at hle
    rw [minVertexCoverSize_eq]
    exact ENat.toNat_le_of_le_natCast hle
  · obtain ⟨s, hs_card, hs_cov⟩ := (finSimpleGraph G).vertexCoverNum_exists
    let S' : Finset {v // v ∈ G.vertices} := s.toFinset.map G.vertexEquiv.toEmbedding
    have hcov' : G.induced.IsVertexCover (S' : Set _) := by
      intro u v hadj
      have hadj' : (finSimpleGraph G).Adj (G.vertexEquiv.symm u) (G.vertexEquiv.symm v) := by
        simpa [finSimpleGraph] using hadj
      rcases hs_cov hadj' with hu | hv
      · left; exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨_, Set.mem_toFinset.mpr hu, by simp⟩)
      · right; exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨_, Set.mem_toFinset.mpr hv, by simp⟩)
    have hmem : (⟨G, S'.card⟩ : VertexCoverInstance) ∈ VertexCover := ⟨S', hcov', rfl⟩
    have hle := G.vertexCoverNum_le_of_mem_VertexCover hmem
    have hcard_eq : S'.card = minVertexCoverSize (finSimpleGraph G) := by
      rw [← Set.coe_toFinset s, Set.encard_coe_eq_coe_finsetCard] at hs_card
      rw [minVertexCoverSize_eq]
      dsimp only [S']
      rw [Finset.card_map]
      simpa using congrArg ENat.toNat hs_card
    rwa [hcard_eq] at hle

/-- Exact bridge between `VertexCover` membership and
`minVertexCoverSize (finSimpleGraph x.graph)`. -/
public theorem mem_VertexCover_iff_minVertexCoverSize_le (x : VertexCoverInstance) :
    x ∈ VertexCover ↔
      x.k ≤ x.graph.distinctVertices.length ∧
        minVertexCoverSize (finSimpleGraph x.graph) ≤ x.k := by
  rcases x with ⟨G, k⟩
  rw [minVertexCoverSize_finSimpleGraph]
  constructor
  · intro hx
    have hk_le : k ≤ G.distinctVertices.length := by
      rw [Graph.length_distinctVertices]
      exact (mem_VertexCover_iff_exists_card_le.mp hx).1
    exact ⟨hk_le, Graph.vertexCoverNum_le_of_mem_VertexCover hx⟩
  · rintro ⟨hk_le, hvc_le⟩
    have hmem0 := G.vertexCoverNum_mem_VertexCover
    obtain ⟨S, hSV, hS, hcard⟩ := mem_VertexCover_iff.mp hmem0
    refine mem_VertexCover_iff_exists_card_le.mpr ⟨?_, S, hSV, hS, hcard.le.trans hvc_le⟩
    rwa [← Graph.length_distinctVertices]

/-- Canonical duplicate-free list of ordered edges `(i, j)` (`i < j < n`) of `finSimpleGraph G`. -/
public def orderedEdgeList (G : Graph) : List (ℕ × ℕ) :=
  let n := G.distinctVertices.length
  (List.range n).flatMap fun i ↦
    ((List.range n).filter fun j ↦
      decide (i < j) &&
        G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0)).map
      fun j ↦ (i, j)

@[local fun_prop]
private theorem computableInPolyTime_orderedEdgeList :
    ComputableInPolyTime orderedEdgeList encGraph (encList (encPair encUnary encUnary)) := by
  have hn : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.length) encGraph encUnary :=
    (length_list encNat).comp Graph.computableInPolyTime_distinctVertices
  let E1 := encPair encGraph encUnary
  let E2 := encPair E1 encUnary
  have e1 : ComputableInPolyTime id E1 E1 := id'
  have e2 : ComputableInPolyTime id E2 E2 := id'
  unfold orderedEdgeList
  apply flatMapWithInput (range.comp hn)
  have hfilt : ComputableInPolyTime
      (fun p : Graph × ℕ ↦ (List.range p.1.distinctVertices.length).filter fun j ↦
        decide (p.2 < j) &&
          p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD j 0))
      E1 (encList encUnary) := by
    apply filterWithInput (range.comp (hn.comp e1.fst'))
    have hlt := unary_lt.comp (e2.fst'.snd'.prod e2.snd')
    have hu := listGetDWithInput
      (Graph.computableInPolyTime_distinctVertices.comp e2.fst'.fst') e2.fst'.snd' 0
    have hv := listGetDWithInput
      (Graph.computableInPolyTime_distinctVertices.comp e2.fst'.fst') e2.snd' 0
    have hadj := Graph.computableInPolyTime_adjBool_comp e2.fst'.fst' hu hv
    exact bool_and' hlt hadj
  exact mapWithInput hfilt (e2.fst'.snd'.prod e2.snd')

private theorem mem_orderedEdgeList_iff {G : Graph} {p : ℕ × ℕ} :
    p ∈ orderedEdgeList G ↔
      ∃ (hi : p.1 < G.distinctVertices.length) (hj : p.2 < G.distinctVertices.length),
        p.1 < p.2 ∧ (finSimpleGraph G).Adj ⟨p.1, hi⟩ ⟨p.2, hj⟩ := by
  rcases p with ⟨i, j⟩
  simp only [orderedEdgeList, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi', j', ⟨hj', hij', hadj⟩, rfl, rfl⟩
    refine ⟨hi', hj', hij', ?_⟩
    simpa [finSimpleGraph, SimpleGraph.comap_adj, Graph.induced_adj, G.vertexEquiv_apply] using
      hadj
  · rintro ⟨hi, hj, hij, hadj⟩
    refine ⟨i, hi, j, ⟨hj, hij, ?_⟩, rfl, rfl⟩
    simpa [finSimpleGraph, SimpleGraph.comap_adj, Graph.induced_adj, G.vertexEquiv_apply] using
      hadj

private theorem nodup_orderedEdgeList (G : Graph) : (orderedEdgeList G).Nodup := by
  unfold orderedEdgeList
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ ((List.nodup_range.filter _)).map (fun _ _ h ↦ (Prod.mk.inj h).2), ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun i₁ _ i₂ _ hne ↦ ?_
  intro p hp₁ hp₂
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp₁
  obtain ⟨_, _, heq⟩ := List.mem_map.mp hp₂
  exact hne (Prod.mk.inj heq).1.symm

private theorem orderedEdgeList_fst_lt {G : Graph} {p : ℕ × ℕ} (hp : p ∈ orderedEdgeList G) :
    p.1 < G.distinctVertices.length := by
  obtain ⟨hi, _, _, _⟩ := mem_orderedEdgeList_iff.mp hp; exact hi

private theorem orderedEdgeList_snd_lt {G : Graph} {p : ℕ × ℕ} (hp : p ∈ orderedEdgeList G) :
    p.2 < G.distinctVertices.length := by
  obtain ⟨_, hj, _, _⟩ := mem_orderedEdgeList_iff.mp hp; exact hj

/-- Canonical bijection `Fin (orderedEdgeList G).length ≃ OrderedEdge (finSimpleGraph G)`. -/
public noncomputable def orderedEdgeListEquiv (G : Graph) :
    Fin (orderedEdgeList G).length ≃ OrderedEdge (finSimpleGraph G) :=
  ((nodup_orderedEdgeList G).getEquiv _).trans
    (Equiv.ofBijective
      (fun x ↦
        ⟨⟨x.1.1, orderedEdgeList_fst_lt x.2⟩,
         ⟨x.1.2, orderedEdgeList_snd_lt x.2⟩,
         by obtain ⟨_, _, hlt, _⟩ := mem_orderedEdgeList_iff.mp x.2; exact hlt,
         by obtain ⟨_, _, _, hadj⟩ := mem_orderedEdgeList_iff.mp x.2; exact hadj⟩)
      ⟨fun ⟨⟨u₁, v₁⟩, _⟩ ⟨⟨u₂, v₂⟩, _⟩ h ↦ by
        have h1 := congrArg (fun e ↦ e.fst.val) h
        have h2 := congrArg (fun e ↦ e.snd.val) h
        exact Subtype.ext (Prod.ext h1 h2),
       fun e ↦ ⟨⟨(e.fst.val, e.snd.val),
        mem_orderedEdgeList_iff.mpr ⟨e.fst.isLt, e.snd.isLt, e.lt, e.adj⟩⟩, by ext <;> rfl⟩⟩)

public theorem card_orderedEdge_finSimpleGraph (G : Graph) :
    Fintype.card (OrderedEdge (finSimpleGraph G)) = (orderedEdgeList G).length :=
  (Fintype.card_congr (orderedEdgeListEquiv G).symm).trans (Fintype.card_fin _)

public theorem orderedEdgeListEquiv_vals (G : Graph) (idx : Fin (orderedEdgeList G).length) :
    (orderedEdgeListEquiv G idx).fst.val = ((orderedEdgeList G).getD idx.val (0, 0)).1 ∧
      (orderedEdgeListEquiv G idx).snd.val = ((orderedEdgeList G).getD idx.val (0, 0)).2 := by
  dsimp only [orderedEdgeListEquiv, Equiv.trans_apply, Equiv.ofBijective, List.Nodup.getEquiv]
  simp [List.getD_eq_getElem?_getD]

/-- Executable `ℕ`-indexed `edgeBottomEntry` (`4 × 5` bottom submatrix). -/
public def edgeBottomEntryNat (er ec : ℕ) : Bool :=
  (decide (er = 0) && (decide (ec = 0) || decide (ec = 2) || decide (ec = 4))) ||
    (decide (er = 1) && (decide (ec = 0) || decide (ec = 3) || decide (ec = 4))) ||
    (decide (er = 2) && (decide (ec = 1) || decide (ec = 2) || decide (ec = 4))) ||
    (decide (er = 3) && (decide (ec = 1) || decide (ec = 3) || decide (ec = 4)))

private theorem edgeBottomEntryNat_eq (er : Fin 4) (ec : Fin 5) :
    edgeBottomEntryNat er.val ec.val = edgeBottomEntry er ec := by
  fin_cases er <;> fin_cases ec <;> rfl

/-- Executable `ℕ`-indexed entry function of `f_G` on `(2n + 4|E|) × (n + 5|E|)`. -/
public def graphEntryNat (n : ℕ) (edges : List (ℕ × ℕ)) (r c : ℕ) : Bool :=
  if decide (r < 2 * n) then
    let v := r / 2
    let b := r % 2
    if decide (c < n) then
      decide (v = c)
    else
      let eIdx := (c - n) / 5
      let ec := (c - n) % 5
      let uv := edges.getD eIdx (0, 0)
      (decide (v = uv.1) &&
          ((decide (b = 0) && decide (ec = 0)) || (decide (b = 1) && decide (ec = 1)))) ||
        (decide (v = uv.2) &&
          ((decide (b = 0) && decide (ec = 2)) || (decide (b = 1) && decide (ec = 3))))
  else
    if decide (c < n) then
      false
    else
      let eIdx₁ := (r - 2 * n) / 4
      let er := (r - 2 * n) % 4
      let eIdx₂ := (c - n) / 5
      let ec := (c - n) % 5
      decide (eIdx₁ = eIdx₂) && edgeBottomEntryNat er ec

private theorem computableInPolyTime_graphEntryNat :
    ComputableInPolyTime
      (fun p : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ graphEntryNat p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary)
        encUnary) encBool := by
  let EG :=
    encPair (encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary) encUnary
  have eg : ComputableInPolyTime id EG EG := id'
  have hn := eg.fst'.fst'.fst'
  have hedges := eg.fst'.fst'.snd'
  have hr := eg.fst'.snd'
  have hc := eg.snd'
  have h2n := unary_mul' (const 2) hn
  have hr_lt := unary_lt.comp (hr.prod h2n)
  have hc_lt := unary_lt.comp (hc.prod hn)
  have hv := unary_div' hr (const 2)
  have hb := unary_mod' hr (const 2)
  have heIdx := unary_div' (unary_sub' hc hn) (const 5)
  have hec := unary_mod' (unary_sub' hc hn) (const 5)
  have huv := listGetDWithInput hedges heIdx (0, 0)
  have htop_edge :=
    bool_or'
      (bool_and' (hv.decide_eq' huv.fst')
        (bool_or' (bool_and' (hb.decide_eq' (const 0)) (hec.decide_eq' (const 0)))
          (bool_and' (hb.decide_eq' (const 1)) (hec.decide_eq' (const 1)))))
      (bool_and' (hv.decide_eq' huv.snd')
        (bool_or' (bool_and' (hb.decide_eq' (const 0)) (hec.decide_eq' (const 2)))
          (bool_and' (hb.decide_eq' (const 1)) (hec.decide_eq' (const 3)))))
  have heIdx1 := unary_div' (unary_sub' hr h2n) (const 4)
  have her := unary_mod' (unary_sub' hr h2n) (const 4)
  have hbot_entry : ComputableInPolyTime
      (fun p : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦
        edgeBottomEntryNat ((p.1.2 - 2 * p.1.1.1) % 4) ((p.2 - p.1.1.1) % 5))
      EG encBool := by
    unfold edgeBottomEntryNat
    exact bool_or'
      (bool_or'
        (bool_or'
          (bool_and' (her.decide_eq' (const 0))
            (bool_or' (bool_or' (hec.decide_eq' (const 0)) (hec.decide_eq' (const 2)))
              (hec.decide_eq' (const 4))))
          (bool_and' (her.decide_eq' (const 1))
            (bool_or' (bool_or' (hec.decide_eq' (const 0)) (hec.decide_eq' (const 3)))
              (hec.decide_eq' (const 4)))))
        (bool_and' (her.decide_eq' (const 2))
          (bool_or' (bool_or' (hec.decide_eq' (const 1)) (hec.decide_eq' (const 2)))
            (hec.decide_eq' (const 4)))))
      (bool_and' (her.decide_eq' (const 3))
        (bool_or' (bool_or' (hec.decide_eq' (const 1)) (hec.decide_eq' (const 3)))
          (hec.decide_eq' (const 4))))
  unfold graphEntryNat
  exact hr_lt.ite (hc_lt.ite (hv.decide_eq' hc) htop_edge)
    (hc_lt.ite (const false) (bool_and' (heIdx1.decide_eq' heIdx) hbot_entry))

/-- Row index equivalence `Fin (2 * n + 4 * m) ≃ GraphRow (finSimpleGraph G)`. -/
private noncomputable def graphRowFinEquiv (G : Graph) :
    Fin (2 * G.distinctVertices.length + 4 * (orderedEdgeList G).length) ≃
      GraphRow (finSimpleGraph G) :=
  finSumSplit.trans
    (Equiv.sumCongr (finMulSplit (by decide))
      ((finMulSplit (by decide)).trans (Equiv.prodCongr (orderedEdgeListEquiv G) (Equiv.refl _))))

/-- Column index equivalence `Fin (n + 5 * m) ≃ GraphCol (finSimpleGraph G)`. -/
private noncomputable def graphColFinEquiv (G : Graph) :
    Fin (G.distinctVertices.length + 5 * (orderedEdgeList G).length) ≃
      GraphCol (finSimpleGraph G) :=
  finSumSplit.trans
    (Equiv.sumCongr (Equiv.refl _)
      ((finMulSplit (by decide)).trans (Equiv.prodCongr (orderedEdgeListEquiv G) (Equiv.refl _))))

private theorem graphEntryNat_eq_graphMatrix (G : Graph)
    (r : Fin (2 * G.distinctVertices.length + 4 * (orderedEdgeList G).length))
    (c : Fin (G.distinctVertices.length + 5 * (orderedEdgeList G).length)) :
    graphEntryNat G.distinctVertices.length (orderedEdgeList G) r.val c.val =
      graphMatrix (finSimpleGraph G) (graphRowFinEquiv G r) (graphColFinEquiv G c) := by
  unfold graphEntryNat graphRowFinEquiv graphColFinEquiv
  simp only [Equiv.trans_apply, finSumSplit_apply, Equiv.sumCongr_apply]
  by_cases hr : r.val < 2 * G.distinctVertices.length <;>
    by_cases hc : c.val < G.distinctVertices.length
  · simp [hr, hc]
  · simp only [hr, hc, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
      Sum.map_inl, Sum.map_inr, Equiv.trans_apply, finMulSplit_apply, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.refl_apply, graphMatrix_inl_inr]
    have hc_div : (c.val - G.distinctVertices.length) / 5 < (orderedEdgeList G).length :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by have := c.isLt; omega)
    have hvals := orderedEdgeListEquiv_vals G ⟨(c.val - G.distinctVertices.length) / 5, hc_div⟩
    rw [← hvals.1, ← hvals.2]
    rfl
  · simp [hr, hc]
  · simp only [hr, hc, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
      Sum.map_inr, Equiv.trans_apply, finMulSplit_apply, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.refl_apply, graphMatrix_inr_inr]
    have hr_div : (r.val - 2 * G.distinctVertices.length) / 4 < (orderedEdgeList G).length :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by have := r.isLt; omega)
    have hc_div : (c.val - G.distinctVertices.length) / 5 < (orderedEdgeList G).length :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by have := c.isLt; omega)
    have hinj := (orderedEdgeListEquiv G).injective.eq_iff
      (a := ⟨(r.val - 2 * G.distinctVertices.length) / 4, hr_div⟩)
      (b := ⟨(c.val - G.distinctVertices.length) / 5, hc_div⟩)
    simp only [hinj, Fin.mk.injEq, ← edgeBottomEntryNat_eq]

/-- Fixed NO-instance for `OnePartitionProblem` (`1 × 1` `[true]` with `k = 0`: `χ₁ = 1 ≰ 0`). -/
public def noInstanceOnePartition : CommMatrixInstance :=
  ⟨1, 1, fun _ _ ↦ true, 0⟩

private theorem not_mem_noInstanceOnePartition :
    noInstanceOnePartition ∉ OnePartitionProblem := by
  intro h
  obtain ⟨C, hC⟩ := onePartitionNumber_le_iff.mp h
  obtain ⟨w, _, _⟩ := (isDisjointOnePartition_iff.mp hC).2.2 ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  exact w.elim0

/-- Polynomial-time reduction from `VertexCover` to `OnePartitionProblem` (`main.tex:37, 58-62`). -/
public def toOnePartition (x : VertexCoverInstance) : CommMatrixInstance :=
  let n := x.graph.distinctVertices.length
  let kCap := Cslib.BitString.boundedBinaryValue n (encNat x.k).reverse
  if decide (kCap = x.k) then
    let edges := orderedEdgeList x.graph
    let m := edges.length
    ⟨2 * n + 4 * m, n + 5 * m, fun r c ↦ graphEntryNat n edges r.val c.val, n + 4 * m + kCap⟩
  else
    noInstanceOnePartition

public theorem toOnePartition_mem_iff (x : VertexCoverInstance) :
    x ∈ VertexCover ↔ toOnePartition x ∈ OnePartitionProblem := by
  have hkCap_eq : Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
      (encNat x.k).reverse = min x.graph.distinctVertices.length x.k := by
    rw [encNat_apply, Cslib.BitString.boundedBinaryValue_eq,
      Cslib.BitString.binaryValue_reverse_bits]
  rw [mem_VertexCover_iff_minVertexCoverSize_le]
  unfold toOnePartition
  by_cases hk : x.k ≤ x.graph.distinctVertices.length
  · have hcap : Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
        (encNat x.k).reverse = x.k := by rw [hkCap_eq, min_eq_right hk]
    simp only [hcap, decide_true, ↓reduceIte, hk, true_and, mem_OnePartitionProblem_iff]
    have hmat : (fun r c ↦ graphEntryNat x.graph.distinctVertices.length
          (orderedEdgeList x.graph) r.val c.val) =
        fun r c ↦ graphMatrix (finSimpleGraph x.graph)
          (graphRowFinEquiv x.graph r) (graphColFinEquiv x.graph c) :=
      funext fun r ↦ funext fun c ↦ graphEntryNat_eq_graphMatrix x.graph r c
    rw [hmat, onePartitionNumber_comap_equiv, onePartitionNumber_graphMatrix_eq,
      card_orderedEdge_finSimpleGraph]
    rw [ENat.natCast_le_natCast]
    omega
  · have hcap : Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
        (encNat x.k).reverse ≠ x.k := by rw [hkCap_eq]; omega
    simp only [decide_eq_true_eq, hcap, ↓reduceIte, hk, false_and, false_iff]
    exact not_mem_noInstanceOnePartition

public theorem polyTimeReducible_VertexCover_OnePartitionProblem :
    PolyTimeReducible encVertexCoverInstance encCommMatrixInstance
      VertexCover OnePartitionProblem := by
  refine ⟨toOnePartition, ?_, toOnePartition_mem_iff⟩
  have hG : ComputableInPolyTime VertexCoverInstance.graph encVertexCoverInstance encGraph :=
    by fun_prop
  have hkBin : ComputableInPolyTime VertexCoverInstance.k encVertexCoverInstance encNat :=
    by fun_prop
  have hn : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hkCap : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length (encNat x.k).reverse)
      encVertexCoverInstance encUnary :=
    bitsBoundedBinaryValueWithInput hn (bitsReverse.comp (encoding_comp hkBin))
  have hedges : ComputableInPolyTime (fun x : VertexCoverInstance ↦ orderedEdgeList x.graph)
      encVertexCoverInstance (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_orderedEdgeList.comp hG
  have hm : ComputableInPolyTime (fun x : VertexCoverInstance ↦ (orderedEdgeList x.graph).length)
      encVertexCoverInstance encUnary :=
    (length_list (encPair encUnary encUnary)).comp hedges
  have hrows : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        2 * x.graph.distinctVertices.length + 4 * (orderedEdgeList x.graph).length)
      encVertexCoverInstance encUnary :=
    unary_add' (unary_mul' (const 2) hn) (unary_mul' (const 4) hm)
  have hcols : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        x.graph.distinctVertices.length + 5 * (orderedEdgeList x.graph).length)
      encVertexCoverInstance encUnary :=
    unary_add' hn (unary_mul' (const 5) hm)
  have hkOut : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        x.graph.distinctVertices.length + 4 * (orderedEdgeList x.graph).length +
          Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length (encNat x.k).reverse)
      encVertexCoverInstance encNat :=
    unary_to_binary.comp (unary_add' (unary_add' hn (unary_mul' (const 4) hm)) hkCap)
  let EP := encPair (encPair encVertexCoverInstance encUnary) encUnary
  have ep : ComputableInPolyTime id EP EP := id'
  have hentry : ComputableInPolyTime
      (fun p : (VertexCoverInstance × ℕ) × ℕ ↦
        graphEntryNat p.1.1.graph.distinctVertices.length (orderedEdgeList p.1.1.graph)
          p.1.2 p.2)
      EP encBool :=
    computableInPolyTime_graphEntryNat.comp
      ((((hn.comp ep.fst'.fst').prod (hedges.comp ep.fst'.fst')).prod ep.fst'.snd').prod ep.snd')
  have hyes := computableInPolyTime_mkCommMatrixInstance
    (entryFn := fun x r c ↦
      graphEntryNat x.graph.distinctVertices.length (orderedEdgeList x.graph) r c)
    hrows hcols hentry hkOut
  have hno : ComputableInPolyTime (fun _ : VertexCoverInstance ↦ noInstanceOnePartition)
      encVertexCoverInstance encCommMatrixInstance := const noInstanceOnePartition
  unfold toOnePartition
  exact ((unary_to_binary.comp hkCap).decide_eq' hkBin).ite hyes hno

/-- **`OnePartitionProblem` is `NP`-hard (`main.tex:37, 58-62`).** -/
public theorem OnePartitionProblem_npHard : NPHard encCommMatrixInstance OnePartitionProblem :=
  VertexCover_npHard.trans polyTimeReducible_VertexCover_OnePartitionProblem

/-- **`OnePartitionProblem` is `NP`-complete (`main.tex:37, 58-62`).** -/
public theorem OnePartitionProblem_npComplete :
    NPComplete encCommMatrixInstance OnePartitionProblem :=
  ⟨OnePartitionProblem_mem_NP, OnePartitionProblem_npHard⟩

/-! ### Polynomial-time reduction to `CommComplexity` and `NP`-completeness (`main.tex:35-37,
  192-197`) -/

/-- Executable `ℕ`-indexed entry function of `repairedPaddedGraphMatrix` on
`(2n + 4|E| + d) × (n + 5|E| + d)`. -/
public def repairedPaddedEntryNat (n : ℕ) (edges : List (ℕ × ℕ)) (d₀ : ℕ) (r c : ℕ) : Bool :=
  let m := edges.length
  if decide (r < 2 * n + 4 * m) then
    if decide (c < n + 5 * m) then graphEntryNat n edges r c else false
  else
    if decide (c < n + 5 * m) then false
    else
      let i := r - (2 * n + 4 * m)
      let j := c - (n + 5 * m)
      decide (i = j) || (decide (d₀ ≤ i) && decide (j = 0))

/-- Fixed NO-instance for `CommComplexity` (`2 × 2` `Id₂` with `k = 0`: `CC(Id₂) ≥ 1 ≰ 0`). -/
public def noInstanceComm : CommMatrixInstance :=
  ⟨2, 2, identityMatrix 2, 0⟩

private theorem not_mem_noInstanceComm : noInstanceComm ∉ CommComplexity := by
  intro h
  have hnc : IsNonConstantMatrix (identityMatrix 2) :=
    isNonConstantMatrix_iff.mpr ⟨⟨0, 0, rfl⟩, ⟨0, 1, rfl⟩⟩
  have h1 := one_le_communicationComplexity_of_isNonConstantMatrix hnc
  have hle : (1 : ℕ∞) ≤ (0 : ℕ) := h1.trans h
  norm_num at hle

/-- Polynomial-time reduction from `VertexCover` to `CommComplexity`
(`main.tex:144-160, 192-197`). -/
public def toCommComplexity (x : VertexCoverInstance) : CommMatrixInstance :=
  let n := x.graph.distinctVertices.length
  let kCap := Cslib.BitString.boundedBinaryValue n (encNat x.k).reverse
  if decide (kCap = x.k) then
    let edges := orderedEdgeList x.graph
    let m := edges.length
    let ℓ := repairedPadExp n m kCap
    let d₀ := repairedPadLeft n m kCap
    let d := repairedPadDim n m kCap
    ⟨2 * n + 4 * m + d, n + 5 * m + d,
      fun r c ↦ repairedPaddedEntryNat n edges d₀ r.val c.val, ℓ + 2⟩
  else
    noInstanceComm

public theorem toCommComplexity_mem_iff (x : VertexCoverInstance) :
    x ∈ VertexCover ↔ toCommComplexity x ∈ CommComplexity := by
  have hkCap_eq : Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
      (encNat x.k).reverse = min x.graph.distinctVertices.length x.k := by
    rw [encNat_apply, Cslib.BitString.boundedBinaryValue_eq,
      Cslib.BitString.binaryValue_reverse_bits]
  rw [mem_VertexCover_iff_minVertexCoverSize_le]
  unfold toCommComplexity
  by_cases hk : x.k ≤ x.graph.distinctVertices.length
  · have hcap : Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
        (encNat x.k).reverse = x.k := by rw [hkCap_eq, min_eq_right hk]
    have hgen : ∀ k' : ℕ,
        communicationComplexity
          (fun (r : Fin (2 * x.graph.distinctVertices.length +
                4 * (orderedEdgeList x.graph).length +
                repairedPadDim x.graph.distinctVertices.length
                  (orderedEdgeList x.graph).length k'))
              (c : Fin (x.graph.distinctVertices.length +
                5 * (orderedEdgeList x.graph).length +
                repairedPadDim x.graph.distinctVertices.length
                  (orderedEdgeList x.graph).length k')) ↦
            repairedPaddedEntryNat x.graph.distinctVertices.length (orderedEdgeList x.graph)
              (repairedPadLeft x.graph.distinctVertices.length
                (orderedEdgeList x.graph).length k')
              r.val c.val) ≤
          (repairedPadExp x.graph.distinctVertices.length
            (orderedEdgeList x.graph).length k' + 2 : ℕ) ↔
        minVertexCoverSize (finSimpleGraph x.graph) ≤ k' := by
      intro k'
      have hm_eq : Fintype.card (OrderedEdge (finSimpleGraph x.graph)) =
          (orderedEdgeList x.graph).length :=
        card_orderedEdge_finSimpleGraph x.graph
      let eRow : Fin (2 * x.graph.distinctVertices.length + 4 * (orderedEdgeList x.graph).length +
            repairedPadDim x.graph.distinctVertices.length (orderedEdgeList x.graph).length k') ≃
          GraphRow (finSimpleGraph x.graph) ⊕
            Fin (repairedPadDim x.graph.distinctVertices.length
              (Fintype.card (OrderedEdge (finSimpleGraph x.graph))) k') :=
        finSumSplit.trans (Equiv.sumCongr (graphRowFinEquiv x.graph) (finCongr (by rw [hm_eq])))
      let eCol : Fin (x.graph.distinctVertices.length + 5 * (orderedEdgeList x.graph).length +
            repairedPadDim x.graph.distinctVertices.length (orderedEdgeList x.graph).length k') ≃
          GraphCol (finSimpleGraph x.graph) ⊕
            Fin (repairedPadDim x.graph.distinctVertices.length
              (Fintype.card (OrderedEdge (finSimpleGraph x.graph))) k') :=
        finSumSplit.trans (Equiv.sumCongr (graphColFinEquiv x.graph) (finCongr (by rw [hm_eq])))
      have hmat :
          (fun r c ↦
            repairedPaddedEntryNat x.graph.distinctVertices.length (orderedEdgeList x.graph)
              (repairedPadLeft x.graph.distinctVertices.length
                (orderedEdgeList x.graph).length k')
              r.val c.val) =
          fun r c ↦ repairedPaddedGraphMatrix (finSimpleGraph x.graph) k' (eRow r) (eCol c) := by
        funext r c
        simp only [eRow, eCol, Equiv.trans_apply, finSumSplit_apply, Equiv.sumCongr_apply]
        by_cases hr :
            r.val < 2 * x.graph.distinctVertices.length + 4 * (orderedEdgeList x.graph).length <;>
          by_cases hc :
            c.val < x.graph.distinctVertices.length + 5 * (orderedEdgeList x.graph).length
        · have h1 := graphEntryNat_eq_graphMatrix x.graph ⟨r.val, hr⟩ ⟨c.val, hc⟩
          simpa [repairedPaddedEntryNat, hr, hc] using h1
        · simp [repairedPaddedEntryNat, hr, hc]
        · simp [repairedPaddedEntryNat, hr, hc]
        · simp [repairedPaddedEntryNat, hr, hc, pinnedIdentityMatrix_eq_decide, Fin.ext_iff,
            hm_eq]
      have hexp_eq :
          repairedPadExp x.graph.distinctVertices.length (orderedEdgeList x.graph).length k' =
            repairedPadExp x.graph.distinctVertices.length
              (Fintype.card (OrderedEdge (finSimpleGraph x.graph))) k' := by
        rw [hm_eq]
      rw [hmat, communicationComplexity_comap_equiv, hexp_eq]
      exact (minVertexCoverSize_le_iff_communicationComplexity_repairedPaddedGraphMatrix_le
        (finSimpleGraph x.graph) k').symm
    dsimp only
    simp only [decide_eq_true hcap, ↓reduceIte, mem_CommComplexity_iff]
    rw [hgen, hcap, and_iff_right hk]
  · have hcap : Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
        (encNat x.k).reverse ≠ x.k := by rw [hkCap_eq]; omega
    simp only [decide_eq_true_eq, hcap, ↓reduceIte, hk, false_and, false_iff]
    exact not_mem_noInstanceComm

private theorem polyTime_congr {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB) (heq : ∀ x, f x = g x) :
    ComputableInPolyTime g encA encB :=
  funext heq ▸ hf

private abbrev encPadTriple : ((ℕ × ℕ) × ℕ) ↪ List Bool :=
  encPair (encPair encUnary encUnary) encUnary

private theorem computableInPolyTime_repairedPadBase :
    ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ t.1.1 + 2 * t.1.2 + t.2)
      encPadTriple encUnary := by
  have et : ComputableInPolyTime id encPadTriple encPadTriple := id'
  exact polyTime_congr
    (unary_add' (unary_add' et.fst'.fst' (unary_mul' (const 2) et.fst'.snd')) et.snd')
    fun _ ↦ rfl

private theorem computableInPolyTime_repairedPadExp :
    ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ repairedPadExp t.1.1 t.1.2 t.2)
      encPadTriple encUnary :=
  polyTime_congr
    ((unary_clog_const 2).comp (unary_add' computableInPolyTime_repairedPadBase (const 1)))
    fun _ ↦ rfl

private theorem computableInPolyTime_repairedPadPow :
    ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ 2 ^ repairedPadExp t.1.1 t.1.2 t.2)
      encPadTriple encUnary :=
  unary_pow_clog_const (unary_add' computableInPolyTime_repairedPadBase (const 1)) 2 2

private theorem computableInPolyTime_repairedPadLeft :
    ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ repairedPadLeft t.1.1 t.1.2 t.2)
      encPadTriple encUnary :=
  unary_sub' computableInPolyTime_repairedPadPow computableInPolyTime_repairedPadBase

private theorem computableInPolyTime_repairedPadRight :
    ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ repairedPadRight t.1.1 t.1.2 t.2)
      encPadTriple encUnary := by
  have et : ComputableInPolyTime id encPadTriple encPadTriple := id'
  have h2m : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ 2 * t.1.2) encPadTriple encUnary :=
    polyTime_congr (unary_mul' (const 2) et.fst'.snd') fun _ ↦ rfl
  exact unary_sub' computableInPolyTime_repairedPadPow h2m

private theorem computableInPolyTime_repairedPadDim :
    ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ ↦ repairedPadDim t.1.1 t.1.2 t.2)
      encPadTriple encUnary :=
  unary_add' computableInPolyTime_repairedPadLeft computableInPolyTime_repairedPadRight

private abbrev encCommParams : ((ℕ × List (ℕ × ℕ)) × ℕ) ↪ List Bool :=
  encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary

private def mkCommFromParams (q : (ℕ × List (ℕ × ℕ)) × ℕ) : CommMatrixInstance :=
  let n := q.1.1
  let edges := q.1.2
  let kCap := q.2
  let m := edges.length
  let ℓ := repairedPadExp n m kCap
  let d₀ := repairedPadLeft n m kCap
  let d := repairedPadDim n m kCap
  ⟨2 * n + 4 * m + d, n + 5 * m + d,
    fun r c ↦ repairedPaddedEntryNat n edges d₀ r.val c.val, ℓ + 2⟩

private theorem computableInPolyTime_repairedPaddedEntryOnParams :
    ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ ↦
        repairedPaddedEntryNat p.1.1.1.1 p.1.1.1.2
          (repairedPadLeft p.1.1.1.1 p.1.1.1.2.length p.1.1.2) p.1.2 p.2)
      (encPair (encPair encCommParams encUnary) encUnary) encBool := by
  let EP := encPair (encPair encCommParams encUnary) encUnary
  have ep : ComputableInPolyTime id EP EP := id'
  have pq := ep.fst'.fst'
  have pn : ComputableInPolyTime (fun p : (((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ ↦ p.1.1.1.1)
      EP encUnary := polyTime_congr pq.fst'.fst' fun _ ↦ rfl
  have pedges : ComputableInPolyTime (fun p : (((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ ↦ p.1.1.1.2)
      EP (encList (encPair encUnary encUnary)) := polyTime_congr pq.fst'.snd' fun _ ↦ rfl
  have pk : ComputableInPolyTime (fun p : (((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ ↦ p.1.1.2)
      EP encUnary := polyTime_congr pq.snd' fun _ ↦ rfl
  have pm : ComputableInPolyTime (fun p : (((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ ↦ p.1.1.1.2.length)
      EP encUnary :=
    polyTime_congr ((length_list (encPair encUnary encUnary)).comp pedges) fun _ ↦ rfl
  have pr : ComputableInPolyTime (fun p : (((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ ↦ p.1.2)
      EP encUnary := polyTime_congr ep.fst'.snd' fun _ ↦ rfl
  have pc : ComputableInPolyTime (fun p : (((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ ↦ p.2)
      EP encUnary := polyTime_congr ep.snd' fun _ ↦ rfl
  have pd0 : ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ ↦
        repairedPadLeft p.1.1.1.1 p.1.1.1.2.length p.1.1.2)
      EP encUnary :=
    polyTime_congr (computableInPolyTime_repairedPadLeft.comp ((pn.prod pm).prod pk))
      fun _ ↦ rfl
  have hrB := unary_add' (unary_mul' (const 2) pn) (unary_mul' (const 4) pm)
  have hcB := unary_add' pn (unary_mul' (const 5) pm)
  have hltR := unary_lt' pr hrB
  have hltC := unary_lt' pc hcB
  have hge : ComputableInPolyTime
      (fun p : (((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ ↦
        graphEntryNat p.1.1.1.1 p.1.1.1.2 p.1.2 p.2)
      EP encBool :=
    polyTime_congr (computableInPolyTime_graphEntryNat.comp (((pn.prod pedges).prod pr).prod pc))
      fun _ ↦ rfl
  have hi := unary_sub' pr hrB
  have hj := unary_sub' pc hcB
  have hpin := bool_or' (hi.decide_eq' hj)
    (bool_and' (unary_le' pd0 hi) (hj.decide_eq' (const 0)))
  exact hltR.ite (hltC.ite hge (const false)) (hltC.ite (const false) hpin)

private theorem computableInPolyTime_mkCommFromParams :
    ComputableInPolyTime mkCommFromParams encCommParams encCommMatrixInstance := by
  have eqv : ComputableInPolyTime id encCommParams encCommParams := id'
  have qn : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × ℕ ↦ q.1.1)
      encCommParams encUnary := polyTime_congr eqv.fst'.fst' fun _ ↦ rfl
  have qedges : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × ℕ ↦ q.1.2)
      encCommParams (encList (encPair encUnary encUnary)) :=
    polyTime_congr eqv.fst'.snd' fun _ ↦ rfl
  have qk : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × ℕ ↦ q.2)
      encCommParams encUnary := polyTime_congr eqv.snd' fun _ ↦ rfl
  have qm : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × ℕ ↦ q.1.2.length)
      encCommParams encUnary :=
    polyTime_congr ((length_list (encPair encUnary encUnary)).comp qedges) fun _ ↦ rfl
  have qtriple := (qn.prod qm).prod qk
  have qℓ : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × ℕ)) × ℕ ↦ repairedPadExp q.1.1 q.1.2.length q.2)
      encCommParams encUnary :=
    polyTime_congr (computableInPolyTime_repairedPadExp.comp qtriple) fun _ ↦ rfl
  have qd : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × ℕ)) × ℕ ↦ repairedPadDim q.1.1 q.1.2.length q.2)
      encCommParams encUnary :=
    polyTime_congr (computableInPolyTime_repairedPadDim.comp qtriple) fun _ ↦ rfl
  have qrows := unary_add' (unary_add' (unary_mul' (const 2) qn) (unary_mul' (const 4) qm)) qd
  have qcols := unary_add' (unary_add' qn (unary_mul' (const 5) qm)) qd
  have qkOut : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × ℕ)) × ℕ ↦ repairedPadExp q.1.1 q.1.2.length q.2 + 2)
      encCommParams encNat :=
    polyTime_congr (unary_to_binary.comp (unary_add' qℓ (const 2))) fun _ ↦ rfl
  unfold mkCommFromParams
  exact computableInPolyTime_mkCommMatrixInstance qrows qcols
    computableInPolyTime_repairedPaddedEntryOnParams qkOut

public theorem polyTimeReducible_VertexCover_CommComplexity :
    PolyTimeReducible encVertexCoverInstance encCommMatrixInstance
      VertexCover CommComplexity := by
  refine ⟨toCommComplexity, ?_, toCommComplexity_mem_iff⟩
  have hG : ComputableInPolyTime VertexCoverInstance.graph encVertexCoverInstance encGraph :=
    by fun_prop
  have hkBin : ComputableInPolyTime VertexCoverInstance.k encVertexCoverInstance encNat :=
    by fun_prop
  have hn : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary :=
    polyTime_congr ((length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG))
      fun _ ↦ rfl
  have hkCap : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length (encNat x.k).reverse)
      encVertexCoverInstance encUnary :=
    polyTime_congr (bitsBoundedBinaryValueWithInput hn (bitsReverse.comp (encoding_comp hkBin)))
      fun _ ↦ rfl
  have hedges : ComputableInPolyTime (fun x : VertexCoverInstance ↦ orderedEdgeList x.graph)
      encVertexCoverInstance (encList (encPair encUnary encUnary)) :=
    polyTime_congr (computableInPolyTime_orderedEdgeList.comp hG) fun _ ↦ rfl
  have hyes := computableInPolyTime_mkCommFromParams.comp ((hn.prod hedges).prod hkCap)
  have hno : ComputableInPolyTime (fun _ : VertexCoverInstance ↦ noInstanceComm)
      encVertexCoverInstance encCommMatrixInstance := const noInstanceComm
  have hcond : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        decide (Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
          (encNat x.k).reverse = x.k))
      encVertexCoverInstance encBool :=
    polyTime_congr ((unary_to_binary.comp hkCap).decide_eq' hkBin) fun _ ↦ rfl
  exact polyTime_congr (hcond.ite hyes hno) fun x ↦ by
    unfold toCommComplexity mkCommFromParams
    rfl

/-- **Headline Theorem (`main.tex:35, 192-197`):** deciding `CC(f) ≤ k` given a communication
matrix `f` and number `k` is **`NP`-hard**. -/
public theorem CommComplexity_npHard : NPHard encCommMatrixInstance CommComplexity :=
  VertexCover_npHard.trans polyTimeReducible_VertexCover_CommComplexity

/-- **Headline Theorem (`main.tex:35-37, 192-197`):** deciding `CC(f) ≤ k` given a communication
matrix `f` and number `k` is **`NP`-complete**. -/
public theorem CommComplexity_npComplete : NPComplete encCommMatrixInstance CommComplexity :=
  ⟨CommComplexity_mem_NP, CommComplexity_npHard⟩

/-! ### Non-Degenerate Joint Witnesses on Intended-Domain Graphs (`K₃`) -/

/-- Non-degenerate joint witness on `K₃` (`n = 3, |E| = 3, κ(K₃) = 2`): verifies that `f_{K₃}` and
its padded reductions instantiate all definitions and theorems on a non-trivial multi-edge graph
with `χ₁(f_{K₃}) = 17`, `CC(f_{K₃}^*(2)) = 6` (`k = 2`), and `CC(f_{K₃}^*(1)) ≥ 7` (`k = 1`). -/
public theorem completeGraph_fin3_nonvacuity_witness :
    let G := SimpleGraph.completeGraph (Fin 3)
    Fintype.card (OrderedEdge G) = 3 ∧
      minVertexCoverSize G = 2 ∧
      onePartitionNumber (graphMatrix G) = 17 ∧
      communicationComplexity (graphMatrix G) ≤ 6 ∧
      communicationComplexity (repairedPaddedGraphMatrix G 2) = 6 ∧
      (7 : ℕ∞) ≤ communicationComplexity (repairedPaddedGraphMatrix G 1) := by
  let G := SimpleGraph.completeGraph (Fin 3)
  have hm : Fintype.card (OrderedEdge G) = 3 := by
    have heq : Finset.univ =
        ({⟨0, 1, by omega, by decide⟩,
          ⟨0, 2, by omega, by decide⟩,
          ⟨1, 2, by omega, by decide⟩} : Finset (OrderedEdge G)) := by
      ext ⟨u, v, hlt, _⟩
      fin_cases u <;> fin_cases v <;> simp at hlt ⊢
    simpa [heq] using (Finset.card_univ (α := OrderedEdge G)).symm
  have hvc : minVertexCoverSize G = 2 := by
    apply le_antisymm
    · have hcov : G.IsVertexCover (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
        refine isVertexCover_coe_iff.mpr fun ⟨u, v, hlt, _⟩ ↦ ?_
        fin_cases u <;> fin_cases v <;> simp at hlt ⊢
      have hle := hcov.vertexCoverNum_le
      rw [Set.encard_coe_eq_coe_finsetCard] at hle
      simpa [minVertexCoverSize_eq] using ENat.toNat_le_of_le_natCast hle
    · obtain ⟨s, hs_card, hs_vc⟩ := G.vertexCoverNum_exists
      classical
      let C := s.toFinset
      have hcard_ge : 2 ≤ C.card := by
        by_contra hlt2
        have h01 : (0 : Fin 3) ∈ C ∨ (1 : Fin 3) ∈ C := by
          simpa [C] using hs_vc (show G.Adj 0 1 by decide)
        have h02 : (0 : Fin 3) ∈ C ∨ (2 : Fin 3) ∈ C := by
          simpa [C] using hs_vc (show G.Adj 0 2 by decide)
        have h12 : (1 : Fin 3) ∈ C ∨ (2 : Fin 3) ∈ C := by
          simpa [C] using hs_vc (show G.Adj 1 2 by decide)
        rcases h01 with h0 | h1
        · rcases h12 with h1 | h2
          · have hpair : ({0, 1} : Finset (Fin 3)) ⊆ C := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have := Finset.card_le_card hpair
            simp at this; omega
          · have hpair : ({0, 2} : Finset (Fin 3)) ⊆ C := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have := Finset.card_le_card hpair
            simp at this; omega
        · rcases h02 with h0 | h2
          · have hpair : ({0, 1} : Finset (Fin 3)) ⊆ C := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have := Finset.card_le_card hpair
            simp at this; omega
          · have hpair : ({1, 2} : Finset (Fin 3)) ⊆ C := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have := Finset.card_le_card hpair
            simp at this; omega
      rw [← Set.coe_toFinset s, Set.encard_coe_eq_coe_finsetCard] at hs_card
      rw [minVertexCoverSize_eq]
      have hceq : C.card = G.vertexCoverNum.toNat := by
        simpa [C] using congrArg ENat.toNat hs_card
      omega
  have hchi : onePartitionNumber (graphMatrix G) = 17 := by
    rw [onePartitionNumber_graphMatrix_eq, hm, hvc]; rfl
  have hcc_le : communicationComplexity (graphMatrix G) ≤ 6 := by
    have h := communicationComplexity_graphMatrix_le G
    have hval : ((Nat.clog 2 (3 + 2 * Fintype.card (OrderedEdge G) + minVertexCoverSize G) +
        2 : ℕ) : ℕ∞) = 6 := by
      rw [hm, hvc]; decide
    exact h.trans_eq hval
  have hyes : communicationComplexity (repairedPaddedGraphMatrix G 2) = 6 := by
    have h := communicationComplexity_repairedPaddedGraphMatrix_eq_of_le G (k := 2) (by omega)
    have hexp : ((repairedPadExp 3 (Fintype.card (OrderedEdge G)) 2 + 2 : ℕ) : ℕ∞) = 6 := by
      rw [hm]; decide
    exact h.trans hexp
  have hno : (7 : ℕ∞) ≤ communicationComplexity (repairedPaddedGraphMatrix G 1) := by
    have h := communicationComplexity_repairedPaddedGraphMatrix_ge_of_gt G (k := 1) (by omega)
    have hexp : (7 : ℕ∞) = ((repairedPadExp 3 (Fintype.card (OrderedEdge G)) 1 + 3 : ℕ) : ℕ∞) := by
      rw [hm]; decide
    exact hexp.trans_le h
  exact ⟨hm, hvc, hchi, hcc_le, hyes, hno⟩

end Papers.arxiv_2507_10426
