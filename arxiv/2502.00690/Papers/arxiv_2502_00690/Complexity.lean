module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuefan Cao, Xiaoyu Li, Yingyu Liang,
   Zhizhou Sha, Zhenmei Shi, Zhao Song, Jiahao Zhang, "Dissecting Submission Limit in
   Desk-Rejections: A Mathematical Analysis of Fairness in AI Conference Policies",
   arXiv:2502.00690v1, https://arxiv.org/abs/2502.00690v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2502_00690.Defs
public import Papers.arxiv_2502_00690.FairnessMetrics
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# NP-Hardness of Individual Fairness Optimization (Section 5.2 and Appendix B.2)

This module formalizes Definition B.4 (`def:set_cover`), Lemma B.5 (`lem:set_cover_np_hard`),
and Theorem 5.11 / Theorem B.7 (`thm:indi_nphard` / `thm:indi_nphard_append`, `main.tex:549-551`,
`1044-1129`) from `arXiv:2502.00690`, using the canonical `Cslib.Complexity` framework from
`CslibFrontier`.

## Main definitions

- `vertexCoverToSetCover`: Karp's polynomial-time many-one reduction from
  `Cslib.Complexity.VertexCover` to `Cslib.Complexity.SetCover`.
- `IndFairInstance`: finitely encoded instance of the decision version of the Individual
  Fairness-Aware Submission Limit Problem (Definition 5.7 / Definition 5.9).
- `encIndFairInstance`: polynomial-size framed binary encoding of `IndFairInstance`.
- `IndFairDecision`: the decision language `{ x | ∃ feasible S, ζ_ind(S) ≤ p / q }`, defined
  directly via `SubmissionLimitInstance.IsFeasible` and
  `SubmissionLimitInstance.individualFairness`.
- `setCoverToIndFair`: polynomial-time many-one reduction from `Cslib.Complexity.SetCover` to
  `IndFairDecision`, encoding the cover-size constraint `|C| ≤ K` directly within Definition 5.7
  by adding one auxiliary author who coauthors all `m` papers with submission limit `x = K` and
  threshold `1 - 1 / m = (m - 1) / m`.

## Main results

- `setCover_npHard`, `setCover_npComplete`: Lemma B.5 (`lem:set_cover_np_hard`,
  `main.tex:1054-1056`), proving `Cslib.Complexity.SetCover` is NP-hard and NP-complete via
  Karp's reduction from `Cslib.Complexity.VertexCover`.
- `mem_IndFairDecision_iff_matrix`: equivalence between `IndFairDecision` and the matrix-form
  decision problem (`‖1_n - D⁻¹ W r‖_∞ ≤ p / q`, `(W r) / x ≤ 1_n`).
- `computableInPolyTime_setCoverToIndFair`: polynomial-time computability of `setCoverToIndFair`.
- `setCoverToIndFair_mem_iff`: exact membership equivalence
  `p ∈ SetCover ↔ setCoverToIndFair p ∈ IndFairDecision`.
- `thm_indi_nphard`: Theorem 5.11 / B.7 (`thm:indi_nphard` / `thm:indi_nphard_append`), proving
  `Cslib.Complexity.NPHard encIndFairInstance IndFairDecision`.
-/

public section

namespace Papers.arxiv_2502_00690

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Lemma B.5: Set Cover is NP-hard and NP-complete (via Karp's reduction from Vertex Cover) -/

/-- Karp's reduction from `VertexCover` to `SetCover`: the ground universe consists of the indices
of all simple edges between declared vertices of `G`, and each declared vertex `v` gives the set
of incident edge indices. Instances with `k > |V(G)|` are mapped to the fixed unsatisfiable set
system `([0], [])`. -/
def vertexCoverToSetCover (x : VertexCoverInstance) : SetSystem × ℕ :=
  let es := (VertexCover.uncoveredEdges x.graph []).zipIdx
  if decide (x.k ≤ x.graph.distinctVertices.length) then
    (⟨es.map Prod.snd,
      x.graph.vertices.map fun v ↦
        (es.filter fun p ↦ decide (p.1.1 = v) || decide (p.1.2 = v)).map Prod.snd⟩,
     x.k)
  else
    (⟨[0], []⟩, 0)

private theorem mem_zipIdx_iff {α : Type*} {l : List α} {a : α} {idx : ℕ} :
    (a, idx) ∈ l.zipIdx ↔ ∃ h : idx < l.length, l[idx] = a := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, heq⟩
    simp only [List.length_zipIdx] at hi
    rw [List.getElem_zipIdx] at heq
    simp only [Nat.zero_add, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨hi, rfl⟩
  · rintro ⟨h, rfl⟩
    refine ⟨idx, by simpa using h, ?_⟩
    simp [List.getElem_zipIdx]

private theorem vertexCoverToSetCover_mem_iff (x : VertexCoverInstance) :
    x ∈ VertexCover ↔ vertexCoverToSetCover x ∈ SetCover := by
  classical
  rcases x with ⟨G, k⟩
  unfold vertexCoverToSetCover
  dsimp only
  set rawEs := VertexCover.uncoveredEdges G []
  set es := rawEs.zipIdx
  rw [mem_VertexCover_iff_exists_card_le_mk]
  by_cases hk : k ≤ G.distinctVertices.length
  · have hlen : G.distinctVertices.length = G.vertices.toFinset.card :=
      G.length_distinctVertices
    have hcond : decide (k ≤ G.distinctVertices.length) = true := decide_eq_true hk
    simp only [hcond, ↓reduceIte, mem_SetCover_iff, SetSystem.IsCover]
    have hk' : k ≤ G.vertices.toFinset.card := hlen ▸ hk
    refine ⟨?_, ?_⟩
    · rintro ⟨_, S, hSV, hSadj, hScard⟩
      have hex_idx : ∀ v : S, ∃ i : Fin G.vertices.length, G.vertices[i.1] = v.1 := by
        intro v
        obtain ⟨i, hi, hv⟩ := List.mem_iff_getElem.1 (hSV v.1 v.2)
        exact ⟨⟨i, hi⟩, hv⟩
      let pick : S → Fin (G.vertices.map fun v ↦
          (es.filter fun p ↦ decide (p.1.1 = v) || decide (p.1.2 = v)).map Prod.snd).length :=
        fun v ↦ ⟨(hex_idx v).choose.1, by simp [(hex_idx v).choose.isLt]⟩
      let C := Finset.univ.image pick
      refine ⟨C, ?_, ?_⟩
      · intro idx hidx
        rw [List.mem_map] at hidx
        obtain ⟨⟨e, idx'⟩, hmem_es, rfl⟩ := hidx
        obtain ⟨hidx_lt, he_eq⟩ := mem_zipIdx_iff.1 hmem_es
        have he_uncov : e ∈ rawEs := he_eq ▸ List.getElem_mem hidx_lt
        have he_props := (VertexCover.mem_uncoveredEdges_iff (C := [])).1 he_uncov
        have hadj : G.toSimpleGraph.Adj e.1 e.2 :=
          G.toSimpleGraph_adj.2 ⟨he_props.2.2.2.1, Or.inl he_props.1⟩
        have hcov := hSadj e.1 he_props.2.1 e.2 he_props.2.2.1 hadj
        rcases hcov with h1 | h2
        · refine ⟨pick ⟨e.1, h1⟩, Finset.mem_image_of_mem pick (Finset.mem_univ _), ?_⟩
          simp only [Fin.getElem_fin, List.getElem_map, List.mem_map, List.mem_filter,
            Bool.or_eq_true, decide_eq_true_eq]
          refine ⟨(e, idx'), ⟨hmem_es, Or.inl ?_⟩, rfl⟩
          exact (hex_idx ⟨e.1, h1⟩).choose_spec.symm
        · refine ⟨pick ⟨e.2, h2⟩, Finset.mem_image_of_mem pick (Finset.mem_univ _), ?_⟩
          simp only [Fin.getElem_fin, List.getElem_map, List.mem_map, List.mem_filter,
            Bool.or_eq_true, decide_eq_true_eq]
          refine ⟨(e, idx'), ⟨hmem_es, Or.inr ?_⟩, rfl⟩
          exact (hex_idx ⟨e.2, h2⟩).choose_spec.symm
      · calc
          C.card ≤ (Finset.univ : Finset S).card := Finset.card_image_le
          _ = S.card := by simp
          _ ≤ k := hScard
    · rintro ⟨C, hCcov, hCcard⟩
      let S : Finset ℕ := C.image fun i ↦ G.vertices[i.1]'(by simpa using i.isLt)
      refine ⟨hk', S, ?_, ?_, ?_⟩
      · intro v hv
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
        exact List.getElem_mem _
      · intro u hu v hv hadj
        obtain ⟨huv, hedge⟩ := G.toSimpleGraph_adj.1 hadj
        rcases hedge with hdir | hdir
        · have he_mem : (u, v) ∈ rawEs :=
            (VertexCover.mem_uncoveredEdges_iff (C := [])).2
              ⟨hdir, hu, hv, huv, by simp, by simp⟩
          obtain ⟨idx, hidx, he_eq⟩ := List.mem_iff_getElem.1 he_mem
          have hmem_es : ((u, v), idx) ∈ es := mem_zipIdx_iff.2 ⟨hidx, he_eq⟩
          have hidx_ground : idx ∈ es.map Prod.snd :=
            List.mem_map.2 ⟨((u, v), idx), hmem_es, rfl⟩
          obtain ⟨i, hiC, hidx_in⟩ := hCcov idx hidx_ground
          simp only [Fin.getElem_fin, List.getElem_map, List.mem_map, List.mem_filter,
            Bool.or_eq_true, decide_eq_true_eq] at hidx_in
          obtain ⟨⟨e', idx'⟩, ⟨he'_es, he'_inc⟩, rfl⟩ := hidx_in
          obtain ⟨hidx'_lt, he'_eq⟩ := mem_zipIdx_iff.1 he'_es
          have he'_eq_uv : e' = (u, v) := he'_eq.symm.trans he_eq
          subst he'_eq_uv
          rcases he'_inc with h1 | h2
          · exact Or.inl (Finset.mem_image.2 ⟨i, hiC, h1.symm⟩)
          · exact Or.inr (Finset.mem_image.2 ⟨i, hiC, h2.symm⟩)
        · have he_mem : (v, u) ∈ rawEs :=
            (VertexCover.mem_uncoveredEdges_iff (C := [])).2
              ⟨hdir, hv, hu, huv.symm, by simp, by simp⟩
          obtain ⟨idx, hidx, he_eq⟩ := List.mem_iff_getElem.1 he_mem
          have hmem_es : ((v, u), idx) ∈ es := mem_zipIdx_iff.2 ⟨hidx, he_eq⟩
          have hidx_ground : idx ∈ es.map Prod.snd :=
            List.mem_map.2 ⟨((v, u), idx), hmem_es, rfl⟩
          obtain ⟨i, hiC, hidx_in⟩ := hCcov idx hidx_ground
          simp only [Fin.getElem_fin, List.getElem_map, List.mem_map, List.mem_filter,
            Bool.or_eq_true, decide_eq_true_eq] at hidx_in
          obtain ⟨⟨e', idx'⟩, ⟨he'_es, he'_inc⟩, rfl⟩ := hidx_in
          obtain ⟨hidx'_lt, he'_eq⟩ := mem_zipIdx_iff.1 he'_es
          have he'_eq_vu : e' = (v, u) := he'_eq.symm.trans he_eq
          subst he'_eq_vu
          rcases he'_inc with h1 | h2
          · exact Or.inr (Finset.mem_image.2 ⟨i, hiC, h1.symm⟩)
          · exact Or.inl (Finset.mem_image.2 ⟨i, hiC, h2.symm⟩)
      · exact Finset.card_image_le.trans hCcard
  · have hlen : G.distinctVertices.length = G.vertices.toFinset.card :=
      G.length_distinctVertices
    have hcond : decide (k ≤ G.distinctVertices.length) = false := decide_eq_false hk
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, mem_SetCover_iff, SetSystem.IsCover]
    refine ⟨fun h ↦ absurd (hlen ▸ h.1) hk, ?_⟩
    rintro ⟨C, hC, _⟩
    obtain ⟨i, -, -⟩ := hC 0 (by simp)
    exact Fin.elim0 i

private theorem computableInPolyTime_vertexCoverToSetCover :
    ComputableInPolyTime vertexCoverToSetCover encVertexCoverInstance encSetCover := by
  have hgraph : ComputableInPolyTime VertexCoverInstance.graph encVertexCoverInstance encGraph :=
    encVertexCoverInstance_graph_polyTime (id' (encIn := encVertexCoverInstance))
  have hk : ComputableInPolyTime VertexCoverInstance.k encVertexCoverInstance encNat :=
    encVertexCoverInstance_k_polyTime (id' (encIn := encVertexCoverInstance))
  have hrawEs :
      ComputableInPolyTime (fun x : VertexCoverInstance ↦ VertexCover.uncoveredEdges x.graph [])
        encVertexCoverInstance (encList (encPair encNat encNat)) :=
    VertexCover.computableInPolyTime_uncoveredEdges.comp (hgraph.prod (const []))
  have hes :
      ComputableInPolyTime
        (fun x : VertexCoverInstance ↦ (VertexCover.uncoveredEdges x.graph []).zipIdx)
        encVertexCoverInstance (encList (encPair (encPair encNat encNat) encUnary)) :=
    (zipIdx (encPair encNat encNat)).comp hrawEs
  have hground :
      ComputableInPolyTime
        (fun x : VertexCoverInstance ↦
          ((VertexCover.uncoveredEdges x.graph []).zipIdx).map Prod.snd)
        encVertexCoverInstance (encList encNat) :=
    mapWith (encP := encVertexCoverInstance) (encA := encPair (encPair encNat encNat) encUnary)
      (encB := encNat)
      (unary_to_binary.comp
        ((snd (encPair encNat encNat) encUnary).comp
          (snd encVertexCoverInstance (encPair (encPair encNat encNat) encUnary))))
      (id' (encIn := encVertexCoverInstance)) hes
  have hincTest :
      ComputableInPolyTime
        (fun q : ℕ × ((ℕ × ℕ) × ℕ) ↦ decide (q.2.1.1 = q.1) || decide (q.2.1.2 = q.1))
        (encPair encNat (encPair (encPair encNat encNat) encUnary)) encBool := by
    fun_prop
  have hfilt :
      ComputableInPolyTime
        (fun q : List ((ℕ × ℕ) × ℕ) × ℕ ↦
          q.1.filter fun p ↦ decide (p.1.1 = q.2) || decide (p.1.2 = q.2))
        (encPair (encList (encPair (encPair encNat encNat) encUnary)) encNat)
        (encList (encPair (encPair encNat encNat) encUnary)) :=
    filterWith (encP := encNat) (encA := encPair (encPair encNat encNat) encUnary)
      hincTest
      (snd (encList (encPair (encPair encNat encNat) encUnary)) encNat)
      (fst (encList (encPair (encPair encNat encNat) encUnary)) encNat)
  have hincSet :
      ComputableInPolyTime
        (fun q : List ((ℕ × ℕ) × ℕ) × ℕ ↦
          (q.1.filter fun p ↦ decide (p.1.1 = q.2) || decide (p.1.2 = q.2)).map Prod.snd)
        (encPair (encList (encPair (encPair encNat encNat) encUnary)) encNat)
        (encList encNat) :=
    mapWith
      (encP := encPair (encList (encPair (encPair encNat encNat) encUnary)) encNat)
      (encA := encPair (encPair encNat encNat) encUnary) (encB := encNat)
      (unary_to_binary.comp
        ((snd (encPair encNat encNat) encUnary).comp
          (snd _ (encPair (encPair encNat encNat) encUnary))))
      (id' (encIn := encPair (encList (encPair (encPair encNat encNat) encUnary)) encNat))
      hfilt
  have hverts :
      ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph.vertices)
        encVertexCoverInstance (encList encNat) := by
    fun_prop
  have hsets :
      ComputableInPolyTime
        (fun x : VertexCoverInstance ↦
          x.graph.vertices.map fun v ↦
            (((VertexCover.uncoveredEdges x.graph []).zipIdx).filter
              fun p ↦ decide (p.1.1 = v) || decide (p.1.2 = v)).map Prod.snd)
        encVertexCoverInstance encNatSetList :=
    mapWith (encP := encList (encPair (encPair encNat encNat) encUnary))
      (encA := encNat) (encB := encList encNat) hincSet hes hverts
  have hsys :
      ComputableInPolyTime
        (fun x : VertexCoverInstance ↦
          SetSystem.mk
            (((VertexCover.uncoveredEdges x.graph []).zipIdx).map Prod.snd)
            (x.graph.vertices.map fun v ↦
              (((VertexCover.uncoveredEdges x.graph []).zipIdx).filter
                fun p ↦ decide (p.1.1 = v) || decide (p.1.2 = v)).map Prod.snd))
        encVertexCoverInstance encSetSystem :=
    computableInPolyTime_setSystemMk hground hsets
  have hdv_len :
      ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.graph.distinctVertices.length)
        encVertexCoverInstance encNat :=
    unary_to_binary.comp ((length_list encNat).comp (by fun_prop))
  have hcond :
      ComputableInPolyTime
        (fun x : VertexCoverInstance ↦ decide (x.k ≤ x.graph.distinctVertices.length))
        encVertexCoverInstance encBool :=
    binary_le' hk hdv_len
  exact ite' hcond (hsys.prod hk) (const ((⟨[0], []⟩ : SetSystem), (0 : ℕ)))

/-- Polynomial-time many-one reduction from `VertexCover` to `SetCover`. -/
theorem polyTimeReducible_vertexCover_setCover :
    PolyTimeReducible encVertexCoverInstance encSetCover VertexCover SetCover :=
  ⟨vertexCoverToSetCover, computableInPolyTime_vertexCoverToSetCover,
    vertexCoverToSetCover_mem_iff⟩

/-- Lemma B.5 (`lem:set_cover_np_hard`, `main.tex:1054-1056`): unweighted Set Cover
(`Cslib.Complexity.SetCover`) is NP-hard. -/
theorem setCover_npHard : NPHard encSetCover SetCover :=
  VertexCover_npHard.trans polyTimeReducible_vertexCover_setCover

/-- Unweighted Set Cover (`Cslib.Complexity.SetCover`) is NP-complete. -/
theorem setCover_npComplete : NPComplete encSetCover SetCover :=
  ⟨SetCover_mem_NP, setCover_npHard⟩

/-! ### Decision Problem for Individual Fairness-Aware Submission Limit -/

/-- A finite instance of the decision version of the Individual Fairness-Aware Submission Limit
Problem (Definition 5.7 / Definition 5.9, `def:ind_fair_min`, `def:ind_fair_min_matrix`): an
`n × m` boolean author-paper incidence matrix `rows`, paper count `numPapers = m`, submission
limit `limit = x`, and rational individual-fairness threshold `thresholdNum / thresholdDen`. -/
@[ext]
structure IndFairInstance where
  /-- Rows of the author-paper incidence matrix: `rows[i][j] = true` iff author `i` authored
  paper `j`. -/
  rows : List (List Bool)
  /-- Number of papers `m`. -/
  numPapers : ℕ
  /-- Maximum allowed submissions per author `x`. -/
  limit : ℕ
  /-- Numerator `p` of the target fairness threshold `p / q`. -/
  thresholdNum : ℕ
  /-- Denominator `q` of the target fairness threshold `p / q`. -/
  thresholdDen : ℕ
  deriving DecidableEq, Repr

/-- Framed binary encoding of `IndFairInstance`. -/
def encIndFairInstance : IndFairInstance ↪ List Bool :=
  (Function.Embedding.mk
    (fun x : IndFairInstance ↦
      (x.rows, (x.numPapers, (x.limit, (x.thresholdNum, x.thresholdDen)))))
    (fun a b h ↦ by
      cases a
      cases b
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      rfl)).trans
    (encPair (encList (encList encBool))
      (encPair encNat (encPair encNat (encPair encNat encNat))))

/-- Interpret a valid `IndFairInstance` (with `limit > 0`) as a `SubmissionLimitInstance`. -/
def IndFairInstance.toSubmissionLimitInstance (x : IndFairInstance) (hx : 0 < x.limit) :
    SubmissionLimitInstance x.rows.length x.numPapers where
  papers i := Finset.univ.filter fun j : Fin x.numPapers ↦ (x.rows[i.1]).getD j.1 false = true
  limit := x.limit
  limit_pos := hx

/-- Membership in `papers i` of `x.toSubmissionLimitInstance hx`. -/
theorem IndFairInstance.mem_toSubmissionLimitInstance_papers (x : IndFairInstance)
    (hx : 0 < x.limit) (i : Fin x.rows.length) (j : Fin x.numPapers) :
    j ∈ (x.toSubmissionLimitInstance hx).papers i ↔ (x.rows[i.1]).getD j.1 false = true := by
  simp [toSubmissionLimitInstance]

/-- The decision language for the Individual Fairness-Aware Submission Limit Problem
(Definition 5.7, `def:ind_fair_min`, `main.tex:515-521`): valid instances (`n > 0`, `x > 0`,
`q > 0`, rectangular `n × m` matrix with every author submitting at least one paper) that admit a
feasible paper subset `S ⊆ [m]` satisfying `ζ_ind(S) ≤ p / q`. -/
def IndFairDecision : Set IndFairInstance :=
  { x | 0 < x.rows.length ∧ 0 < x.limit ∧ 0 < x.thresholdDen ∧
        (∀ r ∈ x.rows, r.length = x.numPapers) ∧
        ∀ hx : 0 < x.limit,
          let inst := x.toSubmissionLimitInstance hx
          (∀ i : Fin x.rows.length, (inst.papers i).Nonempty) ∧
          ∃ S : Finset (Fin x.numPapers),
            inst.IsFeasible S ∧
            inst.individualFairness S ≤ (x.thresholdNum : ℝ) / (x.thresholdDen : ℝ) }

/-- Characterization of membership in `IndFairDecision`. -/
theorem mem_IndFairDecision_iff {x : IndFairInstance} :
    x ∈ IndFairDecision ↔
      0 < x.rows.length ∧ 0 < x.limit ∧ 0 < x.thresholdDen ∧
      (∀ r ∈ x.rows, r.length = x.numPapers) ∧
      ∀ hx : 0 < x.limit,
        let inst := x.toSubmissionLimitInstance hx
        (∀ i : Fin x.rows.length, (inst.papers i).Nonempty) ∧
        ∃ S : Finset (Fin x.numPapers),
          inst.IsFeasible S ∧
          inst.individualFairness S ≤ (x.thresholdNum : ℝ) / (x.thresholdDen : ℝ) := by
  rfl

/-- Matrix-form characterization of `IndFairDecision` (connecting directly to Definition 5.9 and
Proposition 5.10 / B.3): `x ∈ IndFairDecision` iff the corresponding `SubmissionLimitInstance`
admits a binary vector `r ∈ {0, 1}^m` with `(W r) / x ≤ 1_n` and
`‖1_n - D⁻¹ W r‖_∞ ≤ p / q`. -/
theorem mem_IndFairDecision_iff_matrix {x : IndFairInstance} :
    x ∈ IndFairDecision ↔
      0 < x.rows.length ∧ 0 < x.limit ∧ 0 < x.thresholdDen ∧
      (∀ r ∈ x.rows, r.length = x.numPapers) ∧
      ∀ hx : 0 < x.limit,
        let inst := x.toSubmissionLimitInstance hx
        (∀ i : Fin x.rows.length, (inst.papers i).Nonempty) ∧
        ∃ r : Fin x.numPapers → ℝ,
          SubmissionLimitInstance.IsBinaryVec r ∧
          inst.IsMatrixFeasible r ∧
          inst.indMatrixObj r ≤ (x.thresholdNum : ℝ) / (x.thresholdDen : ℝ) := by
  rw [mem_IndFairDecision_iff]
  refine and_congr_right fun hn ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun hx ↦ and_congr_right fun hP ↦ ?_
  set inst := x.toSubmissionLimitInstance hx
  constructor
  · rintro ⟨S, hfeas, hind⟩
    refine ⟨SubmissionLimitInstance.indicatorVec S,
      SubmissionLimitInstance.indicatorVec_isBinaryVec S,
      (isFeasible_iff_isMatrixFeasible inst S).1 hfeas, ?_⟩
    rwa [indMatrixObj_indicatorVec hn inst hP S]
  · rintro ⟨r, hr, hfeas, hobj⟩
    refine ⟨SubmissionLimitInstance.supportOfVec r, ?_, ?_⟩
    · rw [isFeasible_iff_isMatrixFeasible inst,
        SubmissionLimitInstance.indicatorVec_supportOfVec hr]
      exact hfeas
    · rw [← indMatrixObj_indicatorVec hn inst hP,
        SubmissionLimitInstance.indicatorVec_supportOfVec hr]
      exact hobj

/-! ### Polynomial-Time Many-One Reduction from Set Cover to `IndFairDecision` -/

/-- Fixed canonical YES-instance of `IndFairDecision`: 1 author, 1 paper, `x = 1`, threshold `0`. -/
def indFairYesInstance : IndFairInstance :=
  ⟨[[true]], 1, 1, 0, 1⟩

/-- Fixed canonical NO-instance of `IndFairDecision`: 1 author, 2 papers, `x = 1`, threshold `0`. -/
def indFairNoInstance : IndFairInstance :=
  ⟨[[true, true]], 2, 1, 0, 1⟩

/-- `indFairYesInstance` belongs to `IndFairDecision`. -/
theorem indFairYesInstance_mem : indFairYesInstance ∈ IndFairDecision := by
  rw [mem_IndFairDecision_iff]
  refine ⟨by decide, by decide, by decide, by decide, fun hx ↦ ?_⟩
  set inst := indFairYesInstance.toSubmissionLimitInstance hx
  have hP : ∀ i : Fin indFairYesInstance.rows.length, (inst.papers i).Nonempty := by
    intro i
    refine ⟨⟨0, by decide⟩, ?_⟩
    rw [IndFairInstance.mem_toSubmissionLimitInstance_papers]
    have hi : i.1 = 0 := by
      have := i.isLt
      simp [indFairYesInstance] at this
      omega
    simp [indFairYesInstance, hi]
  refine ⟨hP, {⟨0, by decide⟩}, ?_, ?_⟩
  · rw [inst.isFeasible_iff]
    intro i
    calc
      (inst.remainingPapers {⟨0, by decide⟩} i).card ≤ ({⟨0, by decide⟩} : Finset _).card :=
        inst.card_remainingPapers_le_card _ i
      _ = 1 := Finset.card_singleton _
      _ ≤ inst.limit := by rfl
  · rw [inst.individualFairness_le_iff _ (by decide)]
    intro i
    have hhi : i.1 = 0 := by
      have := i.isLt
      simp [indFairYesInstance] at this
      omega
    have hsub : inst.papers i = {⟨0, by decide⟩} := by
      ext j
      rw [IndFairInstance.mem_toSubmissionLimitInstance_papers]
      have hj : j = ⟨0, by decide⟩ := by
        ext
        have := j.isLt
        simp [indFairYesInstance] at this
        omega
      subst hj
      rw [Finset.mem_singleton, iff_true_intro rfl]
      simp [indFairYesInstance, hhi]
    have hrem : inst.remainingPapers {⟨0, by decide⟩} i = {⟨0, by decide⟩} := by
      rw [SubmissionLimitInstance.remainingPapers_eq_inter, hsub, Finset.inter_self]
    rw [inst.authorCost_eq, hsub, hrem]
    norm_num [indFairYesInstance]

/-- `indFairNoInstance` does not belong to `IndFairDecision`. -/
theorem indFairNoInstance_notMem : indFairNoInstance ∉ IndFairDecision := by
  rw [mem_IndFairDecision_iff]
  rintro ⟨_, hx, _, _, h⟩
  obtain ⟨_, S, hfeas, hind⟩ := h hx
  set inst := indFairNoInstance.toSubmissionLimitInstance hx
  have h0 : (0 : ℕ) < indFairNoInstance.rows.length := by decide
  let i0 : Fin indFairNoInstance.rows.length := ⟨0, h0⟩
  have hP0 : inst.papers i0 = Finset.univ := by
    ext j
    rw [IndFairInstance.mem_toSubmissionLimitInstance_papers, iff_true_intro (Finset.mem_univ j)]
    have hj : j.1 = 0 ∨ j.1 = 1 := by
      have := j.isLt
      simp [indFairNoInstance] at this
      omega
    rcases hj with h0' | h1'
    · simp [indFairNoInstance, i0, h0']
    · simp [indFairNoInstance, i0, h1']
  have hcardP : (inst.papers i0).card = 2 := by
    rw [hP0, Finset.card_univ, Fintype.card_fin]
    rfl
  have hrem_le : (inst.remainingPapers S i0).card ≤ 1 := by
    have hf := (inst.isFeasible_iff S).1 hfeas i0
    exact hf
  have hcost_ge : (1 / 2 : ℝ) ≤ inst.authorCost i0 S := by
    rw [inst.authorCost_eq, hcardP]
    have hrem_real : ((inst.remainingPapers S i0).card : ℝ) ≤ 1 := by exact_mod_cast hrem_le
    linarith
  have hcost_le : inst.authorCost i0 S ≤ (0 : ℝ) := by
    have hc := inst.authorCost_le_individualFairness S i0
    have hzero : (indFairNoInstance.thresholdNum : ℝ) / (indFairNoInstance.thresholdDen : ℝ) = 0 :=
      by norm_num [indFairNoInstance]
    linarith
  linarith

/-- Incidence rows of the reduced instance for a coverable nonempty set system `S`: one author
per element `u ∈ S.ground` (whose papers are the sets `S_j` containing `u`), plus one auxiliary
author who coauthors all `m = S.sets.length` papers. -/
def setCoverRows (S : SetSystem) : List (List Bool) :=
  S.ground.map (fun u ↦ S.sets.map fun A ↦ decide (u ∈ A)) ++ [S.sets.map fun _ ↦ true]

/-- Polynomial-time many-one reduction from `Cslib.Complexity.SetCover` to `IndFairDecision`
(Theorem 5.11 / Theorem B.7, `thm:indi_nphard`, `main.tex:1095-1129`). For nonempty coverable
instances with `k ≥ 1`, sets `x = k` and adds one auxiliary author coauthoring all `m` papers so
that the submission limit constraint enforces `|C| ≤ k` natively inside Definition 5.7, with
fairness threshold `(m - 1) / m = 1 - 1 / m`. -/
def setCoverToIndFair (p : SetSystem × ℕ) : IndFairInstance :=
  if p.1.ground.isEmpty then
    indFairYesInstance
  else if p.1.coverableBool && decide (1 ≤ p.2) then
    ⟨setCoverRows p.1, p.1.sets.length, p.2, p.1.sets.length - 1, p.1.sets.length⟩
  else
    indFairNoInstance

/-- Correctness of the reduction: `(S, k) ∈ SetCover ↔ setCoverToIndFair (S, k) ∈ IndFairDecision`.
-/
theorem setCoverToIndFair_mem_iff (p : SetSystem × ℕ) :
    p ∈ SetCover ↔ setCoverToIndFair p ∈ IndFairDecision := by
  rcases p with ⟨S, k⟩
  unfold setCoverToIndFair
  by_cases hempty : S.ground.isEmpty = true
  · simp only [hempty, ↓reduceIte]
    have hnil : S.ground = [] := List.isEmpty_iff.1 hempty
    refine ⟨fun _ ↦ indFairYesInstance_mem, fun _ ↦ ?_⟩
    rw [mem_SetCover_iff]
    refine ⟨∅, fun u hu ↦ ?_, Nat.zero_le k⟩
    simp [hnil] at hu
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte]
    have hground_ne : S.ground ≠ [] := fun h ↦ hempty (List.isEmpty_iff.2 h)
    by_cases hcond : (S.coverableBool && decide (1 ≤ k)) = true
    · simp only [hcond, ↓reduceIte]
      have hcond' := hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond'
      obtain ⟨hcov_bool, hk_pos⟩ := hcond'
      have hcov : S.Coverable := (SetSystem.coverableBool_eq_true_iff S).1 hcov_bool
      set m := S.sets.length
      have hm_pos : 0 < m := by
        obtain ⟨u0, hu0⟩ := List.exists_mem_of_ne_nil S.ground hground_ne
        obtain ⟨C, hC⟩ := hcov
        obtain ⟨j, -, -⟩ := hC u0 hu0
        exact Nat.pos_of_ne_zero (by intro hm0; exact Fin.elim0 (hm0 ▸ j))
      set x : IndFairInstance := ⟨setCoverRows S, m, k, m - 1, m⟩
      have hrows_len : x.rows.length = S.ground.length + 1 := by
        simp [x, setCoverRows]
      have hrows_rect : ∀ r ∈ x.rows, r.length = m := by
        intro r hr
        simp only [x, setCoverRows, List.mem_append, List.mem_map, List.mem_singleton] at hr
        rcases hr with ⟨u, _, rfl⟩ | rfl
        · simp [m]
        · simp [m]
      have hxk : 0 < x.limit := by dsimp [x]; omega
      set inst := x.toSubmissionLimitInstance hxk
      have hmem_ground : ∀ (i : Fin S.ground.length) (j : Fin m),
          j ∈ inst.papers ⟨i.1, by rw [hrows_len]; omega⟩ ↔ S.ground[i.1] ∈ S.sets[j.1] := by
        intro i j
        rw [IndFairInstance.mem_toSubmissionLimitInstance_papers]
        have hi_lt : i.1 < (S.ground.map fun u ↦ S.sets.map fun A ↦ decide (u ∈ A)).length := by
          simp [i.isLt]
        have hrow : x.rows[i.1]'(by rw [hrows_len]; omega) =
            S.sets.map fun A ↦ decide (S.ground[i.1] ∈ A) := by
          simp only [x, setCoverRows, List.getElem_append_left hi_lt, List.getElem_map]
        have hget : (x.rows[i.1]'(by rw [hrows_len]; omega)).getD j.1 false =
            decide (S.ground[i.1] ∈ S.sets[j.1]) := by
          rw [hrow, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact j.isLt),
            List.getElem_map]
        rw [hget, decide_eq_true_eq]
      have hmem_last : ∀ j : Fin m,
          j ∈ inst.papers ⟨S.ground.length, by rw [hrows_len]; omega⟩ := by
        intro j
        rw [IndFairInstance.mem_toSubmissionLimitInstance_papers]
        have hlen_l : (S.ground.map fun u ↦ S.sets.map fun A ↦ decide (u ∈ A)).length =
            S.ground.length := by simp
        have hrow : x.rows[S.ground.length]'(by rw [hrows_len]; omega) =
            S.sets.map fun _ ↦ true := by
          simp only [x, setCoverRows]
          rw [List.getElem_append_right (by simp [hlen_l])]
          simp [hlen_l]
        rw [hrow, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact j.isLt),
          List.getElem_map]
      have hP_nonempty : ∀ i : Fin x.rows.length, (inst.papers i).Nonempty := by
        intro i
        by_cases hi : i.1 < S.ground.length
        · obtain ⟨C, hC⟩ := hcov
          obtain ⟨j, -, hj⟩ := hC S.ground[i.1] (List.getElem_mem hi)
          refine ⟨j, ?_⟩
          have hi_eq : i = ⟨i.1, i.isLt⟩ := Fin.ext rfl
          rw [hi_eq, hmem_ground ⟨i.1, hi⟩ j]
          exact hj
        · have hi_eq : i = ⟨S.ground.length, by rw [hrows_len]; omega⟩ := by
            ext
            dsimp
            have hilt : i.1 < S.ground.length + 1 := hrows_len ▸ i.isLt
            omega
          rw [hi_eq]
          exact ⟨⟨0, hm_pos⟩, hmem_last ⟨0, hm_pos⟩⟩
      rw [mem_SetCover_iff, mem_IndFairDecision_iff]
      constructor
      · rintro ⟨C, hC, hCcard⟩
        refine ⟨by rw [hrows_len]; omega, hxk, hm_pos, hrows_rect, fun _ ↦ ?_⟩
        refine ⟨hP_nonempty, C, ?_, ?_⟩
        · rw [inst.isFeasible_iff]
          intro i
          exact (inst.card_remainingPapers_le_card C i).trans hCcard
        · rw [inst.individualFairness_le_iff C (by rw [hrows_len]; omega)]
          have hC_pos : 1 ≤ C.card := by
            obtain ⟨u0, hu0⟩ := List.exists_mem_of_ne_nil S.ground hground_ne
            obtain ⟨j0, hj0, -⟩ := hC u0 hu0
            exact Finset.card_pos.2 ⟨j0, hj0⟩
          have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
          have hthresh : ((m - 1 : ℕ) : ℝ) / (m : ℝ) = 1 - 1 / (m : ℝ) := by
            have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
              have : (m - 1 : ℕ) + 1 = m := by omega
              have h' : (((m - 1 : ℕ) + 1 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast this
              push_cast at h'
              linarith
            rw [hsub, sub_div, div_self hm_real_pos.ne']
          change ∀ i : Fin x.rows.length, inst.authorCost i C ≤ ((m - 1 : ℕ) : ℝ) / (m : ℝ)
          rw [hthresh]
          intro i
          rw [inst.authorCost_eq_one_sub i C (hP_nonempty i)]
          have hrem_pos : 1 ≤ (inst.remainingPapers C i).card := by
            by_cases hi : i.1 < S.ground.length
            · obtain ⟨j, hjC, hju⟩ := hC S.ground[i.1] (List.getElem_mem hi)
              refine Finset.card_pos.2 ⟨j, ?_⟩
              rw [inst.mem_remainingPapers_iff]
              have hi_eq : i = ⟨i.1, i.isLt⟩ := Fin.ext rfl
              exact ⟨hjC, by rw [hi_eq, hmem_ground ⟨i.1, hi⟩ j]; exact hju⟩
            · have hi_eq : i = ⟨S.ground.length, by rw [hrows_len]; omega⟩ := by
                ext
                dsimp
                have hilt : i.1 < S.ground.length + 1 := hrows_len ▸ i.isLt
                omega
              have hrem_eq : inst.remainingPapers C i = C := by
                ext j
                rw [inst.mem_remainingPapers_iff, hi_eq]
                simp [hmem_last j]
              rw [hrem_eq]
              exact hC_pos
          have hpi_pos : (0 : ℝ) < ((inst.papers i).card : ℝ) :=
            Nat.cast_pos.2 (hP_nonempty i).card_pos
          have hpi_le : ((inst.papers i).card : ℝ) ≤ (m : ℝ) := by
            have hle : (inst.papers i).card ≤ m := by
              calc
                (inst.papers i).card ≤ (Finset.univ : Finset (Fin m)).card :=
                  Finset.card_le_card (Finset.subset_univ _)
                _ = m := by simp
            exact Nat.cast_le.2 hle
          have h1 : 1 / (m : ℝ) ≤ 1 / ((inst.papers i).card : ℝ) :=
            one_div_le_one_div_of_le hpi_pos hpi_le
          have hrem_pos_real : (1 : ℝ) ≤ ((inst.remainingPapers C i).card : ℝ) := by
            exact_mod_cast hrem_pos
          have h2 : 1 / ((inst.papers i).card : ℝ) ≤
              ((inst.remainingPapers C i).card : ℝ) / ((inst.papers i).card : ℝ) :=
            div_le_div_of_nonneg_right hrem_pos_real hpi_pos.le
          linarith
      · rintro ⟨_, _, _, _, h⟩
        obtain ⟨_, T, hfeas, hind⟩ := h hxk
        refine ⟨T, ?_, ?_⟩
        · intro u hu
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
          let idx : Fin x.rows.length := ⟨i, by rw [hrows_len]; omega⟩
          have hcost_le : inst.authorCost idx T ≤ ((m - 1 : ℕ) : ℝ) / (m : ℝ) :=
            (inst.authorCost_le_individualFairness T idx).trans hind
          have hlt_one : ((m - 1 : ℕ) : ℝ) / (m : ℝ) < 1 := by
            rw [div_lt_one (Nat.cast_pos.2 hm_pos)]
            exact Nat.cast_lt.2 (by omega)
          rw [inst.authorCost_eq_one_sub idx T (hP_nonempty idx)] at hcost_le
          have hfrac_pos :
              (0 : ℝ) < ((inst.remainingPapers T idx).card : ℝ) / ((inst.papers idx).card : ℝ) :=
            by linarith
          have hpi_pos : (0 : ℝ) < ((inst.papers idx).card : ℝ) :=
            Nat.cast_pos.2 (hP_nonempty idx).card_pos
          have hrem_pos_real : (0 : ℝ) < ((inst.remainingPapers T idx).card : ℝ) :=
            (div_pos_iff_of_pos_right hpi_pos).1 hfrac_pos
          have hrem_pos : 0 < (inst.remainingPapers T idx).card := Nat.cast_pos.1 hrem_pos_real
          obtain ⟨j, hj⟩ := Finset.card_pos.1 hrem_pos
          rw [inst.mem_remainingPapers_iff] at hj
          exact ⟨j, hj.1, (hmem_ground ⟨i, hi⟩ j).1 hj.2⟩
        · have hf_last := (inst.isFeasible_iff T).1 hfeas
            ⟨S.ground.length, by rw [hrows_len]; omega⟩
          have hrem_eq :
              inst.remainingPapers T ⟨S.ground.length, by rw [hrows_len]; omega⟩ = T := by
            ext j
            rw [inst.mem_remainingPapers_iff]
            simp [hmem_last j]
          rw [hrem_eq] at hf_last
          exact hf_last
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun hmem ↦ ?_, fun hmem ↦ absurd hmem indFairNoInstance_notMem⟩
      exfalso
      rw [mem_SetCover_iff] at hmem
      obtain ⟨C, hC, hCcard⟩ := hmem
      have hcov_bool : S.coverableBool = true :=
        (SetSystem.coverableBool_eq_true_iff S).2 ⟨C, hC⟩
      have hk_pos : 1 ≤ k := by
        obtain ⟨u0, hu0⟩ := List.exists_mem_of_ne_nil S.ground hground_ne
        obtain ⟨j0, hj0, -⟩ := hC u0 hu0
        have hc : 1 ≤ C.card := Finset.card_pos.2 ⟨j0, hj0⟩
        omega
      have htrue : (S.coverableBool && decide (1 ≤ k)) = true := by
        simp [hcov_bool, hk_pos]
      exact hcond htrue

/-- Computing the incidence matrix `setCoverRows S` is polynomial-time. -/
private theorem computableInPolyTime_setCoverRows :
    ComputableInPolyTime setCoverRows encSetSystem (encList (encList encBool)) := by
  have hmem_pair :
      ComputableInPolyTime (fun q : ℕ × List ℕ ↦ decide (q.1 ∈ q.2))
        (encPair encNat (encList encNat)) encBool := by
    fun_prop
  have hrow :
      ComputableInPolyTime (fun q : List (List ℕ) × ℕ ↦ q.1.map fun A ↦ decide (q.2 ∈ A))
        (encPair encNatSetList encNat) (encList encBool) :=
    mapWith (encP := encNat) (encA := encList encNat) (encB := encBool)
      hmem_pair (snd encNatSetList encNat) (fst encNatSetList encNat)
  have hauthorRows :
      ComputableInPolyTime
        (fun S : SetSystem ↦ S.ground.map fun u ↦ S.sets.map fun A ↦ decide (u ∈ A))
        encSetSystem (encList (encList encBool)) :=
    mapWith (encP := encNatSetList) (encA := encNat) (encB := encList encBool)
      hrow computableInPolyTime_setSystemSets computableInPolyTime_setSystemGround
  have hallOne :
      ComputableInPolyTime (fun S : SetSystem ↦ S.sets.map fun _ ↦ true)
        encSetSystem (encList encBool) :=
    mapWith (encP := encSetSystem) (encA := encList encNat) (encB := encBool)
      (const true) (id' (encIn := encSetSystem)) computableInPolyTime_setSystemSets
  have hsingleton :
      ComputableInPolyTime (fun S : SetSystem ↦ [S.sets.map fun _ ↦ true])
        encSetSystem (encList (encList encBool)) :=
    (cons (encList encBool)).comp (hallOne.prod (const []))
  exact (listAppend (encList encBool)).comp (hauthorRows.prod hsingleton)

/-- The reduction `setCoverToIndFair` is computable in polynomial time. -/
theorem computableInPolyTime_setCoverToIndFair :
    ComputableInPolyTime setCoverToIndFair encSetCover encIndFairInstance := by
  have hfst : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1) encSetCover encSetSystem :=
    fst encSetSystem encNat
  have hsnd : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.2) encSetCover encNat :=
    snd encSetSystem encNat
  have hground :
      ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.ground) encSetCover (encList encNat) :=
    computableInPolyTime_setSystemGround.comp hfst
  have hsets :
      ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.sets) encSetCover encNatSetList :=
    computableInPolyTime_setSystemSets.comp hfst
  have hempty :
      ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.ground.isEmpty) encSetCover encBool :=
    (listIsEmpty' encNat).comp hground
  have hcov :
      ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.coverableBool) encSetCover encBool :=
    SetSystem.computableInPolyTime_coverableBool.comp hfst
  have hk_ge_one :
      ComputableInPolyTime (fun p : SetSystem × ℕ ↦ decide (1 ≤ p.2)) encSetCover encBool :=
    binary_le' (const 1) hsnd
  have hcond :
      ComputableInPolyTime
        (fun p : SetSystem × ℕ ↦ p.1.coverableBool && decide (1 ≤ p.2)) encSetCover encBool :=
    bool_and' hcov hk_ge_one
  have hrows :
      ComputableInPolyTime (fun p : SetSystem × ℕ ↦ setCoverRows p.1)
        encSetCover (encList (encList encBool)) :=
    computableInPolyTime_setCoverRows.comp hfst
  have hlenUnary :
      ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.sets.length) encSetCover encUnary :=
    (length_list (encList encNat)).comp hsets
  have hlenBin :
      ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.sets.length) encSetCover encNat :=
    unary_to_binary.comp hlenUnary
  have hlenSubBin :
      ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.sets.length - 1) encSetCover encNat :=
    unary_to_binary.comp (unary_sub.comp (hlenUnary.prod (const 1)))
  have hmainTuple :
      ComputableInPolyTime
        (fun p : SetSystem × ℕ ↦
          (setCoverRows p.1, (p.1.sets.length, (p.2, (p.1.sets.length - 1, p.1.sets.length)))))
        encSetCover
        (encPair (encList (encList encBool))
          (encPair encNat (encPair encNat (encPair encNat encNat)))) :=
    hrows.prod (hlenBin.prod (hsnd.prod (hlenSubBin.prod hlenBin)))
  have hmain :
      ComputableInPolyTime
        (fun p : SetSystem × ℕ ↦
          (⟨setCoverRows p.1, p.1.sets.length, p.2, p.1.sets.length - 1, p.1.sets.length⟩ :
            IndFairInstance))
        encSetCover encIndFairInstance :=
    of_enc_eq hmainTuple fun _ ↦ rfl
  exact ite' hempty (const indFairYesInstance) (ite' hcond hmain (const indFairNoInstance))

/-- Polynomial-time many-one reduction from `SetCover` to `IndFairDecision`. -/
theorem polyTimeReducible_setCover_indFairDecision :
    PolyTimeReducible encSetCover encIndFairInstance SetCover IndFairDecision :=
  ⟨setCoverToIndFair, computableInPolyTime_setCoverToIndFair, setCoverToIndFair_mem_iff⟩

/-- **Theorem 5.11 / Theorem B.7 (`thm:indi_nphard` / `thm:indi_nphard_append`, `main.tex:549-551`,
`1095-1129`)**: the Individual Fairness-Aware Submission Limit Problem (`IndFairDecision`,
Definition 5.7 / Definition 5.9) is NP-hard. -/
theorem thm_indi_nphard : NPHard encIndFairInstance IndFairDecision :=
  setCover_npHard.trans polyTimeReducible_setCover_indFairDecision

/-- Non-degenerate multi-author (`n = 3`, `m = 3`, `x = 2`) witness showing `IndFairDecision` is
both non-vacuous and nontrivial on intended-domain conference instances (image under
`setCoverToIndFair` of a 2-element, 3-set coverable system with budget `2` vs `1`). -/
theorem indFairDecision_nontrivial_witness :
    let S : SetSystem := ⟨[0, 1], [[0], [1], [0, 1]]⟩
    setCoverToIndFair (S, 1) ∈ IndFairDecision ∧
      setCoverToIndFair (⟨[0, 1], [[0], [1]]⟩, 1) ∉ IndFairDecision := by
  constructor
  · rw [← setCoverToIndFair_mem_iff, mem_SetCover_iff]
    refine ⟨({⟨2, by decide⟩} : Finset (Fin 3)), ?_, by simp⟩
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;>
      exact ⟨⟨2, by decide⟩, Finset.mem_singleton_self _, by decide⟩
  · rw [← setCoverToIndFair_mem_iff, mem_SetCover_iff]
    rintro ⟨C, hC, hcard⟩
    obtain ⟨i0, hi0, hmem0⟩ := hC 0 (by decide)
    obtain ⟨i1, hi1, hmem1⟩ := hC 1 (by decide)
    have hne : i0 ≠ i1 := by
      intro heq
      subst heq
      fin_cases i0 <;> simp_all
    have hge2 : 2 ≤ C.card :=
      calc
        2 = ({i0, i1} : Finset (Fin 2)).card := (Finset.card_pair hne).symm
        _ ≤ C.card :=
          Finset.card_le_card (Finset.insert_subset hi0 (Finset.singleton_subset_iff.2 hi1))
    omega

end Papers.arxiv_2502_00690
