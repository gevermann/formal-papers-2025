module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Gourvès, Michael Lampis, Nikolaos
   Melissinos, Aris Pagourtzis, "Satisfactory Budget Division", arXiv:2502.00484,
   https://arxiv.org/abs/2502.00484. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import Papers.arxiv_2502_00484.ComputationalModel
public import Papers.arxiv_2502_00484.Hardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5: Strong NP-Completeness and Optimization NP-Hardness of Minimum Total Budget

This module proves Theorems 7, 9, and 11 of Section 5 (`\label{sec:min_tot_bud}`,
`techreport.tex:1166-1425`, Table 4) of Gourvès, Lampis, Melissinos, and Pagourtzis
(`arXiv:2502.00484`) as certified multi-tape Turing-machine complexity theorems under standard Lean
axioms:

* **Theorem 7** (`techreport.tex:1237-1286`): `tightMinBudgetSatHalf_strongly_npComplete` and
  `P_eq_NP_of_polyTime_minBudget_half` — finding the minimum total budget when `τ = m / 2` is
  strongly NP-hard (and its decision problem is strongly NP-complete), even on tight instances.
* **Theorem 9** (`\label{thm:5.3}`, `techreport.tex:1366-1375`):
  `tightMinBudgetSatAllButOne_strongly_npComplete` and `P_eq_NP_of_polyTime_minBudget_allButOne` —
  finding the minimum total budget when `τ = m - 1` is strongly NP-hard, even on tight instances.
* **Theorem 11** (`\label{m_egal_one}`, `techreport.tex:1400-1412`):
  `tightMinBudgetSatOne_strongly_npComplete` and `P_eq_NP_of_polyTime_minBudget_one` — finding the
  minimum total budget when `τ = 1` is strongly NP-hard, even on tight instances.
-/

public section

namespace Papers.arxiv_2502_00484

open Cslib Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Section 5.1: Theorem 7 (Minimum total budget at `τ = m / 2` is strongly NP-hard) -/

/-- Core reduction from a normalized graph `(n₀, es₀, k)` with `2 ≤ k ≤ n₀` (padded with `k + 2`
universal vertices to `N = n₀ + k + 2` vertices) to a tight `MinBudgetInstance` with
`m = 2N - 2k - 2` projects and target budget `k / (N - 2)` (`techreport.tex:1257-1285`). -/
private def buildMinBudgetHalfCore (n₀ k : ℕ) (es₀ : List (ℕ × ℕ)) : MinBudgetInstance :=
  let N := n₀ + k + 2
  let m := 2 * N - 2 * k - 2
  let univEdges := (List.range N).flatMap fun u =>
    ((List.range N).filter fun v => decide (u < v) && decide (n₀ ≤ v)).map fun v => (u, v)
  let es := es₀ ++ univEdges
  { inst :=
      { numProjects := m
        demands := es.map fun e =>
          ((List.range N).map fun j =>
            if j == e.1 || j == e.2 then (0 : ℚ) / (1 : ℚ)
            else (1 : ℚ) / ((N - 2 : ℕ) : ℚ)) ++
          ((List.range (m - N)).map fun _ => (0 : ℚ) / (1 : ℚ)) }
    budget := (k : ℚ) / ((N - 2 : ℕ) : ℚ) }

/-- Full polynomial-time reduction from `IndependentSet` to `TightMinBudgetSatHalf`
(`techreport.tex:1237-1286`). -/
def reduceISToMinBudgetHalf (x : IndependentSetInstance) : MinBudgetInstance :=
  let n₀ := x.graph.distinctVertices.length
  let kmin := Cslib.BitString.boundedBinaryValue n₀ (encNat x.m).reverse
  if kmin == x.m then
    if kmin == 0 then
      ⟨⟨2, [[1, 0]]⟩, 0⟩
    else if kmin == 1 then
      ⟨⟨2, [[1, 0]]⟩, 0⟩
    else
      buildMinBudgetHalfCore n₀ kmin (graphIndexEdges x.graph)
  else
    buildMinBudgetHalfCore 2 2 [(0, 1)]

private lemma computableInPolyTime_buildMinBudgetHalfCore :
    ComputableInPolyTime
      (fun g : (ℕ × ℕ) × List (ℕ × ℕ) => buildMinBudgetHalfCore g.1.1 g.1.2 g.2)
      encNormGraph encMinBudgetUnary := by
  have hn0 : ComputableInPolyTime (fun g : (ℕ × ℕ) × List (ℕ × ℕ) => g.1.1)
      encNormGraph encUnary := (fst _ _).fst'
  have hk : ComputableInPolyTime (fun g : (ℕ × ℕ) × List (ℕ × ℕ) => g.1.2)
      encNormGraph encUnary := (fst _ _).snd'
  have hes0 : ComputableInPolyTime (fun g : (ℕ × ℕ) × List (ℕ × ℕ) => g.2)
      encNormGraph (encList (encPair encUnary encUnary)) := snd _ _
  have hN := unary_add' (unary_add' hn0 hk) (const 2)
  have hm :=
    unary_sub' (unary_sub' (unary_mul' (const 2) hN) (unary_mul' (const 2) hk)) (const 2)
  have huniv : ComputableInPolyTime
      (fun g : (ℕ × ℕ) × List (ℕ × ℕ) =>
        (List.range (g.1.1 + g.1.2 + 2)).flatMap fun u =>
          ((List.range (g.1.1 + g.1.2 + 2)).filter fun v =>
            decide (u < v) && decide (g.1.1 ≤ v)).map fun v => (u, v))
      encNormGraph (encList (encPair encUnary encUnary)) :=
    flatMapWithInput (range.comp hN) (by
      let e1 := encPair encNormGraph encUnary
      have hflt : ComputableInPolyTime
          (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ =>
            (List.range (p.1.1.1 + p.1.1.2 + 2)).filter fun v =>
              decide (p.2 < v) && decide (p.1.1.1 ≤ v))
          e1 (encList encUnary) :=
        filterWithInput (range.comp (hN.comp (fst encNormGraph encUnary)))
          (by simpa only [Function.comp_def] using
            (bool_and' (unary_lt' (fst e1 encUnary).snd' (snd e1 encUnary))
              (unary_le' (hn0.comp (fst e1 encUnary).fst') (snd e1 encUnary))))
      exact mapWithInput hflt ((fst e1 encUnary).snd'.prod (snd e1 encUnary)))
  have hes := listAppend' hes0 huniv
  have hrows : ComputableInPolyTime
      (fun g : (ℕ × ℕ) × List (ℕ × ℕ) =>
        let N := g.1.1 + g.1.2 + 2
        let m := 2 * N - 2 * g.1.2 - 2
        (g.2 ++ (List.range N).flatMap fun u =>
          ((List.range N).filter fun v => decide (u < v) && decide (g.1.1 ≤ v)).map
            fun v => (u, v)).map fun e =>
          ((List.range N).map fun j =>
            if j == e.1 || j == e.2 then (0 : ℚ) / (1 : ℚ)
            else (1 : ℚ) / ((N - 2 : ℕ) : ℚ)) ++
          ((List.range (m - N)).map fun _ => (0 : ℚ) / (1 : ℚ)))
      encNormGraph (encList (encList encRatUnary)) := by
    refine mapWithInput hes ?_
    let e1 := encPair encNormGraph (encPair encUnary encUnary)
    have hg1 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => p.1)
        e1 encNormGraph := fst _ _
    have hp1 : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
          (List.range (p.1.1.1 + p.1.1.2 + 2)).map fun j =>
            if j == p.2.1 || j == p.2.2 then (0 : ℚ) / (1 : ℚ)
            else (1 : ℚ) / ((p.1.1.1 + p.1.1.2 + 2 - 2 : ℕ) : ℚ))
        e1 (encList encRatUnary) :=
      mapWithInput
        (f := fun (p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ)) (j : ℕ) =>
          if j == p.2.1 || j == p.2.2 then (0 : ℚ) / (1 : ℚ)
          else (1 : ℚ) / ((p.1.1.1 + p.1.1.2 + 2 - 2 : ℕ) : ℚ))
        (range.comp (hN.comp hg1))
        ((ite (bool_or' (unary_beq (snd e1 encUnary) (fst e1 encUnary).snd'.fst')
              (unary_beq (snd e1 encUnary) (fst e1 encUnary).snd'.snd'))
            (computableInPolyTime_ratUnary_divNat' (const 0) (const 1))
            (computableInPolyTime_ratUnary_divNat' (const 1)
              (unary_sub' (hN.comp (hg1.comp (fst e1 encUnary))) (const 2)))).of_enc_eq
          fun _ => by simp)
    have hp2 : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
          (List.range ((2 * (p.1.1.1 + p.1.1.2 + 2) - 2 * p.1.1.2 - 2) -
            (p.1.1.1 + p.1.1.2 + 2))).map fun _ => (0 : ℚ) / (1 : ℚ))
        e1 (encList encRatUnary) :=
      mapWithInput (f := fun _ _ => (0 : ℚ) / (1 : ℚ))
        (range.comp (unary_sub' (hm.comp hg1) (hN.comp hg1)))
        ((computableInPolyTime_ratUnary_divNat' (const 0) (const 1)).of_enc_eq fun _ => by simp)
    exact listAppend' hp1 hp2
  exact (encMinBudgetUnary_mk_polyTime (encRatBudgetUnary_mk_polyTime hm hrows)
    (computableInPolyTime_ratUnary_divNat' hk (unary_sub' hN (const 2)))).of_enc_eq
    fun _ => rfl

/-- `reduceISToMinBudgetHalf` runs in polynomial time from `encIndependentSetInstance` to
`encMinBudgetUnary`. -/
theorem computableInPolyTime_reduceISToMinBudgetHalf :
    ComputableInPolyTime reduceISToMinBudgetHalf encIndependentSetInstance encMinBudgetUnary := by
  have hG : ComputableInPolyTime IndependentSetInstance.graph encIndependentSetInstance encGraph :=
    encIndependentSetInstance_graph_polyTime id'
  have hm_in : ComputableInPolyTime IndependentSetInstance.m encIndependentSetInstance encNat :=
    encIndependentSetInstance_m_polyTime id'
  have hn0 : ComputableInPolyTime
      (fun x : IndependentSetInstance => x.graph.distinctVertices.length)
      encIndependentSetInstance encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hkmin : ComputableInPolyTime
      (fun x : IndependentSetInstance =>
        Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length (encNat x.m).reverse)
      encIndependentSetInstance encUnary :=
    bitsBoundedBinaryValueWithInput hn0 (bitsReverse.comp (encoding_comp hm_in))
  have h0q : ComputableInPolyTime (fun _ : IndependentSetInstance => (0 : ℚ))
      encIndependentSetInstance encRatUnary :=
    (computableInPolyTime_ratUnary_divNat' (const 0) (const 1)).of_enc_eq fun _ => by simp
  have h1q : ComputableInPolyTime (fun _ : IndependentSetInstance => (1 : ℚ))
      encIndependentSetInstance encRatUnary :=
    (computableInPolyTime_ratUnary_divNat' (const 1) (const 1)).of_enc_eq fun _ => by simp
  have hyes : ComputableInPolyTime
      (fun _ : IndependentSetInstance => (⟨⟨2, [[1, 0]]⟩, 0⟩ : MinBudgetInstance))
      encIndependentSetInstance encMinBudgetUnary :=
    encMinBudgetUnary_mk_polyTime
      (encRatBudgetUnary_mk_polyTime (const 2)
        (cons' (cons' h1q (cons' h0q (const ([] : List ℚ)))) (const ([] : List (List ℚ)))))
      h0q
  have hno : ComputableInPolyTime
      (fun _ : IndependentSetInstance => ((2, 2), [(0, 1)]))
      encIndependentSetInstance encNormGraph :=
    ((const 2).prod (const 2)).prod (cons' ((const 0).prod (const 1)) (const ([] : List (ℕ × ℕ))))
  exact (ite (ComputableInPolyTime.beq (unary_to_binary.comp hkmin) hm_in)
    (ite (unary_beq hkmin (const 0)) hyes
      (ite (unary_beq hkmin (const 1)) hyes
        (computableInPolyTime_buildMinBudgetHalfCore.comp
          ((hn0.prod hkmin).prod (computableInPolyTime_graphIndexEdges.comp hG)))))
    (computableInPolyTime_buildMinBudgetHalfCore.comp hno)).of_enc_eq fun _ => rfl

private lemma buildMinBudgetHalfCore_spec {n₀ k : ℕ} {es₀ : List (ℕ × ℕ)}
    (hk2 : 2 ≤ k) (hkn : k ≤ n₀) (hes₀ : ∀ e ∈ es₀, e.1 < e.2 ∧ e.2 < n₀) :
    let M := buildMinBudgetHalfCore n₀ k es₀
    M.inst.IsTight ∧
    ((M ∈ TightMinBudgetSatHalf ↔
      ∃ S : Finset (Fin n₀), S.card = k ∧
        ∀ e ∈ es₀, ∀ (hu : e.1 < n₀) (hv : e.2 < n₀), ¬ (⟨e.1, hu⟩ ∈ S ∧ ⟨e.2, hv⟩ ∈ S)) ∧
     (M ∈ MinBudgetSatHalf ↔
      ∃ S : Finset (Fin n₀), S.card = k ∧
        ∀ e ∈ es₀, ∀ (hu : e.1 < n₀) (hv : e.2 < n₀), ¬ (⟨e.1, hu⟩ ∈ S ∧ ⟨e.2, hv⟩ ∈ S))) := by
  classical
  set N := n₀ + k + 2
  set m := 2 * N - 2 * k - 2
  have hN_ge : 2 * k + 2 ≤ N := by omega
  have hm_ge : N ≤ m := by omega
  have hm_even : m = 2 * (N - k - 1) := by omega
  let univEdges : List (ℕ × ℕ) := (List.range N).flatMap fun u =>
    ((List.range N).filter fun v => decide (u < v) && decide (n₀ ≤ v)).map fun v => (u, v)
  let es := es₀ ++ univEdges
  have hmem_univ : ∀ u v : ℕ, (u, v) ∈ univEdges ↔ u < v ∧ v < N ∧ n₀ ≤ v := by
    intro u v
    simp only [univEdges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
      Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
    exact ⟨fun ⟨_, _, _, ⟨hv, hlt, hge⟩, rfl, rfl⟩ => ⟨hlt, hv, hge⟩,
      fun ⟨hlt, hv, hge⟩ => ⟨u, hlt.trans hv, v, ⟨hv, hlt, hge⟩, rfl, rfl⟩⟩
  have hes_wf : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < N := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨a, b⟩ := hes₀ e h1; exact ⟨a, by omega⟩
    · obtain ⟨a, b, _⟩ := (hmem_univ e.1 e.2).mp h2; exact ⟨a, b⟩
  set M := buildMinBudgetHalfCore n₀ k es₀
  have hm_eq : M.inst.numProjects = m := rfl
  have hna_eq : M.inst.numAgents = es.length := by
    simp [RatBudgetInstance.numAgents_eq_length, M, buildMinBudgetHalfCore, es, univEdges, N]
  have htight : M.inst.IsTight := by
    have hsum_row : ∀ e ∈ es,
        (((List.range N).map fun j =>
            if j == e.1 || j == e.2 then (0 : ℚ) / 1 else (1 : ℚ) / ((N - 2 : ℕ) : ℚ)) ++
         ((List.range (m - N)).map fun _ => (0 : ℚ) / 1)).sum = 1 := by
      intro e he
      obtain ⟨hlt, hv⟩ := hes_wf e he
      rw [List.sum_append, list_sum_range_twoHot N e.1 e.2 hlt hv]
      have hNm2 : ((N - 2 : ℕ) : ℚ) ≠ 0 := by
        exact_mod_cast (show N - 2 ≠ 0 by omega)
      simp [hNm2]
    refine ⟨fun row hrow => ?_, fun row hrow => ?_⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hrow
      refine ⟨by simp [hm_eq]; omega, fun q hq => ?_, (hsum_row e he).le⟩
      rcases List.mem_append.mp hq with h1 | h2
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; split_ifs <;> positivity
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; positivity
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hrow
      exact hsum_row e he
  have hv0 : M.inst.IsValid := htight.1
  have hdem_eq : ∀ (i : Fin M.inst.numAgents) (j : Fin M.inst.numProjects),
      (M.inst.toRealInstance hv0).demand i j =
        if j.val < N ∧ j.val ≠ (es[i.val]'(hna_eq ▸ i.isLt)).1 ∧
            j.val ≠ (es[i.val]'(hna_eq ▸ i.isLt)).2 then
          (1 : ℝ) / ((N - 2 : ℕ) : ℝ)
        else 0 := by
    intro i j
    rw [RatBudgetInstance.toRealInstance_demand,
      RatBudgetInstance.demandAt_eq_row_getD i.isLt]
    have hi_es : i.val < es.length := hna_eq ▸ i.isLt
    have hdem_list : M.inst.demands = es.map fun e =>
        ((List.range N).map fun r =>
          if r == e.1 || r == e.2 then (0 : ℚ) / 1 else (1 : ℚ) / ((N - 2 : ℕ) : ℚ)) ++
        ((List.range (m - N)).map fun _ => (0 : ℚ) / 1) := rfl
    have hget_row : (M.inst.demands[i.val]'(i.isLt)).getD j.val 0 =
        (((List.range N).map fun r =>
          if r == (es[i.val]'hi_es).1 || r == (es[i.val]'hi_es).2 then
            (0 : ℚ) / 1
          else (1 : ℚ) / ((N - 2 : ℕ) : ℚ)) ++
        ((List.range (m - N)).map fun _ => (0 : ℚ) / 1)).getD j.val 0 := by
      have h1 : M.inst.demands[i.val]? = some (M.inst.demands[i.val]'(i.isLt)) :=
        List.getElem?_eq_getElem i.isLt
      have h2 : M.inst.demands[i.val]? = some
          (((List.range N).map fun r =>
            if r == (es[i.val]'hi_es).1 || r == (es[i.val]'hi_es).2 then
              (0 : ℚ) / 1
            else (1 : ℚ) / ((N - 2 : ℕ) : ℚ)) ++
          ((List.range (m - N)).map fun _ => (0 : ℚ) / 1)) := by
        rw [hdem_list, List.getElem?_map, List.getElem?_eq_getElem hi_es, Option.map_some]
      rw [Option.some.inj (h1.symm.trans h2)]
    rw [hget_row]
    by_cases hjN : j.val < N
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hjN]),
        List.getElem?_map, List.getElem?_range hjN, Option.map_some, Option.getD_some]
      simp only [Bool.or_eq_true, beq_iff_eq, hjN, true_and]
      by_cases hje : j.val = es[i.val].1 ∨ j.val = es[i.val].2
      · have hnot : ¬ (j.val ≠ es[i.val].1 ∧ j.val ≠ es[i.val].2) := by tauto
        rw [ite_eq_left hje, ite_eq_right hnot]; simp
      · have hyes : j.val ≠ es[i.val].1 ∧ j.val ≠ es[i.val].2 := by tauto
        rw [ite_eq_right hje, ite_eq_left hyes]; simp
    · have hjr : j.val - N < m - N := by have hjl : j.val < m := j.isLt; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range, List.getElem?_map,
        List.getElem?_range hjr, Option.map_some, Option.getD_some]
      have hnot : ¬ (j.val < N ∧ j.val ≠ es[i.val].1 ∧ j.val ≠ es[i.val].2) := fun h => hjN h.1
      rw [ite_eq_right hnot]; simp
  have hNm2_pos : (0 : ℝ) < ((N - 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < N - 2 by omega)
  have hcore : (M.inst.toRealInstance hv0).MinBudgetSat ((M.inst.numProjects : ℝ) / 2)
      ((k : ℝ) / ((N - 2 : ℕ) : ℝ)) ↔
      ∃ S : Finset (Fin n₀), S.card = k ∧
        ∀ e ∈ es₀, ∀ (hu : e.1 < n₀) (hv : e.2 < n₀), ¬ (⟨e.1, hu⟩ ∈ S ∧ ⟨e.2, hv⟩ ∈ S) := by
    constructor
    · rintro ⟨x, hxa, hxb, hsat⟩
      let S : Finset (Fin N) := Finset.univ.filter fun u : Fin N =>
        (1 : ℝ) / ((N - 2 : ℕ) : ℝ) ≤ x ⟨u.val, hm_eq.symm ▸ (by omega : u.val < m)⟩
      let embN : Fin N ↪ Fin M.inst.numProjects :=
        ⟨fun u => ⟨u.val, hm_eq.symm ▸ (by omega : u.val < m)⟩,
          fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hScard_le : S.card ≤ k := by
        have hmul : (S.card : ℝ) * (1 / ((N - 2 : ℕ) : ℝ)) ≤ (k : ℝ) / ((N - 2 : ℕ) : ℝ) := by
          calc
            (S.card : ℝ) * (1 / ((N - 2 : ℕ) : ℝ))
              = ∑ _u ∈ S, ((1 : ℝ) / ((N - 2 : ℕ) : ℝ)) := by simp
            _ ≤ ∑ u ∈ S, x (embN u) := Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
            _ = ∑ j ∈ S.map embN, x j := (Finset.sum_map S embN x).symm
            _ ≤ ∑ j, x j := Finset.sum_le_univ_sum_of_nonneg hxa
            _ = totalBudget x := (totalBudget_eq_sum x).symm
            _ ≤ (k : ℝ) / ((N - 2 : ℕ) : ℝ) := hxb
        rw [mul_one_div, div_le_div_iff_of_pos_right hNm2_pos] at hmul
        exact_mod_cast hmul
      -- For every edge `e = (u, v) ∈ es`, `k - 1 ≤ (S \ {u, v}).card`.
      have hedge_sdiff : ∀ e ∈ es, ∀ (hu : e.1 < N) (hv : e.2 < N),
          k - 1 ≤ ((S.erase ⟨e.1, hu⟩).erase ⟨e.2, hv⟩).card := by
        intro e he hu hv
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he
        have hne : (⟨es[idx].1, hu⟩ : Fin N) ≠ ⟨es[idx].2, hv⟩ := fun h =>
          (hes_wf es[idx] (List.getElem_mem hidx)).1.ne (congrArg Fin.val h)
        have hsi := hsat ⟨idx, hna_eq.symm ▸ hidx⟩
        rw [BudgetDivisionInstance.satisfies_iff_covers, covers_half_iff,
          coverCount_eq_card_filter] at hsi
        let tail : Finset (Fin M.inst.numProjects) := Finset.univ.filter fun j => N ≤ j.val
        have htail_card : tail.card = m - N := by
          rw [← Finset.card_range (m - N)]
          refine Finset.card_bij (s := tail) (t := Finset.range (m - N))
            (fun (j : Fin M.inst.numProjects) _ => j.val - N)
            (fun j hj => by
              have h1 : N ≤ j.val := (Finset.mem_filter.mp hj).2
              have h2 : j.val < m := hm_eq ▸ j.isLt
              exact Finset.mem_range.mpr (by omega))
            (fun a ha b hb h => by
              have h1 : N ≤ a.val := (Finset.mem_filter.mp ha).2
              have h2 : N ≤ b.val := (Finset.mem_filter.mp hb).2
              exact Fin.ext (by omega))
            (fun r hr => ⟨⟨N + r, hm_eq.symm ▸ (by have := Finset.mem_range.mp hr; omega)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only []; omega⟩,
              by simp only []; omega⟩)
        let good : Finset (Fin M.inst.numProjects) :=
          insert (embN ⟨es[idx].1, hu⟩) (insert (embN ⟨es[idx].2, hv⟩)
            (((S.erase ⟨es[idx].1, hu⟩).erase ⟨es[idx].2, hv⟩).map embN ∪ tail))
        have hsub : (Finset.univ.filter fun j : Fin M.inst.numProjects =>
            (M.inst.toRealInstance hv0).demand ⟨idx, hna_eq.symm ▸ hidx⟩ j ≤ x j) ⊆ good := by
          intro j hj
          have hle := (Finset.mem_filter.mp hj).2
          rw [hdem_eq ⟨idx, hna_eq.symm ▸ hidx⟩ j] at hle
          by_cases hjN : j.val < N
          · by_cases hj1 : j.val = es[idx].1
            · exact Finset.mem_insert.mpr (Or.inl (Fin.ext hj1))
            · by_cases hj2 : j.val = es[idx].2
              · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (Fin.ext hj2)))
              · rw [ite_eq_left ⟨hjN, hj1, hj2⟩] at hle
                have hmemS : (⟨j.val, hjN⟩ : Fin N) ∈ S :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
                have hne1 : (⟨j.val, hjN⟩ : Fin N) ≠ ⟨es[idx].1, hu⟩ :=
                  fun h => hj1 (congrArg Fin.val h)
                have hne2 : (⟨j.val, hjN⟩ : Fin N) ≠ ⟨es[idx].2, hv⟩ :=
                  fun h => hj2 (congrArg Fin.val h)
                exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
                  (Finset.mem_map.mpr ⟨⟨j.val, hjN⟩,
                    Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, hmemS⟩⟩, rfl⟩)))
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)))
        have hgood_card :
            good.card ≤ 2 + ((S.erase ⟨es[idx].1, hu⟩).erase ⟨es[idx].2, hv⟩).card + (m - N) := by
          let inner := ((S.erase ⟨es[idx].1, hu⟩).erase ⟨es[idx].2, hv⟩).map embN
          have c1 := Finset.card_insert_le (embN ⟨es[idx].1, hu⟩)
            (insert (embN ⟨es[idx].2, hv⟩) (inner ∪ tail))
          have c2 := Finset.card_insert_le (embN ⟨es[idx].2, hv⟩) (inner ∪ tail)
          have c3 := Finset.card_union_le inner tail
          rw [Finset.card_map, htail_card] at c3
          change (insert (embN ⟨es[idx].1, hu⟩)
            (insert (embN ⟨es[idx].2, hv⟩) (inner ∪ tail))).card ≤ _
          omega
        have hle_good := (Finset.card_le_card hsub).trans hgood_card
        omega
      -- Choose two distinct universal vertices outside `S` (possible since `|U| = k + 2 > |S| +
      -- 1`).
      let U : Finset (Fin N) := Finset.univ.filter fun w : Fin N => n₀ ≤ w.val
      have hU_card : U.card = k + 2 := by
        rw [← Finset.card_range (k + 2)]
        refine Finset.card_bij (s := U) (t := Finset.range (k + 2))
          (fun (w : Fin N) _ => w.val - n₀)
          (fun w hw => by
            have := (Finset.mem_filter.mp hw).2; have := w.isLt
            exact Finset.mem_range.mpr (by omega))
          (fun a ha b hb h => by
            have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
            exact Fin.ext (by omega))
          (fun r hr => ⟨⟨n₀ + r, by have := Finset.mem_range.mp hr; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
      have hUS_card : 2 ≤ (U \ S).card := by
        have := Finset.card_sdiff_add_card_inter U S
        have hinter : (U ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq hUS_card
      obtain ⟨w₁, w₂, hw12, rfl⟩ := Finset.card_eq_two.mp hP_card
      have hw1 : w₁ ∈ U ∧ w₁ ∉ S := Finset.mem_sdiff.mp (hP_sub (by simp))
      have hw2 : w₂ ∈ U ∧ w₂ ∉ S := Finset.mem_sdiff.mp (hP_sub (by simp))
      have hScard_ge1 : k - 1 ≤ S.card := by
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hw12) with hlt | hgt
        · have he : (w₁.val, w₂.val) ∈ es := List.mem_append_right _
            ((hmem_univ w₁.val w₂.val).mpr ⟨hlt, w₂.isLt, (Finset.mem_filter.mp hw2.1).2⟩)
          have hs := hedge_sdiff _ he w₁.isLt w₂.isLt
          simpa [Finset.erase_eq_of_notMem hw1.2, Finset.erase_eq_of_notMem hw2.2] using hs
        · have he : (w₂.val, w₁.val) ∈ es := List.mem_append_right _
            ((hmem_univ w₂.val w₁.val).mpr ⟨hgt, w₁.isLt, (Finset.mem_filter.mp hw1.1).2⟩)
          have hs := hedge_sdiff _ he w₂.isLt w₁.isLt
          simpa [Finset.erase_eq_of_notMem hw1.2, Finset.erase_eq_of_notMem hw2.2] using hs
      -- In fact `S.card = k`: pick `s ∈ S` (`S.card ≥ k - 1 ≥ 1`) and use edge `(s, w₁)`!
      have hScard_eq : S.card = k := by
        obtain ⟨s, hs_mem⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
        have hsw : s ≠ w₁ := fun h => hw1.2 (h ▸ hs_mem)
        have herase : k - 1 ≤ (S.erase s).card := by
          rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hsw) with hlt | hgt
          · have he : (s.val, w₁.val) ∈ es := List.mem_append_right _
              ((hmem_univ s.val w₁.val).mpr ⟨hlt, w₁.isLt, (Finset.mem_filter.mp hw1.1).2⟩)
            have hsd := hedge_sdiff _ he s.isLt w₁.isLt
            rwa [Finset.erase_eq_of_notMem (fun h => hw1.2 (Finset.mem_of_mem_erase h))] at hsd
          · have he : (w₁.val, s.val) ∈ es := List.mem_append_right _
              ((hmem_univ w₁.val s.val).mpr ⟨hgt, s.isLt, by
                have := (Finset.mem_filter.mp hw1.1).2; omega⟩)
            have hsd := hedge_sdiff _ he w₁.isLt s.isLt
            rwa [Finset.erase_eq_of_notMem hw1.2] at hsd
        rw [Finset.card_erase_of_mem hs_mem] at herase
        omega
      -- No edge in `es` has both endpoints in `S`.
      have hindep : ∀ e ∈ es, ∀ (hu : e.1 < N) (hv : e.2 < N),
          ¬ (⟨e.1, hu⟩ ∈ S ∧ ⟨e.2, hv⟩ ∈ S) := by
        intro e he hu hv ⟨h1, h2⟩
        have hne : (⟨e.2, hv⟩ : Fin N) ≠ ⟨e.1, hu⟩ := fun h =>
          (hes_wf e he).1.ne (congrArg Fin.val h).symm
        have hsd := hedge_sdiff e he hu hv
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, h2⟩),
          Finset.card_erase_of_mem h1, hScard_eq] at hsd
        omega
      -- Every `s ∈ S` satisfies `s.val < n₀` (if `s.val ≥ n₀`, pick another `s' ∈ S` since `k ≥ 2`;
      -- `(s, s')` is a universal edge in `es`, contradiction!).
      have hS_lt : ∀ s ∈ S, s.val < n₀ := by
        intro s hs
        by_contra hge
        have hex : ∃ s' ∈ S, s' ≠ s := by
          obtain ⟨s', hs'⟩ := Finset.card_pos.mp (show 0 < (S.erase s).card by
            rw [Finset.card_erase_of_mem hs, hScard_eq]; omega)
          exact ⟨s', Finset.mem_of_mem_erase hs', (Finset.mem_erase.mp hs').1⟩
        obtain ⟨s', hs', hne⟩ := hex
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact hindep (s'.val, s.val)
            (List.mem_append_right _ ((hmem_univ _ _).mpr ⟨hlt, s.isLt, by omega⟩))
            s'.isLt s.isLt ⟨hs', hs⟩
        · exact hindep (s.val, s'.val)
            (List.mem_append_right _ ((hmem_univ _ _).mpr ⟨hgt, s'.isLt, by omega⟩))
            s.isLt s'.isLt ⟨hs, hs'⟩
      let S₀ : Finset (Fin n₀) := Finset.univ.filter fun u : Fin n₀ =>
        (⟨u.val, by omega⟩ : Fin N) ∈ S
      have hS₀_card : S₀.card = k := by
        rw [← hScard_eq]
        refine Finset.card_bij (s := S₀) (t := S)
          (fun (u : Fin n₀) _ => (⟨u.val, by omega⟩ : Fin N))
          (fun u hu => (Finset.mem_filter.mp hu).2)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun s hs => ⟨⟨s.val, hS_lt s hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩)
      refine ⟨S₀, hS₀_card, fun e he hu hv ⟨h1, h2⟩ => ?_⟩
      exact hindep e (List.mem_append_left _ he) (by omega) (by omega)
        ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
    · rintro ⟨S₀, hcard₀, hindep₀⟩
      let emb0 : Fin n₀ ↪ Fin M.inst.numProjects :=
        ⟨fun u => ⟨u.val, by rw [hm_eq]; omega⟩,
          fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      let S : Finset (Fin M.inst.numProjects) := S₀.map emb0
      let x : Fin M.inst.numProjects → ℝ :=
        fun j => if j ∈ S then (1 : ℝ) / ((N - 2 : ℕ) : ℝ) else 0
      have hxa : IsAllocation x := fun j => by dsimp [x]; split_ifs <;> positivity
      have hxb : totalBudget x ≤ (k : ℝ) / ((N - 2 : ℕ) : ℝ) := by
        rw [totalBudget_eq_sum]
        have hs : ∑ j, x j = (S.card : ℝ) * (1 / ((N - 2 : ℕ) : ℝ)) := by simp [x]
        rw [hs, Finset.card_map, hcard₀, mul_one_div]
      refine ⟨x, hxa, hxb, fun i => ?_⟩
      rw [BudgetDivisionInstance.satisfies_iff_covers, covers_half_iff, coverCount_eq_card_filter]
      have hi_es : i.val < es.length := hna_eq ▸ i.isLt
      obtain ⟨hlt_e, hv_e⟩ := hes_wf es[i.val] (List.getElem_mem hi_es)
      have hu_e : es[i.val].1 < N := hlt_e.trans hv_e
      let ju : Fin M.inst.numProjects := ⟨es[i.val].1, by rw [hm_eq]; omega⟩
      let jv : Fin M.inst.numProjects := ⟨es[i.val].2, by rw [hm_eq]; omega⟩
      have hnot_both : ¬ (ju ∈ S ∧ jv ∈ S) := by
        rintro ⟨h1, h2⟩
        obtain ⟨u₀, hu₀, hequ⟩ := Finset.mem_map.mp h1
        obtain ⟨v₀, hv₀, heqv⟩ := Finset.mem_map.mp h2
        have hvu : u₀.val = es[i.val].1 := congrArg Fin.val hequ
        have hvv : v₀.val = es[i.val].2 := congrArg Fin.val heqv
        rcases List.mem_append.mp (List.getElem_mem hi_es) with hes1 | hes2
        · have hu_eq : (⟨es[i.val].1, hvu ▸ u₀.isLt⟩ : Fin n₀) = u₀ := Fin.ext hvu.symm
          have hv_eq : (⟨es[i.val].2, hvv ▸ v₀.isLt⟩ : Fin n₀) = v₀ := Fin.ext hvv.symm
          exact hindep₀ es[i.val] hes1 (hvu ▸ u₀.isLt) (hvv ▸ v₀.isLt)
            ⟨hu_eq.symm ▸ hu₀, hv_eq.symm ▸ hv₀⟩
        · have hge : n₀ ≤ es[i.val].2 := ((hmem_univ es[i.val].1 es[i.val].2).mp hes2).2.2
          have hlt0 : v₀.val < n₀ := v₀.isLt
          omega
      let Srem : Finset (Fin M.inst.numProjects) := (S.erase ju).erase jv
      have hSrem_card : k - 1 ≤ Srem.card := by
        have hSc : S.card = k := by rw [Finset.card_map, hcard₀]
        by_cases h1 : ju ∈ S
        · have h2 : jv ∉ S.erase ju := fun h => hnot_both ⟨h1, Finset.mem_of_mem_erase h⟩
          simp [Srem, Finset.erase_eq_of_notMem h2, Finset.card_erase_of_mem h1, hSc]
        · rw [show Srem = S.erase jv by simp [Srem, Finset.erase_eq_of_notMem h1]]
          by_cases h2 : jv ∈ S
          · rw [Finset.card_erase_of_mem h2, hSc]
          · rw [Finset.erase_eq_of_notMem h2, hSc]; omega
      let tail : Finset (Fin M.inst.numProjects) :=
        Finset.univ.filter fun j : Fin M.inst.numProjects => N ≤ j.val
      have htail_card : tail.card = m - N := by
        rw [← Finset.card_range (m - N)]
        refine Finset.card_bij (s := tail) (t := Finset.range (m - N))
          (fun (j : Fin M.inst.numProjects) _ => j.val - N)
          (fun j hj => by
            have := (Finset.mem_filter.mp hj).2; have hjl : j.val < m := j.isLt
            exact Finset.mem_range.mpr (by omega))
          (fun a ha b hb h => by
            have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
            exact Fin.ext (by omega))
          (fun r hr => ⟨⟨N + r, by have := Finset.mem_range.mp hr; change N + r < m; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only []; omega⟩,
            by simp only []; omega⟩)
      let good : Finset (Fin M.inst.numProjects) := insert ju (insert jv (Srem ∪ tail))
      have hdisj_rt : Disjoint Srem tail := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        have hS : j ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1)
        obtain ⟨u₀, _, rfl⟩ := Finset.mem_map.mp hS
        have hgeN : N ≤ u₀.val := (Finset.mem_filter.mp h2).2
        have hlt0 : u₀.val < n₀ := u₀.isLt
        omega
      have hjv_not : jv ∉ Srem ∪ tail := by
        intro hmem
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact (Finset.mem_erase.mp h1).1 rfl
        · have : N ≤ jv.val := (Finset.mem_filter.mp h2).2
          change N ≤ es[i.val].2 at this; omega
      have hju_not : ju ∉ insert jv (Srem ∪ tail) := by
        intro hmem
        rcases Finset.mem_insert.mp hmem with heq | hmem'
        · have : es[i.val].1 = es[i.val].2 := congrArg Fin.val heq; omega
        · rcases Finset.mem_union.mp hmem' with h1 | h2
          · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase h1)).1 rfl
          · have : N ≤ ju.val := (Finset.mem_filter.mp h2).2
            change N ≤ es[i.val].1 at this; omega
      have hgood_card : N - k - 1 ≤ good.card := by
        dsimp only [good]
        rw [Finset.card_insert_of_notMem hju_not, Finset.card_insert_of_notMem hjv_not,
          Finset.card_union_of_disjoint hdisj_rt, htail_card]
        omega
      have hgood_sub : good ⊆ Finset.univ.filter (fun j : Fin M.inst.numProjects =>
          (M.inst.toRealInstance hv0).demand i j ≤ x j) := by
        intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hdem_eq i j]
        rcases Finset.mem_insert.mp hj with rfl | hj1
        · rw [ite_eq_right (by dsimp [ju]; tauto)]; exact hxa _
        · rcases Finset.mem_insert.mp hj1 with rfl | hj2
          · rw [ite_eq_right (by dsimp [jv]; tauto)]; exact hxa _
          · rcases Finset.mem_union.mp hj2 with hsr | htl
            · have hS : j ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hsr)
              dsimp [x]; rw [ite_eq_left hS]
              split_ifs
              · exact le_rfl
              · positivity
            · have := (Finset.mem_filter.mp htl).2
              rw [ite_eq_right (by omega)]; exact hxa _
      have hcc := hgood_card.trans (Finset.card_le_card hgood_sub)
      omega
  have hbud_cast : (M.budget : ℝ) = (k : ℝ) / ((N - 2 : ℕ) : ℝ) := by
    change (((k : ℚ) / ((N - 2 : ℕ) : ℚ) : ℚ) : ℝ) = _
    simp
  refine ⟨htight, ?_, ?_⟩
  · constructor
    · rintro ⟨_, _, hs⟩; exact hcore.mp (by rwa [← hbud_cast])
    · intro hs; exact ⟨hv0, htight, by rw [hbud_cast]; exact hcore.mpr hs⟩
  · constructor
    · rintro ⟨_, hs⟩; exact hcore.mp (by rwa [← hbud_cast])
    · intro hs; exact ⟨hv0, by rw [hbud_cast]; exact hcore.mpr hs⟩

/-- Correctness of `reduceISToMinBudgetHalf`. -/
theorem reduceISToMinBudgetHalf_mem_iff (x : IndependentSetInstance) :
    (reduceISToMinBudgetHalf x ∈ TightMinBudgetSatHalf ↔ x ∈ IndependentSet) ∧
    (reduceISToMinBudgetHalf x ∈ MinBudgetSatHalf ↔ x ∈ IndependentSet) := by
  classical
  set G := x.graph
  set vs := G.distinctVertices
  set n₀ := vs.length
  have hkmin_eq : Cslib.BitString.boundedBinaryValue n₀ (encNat x.m).reverse = min n₀ x.m := by
    rw [encNat_apply, Cslib.BitString.boundedBinaryValue_eq,
      Cslib.BitString.binaryValue_reverse_bits]
  let yesInst : MinBudgetInstance := ⟨⟨2, [[1, 0]]⟩, 0⟩
  have hyes : yesInst ∈ TightMinBudgetSatHalf ∧ yesInst ∈ MinBudgetSatHalf := by
    have ht : yesInst.inst.IsTight := by
      refine ⟨fun row hrow => ?_, fun row hrow => ?_⟩
      · have hr : row = [1, 0] := List.mem_singleton.mp hrow
        subst hr
        refine ⟨rfl, fun q hq => ?_, by norm_num⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> norm_num
      · rw [List.mem_singleton.mp hrow]; norm_num
    have hmb : (yesInst.inst.toRealInstance ht.1).MinBudgetSat ((2 : ℝ) / 2) 0 := by
      refine ⟨0, fun _ => le_rfl, by simp [totalBudget_eq_sum], fun i => ?_⟩
      rw [BudgetDivisionInstance.satisfies_iff_covers, covers_iff]
      have h1 : 1 ≤ coverCount (0 : Fin 2 → ℝ) ((yesInst.inst.toRealInstance ht.1).demand i) := by
        rw [coverCount_eq_card_filter]
        refine Finset.one_le_card.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hi : i.val = 0 := by
          have := i.isLt; simp [RatBudgetInstance.numAgents_eq_length, yesInst] at this; omega
        rw [RatBudgetInstance.toRealInstance_demand,
          RatBudgetInstance.demandAt_eq_getElem ht.1 i.isLt (by decide)]
        simp [yesInst, hi]
      have : (1 : ℝ) ≤
          (coverCount (0 : Fin 2 → ℝ) ((yesInst.inst.toRealInstance ht.1).demand i) : ℝ) := by
        exact_mod_cast h1
      linarith
    exact ⟨⟨ht.1, ht, by simpa [yesInst] using hmb⟩, ⟨ht.1, by simpa [yesInst] using hmb⟩⟩
  have hno : buildMinBudgetHalfCore 2 2 [(0, 1)] ∉ TightMinBudgetSatHalf ∧
      buildMinBudgetHalfCore 2 2 [(0, 1)] ∉ MinBudgetSatHalf := by
    have hsp := buildMinBudgetHalfCore_spec (n₀ := 2) (k := 2) (es₀ := [(0, 1)])
      le_rfl le_rfl (by simp)
    have himp : ¬ ∃ S : Finset (Fin 2), S.card = 2 ∧
        ∀ e ∈ ([(0, 1)] : List (ℕ × ℕ)), ∀ (hu : e.1 < 2) (hv : e.2 < 2),
          ¬ (⟨e.1, hu⟩ ∈ S ∧ ⟨e.2, hv⟩ ∈ S) := by
      rintro ⟨S, hcard, hind⟩
      have huniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
      exact hind (0, 1) (by simp) (by decide) (by decide) ⟨by simp [huniv], by simp [huniv]⟩
    exact ⟨fun h => himp (hsp.2.1.mp h), fun h => himp (hsp.2.2.mp h)⟩
  unfold reduceISToMinBudgetHalf
  by_cases hle : x.m ≤ n₀
  · have hmin : Cslib.BitString.boundedBinaryValue n₀ (encNat x.m).reverse = x.m :=
      hkmin_eq.trans (Nat.min_eq_right hle)
    have hbeq : (Cslib.BitString.boundedBinaryValue n₀ (encNat x.m).reverse == x.m) = true :=
      beq_iff_eq.mpr hmin
    dsimp only
    rw [ite_eq_left hbeq, hmin]
    by_cases hm0 : x.m = 0
    · rw [ite_eq_left (beq_iff_eq.mpr hm0)]
      have hx_in : x ∈ IndependentSet := by
        rw [mem_IndependentSet_iff, hm0]
        exact ⟨∅, fun _ h => False.elim (Finset.notMem_empty _ h),
          ⟨fun _ h => False.elim (Finset.notMem_empty _ h), rfl⟩⟩
      exact ⟨iff_of_true hyes.1 hx_in, iff_of_true hyes.2 hx_in⟩
    · have hm0f : (x.m == 0) = false := beq_eq_false_iff_ne.mpr hm0
      rw [hm0f]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hm1 : x.m = 1
      · rw [ite_eq_left (beq_iff_eq.mpr hm1)]
        have hn_pos : 0 < vs.length := by omega
        have hx_in : x ∈ IndependentSet := by
          rw [mem_IndependentSet_iff, hm1]
          refine ⟨{vs[0]}, fun v hv => ?_, ?_⟩
          · rw [Finset.mem_singleton.mp hv]
            exact G.mem_distinctVertices.mp (List.getElem_mem hn_pos)
          · exact ⟨fun u hu v hv hne =>
              absurd ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm) hne,
              Finset.card_singleton _⟩
        exact ⟨iff_of_true hyes.1 hx_in, iff_of_true hyes.2 hx_in⟩
      · have hm1f : (x.m == 1) = false := beq_eq_false_iff_ne.mpr hm1
        rw [hm1f]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hk2 : 2 ≤ x.m := by omega
        have hes_wf : ∀ e ∈ graphIndexEdges G, e.1 < e.2 ∧ e.2 < n₀ :=
          fun _ he => ⟨(mem_graphIndexEdges.mp he).1, (mem_graphIndexEdges.mp he).2.1⟩
        have hsp := buildMinBudgetHalfCore_spec hk2 hle hes_wf
        have his_iff : x ∈ IndependentSet ↔
            ∃ S : Finset (Fin n₀), S.card = x.m ∧
              ∀ e ∈ graphIndexEdges G, ∀ (hu : e.1 < n₀) (hv : e.2 < n₀),
                ¬ (⟨e.1, hu⟩ ∈ S ∧ ⟨e.2, hv⟩ ∈ S) := by
          rw [mem_IndependentSet_iff]
          let toVert : Fin n₀ ↪ ℕ :=
            ⟨fun i => vs.getD i.val 0, fun a b h => by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a.isLt,
                List.getElem?_eq_getElem b.isLt, Option.getD_some] at h
              exact Fin.ext
                ((G.nodup_distinctVertices.getElem_inj_iff (hi := a.isLt) (hj := b.isLt)).mp h)⟩
          constructor
          · rintro ⟨T, hTV, hind, hcard⟩
            let S : Finset (Fin n₀) := Finset.univ.filter fun i => toVert i ∈ T
            have hmap : S.map toVert = T := by
              ext w
              simp only [Finset.mem_map, S, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨fun ⟨_, hi, he⟩ => he ▸ hi, fun hw => ?_⟩
              obtain ⟨i, hi, heq⟩ :=
                List.getElem_of_mem (G.mem_distinctVertices.mpr (hTV w hw))
              have hi' : i < vs.length := hi
              have htv : toVert ⟨i, hi'⟩ = w := by
                simp only [toVert, Function.Embedding.coeFn_mk, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem hi', Option.getD_some]
                exact heq
              exact ⟨⟨i, hi'⟩, htv.symm ▸ hw, htv⟩
            refine ⟨S, by rw [← Finset.card_map toVert, hmap, hcard],
              fun e he hu hv ⟨h1, h2⟩ => ?_⟩
            obtain ⟨hlt, _, hadj⟩ := mem_graphIndexEdges.mp he
            exact hind (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
              (fun h => hlt.ne (congrArg Fin.val (toVert.injective h))) hadj
          · rintro ⟨S, hcard, hind⟩
            refine ⟨S.map toVert, fun w hw => ?_, ⟨fun u hu v hv hne hadj => ?_,
              by rw [Finset.card_map, hcard]⟩⟩
            · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hw
              have htv : toVert i = vs[i.val] := by
                simp only [toVert, Function.Embedding.coeFn_mk, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem i.isLt, Option.getD_some]
              rw [htv]
              exact G.mem_distinctVertices.mp (List.getElem_mem i.isLt)
            · obtain ⟨iu, hiu, rfl⟩ := Finset.mem_map.mp hu
              obtain ⟨iv, hiv, rfl⟩ := Finset.mem_map.mp hv
              have hne_i : iu.val ≠ iv.val := fun h => hne (congrArg toVert (Fin.ext h))
              rcases Nat.lt_or_gt_of_ne hne_i with hlt | hgt
              · exact hind (iu.val, iv.val)
                  (mem_graphIndexEdges.mpr ⟨hlt, iv.isLt, by
                    simpa [toVert, vs, List.getD_eq_getElem?_getD] using hadj⟩)
                  iu.isLt iv.isLt ⟨hiu, hiv⟩
              · exact hind (iv.val, iu.val)
                  (mem_graphIndexEdges.mpr ⟨hgt, iu.isLt, by
                    simpa [toVert, vs, List.getD_eq_getElem?_getD] using hadj.symm⟩)
                  iv.isLt iu.isLt ⟨hiv, hiu⟩
        rw [his_iff]
        exact ⟨hsp.2.1, hsp.2.2⟩
  · have hbeq : (Cslib.BitString.boundedBinaryValue n₀ (encNat x.m).reverse == x.m) = false := by
      rw [hkmin_eq, beq_eq_false_iff_ne]; omega
    dsimp only
    rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hx_not : x ∉ IndependentSet := by
      rw [mem_IndependentSet_iff]
      rintro ⟨S, hSV, _, hcard⟩
      have hsub : S ⊆ vs.toFinset := fun v hv =>
        List.mem_toFinset.mpr (G.mem_distinctVertices.mpr (hSV v hv))
      have hc := Finset.card_le_card hsub
      rw [hcard, List.toFinset_card_of_nodup G.nodup_distinctVertices] at hc
      exact hle hc
    exact ⟨iff_of_false hno.1 hx_not, iff_of_false hno.2 hx_not⟩

/-- **Theorem 7 (strong and binary NP-completeness)** (`techreport.tex:1237-1286`):
`MIN-BUDGET-SAT(m / 2)` is strongly NP-complete (and NP-complete in binary), even on tight
instances. -/
theorem tightMinBudgetSatHalf_strongly_npComplete :
    NPComplete encMinBudgetUnary TightMinBudgetSatHalf ∧
    NPComplete encMinBudgetInstance TightMinBudgetSatHalf ∧
    NPComplete encMinBudgetUnary MinBudgetSatHalf ∧
    NPComplete encMinBudgetInstance MinBudgetSatHalf := by
  have ht_u : NPHard encMinBudgetUnary TightMinBudgetSatHalf :=
    IndependentSet_npHard.trans
      ⟨reduceISToMinBudgetHalf, computableInPolyTime_reduceISToMinBudgetHalf,
        fun x => (reduceISToMinBudgetHalf_mem_iff x).1.symm⟩
  have hg_u : NPHard encMinBudgetUnary MinBudgetSatHalf :=
    IndependentSet_npHard.trans
      ⟨reduceISToMinBudgetHalf, computableInPolyTime_reduceISToMinBudgetHalf,
        fun x => (reduceISToMinBudgetHalf_mem_iff x).2.symm⟩
  obtain ⟨⟨hgn_b, hgn_u⟩, ⟨htn_b, htn_u⟩⟩ := mem_NP_minBudgetSatHalf
  exact ⟨⟨htn_u, ht_u⟩, ⟨htn_b, npHard_minBudget_binary_of_unary ht_u⟩,
    ⟨hgn_u, hg_u⟩, ⟨hgn_b, npHard_minBudget_binary_of_unary hg_u⟩⟩

/-- **Theorem 7 (optimization function hardness)** (`techreport.tex:1237-1238`): no polynomial-time
algorithm computes the minimum total budget required to satisfy all agents at `τ = m / 2` (even
restricted to tight instances) unless `P = NP`. -/
theorem P_eq_NP_of_polyTime_minBudget_half {f : RatBudgetInstance → ℚ}
    (hf_poly : ComputableInPolyTime f encRatBudgetInstance encRat)
    (hf_spec : ∀ (I : RatBudgetInstance) (h : I.IsValid), I.IsTight →
      ((f I : ℚ) : ℝ) = (I.toRealInstance h).minTotalBudget ((I.numProjects : ℝ) / 2))
    {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc :=
  P_eq_NP_of_polyTime_minBudget
    (τ := fun m => (m : ℝ) / 2) (guard := RatBudgetInstance.isTightBool)
    RatBudgetInstance.computableInPolyTime_isTightBool
    (fun I _ _ => by linarith [Nat.cast_nonneg (α := ℝ) I.numProjects])
    (by ext M; simp [mem_tightMinBudgetSatHalf_iff])
    tightMinBudgetSatHalf_strongly_npComplete.2.1
    hf_poly (fun I h hg => hf_spec I h ((I.isTightBool_eq_true_iff).mp hg)) enc

/-! ### Section 5.2: Theorem 9 (Minimum total budget at `τ = m - 1` is strongly NP-hard) -/

/-- Polynomial-time reduction from `VertexCover` to `TightMinBudgetSatAllButOne`
(`techreport.tex:1366-1375`): `m = |V|`, each edge agent demands `1 / 2` on its two endpoints and
`0` elsewhere (tight), with target budget `k / 2`. -/
def reduceVCToMinBudgetAllButOne (x : VertexCoverInstance) : MinBudgetInstance :=
  let ((N, k), es) := normVC 1 x
  { inst :=
      { numProjects := N
        demands := es.map fun e =>
          (List.range N).map fun j =>
            if j == e.1 || j == e.2 then (1 : ℚ) / 2 else (0 : ℚ) / 1 }
    budget := (k : ℚ) / 2 }

/-- `reduceVCToMinBudgetAllButOne` runs in polynomial time from `encVertexCoverInstance` to
`encMinBudgetUnary`. -/
theorem computableInPolyTime_reduceVCToMinBudgetAllButOne :
    ComputableInPolyTime reduceVCToMinBudgetAllButOne encVertexCoverInstance encMinBudgetUnary := by
  have hbuild : ComputableInPolyTime
      (fun g : (ℕ × ℕ) × List (ℕ × ℕ) =>
        (⟨⟨g.1.1, g.2.map fun e =>
          (List.range g.1.1).map fun j =>
            if j == e.1 || j == e.2 then (1 : ℚ) / (2 : ℕ) else (0 : ℚ) / (1 : ℕ)⟩,
          (g.1.2 : ℚ) / (2 : ℕ)⟩ : MinBudgetInstance))
      encNormGraph encMinBudgetUnary := by
    have hN : ComputableInPolyTime (fun g : (ℕ × ℕ) × List (ℕ × ℕ) => g.1.1)
        encNormGraph encUnary := (fst _ _).fst'
    have hk : ComputableInPolyTime (fun g : (ℕ × ℕ) × List (ℕ × ℕ) => g.1.2)
        encNormGraph encUnary := (fst _ _).snd'
    have hes : ComputableInPolyTime (fun g : (ℕ × ℕ) × List (ℕ × ℕ) => g.2)
        encNormGraph (encList (encPair encUnary encUnary)) := snd _ _
    have hrows : ComputableInPolyTime
        (fun g : (ℕ × ℕ) × List (ℕ × ℕ) =>
          g.2.map fun e => (List.range g.1.1).map fun j =>
            if j == e.1 || j == e.2 then (1 : ℚ) / (2 : ℕ) else (0 : ℚ) / (1 : ℕ))
        encNormGraph (encList (encList encRatUnary)) := by
      refine mapWithInput hes ?_
      let enc1 := encPair encNormGraph (encPair encUnary encUnary)
      have hN1 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => p.1.1.1)
          enc1 encUnary := (fst _ _).fst'.fst'
      refine mapWithInput (range.comp hN1) ?_
      have hj := snd enc1 encUnary
      have he := (fst enc1 encUnary).snd'
      exact ite (bool_or' (unary_beq hj he.fst') (unary_beq hj he.snd'))
        (computableInPolyTime_ratUnary_divNat' (const 1) (const 2))
        (computableInPolyTime_ratUnary_divNat' (const 0) (const 1))
    exact encMinBudgetUnary_mk_polyTime (encRatBudgetUnary_mk_polyTime hN hrows)
      (computableInPolyTime_ratUnary_divNat' hk (const 2))
  exact (hbuild.comp (computableInPolyTime_normVC 1)).of_enc_eq fun x => by
    simp [reduceVCToMinBudgetAllButOne]

/-- Correctness of `reduceVCToMinBudgetAllButOne` (`techreport.tex:1371-1375`). -/
theorem reduceVCToMinBudgetAllButOne_mem_iff (x : VertexCoverInstance) :
    (reduceVCToMinBudgetAllButOne x ∈ TightMinBudgetSatAllButOne ↔ x ∈ VertexCover) ∧
    (reduceVCToMinBudgetAllButOne x ∈ MinBudgetSatAllButOne ↔ x ∈ VertexCover) := by
  classical
  have hspec := normVC_spec 1 x
  rcases hnv : normVC 1 x with ⟨⟨N, k⟩, es⟩
  simp only [hnv] at hspec
  rcases hspec with ⟨_, hkN, hN2, _, hes_wf, hvc_iff⟩
  let M := reduceVCToMinBudgetAllButOne x
  have htight : M.inst.IsTight := by
    have hsum : ∀ e ∈ es,
        ((List.range N).map fun j =>
          if j == e.1 || j == e.2 then (1 : ℚ) / 2 else (0 : ℚ) / 1).sum = 1 := by
      intro e he
      obtain ⟨hlt, hv⟩ := hes_wf e he
      rw [list_sum_range_twoHot N e.1 e.2 hlt hv]
      norm_num
    refine ⟨fun row hrow => ?_, fun row hrow => ?_⟩
    · simp only [M, reduceVCToMinBudgetAllButOne, hnv, List.mem_map] at hrow ⊢
      obtain ⟨e, he, rfl⟩ := hrow
      refine ⟨by simp, fun q hq => ?_, (hsum e he).le⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; split_ifs <;> norm_num
    · simp only [M, reduceVCToMinBudgetAllButOne, hnv, List.mem_map] at hrow
      obtain ⟨e, he, rfl⟩ := hrow; exact hsum e he
  have hm_eq : M.inst.numProjects = N := by simp [M, reduceVCToMinBudgetAllButOne, hnv]
  have hna_eq : M.inst.numAgents = es.length := by
    simp [RatBudgetInstance.numAgents_eq_length, M, reduceVCToMinBudgetAllButOne, hnv]
  have hbud_eq : (M.budget : ℝ) = (k : ℝ) / 2 := by simp [M, reduceVCToMinBudgetAllButOne, hnv]
  have hcore :
      (M.inst.toRealInstance htight.1).MinBudgetSat ((M.inst.numProjects : ℝ) - 1) (M.budget : ℝ) ↔
        IndexedVC N es k := by
    rw [hbud_eq]
    constructor
    · rintro ⟨xa, hxa, hxb, hsat⟩
      let S : Finset (Fin N) := Finset.univ.filter fun u : Fin N =>
        (1 : ℝ) / 2 ≤ xa ⟨u.val, hm_eq.symm ▸ u.isLt⟩
      have hcard : S.card ≤ k := by
        let emb : Fin N ↪ Fin M.inst.numProjects :=
          ⟨fun u => ⟨u.val, hm_eq.symm ▸ u.isLt⟩,
            fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        have hmul : (S.card : ℝ) * (1 / 2) ≤ (k : ℝ) / 2 := by
          calc
            (S.card : ℝ) * (1 / 2) = ∑ _u ∈ S, ((1 : ℝ) / 2) := by simp
            _ ≤ ∑ u ∈ S, xa (emb u) := Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
            _ = ∑ j ∈ S.map emb, xa j := (Finset.sum_map S emb xa).symm
            _ ≤ ∑ j, xa j := Finset.sum_le_univ_sum_of_nonneg hxa
            _ = totalBudget xa := (totalBudget_eq_sum xa).symm
            _ ≤ (k : ℝ) / 2 := hxb
        have hsr : (S.card : ℝ) ≤ (k : ℝ) := by linarith
        exact_mod_cast hsr
      refine ⟨hkN, S, hcard, fun e he hu hv => ?_⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he
      have hsi := hsat ⟨idx, hna_eq.symm ▸ hidx⟩
      have hsi' : (Finset.univ.filter fun j =>
          xa j < (M.inst.toRealInstance htight.1).demand ⟨idx, hna_eq.symm ▸ hidx⟩ j).card ≤ 1 :=
        covers_allButOne_iff.mp hsi
      by_contra hboth
      push Not at hboth
      let ju : Fin M.inst.numProjects := ⟨es[idx].1, hm_eq.symm ▸ hu⟩
      let jv : Fin M.inst.numProjects := ⟨es[idx].2, hm_eq.symm ▸ hv⟩
      have hne : ju ≠ jv := fun h => (hes_wf _ he).1.ne (congrArg Fin.val h)
      have hsub : ({ju, jv} : Finset _) ⊆ Finset.univ.filter (fun j =>
          xa j < (M.inst.toRealInstance htight.1).demand ⟨idx, hna_eq.symm ▸ hidx⟩ j) := by
        intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hidx' : idx < M.inst.numAgents := hna_eq.symm ▸ hidx
        rw [RatBudgetInstance.toRealInstance_demand,
          RatBudgetInstance.demandAt_eq_getElem htight.1 hidx' j.isLt]
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · simp only [M, reduceVCToMinBudgetAllButOne, hnv, List.getElem_map, List.getElem_range,
            ju, beq_self_eq_true, Bool.true_or, ↓reduceIte, Rat.cast_div, Rat.cast_one,
            Rat.cast_ofNat]
          exact not_le.mp fun hle => hboth.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
        · rw [Finset.mem_singleton.mp hj']
          simp only [M, reduceVCToMinBudgetAllButOne, hnv, List.getElem_map, List.getElem_range,
            jv, beq_self_eq_true, Bool.or_true, ↓reduceIte, Rat.cast_div, Rat.cast_one,
            Rat.cast_ofNat]
          exact not_le.mp fun hle => hboth.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      have hc := (Finset.card_le_card hsub).trans hsi'
      rw [Finset.card_pair hne] at hc; omega
    · rintro ⟨_, S, hcard, hcov⟩
      let xa : Fin M.inst.numProjects → ℝ := fun j =>
        if (⟨j.val, hm_eq ▸ j.isLt⟩ : Fin N) ∈ S then (1 : ℝ) / 2 else 0
      have hxa : IsAllocation xa := fun j => by dsimp [xa]; split_ifs <;> norm_num
      have hxb : totalBudget xa ≤ (k : ℝ) / 2 := by
        rw [totalBudget_eq_sum]
        let emb : Fin M.inst.numProjects ≃ Fin N := finCongr hm_eq
        have hs : ∑ j, xa j = (S.card : ℝ) * (1 / 2) := by
          rw [← Equiv.sum_comp emb.symm]
          simp [xa, emb]
        have hsr : (S.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcard
        linarith
      refine ⟨xa, hxa, hxb, fun i => covers_allButOne_iff.mpr ?_⟩
      have hidx : i.val < es.length := hna_eq ▸ i.isLt
      obtain ⟨hlt, hv⟩ := hes_wf es[i.val] (List.getElem_mem hidx)
      have hu : es[i.val].1 < N := hlt.trans hv
      have hdem : ∀ j : Fin M.inst.numProjects,
          (M.inst.toRealInstance htight.1).demand i j =
            if j.val = es[i.val].1 ∨ j.val = es[i.val].2 then (1 : ℝ) / 2 else 0 := by
        intro j
        rw [RatBudgetInstance.toRealInstance_demand,
          RatBudgetInstance.demandAt_eq_getElem htight.1 i.isLt j.isLt]
        simp only [M, reduceVCToMinBudgetAllButOne, hnv, List.getElem_map, List.getElem_range,
          Bool.or_eq_true, beq_iff_eq]
        split_ifs <;> norm_num
      rcases hcov es[i.val] (List.getElem_mem hidx) hu hv with h1 | h2
      · let bad : Fin M.inst.numProjects := ⟨es[i.val].2, hm_eq.symm ▸ hv⟩
        refine (Finset.card_le_card (t := {bad}) fun j hj => ?_).trans (by simp)
        have hlt_j := (Finset.mem_filter.mp hj).2
        rw [hdem j] at hlt_j
        by_cases hje : j.val = es[i.val].1 ∨ j.val = es[i.val].2
        · rcases hje with ha | hb
          · exfalso; simp [xa, h1, ha] at hlt_j
          · exact Finset.mem_singleton.mpr (Fin.ext hb)
        · rw [ite_eq_right hje] at hlt_j; linarith [hxa j]
      · let bad : Fin M.inst.numProjects := ⟨es[i.val].1, hm_eq.symm ▸ hu⟩
        refine (Finset.card_le_card (t := {bad}) fun j hj => ?_).trans (by simp)
        have hlt_j := (Finset.mem_filter.mp hj).2
        rw [hdem j] at hlt_j
        by_cases hje : j.val = es[i.val].1 ∨ j.val = es[i.val].2
        · rcases hje with ha | hb
          · exact Finset.mem_singleton.mpr (Fin.ext ha)
          · exfalso; simp [xa, h2, hb] at hlt_j
        · rw [ite_eq_right hje] at hlt_j; linarith [hxa j]
  have hm1 : 1 ≤ M.inst.numProjects := by omega
  rw [hvc_iff, ← hcore]
  exact ⟨⟨fun ⟨_, _, _, hs⟩ => hs, fun hs => ⟨htight.1, htight, hm1, hs⟩⟩,
    ⟨fun ⟨_, _, hs⟩ => hs, fun hs => ⟨htight.1, hm1, hs⟩⟩⟩

/-- **Theorem 9 (strong & binary NP-completeness of decision problem)** (`\label{thm:5.3}`,
`techreport.tex:1366-1375`): `MIN-BUDGET-SAT(m - 1)` is strongly NP-complete (and NP-complete in
binary), even on tight instances. -/
theorem tightMinBudgetSatAllButOne_strongly_npComplete :
    NPComplete encMinBudgetUnary TightMinBudgetSatAllButOne ∧
    NPComplete encMinBudgetInstance TightMinBudgetSatAllButOne ∧
    NPComplete encMinBudgetUnary MinBudgetSatAllButOne ∧
    NPComplete encMinBudgetInstance MinBudgetSatAllButOne := by
  have ht_u : NPHard encMinBudgetUnary TightMinBudgetSatAllButOne :=
    VertexCover_npHard.trans
      ⟨reduceVCToMinBudgetAllButOne, computableInPolyTime_reduceVCToMinBudgetAllButOne,
        fun x => (reduceVCToMinBudgetAllButOne_mem_iff x).1.symm⟩
  have hg_u : NPHard encMinBudgetUnary MinBudgetSatAllButOne :=
    VertexCover_npHard.trans
      ⟨reduceVCToMinBudgetAllButOne, computableInPolyTime_reduceVCToMinBudgetAllButOne,
        fun x => (reduceVCToMinBudgetAllButOne_mem_iff x).2.symm⟩
  obtain ⟨⟨hgn_b, hgn_u⟩, ⟨htn_b, htn_u⟩⟩ := mem_NP_minBudgetSatAllButOne
  exact ⟨⟨htn_u, ht_u⟩, ⟨htn_b, npHard_minBudget_binary_of_unary ht_u⟩,
    ⟨hgn_u, hg_u⟩, ⟨hgn_b, npHard_minBudget_binary_of_unary hg_u⟩⟩

/-- **Theorem 9 (optimization function hardness)** (`\label{thm:5.3}`, `techreport.tex:1366`): no
polynomial-time algorithm computes the minimum total budget required to satisfy all agents at
`τ = m - 1` (even restricted to tight instances) unless `P = NP`. -/
theorem P_eq_NP_of_polyTime_minBudget_allButOne {f : RatBudgetInstance → ℚ}
    (hf_poly : ComputableInPolyTime f encRatBudgetInstance encRat)
    (hf_spec : ∀ (I : RatBudgetInstance) (h : I.IsValid), I.IsTight → 1 ≤ I.numProjects →
      ((f I : ℚ) : ℝ) = (I.toRealInstance h).minTotalBudget ((I.numProjects : ℝ) - 1))
    {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc :=
  P_eq_NP_of_polyTime_minBudget
    (τ := fun m => (m : ℝ) - 1)
    (guard := fun I => I.isTightBool && decide (1 ≤ I.numProjects))
    (bool_and' RatBudgetInstance.computableInPolyTime_isTightBool
      (unary_le' (const 1) (encRatBudgetInstance_numProjects_polyTime id')))
    (fun _ _ _ => by linarith)
    (by ext M; simp [mem_tightMinBudgetSatAllButOne_iff, and_assoc])
    tightMinBudgetSatAllButOne_strongly_npComplete.2.1
    hf_poly
    (fun I h hg => by
      simp only [Bool.and_eq_true, RatBudgetInstance.isTightBool_eq_true_iff,
        decide_eq_true_eq] at hg
      exact hf_spec I h hg.1 hg.2) enc

/-! ### Section 5.3: Theorem 11 (Minimum total budget at `τ = 1` is strongly NP-hard) -/

/-- Polynomial-time reduction from `VertexCover` to `TightMinBudgetSatOne`
(`techreport.tex:1400-1412`): `m = |V| ≥ 4`, each edge agent demands `1 / m^2` on its two endpoints
and `(m^2 - 2) / ((m - 2) m^2) > k / m^2` on all other `m - 2` projects (tight), with target budget
`k / m^2`. -/
def reduceVCToMinBudgetOne (x : VertexCoverInstance) : MinBudgetInstance :=
  let ((m, k), es) := normVC 2 x
  { inst :=
      { numProjects := m
        demands := es.map fun e =>
          (List.range m).map fun j =>
            if j == e.1 || j == e.2 then
              (1 : ℚ) / ((m * m : ℕ) : ℚ)
            else
              ((m * m - 2 : ℕ) : ℚ) / (((m - 2) * (m * m) : ℕ) : ℚ) }
    budget := (k : ℚ) / ((m * m : ℕ) : ℚ) }

/-- `reduceVCToMinBudgetOne` runs in polynomial time from `encVertexCoverInstance` to
`encMinBudgetUnary`. -/
theorem computableInPolyTime_reduceVCToMinBudgetOne :
    ComputableInPolyTime reduceVCToMinBudgetOne encVertexCoverInstance encMinBudgetUnary := by
  have hbuild : ComputableInPolyTime
      (fun g : (ℕ × ℕ) × List (ℕ × ℕ) =>
        let m := g.1.1
        (⟨⟨m, g.2.map fun e => (List.range m).map fun j =>
            if j == e.1 || j == e.2 then (1 : ℚ) / ((m * m : ℕ) : ℚ)
            else ((m * m - 2 : ℕ) : ℚ) / (((m - 2) * (m * m) : ℕ) : ℚ)⟩,
          (g.1.2 : ℚ) / ((m * m : ℕ) : ℚ)⟩ : MinBudgetInstance))
      encNormGraph encMinBudgetUnary := by
    have hm : ComputableInPolyTime (fun g : (ℕ × ℕ) × List (ℕ × ℕ) => g.1.1)
        encNormGraph encUnary := (fst _ _).fst'
    have hk : ComputableInPolyTime (fun g : (ℕ × ℕ) × List (ℕ × ℕ) => g.1.2)
        encNormGraph encUnary := (fst _ _).snd'
    have hes : ComputableInPolyTime (fun g : (ℕ × ℕ) × List (ℕ × ℕ) => g.2)
        encNormGraph (encList (encPair encUnary encUnary)) := snd _ _
    have hm2 := unary_mul' hm hm
    have hrows : ComputableInPolyTime
        (fun g : (ℕ × ℕ) × List (ℕ × ℕ) =>
          g.2.map fun e => (List.range g.1.1).map fun j =>
            if j == e.1 || j == e.2 then (1 : ℚ) / ((g.1.1 * g.1.1 : ℕ) : ℚ)
            else ((g.1.1 * g.1.1 - 2 : ℕ) : ℚ) / (((g.1.1 - 2) * (g.1.1 * g.1.1) : ℕ) : ℚ))
        encNormGraph (encList (encList encRatUnary)) := by
      refine mapWithInput hes ?_
      let enc1 := encPair encNormGraph (encPair encUnary encUnary)
      have hm1 := hm.comp (fst encNormGraph (encPair encUnary encUnary))
      refine mapWithInput (range.comp hm1) ?_
      have hj := snd enc1 encUnary
      have he := (fst enc1 encUnary).snd'
      have hmg := hm.comp (fst enc1 encUnary).fst'
      have hmg2 := unary_mul' hmg hmg
      exact ite (bool_or' (unary_beq hj he.fst') (unary_beq hj he.snd'))
        (computableInPolyTime_ratUnary_divNat' (const 1) hmg2)
        (computableInPolyTime_ratUnary_divNat' (unary_sub' hmg2 (const 2))
          (unary_mul' (unary_sub' hmg (const 2)) hmg2))
    exact encMinBudgetUnary_mk_polyTime (encRatBudgetUnary_mk_polyTime hm hrows)
      (computableInPolyTime_ratUnary_divNat' hk hm2)
  exact (hbuild.comp (computableInPolyTime_normVC 2)).of_enc_eq fun x => by
    simp [reduceVCToMinBudgetOne]

/-- Correctness of `reduceVCToMinBudgetOne` (`techreport.tex:1405-1412`). -/
theorem reduceVCToMinBudgetOne_mem_iff (x : VertexCoverInstance) :
    (reduceVCToMinBudgetOne x ∈ TightMinBudgetSatOne ↔ x ∈ VertexCover) ∧
    (reduceVCToMinBudgetOne x ∈ MinBudgetSatOne ↔ x ∈ VertexCover) := by
  classical
  have hspec := normVC_spec 2 x
  rcases hnv : normVC 2 x with ⟨⟨m, k⟩, es⟩
  simp only [hnv] at hspec
  rcases hspec with ⟨_, hkm, hm4, _, hes_wf, hvc_iff⟩
  have hmm2 : 2 ≤ m * m := by nlinarith
  let M := reduceVCToMinBudgetOne x
  have htight : M.inst.IsTight := by
    have hsum : ∀ e ∈ es,
        ((List.range m).map fun j =>
          if j == e.1 || j == e.2 then (1 : ℚ) / ((m * m : ℕ) : ℚ)
          else ((m * m - 2 : ℕ) : ℚ) / (((m - 2) * (m * m) : ℕ) : ℚ)).sum = 1 := by
      intro e he
      obtain ⟨hlt, hv⟩ := hes_wf e he
      rw [list_sum_range_twoHot m e.1 e.2 hlt hv]
      have hm2_ne : ((m * m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show m * m ≠ 0 by nlinarith)
      have hmm2_ne : ((m - 2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show m - 2 ≠ 0 by omega)
      have hsub : ((m * m - 2 : ℕ) : ℚ) = ((m * m : ℕ) : ℚ) - 2 := by
        rw [Nat.cast_sub hmm2]; norm_num
      rw [hsub]
      push_cast
      have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      field_simp
      ring
    refine ⟨fun row hrow => ?_, fun row hrow => ?_⟩
    · simp only [M, reduceVCToMinBudgetOne, hnv, List.mem_map] at hrow ⊢
      obtain ⟨e, he, rfl⟩ := hrow
      refine ⟨by simp, fun q hq => ?_, (hsum e he).le⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; split_ifs <;> positivity
    · simp only [M, reduceVCToMinBudgetOne, hnv, List.mem_map] at hrow
      obtain ⟨e, he, rfl⟩ := hrow; exact hsum e he
  have hm_eq : M.inst.numProjects = m := by simp [M, reduceVCToMinBudgetOne, hnv]
  have hna_eq : M.inst.numAgents = es.length := by
    simp [RatBudgetInstance.numAgents_eq_length, M, reduceVCToMinBudgetOne, hnv]
  have hbud_eq : (M.budget : ℝ) = (k : ℝ) / ((m * m : ℕ) : ℝ) := by
    simp [M, reduceVCToMinBudgetOne, hnv]
  have hm2_pos : (0 : ℝ) < ((m * m : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < m * m by nlinarith)
  have hbig_gt : (k : ℝ) / ((m * m : ℕ) : ℝ) <
      ((m * m - 2 : ℕ) : ℝ) / (((m - 2) * (m * m) : ℕ) : ℝ) := by
    have hden_pos : (0 : ℝ) < (((m - 2) * (m * m) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega : 0 < m - 2) (by nlinarith : 0 < m * m)
    rw [div_lt_div_iff₀ hm2_pos hden_pos]
    have hnat : k * (m - 2) < m * m - 2 := by
      have : k * (m - 2) ≤ m * (m - 2) := Nat.mul_le_mul_right (m - 2) hkm
      have : m * (m - 2) + 2 < m * m := by
        rcases m with _ | _ | r
        · omega
        · omega
        · have heq : (r + 2) * r + 2 < (r + 2) * (r + 2) := by nlinarith
          simpa using heq
      omega
    have hr : (k : ℝ) * ((m - 2 : ℕ) : ℝ) < ((m * m - 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    have hmul_lt := mul_lt_mul_of_pos_right hr hm2_pos
    push_cast at hmul_lt ⊢
    linarith
  have hcore : (M.inst.toRealInstance htight.1).MinBudgetSat 1 (M.budget : ℝ) ↔
      IndexedVC m es k := by
    rw [hbud_eq]
    constructor
    · rintro ⟨xa, hxa, hxb, hsat⟩
      let S : Finset (Fin m) := Finset.univ.filter fun u : Fin m =>
        (1 : ℝ) / ((m * m : ℕ) : ℝ) ≤ xa ⟨u.val, hm_eq.symm ▸ u.isLt⟩
      have hcard : S.card ≤ k := by
        let emb : Fin m ↪ Fin M.inst.numProjects :=
          ⟨fun u => ⟨u.val, hm_eq.symm ▸ u.isLt⟩,
            fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        have hmul : (S.card : ℝ) * (1 / ((m * m : ℕ) : ℝ)) ≤ (k : ℝ) / ((m * m : ℕ) : ℝ) := by
          calc
            (S.card : ℝ) * (1 / ((m * m : ℕ) : ℝ)) = ∑ _u ∈ S, ((1 : ℝ) / ((m * m : ℕ) : ℝ)) := by
              simp
            _ ≤ ∑ u ∈ S, xa (emb u) := Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
            _ = ∑ j ∈ S.map emb, xa j := (Finset.sum_map S emb xa).symm
            _ ≤ ∑ j, xa j := Finset.sum_le_univ_sum_of_nonneg hxa
            _ = totalBudget xa := (totalBudget_eq_sum xa).symm
            _ ≤ (k : ℝ) / ((m * m : ℕ) : ℝ) := hxb
        rw [mul_one_div, div_le_div_iff_of_pos_right hm2_pos] at hmul
        exact_mod_cast hmul
      refine ⟨hkm, S, hcard, fun e he hu hv => ?_⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he
      obtain ⟨j, hj⟩ := covers_one_iff.mp (hsat ⟨idx, hna_eq.symm ▸ hidx⟩)
      have hxj_le : xa j ≤ (k : ℝ) / ((m * m : ℕ) : ℝ) :=
        (Finset.single_le_sum (fun j' _ => hxa j') (Finset.mem_univ j)).trans
          ((totalBudget_eq_sum xa).symm.le.trans hxb)
      have hidx' : idx < M.inst.numAgents := hna_eq.symm ▸ hidx
      rw [RatBudgetInstance.toRealInstance_demand,
        RatBudgetInstance.demandAt_eq_getElem htight.1 hidx' j.isLt] at hj
      simp only [M, reduceVCToMinBudgetOne, hnv, List.getElem_map, List.getElem_range,
        Bool.or_eq_true, beq_iff_eq] at hj
      by_cases hje : j.val = es[idx].1 ∨ j.val = es[idx].2
      · rw [ite_eq_left hje] at hj
        simp only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] at hj
        rcases hje with h1 | h2
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [← h1] using hj⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [← h2] using hj⟩)
      · rw [ite_eq_right hje] at hj
        simp only [Rat.cast_div, Rat.cast_natCast] at hj
        linarith
    · rintro ⟨_, S, hcard, hcov⟩
      let xa : Fin M.inst.numProjects → ℝ := fun j =>
        if (⟨j.val, hm_eq ▸ j.isLt⟩ : Fin m) ∈ S then (1 : ℝ) / ((m * m : ℕ) : ℝ) else 0
      have hxa : IsAllocation xa := fun j => by dsimp [xa]; split_ifs <;> positivity
      have hxb : totalBudget xa ≤ (k : ℝ) / ((m * m : ℕ) : ℝ) := by
        rw [totalBudget_eq_sum]
        let emb : Fin M.inst.numProjects ≃ Fin m := finCongr hm_eq
        have hs : ∑ j, xa j = (S.card : ℝ) * (1 / ((m * m : ℕ) : ℝ)) := by
          rw [← Equiv.sum_comp emb.symm]; simp [xa, emb]
        rw [hs, mul_one_div, div_le_div_iff_of_pos_right hm2_pos]
        exact_mod_cast hcard
      refine ⟨xa, hxa, hxb, fun i => covers_one_iff.mpr ?_⟩
      have hidx : i.val < es.length := hna_eq ▸ i.isLt
      obtain ⟨hlt, hv⟩ := hes_wf es[i.val] (List.getElem_mem hidx)
      have hu : es[i.val].1 < m := hlt.trans hv
      rcases hcov es[i.val] (List.getElem_mem hidx) hu hv with h1 | h2
      · refine ⟨⟨es[i.val].1, hm_eq.symm ▸ hu⟩, ?_⟩
        rw [RatBudgetInstance.toRealInstance_demand,
          RatBudgetInstance.demandAt_eq_getElem htight.1 i.isLt (hm_eq.symm ▸ hu)]
        simp [M, reduceVCToMinBudgetOne, hnv, xa, h1]
      · refine ⟨⟨es[i.val].2, hm_eq.symm ▸ hv⟩, ?_⟩
        rw [RatBudgetInstance.toRealInstance_demand,
          RatBudgetInstance.demandAt_eq_getElem htight.1 i.isLt (hm_eq.symm ▸ hv)]
        simp [M, reduceVCToMinBudgetOne, hnv, xa, h2]
  have hm1 : 1 ≤ M.inst.numProjects := by omega
  rw [hvc_iff, ← hcore]
  exact ⟨⟨fun ⟨_, _, _, hs⟩ => hs, fun hs => ⟨htight.1, htight, hm1, hs⟩⟩,
    ⟨fun ⟨_, _, hs⟩ => hs, fun hs => ⟨htight.1, hm1, hs⟩⟩⟩

/-- **Theorem 11 (strong & binary NP-completeness of decision problem)** (`\label{m_egal_one}`,
`techreport.tex:1400-1412`): `MIN-BUDGET-SAT(1)` is strongly NP-complete (and NP-complete in
binary), even on tight instances. -/
theorem tightMinBudgetSatOne_strongly_npComplete :
    NPComplete encMinBudgetUnary TightMinBudgetSatOne ∧
    NPComplete encMinBudgetInstance TightMinBudgetSatOne ∧
    NPComplete encMinBudgetUnary MinBudgetSatOne ∧
    NPComplete encMinBudgetInstance MinBudgetSatOne := by
  have ht_u : NPHard encMinBudgetUnary TightMinBudgetSatOne :=
    VertexCover_npHard.trans
      ⟨reduceVCToMinBudgetOne, computableInPolyTime_reduceVCToMinBudgetOne,
        fun x => (reduceVCToMinBudgetOne_mem_iff x).1.symm⟩
  have hg_u : NPHard encMinBudgetUnary MinBudgetSatOne :=
    VertexCover_npHard.trans
      ⟨reduceVCToMinBudgetOne, computableInPolyTime_reduceVCToMinBudgetOne,
        fun x => (reduceVCToMinBudgetOne_mem_iff x).2.symm⟩
  obtain ⟨⟨hgn_b, hgn_u⟩, ⟨htn_b, htn_u⟩⟩ := mem_NP_minBudgetSatOne
  exact ⟨⟨htn_u, ht_u⟩, ⟨htn_b, npHard_minBudget_binary_of_unary ht_u⟩,
    ⟨hgn_u, hg_u⟩, ⟨hgn_b, npHard_minBudget_binary_of_unary hg_u⟩⟩

/-- **Theorem 11 (optimization function hardness)** (`\label{m_egal_one}`,
`techreport.tex:1400-1401`): no polynomial-time algorithm computes the minimum total budget
required to satisfy all agents at `τ = 1` (even restricted to tight instances) unless `P = NP`. -/
theorem P_eq_NP_of_polyTime_minBudget_one {f : RatBudgetInstance → ℚ}
    (hf_poly : ComputableInPolyTime f encRatBudgetInstance encRat)
    (hf_spec : ∀ (I : RatBudgetInstance) (h : I.IsValid), I.IsTight → 1 ≤ I.numProjects →
      ((f I : ℚ) : ℝ) = (I.toRealInstance h).minTotalBudget 1)
    {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc :=
  P_eq_NP_of_polyTime_minBudget
    (τ := fun _ => 1)
    (guard := fun I => I.isTightBool && decide (1 ≤ I.numProjects))
    (bool_and' RatBudgetInstance.computableInPolyTime_isTightBool
      (unary_le' (const 1) (encRatBudgetInstance_numProjects_polyTime id')))
    (fun _ _ hg => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      exact_mod_cast hg.2)
    (by ext M; simp [mem_tightMinBudgetSatOne_iff, and_assoc])
    tightMinBudgetSatOne_strongly_npComplete.2.1
    hf_poly
    (fun I h hg => by
      simp only [Bool.and_eq_true, RatBudgetInstance.isTightBool_eq_true_iff,
        decide_eq_true_eq] at hg
      exact hf_spec I h hg.1 hg.2) enc

end Papers.arxiv_2502_00484
