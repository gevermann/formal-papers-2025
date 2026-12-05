module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Haeupler, Yonggang Jiang,
   Thatchaphol Saranurak, "Reducing Shortcut and Hopset Constructions to Shallow Graphs",
   arXiv:2508.20302v1, https://arxiv.org/abs/2508.20302v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2508_20302.DAGReduction

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unweighted Clustered-DAG Shortcut Reduction

Unweighted shortcut specialization of Section 3.1 (Lemma 3.4, `lem:hopsetreductionDAG`) used
in the shortcut reduction of Corollary 3.2 (`col:shortcutreduction`, `arXiv:2508.20302`).

## Main definitions

- `Papers.«arxiv-2508.20302».WeightedDigraph.dagShortcutReduction`: recursive algorithm
  reducing a `λ * h`-clustered unweighted DAG to shallow-graph shortcut oracle calls.

## Main results

- `Papers.«arxiv-2508.20302».WeightedDigraph.dagShortcutReduction_spec`: unweighted shortcut
  correctness, general-`a` and small-`a` size bounds, and oracle-call complexity.
-/

public section

namespace Papers.arxiv_2508_20302

open scoped ENNReal

namespace WeightedDigraph

variable {V : Type*}

/-- Recursive loop for the unweighted clustered-DAG shortcut reduction. -/
def dagShortcutReductionAux [Fintype V] [DecidableEq V] {lam h : ℕ} {a b : ℝ}
    (oracle : ShortcutOracle V lam h a b)
    (G acc : WeightedDigraph V) (blocks : List (Finset V)) (cost : ParCost) :
    WeightedDigraph V × ParCost :=
  let k := groupFactor lam h
  if _hk : k ≤ 1 then (acc, cost)
  else if _hlen : blocks.length = 0 then (acc, cost)
  else if _h1 : blocks.length = 1 then
    let Gtilde := blockGraph G blocks
    let E := ofDigraph (oracle.run Gtilde).toDigraph
    (acc.union E, ParCost.seq cost (ParCost.oracleCall Gtilde.edgeCount))
  else
    let Gtilde := blockGraph G blocks
    let E := ofDigraph (oracle.run Gtilde).toDigraph
    let G' := G.union E
    let acc' := acc.union E
    let cost' := ParCost.seq cost (ParCost.oracleCall Gtilde.edgeCount)
    dagShortcutReductionAux oracle G' acc' (mergeBlocks k blocks) cost'
termination_by blocks.length
decreasing_by
  have hz2 : 2 ≤ blocks.length := by omega
  rw [length_mergeBlocks (by omega)]
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  have hprod : blocks.length + groupFactor lam h ≤ blocks.length * groupFactor lam h := by
    nlinarith
  omega

/-- Unweighted clustered-DAG shortcut reduction used in Corollary 3.2. -/
def dagShortcutReduction [Fintype V] [DecidableEq V] {lam h : ℕ} {a b : ℝ}
    (oracle : ShortcutOracle V lam h a b)
    (G : Digraph V) [DecidableRel G.Adj] (blocks : List (Finset V)) :
    WeightedDigraph V × ParCost :=
  dagShortcutReductionAux oracle (ofDigraph G) (empty V) blocks ParCost.zero

/-- Every unit-weighted graph equals `ofDigraph G.toDigraph`. -/
private theorem eq_ofDigraph_of_unit {G : WeightedDigraph V}
    (hunit : ∀ {u v} (h : G.Adj u v), G.edgeLen h = 1) :
    G = ofDigraph G.toDigraph := by
  ext u v
  cases hw : G.weight u v with
  | none =>
    have hna : ¬G.toDigraph.Adj u v := by simp [toDigraph, hw]
    simp [ofDigraph, hna]
  | some c =>
    have ha : G.Adj u v := by simp [Adj, hw]
    have hta : G.toDigraph.Adj u v := ha
    have hc1 : c = 1 := by
      have := hunit ha
      simpa [edgeLen, hw] using this
    subst hc1
    simp [ofDigraph, hta]

/-- Block-diagonal reachability diameter on unit-weighted graphs. -/
private theorem blockGraph_reachDiam [DecidableEq V] {G : WeightedDigraph V}
    (hunit : ∀ {u v} (h : G.Adj u v), G.edgeLen h = 1)
    {blocks : List (Finset V)} (hdisj : blocks.Pairwise Disjoint)
    (hcov : ∀ v : V, ∃ C ∈ blocks, v ∈ C) {d : ℕ}
    (hblk : ∀ C ∈ blocks, ∀ u v : V, (G.restrict C).Reachable u v → (G.restrict C).dist u v ≤ d) :
    HasReachabilityDiameter (blockGraph G blocks).toDigraph d := by
  have hbunit : ∀ {u v} (h : (blockGraph G blocks).Adj u v),
      (blockGraph G blocks).edgeLen h = 1 := fun h ↦ by
    rw [edgeLen_blockGraph]; exact hunit _
  have heq : ofDigraph (blockGraph G blocks).toDigraph = blockGraph G blocks :=
    (eq_ofDigraph_of_unit hbunit).symm
  rw [hasReachabilityDiameter_iff]
  intro u v hr
  rw [heq] at hr ⊢
  obtain ⟨C, hC, hu⟩ := hcov u
  rw [dist_blockGraph_eq_restrict hdisj hC hu]
  have hrC : (G.restrict C).Reachable u v := by
    rw [← dist_lt_top_iff, ← dist_blockGraph_eq_restrict hdisj hC hu, dist_lt_top_iff]
    exact hr
  exact hblk C hC u v hrC

/-- Merging blocks preserves reachability diameter on unit-weighted graphs. -/
private theorem mergeBlocks_reachDiam [Fintype V] [DecidableEq V] {G : WeightedDigraph V}
    (hunit : ∀ {u v} (h : G.Adj u v), G.edgeLen h = 1)
    {blocks : List (Finset V)} (htopo : IsTopologicalBlockOrder G blocks)
    {k h H : ℕ} (hk : 1 ≤ k) (hH : k * h + (k - 1) ≤ H)
    (hblk : ∀ C ∈ blocks, ∀ u v : V, (G.restrict C).Reachable u v → (G.restrict C).dist u v ≤ h) :
    ∀ M ∈ mergeBlocks k blocks, ∀ u v : V,
      (G.restrict M).Reachable u v → (G.restrict M).dist u v ≤ H := by
  have hblk_hop : ∀ C ∈ blocks, (G.restrict C).HasApproxHopbound 1 h := by
    intro C hC
    rw [hasApproxHopbound_iff]
    intro u v
    by_cases hr : (G.restrict C).Reachable u v
    · rw [hopDist_eq_dist_of_dist_le (hblk C hC u v hr), ENNReal.ofReal_one, one_mul]
    · rw [(dist_eq_top_iff _ u v).mpr hr, ENNReal.ofReal_one, one_mul]; exact le_top
  have hmerged_hop := mergeBlocks_hasApproxHopbound htopo le_rfl hk hH hblk_hop
  intro M hM u v hr
  obtain ⟨p, hp, _⟩ := (hasApproxHopbound_iff_walks (by norm_num : (0 : ℝ) < 1)).mp
    (hmerged_hop M hM) u v hr
  have hpw_all : ∀ {a b : V} (q : Walk (G.restrict M) a b), q.weight = q.hopLength := by
    intro a b q
    induction q with
    | nil => rfl
    | cons hadj _ ih =>
      have he1 : ((G.restrict M).edgeLen hadj : ℕ) = 1 := by
        rw [edgeLen_restrict]; exact congrArg PNat.val (hunit _)
      rw [Walk.weight_cons, Walk.hopLength_cons, he1, ih]
      omega
  exact le_trans (dist_le_walk_weight p) (Nat.cast_le.mpr (hpw_all p ▸ hp))

/-- Inductive invariant for `dagShortcutReductionAux`. -/
private theorem dagShortcutReductionAux_spec [Fintype V] [DecidableEq V] {lam h : ℕ} {a b : ℝ}
    (hlam : 9 ≤ lam) (hh : 9 ≤ h) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (oracle : ShortcutOracle V lam h a b)
    (G₀ : Digraph V) [DecidableRel G₀.Adj] :
    ∀ (blocks : List (Finset V)) (acc : WeightedDigraph V) (cost : ParCost),
      (∀ {u v} (h : acc.Adj u v), acc.edgeLen h = 1) →
      (∀ u v : V, acc.Adj u v → Relation.ReflTransGen G₀.Adj u v) →
      blocks.length ≥ 1 →
      IsTopologicalBlockOrder ((ofDigraph G₀).union acc) blocks →
      (∀ C ∈ blocks, ∀ u v : V,
        (((ofDigraph G₀).union acc).restrict C).Reachable u v →
        (((ofDigraph G₀).union acc).restrict C).dist u v ≤ lam * h) →
      cost.maxOracleEdges ≤ acc.edgeCount + digraphEdgeCount G₀ →
      ∀ (t0 : ℕ),
        (acc.edgeCount : ℝ) ≤
          ((1 + a) ^ t0 - 1) * (digraphEdgeCount G₀ : ℝ) + (t0 : ℝ) * (1 + a) ^ t0 * b →
        let res := dagShortcutReductionAux oracle ((ofDigraph G₀).union acc) acc blocks cost
        let T := dagIters (groupFactor lam h) blocks.length
        IsShortcut G₀ res.1.toDigraph h ∧
        (∀ {u v} (he : res.1.Adj u v), res.1.edgeLen he = 1) ∧
        res.2.seqOracleCalls = cost.seqOracleCalls + T ∧
        res.2.addWork = cost.addWork ∧
        res.2.addDepth = cost.addDepth ∧
        res.2.maxOracleEdges ≤ res.1.edgeCount + digraphEdgeCount G₀ ∧
        (res.1.edgeCount : ℝ) ≤
          ((1 + a) ^ (t0 + T) - 1) * (digraphEdgeCount G₀ : ℝ) +
            ((t0 + T : ℕ) : ℝ) * (1 + a) ^ (t0 + T) * b := by
  set k := groupFactor lam h
  have hk8 : 8 ≤ k := eight_le_groupFactor hlam hh
  have hk2 : 2 ≤ k := by omega
  have hk_not_le1 : ¬k ≤ 1 := by omega
  have hhop_k : k * h + (k - 1) ≤ lam * h := groupFactor_hop_bound lam h
  intro blocks
  suffices ∀ n (bs : List (Finset V)), bs.length = n →
      ∀ (acc : WeightedDigraph V) (cost : ParCost),
      (∀ {u v} (h : acc.Adj u v), acc.edgeLen h = 1) →
      (∀ u v : V, acc.Adj u v → Relation.ReflTransGen G₀.Adj u v) →
      bs.length ≥ 1 →
      IsTopologicalBlockOrder ((ofDigraph G₀).union acc) bs →
      (∀ C ∈ bs, ∀ u v : V,
        (((ofDigraph G₀).union acc).restrict C).Reachable u v →
        (((ofDigraph G₀).union acc).restrict C).dist u v ≤ lam * h) →
      cost.maxOracleEdges ≤ acc.edgeCount + digraphEdgeCount G₀ →
      ∀ (t0 : ℕ),
        (acc.edgeCount : ℝ) ≤
          ((1 + a) ^ t0 - 1) * (digraphEdgeCount G₀ : ℝ) + (t0 : ℝ) * (1 + a) ^ t0 * b →
        let res := dagShortcutReductionAux oracle ((ofDigraph G₀).union acc) acc bs cost
        let T := dagIters (groupFactor lam h) bs.length
        IsShortcut G₀ res.1.toDigraph h ∧
        (∀ {u v} (he : res.1.Adj u v), res.1.edgeLen he = 1) ∧
        res.2.seqOracleCalls = cost.seqOracleCalls + T ∧
        res.2.addWork = cost.addWork ∧
        res.2.addDepth = cost.addDepth ∧
        res.2.maxOracleEdges ≤ res.1.edgeCount + digraphEdgeCount G₀ ∧
        (res.1.edgeCount : ℝ) ≤
          ((1 + a) ^ (t0 + T) - 1) * (digraphEdgeCount G₀ : ℝ) +
            ((t0 + T : ℕ) : ℝ) * (1 + a) ^ (t0 + T) * b from
    this blocks.length blocks rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro bs hlen_eq acc cost hacc_unit hacc_tc hlen htopo hblk hcost_max t0 hacc_sz
    set G := (ofDigraph G₀).union acc
    have hG_unit : ∀ {u v} (hadj : G.Adj u v), G.edgeLen hadj = 1 := by
      intro u v hadj
      rcases edgeLen_union_eq_left_or_right hadj with ⟨hL, heq⟩ | ⟨hR, heq⟩
      · rw [heq]; exact edgeLen_ofDigraph G₀ hL
      · rw [heq]; exact hacc_unit hR
    set Gtilde := blockGraph G bs
    have hGt_unit : ∀ {u v} (hadj : Gtilde.Adj u v), Gtilde.edgeLen hadj = 1 := fun hadj ↦ by
      rw [edgeLen_blockGraph]; exact hG_unit _
    have hGt_eq : ofDigraph Gtilde.toDigraph = Gtilde := (eq_ofDigraph_of_unit hGt_unit).symm
    have hGt_diam : HasReachabilityDiameter Gtilde.toDigraph (lam * h) :=
      blockGraph_reachDiam hG_unit htopo.pairwise_disjoint htopo.covers hblk
    have hsc : IsShortcut Gtilde.toDigraph (oracle.run Gtilde).toDigraph h := by
      have hsc_ex := oracle.is_shortcut Gtilde.toDigraph hGt_diam
      rw [hGt_eq] at hsc_ex
      obtain ⟨_, hsc_raw⟩ := hsc_ex
      convert hsc_raw
    have hsz_raw := oracle.size_le Gtilde.toDigraph hGt_diam
    rw [hGt_eq] at hsz_raw
    set E := ofDigraph (oracle.run Gtilde).toDigraph
    have hE_unit : ∀ {u v} (hadj : E.Adj u v), E.edgeLen hadj = 1 := fun hadj ↦
      edgeLen_ofDigraph _ hadj
    have hE_edges : E.edgeCount = (oracle.run Gtilde).edgeCount := by
      simp only [edgeCount, edgeSet, E]
      congr 1
      exact Finset.filter_congr fun e _ ↦ adj_ofDigraph (oracle.run Gtilde).toDigraph e.1 e.2
    have hE_sz : (E.edgeCount : ℝ) ≤ a * (Gtilde.edgeCount : ℝ) + b := by
      rw [hE_edges]
      simpa [digraphEdgeCount, hGt_eq] using hsz_raw
    have hE_same : ∀ {x y}, E.Adj x y → ∃ C ∈ bs, x ∈ C ∧ y ∈ C := by
      intro x y hxy
      have hrt : Relation.ReflTransGen Gtilde.toDigraph.Adj x y :=
        hsc.sub_tc x y ((adj_ofDigraph _ x y).mp hxy)
      have hr : Gtilde.Reachable x y := (reachable_iff_reflTransGen Gtilde x y).mpr hrt
      obtain ⟨p⟩ := hr.exists_walk
      obtain ⟨C, hC, hx⟩ := htopo.covers x
      exact ⟨C, hC, hx, (walk_blockGraph_mem_block htopo.pairwise_disjoint hC p hx).1⟩
    have hG_tc : ∀ u v : V, G.Adj u v → Relation.ReflTransGen G₀.Adj u v := by
      intro u v hadj
      rcases (adj_union_iff (ofDigraph G₀) acc u v).mp hadj with hL | hR
      · exact Relation.ReflTransGen.single ((adj_ofDigraph G₀ u v).mp hL)
      · exact hacc_tc u v hR
    have hacc'_tc : ∀ u v : V, (acc.union E).Adj u v → Relation.ReflTransGen G₀.Adj u v := by
      intro u v hadj
      rcases (adj_union_iff acc E u v).mp hadj with hL | hR
      · exact hacc_tc u v hL
      · have hrt : Relation.ReflTransGen Gtilde.toDigraph.Adj u v :=
          hsc.sub_tc u v ((adj_ofDigraph _ u v).mp hR)
        clear hadj hR
        induction hrt with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hab ih' =>
          exact ih'.trans (hG_tc _ _ ((adj_blockGraph_iff G bs _ _).mp hab).2)
    have hacc'_unit : ∀ {u v} (hadj : (acc.union E).Adj u v), (acc.union E).edgeLen hadj = 1 := by
      intro u v hadj
      rcases edgeLen_union_eq_left_or_right hadj with ⟨hL, heq⟩ | ⟨hR, heq⟩
      · rw [heq]; exact hacc_unit hL
      · rw [heq]; exact hE_unit hR
    have hG_union_eq : G.union E = (ofDigraph G₀).union (acc.union E) :=
      union_assoc (ofDigraph G₀) acc E
    have htopo' : IsTopologicalBlockOrder (G.union E) bs :=
      { nonempty := htopo.nonempty
        pairwise_disjoint := htopo.pairwise_disjoint
        covers := htopo.covers
        topo := fun i j {u v} hu hv hadj ↦ by
          rcases (adj_union_iff G E u v).mp hadj with hG | hEadj
          · exact htopo.topo i j hu hv hG
          · obtain ⟨C, hC, huC, hvC⟩ := hE_same hEadj
            obtain ⟨idx, hidx, hCidx⟩ := List.mem_iff_getElem.mp hC
            let fidx : Fin bs.length := ⟨idx, hidx⟩
            have hu_f : u ∈ bs[fidx] := by simpa [fidx, hCidx] using huC
            have hv_f : v ∈ bs[fidx] := by simpa [fidx, hCidx] using hvC
            have hi : i = fidx := unique_block_index htopo.pairwise_disjoint hu hu_f
            have hj : j = fidx := unique_block_index htopo.pairwise_disjoint hv hv_f
            simp [hi, hj] }
    have hGtilde_edges : Gtilde.edgeCount ≤ acc.edgeCount + digraphEdgeCount G₀ := by
      calc Gtilde.edgeCount ≤ G.edgeCount := edgeCount_blockGraph_le G bs
        _ ≤ (ofDigraph G₀).edgeCount + acc.edgeCount := edgeCount_union_le (ofDigraph G₀) acc
        _ = acc.edgeCount + digraphEdgeCount G₀ := add_comm _ _
    have hacc'_edges : ((acc.union E).edgeCount : ℝ) ≤
        (acc.edgeCount : ℝ) + (a * ((digraphEdgeCount G₀ : ℝ) + (acc.edgeCount : ℝ)) + b) := by
      have h1 : ((acc.union E).edgeCount : ℝ) ≤ (acc.edgeCount : ℝ) + (E.edgeCount : ℝ) := by
        exact_mod_cast edgeCount_union_le acc E
      have h2 : (Gtilde.edgeCount : ℝ) ≤ (digraphEdgeCount G₀ : ℝ) + (acc.edgeCount : ℝ) := by
        exact_mod_cast (by omega : Gtilde.edgeCount ≤ digraphEdgeCount G₀ + acc.edgeCount)
      nlinarith
    have hacc'_bound := size_recurrence_step ha hb hacc'_edges hacc_sz
    have hmax_step : max cost.maxOracleEdges Gtilde.edgeCount ≤
        (acc.union E).edgeCount + digraphEdgeCount G₀ := by
      have hacc_le : acc.edgeCount ≤ (acc.union E).edgeCount := edgeCount_le_union_left acc E
      exact max_le (by omega) (by omega)
    have hGtilde_union_eq : ofDigraph (Gtilde.toDigraph ⊔ (oracle.run Gtilde).toDigraph) =
        blockGraph (G.union E) bs := by
      have h1 : (Gtilde.toDigraph ⊔ (oracle.run Gtilde).toDigraph) =
          (Gtilde.union E).toDigraph := by
        ext x y
        simp only [Digraph.sup_adj, toDigraph_union, E, toDigraph_ofDigraph]
      have h2 : Gtilde.union E = blockGraph (G.union E) bs := by
        ext u v
        by_cases hsame : ∃ D ∈ bs, u ∈ D ∧ v ∈ D
        · simp [Gtilde, blockGraph, union, hsame]
        · have hEnone : E.weight u v = none := by
            cases hw : E.weight u v with
            | none => rfl
            | some c => exact False.elim (hsame (hE_same (by simp [Adj, hw])))
          simp [Gtilde, blockGraph, union, hsame, hEnone]
      have h3 : ofDigraph (Gtilde.union E).toDigraph = Gtilde.union E := by
        refine (eq_ofDigraph_of_unit ?_).symm
        intro u v hadj
        rcases edgeLen_union_eq_left_or_right hadj with ⟨hL, heq⟩ | ⟨hR, heq⟩
        · rw [heq]; exact hGt_unit hL
        · rw [heq]; exact hE_unit hR
      ext x y
      have hiff : (Gtilde.toDigraph ⊔ (oracle.run Gtilde).toDigraph).Adj x y ↔
          (Gtilde.union E).toDigraph.Adj x y := by rw [h1]
      rw [← h2, ← h3]
      simp only [ofDigraph, hiff, iff_self]
    have hblk' : ∀ C ∈ bs, ∀ u v : V,
        ((G.union E).restrict C).Reachable u v → ((G.union E).restrict C).dist u v ≤ h := by
      intro C hC u v hr
      by_cases hu : u ∈ C
      · rw [← dist_blockGraph_eq_restrict htopo'.pairwise_disjoint hC hu, ← hGtilde_union_eq]
        have hr' :
            (ofDigraph (Gtilde.toDigraph ⊔ (oracle.run Gtilde).toDigraph)).Reachable u v := by
          rw [← dist_lt_top_iff, hGtilde_union_eq,
            dist_blockGraph_eq_restrict htopo'.pairwise_disjoint hC hu, dist_lt_top_iff]
          exact hr
        exact (hasReachabilityDiameter_iff.mp hsc.diam_le) u v hr'
      · have huv : u = v := by
          obtain ⟨p⟩ := hr.exists_walk
          cases p with
          | nil => rfl
          | cons hadj _ => exact False.elim (hu ((adj_restrict_iff _ C _ _).mp hadj).1)
        subst huv; simp
    by_cases h1 : bs.length = 1
    · have hlen0 : bs.length ≠ 0 := by omega
      have hT1 : dagIters (groupFactor lam h) bs.length = 1 := by rw [h1, dagIters_one]
      have hres_eq : dagShortcutReductionAux oracle G acc bs cost =
          (acc.union E, ParCost.seq cost (ParCost.oracleCall Gtilde.edgeCount)) := by
        conv_lhs => rw [dagShortcutReductionAux.eq_def]
        dsimp only
        rw [dite_eq_right hk_not_le1, dite_eq_right hlen0, dite_eq_left h1]
      rw [hres_eq]
      cases bs with
      | nil => simp at h1
      | cons C rest =>
        have hrest : rest = [] := by simpa using h1
        subst hrest
        have hcovC : ∀ v : V, v ∈ C := fun v ↦ by
          obtain ⟨D, hD, hvD⟩ := htopo.covers v
          simp only [List.mem_singleton] at hD
          rwa [← hD]
        have hG'_unit : ∀ {u v} (hadj : (G.union E).Adj u v), (G.union E).edgeLen hadj = 1 := by
          intro u v hadj
          rcases edgeLen_union_eq_left_or_right hadj with ⟨hL, heq⟩ | ⟨hR, heq⟩
          · rw [heq]; exact hG_unit hL
          · rw [heq]; exact hE_unit hR
        have hsc_final : IsShortcut G₀ (acc.union E).toDigraph h := by
          refine ⟨fun u v hadj ↦ hacc'_tc u v hadj, ?_⟩
          rw [hasReachabilityDiameter_iff]
          intro u v hr
          have hsup_eq : ofDigraph (G₀ ⊔ (acc.union E).toDigraph) = G.union E := by
            rw [hG_union_eq]
            have h1' : (G₀ ⊔ (acc.union E).toDigraph) =
                ((ofDigraph G₀).union (acc.union E)).toDigraph := by
              symm
              rw [toDigraph_union, toDigraph_ofDigraph]
            have h2' := (eq_ofDigraph_of_unit (hG_union_eq ▸ hG'_unit)).symm
            rw [← h2']
            apply WeightedDigraph.ext
            funext x y
            change (if (G₀ ⊔ (acc.union E).toDigraph).Adj x y then some 1 else none) =
              (if ((ofDigraph G₀).union (acc.union E)).toDigraph.Adj x y then some 1 else none)
            by_cases hA : ((ofDigraph G₀).union (acc.union E)).toDigraph.Adj x y <;>
              simp only [h1', hA, ↓reduceIte]
          have hblk_eq : (G.union E).restrict C = G.union E := by
            ext x y; simp [restrict, hcovC x, hcovC y]
          rw [hsup_eq, ← hblk_eq] at hr ⊢
          exact hblk' C List.mem_cons_self u v hr
        refine ⟨hsc_final, hacc'_unit, ?_, ?_, ?_, ?_, ?_⟩
        · simp [ParCost.seq, ParCost.oracleCall]
        · simp [ParCost.seq, ParCost.oracleCall]
        · simp [ParCost.seq, ParCost.oracleCall]
        · simpa [ParCost.seq, ParCost.oracleCall] using hmax_step
        · simpa [hT1] using hacc'_bound
    · have hlen0 : bs.length ≠ 0 := by omega
      have hlen2 : 2 ≤ bs.length := by omega
      have hmerged_len : (mergeBlocks k bs).length = (bs.length + k - 1) / k :=
        length_mergeBlocks (by omega) bs
      have hmerged_lt : (mergeBlocks k bs).length < bs.length := by
        rw [hmerged_len, Nat.div_lt_iff_lt_mul (by omega)]
        have : bs.length + k ≤ bs.length * k := by nlinarith
        omega
      have hmerged_ge1 : (mergeBlocks k bs).length ≥ 1 := by
        rw [hmerged_len]; exact Nat.div_pos (by omega) (by omega)
      have hres_eq : dagShortcutReductionAux oracle G acc bs cost =
          dagShortcutReductionAux oracle ((ofDigraph G₀).union (acc.union E)) (acc.union E)
            (mergeBlocks k bs) (ParCost.seq cost (ParCost.oracleCall Gtilde.edgeCount)) := by
        conv_lhs => rw [dagShortcutReductionAux.eq_def]
        dsimp only
        rw [dite_eq_right hk_not_le1, dite_eq_right hlen0, dite_eq_right h1]
        exact congrArg (fun X ↦ dagShortcutReductionAux oracle X (acc.union E) (mergeBlocks k bs)
          (ParCost.seq cost (ParCost.oracleCall Gtilde.edgeCount))) hG_union_eq
      rw [hres_eq]
      have hG'_unit : ∀ {u v} (hadj : ((ofDigraph G₀).union (acc.union E)).Adj u v),
          ((ofDigraph G₀).union (acc.union E)).edgeLen hadj = 1 := by
        intro u v hadj
        rcases edgeLen_union_eq_left_or_right hadj with ⟨hL, heq⟩ | ⟨hR, heq⟩
        · rw [heq]; exact edgeLen_ofDigraph G₀ hL
        · rw [heq]; exact hacc'_unit hR
      have htopo_merged :=
        mergeBlocks_isTopologicalBlockOrder (hG_union_eq ▸ htopo') (k := k) (by omega)
      have hblk_merged :=
        mergeBlocks_reachDiam hG'_unit (hG_union_eq ▸ htopo') (k := k) (by omega) hhop_k
          (hG_union_eq ▸ hblk')
      have hrec := ih (mergeBlocks k bs).length (hlen_eq ▸ hmerged_lt) (mergeBlocks k bs) rfl
        (acc.union E) (ParCost.seq cost (ParCost.oracleCall Gtilde.edgeCount))
        hacc'_unit hacc'_tc hmerged_ge1 htopo_merged hblk_merged
        (by simpa [ParCost.seq, ParCost.oracleCall] using hmax_step) (t0 + 1) hacc'_bound
      have hT_eq : dagIters (groupFactor lam h) bs.length =
          1 + dagIters (groupFactor lam h) (mergeBlocks k bs).length := by
        rw [hmerged_len]; exact dagIters_eq_succ hk2 hlen2
      have ht0_eq : t0 + 1 + dagIters (groupFactor lam h) (mergeBlocks k bs).length =
          t0 + dagIters (groupFactor lam h) bs.length := by omega
      refine ⟨hrec.1, hrec.2.1, ?_, ?_, ?_, hrec.2.2.2.2.2.1, ?_⟩
      · rw [hrec.2.2.1, hT_eq]
        simp only [ParCost.seq, ParCost.oracleCall]
        omega
      · simpa [ParCost.seq, ParCost.oracleCall] using hrec.2.2.2.1
      · simpa [ParCost.seq, ParCost.oracleCall] using hrec.2.2.2.2.1
      · rw [← ht0_eq]
        exact hrec.2.2.2.2.2.2

/-- Unweighted clustered-DAG shortcut reduction theorem (used in Corollary 3.2):
returns an `h`-shortcut of `G` using `T ≤ 4 * max 1 (log_λ n)` sequential calls to `oracle`
with general-`a` and small-`a` size bounds. -/
theorem dagShortcutReduction_spec [Fintype V] [DecidableEq V] [Nonempty V]
    {lam h : ℕ} {a b : ℝ}
    (hlam : 9 ≤ lam) (hh : 9 ≤ h) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (oracle : ShortcutOracle V lam h a b)
    (G : Digraph V) [DecidableRel G.Adj] (blocks : List (Finset V))
    (htopo : IsTopologicalBlockOrder (ofDigraph G) blocks)
    (hdiam : ∀ C ∈ blocks, (ofDigraph G).HasStrongDiameter C (lam * h)) :
    let res := dagShortcutReduction oracle G blocks
    let T := dagIters (groupFactor lam h) blocks.length
    (T : ℝ) ≤ 4 * max 1 (Real.log (Fintype.card V : ℝ) / Real.log (lam : ℝ)) ∧
    IsShortcut G res.1.toDigraph h ∧
    res.2.seqOracleCalls = T ∧
    res.2.addWork = 0 ∧
    res.2.addDepth = 0 ∧
    res.2.maxOracleEdges ≤ res.1.edgeCount + digraphEdgeCount G ∧
    (res.1.edgeCount : ℝ) ≤ (1 + a) ^ T * ((digraphEdgeCount G : ℝ) + (T : ℝ) * b) ∧
    (a * (T : ℝ) ≤ 1 →
      (res.1.edgeCount : ℝ) ≤ 3 * (T : ℝ) * (a * (digraphEdgeCount G : ℝ) + b)) := by
  have hlen_ge1 : blocks.length ≥ 1 := by
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨C, hC, _⟩ := htopo.covers v
    exact List.length_pos_of_mem hC
  have hT_le := dagIters_groupFactor_le hlam hh (length_le_card_of_topo htopo)
  have hblk : ∀ C ∈ blocks, ∀ u v : V,
      (((ofDigraph G).union (empty V)).restrict C).Reachable u v →
      (((ofDigraph G).union (empty V)).restrict C).dist u v ≤ lam * h := by
    intro C hC u v hr
    rw [union_empty] at hr ⊢
    by_cases hu : u ∈ C
    · by_cases hv : v ∈ C
      · exact (hasStrongDiameter_iff.mp (hdiam C hC)) u hu v hv
      · exfalso
        obtain ⟨p⟩ := hr.exists_walk
        cases p with
        | nil => exact hv hu
        | @cons _ b _ hadj r =>
          have hlast : ∀ {x y : V} (q : Walk ((ofDigraph G).restrict C) x y), x ∈ C → y ∈ C := by
            intro x y q hx
            induction q with
            | nil => exact hx
            | cons h2 _ ih2 => exact ih2 ((adj_restrict_iff _ C _ _).mp h2).2.1
          exact hv (hlast r ((adj_restrict_iff _ C _ _).mp hadj).2.1)
    · have huv : u = v := by
        obtain ⟨p⟩ := hr.exists_walk
        cases p with
        | nil => rfl
        | cons hadj _ => exact False.elim (hu ((adj_restrict_iff _ C _ _).mp hadj).1)
      subst huv; simp
  have hmain := dagShortcutReductionAux_spec hlam hh ha hb oracle G blocks (empty V) ParCost.zero
    (fun hadj ↦ False.elim (adj_empty _ _ hadj))
    (fun _ _ hadj ↦ False.elim (adj_empty _ _ hadj))
    hlen_ge1 (by simpa using htopo) hblk (by simp [ParCost.zero]) 0 (by simp)
  dsimp only [dagShortcutReduction] at hmain ⊢
  simp only [zero_add, union_empty, ParCost.zero] at hmain
  set T := dagIters (groupFactor lam h) blocks.length
  set E := (dagShortcutReductionAux oracle (ofDigraph G) (empty V) blocks ParCost.zero).1
  have hEsz : (E.edgeCount : ℝ) ≤
      ((1 + a) ^ T - 1) * (digraphEdgeCount G : ℝ) + (T : ℝ) * (1 + a) ^ T * b :=
    hmain.2.2.2.2.2.2
  refine ⟨hT_le, hmain.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2.1, ?_, ?_⟩
  · have hm_nn : (0 : ℝ) ≤ (digraphEdgeCount G : ℝ) := Nat.cast_nonneg _
    nlinarith
  · intro haT
    have ⟨hle3, hdiff3⟩ := one_add_pow_le_three_of_mul_le_one ha haT
    have hm_nn : (0 : ℝ) ≤ (digraphEdgeCount G : ℝ) := Nat.cast_nonneg _
    have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg _
    have h1 : ((1 + a) ^ T - 1) * (digraphEdgeCount G : ℝ) ≤
        3 * (T : ℝ) * a * (digraphEdgeCount G : ℝ) :=
      mul_le_mul_of_nonneg_right hdiff3 hm_nn
    have h2 : (T : ℝ) * (1 + a) ^ T * b ≤ (T : ℝ) * 3 * b := by
      have : (T : ℝ) * (1 + a) ^ T ≤ (T : ℝ) * 3 := mul_le_mul_of_nonneg_left hle3 hT_nn
      exact mul_le_mul_of_nonneg_right this hb
    linarith

end WeightedDigraph

end Papers.arxiv_2508_20302
