module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, George B. Mertzios, Paul G.
   Spirakis, "Maintaining Bipartite Colourings on Temporal Graphs on a Budget",
   arXiv:2511.20338, https://arxiv.org/abs/2511.20338. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20338.ApproximationPolyTime
public import Papers.arxiv_2511_20338.BipartiteHardness
public import Papers.arxiv_2511_20338.FPTWordRAM
public import Papers.arxiv_2511_20338.NonBipartiteHardness
import Mathlib.Tactic.FinCases

/-!
# Non-Vacuity Witnesses

Unconditional, non-degenerate joint-hypothesis witnesses exercising every headline definition and
theorem in `Papers.arxiv_2511_20338` on concrete finite graphs (`P₃`, `K₃`, and a lifetime-`2`,
`3`-vertex always-path-disjoint temporal graph with underlying graph `K₃` and exact minimum
recolouring cost `1`).

## Main definitions

* `Papers.arxiv_2511_20338.witnessPath3`: the `3`-vertex path `0 — 1 — 2`.
* `Papers.arxiv_2511_20338.witnessEdge02`: the `3`-vertex graph with single edge `0 — 2`.
* `Papers.arxiv_2511_20338.witnessTemporalGraph`: lifetime-`2` temporal graph `(P₃, {0—2})` whose
  underlying graph is `K₃` and whose minimum `2`-recolouring cost is `1`.
* `Papers.arxiv_2511_20338.witnessEncodedK3`: `Cslib.Complexity.Graph` encoding of `K₃`.

## Main results

* `Papers.arxiv_2511_20338.witnessTemporalGraph_isAlwaysDisjointUnionOfPaths`
* `Papers.arxiv_2511_20338.witnessTemporalGraph_minCost_eq_one`
* `Papers.arxiv_2511_20338.witness_observation_1_and_proposition_1`
* `Papers.arxiv_2511_20338.witness_lemma_1_and_theorem_1`
* `Papers.arxiv_2511_20338.witness_lemmas_2_3_and_theorem_2`
* `Papers.arxiv_2511_20338.witness_observation_2_wordRAM`
* `Papers.arxiv_2511_20338.witness_lemma_4_dpEntry_wordRAM`
* `Papers.arxiv_2511_20338.witness_theorem_3_and_proposition_2_wordRAM`
-/

public section

namespace Papers.arxiv_2511_20338

open Cslib.Complexity Cslib.WordRAM

/-! ### Concrete Non-Degenerate Graphs -/

/-- The `3`-vertex path `0 — 1 — 2` on `Fin 3`. -/
@[expose] def witnessPath3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩

instance : DecidableRel witnessPath3.Adj := fun u v =>
  inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨
    (u = 2 ∧ v = 1)))

/-- The `3`-vertex graph on `Fin 3` with single edge `0 — 2` and isolated vertex `1`. -/
@[expose] def witnessEdge02 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)
  symm := ⟨fun _ _ h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h => by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩

instance : DecidableRel witnessEdge02.Adj := fun u v =>
  inferInstanceAs (Decidable ((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0)))

/-- Lifetime-`2`, `3`-vertex temporal graph with snapshot `0` equal to path `0 — 1 — 2` and
snapshot `1` equal to edge `0 — 2`. Its underlying graph is `K₃` and its optimal `2`-recolouring
cost is `1`. -/
@[expose] def witnessTemporalGraph : TemporalGraph (Fin 3) 2 where
  snapshot t := if t.1 = 0 then witnessPath3 else witnessEdge02

instance (t : Fin 2) : DecidableRel (witnessTemporalGraph.snapshot t).Adj := by
  dsimp only [witnessTemporalGraph]
  split_ifs
  · exact inferInstanceAs (DecidableRel witnessPath3.Adj)
  · exact inferInstanceAs (DecidableRel witnessEdge02.Adj)

instance : DecidableRel witnessTemporalGraph.underlyingGraph.Adj := fun u v =>
  decidable_of_iff (∃ t : Fin 2, (witnessTemporalGraph.snapshot t).Adj u v)
    TemporalGraph.underlyingGraph_adj.symm

/-- Concrete `Cslib.Complexity.Graph` encoding of `K₃`. -/
@[expose] def witnessEncodedK3 : Cslib.Complexity.Graph :=
  ⟨[0, 1, 2], [(0, 1), (1, 2), (0, 2)]⟩

/-- Concrete `EncodedTemporalGraph` encoding of `witnessTemporalGraph`. -/
@[expose] def witnessEncodedTemporalGraph : EncodedTemporalGraph :=
  ⟨[0, 1, 2], [[(0, 1), (1, 2)], [(0, 2)]]⟩

/-! ### Structural Properties of `witnessPath3`, `witnessEdge02`, and `witnessTemporalGraph` -/

private theorem witnessPath3_isDisjointUnionOfPaths : IsDisjointUnionOfPaths witnessPath3 := by
  rw [isDisjointUnionOfPaths_iff]
  refine ⟨?_, ?_⟩
  · intro u c hc
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons h₁ p =>
      rename_i v
      cases p with
      | nil => have hlen := hc.three_le_length; simp at hlen
      | cons h₂ q =>
        rename_i w
        cases q with
        | nil => have hlen := hc.three_le_length; simp at hlen
        | cons h₃ r =>
          rename_i z
          have hnd := hc.edges_nodup
          rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
          have hne_uw : u ≠ w := by
            intro h; subst h; exact hnd.1 (by simp [Sym2.eq_swap])
          have hnd2 := hnd.2
          rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd2
          have hne_vz : v ≠ z := by
            intro h; subst h; exact hnd2.1 (by simp [Sym2.eq_swap])
          have huv : u ≠ v := h₁.ne
          have hvw : v ≠ w := h₂.ne
          have hwz : w ≠ z := h₃.ne
          have hzu : z = u := by
            have hu' := u.isLt; have hv' := v.isLt; have hw' := w.isLt; have hz' := z.isLt
            have h1 : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
            have h2 : v.1 ≠ w.1 := fun h => hvw (Fin.ext h)
            have h3 : u.1 ≠ w.1 := fun h => hne_uw (Fin.ext h)
            have h4 : v.1 ≠ z.1 := fun h => hne_vz (Fin.ext h)
            have h5 : w.1 ≠ z.1 := fun h => hwz (Fin.ext h)
            exact Fin.ext (by omega)
          have hno : ∀ a b c : Fin 3,
              ¬(witnessPath3.Adj a b ∧ witnessPath3.Adj b c ∧ witnessPath3.Adj c a) := by decide
          exact hno u v w ⟨h₁, h₂, hzu ▸ h₃⟩
  · intro w
    have hcard : (witnessPath3.neighborSet w).encard = (witnessPath3.degree w : ENat) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.encard_coe_eq_coe_finsetCard,
        SimpleGraph.coe_neighborFinset]
    rw [hcard]
    fin_cases w <;> decide

private theorem witnessEdge02_isDisjointUnionOfPaths : IsDisjointUnionOfPaths witnessEdge02 := by
  refine isDisjointUnionOfPaths_of_maxDegree_le_one fun w => ?_
  have hcard : (witnessEdge02.neighborSet w).encard = (witnessEdge02.degree w : ENat) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.encard_coe_eq_coe_finsetCard,
      SimpleGraph.coe_neighborFinset]
  rw [hcard]
  fin_cases w <;> decide

/-- `witnessTemporalGraph` has every snapshot a disjoint union of paths. -/
theorem witnessTemporalGraph_isAlwaysDisjointUnionOfPaths :
    witnessTemporalGraph.IsAlwaysDisjointUnionOfPaths := by
  rw [TemporalGraph.isAlwaysDisjointUnionOfPaths_iff]
  intro t
  fin_cases t
  · exact witnessPath3_isDisjointUnionOfPaths
  · exact witnessEdge02_isDisjointUnionOfPaths

/-- `witnessTemporalGraph` is always bipartite. -/
theorem witnessTemporalGraph_isAlwaysBipartite : witnessTemporalGraph.IsAlwaysBipartite :=
  witnessTemporalGraph_isAlwaysDisjointUnionOfPaths.isAlwaysBipartite

/-- The underlying graph of `witnessTemporalGraph` is `K₃` (`⊤ : SimpleGraph (Fin 3)`). -/
theorem witnessTemporalGraph_underlyingGraph_eq_top :
    witnessTemporalGraph.underlyingGraph = ⊤ := by
  ext u v
  rw [TemporalGraph.underlyingGraph_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- `K₃` admits no proper `2`-colouring. -/
private theorem not_bipartite_top_fin3 : ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite := by
  rw [isBipartite_iff_nonempty_coloring_bool]
  rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide)
  have h02 : c 0 ≠ c 2 := c.valid (by decide)
  have h12 : c 1 ≠ c 2 := c.valid (by decide)
  cases hc0 : c 0 <;> cases hc1 : c 1 <;> cases hc2 : c 2 <;> simp_all

/-- Exact minimum `2`-recolouring cost of `witnessTemporalGraph` is `1`. -/
theorem witnessTemporalGraph_minCost_eq_one : witnessTemporalGraph.minCost Bool = 1 := by
  refine le_antisymm ?_ ?_
  · let Ψ : TemporalColoring witnessTemporalGraph Bool :=
      ⟨fun t =>
        if h : t.1 = 0 then
          SimpleGraph.Coloring.mk (fun v => decide (v = 1)) fun {u v} huv => by
            simp only [witnessTemporalGraph, h, ↓reduceIte] at huv
            fin_cases u <;> fin_cases v <;> simp_all [witnessPath3]
        else
          SimpleGraph.Coloring.mk (fun v => decide (v = 1 ∨ v = 2)) fun {u v} huv => by
            simp only [witnessTemporalGraph, h, ↓reduceIte] at huv
            fin_cases u <;> fin_cases v <;> simp_all [witnessEdge02]⟩
    have hcost : Ψ.cost = 1 := by
      rw [TemporalColoring.cost_eq_seqCost, seqCost_eq_sum]
      decide
    exact (TemporalGraph.minCost_le Ψ).trans hcost.le
  · obtain ⟨Ψ, hΨ, -⟩ := witnessTemporalGraph.exists_temporalColoring_cost_eq_minCost
      (TemporalGraph.nonempty_temporalColoring_bool witnessTemporalGraph_isAlwaysBipartite)
    by_contra hlt
    have h0 : Ψ.cost = 0 := by omega
    have hbip : witnessTemporalGraph.underlyingGraph.IsBipartite := by
      rw [isBipartite_iff_nonempty_coloring_bool]
      exact (witnessTemporalGraph.exists_temporalColoring_cost_zero_iff (by decide)).mp ⟨Ψ, h0⟩
    rw [witnessTemporalGraph_underlyingGraph_eq_top] at hbip
    exact not_bipartite_top_fin3 hbip

private theorem card_components_witnessPath3 :
    Fintype.card witnessPath3.ConnectedComponent = 1 := by
  have hconn : witnessPath3.Connected := by
    refine ⟨fun u v => ?_⟩
    have h01 : witnessPath3.Reachable 0 1 := SimpleGraph.Adj.reachable (by decide)
    have h12 : witnessPath3.Reachable 1 2 := SimpleGraph.Adj.reachable (by decide)
    have h02 : witnessPath3.Reachable 0 2 := h01.trans h12
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01
    · exact h02
    · exact h01.symm
    · exact SimpleGraph.Reachable.refl _
    · exact h12
    · exact h02.symm
    · exact h12.symm
    · exact SimpleGraph.Reachable.refl _
  exact Fintype.card_eq_one_iff.mpr
    ⟨witnessPath3.connectedComponentMk 0, fun c => c.ind fun v =>
      SimpleGraph.ConnectedComponent.eq.mpr (hconn v 0)⟩

private theorem card_components_witnessEdge02 :
    Fintype.card witnessEdge02.ConnectedComponent = 2 := by
  have hreach : ∀ {u v : Fin 3}, witnessEdge02.Reachable u v →
      decide (u = 1) = decide (v = 1) := by
    rintro u v ⟨p⟩
    induction p with
    | nil => rfl
    | @cons a b c hab _ ih =>
      rw [← ih]
      fin_cases a <;> fin_cases b <;> simp_all [witnessEdge02]
  let f : witnessEdge02.ConnectedComponent → Bool :=
    Quot.lift (fun v : Fin 3 => decide (v = 1)) fun _ _ huv => hreach huv
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro c₁ c₂ h
      refine c₁.ind (fun u => c₂.ind (fun v hv => ?_)) h
      have h02 : witnessEdge02.Reachable 0 2 := SimpleGraph.Adj.reachable (by decide)
      change decide (u = 1) = decide (v = 1) at hv
      fin_cases u <;> fin_cases v
      · rfl
      · exact absurd hv (by decide)
      · exact SimpleGraph.ConnectedComponent.eq.mpr h02
      · exact absurd hv (by decide)
      · rfl
      · exact absurd hv (by decide)
      · exact SimpleGraph.ConnectedComponent.eq.mpr h02.symm
      · exact absurd hv (by decide)
      · rfl
    · intro b
      cases b
      · exact ⟨witnessEdge02.connectedComponentMk 0, rfl⟩
      · exact ⟨witnessEdge02.connectedComponentMk 1, rfl⟩
  rw [Fintype.card_of_bijective hbij, Fintype.card_bool]

private theorem witnessTemporalGraph_maxComponents :
    ∀ t : Fin 2, Fintype.card (witnessTemporalGraph.snapshot t).ConnectedComponent ≤ 2 := by
  intro t
  fin_cases t
  · change Fintype.card witnessPath3.ConnectedComponent ≤ 2
    rw [card_components_witnessPath3]; omega
  · change Fintype.card witnessEdge02.ConnectedComponent ≤ 2
    rw [card_components_witnessEdge02]

/-! ### Joint-Hypothesis Non-Vacuity Witnesses for All Main Results -/

/-- **Witness for Observation 1 & Proposition 1**: `witnessEncodedK3` is `3`-colourable (not
`2`-colourable), belongs to `CTRec 3` via `singleSnapshot` and to `ZeroCostDegOneTRec 3` (and not
`ZeroCostDegOneTRec 2`) via `toEdgeSnapshots`. -/
theorem witness_observation_1_and_proposition_1 :
    witnessEncodedK3 ∈ KColoring 3 ∧
    witnessEncodedK3 ∉ KColoring 2 ∧
    (singleSnapshot witnessEncodedK3, 0) ∈ CTRec 3 ∧
    toEdgeSnapshots witnessEncodedK3 ∈ ZeroCostDegOneTRec 3 ∧
    toEdgeSnapshots witnessEncodedK3 ∉ ZeroCostDegOneTRec 2 := by
  have h3 : witnessEncodedK3 ∈ KColoring 3 := by
    refine ⟨SimpleGraph.Coloring.mk
      (fun v => ⟨v.1, by
        have hv : v.1 ∈ ([0, 1, 2] : List ℕ) := v.2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        omega⟩)
      fun {u v} huv => ?_⟩
    have hne : u ≠ v := witnessEncodedK3.induced.ne_of_adj huv
    intro heq
    exact hne (Subtype.ext (congrArg Fin.val heq))
  have hnot2 : witnessEncodedK3 ∉ KColoring 2 := by
    rintro ⟨c⟩
    let v0 : {x // x ∈ witnessEncodedK3.vertices} := ⟨0, by simp [witnessEncodedK3]⟩
    let v1 : {x // x ∈ witnessEncodedK3.vertices} := ⟨1, by simp [witnessEncodedK3]⟩
    let v2 : {x // x ∈ witnessEncodedK3.vertices} := ⟨2, by simp [witnessEncodedK3]⟩
    have h01 : c v0 ≠ c v1 := c.valid (by
      change witnessEncodedK3.toSimpleGraph.Adj 0 1
      rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
      exact ⟨by decide, Or.inl (by simp [witnessEncodedK3])⟩)
    have h02 : c v0 ≠ c v2 := c.valid (by
      change witnessEncodedK3.toSimpleGraph.Adj 0 2
      rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
      exact ⟨by decide, Or.inl (by simp [witnessEncodedK3])⟩)
    have h12 : c v1 ≠ c v2 := c.valid (by
      change witnessEncodedK3.toSimpleGraph.Adj 1 2
      rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
      exact ⟨by decide, Or.inl (by simp [witnessEncodedK3])⟩)
    have ha := (c v0).isLt
    have hb := (c v1).isLt
    have hc := (c v2).isLt
    have h1 : (c v0).1 ≠ (c v1).1 := fun h => h01 (Fin.ext h)
    have h2 : (c v0).1 ≠ (c v2).1 := fun h => h02 (Fin.ext h)
    have h3' : (c v1).1 ≠ (c v2).1 := fun h => h12 (Fin.ext h)
    omega
  exact ⟨h3, hnot2,
    (singleSnapshot_mem_CTRec_iff 3 witnessEncodedK3).mpr h3,
    (toEdgeSnapshots_mem_zeroCostDegOneTRec_iff 3 witnessEncodedK3).mpr h3,
    fun h => hnot2 ((toEdgeSnapshots_mem_zeroCostDegOneTRec_iff 2 witnessEncodedK3).mp h)⟩

private theorem minUnCutCost_top_fin3 : minUnCutCost (⊤ : SimpleGraph (Fin 3)) = 1 := by
  refine le_antisymm ?_ ?_
  · let S : Finset (Fin 3) := {2}
    have hduality := monoEdgeCount_add_card_interedges (⊤ : SimpleGraph (Fin 3)) S
    have hinter : ((⊤ : SimpleGraph (Fin 3)).interedges S Sᶜ).card = 2 := by decide
    have hedges : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
    have hmono : monoEdgeCount (⊤ : SimpleGraph (Fin 3)) (fun w => decide (w ∈ S)) = 1 := by omega
    exact (minUnCutCost_le (⊤ : SimpleGraph (Fin 3)) _).trans hmono.le
  · obtain ⟨c, hc⟩ := exists_coloring_monoEdgeCount_eq_minUnCutCost (⊤ : SimpleGraph (Fin 3))
    by_contra hlt
    have h0 : monoEdgeCount (⊤ : SimpleGraph (Fin 3)) c = 0 := by omega
    rw [monoEdgeCount_eq_zero_iff] at h0
    exact not_bipartite_top_fin3
      (isBipartite_iff_nonempty_coloring_bool.mpr ⟨SimpleGraph.Coloring.mk c fun {x y} h =>
        h0 x y h⟩)

/-- **Witness for Lemma 1 & Theorem 1**: on `K₃` (`minUnCutCost = 1`), both the abstract gadget
`mucGadget` and the polynomial-time encoded reduction `mucToTRec` yield lifetime-`2`
disjoint-union-of-paths temporal graphs with exact minimum cost `1` (`(·, 1)` yes, `(·, 0)` no). -/
theorem witness_lemma_1_and_theorem_1 :
    minUnCutCost (⊤ : SimpleGraph (Fin 3)) = 1 ∧
    (∀ enum : ∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).neighborFinset v ≃
        Fin ((⊤ : SimpleGraph (Fin 3)).degree v),
      (mucGadget (⊤ : SimpleGraph (Fin 3)) enum).IsAlwaysDisjointUnionOfPaths ∧
      (mucGadget (⊤ : SimpleGraph (Fin 3)) enum).minCost Bool = 1) ∧
    (witnessEncodedK3, 1) ∈ MinUnCut ∧
    (witnessEncodedK3, 0) ∉ MinUnCut ∧
    (mucToTRec witnessEncodedK3, 1) ∈ TwoTRecPathsLifetimeTwo ∧
    (mucToTRec witnessEncodedK3, 0) ∉ TwoTRecPathsLifetimeTwo := by
  have heq : minUnCutCost witnessEncodedK3.induced = 1 := by
    let e : {x // x ∈ witnessEncodedK3.vertices} ≃ Fin 3 :=
      { toFun := fun v => ⟨v.1, by
          have hv : v.1 ∈ ([0, 1, 2] : List ℕ) := v.2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          omega⟩
        invFun := fun i => ⟨i.1, by fin_cases i <;> simp [witnessEncodedK3]⟩
        left_inv := fun v => Subtype.ext rfl
        right_inv := fun i => Fin.ext rfl }
    have hiso : witnessEncodedK3.induced ≃g (⊤ : SimpleGraph (Fin 3)) :=
      { toEquiv := e
        map_rel_iff' := by
          rintro ⟨a, ha⟩ ⟨b, hb⟩
          have ha' : a ∈ ([0, 1, 2] : List ℕ) := ha
          have hb' : b ∈ ([0, 1, 2] : List ℕ) := hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha' hb'
          rw [SimpleGraph.top_adj, ne_eq, Fin.ext_iff]
          change a ≠ b ↔ witnessEncodedK3.toSimpleGraph.Adj a b
          rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
          rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
            simp [witnessEncodedK3] }
    have h1 : minUnCutCost witnessEncodedK3.induced ≤ minUnCutCost (⊤ : SimpleGraph (Fin 3)) := by
      obtain ⟨c, hc⟩ := exists_coloring_monoEdgeCount_eq_minUnCutCost (⊤ : SimpleGraph (Fin 3))
      have hcard := monoEdgeCount_comp_iso hiso c
      have hle := minUnCutCost_le witnessEncodedK3.induced (c ∘ hiso)
      omega
    have h2 : minUnCutCost (⊤ : SimpleGraph (Fin 3)) ≤ minUnCutCost witnessEncodedK3.induced := by
      obtain ⟨c, hc⟩ := exists_coloring_monoEdgeCount_eq_minUnCutCost witnessEncodedK3.induced
      have hcard := monoEdgeCount_comp_iso hiso.symm c
      have hle := minUnCutCost_le (⊤ : SimpleGraph (Fin 3)) (c ∘ hiso.symm)
      omega
    have htop := minUnCutCost_top_fin3
    omega
  have hmem1 : (witnessEncodedK3, 1) ∈ MinUnCut := by
    rw [mem_MinUnCut_iff]
    obtain ⟨c, hc⟩ := exists_coloring_monoEdgeCount_eq_minUnCutCost witnessEncodedK3.induced
    exact ⟨c, (hc.trans heq).le⟩
  have hmem0 : (witnessEncodedK3, 0) ∉ MinUnCut := by
    rw [mem_MinUnCut_iff]
    rintro ⟨c, hc⟩
    have hle := minUnCutCost_le witnessEncodedK3.induced c
    rw [heq] at hle
    exact absurd (hle.trans hc) (by decide)
  refine ⟨minUnCutCost_top_fin3, fun enum =>
    ⟨mucGadget_isAlwaysDisjointUnionOfPaths _ enum,
      (minCost_mucGadget_eq_minUnCutCost _ enum).trans minUnCutCost_top_fin3⟩,
    hmem1, hmem0,
    (mucToTRec_mem_twoTRecPaths_iff witnessEncodedK3 1).mpr hmem1,
    fun h => hmem0 ((mucToTRec_mem_twoTRecPaths_iff witnessEncodedK3 0).mp h)⟩

/-- **Witness for Lemmas 2–3 & Theorem 2**: on `witnessTemporalGraph`, both the auxiliary
`MinUnCut` optimum `minUnCutCost (auxiliaryGraph witnessTemporalGraph)` and the exact minimum
temporal recolouring cost `witnessTemporalGraph.minCost Bool` equal `1`, and the encoded instance
`witnessEncodedTemporalGraph` is always bipartite and admits a feasible lifted colouring via
`liftAuxCut`. -/
theorem witness_lemmas_2_3_and_theorem_2 :
    minUnCutCost (auxiliaryGraph witnessTemporalGraph) = 1 ∧
    witnessTemporalGraph.minCost Bool = 1 ∧
    witnessEncodedTemporalGraph.toTemporalGraph.IsAlwaysBipartite ∧
    witnessEncodedTemporalGraph.IsFeasibleTwoColoring
      (liftAuxCut witnessEncodedTemporalGraph []) := by
  have haux : minUnCutCost (auxiliaryGraph witnessTemporalGraph) = 1 := by
    have h1 := minUnCutCost_auxiliaryGraph_le_minCost
      witnessTemporalGraph witnessTemporalGraph_isAlwaysBipartite
    have h2 := minCost_le_two_mul_minUnCutCost_auxiliaryGraph
      witnessTemporalGraph witnessTemporalGraph_isAlwaysBipartite
    rw [witnessTemporalGraph_minCost_eq_one] at h1 h2
    omega
  have hbip_enc : witnessEncodedTemporalGraph.toTemporalGraph.IsAlwaysBipartite := by
    rw [TemporalGraph.isAlwaysBipartite_iff]
    rintro ⟨tval, ht⟩
    rw [isBipartite_iff_nonempty_coloring_bool]
    simp only [witnessEncodedTemporalGraph, List.length_cons, List.length_nil] at ht
    interval_cases tval
    · refine ⟨SimpleGraph.Coloring.mk (fun v => decide (v.1 = 1)) fun {u v} huv => ?_⟩
      have hu := u.2; have hv := v.2
      simp only [witnessEncodedTemporalGraph, List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rw [EncodedTemporalGraph.toTemporalGraph_snapshot_adj] at huv
      rcases hu with ha | ha | ha <;> rcases hv with hb | hb | hb <;>
        simp [witnessEncodedTemporalGraph, ha, hb] at huv ⊢
    · refine ⟨SimpleGraph.Coloring.mk (fun v => decide (v.1 = 2)) fun {u v} huv => ?_⟩
      have hu := u.2; have hv := v.2
      simp only [witnessEncodedTemporalGraph, List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rw [EncodedTemporalGraph.toTemporalGraph_snapshot_adj] at huv
      rcases hu with ha | ha | ha <;> rcases hv with hb | hb | hb <;>
        simp [witnessEncodedTemporalGraph, ha, hb] at huv ⊢
  exact ⟨haux, witnessTemporalGraph_minCost_eq_one, hbip_enc,
    (liftAuxCut_feasible_and_cost_le witnessEncodedTemporalGraph hbip_enc []).1⟩

/-- **Witness for Observation 2 on the Word-RAM**: instantiates `observation_2_wordRAM_no_isolated`
on the `3`-vertex path `witnessPath3` (`k = 1`, `w = 16`), witnessing all joint hypotheses
simultaneously (`1 ≤ n`, positive vertex degrees, bipartite, `≤ k` components, `Fits w`). -/
theorem witness_observation_2_wordRAM :
    ∃ r C pc : ℕ, 0 < C ∧ ∃ prog : Program .exact r,
      ∃ (y : Data r) (steps res : ℕ),
        Runs 16 prog (State.init (encodeStaticCSR witnessPath3)) ⟨pc, y⟩ steps ∧
        step 16 prog ⟨pc, y⟩ = .halt res ∧
        steps + 1 ≤ C * witnessPath3.edgeFinset.card * 2 ^ 1 ∧
        res = 2 ∧
        ColoringsAt witnessPath3 res (stOutBase 3 (2 * witnessPath3.edgeFinset.card))
          ⟨y.mem, 0⟩ := by
  obtain ⟨r, C, pc, hC, prog, hprog⟩ := observation_2_wordRAM_no_isolated
  have hdeg : ∀ v : Fin 3, 0 < witnessPath3.degree v := by
    intro v; fin_cases v <;> decide
  have hcomp : Fintype.card witnessPath3.ConnectedComponent ≤ 1 := by
    rw [card_components_witnessPath3]
  have hedge : witnessPath3.edgeFinset.card = 2 := by decide
  have hw : Fits 16 (staticWorkspace 3 (2 * witnessPath3.edgeFinset.card) 1) := by
    rw [fits_iff, staticWorkspace_eq_add, hedge]; omega
  obtain ⟨y, steps, res, hruns, hhalt, hsteps, hres, hcols⟩ :=
    hprog witnessPath3 1 16 (by omega) hdeg
      witnessPath3_isDisjointUnionOfPaths.isBipartite hcomp hw
  rw [card_components_witnessPath3] at hres
  exact ⟨r, C, pc, hC, prog, y, steps, res, hruns, hhalt, hsteps, hres, hcols⟩

/-- **Witness for Lemma 4 on the Word-RAM**: instantiates `lemma_4_dpEntry_wordRAM_pos` on
`witnessTemporalGraph` at `t = 0` (`k = 2`, `w = 16`) with target colouring
`0 ↦ false, 1 ↦ true, 2 ↦ true`, witnessing all joint hypotheses and exact output `1`. -/
theorem witness_lemma_4_dpEntry_wordRAM :
    ∃ r C pc : ℕ, 0 < C ∧ ∃ prog : Program .exact r,
      ∃ (enumPrev : Fin (Fintype.card
          {c // c ∈ properColoringsFinset (witnessTemporalGraph.snapshot ⟨0, by decide⟩)}) ≃
          {c // c ∈ properColoringsFinset (witnessTemporalGraph.snapshot ⟨0, by decide⟩)})
        (y : Data r) (steps res : ℕ),
        let ψ : Fin 3 → Bool := fun v => decide (v = 1 ∨ v = 2)
        Runs 16 prog (State.init (encodeDPEntryInput witnessTemporalGraph
          witnessTemporalGraph_isAlwaysBipartite 0 (by decide) ψ enumPrev)) ⟨pc, y⟩ steps ∧
        step 16 prog ⟨pc, y⟩ = .halt res ∧
        steps + 1 ≤ C * 3 * 2 ^ 2 ∧
        res = dpTable witnessTemporalGraph witnessTemporalGraph_isAlwaysBipartite 1 (by decide) ψ ∧
        res = 1 := by
  obtain ⟨r, C, pc, hC, prog, hprog⟩ := lemma_4_dpEntry_wordRAM_pos
  let ψ : Fin 3 → Bool := fun v => decide (v = 1 ∨ v = 2)
  let enumPrev := (Fintype.equivFin
    {c // c ∈ properColoringsFinset (witnessTemporalGraph.snapshot ⟨0, by decide⟩)}).symm
  have hw : Fits 16 (dpEntryWorkspace 3 0 2) := by
    rw [fits_iff, dpEntryWorkspace_eq_add]; omega
  obtain ⟨y, steps, res, hruns, hhalt, hsteps, hres⟩ :=
    hprog witnessTemporalGraph witnessTemporalGraph_isAlwaysBipartite 0 (by decide) ψ enumPrev
      2 16 (by omega) (witnessTemporalGraph_maxComponents ⟨0, by decide⟩) hw
  have hdp_val :
      dpTable witnessTemporalGraph witnessTemporalGraph_isAlwaysBipartite 1 (by decide) ψ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [dpTable_succ]
      let φ : Fin 3 → Bool := fun v => decide (v = 1)
      have hφ : φ ∈ properColoringsFinset (witnessTemporalGraph.snapshot ⟨0, by decide⟩) := by
        rw [mem_properColoringsFinset_iff]
        intro u v huv
        fin_cases u <;> fin_cases v <;> simp_all [φ, witnessTemporalGraph, witnessPath3]
      have hinf := Finset.inf'_le
        (f := fun c => dpTable witnessTemporalGraph witnessTemporalGraph_isAlwaysBipartite 0
          (by decide) c + hammingDist c ψ) hφ
      rw [dpTable_zero, Nat.zero_add] at hinf
      have hhd : hammingDist φ ψ = 1 := by decide
      omega
    · have hψ_mem : ψ ∈ properColoringsFinset (witnessTemporalGraph.snapshot ⟨1, by decide⟩) := by
        rw [mem_properColoringsFinset_iff]
        intro u v huv
        fin_cases u <;> fin_cases v <;> simp_all [ψ, witnessTemporalGraph, witnessEdge02]
      obtain ⟨c, hc_prop, _, hc_cost⟩ := exists_prefix_cost_eq_dpTable witnessTemporalGraph
        witnessTemporalGraph_isAlwaysBipartite 1 (by decide) ψ hψ_mem
      let Ψ : TemporalColoring witnessTemporalGraph Bool :=
        ⟨fun i => SimpleGraph.Coloring.mk (c i) fun {u v} huv =>
          (mem_properColoringsFinset_iff.mp (hc_prop i)) u v huv⟩
      have h1 : 1 ≤ Ψ.cost := by
        rw [← witnessTemporalGraph_minCost_eq_one]
        exact TemporalGraph.minCost_le Ψ
      rw [TemporalColoring.cost_eq_seqCost] at h1
      change 1 ≤ seqCost c at h1
      omega
  exact ⟨r, C, pc, hC, prog, enumPrev, y, steps, res, hruns, hhalt, hsteps, hres,
    hres.trans hdp_val⟩

/-- **Witness for Theorem 3 & Proposition 2 on the Word-RAM**: instantiates
`proposition_2_reconstruct_wordRAM` (and hence `theorem_3_fpt_wordRAM`) on `witnessTemporalGraph`
(`n = 3`, `T = 2`, `k = 2`, `w = 16`), witnessing all joint hypotheses simultaneously and yielding
halting output `1 = witnessTemporalGraph.minCost Bool` together with a materialized optimal
temporal sequence `2`-colouring in memory. -/
theorem witness_theorem_3_and_proposition_2_wordRAM :
    ∃ r C pc : ℕ, 0 < C ∧ ∃ prog : Program .exact r,
      ∃ (y : Data r) (steps res : ℕ),
        Runs 16 prog (State.init (encodeTemporalCSR witnessTemporalGraph 2)) ⟨pc, y⟩ steps ∧
        step 16 prog ⟨pc, y⟩ = .halt res ∧
        steps + 1 ≤ C * (2 * witnessTemporalGraph.underlyingGraph.edgeFinset.card * 2 ^ 2 +
          3 * 2 * 2 ^ (2 * 2)) ∧
        res = 1 ∧
        OptimalTemporalColoringAt witnessTemporalGraph
          (tmpOptOutBase 3 2 (totalArcs witnessTemporalGraph) (2 ^ 2)) ⟨y.mem, 0⟩ := by
  obtain ⟨r, C, pc, hC, prog, hprog⟩ := proposition_2_reconstruct_wordRAM
  have harcs : totalArcs witnessTemporalGraph = 6 := by
    have h0 : (witnessTemporalGraph.snapshot 0).edgeFinset.card = 2 := by decide
    have h1 : (witnessTemporalGraph.snapshot 1).edgeFinset.card = 1 := by decide
    rw [totalArcs_eq_sum, Fin.sum_univ_two, h0, h1]
  have hw : Fits 16 (temporalWorkspace 3 2 2 (totalArcs witnessTemporalGraph) + 2) := by
    rw [fits_iff, harcs, temporalWorkspace_eq_workBase_add]; omega
  obtain ⟨y, steps, res, hruns, hhalt, hsteps, hres, hopt⟩ :=
    hprog witnessTemporalGraph 2 16 (by omega) (by omega)
      witnessTemporalGraph_isAlwaysBipartite witnessTemporalGraph_maxComponents hw
  rw [witnessTemporalGraph_minCost_eq_one] at hres
  exact ⟨r, C, pc, hC, prog, y, steps, res, hruns, hhalt, hsteps, hres, hopt⟩

end Papers.arxiv_2511_20338
