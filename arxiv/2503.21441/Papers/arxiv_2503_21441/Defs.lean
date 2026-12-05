module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Seth, "A Tolerant Independent Set
   Tester", arXiv:2503.21441, https://arxiv.org/abs/2503.21441. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PropertyTesting.DenseGraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Combinatorics.SimpleGraph.Container
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions and Basic API for Tolerant Independent Set Testing

This module defines the graph-theoretic quantities, fingerprint and container data structures,
maximum removal ratio, and greedy fingerprint/container procedures from Cameron Seth,
*A Tolerant Independent Set Tester* (`arXiv:2503.21441`).

## Main definitions

* `Papers.arxiv_2503_21441.inducedEdgeCount`: the number of edges `|E(S)|` in the induced
  subgraph `G[S]`.
* `Papers.arxiv_2503_21441.higherDegSet`: the set `S_{↑v}` of vertices in `S` having strictly
  more neighbors in `S` than `v` (`main.tex:291`).
* `Papers.arxiv_2503_21441.subgraphEdgeDensity`: the edge density `|E(S)| / choose(|S|, 2)`
  (`main.tex:292`).
* `Papers.arxiv_2503_21441.HasRhoIndepSet`, `IsClose`, `IsEpsFar`: the `ρ`-independent set
  property and dense-graph closeness/farness in terms of `Cslib.DenseGraphTesting.editDist`
  (`main.tex:130-141`).
* `Papers.arxiv_2503_21441.StepOp`, `Fingerprint`, `Fingerprint.IsOn`, `Fingerprint.verts`:
  fingerprints `(F, R)` on a vertex subset `U` (`def:fingeprint`, `main.tex:211-218`).
* `Papers.arxiv_2503_21441.mrr`: the maximum removal ratio `MRR_G(J, C)`
  (`def:MRR`, `main.tex:491-495`).
* `Papers.arxiv_2503_21441.applyOp`, `containerAt`, `containerGen`: the Container Generator
  (`alg:Container`, `main.tex:522-541`).
* `Papers.arxiv_2503_21441.chooseBestStep`, `fingerprintLoop`, `fingerprintGen`: the Fingerprint
  Generator (`alg:Fingerprint`, `main.tex:499-520`).
-/

public section

namespace Papers.arxiv_2503_21441

open SimpleGraph Finset

section GraphQuantities

variable {V : Type*}

/-- The number of edges `|E(S)|` in the induced subgraph `G[S]` (`main.tex:289`). -/
noncomputable def inducedEdgeCount (G : SimpleGraph V) (S : Finset V) : ℕ := by
  classical
  exact #(G.induce (S : Set V)).edgeFinset

/-- The set `S_{↑v} = {u ∈ S : |N(u) ∩ S| > |N(v) ∩ S|}` of vertices in `S` with strictly more
neighbors in `S` than `v` (`main.tex:291`). -/
noncomputable def higherDegSet (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V := by
  classical
  exact S.filter fun u ↦ G.inducedDeg S v < G.inducedDeg S u

/-- The edge density `|E(S)| / choose(|S|, 2)` of the induced subgraph `G[S]`
(`main.tex:292`). -/
noncomputable def subgraphEdgeDensity (G : SimpleGraph V) (S : Finset V) : ℝ :=
  (inducedEdgeCount G S : ℝ) / ((S.card.choose 2 : ℕ) : ℝ)

/-- When `|S| ≥ 2`, `subgraphEdgeDensity G S ≤ c` iff `|E(S)| ≤ c * choose(|S|, 2)`. -/
theorem subgraphEdgeDensity_le_iff {G : SimpleGraph V} {S : Finset V} {c : ℝ} (hS : 2 ≤ S.card) :
    subgraphEdgeDensity G S ≤ c ↔
      (inducedEdgeCount G S : ℝ) ≤ c * ((S.card.choose 2 : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < ((S.card.choose 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hS
  exact div_le_iff₀ hpos

/-- Induced degree equals the cardinality of the neighbor filter inside `S`. -/
theorem inducedDeg_eq_card_filter (G : SimpleGraph V) (S : Finset V) (v : V)
    [DecidablePred (G.Adj v)] :
    G.inducedDeg S v = #(S.filter (G.Adj v)) := by
  classical
  rw [SimpleGraph.inducedDeg_def, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

/-- Adding `v` to `S` does not change `|N(v) ∩ S|`, so `G.inducedDeg S v = deg_{G[S ∪ {v}]}(v)`. -/
theorem inducedDeg_insert_self [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (v : V) :
    G.inducedDeg (insert v S) v = G.inducedDeg S v := by
  classical
  rw [inducedDeg_eq_card_filter, inducedDeg_eq_card_filter]
  congr 1
  ext w
  simp only [mem_filter, mem_insert]
  refine ⟨fun ⟨hw, hadj⟩ ↦ ⟨hw.resolve_left fun h ↦ ?_, hadj⟩,
    fun ⟨hw, hadj⟩ ↦ ⟨Or.inr hw, hadj⟩⟩
  subst h
  exact G.loopless.irrefl w hadj

/-- Cardinality of `S` minus the neighbors of `v`. -/
theorem card_filter_not_adj (G : SimpleGraph V) (S : Finset V) (v : V)
    [DecidablePred (G.Adj v)] :
    #(S.filter fun u ↦ ¬ G.Adj v u) = S.card - G.inducedDeg S v := by
  rw [inducedDeg_eq_card_filter]
  have h := Finset.card_filter_add_card_filter_not (s := S) (p := G.Adj v)
  omega

/-- Membership characterization for `higherDegSet G S v`. -/
theorem mem_higherDegSet_iff {G : SimpleGraph V} {S : Finset V} {v u : V} :
    u ∈ higherDegSet G S v ↔ u ∈ S ∧ G.inducedDeg S v < G.inducedDeg S u := by
  classical
  simp [higherDegSet]

/-- `S_{↑v}` is a subset of `S`. -/
theorem higherDegSet_subset (G : SimpleGraph V) (S : Finset V) (v : V) :
    higherDegSet G S v ⊆ S := by
  intro u hu
  exact (mem_higherDegSet_iff.mp hu).1

/-- Smaller induced degree gives a larger `higherDegSet`. -/
theorem higherDegSet_subset_of_inducedDeg_le {G : SimpleGraph V} {S : Finset V} {u v : V}
    (h : G.inducedDeg S u ≤ G.inducedDeg S v) :
    higherDegSet G S v ⊆ higherDegSet G S u := by
  intro w hw
  rw [mem_higherDegSet_iff] at hw ⊢
  exact ⟨hw.1, lt_of_le_of_lt h hw.2⟩

/-- Cardinality of `S \ S_{↑v}`. -/
theorem card_sdiff_higherDegSet [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (v : V) :
    #(S \ higherDegSet G S v) = S.card - #(higherDegSet G S v) :=
  Finset.card_sdiff_of_subset (higherDegSet_subset G S v)

/-- Handshaking lemma for the induced subgraph `G[S]`:
`2 * |E(S)| = ∑ v ∈ S, |N(v) ∩ S|`. -/
theorem two_mul_inducedEdgeCount (G : SimpleGraph V) (S : Finset V) :
    2 * inducedEdgeCount G S = ∑ v ∈ S, G.inducedDeg S v := by
  classical
  have hhand := (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : (S : Set V), (G.induce (S : Set V)).degree v =
      ∑ v ∈ S, G.inducedDeg S v := by
    rw [← Finset.sum_coe_sort S (fun v ↦ G.inducedDeg S v)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact (G.inducedDeg_eq_degree_induce S v.2).symm
  rw [inducedEdgeCount, ← hhand, hsum]

/-- Counting ordered interedges via `inducedDeg`. -/
theorem card_interedges_eq_sum_inducedDeg (G : SimpleGraph V) [DecidableRel G.Adj]
    (U W : Finset V) :
    #(G.interedges U W) = ∑ u ∈ U, G.inducedDeg W u := by
  classical
  rw [SimpleGraph.interedges, Rel.interedges]
  have hbi : (U ×ˢ W).filter (fun p : V × V ↦ G.Adj p.1 p.2) =
      U.biUnion (fun u ↦ (W.filter (G.Adj u)).map
        ⟨fun w ↦ (u, w), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
    ext ⟨u, w⟩
    simp only [mem_filter, mem_product, mem_biUnion, mem_map]
    constructor
    · rintro ⟨⟨hu, hw⟩, hadj⟩
      exact ⟨u, hu, w, ⟨hw, hadj⟩, rfl⟩
    · rintro ⟨u', hu', w', ⟨hw', hadj⟩, h⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact ⟨⟨hu', hw'⟩, hadj⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.card_map, inducedDeg_eq_card_filter]
  · intro u₁ _ u₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨w₁, _, rfl⟩
    rcases hp₂ with ⟨w₂, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

/-- Symmetry of `interedges` cardinality for any `SimpleGraph`. -/
theorem card_interedges_comm (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    #(G.interedges A B) = #(G.interedges B A) := by
  let _ : Std.Symm G.Adj := G.symm
  exact Rel.card_interedges_comm (r := G.Adj) A B

/-- On the empty vertex set, `inducedEdgeCount` is zero. -/
@[simp]
theorem inducedEdgeCount_empty (G : SimpleGraph V) : inducedEdgeCount G ∅ = 0 := by
  have h := two_mul_inducedEdgeCount G ∅
  simp only [sum_empty] at h
  omega

/-- Monotonicity of `inducedEdgeCount` under subset inclusion. -/
@[gcongr]
theorem inducedEdgeCount_mono (G : SimpleGraph V) {S T : Finset V} (hST : S ⊆ T) :
    inducedEdgeCount G S ≤ inducedEdgeCount G T := by
  classical
  have hsub :
      (G.induce (S : Set V)).edgeFinset.map
          (Function.Embedding.subtype (· ∈ (S : Set V))).sym2Map ⊆
      (G.induce (T : Set V)).edgeFinset.map
          (Function.Embedding.subtype (· ∈ (T : Set V))).sym2Map := by
    intro e he
    simp only [mem_map, SimpleGraph.mem_edgeFinset] at he ⊢
    rcases he with ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ u v =>
      refine ⟨s(⟨u.1, hST u.2⟩, ⟨v.1, hST v.2⟩), he', ?_⟩
      simp [Function.Embedding.sym2Map]
  have hcard := Finset.card_le_card hsub
  simp only [Finset.card_map] at hcard
  exact hcard

/-- Induced edge count is bounded by `choose(|S|, 2)`. -/
theorem inducedEdgeCount_le_choose_two (G : SimpleGraph V) (S : Finset V) :
    inducedEdgeCount G S ≤ S.card.choose 2 := by
  have h := two_mul_inducedEdgeCount G S
  have hdeg : ∀ v ∈ S, G.inducedDeg S v ≤ S.card - 1 := by
    intro v hv
    classical
    rw [inducedDeg_eq_card_filter]
    have hsub : S.filter (G.Adj v) ⊆ S.erase v := by
      intro w hw
      rw [mem_filter] at hw
      refine mem_erase.mpr ⟨fun heq ↦ ?_, hw.1⟩
      subst heq
      exact G.loopless.irrefl w hw.2
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hv])
  have hsum : ∑ v ∈ S, G.inducedDeg S v ≤ S.card * (S.card - 1) := by
    calc ∑ v ∈ S, G.inducedDeg S v
        ≤ ∑ _v ∈ S, (S.card - 1) := Finset.sum_le_sum hdeg
      _ = S.card * (S.card - 1) := by simp
  rw [Nat.choose_two_right]
  have h2 : 2 * inducedEdgeCount G S ≤ S.card * (S.card - 1) := h.symm ▸ hsum
  omega

/-- Edge count decomposition for a disjoint union `A ∪ B`:
`|E(A ∪ B)| = |E(A)| + |E(B)| + |E(A, B)|`. -/
theorem inducedEdgeCount_union_of_disjoint [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {A B : Finset V} (hAB : Disjoint A B) :
    inducedEdgeCount G (A ∪ B) =
      inducedEdgeCount G A + inducedEdgeCount G B + #(G.interedges A B) := by
  have h2 : 2 * inducedEdgeCount G (A ∪ B) =
      2 * (inducedEdgeCount G A + inducedEdgeCount G B + #(G.interedges A B)) := by
    rw [two_mul_inducedEdgeCount, Finset.sum_union hAB]
    have hdegU : ∀ S₁ S₂ : Finset V, Disjoint S₁ S₂ → ∀ v : V,
        G.inducedDeg (S₁ ∪ S₂) v = G.inducedDeg S₁ v + G.inducedDeg S₂ v := by
      intro S₁ S₂ hdisj v
      rw [inducedDeg_eq_card_filter, inducedDeg_eq_card_filter, inducedDeg_eq_card_filter,
        Finset.filter_union, Finset.card_union_of_disjoint]
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj
    have hA : ∑ v ∈ A, G.inducedDeg (A ∪ B) v =
        ∑ v ∈ A, G.inducedDeg A v + ∑ v ∈ A, G.inducedDeg B v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ hdegU A B hAB v
    have hB : ∑ v ∈ B, G.inducedDeg (A ∪ B) v =
        ∑ v ∈ B, G.inducedDeg A v + ∑ v ∈ B, G.inducedDeg B v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ hdegU A B hAB v
    have hcomm : #(G.interedges B A) = #(G.interedges A B) :=
      card_interedges_comm G B A
    rw [hA, hB, ← two_mul_inducedEdgeCount G A, ← two_mul_inducedEdgeCount G B,
      ← card_interedges_eq_sum_inducedDeg G A B, ← card_interedges_eq_sum_inducedDeg G B A, hcomm]
    ring
  omega

/-- Adding vertices `B` to a disjoint set `A` adds at most `|B| * |A ∪ B|` edges. -/
theorem inducedEdgeCount_union_le [DecidableEq V] (G : SimpleGraph V) {A B : Finset V}
    (hAB : Disjoint A B) :
    inducedEdgeCount G (A ∪ B) ≤ inducedEdgeCount G A + B.card * (A ∪ B).card := by
  classical
  rw [inducedEdgeCount_union_of_disjoint G hAB]
  have h1 : inducedEdgeCount G B ≤ B.card * B.card := by
    have := inducedEdgeCount_le_choose_two G B
    have h2 : B.card.choose 2 ≤ B.card * B.card := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    omega
  have h2 : #(G.interedges A B) ≤ B.card * A.card := by
    rw [card_interedges_comm]
    exact Rel.card_interedges_le_mul G.Adj B A
  have hcard : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hAB
  rw [hcard, Nat.mul_add]
  omega

/-- An induced subgraph has zero edges if and only if its vertex set is independent. -/
theorem inducedEdgeCount_eq_zero_iff_isIndepSet (G : SimpleGraph V) (S : Finset V) :
    inducedEdgeCount G S = 0 ↔ G.IsIndepSet (S : Set V) := by
  classical
  rw [inducedEdgeCount, Finset.card_eq_zero, SimpleGraph.edgeFinset_eq_empty]
  constructor
  · intro h u hu v hv hne hadj
    have : (G.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
    rw [h] at this
    exact this
  · intro h
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
    intro hadj
    exact h hu hv (G.ne_of_adj hadj) hadj

/-- Sum of `inducedEdgeCount` over all `k`-subsets of `S` (`2 ≤ k`):
`∑ U ∈ S.powersetCard k, |E(U)| = choose(|S| - 2, k - 2) * |E(S)|`. -/
theorem sum_inducedEdgeCount_powersetCard (G : SimpleGraph V)
    (S : Finset V) {k : ℕ} (hk : 2 ≤ k) :
    ∑ U ∈ S.powersetCard k, inducedEdgeCount G U =
      (S.card - 2).choose (k - 2) * inducedEdgeCount G S := by
  classical
  have h2 : ∀ U : Finset V,
      2 * inducedEdgeCount G U = #(G.interedges U U) := by
    intro U
    rw [two_mul_inducedEdgeCount, card_interedges_eq_sum_inducedDeg]
  have h2_sum : ∀ U : Finset V,
      2 * inducedEdgeCount G U =
        ∑ p ∈ U ×ˢ U, if G.Adj p.1 p.2 then (1 : ℕ) else 0 := by
    intro U
    rw [h2 U, SimpleGraph.interedges, Rel.interedges, Finset.card_filter]
  have hmul : 2 * ∑ U ∈ S.powersetCard k, inducedEdgeCount G U =
      2 * ((S.card - 2).choose (k - 2) * inducedEdgeCount G S) := by
    rw [Finset.mul_sum]
    have hstep1 :
        ∑ U ∈ S.powersetCard k, 2 * inducedEdgeCount G U =
          ∑ U ∈ S.powersetCard k,
            ∑ p ∈ U ×ˢ U, if G.Adj p.1 p.2 then (1 : ℕ) else 0 :=
      Finset.sum_congr rfl fun U _ ↦ h2_sum U
    rw [hstep1]
    have hswap :
        ∑ U ∈ S.powersetCard k, ∑ p ∈ U ×ˢ U, (if G.Adj p.1 p.2 then (1 : ℕ) else 0) =
        ∑ p ∈ S ×ˢ S,
          ∑ U ∈ (S.powersetCard k).filter (fun U ↦ p.1 ∈ U ∧ p.2 ∈ U),
            (if G.Adj p.1 p.2 then (1 : ℕ) else 0) := by
      rw [Finset.sum_comm' (t' := S ×ˢ S)
        (s' := fun p ↦ (S.powersetCard k).filter fun U ↦ p.1 ∈ U ∧ p.2 ∈ U)]
      intro U p
      simp only [mem_powersetCard, mem_product, mem_filter]
      constructor
      · rintro ⟨⟨hUS, hUk⟩, hp1, hp2⟩
        exact ⟨⟨⟨hUS, hUk⟩, hp1, hp2⟩, hUS hp1, hUS hp2⟩
      · rintro ⟨⟨⟨hUS, hUk⟩, hp1, hp2⟩, _⟩
        exact ⟨⟨hUS, hUk⟩, hp1, hp2⟩
    rw [hswap]
    have hcnt : ∀ p ∈ S ×ˢ S, G.Adj p.1 p.2 →
        #((S.powersetCard k).filter fun U ↦ p.1 ∈ U ∧ p.2 ∈ U) =
          (S.card - 2).choose (k - 2) := by
      intro p hp hadj
      rcases mem_product.mp hp with ⟨hp1, hp2⟩
      have hne : p.1 ≠ p.2 := G.ne_of_adj hadj
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      let T := (S.erase p.1).erase p.2
      have hTcard : T.card = S.card - 2 := by
        have hp2' : p.2 ∈ S.erase p.1 := mem_erase.mpr ⟨hne.symm, hp2⟩
        rw [card_erase_of_mem hp2', card_erase_of_mem hp1]
        omega
      have hbij :
          ((S.powersetCard (m + 2)).filter fun U ↦ p.1 ∈ U ∧ p.2 ∈ U).card =
            (T.powersetCard m).card := by
        refine Finset.card_bij (fun U _ ↦ (U.erase p.1).erase p.2) ?_ ?_ ?_
        · intro U hU
          simp only [mem_filter, mem_powersetCard] at hU ⊢
          rcases hU with ⟨⟨hUS, hUc⟩, hp1U, hp2U⟩
          have hp2U' : p.2 ∈ U.erase p.1 := mem_erase.mpr ⟨hne.symm, hp2U⟩
          refine ⟨?_, ?_⟩
          · intro x hx
            simp only [T, mem_erase] at hx ⊢
            exact ⟨hx.1, hx.2.1, hUS hx.2.2⟩
          · rw [card_erase_of_mem hp2U', card_erase_of_mem hp1U, hUc]
            omega
        · intro U₁ hU₁ U₂ hU₂ heq
          simp only [mem_filter, mem_powersetCard] at hU₁ hU₂
          ext x
          by_cases hx1 : x = p.1
          · subst hx1; exact iff_of_true hU₁.2.1 hU₂.2.1
          · by_cases hx2 : x = p.2
            · subst hx2; exact iff_of_true hU₁.2.2 hU₂.2.2
            · have h := Finset.ext_iff.mp heq x
              simpa [mem_erase, hx1, hx2] using h
        · intro W hW
          rw [mem_powersetCard] at hW
          refine ⟨insert p.1 (insert p.2 W), ?_, ?_⟩
          · simp only [mem_filter, mem_powersetCard]
            have hp2W : p.2 ∉ W := fun h ↦ (mem_erase.mp (hW.1 h)).1 rfl
            have hp1W : p.1 ∉ insert p.2 W := by
              rw [mem_insert]
              rintro (h | h)
              · exact hne h
              · exact (mem_erase.mp (mem_erase.mp (hW.1 h)).2).1 rfl
            refine ⟨⟨?_, ?_⟩, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩
            · intro x hx
              rcases mem_insert.mp hx with rfl | hx'
              · exact hp1
              · rcases mem_insert.mp hx' with rfl | hx''
                · exact hp2
                · exact (mem_erase.mp (mem_erase.mp (hW.1 hx'')).2).2
            · rw [card_insert_of_notMem hp1W, card_insert_of_notMem hp2W, hW.2]
          · have hp2W : p.2 ∉ W := fun h ↦ (mem_erase.mp (hW.1 h)).1 rfl
            have hp1W : p.1 ∉ insert p.2 W := by
              rw [mem_insert]
              rintro (h | h)
              · exact hne h
              · exact (mem_erase.mp (mem_erase.mp (hW.1 h)).2).1 rfl
            rw [erase_insert hp1W, erase_insert hp2W]
      rw [hbij, card_powersetCard, hTcard]
      simp
    calc
      ∑ p ∈ S ×ˢ S,
          ∑ U ∈ (S.powersetCard k).filter (fun U ↦ p.1 ∈ U ∧ p.2 ∈ U),
            (if G.Adj p.1 p.2 then (1 : ℕ) else 0)
          = ∑ p ∈ S ×ˢ S, (S.card - 2).choose (k - 2) *
              (if G.Adj p.1 p.2 then (1 : ℕ) else 0) := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            by_cases hadj : G.Adj p.1 p.2
            · simp only [hadj, ↓reduceIte, Finset.sum_const, smul_eq_mul, mul_one, hcnt p hp hadj]
            · simp [hadj]
      _ = (S.card - 2).choose (k - 2) * ∑ p ∈ S ×ˢ S, if G.Adj p.1 p.2 then 1 else 0 := by
            rw [Finset.mul_sum]
      _ = 2 * ((S.card - 2).choose (k - 2) * inducedEdgeCount G S) := by
            rw [← h2_sum S]; ring
  omega

/-- Sum of `interedges A R` over all `m`-subsets `R ⊆ B` (`1 ≤ m`):
`∑ R ∈ B.powersetCard m, |E(A, R)| = choose(|B| - 1, m - 1) * |E(A, B)|`. -/
theorem sum_card_interedges_powersetCard (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) {m : ℕ} (hm : 1 ≤ m) :
    ∑ R ∈ B.powersetCard m, #(G.interedges A R) =
      (B.card - 1).choose (m - 1) * #(G.interedges A B) := by
  classical
  have hrew : ∀ R : Finset V,
      #(G.interedges A R) = ∑ v ∈ R, G.inducedDeg A v := by
    intro R
    rw [card_interedges_comm, card_interedges_eq_sum_inducedDeg]
  simp_rw [hrew]
  rw [Finset.sum_comm' (t' := B)
    (s' := fun v ↦ (B.powersetCard m).filter (fun R ↦ v ∈ R))]
  · have hcnt : ∀ v ∈ B,
        #((B.powersetCard m).filter (fun R ↦ v ∈ R)) = (B.card - 1).choose (m - 1) := by
      intro v hv
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
      have hbij :
          ((B.powersetCard (r + 1)).filter (fun R ↦ v ∈ R)).card =
            ((B.erase v).powersetCard r).card := by
        refine Finset.card_bij (fun R _ ↦ R.erase v) ?_ ?_ ?_
        · intro R hR
          simp only [mem_filter, mem_powersetCard] at hR ⊢
          exact ⟨Finset.erase_subset_erase v hR.1.1,
            by rw [card_erase_of_mem hR.2, hR.1.2]; omega⟩
        · intro R₁ hR₁ R₂ hR₂ heq
          simp only [mem_filter] at hR₁ hR₂
          rw [← Finset.insert_erase hR₁.2, ← Finset.insert_erase hR₂.2, heq]
        · intro W hW
          rw [mem_powersetCard] at hW
          have hvW : v ∉ W := fun h ↦ (mem_erase.mp (hW.1 h)).1 rfl
          refine ⟨insert v W, ?_, erase_insert hvW⟩
          simp only [mem_filter, mem_powersetCard]
          refine ⟨⟨?_, by rw [card_insert_of_notMem hvW, hW.2]⟩, mem_insert_self _ _⟩
          intro x hx
          rcases mem_insert.mp hx with rfl | hx'
          · exact hv
          · exact mem_of_mem_erase (hW.1 hx')
      rw [hbij, card_powersetCard, card_erase_of_mem hv]
      simp
    calc
      ∑ v ∈ B, ∑ _R ∈ (B.powersetCard m).filter (fun R ↦ v ∈ R), G.inducedDeg A v
          = ∑ v ∈ B, (B.card - 1).choose (m - 1) * G.inducedDeg A v := by
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            rw [Finset.sum_const, smul_eq_mul, hcnt v hv]
      _ = (B.card - 1).choose (m - 1) * ∑ v ∈ B, G.inducedDeg A v := by
            rw [Finset.mul_sum]
  · intro R v
    simp only [mem_powersetCard, mem_filter]
    exact ⟨fun ⟨⟨hRB, hRm⟩, hvR⟩ ↦ ⟨⟨⟨hRB, hRm⟩, hvR⟩, hRB hvR⟩,
      fun ⟨⟨⟨hRB, hRm⟩, hvR⟩, _⟩ ↦ ⟨⟨hRB, hRm⟩, hvR⟩⟩

/-- Induced edge count is invariant under pulling back along an embedding. -/
theorem inducedEdgeCount_comap_embedding {W : Type*}
    (G : SimpleGraph V) (f : W ↪ V) (S : Finset W) :
    inducedEdgeCount (G.comap f) S = inducedEdgeCount G (S.map f) := by
  have h2 : 2 * inducedEdgeCount (G.comap f) S = 2 * inducedEdgeCount G (S.map f) := by
    rw [two_mul_inducedEdgeCount, two_mul_inducedEdgeCount, Finset.sum_map]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    classical
    rw [inducedDeg_eq_card_filter, inducedDeg_eq_card_filter]
    have hmap : (S.filter ((G.comap f).Adj w)).map f = (S.map f).filter (G.Adj (f w)) := by
      ext v
      simp only [mem_map, mem_filter, SimpleGraph.comap_adj]
      constructor
      · rintro ⟨u, ⟨huS, hadj⟩, rfl⟩
        exact ⟨⟨u, huS, rfl⟩, hadj⟩
      · rintro ⟨⟨u, huS, rfl⟩, hadj⟩
        exact ⟨u, ⟨huS, hadj⟩, rfl⟩
    rw [← Finset.card_map f, hmap]
  omega

end GraphQuantities

/-! ### Property Testing Definitions (`ρ`-IndepSet, Closeness, Farness) -/

section PropertyTesting

variable {V : Type*}

/-- Any graph `H` having `U` as an independent set has edit distance at least `|E_G(U)|` from
`G`. -/
theorem inducedEdgeCount_le_editDist_of_isIndepSet [Finite V] {G H : SimpleGraph V} {U : Finset V}
    (hU : H.IsIndepSet (U : Set V)) :
    inducedEdgeCount G U ≤ Cslib.DenseGraphTesting.editDist G H := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [Cslib.DenseGraphTesting.editDist_eq_card, inducedEdgeCount]
  have hsub :
      (G.induce (U : Set V)).edgeFinset.map
          (Function.Embedding.subtype (· ∈ (U : Set V))).sym2Map ⊆
      symmDiff G.edgeFinset H.edgeFinset := by
    intro e he
    simp only [mem_map, SimpleGraph.mem_edgeFinset] at he
    rcases he with ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ u v =>
      rw [Finset.mem_symmDiff]
      left
      refine ⟨SimpleGraph.mem_edgeFinset.mpr he', ?_⟩
      intro hH
      rw [SimpleGraph.mem_edgeFinset] at hH
      have hne : u.1 ≠ v.1 := G.ne_of_adj he'
      exact hU u.2 v.2 hne hH
  have hcard := Finset.card_le_card hsub
  simpa using hcard

/-- Deleting all edges inside `U` produces a graph with `U` independent and edit distance
`|E_G(U)|`. -/
theorem exists_isIndepSet_editDist_eq [Finite V] (G : SimpleGraph V) (U : Finset V) :
    ∃ H : SimpleGraph V,
      H.IsIndepSet (U : Set V) ∧ Cslib.DenseGraphTesting.editDist G H = inducedEdgeCount G U := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let s : Finset (Sym2 V) :=
    (G.induce (U : Set V)).edgeFinset.map
      (Function.Embedding.subtype (· ∈ (U : Set V))).sym2Map
  have hs : s ⊆ G.edgeFinset := by
    intro e he
    simp only [s, mem_map, SimpleGraph.mem_edgeFinset] at he ⊢
    rcases he with ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ u v => exact he'
  refine ⟨G.deleteEdges s, ?_, ?_⟩
  · intro u hu v hv _ hadj
    rw [SimpleGraph.deleteEdges_adj] at hadj
    apply hadj.2
    simp only [s, Finset.mem_coe, mem_map, SimpleGraph.mem_edgeFinset]
    exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hadj.1, rfl⟩
  · rw [Cslib.DenseGraphTesting.editDist_deleteEdges G hs, inducedEdgeCount]
    simp [s]

variable [Fintype V]

/-- The `ρ`-independent set property (`main.tex:141`): `G` contains an independent set of size
`⌊ρ * |V|⌋`. -/
def HasRhoIndepSet (G : SimpleGraph V) (ρ : ℝ) : Prop :=
  ∃ I : Finset V, I.card = ⌊ρ * (Fintype.card V : ℝ)⌋₊ ∧ G.IsIndepSet (I : Set V)

/-- `G` is `ε`-close to property `P` (`main.tex:135`): at most `ε n²` edges need to be added or
removed to satisfy `P`, measured by `Cslib.DenseGraphTesting.editDist`. -/
def IsClose (G : SimpleGraph V) (P : SimpleGraph V → Prop) (ε : ℝ) : Prop :=
  ∃ H : SimpleGraph V, P H ∧
    (Cslib.DenseGraphTesting.editDist G H : ℝ) ≤ ε * ((Fintype.card V : ℝ) ^ 2)

/-- `G` is `ε`-far from property `P` (`main.tex:130`): at least `ε n²` edges must be added or
removed to satisfy `P`, measured by `Cslib.DenseGraphTesting.editDist`. -/
def IsEpsFar (G : SimpleGraph V) (P : SimpleGraph V → Prop) (ε : ℝ) : Prop :=
  ∀ H : SimpleGraph V, P H →
    ε * ((Fintype.card V : ℝ) ^ 2) ≤ (Cslib.DenseGraphTesting.editDist G H : ℝ)

/-- Strict `Cslib.DenseGraphTesting.IsFar` implies `IsEpsFar`. -/
theorem isEpsFar_of_cslib_isFar {G : SimpleGraph V} {P : SimpleGraph V → Prop} {ε : ℝ}
    (h : Cslib.DenseGraphTesting.IsFar G P ε) : IsEpsFar G P ε := by
  rw [Cslib.DenseGraphTesting.isFar_iff] at h
  intro H hH
  have hlt := h H hH
  have hcast : ((Fintype.card V ^ 2 : ℕ) : ℝ) = (Fintype.card V : ℝ) ^ 2 := by push_cast; rfl
  rw [hcast] at hlt
  exact hlt.le

/-- Characterization of `IsClose` for `HasRhoIndepSet`: `G` is `ε`-close to `ρ`-IndepSet iff
there is a subset `U` of size `⌊ρ n⌋` with at most `ε n²` edges. -/
theorem isClose_hasRhoIndepSet_iff (G : SimpleGraph V) (ρ ε : ℝ) :
    IsClose G (fun H ↦ HasRhoIndepSet H ρ) ε ↔
      ∃ U : Finset V, U.card = ⌊ρ * (Fintype.card V : ℝ)⌋₊ ∧
        (inducedEdgeCount G U : ℝ) ≤ ε * ((Fintype.card V : ℝ) ^ 2) := by
  constructor
  · rintro ⟨H, ⟨U, hUcard, hUindep⟩, hdist⟩
    refine ⟨U, hUcard, le_trans ?_ hdist⟩
    exact_mod_cast inducedEdgeCount_le_editDist_of_isIndepSet hUindep
  · rintro ⟨U, hUcard, hedge⟩
    obtain ⟨H, hUindep, hdist⟩ := exists_isIndepSet_editDist_eq G U
    exact ⟨H, ⟨U, hUcard, hUindep⟩, by rw [hdist]; exact hedge⟩

/-- Characterization of `IsEpsFar` for `HasRhoIndepSet`: `G` is `ε`-far from `ρ`-IndepSet iff
every subset `U` of size `⌊ρ n⌋` has at least `ε n²` edges. -/
theorem isEpsFar_hasRhoIndepSet_iff (G : SimpleGraph V) (ρ ε : ℝ) :
    IsEpsFar G (fun H ↦ HasRhoIndepSet H ρ) ε ↔
      ∀ U : Finset V, U.card = ⌊ρ * (Fintype.card V : ℝ)⌋₊ →
        ε * ((Fintype.card V : ℝ) ^ 2) ≤ (inducedEdgeCount G U : ℝ) := by
  constructor
  · intro hfar U hUcard
    obtain ⟨H, hUindep, hdist⟩ := exists_isIndepSet_editDist_eq G U
    have := hfar H ⟨U, hUcard, hUindep⟩
    rwa [hdist] at this
  · rintro hfar H ⟨U, hUcard, hUindep⟩
    refine le_trans (hfar U hUcard) ?_
    exact_mod_cast inducedEdgeCount_le_editDist_of_isIndepSet hUindep

/-- Every graph on `n > 0` vertices is not `ε`-far from `ρ`-IndepSet when `ε ≥ ρ² / 2`
(`main.tex:160`). -/
theorem not_isEpsFar_hasRhoIndepSet_of_ge (G : SimpleGraph V) {ρ ε : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hε : ρ ^ 2 / 2 ≤ ε) (hn : 0 < Fintype.card V) :
    ¬ IsEpsFar G (fun H ↦ HasRhoIndepSet H ρ) ε := by
  intro hfar
  rw [isEpsFar_hasRhoIndepSet_iff] at hfar
  set k := ⌊ρ * (Fintype.card V : ℝ)⌋₊
  have hk_le_n : k ≤ Fintype.card V := by
    have h1 : ρ * (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) := by nlinarith
    exact Nat.floor_le_of_le h1
  obtain ⟨U, _, hUcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (by simpa using hk_le_n)
  have hge := hfar U hUcard
  have hle : (inducedEdgeCount G U : ℝ) ≤ (k.choose 2 : ℝ) := by
    exact_mod_cast (hUcard ▸ inducedEdgeCount_le_choose_two G U)
  have hchoose : (k.choose 2 : ℝ) < (k : ℝ) ^ 2 / 2 ∨ k = 0 := by
    by_cases hk0 : k = 0
    · exact Or.inr hk0
    · left
      rw [Nat.choose_two_right]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have hdiv : ((k * (k - 1) / 2 : ℕ) : ℝ) ≤ ((k * (k - 1) : ℕ) : ℝ) / 2 := by
        exact_mod_cast Nat.cast_div_le
      have hcast : ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (Nat.pos_of_ne_zero hk0), Nat.cast_one]
      nlinarith
  have hk_le_rho : (k : ℝ) ≤ ρ * (Fintype.card V : ℝ) := Nat.floor_le (by positivity)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn
  rcases hchoose with hlt | hk0
  · have hsq : (k : ℝ) ^ 2 ≤ (ρ * (Fintype.card V : ℝ)) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  · rw [hk0] at hle
    norm_num at hle
    rw [hle, Nat.cast_zero] at hge
    have hpos : 0 < ε * ((Fintype.card V : ℝ) ^ 2) := by
      have : 0 < ε := by nlinarith
      positivity
    linarith

/-- If `G` is `ε`-far from `ρ`-IndepSet (`0 < ε`, `ρ ≤ 1`, `n > 0`), then `⌊ρ n⌋ ≥ 2`. -/
theorem two_le_floor_rho_mul_card_of_isEpsFar {G : SimpleGraph V} {ρ ε : ℝ}
    (hfar : IsEpsFar G (fun H ↦ HasRhoIndepSet H ρ) ε)
    (hε : 0 < ε) (hρ1 : ρ ≤ 1) (hn : 0 < Fintype.card V) :
    2 ≤ ⌊ρ * (Fintype.card V : ℝ)⌋₊ := by
  by_contra hlt
  push Not at hlt
  rw [isEpsFar_hasRhoIndepSet_iff] at hfar
  set k := ⌊ρ * (Fintype.card V : ℝ)⌋₊
  have hk_le_n : k ≤ Fintype.card V := by
    by_cases hρ0 : 0 ≤ ρ
    · exact Nat.floor_le_of_le (by nlinarith)
    · have : k = 0 := Nat.floor_eq_zero.mpr (by nlinarith)
      omega
  obtain ⟨U, _, hUcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (by simpa using hk_le_n)
  have hge := hfar U hUcard
  have hzero : inducedEdgeCount G U = 0 := by
    have hle := inducedEdgeCount_le_choose_two G U
    rw [hUcard] at hle
    have : k.choose 2 = 0 := Nat.choose_eq_zero_of_lt hlt
    omega
  rw [hzero, Nat.cast_zero] at hge
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn
  have : 0 < ε * ((Fintype.card V : ℝ) ^ 2) := by positivity
  linarith

/-- Density lower bound for subsets of size at least `ρ n` in an `ε`-far graph (`main.tex:592`):
if `G` is `ε`-far from `ρ`-IndepSet and `|S| ≥ ρ n`, then `|E(S)| ≥ (ε / ρ²) |S|²`. -/
theorem inducedEdgeCount_ge_of_isEpsFar {G : SimpleGraph V} {ρ ε : ℝ}
    (hfar : IsEpsFar G (fun H ↦ HasRhoIndepSet H ρ) ε)
    (hε : 0 < ε) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {S : Finset V} (hS : ρ * (Fintype.card V : ℝ) ≤ (S.card : ℝ)) :
    (ε / ρ ^ 2) * (S.card : ℝ) ^ 2 ≤ (inducedEdgeCount G S : ℝ) := by
  classical
  by_cases hn0 : Fintype.card V = 0
  · have hSe : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v _
      exact (Fintype.card_eq_zero_iff.mp hn0).elim v
    subst hSe
    simp
  have hn : 0 < Fintype.card V := Nat.pos_of_ne_zero hn0
  set k := ⌊ρ * (Fintype.card V : ℝ)⌋₊
  have hk2 : 2 ≤ k := two_le_floor_rho_mul_card_of_isEpsFar hfar hε hρ1 hn
  have hk_le_rho : (k : ℝ) ≤ ρ * (Fintype.card V : ℝ) := Nat.floor_le (by positivity)
  have hk_le_S : k ≤ S.card := by exact_mod_cast hk_le_rho.trans hS
  rw [isEpsFar_hasRhoIndepSet_iff] at hfar
  have hsum_ge :
      ((S.card.choose k : ℕ) : ℝ) * (ε * (Fintype.card V : ℝ) ^ 2) ≤
        ((S.card - 2).choose (k - 2) : ℝ) * (inducedEdgeCount G S : ℝ) := by
    have hsum_nat := sum_inducedEdgeCount_powersetCard G S hk2
    have hsum_cast :
        ∑ U ∈ S.powersetCard k, (inducedEdgeCount G U : ℝ) =
          ((S.card - 2).choose (k - 2) : ℝ) * (inducedEdgeCount G S : ℝ) := by
      exact_mod_cast hsum_nat
    rw [← hsum_cast]
    calc
      ((S.card.choose k : ℕ) : ℝ) * (ε * (Fintype.card V : ℝ) ^ 2)
          = ∑ _U ∈ S.powersetCard k, (ε * (Fintype.card V : ℝ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      _ ≤ ∑ U ∈ S.powersetCard k, (inducedEdgeCount G U : ℝ) := by
            refine Finset.sum_le_sum fun U hU ↦ hfar U (Finset.mem_powersetCard.mp hU).2
  have hchoose_id :
      S.card * (S.card - 1) * (S.card - 2).choose (k - 2) =
        k * (k - 1) * S.card.choose k := by
    have hmul_step : ∀ a b : ℕ, b ≤ a →
        (a + 1) * a.choose b = (b + 1) * (a + 1).choose (b + 1) := by
      intro a b hab
      have h1 := Nat.choose_mul_factorial_mul_factorial hab
      have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hab)
      have hsub : a + 1 - (b + 1) = a - b := by omega
      rw [hsub] at h2
      have hpos : 0 < b.factorial * (a - b).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      have heq : ((a + 1) * a.choose b) * (b.factorial * (a - b).factorial) =
          ((b + 1) * (a + 1).choose (b + 1)) * (b.factorial * (a - b).factorial) := by
        calc
          ((a + 1) * a.choose b) * (b.factorial * (a - b).factorial)
              = (a + 1) * (a.choose b * b.factorial * (a - b).factorial) := by ring
          _ = (a + 1) * a.factorial := by rw [h1]
          _ = (a + 1).factorial := (Nat.factorial_succ a).symm
          _ = (a + 1).choose (b + 1) * (b + 1).factorial * (a - b).factorial := h2.symm
          _ = (a + 1).choose (b + 1) * ((b + 1) * b.factorial) * (a - b).factorial := by
                rw [Nat.factorial_succ]
          _ = ((b + 1) * (a + 1).choose (b + 1)) * (b.factorial * (a - b).factorial) := by ring
      exact Nat.eq_of_mul_eq_mul_right hpos heq
    have h1 := hmul_step (S.card - 1) (k - 1) (by omega)
    have h2 := hmul_step (S.card - 2) (k - 2) (by omega)
    have hS1 : S.card - 1 + 1 = S.card := by omega
    have hk1 : k - 1 + 1 = k := by omega
    have hS2 : S.card - 2 + 1 = S.card - 1 := by omega
    have hk2' : k - 2 + 1 = k - 1 := by omega
    rw [hS1, hk1] at h1
    rw [hS2, hk2'] at h2
    calc
      S.card * (S.card - 1) * (S.card - 2).choose (k - 2)
          = S.card * ((S.card - 1) * (S.card - 2).choose (k - 2)) := by ring
      _ = S.card * ((k - 1) * (S.card - 1).choose (k - 1)) := by rw [h2]
      _ = (k - 1) * (S.card * (S.card - 1).choose (k - 1)) := by ring
      _ = (k - 1) * (k * S.card.choose k) := by rw [h1]
      _ = k * (k - 1) * S.card.choose k := by ring
  have hchoose_pos : (0 : ℝ) < ((S.card - 2).choose (k - 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hchoose_id_real :
      (S.card : ℝ) * ((S.card : ℝ) - 1) * ((S.card - 2).choose (k - 2) : ℝ) =
        (k : ℝ) * ((k : ℝ) - 1) * (S.card.choose k : ℝ) := by
    have := congrArg (Nat.cast (R := ℝ)) hchoose_id
    push_cast [Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_sub (by omega : 1 ≤ k)] at this
    exact this
  have hratio : (S.card : ℝ) ^ 2 * ((k : ℝ) * ((k : ℝ) - 1)) ≤
      (k : ℝ) ^ 2 * ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
    have hkS : (k : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hk_le_S
    have hdiff :
        (k : ℝ) ^ 2 * ((S.card : ℝ) * ((S.card : ℝ) - 1)) -
          (S.card : ℝ) ^ 2 * ((k : ℝ) * ((k : ℝ) - 1)) =
        (k : ℝ) * (S.card : ℝ) * ((S.card : ℝ) - (k : ℝ)) := by ring
    have hnn : 0 ≤ (k : ℝ) * (S.card : ℝ) * ((S.card : ℝ) - (k : ℝ)) := by
      have : 0 ≤ (S.card : ℝ) - (k : ℝ) := by linarith
      positivity
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hstep1 :
      (S.card : ℝ) ^ 2 * (ε * (Fintype.card V : ℝ) ^ 2) ≤
        (k : ℝ) ^ 2 * (inducedEdgeCount G S : ℝ) := by
    have hmul1 :
        (k : ℝ) * ((k : ℝ) - 1) * ((S.card.choose k : ℝ) * (ε * (Fintype.card V : ℝ) ^ 2)) ≤
          (k : ℝ) * ((k : ℝ) - 1) *
            (((S.card - 2).choose (k - 2) : ℝ) * (inducedEdgeCount G S : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    have hlhs :
        (k : ℝ) * ((k : ℝ) - 1) * ((S.card.choose k : ℝ) * (ε * (Fintype.card V : ℝ) ^ 2)) =
          ((S.card - 2).choose (k - 2) : ℝ) *
            ((S.card : ℝ) * ((S.card : ℝ) - 1) * (ε * (Fintype.card V : ℝ) ^ 2)) := by
      linear_combination -(ε * (Fintype.card V : ℝ) ^ 2) * hchoose_id_real
    rw [hlhs] at hmul1
    have hstep0 :
        (S.card : ℝ) * ((S.card : ℝ) - 1) * (ε * (Fintype.card V : ℝ) ^ 2) ≤
          (k : ℝ) * ((k : ℝ) - 1) * (inducedEdgeCount G S : ℝ) := by
      have hmul1' :
          ((S.card - 2).choose (k - 2) : ℝ) *
              ((S.card : ℝ) * ((S.card : ℝ) - 1) * (ε * (Fintype.card V : ℝ) ^ 2)) ≤
            ((S.card - 2).choose (k - 2) : ℝ) *
              ((k : ℝ) * ((k : ℝ) - 1) * (inducedEdgeCount G S : ℝ)) := by
        linarith
      exact le_of_mul_le_mul_left hmul1' hchoose_pos
    have hcomb :
        (k : ℝ) * ((k : ℝ) - 1) * ((S.card : ℝ) ^ 2 * (ε * (Fintype.card V : ℝ) ^ 2)) ≤
          (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) ^ 2 * (inducedEdgeCount G S : ℝ)) := by
      calc
        (k : ℝ) * ((k : ℝ) - 1) * ((S.card : ℝ) ^ 2 * (ε * (Fintype.card V : ℝ) ^ 2))
            = ((S.card : ℝ) ^ 2 * ((k : ℝ) * ((k : ℝ) - 1))) *
                (ε * (Fintype.card V : ℝ) ^ 2) := by ring
        _ ≤ ((k : ℝ) ^ 2 * ((S.card : ℝ) * ((S.card : ℝ) - 1))) *
                (ε * (Fintype.card V : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = (k : ℝ) ^ 2 *
              ((S.card : ℝ) * ((S.card : ℝ) - 1) * (ε * (Fintype.card V : ℝ) ^ 2)) := by ring
        _ ≤ (k : ℝ) ^ 2 * ((k : ℝ) * ((k : ℝ) - 1) * (inducedEdgeCount G S : ℝ)) :=
              mul_le_mul_of_nonneg_left hstep0 (by positivity)
        _ = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) ^ 2 * (inducedEdgeCount G S : ℝ)) := by ring
    exact le_of_mul_le_mul_left hcomb (by positivity)
  have hk_sq : (k : ℝ) ^ 2 ≤ (ρ * (Fintype.card V : ℝ)) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hstep2 :
      (S.card : ℝ) ^ 2 * (ε * (Fintype.card V : ℝ) ^ 2) ≤
        (ρ * (Fintype.card V : ℝ)) ^ 2 * (inducedEdgeCount G S : ℝ) :=
    hstep1.trans (mul_le_mul_of_nonneg_right hk_sq (by positivity))
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hrho_pos : (0 : ℝ) < ρ ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hrho_pos]
  nlinarith [sq_pos_of_pos hn_pos]

end PropertyTesting

/-! ### Fingerprints, Maximum Removal Ratio, and Algorithms 1 & 2 -/

section Fingerprints

/-- The two container-shrinking operations paired with each fingerprint vertex
(`def:fingeprint`, `main.tex:214`, `main.tex:237`):
`up` (`↑`) removes strictly higher-degree vertices; `down` (`↓`) removes neighbors. -/
inductive StepOp : Type
  | up : StepOp
  | down : StepOp
  deriving DecidableEq

instance instFintypeStepOp : Fintype StepOp where
  elems := {.up, .down}
  complete := fun x ↦ by cases x <;> simp

@[simp]
theorem card_stepOp : Fintype.card StepOp = 2 := rfl

/-- A fingerprint `(F, R)` (`def:fingeprint`, `main.tex:211-218`): a sequence `seq` of
`(vertex, operation)` pairs together with an optional revision `rev` consisting of a step index
`i < seq.length` and a vertex `u`. -/
@[ext]
structure Fingerprint (V : Type*) where
  /-- The fingerprint sequence `F = (f_1, …, f_|F|)`. -/
  seq : List (V × StepOp)
  /-- The optional revision `R ∈ ([|F|] × V) ∪ {⊥}` (0-indexed step `i < seq.length`). -/
  rev : Option (ℕ × V)
  deriving DecidableEq

/-- Predicate that a fingerprint `(F, R)` belongs to `ℱ(U)` (`def:fingeprint`, `main.tex:217`):
every vertex in `F` lies in `U`, and if `R = some (i, u)` then `i < |F|` and `u ∈ U`. -/
def Fingerprint.IsOn {V : Type*} (fp : Fingerprint V) (U : Finset V) : Prop :=
  (∀ p ∈ fp.seq, p.1 ∈ U) ∧ (∀ r ∈ fp.rev, r.1 < fp.seq.length ∧ r.2 ∈ U)

/-- `IsOn` is monotone in the vertex subset `U`. -/
theorem Fingerprint.IsOn.mono {V : Type*} {fp : Fingerprint V} {U₁ U₂ : Finset V}
    (h : fp.IsOn U₁) (hsub : U₁ ⊆ U₂) : fp.IsOn U₂ :=
  ⟨fun p hp ↦ hsub (h.1 p hp), fun r hr ↦ ⟨(h.2 r hr).1, hsub (h.2 r hr).2⟩⟩

/-- Characterization of `IsOn` for an unrevised fingerprint `(F, none)`. -/
theorem Fingerprint.isOn_none_iff {V : Type*} {F : List (V × StepOp)} {U : Finset V} :
    (Fingerprint.mk F none).IsOn U ↔ ∀ p ∈ F, p.1 ∈ U := by
  simp [Fingerprint.IsOn]

/-- Characterization of `IsOn` for a revised fingerprint `(F, some (i, v))`. -/
theorem Fingerprint.isOn_some_iff {V : Type*} {F : List (V × StepOp)} {i : ℕ} {v : V}
    {U : Finset V} :
    (Fingerprint.mk F (some (i, v))).IsOn U ↔ (∀ p ∈ F, p.1 ∈ U) ∧ i < F.length ∧ v ∈ U := by
  simp [Fingerprint.IsOn]

/-- Any revision index in a valid fingerprint `fp ∈ ℱ(U)` is strictly less than `fp.seq.length`. -/
theorem Fingerprint.IsOn.rev_lt_length {V : Type*} {fp : Fingerprint V} {U : Finset V}
    (h : fp.IsOn U) {i : ℕ} {v : V} (hr : (i, v) ∈ fp.rev) : i < fp.seq.length :=
  (h.2 (i, v) hr).1

/-- The set `F_vert` of all vertices appearing in `fp.seq` or `fp.rev` (`main.tex:352`). -/
def Fingerprint.verts {V : Type*} [DecidableEq V] (fp : Fingerprint V) : Finset V :=
  (fp.seq.map Prod.fst).toFinset ∪ (fp.rev.map Prod.snd).toFinset

/-- Membership characterization for `Fingerprint.verts`. -/
theorem Fingerprint.mem_verts_iff {V : Type*} [DecidableEq V] {fp : Fingerprint V} {v : V} :
    v ∈ fp.verts ↔ (∃ op : StepOp, (v, op) ∈ fp.seq) ∨ (∃ i : ℕ, (i, v) ∈ fp.rev) := by
  simp only [Fingerprint.verts, mem_union, List.mem_toFinset, List.mem_map, Option.mem_toFinset,
    Option.mem_map, Prod.exists]
  constructor
  · rintro (⟨a, op, hmem, rfl⟩ | ⟨i, a, hmem, rfl⟩)
    · exact Or.inl ⟨op, hmem⟩
    · exact Or.inr ⟨i, hmem⟩
  · rintro (⟨op, hmem⟩ | ⟨i, hmem⟩)
    · exact Or.inl ⟨v, op, hmem, rfl⟩
    · exact Or.inr ⟨i, v, hmem, rfl⟩

/-- If `fp ∈ ℱ(U)` then `F_vert ⊆ U`. -/
theorem Fingerprint.verts_subset_of_isOn {V : Type*} [DecidableEq V] {fp : Fingerprint V}
    {U : Finset V} (h : fp.IsOn U) : fp.verts ⊆ U := by
  intro v hv
  simp only [Fingerprint.verts, mem_union, List.mem_toFinset, List.mem_map, Option.mem_toFinset,
    Option.mem_map] at hv
  rcases hv with ⟨p, hp, rfl⟩ | ⟨r, hr, rfl⟩
  · exact h.1 p hp
  · exact (h.2 r hr).2

/-- The number of distinct vertices in `(F, R)` is at most `|F| + 1`. -/
theorem Fingerprint.card_verts_le {V : Type*} [DecidableEq V] (fp : Fingerprint V) :
    fp.verts.card ≤ fp.seq.length + 1 := by
  calc
    fp.verts.card
        ≤ (fp.seq.map Prod.fst).toFinset.card + (fp.rev.map Prod.snd).toFinset.card :=
          Finset.card_union_le _ _
    _ ≤ (fp.seq.map Prod.fst).length + 1 := by
          have h1 : (fp.seq.map Prod.fst).toFinset.card ≤ (fp.seq.map Prod.fst).length :=
            List.toFinset_card_le _
          have h2 : (fp.rev.map Prod.snd).toFinset.card ≤ 1 := by
            cases fp.rev <;> simp
          omega
    _ = fp.seq.length + 1 := by simp

/-- A nonempty fingerprint sequence has at least one vertex in `F_vert`. -/
theorem Fingerprint.verts_nonempty_of_seq_ne_nil {V : Type*} [DecidableEq V] {fp : Fingerprint V}
    (h : fp.seq ≠ []) : fp.verts.Nonempty := by
  cases hseq : fp.seq with
  | nil => exact absurd hseq h
  | cons p rest =>
    refine ⟨p.1, ?_⟩
    simp [Fingerprint.verts, hseq]

/-- The denominator floor `ε / (√ℓ * ρ²) * |J|` used in `MRR_G(J, C)` (`def:MRR`,
`main.tex:493`). -/
noncomputable def stepThreshold {V : Type*} (ρ ε ℓ : ℝ) (J : Finset V) : ℝ :=
  (ε / (Real.sqrt ℓ * ρ ^ 2)) * (J.card : ℝ)

/-- Definitional formula for `stepThreshold`. -/
theorem stepThreshold_eq {V : Type*} (ρ ε ℓ : ℝ) (J : Finset V) :
    stepThreshold ρ ε ℓ J = (ε / (Real.sqrt ℓ * ρ ^ 2)) * (J.card : ℝ) := by
  rfl

/-- `stepThreshold` is strictly positive when `ε, ρ, ℓ > 0` and `J` is nonempty. -/
theorem stepThreshold_pos {V : Type*} {ρ ε ℓ : ℝ} {J : Finset V}
    (hε : 0 < ε) (hρ0 : 0 < ρ) (hℓ : 0 < ℓ) (hJ : J.Nonempty) :
    0 < stepThreshold ρ ε ℓ J := by
  rw [stepThreshold_eq]
  have hJpos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hJ.card_pos
  have hsqrt : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ
  positivity

/-- `stepThreshold` is nonnegative when `ε ≥ 0`. -/
theorem stepThreshold_nonneg {V : Type*} {ρ ε ℓ : ℝ} (hε : 0 ≤ ε) (J : Finset V) :
    0 ≤ stepThreshold ρ ε ℓ J := by
  rw [stepThreshold_eq]
  positivity

/-- The removal ratio achieved by a single candidate step `(v, op)` (`def:MRR`,
`main.tex:493`). -/
noncomputable def stepRatio {V : Type*} (G : SimpleGraph V) (ρ ε ℓ : ℝ) (J C : Finset V)
    (step : V × StepOp) : ℝ :=
  match step.2 with
  | .down =>
      (G.inducedDeg C step.1 : ℝ) / max (G.inducedDeg J step.1 : ℝ) (stepThreshold ρ ε ℓ J)
  | .up =>
      ((higherDegSet G C step.1).card : ℝ) /
        max (((by classical exact higherDegSet G C step.1 ∩ J) : Finset V).card : ℝ)
          (stepThreshold ρ ε ℓ J)

/-- Evaluation of `stepRatio` on a `down` (`↓`) step. -/
theorem stepRatio_down {V : Type*} (G : SimpleGraph V) (ρ ε ℓ : ℝ) (J C : Finset V) (v : V) :
    stepRatio G ρ ε ℓ J C (v, StepOp.down) =
      (G.inducedDeg C v : ℝ) / max (G.inducedDeg J v : ℝ) (stepThreshold ρ ε ℓ J) := by
  rfl

/-- Evaluation of `stepRatio` on an `up` (`↑`) step. -/
theorem stepRatio_up {V : Type*} [DecidableEq V] (G : SimpleGraph V) (ρ ε ℓ : ℝ) (J C : Finset V)
    (v : V) :
    stepRatio G ρ ε ℓ J C (v, StepOp.up) =
      ((higherDegSet G C v).card : ℝ) /
        max ((higherDegSet G C v ∩ J).card : ℝ) (stepThreshold ρ ε ℓ J) := by
  simp only [stepRatio]
  congr 4
  ext x
  simp only [Finset.mem_inter]

/-- The maximum removal ratio `MRR_G(J, C)` (`def:MRR`, `main.tex:491-495`). -/
noncomputable def mrr {V : Type*} (G : SimpleGraph V) (ρ ε ℓ : ℝ) (J C : Finset V) : ℝ :=
  if hJ : J.Nonempty then
    (J ×ˢ (Finset.univ : Finset StepOp)).sup'
      (Finset.Nonempty.product hJ ⟨StepOp.up, Finset.mem_univ _⟩)
      (stepRatio G ρ ε ℓ J C)
  else 0

/-- `stepRatio` for `(v, ↓)` is bounded above by `mrr`. -/
theorem stepRatio_down_le_mrr {V : Type*} (G : SimpleGraph V) (ρ ε ℓ : ℝ) (J C : Finset V)
    {v : V} (hv : v ∈ J) :
    stepRatio G ρ ε ℓ J C (v, StepOp.down) ≤ mrr G ρ ε ℓ J C := by
  have hJ : J.Nonempty := ⟨v, hv⟩
  simp only [mrr, hJ, ↓reduceDIte]
  exact Finset.le_sup' (f := stepRatio G ρ ε ℓ J C)
    (Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩)

/-- `stepRatio` for `(v, ↑)` is bounded above by `mrr`. -/
theorem stepRatio_up_le_mrr {V : Type*} (G : SimpleGraph V) (ρ ε ℓ : ℝ) (J C : Finset V)
    {v : V} (hv : v ∈ J) :
    stepRatio G ρ ε ℓ J C (v, StepOp.up) ≤ mrr G ρ ε ℓ J C := by
  have hJ : J.Nonempty := ⟨v, hv⟩
  simp only [mrr, hJ, ↓reduceDIte]
  exact Finset.le_sup' (f := stepRatio G ρ ε ℓ J C)
    (Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩)

/-- When `J` is nonempty, `mrr` is attained by some `(v, op)` with `v ∈ J`. -/
theorem exists_step_eq_mrr {V : Type*} (G : SimpleGraph V) (ρ ε ℓ : ℝ) {J : Finset V}
    (hJ : J.Nonempty) (C : Finset V) :
    ∃ step ∈ J ×ˢ (Finset.univ : Finset StepOp),
      stepRatio G ρ ε ℓ J C step = mrr G ρ ε ℓ J C := by
  simp only [mrr, hJ, ↓reduceDIte]
  obtain ⟨step, hmem, heq⟩ := Finset.exists_mem_eq_sup'
    (Finset.Nonempty.product hJ ⟨StepOp.up, Finset.mem_univ _⟩) (stepRatio G ρ ε ℓ J C)
  exact ⟨step, hmem, heq.symm⟩

/-- Applying one fingerprint operation to a container `C` (`alg:Fingerprint` lines 511, 515;
`alg:Container` lines 531–532). -/
noncomputable def applyOp {V : Type*} (G : SimpleGraph V) (C : Finset V)
    (step : V × StepOp) : Finset V := by
  classical
  exact match step.2 with
    | .down => C.filter fun u ↦ ¬ G.Adj step.1 u
    | .up => C \ higherDegSet G C step.1

/-- `applyOp` always returns a subset of `C`. -/
theorem applyOp_subset {V : Type*} (G : SimpleGraph V) (C : Finset V) (step : V × StepOp) :
    applyOp G C step ⊆ C := by
  classical
  cases h : step.2
  · simp [applyOp, h]
  · simp [applyOp, h]

/-- Number of vertices removed from `C` by `applyOp G C (v, ↓)`. -/
theorem card_applyOp_down {V : Type*} (G : SimpleGraph V) (C : Finset V) (v : V) :
    (applyOp G C (v, StepOp.down)).card = C.card - G.inducedDeg C v := by
  classical
  simpa [applyOp] using card_filter_not_adj G C v

/-- Number of vertices removed from `C` by `applyOp G C (v, ↑)`. -/
theorem card_applyOp_up {V : Type*} (G : SimpleGraph V) (C : Finset V) (v : V) :
    (applyOp G C (v, StepOp.up)).card = C.card - (higherDegSet G C v).card := by
  classical
  simpa [applyOp] using card_sdiff_higherDegSet G C v

/-- Number of vertices removed from `C ∩ J` by `applyOp G C step`: bounded by `deg_{G[J]}(v)`
for `↓` and equal to `|C_{↑v} ∩ J|` for `↑`. -/
theorem card_inter_sub_applyOp_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (J C : Finset V) (step : V × StepOp) :
    match step.2 with
    | .down => ((C ∩ J).card - (applyOp G C step ∩ J).card) ≤ G.inducedDeg J step.1
    | .up => ((C ∩ J).card - (applyOp G C step ∩ J).card) = (higherDegSet G C step.1 ∩ J).card := by
  classical
  rcases step with ⟨v, op⟩
  cases op with
  | down =>
    have hsub : applyOp G C (v, StepOp.down) ∩ J ⊆ C ∩ J :=
      Finset.inter_subset_inter_right (applyOp_subset G C _)
    have hsdiff : (C ∩ J) \ (applyOp G C (v, StepOp.down) ∩ J) ⊆ J.filter (G.Adj v) := by
      intro u hu
      simp only [mem_sdiff, mem_inter, applyOp, mem_filter] at hu ⊢
      refine ⟨hu.1.2, ?_⟩
      by_contra hna
      exact hu.2 ⟨⟨hu.1.1, hna⟩, hu.1.2⟩
    have hcard := Finset.card_le_card hsdiff
    rw [Finset.card_sdiff_of_subset hsub, ← inducedDeg_eq_card_filter] at hcard
    exact hcard
  | up =>
    have hsub : applyOp G C (v, StepOp.up) ∩ J ⊆ C ∩ J :=
      Finset.inter_subset_inter_right (applyOp_subset G C _)
    have hsdiff : (C ∩ J) \ (applyOp G C (v, StepOp.up) ∩ J) = higherDegSet G C v ∩ J := by
      ext u
      simp only [mem_sdiff, mem_inter, applyOp]
      constructor
      · rintro ⟨⟨huC, huJ⟩, h⟩
        refine ⟨?_, huJ⟩
        by_contra hnh
        exact h ⟨⟨huC, hnh⟩, huJ⟩
      · rintro ⟨huH, huJ⟩
        exact ⟨⟨higherDegSet_subset G C v huH, huJ⟩, fun ⟨⟨_, hnh⟩, _⟩ ↦ hnh huH⟩
    rw [← Finset.card_sdiff_of_subset hsub, hsdiff]

/-- Intermediate container `C_k` after applying the first `k` operations of `F` starting from
`C₀` (`alg:Container`, `main.tex:528-533`). -/
noncomputable def containerAt {V : Type*} (G : SimpleGraph V) :
    Finset V → List (V × StepOp) → ℕ → Finset V
  | C₀, _, 0 => C₀
  | C₀, [], _ + 1 => C₀
  | C₀, step :: rest, k + 1 => containerAt G (applyOp G C₀ step) rest k

@[simp]
theorem containerAt_zero {V : Type*} (G : SimpleGraph V) (C₀ : Finset V) (F : List (V × StepOp)) :
    containerAt G C₀ F 0 = C₀ := by
  cases F <;> rfl

@[simp]
theorem containerAt_nil {V : Type*} (G : SimpleGraph V) (C₀ : Finset V) (k : ℕ) :
    containerAt G C₀ [] k = C₀ := by
  cases k <;> rfl

/-- Step recurrence for `containerAt`: for `k < F.length`, `C_{k+1} = applyOp G C_k F[k]`. -/
theorem containerAt_succ {V : Type*} (G : SimpleGraph V) (C₀ : Finset V) (F : List (V × StepOp))
    {k : ℕ} (hk : k < F.length) :
    containerAt G C₀ F (k + 1) = applyOp G (containerAt G C₀ F k) F[k] := by
  induction F generalizing C₀ k with
  | nil => simp at hk
  | cons step rest ih =>
    cases k with
    | zero =>
      simp [containerAt]
    | succ k' =>
      exact ih (applyOp G C₀ step) (Nat.lt_of_succ_lt_succ hk)

/-- `containerAt` stabilizes once `k ≥ F.length`. -/
theorem containerAt_eq_of_ge {V : Type*} (G : SimpleGraph V) (C₀ : Finset V)
    (F : List (V × StepOp)) {k : ℕ} (hk : F.length ≤ k) :
    containerAt G C₀ F k = containerAt G C₀ F F.length := by
  induction F generalizing C₀ k with
  | nil => simp
  | cons step rest ih =>
    cases k with
    | zero => simp at hk
    | succ k' =>
      exact ih (applyOp G C₀ step) (Nat.le_of_succ_le_succ hk)

/-- The sequence of containers `C_k` is monotone decreasing (`k₁ ≤ k₂ → C_{k₂} ⊆ C_{k₁}`). -/
theorem containerAt_antitone {V : Type*} (G : SimpleGraph V) (C₀ : Finset V)
    (F : List (V × StepOp)) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    containerAt G C₀ F k₂ ⊆ containerAt G C₀ F k₁ := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | @step m hle ih =>
    refine Finset.Subset.trans ?_ ih
    by_cases hm : m < F.length
    · rw [containerAt_succ G C₀ F hm]
      exact applyOp_subset G _ _
    · push Not at hm
      rw [containerAt_eq_of_ge G C₀ F (by omega), containerAt_eq_of_ge G C₀ F hm]

/-- The Container Generator (`alg:Container`, `main.tex:522-541`): given `(F, R)`, runs all
operations in `F` starting from `V` to obtain `C_{|F|}`, and if `R = some (i, u)` removes
`(C_i)_{↑u}` from `C_{|F|}`. -/
noncomputable def containerGen {V : Type*} [Fintype V] (G : SimpleGraph V)
    (fp : Fingerprint V) : Finset V := by
  classical
  let Cend := containerAt G Finset.univ fp.seq fp.seq.length
  exact match fp.rev with
    | none => Cend
    | some (i, u) => Cend \ higherDegSet G (containerAt G Finset.univ fp.seq i) u

/-- Without a revision, `containerGen` outputs `C_{|F|}`. -/
theorem containerGen_none {V : Type*} [Fintype V] (G : SimpleGraph V) (F : List (V × StepOp)) :
    containerGen G ⟨F, none⟩ = containerAt G Finset.univ F F.length := by
  classical
  rfl

/-- With revision `(i, u)`, `containerGen` outputs `C_{|F|} \ (C_i)_{↑u}`. -/
theorem containerGen_some {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (F : List (V × StepOp)) (i : ℕ) (u : V) :
    containerGen G ⟨F, some (i, u)⟩ =
      containerAt G Finset.univ F F.length \ higherDegSet G (containerAt G Finset.univ F i) u := by
  ext x
  classical
  simp [containerGen]

/-- Selection of a greedy step `(v, op)` attaining `mrr G ρ ε ℓ J C` (`alg:Fingerprint`,
`main.tex:509`). -/
noncomputable def chooseBestStep {V : Type*} (G : SimpleGraph V) (ρ ε ℓ : ℝ)
    (J C : Finset V) (hJ : J.Nonempty) : V × StepOp :=
  Classical.choose (exists_step_eq_mrr G ρ ε ℓ hJ C)

/-- The chosen greedy step has vertex in `J`. -/
theorem chooseBestStep_mem_J {V : Type*} (G : SimpleGraph V) (ρ ε ℓ : ℝ)
    {J : Finset V} (hJ : J.Nonempty) (C : Finset V) :
    (chooseBestStep G ρ ε ℓ J C hJ).1 ∈ J :=
  (Finset.mem_product.mp (Classical.choose_spec (exists_step_eq_mrr G ρ ε ℓ hJ C)).1).1

/-- The chosen greedy step achieves `mrr G ρ ε ℓ J C`. -/
theorem stepRatio_chooseBestStep {V : Type*} (G : SimpleGraph V) (ρ ε ℓ : ℝ)
    {J : Finset V} (hJ : J.Nonempty) (C : Finset V) :
    stepRatio G ρ ε ℓ J C (chooseBestStep G ρ ε ℓ J C hJ) = mrr G ρ ε ℓ J C :=
  (Classical.choose_spec (exists_step_eq_mrr G ρ ε ℓ hJ C)).2

/-- Fuel-bounded greedy loop implementing Algorithm 1 (`alg:Fingerprint`, `main.tex:499-520`).
When every intermediate state with `|E(C)| > ε n² / 4` has `mrr > 0`, fuel `C.card` is always
sufficient to reach `|E(C_end)| ≤ ε n² / 4`. -/
noncomputable def fingerprintLoop {V : Type*} [Fintype V] (G : SimpleGraph V) (ρ ε ℓ : ℝ)
    (J : Finset V) (hJ : J.Nonempty) : ℕ → Finset V → List (V × StepOp)
  | 0, _ => []
  | fuel + 1, C =>
    if (inducedEdgeCount G C : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 / 4 then
      []
    else
      let step := chooseBestStep G ρ ε ℓ J C hJ
      step :: fingerprintLoop G ρ ε ℓ J hJ fuel (applyOp G C step)

/-- The Fingerprint Generator (`alg:Fingerprint`, `main.tex:499-520`): runs `fingerprintLoop`
from `C₀ = V` with fuel `|V|`. -/
noncomputable def fingerprintGen {V : Type*} [Fintype V] (G : SimpleGraph V) (ρ ε ℓ : ℝ)
    (J : Finset V) (hJ : J.Nonempty) : List (V × StepOp) :=
  fingerprintLoop G ρ ε ℓ J hJ (Fintype.card V) Finset.univ

/-- Every step emitted by `fingerprintLoop` has vertex in `J`. -/
theorem fingerprintLoop_mem_J {V : Type*} [Fintype V] (G : SimpleGraph V) (ρ ε ℓ : ℝ)
    {J : Finset V} (hJ : J.Nonempty) (fuel : ℕ) (C : Finset V) :
    ∀ p ∈ fingerprintLoop G ρ ε ℓ J hJ fuel C, p.1 ∈ J := by
  induction fuel generalizing C with
  | zero => simp [fingerprintLoop]
  | succ fuel ih =>
    intro p hp
    unfold fingerprintLoop at hp
    split_ifs at hp with hstop
    · simp at hp
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact chooseBestStep_mem_J G ρ ε ℓ hJ C
      · exact ih (applyOp G C _) p hp'

/-- Every step emitted by `fingerprintGen` has vertex in `J`. -/
theorem fingerprintGen_mem_J {V : Type*} [Fintype V] (G : SimpleGraph V) (ρ ε ℓ : ℝ)
    {J : Finset V} (hJ : J.Nonempty) :
    ∀ p ∈ fingerprintGen G ρ ε ℓ J hJ, p.1 ∈ J :=
  fingerprintLoop_mem_J G ρ ε ℓ hJ (Fintype.card V) Finset.univ

/-- At every step `k` of `fingerprintLoop`, the intermediate container `C_k` has strictly more
than `ε n² / 4` edges and the `k`-th entry equals `chooseBestStep G ρ ε ℓ J C_k hJ`. -/
theorem fingerprintLoop_step_spec {V : Type*} [Fintype V] (G : SimpleGraph V) (ρ ε ℓ : ℝ)
    {J : Finset V} (hJ : J.Nonempty) (fuel : ℕ) (C₀ : Finset V) :
    ∀ (k : ℕ) (hk : k < (fingerprintLoop G ρ ε ℓ J hJ fuel C₀).length),
      ε * (Fintype.card V : ℝ) ^ 2 / 4 <
          (inducedEdgeCount G (containerAt G C₀ (fingerprintLoop G ρ ε ℓ J hJ fuel C₀) k) : ℝ) ∧
        (fingerprintLoop G ρ ε ℓ J hJ fuel C₀)[k] =
          chooseBestStep G ρ ε ℓ J
            (containerAt G C₀ (fingerprintLoop G ρ ε ℓ J hJ fuel C₀) k) hJ := by
  induction fuel generalizing C₀ with
  | zero =>
    intro k hk
    simp [fingerprintLoop] at hk
  | succ fuel ih =>
    intro k hk
    have hunf :
        fingerprintLoop G ρ ε ℓ J hJ (fuel + 1) C₀ =
          if (inducedEdgeCount G C₀ : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 / 4 then []
          else
            chooseBestStep G ρ ε ℓ J C₀ hJ ::
              fingerprintLoop G ρ ε ℓ J hJ fuel
                (applyOp G C₀ (chooseBestStep G ρ ε ℓ J C₀ hJ)) := rfl
    by_cases hstop : (inducedEdgeCount G C₀ : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 / 4
    · rw [hunf] at hk
      simp only [hstop, ↓reduceIte, List.length_nil, Nat.not_lt_zero] at hk
    · have hgt : ε * (Fintype.card V : ℝ) ^ 2 / 4 < (inducedEdgeCount G C₀ : ℝ) :=
        lt_of_not_ge hstop
      have heq : fingerprintLoop G ρ ε ℓ J hJ (fuel + 1) C₀ =
          chooseBestStep G ρ ε ℓ J C₀ hJ ::
            fingerprintLoop G ρ ε ℓ J hJ fuel
              (applyOp G C₀ (chooseBestStep G ρ ε ℓ J C₀ hJ)) := by
        rw [hunf]
        simp only [hstop, ↓reduceIte]
      cases k with
      | zero =>
        refine ⟨by simpa only [containerAt_zero] using hgt, ?_⟩
        simp only [heq, List.getElem_cons_zero, containerAt_zero]
      | succ k' =>
        have hk' : k' < (fingerprintLoop G ρ ε ℓ J hJ fuel
            (applyOp G C₀ (chooseBestStep G ρ ε ℓ J C₀ hJ))).length := by
          rw [heq, List.length_cons] at hk
          omega
        have hrec := ih (applyOp G C₀ (chooseBestStep G ρ ε ℓ J C₀ hJ)) k' hk'
        simpa only [heq, containerAt, List.getElem_cons_succ] using hrec

/-- Termination invariant: if every subset `C` with `|E(C)| > ε n² / 4` strictly shrinks under
`applyOp G C (chooseBestStep G ρ ε ℓ J C hJ)`, then `fingerprintLoop` with `fuel ≥ C₀.card`
terminates at a container with at most `ε n² / 4` edges. -/
theorem fingerprintLoop_final_edgeCount_le {V : Type*} [Fintype V] (G : SimpleGraph V) (ρ ε ℓ : ℝ)
    {J : Finset V} (hJ : J.Nonempty)
    (hshrink : ∀ C : Finset V, ε * (Fintype.card V : ℝ) ^ 2 / 4 < (inducedEdgeCount G C : ℝ) →
      (applyOp G C (chooseBestStep G ρ ε ℓ J C hJ)).card < C.card)
    (fuel : ℕ) (C₀ : Finset V) (hfuel : C₀.card ≤ fuel) :
    (inducedEdgeCount G
      (containerAt G C₀ (fingerprintLoop G ρ ε ℓ J hJ fuel C₀)
        (fingerprintLoop G ρ ε ℓ J hJ fuel C₀).length) : ℝ) ≤
      ε * (Fintype.card V : ℝ) ^ 2 / 4 := by
  induction fuel generalizing C₀ with
  | zero =>
    have hC0 : C₀ = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hfuel)
    subst hC0
    have hge : ¬ (ε * (Fintype.card V : ℝ) ^ 2 / 4 < (inducedEdgeCount G ∅ : ℝ)) := by
      intro hlt
      have := hshrink ∅ hlt
      simp at this
    simpa [fingerprintLoop] using le_of_not_gt hge
  | succ fuel ih =>
    by_cases hstop : (inducedEdgeCount G C₀ : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 / 4
    · have heq : fingerprintLoop G ρ ε ℓ J hJ (fuel + 1) C₀ = [] := by
        simp [fingerprintLoop, hstop]
      simpa [heq] using hstop
    · have hgt : ε * (Fintype.card V : ℝ) ^ 2 / 4 < (inducedEdgeCount G C₀ : ℝ) :=
        lt_of_not_ge hstop
      have hlt := hshrink C₀ hgt
      have heq : fingerprintLoop G ρ ε ℓ J hJ (fuel + 1) C₀ =
          chooseBestStep G ρ ε ℓ J C₀ hJ ::
            fingerprintLoop G ρ ε ℓ J hJ fuel
              (applyOp G C₀ (chooseBestStep G ρ ε ℓ J C₀ hJ)) := by
        simp [fingerprintLoop, hstop]
      rw [heq, List.length_cons, containerAt]
      exact ih (applyOp G C₀ (chooseBestStep G ρ ε ℓ J C₀ hJ)) (by omega)

/-- Step specification for `fingerprintGen`: at every step `k < |F|`, `|E(C_k)| > ε n² / 4` and
`F[k] = chooseBestStep G ρ ε ℓ J C_k hJ`. -/
theorem fingerprintGen_step_spec {V : Type*} [Fintype V] (G : SimpleGraph V) (ρ ε ℓ : ℝ)
    {J : Finset V} (hJ : J.Nonempty) :
    ∀ (k : ℕ) (hk : k < (fingerprintGen G ρ ε ℓ J hJ).length),
      ε * (Fintype.card V : ℝ) ^ 2 / 4 <
          (inducedEdgeCount G (containerAt G Finset.univ (fingerprintGen G ρ ε ℓ J hJ) k) : ℝ) ∧
        (fingerprintGen G ρ ε ℓ J hJ)[k] =
          chooseBestStep G ρ ε ℓ J
            (containerAt G Finset.univ (fingerprintGen G ρ ε ℓ J hJ) k) hJ :=
  fingerprintLoop_step_spec G ρ ε ℓ hJ (Fintype.card V) Finset.univ

/-- Termination invariant for `fingerprintGen`: if every `C` with `|E(C)| > ε n² / 4` strictly
shrinks under `chooseBestStep`, then the final container has at most `ε n² / 4` edges. -/
theorem fingerprintGen_final_edgeCount_le_of_shrink {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ρ ε ℓ : ℝ) {J : Finset V} (hJ : J.Nonempty)
    (hshrink : ∀ C : Finset V, ε * (Fintype.card V : ℝ) ^ 2 / 4 < (inducedEdgeCount G C : ℝ) →
      (applyOp G C (chooseBestStep G ρ ε ℓ J C hJ)).card < C.card) :
    (inducedEdgeCount G
      (containerAt G Finset.univ (fingerprintGen G ρ ε ℓ J hJ)
        (fingerprintGen G ρ ε ℓ J hJ).length) : ℝ) ≤
      ε * (Fintype.card V : ℝ) ^ 2 / 4 :=
  fingerprintLoop_final_edgeCount_le G ρ ε ℓ hJ hshrink (Fintype.card V) Finset.univ (by simp)

end Fingerprints

end Papers.arxiv_2503_21441
