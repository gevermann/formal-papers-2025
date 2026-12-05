module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Gregory Gutin, Fankang He,
   Anders Yeo, "Note on Long Directed Cycles in Eulerian Digraphs", arXiv:2510.26426,
   https://arxiv.org/abs/2510.26426. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.EulerianCycle
public import PaperLib.Combinatorics.Digraph.OutBranching
public import Mathlib.Analysis.Real.Sqrt

/-!
# Final Out-Branching Levels, Cut Identities, and Forward-Arc Bounds

This module formalizes the Section 2 final out-branching, level-cut, and forward-arc counting
infrastructure of Jiangdong Ai, Gregory Gutin, Fankang He, and Anders Yeo,
*Note on Long Directed Cycles in Eulerian Digraphs*, `arXiv:2510.26426`
(`main.tex`), in Lean with standard axioms:

1. **Out-branching levels and level prefixes (`L_i`, `L_{\le i}`)**:
   set and finite-set level fibers `Papers.arxiv_2510_26426.levelSet`,
   `Papers.arxiv_2510_26426.levelSetFinset`, and cumulative level prefixes
   `Papers.arxiv_2510_26426.levelPrefixFinset`, together with pairwise disjointness and the vertex
   partition identity `Papers.arxiv_2510_26426.sum_card_levelSetFinset` across
   `Finset.range (Fintype.card V)`.
2. **Forward arcs and back arcs (`forwardArcCount`, `backArcCount`)**:
   counts of level-increasing arcs and ancestor-returning arcs, together with the exact arc
   partition `Papers.arxiv_2510_26426.arcCount_eq_forwardArcCount_add_backArcCount` on final
   out-branchings.
3. **Final out-branching back-arc and Eulerian cut lemmas**:
   `Papers.arxiv_2510_26426.lemma_back_arc` (`\label{Lem:back_arc}`, showing that arcs from
   upper to lower levels are back arcs and each level is an independent set) and
   `Papers.arxiv_2510_26426.lemma_euler_cut` (`\label{Lem:Euler_cut}`, showing cut balance
   `d^+(W) = d^-(W)` via the degree-cut identities
   `Papers.arxiv_2510_26426.sum_outDegree_eq_outCutArcCount_add_internal` and
   `Papers.arxiv_2510_26426.sum_inDegree_eq_inCutArcCount_add_internal`).
4. **Cut-to-forward-arc window engine and quadratic square-root bound**:
   the prefix out-cut upper bound `Papers.arxiv_2510_26426.forwardArcCount_le_sum_outCutArcCount`,
   the ancestor uniqueness window bound
   `Papers.arxiv_2510_26426.inCutArcCount_levelPrefix_le_of_window`, the Claim 1 triangular
   summation bound `Papers.arxiv_2510_26426.forwardArcCount_le_card_mul_tri_of_cut_bound`, and
   the completing-the-square extraction
   `Papers.arxiv_2510_26426.real_sqrt_two_mul_sub_three_halves_le`.
5. **Concrete witness on `Fin 3`**:
   `Papers.arxiv_2510_26426.cycleFinThree_finalOutBranching_witness` verifying all hypotheses and
   exact forward/back arc counts on the directed `3`-cycle `Digraph.cycleFinThree` with final
   out-branching `Digraph.orientedPath 3`.

## Main declarations

- `Papers.arxiv_2510_26426.levelSet`, `Papers.arxiv_2510_26426.levelSetFinset`,
  `Papers.arxiv_2510_26426.pairwise_disjoint_levelSetFinset`,
  `Papers.arxiv_2510_26426.biUnion_levelSetFinset`,
  `Papers.arxiv_2510_26426.sum_card_levelSetFinset`
- `Papers.arxiv_2510_26426.levelPrefixFinset`,
  `Papers.arxiv_2510_26426.levelPrefixFinset_mono`,
  `Papers.arxiv_2510_26426.biUnion_Iic_levelSetFinset`
- `Papers.arxiv_2510_26426.forwardArcCount`, `Papers.arxiv_2510_26426.backArcCount`,
  `Papers.arxiv_2510_26426.backArcCount_eq_ncard`,
  `Papers.arxiv_2510_26426.backArcCount_eq_sum`,
  `Papers.arxiv_2510_26426.arcCount_eq_forwardArcCount_add_backArcCount`
- `Papers.arxiv_2510_26426.isFinalOutBranchingAt_upper_to_lower_isBackArc`,
  `Papers.arxiv_2510_26426.isFinalOutBranchingAt_levelSet_independent`,
  `Papers.arxiv_2510_26426.lemma_back_arc`
- `Papers.arxiv_2510_26426.sum_outDegree_eq_outCutArcCount_add_internal`,
  `Papers.arxiv_2510_26426.sum_inDegree_eq_inCutArcCount_add_internal`,
  `Papers.arxiv_2510_26426.lemma_euler_cut`
- `Papers.arxiv_2510_26426.forwardArcCount_le_sum_outCutArcCount`,
  `Papers.arxiv_2510_26426.inCutArcCount_levelPrefix_le_of_window`,
  `Papers.arxiv_2510_26426.forwardArcCount_le_card_mul_tri_of_cut_bound`,
  `Papers.arxiv_2510_26426.real_sqrt_two_mul_sub_three_halves_le`
- `Papers.arxiv_2510_26426.cycleFinThree_finalOutBranching_witness`,
  `Papers.arxiv_2510_26426.literal_backArc_impossible`,
  `Papers.arxiv_2510_26426.literal_lemma_back_arc_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2510.26426`, Section 2):
  - Lines 237–250, 274, 279 (levels $L_i$, cumulative prefixes $L_{\le i}$, forward arcs, and back
    arcs): `Papers.arxiv_2510_26426.levelSet`, `Papers.arxiv_2510_26426.levelSetFinset`,
    `Papers.arxiv_2510_26426.levelPrefixFinset`, `Papers.arxiv_2510_26426.forwardArcCount`,
    `Papers.arxiv_2510_26426.backArcCount`,
    `Papers.arxiv_2510_26426.arcCount_eq_forwardArcCount_add_backArcCount`.
  - `\label{Lem:back_arc}` (lines 251–253): `Papers.arxiv_2510_26426.lemma_back_arc`,
    `Papers.arxiv_2510_26426.isFinalOutBranchingAt_upper_to_lower_isBackArc`,
    `Papers.arxiv_2510_26426.isFinalOutBranchingAt_levelSet_independent`.
  - `\label{Lem:Euler_cut}` (lines 256–269): `Papers.arxiv_2510_26426.lemma_euler_cut`,
    `Papers.arxiv_2510_26426.sum_outDegree_eq_outCutArcCount_add_internal`,
    `Papers.arxiv_2510_26426.sum_inDegree_eq_inCutArcCount_add_internal`.
  - Proof of `\label{Thm:main}`, Claim 1 and concluding quadratic estimate (lines 275–295):
    `Papers.arxiv_2510_26426.forwardArcCount_le_sum_outCutArcCount`,
    `Papers.arxiv_2510_26426.inCutArcCount_levelPrefix_le_of_window`,
    `Papers.arxiv_2510_26426.forwardArcCount_le_card_mul_tri_of_cut_bound`,
    `Papers.arxiv_2510_26426.real_sqrt_two_mul_sub_three_halves_le`.

## Formalization Notes

- `main.tex:250–253` (`arXiv:2510.26426`, Sec. 2): reverses the path direction in the recall of
  *back arc* ("path in `F` from `u` to `v`" instead of `v` to `u` as in `main.tex:225`), rendering
  literal `Lem:back_arc` false (`literal_backArc_impossible` and
  `literal_lemma_back_arc_counterexample`). Repaired via `Digraph.IsBackArc` (`TransGen F.Adj v u`)
  in `lemma_back_arc`; see `README.md#formalization-notes`.
-/

public section

namespace Digraph

/-- Compatibility alias for `PaperLib.Digraph.IsEulerian`. -/
abbrev IsEulerian {V : Type*} [Fintype V] (D : Digraph V) : Prop :=
  PaperLib.Digraph.IsEulerian D

/-- Compatibility alias for `PaperLib.Digraph.avgOutDegree`. -/
noncomputable abbrev avgOutDegree {V : Type*} [Fintype V] (D : Digraph V) : ℝ :=
  PaperLib.Digraph.avgOutDegree D

end Digraph

namespace Papers.arxiv_2510_26426

open Finset Function Relation Digraph PaperLib.Digraph

section LevelSets
variable {V : Type*}

/-- The `i`-th level set $L_i = \{v \in V \mid \mathrm{dist}_F(r, v) = i\}$ of a digraph `F` from
root `r`. -/
def levelSet (F : Digraph V) (r : V) (i : ℕ) : Set V :=
  {v | F.outBranchingLevel r v = i}

/-- Definitional unfolding of `levelSet`. -/
lemma levelSet_def (F : Digraph V) (r : V) (i : ℕ) :
    levelSet F r i = {v | F.outBranchingLevel r v = i} := by rfl

/-- Membership characterization for `levelSet`. -/
@[simp, grind =] theorem mem_levelSet_iff {F : Digraph V} {r : V} {i : ℕ} {v : V} :
    v ∈ levelSet F r i ↔ F.outBranchingLevel r v = i := .rfl

/-- The root `r` always belongs to level `0`. -/
theorem root_mem_levelSet_zero (F : Digraph V) (r : V) : r ∈ levelSet F r 0 :=
  outBranchingLevel_self F r

/-- Distinct level sets of `F` from `r` are pairwise disjoint. -/
theorem pairwiseDisjoint_levelSet (F : Digraph V) (r : V) :
    (Set.univ : Set ℕ).PairwiseDisjoint (levelSet F r) :=
  fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hu hv ↦
    hne ((mem_levelSet_iff.mp hu).symm.trans (mem_levelSet_iff.mp hv))

end LevelSets

section FiniteLevelSets
variable {V : Type*} [Fintype V]

/-- Finite-set form of the `i`-th level $L_i$ of `F` from root `r`. -/
noncomputable def levelSetFinset (F : Digraph V) (r : V) (i : ℕ) : Finset V :=
  @Finset.filter V (fun v ↦ F.outBranchingLevel r v = i) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `levelSetFinset`. -/
lemma levelSetFinset_def (F : Digraph V) (r : V) (i : ℕ) :
    levelSetFinset F r i =
      @Finset.filter V (fun v ↦ F.outBranchingLevel r v = i) (Classical.decPred _) Finset.univ := by
  rfl

/-- Membership characterization for `levelSetFinset`. -/
@[simp, grind =] theorem mem_levelSetFinset_iff {F : Digraph V} {r : V} {i : ℕ} {v : V} :
    v ∈ levelSetFinset F r i ↔ F.outBranchingLevel r v = i := by
  simp [levelSetFinset_def]

/-- Coercing `levelSetFinset F r i` to `Set V` recovers `levelSet F r i`. -/
@[simp, norm_cast] theorem coe_levelSetFinset (F : Digraph V) (r : V) (i : ℕ) :
    (levelSetFinset F r i : Set V) = levelSet F r i := by
  ext v
  simp

/-- Finite level sets at distinct indices are pairwise disjoint. -/
theorem pairwise_disjoint_levelSetFinset (F : Digraph V) (r : V) :
    Pairwise (fun i j : ℕ ↦ Disjoint (levelSetFinset F r i) (levelSetFinset F r j)) :=
  fun _ _ hne ↦ Finset.disjoint_left.mpr fun _ hu hv ↦
    hne ((mem_levelSetFinset_iff.mp hu).symm.trans (mem_levelSetFinset_iff.mp hv))

/-- In a finite out-branching rooted at `r`, every level `i ≥ Fintype.card V` is empty. -/
theorem levelSetFinset_eq_empty_of_card_le {D F : Digraph V} {r : V}
    (h : D.IsOutBranchingAt F r) {i : ℕ} (hi : Fintype.card V ≤ i) :
    levelSetFinset F r i = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_
  have hlt : F.outBranchingLevel r v < Fintype.card V := h.outBranchingLevel_lt_card
  have heq : F.outBranchingLevel r v = i := mem_levelSetFinset_iff.mp hv
  omega

/-- In a finite out-branching rooted at `r`, the union of `levelSetFinset F r i` over
`i ∈ Finset.range (Fintype.card V)` equals `Finset.univ`. -/
theorem biUnion_levelSetFinset [DecidableEq V] {D F : Digraph V} {r : V}
    (h : D.IsOutBranchingAt F r) :
    (Finset.range (Fintype.card V)).biUnion (levelSetFinset F r) = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_levelSetFinset_iff, Finset.mem_univ,
    iff_true]
  exact ⟨F.outBranchingLevel r v, h.outBranchingLevel_lt_card, rfl⟩

/-- In a finite out-branching rooted at `r`, the cardinalities of `levelSetFinset F r i` for
`i < Fintype.card V` sum to `Fintype.card V`. -/
theorem sum_card_levelSetFinset {D F : Digraph V} {r : V}
    (h : D.IsOutBranchingAt F r) :
    ∑ i ∈ Finset.range (Fintype.card V), (levelSetFinset F r i).card = Fintype.card V := by
  classical
  calc
    ∑ i ∈ Finset.range (Fintype.card V), (levelSetFinset F r i).card
        = #((Finset.range (Fintype.card V)).biUnion (levelSetFinset F r)) :=
      (Finset.card_biUnion fun _ _ _ _ hne ↦ pairwise_disjoint_levelSetFinset F r hne).symm
    _ = #(Finset.univ : Finset V) := congrArg Finset.card (biUnion_levelSetFinset h)
    _ = Fintype.card V := Finset.card_univ

/-- The cumulative level prefix $L_{\le i} = \{v \in V \mid \mathrm{dist}_F(r, v) \le i\}$ of `F`
from root `r`. -/
noncomputable def levelPrefixFinset (F : Digraph V) (r : V) (i : ℕ) : Finset V :=
  @Finset.filter V (fun v ↦ F.outBranchingLevel r v ≤ i) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `levelPrefixFinset`. -/
lemma levelPrefixFinset_def (F : Digraph V) (r : V) (i : ℕ) :
    levelPrefixFinset F r i =
      @Finset.filter V (fun v ↦ F.outBranchingLevel r v ≤ i) (Classical.decPred _) Finset.univ := by
  rfl

/-- Membership characterization for `levelPrefixFinset`. -/
@[simp, grind =] theorem mem_levelPrefixFinset_iff {F : Digraph V} {r : V} {i : ℕ} {v : V} :
    v ∈ levelPrefixFinset F r i ↔ F.outBranchingLevel r v ≤ i := by
  simp [levelPrefixFinset_def]

/-- Cumulative level prefixes `levelPrefixFinset F r` are monotone in the threshold `i`. -/
@[gcongr, mono] theorem levelPrefixFinset_mono (F : Digraph V) (r : V) :
    Monotone (levelPrefixFinset F r) :=
  fun _ _ hij _ hv ↦ mem_levelPrefixFinset_iff.mpr ((mem_levelPrefixFinset_iff.mp hv).trans hij)

/-- The cumulative prefix `levelPrefixFinset F r i` is the union of `levelSetFinset F r j` over
`0 ≤ j ≤ i` (`Finset.Iic i`). -/
theorem biUnion_Iic_levelSetFinset [DecidableEq V] (F : Digraph V) (r : V) (i : ℕ) :
    (Finset.Iic i).biUnion (levelSetFinset F r) = levelPrefixFinset F r i := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_Iic, mem_levelSetFinset_iff, mem_levelPrefixFinset_iff]
  exact ⟨fun ⟨_, hj, hv⟩ ↦ hv.trans_le hj, fun hv ↦ ⟨F.outBranchingLevel r v, hv, rfl⟩⟩

/-- In a finite out-branching rooted at `r`, `levelPrefixFinset F r i = Finset.univ` whenever
`Fintype.card V ≤ i + 1`. -/
theorem levelPrefixFinset_eq_univ_of_card_le {D F : Digraph V} {r : V}
    (h : D.IsOutBranchingAt F r) {i : ℕ} (hi : Fintype.card V ≤ i + 1) :
    levelPrefixFinset F r i = Finset.univ := by
  ext v
  simp only [mem_levelPrefixFinset_iff, Finset.mem_univ, iff_true]
  have hlt : F.outBranchingLevel r v < Fintype.card V := h.outBranchingLevel_lt_card
  omega

end FiniteLevelSets

section ForwardAndBackArcs
variable {V : Type*} [Fintype V]

/-- The number of forward arcs of `D` with respect to `(F, r)`, i.e., arcs `(u, v)` of `D` from a
strictly lower level to a strictly upper level (`F.outBranchingLevel r u <
F.outBranchingLevel r v`). -/
noncomputable def forwardArcCount (D F : Digraph V) (r : V) : ℕ :=
  (@Finset.filter (V × V)
    (fun p ↦ D.Adj p.1 p.2 ∧ F.outBranchingLevel r p.1 < F.outBranchingLevel r p.2)
    (Classical.decPred _) Finset.univ).card

/-- Definitional `Set.ncard` characterization of `forwardArcCount`. -/
lemma forwardArcCount_def (D F : Digraph V) (r : V) :
    forwardArcCount D F r =
      {p : V × V |
        D.Adj p.1 p.2 ∧ F.outBranchingLevel r p.1 < F.outBranchingLevel r p.2}.ncard := by
  rw [forwardArcCount, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp

/-- On decidable adjacency in `D`, `forwardArcCount D F r` equals the cardinality of the filtered
product finset `{p : V × V | D.Adj p.1 p.2 ∧ F.outBranchingLevel r p.1 <
F.outBranchingLevel r p.2}`. -/
theorem forwardArcCount_eq_card_filter (D F : Digraph V) (r : V) [DecidableRel D.Adj] :
    forwardArcCount D F r =
      #{p : V × V | D.Adj p.1 p.2 ∧ F.outBranchingLevel r p.1 < F.outBranchingLevel r p.2} := by
  rw [forwardArcCount]
  congr

/-- The empty digraph `⊥` has zero forward arcs. -/
@[simp] theorem forwardArcCount_bot (F : Digraph V) (r : V) :
    forwardArcCount (⊥ : Digraph V) F r = 0 := by
  simp [forwardArcCount_def]

/-- `forwardArcCount D F r` never exceeds `D.arcCount`. -/
theorem forwardArcCount_le_arcCount (D F : Digraph V) (r : V) :
    forwardArcCount D F r ≤ D.arcCount := by
  rw [forwardArcCount_def, arcCount_def]
  exact Set.ncard_le_ncard (fun _ hp ↦ hp.1) (Set.toFinite _)

/-- The number of back arcs of `D` with respect to `(F, r)`, i.e., arcs `(u, v)` of `D` directed
from a strictly upper level to a proper `F`-ancestor at a strictly lower level. -/
noncomputable def backArcCount (D F : Digraph V) (r : V) : ℕ :=
  (@Finset.filter (V × V)
    (fun p ↦ D.Adj p.1 p.2 ∧ F.IsBackArc p.1 p.2 ∧
      F.outBranchingLevel r p.2 < F.outBranchingLevel r p.1)
    (Classical.decPred _) Finset.univ).card

/-- Definitional `Set.ncard` characterization of `backArcCount`. -/
lemma backArcCount_def (D F : Digraph V) (r : V) :
    backArcCount D F r =
      {p : V × V |
        D.Adj p.1 p.2 ∧ F.IsBackArc p.1 p.2 ∧
          F.outBranchingLevel r p.2 < F.outBranchingLevel r p.1}.ncard := by
  rw [backArcCount, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp

/-- On decidable `D.Adj` and `F.IsBackArc`, `backArcCount D F r` equals the cardinality of the
corresponding filtered product finset. -/
theorem backArcCount_eq_card_filter (D F : Digraph V) (r : V) [DecidableRel D.Adj]
    [DecidableRel F.IsBackArc] :
    backArcCount D F r =
      #{p : V × V |
        D.Adj p.1 p.2 ∧ F.IsBackArc p.1 p.2 ∧
          F.outBranchingLevel r p.2 < F.outBranchingLevel r p.1} := by
  rw [backArcCount]
  congr

/-- The empty digraph `⊥` has zero back arcs. -/
@[simp] theorem backArcCount_bot_left (F : Digraph V) (r : V) :
    backArcCount (⊥ : Digraph V) F r = 0 := by
  simp [backArcCount_def]

/-- `backArcCount D F r` never exceeds `D.arcCount`. -/
theorem backArcCount_le_arcCount (D F : Digraph V) (r : V) :
    backArcCount D F r ≤ D.arcCount := by
  rw [backArcCount_def, arcCount_def]
  exact Set.ncard_le_ncard (fun _ hp ↦ hp.1) (Set.toFinite _)

/-- When `F` is an out-branching of `D` rooted at `r`, every `F`-back-arc automatically drops the
level from `r`, so `backArcCount D F r` equals `{p : V × V | D.Adj p.1 p.2 ∧
F.IsBackArc p.1 p.2}.ncard`. -/
theorem backArcCount_eq_ncard {D F : Digraph V} {r : V}
    (h : D.IsOutBranchingAt F r) :
    backArcCount D F r = {p : V × V | D.Adj p.1 p.2 ∧ F.IsBackArc p.1 p.2}.ncard := by
  rw [backArcCount_def]
  congr 1
  ext p
  exact ⟨fun hp ↦ ⟨hp.1, hp.2.1⟩, fun hp ↦
    ⟨hp.1, hp.2, (h.isBackArc_iff_reflTransGen_and_level_lt.mp hp.2).2⟩⟩

/-- Filtered-finset form of `backArcCount` for an out-branching `F` rooted at `r`. -/
theorem backArcCount_eq_card_filter_of_isOutBranchingAt {D F : Digraph V} {r : V}
    (h : D.IsOutBranchingAt F r) [DecidableRel D.Adj] [DecidableRel F.IsBackArc] :
    backArcCount D F r = #{p : V × V | D.Adj p.1 p.2 ∧ F.IsBackArc p.1 p.2} := by
  rw [backArcCount_eq_ncard h, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp

/-- Fiberwise vertex-sum decomposition of `backArcCount D F r` over tail vertices `u : V` when `F`
is an out-branching rooted at `r`. -/
theorem backArcCount_eq_sum {D F : Digraph V} {r : V}
    (h : D.IsOutBranchingAt F r) :
    backArcCount D F r = ∑ u : V, {v : V | D.Adj u v ∧ F.IsBackArc u v}.ncard := by
  classical
  rw [backArcCount_eq_card_filter_of_isOutBranchingAt h]
  have hfib : ∀ u : V,
      {v : V | D.Adj u v ∧ F.IsBackArc u v}.ncard = #{v : V | D.Adj u v ∧ F.IsBackArc u v} := by
    intro u
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp
  simp_rw [hfib, ← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩)
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hp ⊢
      exact hp)
    (fun _ _ _ _ heq ↦ Prod.ext (congrArg Sigma.fst heq) (eq_of_heq ( Sigma.ext_iff.mp heq ).2))
    (fun q hq ↦ ⟨(q.1, q.2), by
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq ⊢
      exact hq, rfl⟩)

/-- Forward arcs and back arcs are always disjoint subsets of `D.arcSet`, so their counts sum to at
most `D.arcCount`. -/
theorem forwardArcCount_add_backArcCount_le_arcCount (D F : Digraph V) (r : V) :
    forwardArcCount D F r + backArcCount D F r ≤ D.arcCount := by
  let S₁ : Set (V × V) :=
    {p : V × V | D.Adj p.1 p.2 ∧ F.outBranchingLevel r p.1 < F.outBranchingLevel r p.2}
  let S₂ : Set (V × V) :=
    {p : V × V |
      D.Adj p.1 p.2 ∧ F.IsBackArc p.1 p.2 ∧
        F.outBranchingLevel r p.2 < F.outBranchingLevel r p.1}
  have hdisj : Disjoint S₁ S₂ :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ Nat.lt_asymm h₁.2 h₂.2.2
  rw [forwardArcCount_def, backArcCount_def, arcCount_def,
    ← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  exact Set.ncard_le_ncard (fun _ hp ↦ hp.elim (fun h ↦ h.1) (fun h ↦ h.1)) (Set.toFinite _)

/-- In a final out-branching `F` of `D` rooted at `r`, every arc of `D` is either a forward arc or
a back arc, partitioning `D.arcCount` into `forwardArcCount D F r + backArcCount D F r`. -/
theorem arcCount_eq_forwardArcCount_add_backArcCount {D F : Digraph V} {r : V}
    (h : D.IsFinalOutBranchingAt F r) :
    D.arcCount = forwardArcCount D F r + backArcCount D F r := by
  let S₁ : Set (V × V) :=
    {p : V × V | D.Adj p.1 p.2 ∧ F.outBranchingLevel r p.1 < F.outBranchingLevel r p.2}
  let S₂ : Set (V × V) :=
    {p : V × V |
      D.Adj p.1 p.2 ∧ F.IsBackArc p.1 p.2 ∧
        F.outBranchingLevel r p.2 < F.outBranchingLevel r p.1}
  have hdisj : Disjoint S₁ S₂ :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ Nat.lt_asymm h₁.2 h₂.2.2
  have hunion : D.arcSet = S₁ ∪ S₂ := by
    ext p
    simp only [mem_arcSet_iff, Set.mem_union, S₁, S₂]
    refine ⟨fun hadj ↦ ?_, fun hp ↦ hp.elim (fun h₁ ↦ h₁.1) (fun h₂ ↦ h₂.1)⟩
    rcases h.isBackArc_or_level_lt hadj with hback | hlt
    · exact .inr ⟨hadj, hback, (h.isBackArc_iff_level_lt_of_adj hadj).mp hback⟩
    · exact .inl ⟨hadj, hlt⟩
  rw [arcCount_def, hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    forwardArcCount_def, backArcCount_def]

end ForwardAndBackArcs

section BackArcAndEulerCutLemmas

/-- In a final out-branching `F` rooted at `r`, every arc `(u, v)` of `D` directed from a strictly
upper level to a strictly lower level is a back arc of `F`. -/
theorem isFinalOutBranchingAt_upper_to_lower_isBackArc {V : Type*} {D F : Digraph V} {r u v : V}
    (h : D.IsFinalOutBranchingAt F r) (huv : D.Adj u v)
    (hlt : F.outBranchingLevel r v < F.outBranchingLevel r u) :
    F.IsBackArc u v :=
  h.isBackArc_of_adj_of_level_le huv hlt.le

/-- In a final out-branching `F` rooted at `r`, each level `levelSet F r i` is an independent set
in `D` (no two distinct vertices in `levelSet F r i` are joined by an arc of `D`). -/
theorem isFinalOutBranchingAt_levelSet_independent {V : Type*} {D F : Digraph V} {r : V}
    (h : D.IsFinalOutBranchingAt F r) (i : ℕ) :
    Set.Pairwise (levelSet F r i) (fun u v ↦ ¬ D.Adj u v) :=
  fun _ hu _ hv _ ↦
    h.not_adj_of_level_eq ((mem_levelSet_iff.mp hu).trans (mem_levelSet_iff.mp hv).symm)

/-- **Back-arc and level-independence property of final out-branchings**: if `F` is a final
out-branching of `D` rooted at `r`, then every arc directed from an upper level to a lower level is
a back arc of `F`, and every level `levelSet F r i` is an independent set in `D`. -/
theorem lemma_back_arc {V : Type*} {D F : Digraph V} {r : V} (h : D.IsFinalOutBranchingAt F r) :
    (∀ ⦃u v : V⦄, D.Adj u v → F.outBranchingLevel r v < F.outBranchingLevel r u →
      F.IsBackArc u v) ∧
      ∀ i : ℕ, Set.Pairwise (levelSet F r i) (fun u v ↦ ¬ D.Adj u v) :=
  ⟨fun _ _ huv hlt ↦ isFinalOutBranchingAt_upper_to_lower_isBackArc h huv hlt,
    isFinalOutBranchingAt_levelSet_independent h⟩

/-- On a finite digraph `D`, summing `D.outDegree v` over `v ∈ W` splits into the outgoing cut arcs
`D.outCutArcCount W` plus the internal arcs `{p : V × V | p.1 ∈ W ∧ p.2 ∈ W ∧ D.Adj p.1 p.2}` of
`D[W]`. -/
theorem sum_outDegree_eq_outCutArcCount_add_internal {V : Type*} [Fintype V] (D : Digraph V)
    (W : Finset V) :
    ∑ v ∈ W, D.outDegree v =
      D.outCutArcCount W + {p : V × V | p.1 ∈ W ∧ p.2 ∈ W ∧ D.Adj p.1 p.2}.ncard := by
  classical
  simp_rw [outDegree_eq_card_filter, outCutArcCount_eq_card_filter]
  have hint : {p : V × V | p.1 ∈ W ∧ p.2 ∈ W ∧ D.Adj p.1 p.2}.ncard =
      #{p : V × V | p.1 ∈ W ∧ p.2 ∈ W ∧ D.Adj p.1 p.2} := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp
  rw [hint]
  have htot : ∑ v ∈ W, #{y : V | D.Adj v y} = #{p : V × V | p.1 ∈ W ∧ D.Adj p.1 p.2} := by
    rw [← Finset.card_sigma]
    exact Finset.card_bij (fun q _ ↦ (q.1, q.2))
      (fun q hq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact hq)
      (fun _ _ _ _ heq ↦
        Sigma.ext (congrArg Prod.fst heq) (heq_of_eq (congrArg Prod.snd heq)))
      (fun p hp ↦ ⟨⟨p.1, p.2⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hp ⊢
        exact hp, rfl⟩)
  rw [htot, ← Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₁.2.1 h₂.2.1)]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  by_cases hp2 : p.2 ∈ W <;> simp [hp2]

/-- On a finite digraph `D`, summing `D.inDegree v` over `v ∈ W` splits into the incoming cut arcs
`D.inCutArcCount W` plus the internal arcs `{p : V × V | p.1 ∈ W ∧ p.2 ∈ W ∧ D.Adj p.1 p.2}` of
`D[W]`. -/
theorem sum_inDegree_eq_inCutArcCount_add_internal {V : Type*} [Fintype V] (D : Digraph V)
    (W : Finset V) :
    ∑ v ∈ W, D.inDegree v =
      D.inCutArcCount W + {p : V × V | p.1 ∈ W ∧ p.2 ∈ W ∧ D.Adj p.1 p.2}.ncard := by
  have hrev := sum_outDegree_eq_outCutArcCount_add_internal D.reverse W
  simp only [outDegree_reverse, outCutArcCount_reverse] at hrev
  have hswap : {p : V × V | p.1 ∈ W ∧ p.2 ∈ W ∧ D.reverse.Adj p.1 p.2}.ncard =
      {p : V × V | p.1 ∈ W ∧ p.2 ∈ W ∧ D.Adj p.1 p.2}.ncard := by
    rw [← Set.ncard_image_of_injective _ Prod.swap_injective]
    congr 1
    ext ⟨x, y⟩
    simp only [Set.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq, reverse_adj]
    exact ⟨fun ⟨a, b, ⟨ha, hb, hab⟩, hax, hby⟩ ↦ ⟨hax ▸ hb, hby ▸ ha, hax ▸ hby ▸ hab⟩,
      fun ⟨hx, hy, hxy⟩ ↦ ⟨y, x, ⟨hy, hx, hxy⟩, rfl, rfl⟩⟩
  rw [hswap] at hrev
  exact hrev

/-- **Eulerian cut-balance identity**: in a finite Eulerian digraph `D`, every vertex subset
`W : Finset V` satisfies `D.outCutArcCount W = D.inCutArcCount W` (`d^+(W) = d^-(W)`). -/
theorem lemma_euler_cut {V : Type*} [Fintype V] {D : Digraph V} (h : D.IsEulerian)
    (W : Finset V) :
    D.outCutArcCount W = D.inCutArcCount W := by
  have hout := sum_outDegree_eq_outCutArcCount_add_internal D W
  have hin := sum_inDegree_eq_inCutArcCount_add_internal D W
  have hdeg : ∑ v ∈ W, D.outDegree v = ∑ v ∈ W, D.inDegree v :=
    Finset.sum_congr rfl fun v _ ↦ h.isBalanced.outDegree_eq_inDegree v
  omega

end BackArcAndEulerCutLemmas

section CutToForwardArcEngine
variable {V : Type*} [Fintype V]

/-- Every forward arc `(u, v)` with respect to an out-branching `F` rooted at `r` crosses the level
prefix `levelPrefixFinset F r i` at `i = F.outBranchingLevel r u < Fintype.card V`, bounding
`forwardArcCount D F r` by the sum of outgoing cut sizes across `Finset.range (Fintype.card V)`. -/
theorem forwardArcCount_le_sum_outCutArcCount {D F : Digraph V} {r : V}
    (h : D.IsOutBranchingAt F r) :
    forwardArcCount D F r ≤
      ∑ i ∈ Finset.range (Fintype.card V), D.outCutArcCount (levelPrefixFinset F r i) := by
  classical
  rw [forwardArcCount_eq_card_filter]
  simp_rw [outCutArcCount_eq_card_filter]
  let Fwd : Finset (V × V) :=
    {p : V × V | D.Adj p.1 p.2 ∧ F.outBranchingLevel r p.1 < F.outBranchingLevel r p.2}
  let Cut : ℕ → Finset (V × V) := fun i ↦
    {p : V × V |
      p.1 ∈ levelPrefixFinset F r i ∧ p.2 ∉ levelPrefixFinset F r i ∧ D.Adj p.1 p.2}
  have hsub : Fwd ⊆ (Finset.range (Fintype.card V)).biUnion Cut := by
    intro p hp
    simp only [Fwd, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine Finset.mem_biUnion.mpr ⟨F.outBranchingLevel r p.1,
      Finset.mem_range.mpr h.outBranchingLevel_lt_card, ?_⟩
    simp only [Cut, Finset.mem_filter, Finset.mem_univ, true_and, mem_levelPrefixFinset_iff]
    exact ⟨le_rfl, not_le_of_gt hp.2, hp.1⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- **Window bound on incoming cut arcs into a level prefix**: if `F` is a final out-branching of
`D` rooted at `r` and every arc `(x, y)` entering `levelPrefixFinset F r i` from a strictly higher
level satisfies `F.outBranchingLevel r x ≤ i + t` and
`F.outBranchingLevel r x + 1 ≤ F.outBranchingLevel r y + t`, then ancestor uniqueness bounds the
incoming cut size `D.inCutArcCount (levelPrefixFinset F r i)` by
`∑ j ∈ Finset.Icc 1 t, (t + 1 - j) * (levelSetFinset F r (i + j)).card`. -/
theorem inCutArcCount_levelPrefix_le_of_window {D F : Digraph V} {r : V} {i t : ℕ}
    (hF : D.IsFinalOutBranchingAt F r)
    (hwin : ∀ ⦃x y : V⦄, D.Adj x y → i < F.outBranchingLevel r x →
      F.outBranchingLevel r y ≤ i →
      F.outBranchingLevel r x ≤ i + t ∧
        F.outBranchingLevel r x + 1 ≤ F.outBranchingLevel r y + t) :
    D.inCutArcCount (levelPrefixFinset F r i) ≤
      ∑ j ∈ Finset.Icc 1 t, (t + 1 - j) * (levelSetFinset F r (i + j)).card := by
  classical
  let S : Finset V := levelPrefixFinset F r i
  rw [inCutArcCount_eq_card_filter]
  let Cut : Finset (V × V) := {p : V × V | p.1 ∉ S ∧ p.2 ∈ S ∧ D.Adj p.1 p.2}
  let Y : V → Finset V := fun x ↦ {y : V | y ∈ S ∧ D.Adj x y}
  have hsub : Cut ⊆ (Finset.Icc 1 t).biUnion fun j ↦
      (levelSetFinset F r (i + j)).biUnion fun x ↦ (Y x).image fun y ↦ (x, y) := by
    intro ⟨x, y⟩ hp
    simp only [Cut, S, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_levelPrefixFinset_iff, not_le] at hp
    obtain ⟨hx_gt, hy_le, hxy⟩ := hp
    obtain ⟨hx_le, -⟩ := hwin hxy hx_gt hy_le
    refine Finset.mem_biUnion.mpr ⟨F.outBranchingLevel r x - i,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨x, mem_levelSetFinset_iff.mpr (by omega), ?_⟩
    exact Finset.mem_image.mpr
      ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, mem_levelPrefixFinset_iff.mpr hy_le, hxy⟩, rfl⟩
  have hcard_Y : ∀ j ∈ Finset.Icc 1 t, ∀ x ∈ levelSetFinset F r (i + j),
      #(Y x) ≤ t + 1 - j := by
    intro j hj x hx
    obtain ⟨hj1, hjt⟩ := Finset.mem_Icc.mp hj
    have hx_lvl : F.outBranchingLevel r x = i + j := mem_levelSetFinset_iff.mp hx
    have hmaps : Set.MapsTo (F.outBranchingLevel r) (Y x : Set V)
        (Finset.Icc (i + j + 1 - t) i : Set ℕ) := by
      intro y hy
      simp only [Y, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_levelPrefixFinset_iff, Finset.coe_Icc, Set.mem_Icc] at hy ⊢
      have hx_gt : i < F.outBranchingLevel r x := by omega
      obtain ⟨-, hxy_win⟩ := hwin hy.2 hx_gt hy.1
      omega
    have hinj : Set.InjOn (F.outBranchingLevel r) (Y x : Set V) := by
      intro y₁ hy₁ y₂ hy₂ hlvl
      simp only [Y, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_levelPrefixFinset_iff] at hy₁ hy₂
      have hback₁ : F.IsBackArc x y₁ :=
        isFinalOutBranchingAt_upper_to_lower_isBackArc hF hy₁.2 (by omega)
      have hback₂ : F.IsBackArc x y₂ :=
        isFinalOutBranchingAt_upper_to_lower_isBackArc hF hy₂.2 (by omega)
      exact hF.isOutBranchingAt.eq_of_reflTransGen_and_outBranchingLevel_eq
        hback₁.reflTransGen hback₂.reflTransGen hlvl
    have hle_icc : #(Y x) ≤ #(Finset.Icc (i + j + 1 - t) i) :=
      Finset.card_le_card_of_injOn (F.outBranchingLevel r) hmaps hinj
    rw [Nat.card_Icc] at hle_icc
    omega
  calc
    #Cut ≤ ∑ j ∈ Finset.Icc 1 t,
        #((levelSetFinset F r (i + j)).biUnion fun x ↦ (Y x).image fun y ↦ (x, y)) :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.Icc 1 t,
        ∑ x ∈ levelSetFinset F r (i + j), #((Y x).image fun y ↦ (x, y)) :=
      Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.Icc 1 t, ∑ x ∈ levelSetFinset F r (i + j), #(Y x) :=
      Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ ≤ ∑ j ∈ Finset.Icc 1 t, ∑ _x ∈ levelSetFinset F r (i + j), (t + 1 - j) :=
      Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun x hx ↦ hcard_Y j hj x hx
    _ = ∑ j ∈ Finset.Icc 1 t, (t + 1 - j) * (levelSetFinset F r (i + j)).card := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma two_mul_sum_range_succ (t : ℕ) :
    2 * ∑ k ∈ Finset.range t, (k + 1) = t * (t + 1) := by
  induction t with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma two_mul_sum_Icc_sub_eq (t : ℕ) :
    2 * ∑ j ∈ Finset.Icc 1 t, (t + 1 - j) = t * (t + 1) := by
  have hbij : ∑ j ∈ Finset.Icc 1 t, (t + 1 - j) = ∑ k ∈ Finset.range t, (k + 1) := by
    refine Finset.sum_bij (fun j _ ↦ t - j)
      (fun j hj ↦ by
        obtain ⟨hj1, hjt⟩ := Finset.mem_Icc.mp hj
        exact Finset.mem_range.mpr (by omega))
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        obtain ⟨_, hjt₁⟩ := Finset.mem_Icc.mp hj₁
        obtain ⟨_, hjt₂⟩ := Finset.mem_Icc.mp hj₂
        omega)
      (fun k hk ↦ ⟨t - k, Finset.mem_Icc.mpr ⟨by
        have hkt := Finset.mem_range.mp hk; omega, Nat.sub_le t k⟩, by
        have hkt := Finset.mem_range.mp hk; omega⟩)
      (fun j hj ↦ by
        obtain ⟨_, hjt⟩ := Finset.mem_Icc.mp hj
        omega)
  rw [hbij, two_mul_sum_range_succ]

private lemma sum_card_levelSetFinset_shift_le {D F : Digraph V} {r : V}
    (h : D.IsOutBranchingAt F r) (j : ℕ) :
    ∑ i ∈ Finset.range (Fintype.card V), (levelSetFinset F r (i + j)).card ≤ Fintype.card V := by
  classical
  let n : ℕ := Fintype.card V
  let S : Finset ℕ := (Finset.range n).image (· + j)
  have himg : ∑ i ∈ Finset.range n, (levelSetFinset F r (i + j)).card =
      ∑ k ∈ S, (levelSetFinset F r k).card :=
    (Finset.sum_image (f := fun k ↦ (levelSetFinset F r k).card) (g := (· + j))
      fun _ _ _ _ heq ↦ Nat.add_right_cancel heq).symm
  have hfilter : ∑ k ∈ S, (levelSetFinset F r k).card =
      ∑ k ∈ S ∩ Finset.range n, (levelSetFinset F r k).card := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun k hkS hkn ↦ ?_
    have hk_ge : n ≤ k := by
      by_contra hlt
      exact hkn (Finset.mem_inter.mpr ⟨hkS, Finset.mem_range.mpr (not_le.mp hlt)⟩)
    rw [levelSetFinset_eq_empty_of_card_le h hk_ge, Finset.card_empty]
  calc
    ∑ i ∈ Finset.range n, (levelSetFinset F r (i + j)).card
        = ∑ k ∈ S ∩ Finset.range n, (levelSetFinset F r k).card := himg.trans hfilter
    _ ≤ ∑ k ∈ Finset.range n, (levelSetFinset F r k).card :=
      Finset.sum_le_sum_of_subset Finset.inter_subset_right
    _ = n := sum_card_levelSetFinset h

/-- **Triangular forward-arc bound from prefix in-cut bounds**: in an Eulerian digraph `D` with
final out-branching `F` rooted at `r`, if every prefix `levelPrefixFinset F r i` (`i < |V|`)
satisfies `D.inCutArcCount (levelPrefixFinset F r i) ≤
∑ j ∈ Finset.Icc 1 t, (t + 1 - j) * (levelSetFinset F r (i + j)).card`, then
`2 * forwardArcCount D F r ≤ Fintype.card V * t * (t + 1)` (and hence
`(forwardArcCount D F r : ℝ) ≤ |V| * t * (t + 1) / 2`). -/
theorem forwardArcCount_le_card_mul_tri_of_cut_bound {D F : Digraph V} {r : V} {t : ℕ}
    (hEul : D.IsEulerian) (hF : D.IsFinalOutBranchingAt F r)
    (hcut : ∀ i ∈ Finset.range (Fintype.card V),
      D.inCutArcCount (levelPrefixFinset F r i) ≤
        ∑ j ∈ Finset.Icc 1 t, (t + 1 - j) * (levelSetFinset F r (i + j)).card) :
    2 * forwardArcCount D F r ≤ Fintype.card V * t * (t + 1) ∧
      (forwardArcCount D F r : ℝ) ≤ (Fintype.card V : ℝ) * (t : ℝ) * ((t : ℝ) + 1) / 2 := by
  let n : ℕ := Fintype.card V
  have hle : forwardArcCount D F r ≤
      (∑ j ∈ Finset.Icc 1 t, (t + 1 - j)) * n := by
    calc
      forwardArcCount D F r
          ≤ ∑ i ∈ Finset.range n, D.outCutArcCount (levelPrefixFinset F r i) :=
        forwardArcCount_le_sum_outCutArcCount hF.isOutBranchingAt
      _ = ∑ i ∈ Finset.range n, D.inCutArcCount (levelPrefixFinset F r i) :=
        Finset.sum_congr rfl fun i _ ↦ lemma_euler_cut hEul _
      _ ≤ ∑ i ∈ Finset.range n,
            ∑ j ∈ Finset.Icc 1 t, (t + 1 - j) * (levelSetFinset F r (i + j)).card :=
        Finset.sum_le_sum hcut
      _ = ∑ j ∈ Finset.Icc 1 t,
            ∑ i ∈ Finset.range n, (t + 1 - j) * (levelSetFinset F r (i + j)).card :=
        Finset.sum_comm
      _ = ∑ j ∈ Finset.Icc 1 t,
            (t + 1 - j) * ∑ i ∈ Finset.range n, (levelSetFinset F r (i + j)).card := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.Icc 1 t, (t + 1 - j) * n :=
        Finset.sum_le_sum fun j _ ↦
          Nat.mul_le_mul_left _ (sum_card_levelSetFinset_shift_le hF.isOutBranchingAt j)
      _ = (∑ j ∈ Finset.Icc 1 t, (t + 1 - j)) * n := (Finset.sum_mul _ _ _).symm
  have hnat : 2 * forwardArcCount D F r ≤ n * t * (t + 1) := by
    calc
      2 * forwardArcCount D F r
          ≤ 2 * ((∑ j ∈ Finset.Icc 1 t, (t + 1 - j)) * n) := Nat.mul_le_mul_left 2 hle
      _ = (2 * ∑ j ∈ Finset.Icc 1 t, (t + 1 - j)) * n := (mul_assoc _ _ _).symm
      _ = t * (t + 1) * n := by rw [two_mul_sum_Icc_sub_eq]
      _ = n * t * (t + 1) := by ring
  have hcast : (2 : ℝ) * (forwardArcCount D F r : ℝ) ≤
      (n : ℝ) * (t : ℝ) * ((t : ℝ) + 1) := by
    exact_mod_cast hnat
  exact ⟨hnat, by linarith⟩

/-- **Completing-the-square lower bound**: if `0 < n` and
`2 * (n : ℝ) * d ≤ (n : ℝ) * ((t : ℝ) ^ 2 + 3 * (t : ℝ))`, then
`Real.sqrt (2 * d) - 3 / 2 ≤ (t : ℝ)`. -/
theorem real_sqrt_two_mul_sub_three_halves_le {n t : ℕ} {d : ℝ} (hn : 0 < n)
    (h : 2 * (n : ℝ) * d ≤ (n : ℝ) * ((t : ℝ) ^ 2 + 3 * (t : ℝ))) :
    Real.sqrt (2 * d) - 3 / 2 ≤ (t : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd_le : 2 * d ≤ (t : ℝ) ^ 2 + 3 * (t : ℝ) := by
    refine le_of_mul_le_mul_left ?_ hn_pos
    linarith
  have hsq : 2 * d ≤ ((t : ℝ) + 3 / 2) ^ 2 := by
    calc
      2 * d ≤ (t : ℝ) ^ 2 + 3 * (t : ℝ) := hd_le
      _ ≤ (t : ℝ) ^ 2 + 3 * (t : ℝ) + 9 / 4 := by linarith
      _ = ((t : ℝ) + 3 / 2) ^ 2 := by ring
  have hnonneg : (0 : ℝ) ≤ (t : ℝ) + 3 / 2 := by positivity
  have hsqrt : Real.sqrt (2 * d) ≤ (t : ℝ) + 3 / 2 :=
    Real.sqrt_le_iff.mpr ⟨hnonneg, hsq⟩
  linarith

end CutToForwardArcEngine

section Witnesses

/-- Concrete witness on `Fin 3`: `cycleFinThree` (`0 → 1 → 2 → 0`) is loopless and Eulerian,
`orientedPath 3` (`0 → 1 → 2`) is a final out-branching rooted at `0`, `forwardArcCount` equals `2`
(arcs `0 → 1` and `1 → 2`), and `backArcCount` equals `1` (arc `2 → 0`). -/
theorem cycleFinThree_finalOutBranching_witness :
    cycleFinThree.IsLoopless ∧
      cycleFinThree.IsEulerian ∧
      cycleFinThree.IsFinalOutBranchingAt (orientedPath 3) 0 ∧
      forwardArcCount cycleFinThree (orientedPath 3) 0 = 2 ∧
      backArcCount cycleFinThree (orientedPath 3) 0 = 1 := by
  have hfinal : cycleFinThree.IsFinalOutBranchingAt (orientedPath 3) 0 :=
    isFinalOutBranchingAt_cycleFinThree_orientedPath
  have hOB : cycleFinThree.IsOutBranchingAt (orientedPath 3) 0 := hfinal.isOutBranchingAt
  have h01 : (orientedPath 3).Adj 0 1 := by rw [orientedPath_adj]; decide
  have h12 : (orientedPath 3).Adj 1 2 := by rw [orientedPath_adj]; decide
  have hlvl0 : (orientedPath 3).outBranchingLevel 0 0 = 0 := outBranchingLevel_self _ _
  have hlvl1 : (orientedPath 3).outBranchingLevel 0 1 = 1 := by
    rw [hOB.outBranchingLevel_of_adj h01, hlvl0]
  have hlvl2 : (orientedPath 3).outBranchingLevel 0 2 = 2 := by
    rw [hOB.outBranchingLevel_of_adj h12, hlvl1]
  have harc : cycleFinThree.arcCount = 3 := by
    have hmul := card_mul_avgOutDegree cycleFinThree
    rw [Fintype.card_fin, avgOutDegree_cycleFinThree] at hmul
    have hcast : (cycleFinThree.arcCount : ℝ) = ((3 : ℕ) : ℝ) := by linarith
    exact Nat.cast_injective hcast
  have hfwd : forwardArcCount cycleFinThree (orientedPath 3) 0 = 2 := by
    rw [forwardArcCount_def]
    have hset : {p : Fin 3 × Fin 3 |
        cycleFinThree.Adj p.1 p.2 ∧
          (orientedPath 3).outBranchingLevel 0 p.1 <
            (orientedPath 3).outBranchingLevel 0 p.2} = {(0, 1), (1, 2)} := by
      ext ⟨u, v⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, cycleFinThree_adj]
      fin_cases u <;> fin_cases v <;> simp [hlvl1, hlvl2]
    rw [hset, Set.ncard_pair (by decide)]
  have hpart := arcCount_eq_forwardArcCount_add_backArcCount hfinal
  have hback : backArcCount cycleFinThree (orientedPath 3) 0 = 1 := by omega
  exact ⟨hfinal.isLoopless, isEulerian_cycleFinThree, hfinal, hfwd, hback⟩

/-- Literal `main.tex:250` cannot hold in any out-branching `F` rooted at `r`: a directed path
`u ⇝ v` in `F` forces `level r u ≤ level r v`, contradicting `level r v < level r u`. -/
theorem literal_backArc_impossible {V : Type*} {D F : Digraph V} {r u v : V}
    (hF : D.IsOutBranchingAt F r) :
    ¬ (F.outBranchingLevel r v < F.outBranchingLevel r u ∧ Relation.ReflTransGen F.Adj u v) :=
  fun ⟨hlt, huv⟩ ↦ Nat.not_lt_of_ge (hF.outBranchingLevel_le_of_reflTransGen huv) hlt

/-- Counterexample to literal `main.tex:250–253`: on `cycleFinThree`
with final out-branching `orientedPath 3` at `0`, arc `(2, 0)` violates `ReflTransGen Adj 2 0`. -/
theorem literal_lemma_back_arc_counterexample :
    cycleFinThree.IsLoopless ∧ cycleFinThree.IsEulerian ∧
      cycleFinThree.IsFinalOutBranchingAt (orientedPath 3) 0 ∧ cycleFinThree.Adj 2 0 ∧
      (orientedPath 3).outBranchingLevel 0 0 < (orientedPath 3).outBranchingLevel 0 2 ∧
      ¬ Relation.ReflTransGen (orientedPath 3).Adj 2 0 ∧ (orientedPath 3).IsBackArc 2 0 := by
  obtain ⟨hloop, hEul, hfinal, -, -⟩ := cycleFinThree_finalOutBranching_witness
  have hadj : cycleFinThree.Adj 2 0 := by rw [cycleFinThree_adj]; right; right; exact ⟨rfl, rfl⟩
  have h01 : (orientedPath 3).Adj 0 1 := by rw [orientedPath_adj]; decide
  have h12 : (orientedPath 3).Adj 1 2 := by rw [orientedPath_adj]; decide
  have hback : (orientedPath 3).IsBackArc 2 0 := TransGen.tail (.single h01) h12
  have hlt : (orientedPath 3).outBranchingLevel 0 0 < (orientedPath 3).outBranchingLevel 0 2 :=
    (hfinal.isOutBranchingAt.isBackArc_iff_reflTransGen_and_level_lt.mp hback).2
  have hnot : ¬ Relation.ReflTransGen (orientedPath 3).Adj 2 0 :=
    fun h20 ↦ literal_backArc_impossible hfinal.isOutBranchingAt ⟨hlt, h20⟩
  exact ⟨hloop, hEul, hfinal, hadj, hlt, hnot, hback⟩

end Witnesses

end Papers.arxiv_2510_26426
