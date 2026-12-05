module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Samuel Humeau, Mamadou Moustapha Kanté, Daniel Mock, Timothé Picavet, and Alexandre Vigny,
"Testing H-freeness on sparse graphs, the case of bounded expansion", arXiv:2511.10230 (v1),
https://arxiv.org/abs/2511.10230. Original paper copyright (c) 2025 Samuel Humeau, Mamadou
Moustapha Kanté, Daniel Mock, Timothé Picavet, and Alexandre Vigny, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.StructuralDecomposition.Treedepth
public import PaperLib.Combinatorics.SimpleGraph.TreeOrder
public import PaperLib.Combinatorics.SimpleGraph.PTreedepthColoring
public import Papers.arxiv_2511_10230.Defs
public import Papers.arxiv_2511_10230.BfsModel
public import Papers.arxiv_2511_10230.UniformLayering
public import Papers.arxiv_2511_10230.TesterModel

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_10230.FarnessAndCopies
import Papers.arxiv_2511_10230.SubgraphReduction
import Papers.arxiv_2511_10230.ParallelParts
import Papers.arxiv_2511_10230.ComponentDiscovery

/-!
# Main Testability Theorems on Bounded-Treedepth and Bounded-Expansion Graph Classes

Formalizes the headline results of Humeau, Kanté, Mock, Picavet, and Vigny,
*"Testing $H$-freeness on sparse graphs, the case of bounded expansion"*
(`arXiv:2511.10230v1`), together with explicit joint non-vacuity checks on the $P_5$ diamond-chain
family:

1. **Depth monotonicity and non-isolated subgraph reduction for `Tester`**:
   `bfsStateExpect_le_bfsStateExpect_add_of_finalEdges_mono`, `multiBfsOnProb_mono_acc`,
   `multiBfsOnProb_le_multiBfsOnProb_add_of_mono`, `multiBfsProb_le_multiBfsProb_of_le`,
   `numNonIsolatedComponents_nonIsolatedSubgraph`, `testerSingleRoundProb_nonIsolatedSubgraph_le`,
   and `testerRejectProb_nonIsolatedSubgraph_le`.
2. **Component gluing and bounded-treedepth testability (Theorem 4.16)**:
   `copy_of_compatible_components`, `exists_multiBfsProb_of_hasTreedepthLe_noIsolated`,
   `isSubgraphFreeTestableOnClass_of_isTreedepthAtMostClass`, and
   `isSubgraphFreeTestableOnClass_of_isBoundedTreedepthClass`.
3. **Degeneracy and bounded-expansion reductions and Theorem 3.8**:
   `exists_copySet_testerRejectProb_of_isSubgraphDegenerate`,
   `exists_copySet_testerRejectProb_of_isDegenerate` (Corollary 3.5),
   `exists_treedepth_le_testerRejectProb_of_admitsPTreedepthColoring`,
   `exists_treedepth_le_testerRejectProb_of_isBoundedExpansionClass` (Lemma 3.7),
   `isSubgraphFreeTestableOnClass_of_isBoundedExpansionClass` (Theorem 3.8), and the
   finite-family corollaries (`isFamilySubgraphFreeTestableOnClass_of_isTreedepthAtMostClass`,
   `isFamilySubgraphFreeTestableOnClass_of_isBoundedTreedepthClass`,
   `isFamilySubgraphFreeTestableOnClass_of_isBoundedExpansionClass`).
4. **Joint non-vacuity and tester witness checks**:
   `p5DiamondGraph_joint_nonvacuity` verifying simultaneously that the bounded-treedepth class of
   finite graphs with treedepth at most `5` has bounded treedepth, bounded expansion, and bounded
   degeneracy, tests $P_5$-freeness, accepts `⊥` with probability `1`, and rejects the `1/7`-far
   member `p5DiamondGraph 2` with probability at least `2 / 3`.

## Main declarations

* `Papers.arxiv_2511_10230.testerRejectProb_nonIsolatedSubgraph_le`
* `Papers.arxiv_2511_10230.copy_of_compatible_components`
* `Papers.arxiv_2511_10230.isSubgraphFreeTestableOnClass_of_isTreedepthAtMostClass`
* `Papers.arxiv_2511_10230.isSubgraphFreeTestableOnClass_of_isBoundedTreedepthClass`
* `Papers.arxiv_2511_10230.exists_copySet_testerRejectProb_of_isSubgraphDegenerate`
* `Papers.arxiv_2511_10230.exists_treedepth_le_testerRejectProb_of_isBoundedExpansionClass`
* `Papers.arxiv_2511_10230.isSubgraphFreeTestableOnClass_of_isBoundedExpansionClass`
* `Papers.arxiv_2511_10230.isFamilySubgraphFreeTestableOnClass_of_isBoundedExpansionClass`
* `Papers.arxiv_2511_10230.p5DiamondGraph_joint_nonvacuity`

## Source correspondence

* Section 2.4 (`2-prelim.tex:153, 158`) ↔ `numNonIsolatedComponents_nonIsolatedSubgraph`,
  `testerSingleRoundProb_nonIsolatedSubgraph_le`, `testerRejectProb_nonIsolatedSubgraph_le`.
* Corollary 3.5 (`\label{cor:sec31}`, `3-graph-version.tex:99-127`) ↔
  `exists_copySet_testerRejectProb_of_isSubgraphDegenerate`,
  `exists_copySet_testerRejectProb_of_isDegenerate`.
* Lemma 3.7 (`\label{lem:reduction_tree-depth}`, `3-graph-version.tex:167-184`) ↔
  `exists_treedepth_le_testerRejectProb_of_admitsPTreedepthColoring`,
  `exists_treedepth_le_testerRejectProb_of_isBoundedExpansionClass`.
* Theorem 3.8 (`\label{lem:testing_H_freeness}`, `3-graph-version.tex:189-200`) ↔
  `isSubgraphFreeTestableOnClass_of_isBoundedExpansionClass`.
* Theorem 4.16 (`\label{lem:testing_H_freeness_treedepth}`, `4-td-algorithm.tex:427-476`) ↔
  `copy_of_compatible_components`, `exists_multiBfsProb_of_hasTreedepthLe_noIsolated`,
  `isSubgraphFreeTestableOnClass_of_isTreedepthAtMostClass`,
  `isSubgraphFreeTestableOnClass_of_isBoundedTreedepthClass`.
* Finite-family testability (`2-prelim.tex:108-115`, `1-intro.tex:41`) ↔
  `isFamilySubgraphFreeTestableOnClass_of_isTreedepthAtMostClass`,
  `isFamilySubgraphFreeTestableOnClass_of_isBoundedTreedepthClass`,
  `isFamilySubgraphFreeTestableOnClass_of_isBoundedExpansionClass`.

## Formalization Notes

* In Corollary 3.5 (`3-graph-version.tex:109`) and Lemma 3.7 (`3-graph-version.tex:175`), the
  prose notation $O_{\varepsilon, H, n}(1)$ omits the dependence of the amplified iteration count
  $n'$ on the degeneracy bound $d$ (respectively the $p$-treedepth coloring bound
  $\ell(\mathcal{C}, |H|)$), and both statements rely on the standing reduction
  `HasNoIsolatedVertices H` (plus `H.edgeFinset.Nonempty`), as documented in
  `SubgraphReduction.lean` and `README.md#formalization-notes`.
* In Theorem 3.8 (`3-graph-version.tex:195-200`), rather than relying on Czumaj–Sohler as a black
  box via excluded minors, `isSubgraphFreeTestableOnClass_of_isBoundedExpansionClass` reduces
  directly to Theorem 4.16 (`exists_multiBfsProb_of_hasTreedepthLe_noIsolated`), keeping the entire
  formalization strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2511_10230

open SimpleGraph
open scoped Finset

/-! ### 1. Depth Monotonicity and Non-Isolated Reduction for `Tester` -/

section TesterMonotonicity

variable {W V : Type*}

/-- If `f : BfsState V → ℝ` is monotone under adding edges to `finalEdges`, then increasing the
BFS depth from `t₁` to `t₁ + t₂` can only increase `bfsStateExpect G t d st f`. -/
theorem bfsStateExpect_le_bfsStateExpect_add_of_finalEdges_mono [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t₁ t₂ d : ℕ) (st : BfsState V)
    {f : BfsState V → ℝ}
    (hmono : ∀ ⦃s₁ s₂ : BfsState V⦄, s₁.finalEdges ⊆ s₂.finalEdges → f s₁ ≤ f s₂) :
    bfsStateExpect G t₁ d st f ≤ bfsStateExpect G (t₁ + t₂) d st f := by
  have hbase : ∀ s : BfsState V, f s ≤ bfsStateExpect G t₂ d s f := by
    intro s
    induction t₂ generalizing s with
    | zero => simp
    | succ t₂ ih =>
      rw [bfsStateExpect_succ,
        le_div_iff₀ (Nat.cast_pos.mpr (card_validLayerQueries_pos G s.currentVertices d))]
      calc f s * ((validLayerQueries G s.currentVertices d).card : ℝ)
          = ∑ _q ∈ validLayerQueries G s.currentVertices d, f s := by simp [mul_comm]
        _ ≤ ∑ q ∈ validLayerQueries G s.currentVertices d,
              bfsStateExpect G t₂ d (bfsNextState d s q) f :=
            Finset.sum_le_sum fun q _ ↦
              (hmono (finalEdges_subset_bfsNextState d s q)).trans (ih (bfsNextState d s q))
  induction t₁ generalizing st with
  | zero => simpa using hbase st
  | succ t₁ ih =>
    rw [Nat.succ_add, bfsStateExpect_succ, bfsStateExpect_succ]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun q _ ↦ ih (bfsNextState d st q)) (Nat.cast_nonneg _)

/-- Enlarging the accumulated graph `acc` preserves or increases `multiBfsOnProb` whenever the
target graph property `P` is upward monotone. -/
theorem multiBfsOnProb_mono_acc [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (t d k : ℕ) {acc₁ acc₂ : SimpleGraph V}
    (hle : acc₁ ≤ acc₂) {P : SimpleGraph V → Prop}
    (hmono : ∀ ⦃A B : SimpleGraph V⦄, A ≤ B → P A → P B) :
    multiBfsOnProb G S t d k acc₁ P ≤ multiBfsOnProb G S t d k acc₂ P := by
  induction k generalizing acc₁ acc₂ with
  | zero =>
    classical rw [multiBfsOnProb_zero, multiBfsOnProb_zero]
    by_cases h1 : P acc₁
    · simp [h1, hmono hle h1]
    · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
  | succ k ih =>
    rw [multiBfsOnProb_succ, multiBfsOnProb_succ]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ ↦
      bfsStateExpect_mono G t d (bfsInitState v) fun st ↦
        ih (sup_le_sup_right hle (bfsOutputGraph st))) (Nat.cast_nonneg _)

/-- Increasing the BFS depth from `t₁` to `t₁ + t₂` preserves or increases `multiBfsOnProb`
whenever `P` is upward monotone. -/
theorem multiBfsOnProb_le_multiBfsOnProb_add_of_mono [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (t₁ t₂ d k : ℕ)
    (acc : SimpleGraph V) {P : SimpleGraph V → Prop}
    (hmono : ∀ ⦃A B : SimpleGraph V⦄, A ≤ B → P A → P B) :
    multiBfsOnProb G S t₁ d k acc P ≤ multiBfsOnProb G S (t₁ + t₂) d k acc P := by
  induction k generalizing acc with
  | zero => classical rw [multiBfsOnProb_zero, multiBfsOnProb_zero]
  | succ k ih =>
    rw [multiBfsOnProb_succ, multiBfsOnProb_succ]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ ↦ ?_) (Nat.cast_nonneg _)
    calc bfsStateExpect G t₁ d (bfsInitState v)
          (fun st ↦ multiBfsOnProb G S t₁ d k (acc ⊔ bfsOutputGraph st) P)
        ≤ bfsStateExpect G t₁ d (bfsInitState v)
            (fun st ↦ multiBfsOnProb G S (t₁ + t₂) d k (acc ⊔ bfsOutputGraph st) P) :=
          bfsStateExpect_mono G t₁ d (bfsInitState v) fun st ↦ ih (acc ⊔ bfsOutputGraph st)
      _ ≤ bfsStateExpect G (t₁ + t₂) d (bfsInitState v)
            (fun st ↦ multiBfsOnProb G S (t₁ + t₂) d k (acc ⊔ bfsOutputGraph st) P) :=
          bfsStateExpect_le_bfsStateExpect_add_of_finalEdges_mono G t₁ t₂ d (bfsInitState v)
            fun s₁ s₂ hs ↦ multiBfsOnProb_mono_acc G S (t₁ + t₂) d k
              (sup_le_sup_left (bfsOutputGraph_mono hs) acc) hmono

/-- Depth monotonicity for `multiBfsProb`: if `t₁ ≤ t₂` and `P` is upward monotone, then
`multiBfsProb G t₁ d k P ≤ multiBfsProb G t₂ d k P`. -/
theorem multiBfsProb_le_multiBfsProb_of_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (d k : ℕ) {P : SimpleGraph V → Prop}
    (hmono : ∀ ⦃A B : SimpleGraph V⦄, A ≤ B → P A → P B) :
    multiBfsProb G t₁ d k P ≤ multiBfsProb G t₂ d k P := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [multiBfsProb_def, multiBfsProb_def]
  exact multiBfsOnProb_le_multiBfsOnProb_add_of_mono G Finset.univ t₁ r d k ⊥ hmono

/-- When `H` has no isolated vertices, `nonIsolatedSubgraph H` is isomorphic to `H`. -/
def nonIsolatedSubgraphIsoOfHasNoIsolatedVertices [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hno : HasNoIsolatedVertices H) : nonIsolatedSubgraph H ≃g H where
  toFun u := u.1
  invFun a := ⟨a, mem_nonIsolatedVerts.mpr
    ((hasNoIsolatedVertices_iff_forall_degree_pos.mp hno) a)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intro _ _; simp [nonIsolatedSubgraph_adj]

/-- Removing isolated vertices twice yields the same number of connected components as removing
them once (`2-prelim.tex:153, 158`). -/
theorem numNonIsolatedComponents_nonIsolatedSubgraph [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] :
    numNonIsolatedComponents (nonIsolatedSubgraph H) = numNonIsolatedComponents H := by
  rw [numNonIsolatedComponents_def, numNonIsolatedComponents_def]
  exact Nat.card_congr
    (nonIsolatedSubgraphIsoOfHasNoIsolatedVertices
      (hasNoIsolatedVertices_nonIsolatedSubgraph H)).connectedComponentEquiv

/-- When `H` has no isolated vertices, `numNonIsolatedComponents H` equals `Nat.card
H.ConnectedComponent`. -/
theorem numNonIsolatedComponents_eq_of_hasNoIsolatedVertices [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hno : HasNoIsolatedVertices H) :
    numNonIsolatedComponents H = Nat.card H.ConnectedComponent := by
  rw [numNonIsolatedComponents_def]
  exact Nat.card_congr (nonIsolatedSubgraphIsoOfHasNoIsolatedVertices hno).connectedComponentEquiv

/-- When `|V(H)| ≤ |V(G)|`, running a single round of `Tester` on the stripped subgraph
`nonIsolatedSubgraph H` succeeds with probability at most that of running a single round of
`Tester` on `H` (`2-prelim.tex:153, 158`). -/
theorem testerSingleRoundProb_nonIsolatedSubgraph_le [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card W ≤ Fintype.card V) :
    testerSingleRoundProb (nonIsolatedSubgraph H) G ≤ testerSingleRoundProb H G := by
  rw [testerSingleRoundProb_def, testerSingleRoundProb_def,
    maxDegree_nonIsolatedSubgraph_eq, numNonIsolatedComponents_nonIsolatedSubgraph,
    multiBfsProb_def, multiBfsProb_def]
  have hcongr :
      multiBfsOnProb G Finset.univ (Fintype.card (nonIsolatedVerts H)) H.maxDegree
          (numNonIsolatedComponents H) ⊥
          (fun Out ↦ Nonempty (SimpleGraph.Copy (nonIsolatedSubgraph H) Out)) =
        multiBfsOnProb G Finset.univ (Fintype.card (nonIsolatedVerts H)) H.maxDegree
          (numNonIsolatedComponents H) ⊥ (fun Out ↦ Nonempty (SimpleGraph.Copy H Out)) :=
    multiBfsOnProb_congr G Finset.univ (Fintype.card (nonIsolatedVerts H)) H.maxDegree
      (numNonIsolatedComponents H) ⊥ fun Out ↦ (nonempty_copy_iff_nonIsolatedSubgraph hcard).symm
  rw [hcongr, ← multiBfsProb_def, ← multiBfsProb_def]
  exact multiBfsProb_le_multiBfsProb_of_le G (Fintype.card_subtype_le _) H.maxDegree
    (numNonIsolatedComponents H) fun _ _ hle ⟨φ⟩ ↦ ⟨copyOfLE hle φ⟩

/-- When `|V(H)| ≤ |V(G)|`, `testerRejectProb n (nonIsolatedSubgraph H) G ≤
testerRejectProb n H G`. -/
theorem testerRejectProb_nonIsolatedSubgraph_le [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : Fintype.card W ≤ Fintype.card V) (n : ℕ) :
    testerRejectProb n (nonIsolatedSubgraph H) G ≤ testerRejectProb n H G := by
  have hcard' : ¬ Fintype.card V < Fintype.card (nonIsolatedVerts H) :=
    not_lt_of_ge ((Fintype.card_subtype_le _).trans hcard)
  have hcardG : ¬ Fintype.card V < Fintype.card W := not_lt_of_ge hcard
  rw [testerRejectProb_def, testerRejectProb_def,
    ite_eq_right_iff.mpr fun h ↦ False.elim (hcard' h),
    ite_eq_right_iff.mpr fun h ↦ False.elim (hcardG h)]
  exact testerRejectProbFromRound_mono (testerSingleRoundProb_le_one H G)
    (testerSingleRoundProb_nonIsolatedSubgraph_le hcard)

end TesterMonotonicity

/-! ### 2. Component Gluing and Bounded-Treedepth Testability (Theorem 4.16) -/

section BoundedTreedepthTestability

private theorem two_thirds_le_testerRejectProb_one_of_not_edgeFinset_nonempty
    {W V : Type*} [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hne : ¬ H.edgeFinset.Nonempty)
    {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ} (hε : 0 < ε)
    (hfar : IsEpsFarSubgraphFree H ε G) :
    (2 : ℝ) / 3 ≤ testerRejectProb 1 H G := by
  have hadj_false : ∀ {a b : W}, ¬ H.Adj a b := fun {a b} hadj ↦
    hne ⟨s(a, b), mem_edgeFinset.mpr hadj⟩
  have hcard : Fintype.card W ≤ Fintype.card V := hfar.card_le hε.le
  have hnum0 : numNonIsolatedComponents H = 0 := by
    rw [numNonIsolatedComponents_def]
    have hEmp : IsEmpty (nonIsolatedVerts H) := ⟨fun ⟨a, ha⟩ ↦ by
      rw [mem_nonIsolatedVerts, degree_pos_iff_exists_adj] at ha
      exact ha.elim fun b hab ↦ hadj_false hab⟩
    have hCEmp : IsEmpty (nonIsolatedSubgraph H).ConnectedComponent :=
      ⟨fun c ↦ IsEmpty.elim hEmp c.nonempty_supp.some⟩
    simp
  have hcopy_bot : Nonempty (SimpleGraph.Copy H (⊥ : SimpleGraph V)) := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    exact ⟨⟨⟨e, fun {_ _} hadj ↦ False.elim (hadj_false hadj)⟩, e.injective⟩⟩
  rw [testerRejectProb_def, ite_eq_right_iff.mpr fun h ↦ False.elim ((not_lt_of_ge hcard) h),
    testerSingleRoundProb_def, multiBfsProb_def, hnum0]
  classical
  rw [multiBfsOnProb_zero, ite_eq_left_iff.mpr fun h ↦ False.elim (h hcopy_bot),
    testerRejectProbFromRound_def]
  norm_num

/-- **Component gluing lemma (`4-td-algorithm.tex:467-471`)**: if a uniformly colored family `ℋ`
of copies of `H` in `G` has component-wise copies `φᵢ : SimpleGraph.Copy (H.induce Cᵢ.supp) (g i)`
agreeing pointwise with elements of `ℋ` on each component `Cᵢ`, then the union `⨆ i, g i` (and
hence any `Out ≥ ⨆ i, g i`) contains a copy of `H`. -/
theorem copy_of_compatible_components {W V : Type*} [Fintype V]
    {H : SimpleGraph W} {G Out : SimpleGraph V} {ℋ : Finset (SimpleGraph.Copy H G)}
    (U : UniformlyLayeredEmbedding ℋ) {k : ℕ} (e : Fin k ≃ H.ConnectedComponent)
    (g : Fin k → SimpleGraph V)
    (hcomp : ∀ i : Fin k, ∃ φ : SimpleGraph.Copy (H.induce (e i).supp) (g i),
      ∀ x : (e i).supp, ∃ h ∈ ℋ, φ x = h x.1)
    (hle : Finset.univ.sup g ≤ Out) :
    Nonempty (SimpleGraph.Copy H Out) := by
  classical
  choose φ hφ using hcomp
  have hcast : ∀ {i₁ i₂ : Fin k}, i₁ = i₂ →
      ∀ (x₁ : (e i₁).supp) (x₂ : (e i₂).supp), x₁.1 = x₂.1 → φ i₁ x₁ = φ i₂ x₂ := by
    rintro i₁ _ rfl x₁ x₂ hx
    rw [Subtype.ext hx]
  let idx : W → Fin k := fun w ↦ e.symm (H.connectedComponentMk w)
  let mkSupp (w : W) : (e (idx w)).supp := by
    refine ⟨w, ?_⟩
    change w ∈ (e (e.symm (H.connectedComponentMk w))).supp
    rw [e.apply_symm_apply]
    rfl
  let f : W → V := fun w ↦ φ (idx w) (mkSupp w)
  have hf_mem : ∀ w : W, ∃ h ∈ ℋ, f w = h w := fun w ↦ hφ (idx w) (mkSupp w)
  refine ⟨{ toHom := ⟨f, fun {u v} hadj ↦ ?_⟩, injective' := fun u v heq ↦ ?_ }⟩
  · have hcc : H.connectedComponentMk u = H.connectedComponentMk v :=
      ConnectedComponent.connectedComponentMk_eq_of_adj hadj
    have hidx : idx u = idx v := congrArg e.symm hcc
    let xv : (e (idx u)).supp := ⟨v, by
      change v ∈ (e (e.symm (H.connectedComponentMk u))).supp
      rw [e.apply_symm_apply, hcc]
      rfl⟩
    have hfveq : f v = φ (idx u) xv := hcast hidx.symm (mkSupp v) xv rfl
    change Out.Adj (φ (idx u) (mkSupp u)) (f v)
    rw [hfveq]
    exact ((Finset.le_sup (f := g) (Finset.mem_univ (idx u))).trans hle)
      ((φ (idx u)).toHom.map_adj hadj)
  · obtain ⟨h₁, hh₁, hfu⟩ := hf_mem u
    obtain ⟨h₂, hh₂, hfv⟩ := hf_mem v
    exact isUniformlyColored_iff.mp U.uniformlyColored hh₁ hh₂ (hfu.symm.trans (heq.trans hfv))

/-- **Quantitative bounded-treedepth core of Theorem 4.16 (`4-td-algorithm.tex:427-476`)**:
for any finite graph `H` with no isolated vertices and at least one edge, any treedepth bound `d₀`,
any BFS depth `t ≥ |V(H)|`, and any `ε > 0`, there exist uniform constants `p₀ > 0` (`p₀ ≤ 1`) and
`n > 0` depending only on `ε`, `H`, `d₀`, and `t` such that for every finite graph `G` with
`HasTreedepthLe G d₀` that is `ε`-far from `H`-free, a single round of `Tester` of depth `t` finds
a copy of `H` in `G` with probability at least `p₀`, and `n` rounds reject with probability `> 2/3`.
-/
theorem exists_multiBfsProb_of_hasTreedepthLe_noIsolated.{u, w} {W : Type w} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hno : HasNoIsolatedVertices H)
    (he : H.edgeFinset.Nonempty) (d₀ t : ℕ) (ht : Fintype.card W ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p₀ : ℝ) (n : ℕ), 0 < p₀ ∧ p₀ ≤ 1 ∧ 0 < n ∧ (2 : ℝ) / 3 < testerRejectProbFromRound n p₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        HasTreedepthLe G d₀ → IsEpsFarSubgraphFree H ε G →
          p₀ ≤ multiBfsProb G t H.maxDegree (numNonIsolatedComponents H)
            (fun Out ↦ Nonempty (SimpleGraph.Copy H Out)) := by
  let d₁ : ℕ := max d₀ 1
  have hd₁_pos : 0 < d₁ := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right d₀ 1)
  have hE_pos : 0 < H.edgeFinset.card := he.card_pos
  have hW_pos : 0 < Fintype.card W :=
    lt_of_lt_of_le (by decide) (two_le_card_of_edgeFinset_nonempty he)
  have hdH_pos : 0 < H.maxDegree := by
    obtain ⟨e, he_mem⟩ := he
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeFinset, mem_edgeSet] at he_mem
      exact lt_of_lt_of_le ((H.degree_pos_iff_exists_adj a).mpr ⟨b, he_mem⟩)
        (H.degree_le_maxDegree a)
  let k : ℕ := numNonIsolatedComponents H
  let α₃ : ℝ := ε / ((H.edgeFinset.card : ℝ) *
    ((Fintype.card W : ℝ) ^ Fintype.card W) * ((d₁ : ℝ) ^ Fintype.card W))
  let c₀ : ℝ := α₃ / (4 * (d₁ : ℝ))
  let α₄ : ℝ := α₃ / 2
  let p₀ : ℝ := min ((min c₀ 1) ^ (k * (bfsMaxQueries H.maxDegree t + 1)) *
    (α₄ * componentDiscoveryProb H.maxDegree t) ^ k) 1
  have hα₃_pos : 0 < α₃ := by dsimp [α₃]; positivity
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hα₄_pos : 0 < α₄ := by dsimp [α₄]; positivity
  have hcomp_pos : 0 < componentDiscoveryProb H.maxDegree t :=
    componentDiscoveryProb_pos hdH_pos t
  have hp₀_pos : 0 < p₀ := by
    dsimp [p₀]
    exact lt_min (mul_pos (pow_pos (lt_min hc₀_pos zero_lt_one) _)
      (pow_pos (mul_pos hα₄_pos hcomp_pos) _)) zero_lt_one
  have hp₀_le : p₀ ≤ 1 := min_le_right _ _
  obtain ⟨n, hn_pos, hn_prob⟩ := exists_nat_two_thirds_lt_testerRejectProbFromRound hp₀_pos hp₀_le
  refine ⟨p₀, n, hp₀_pos, hp₀_le, hn_pos, hn_prob, fun {V} _ _ G _ htdG hfar ↦ ?_⟩
  have hcard_V : Fintype.card W ≤ Fintype.card V := hfar.card_le hε.le
  have hV_pos : 0 < Fintype.card V := lt_of_lt_of_le hW_pos hcard_V
  have hV_posR : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV_pos
  have htd₁ : HasTreedepthLe G d₁ := htdG.mono (le_max_left d₀ 1)
  have hdeg₁ : G.IsSubgraphDegenerate d₁ := htd₁.isSubgraphDegenerate
  obtain ⟨ℋ₁, hdisj₁, hcard₁⟩ := exists_edgeDisjoint_copies_of_isEpsFarSubgraphFree hfar he
  obtain ⟨ℋ₂, _, hcol₂, hdisj₂_imp, hcard₂⟩ := exists_uniformlyColored_subset_real ℋ₁
  have hdisj₂ : IsEdgeDisjointFamily ℋ₂ := hdisj₂_imp hdisj₁
  obtain ⟨ℋ₃, _, ⟨U₃⟩, hdisj₃_imp, hcard₃⟩ :=
    exists_uniformlyLayeredEmbedding_of_hasTreedepthLe_real hd₁_pos htd₁ hcol₂
  have hdisj₃ : IsEdgeDisjointFamily ℋ₃ := hdisj₃_imp hdisj₂
  have hcard₃_α : α₃ * (Fintype.card V : ℝ) ≤ (ℋ₃.card : ℝ) := by
    have h1 : ε * (Fintype.card V : ℝ) / (H.edgeFinset.card : ℝ) /
        ((Fintype.card W : ℝ) ^ Fintype.card W) ≤ (ℋ₂.card : ℝ) :=
      (div_le_div_of_nonneg_right hcard₁ (by positivity)).trans hcard₂
    have h2 : ε * (Fintype.card V : ℝ) / (H.edgeFinset.card : ℝ) /
        ((Fintype.card W : ℝ) ^ Fintype.card W) / ((d₁ : ℝ) ^ Fintype.card W) ≤ (ℋ₃.card : ℝ) :=
      (div_le_div_of_nonneg_right h1 (by positivity)).trans hcard₃
    have hEq : α₃ * (Fintype.card V : ℝ) = ε * (Fintype.card V : ℝ) / (H.edgeFinset.card : ℝ) /
        ((Fintype.card W : ℝ) ^ Fintype.card W) / ((d₁ : ℝ) ^ Fintype.card W) := by
      dsimp [α₃]; ring
    linarith
  obtain ⟨ℋ₄, hsub₄, hdisj₄, hcard₄, hpres₄⟩ :=
    exists_degreePreservingCopySet_of_isSubgraphDegenerate he hno hd₁_pos hdeg₁ hdisj₃ hcard₃_α
  have hcard₄' : α₄ * (Fintype.card V : ℝ) ≤ (ℋ₄.card : ℝ) := by
    dsimp [α₄]; linarith
  have hc₀_le : c₀ ≤ 1 := by
    dsimp [c₀]
    exact div_four_mul_le_one_of_isEdgeDisjointFamily he hd₁_pos hdeg₁ hV_pos hdisj₃ hcard₃_α
  have hmin_eq : min c₀ 1 = c₀ := min_eq_left hc₀_le
  have hℋ₄_ne : ℋ₄.Nonempty := by
    have hpos : (0 : ℝ) < (ℋ₄.card : ℝ) := lt_of_lt_of_le (mul_pos hα₄_pos hV_posR) hcard₄'
    exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  have hverts_pos : 0 < (copyUnionVerts ℋ₄).card := by
    obtain ⟨h₀, hh₀⟩ := hℋ₄_ne
    obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp hW_pos
    exact Finset.card_pos.mpr ⟨h₀ w₀, mem_copyUnionVerts.mpr ⟨h₀, hh₀, w₀, rfl⟩⟩
  have hverts_posR : (0 : ℝ) < ((copyUnionVerts ℋ₄).card : ℝ) := Nat.cast_pos.mpr hverts_pos
  have hverts_leR : ((copyUnionVerts ℋ₄).card : ℝ) ≤ (Fintype.card V : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_univ _)
  let U₄ : UniformlyLayeredEmbedding ℋ₄ := U₃.restrict hsub₄
  let _ : LinearOrder W := U₄.colorOrder
  have hord : U₄.IsCompatibleOrder := U₄.isCompatibleOrder_colorOrder
  have _ : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  have hk_eq : k = Fintype.card H.ConnectedComponent := by
    dsimp [k]
    rw [numNonIsolatedComponents_eq_of_hasNoIsolatedVertices hno, Fintype.card_eq_nat_card]
  let e : Fin k ≃ H.ConnectedComponent := (Fintype.equivFinOfCardEq hk_eq.symm).symm
  let E : Fin k → SimpleGraph V → Prop := fun i Out ↦
    ∃ φ : SimpleGraph.Copy (H.induce (e i).supp) Out, ∀ x : (e i).supp, ∃ h ∈ ℋ₄, φ x = h x.1
  have hE_prob : ∀ i : Fin k, α₄ * componentDiscoveryProb H.maxDegree t ≤
      randomBoundedBfsOnProb (copyUnionGraph ℋ₄) (copyUnionVerts ℋ₄) t H.maxDegree (E i) := by
    intro i
    classical
    obtain ⟨u, huC, hu_in⟩ := exists_isInnerVertex_mem_supp_of_hasNoIsolatedVertices hno (e i)
    let S₀ : Finset V := ℋ₄.image (fun h ↦ h u)
    have hS₀_sub : S₀ ⊆ copyUnionVerts ℋ₄ := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨h, hh, rfl⟩
      exact mem_copyUnionVerts.mpr ⟨h, hh, u, rfl⟩
    have hS₀_card : S₀.card = ℋ₄.card :=
      Finset.card_image_of_injOn fun h₁ hh₁ h₂ hh₂ heq ↦
        U₄.eq_of_isInnerVertex_of_apply_eq hdisj₄ hord hu_in
          (Finset.mem_coe.mp hh₁) (Finset.mem_coe.mp hh₂) heq
    have hratio : α₄ ≤ (S₀.card : ℝ) / ((copyUnionVerts ℋ₄).card : ℝ) := by
      calc α₄ = (α₄ * (Fintype.card V : ℝ)) / (Fintype.card V : ℝ) := by
            field_simp [hV_posR.ne']
        _ ≤ (ℋ₄.card : ℝ) / (Fintype.card V : ℝ) :=
            div_le_div_of_nonneg_right hcard₄' hV_posR.le
        _ ≤ (ℋ₄.card : ℝ) / ((copyUnionVerts ℋ₄).card : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hverts_posR hverts_leR
        _ = (S₀.card : ℝ) / ((copyUnionVerts ℋ₄).card : ℝ) := by rw [hS₀_card]
    have hpoint : ∀ v ∈ S₀, componentDiscoveryProb H.maxDegree t ≤
        bfsStateProb (copyUnionGraph ℋ₄) t H.maxDegree (bfsInitState v)
          (fun st ↦ E i (bfsOutputGraph st)) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨h₀, hh₀, rfl⟩
      exact bfsStateProb_component_discovery_ge U₄ hdisj₄ hord hu_in huC hh₀
        ((Fintype.card_subtype_le _).trans ht)
    have hbfs := le_randomBoundedBfsOnProb_of_subset (copyUnionGraph ℋ₄) t H.maxDegree (E i)
      hS₀_sub hpoint
    exact (mul_le_mul_of_nonneg_right hratio hcomp_pos.le).trans hbfs
  have hprod : (α₄ * componentDiscoveryProb H.maxDegree t) ^ k ≤
      multiBfsOnProb (copyUnionGraph ℋ₄) (copyUnionVerts ℋ₄) t H.maxDegree k ⊥
        (fun Out ↦ Nonempty (SimpleGraph.Copy H Out)) := by
    have hle_prod : (α₄ * componentDiscoveryProb H.maxDegree t) ^ k ≤
        ∏ i : Fin k, randomBoundedBfsOnProb (copyUnionGraph ℋ₄) (copyUnionVerts ℋ₄)
          t H.maxDegree (E i) := by
      calc (α₄ * componentDiscoveryProb H.maxDegree t) ^ k
          = ∏ _i : Fin k, (α₄ * componentDiscoveryProb H.maxDegree t) := by
            simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ i : Fin k, randomBoundedBfsOnProb (copyUnionGraph ℋ₄) (copyUnionVerts ℋ₄)
              t H.maxDegree (E i) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg hα₄_pos.le hcomp_pos.le)
              (fun i _ ↦ hE_prob i)
    refine hle_prod.trans (prod_le_multiBfsOnProb_of_mono (copyUnionGraph ℋ₄)
      (copyUnionVerts ℋ₄) t H.maxDegree k ⊥ (fun _ _ hle ⟨φ⟩ ↦ ⟨copyOfLE hle φ⟩) ?_)
    intro Out hOut
    exact copy_of_compatible_components U₄ e Out hOut le_rfl
  obtain ⟨hdeg₄, hS₄⟩ := isDegreePreservingCopySet_iff.mp hpres₄
  have hsubG : IsDegreePreservingSubgraph G (copyUnionGraph ℋ₄) (copyUnionVerts ℋ₄) c₀ :=
    isDegreePreservingSubgraph_iff.mpr
      ⟨copyUnionGraph_le ℋ₄, hdeg₄, hS₄, fun _ _ hadj ↦ copyUnionGraph_adj_mem_copyUnionVerts hadj⟩
  have hmulti := mul_multiBfsOnProb_le_of_isDegreePreservingSubgraph hsubG hc₀_pos hc₀_le
    t H.maxDegree k ⊥ (fun Out ↦ Nonempty (SimpleGraph.Copy H Out))
  rw [← multiBfsProb_def] at hmulti
  have hlower : (min c₀ 1) ^ (k * (bfsMaxQueries H.maxDegree t + 1)) *
      (α₄ * componentDiscoveryProb H.maxDegree t) ^ k ≤
      multiBfsProb G t H.maxDegree k (fun Out ↦ Nonempty (SimpleGraph.Copy H Out)) := by
    rw [hmin_eq]
    exact (mul_le_mul_of_nonneg_left hprod (pow_nonneg hc₀_pos.le _)).trans hmulti
  exact (min_le_left _ _).trans hlower

/-- **Theorem 4.16 (`lem:testing_H_freeness_treedepth`, `4-td-algorithm.tex:427-476`)**:
for any finite graph `H` and any graph class `𝒞` of treedepth at most `d₀`, `H`-freeness is
testable with constant query complexity and one-sided error in the random neighbor model on `𝒞`.
-/
theorem isSubgraphFreeTestableOnClass_of_isTreedepthAtMostClass.{u, w}
    {𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} {d₀ : ℕ} (h𝒞 : IsTreedepthAtMostClass 𝒞 d₀)
    {W : Type w} [Finite W] (H : SimpleGraph W) :
    IsSubgraphFreeTestableOnClass H 𝒞 := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  refine isSubgraphFreeTestableOnClass_of_exists_testerRejectProb H 𝒞 fun ε hε ↦ ?_
  by_cases he : H.edgeFinset.Nonempty
  · let H' := nonIsolatedSubgraph H
    obtain ⟨p₀, n, _, _, _, hn_prob, hp₀⟩ := exists_multiBfsProb_of_hasTreedepthLe_noIsolated.{u, w}
      H' (hasNoIsolatedVertices_nonIsolatedSubgraph H) (edgeFinset_nonempty_nonIsolatedSubgraph he)
      d₀ (Fintype.card (nonIsolatedVerts H)) le_rfl hε
    refine ⟨n, fun V _ _ G _ hG hfar ↦ ?_⟩
    have hcard : Fintype.card W ≤ Fintype.card V := hfar.card_le hε.le
    have hfar' : IsEpsFarSubgraphFree H' ε G := hfar.nonIsolatedSubgraph hcard
    have hcard' : ¬ Fintype.card V < Fintype.card (nonIsolatedVerts H) :=
      not_lt_of_ge ((Fintype.card_subtype_le _).trans hcard)
    have hp_G : p₀ ≤ testerSingleRoundProb H' G := by
      rw [testerSingleRoundProb_def]; exact hp₀ G (isTreedepthAtMostClass_iff.mp h𝒞 G hG) hfar'
    have hrej' : (2 : ℝ) / 3 ≤ testerRejectProb n H' G := by
      rw [testerRejectProb_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hcard' h)]
      exact hn_prob.le.trans
        (testerRejectProbFromRound_mono (testerSingleRoundProb_le_one H' G) hp_G)
    exact hrej'.trans (testerRejectProb_nonIsolatedSubgraph_le hcard n)
  · exact ⟨1, fun V _ _ G _ _ hfar ↦
      two_thirds_le_testerRejectProb_one_of_not_edgeFinset_nonempty he hε hfar⟩

/-- **Theorem 4.16 for bounded-treedepth classes (`4-td-algorithm.tex:427-432`)**:
if `𝒞` has bounded treedepth, then `H`-freeness is one-sided constant-query testable on `𝒞`. -/
theorem isSubgraphFreeTestableOnClass_of_isBoundedTreedepthClass.{u, w}
    {𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} (h𝒞 : IsBoundedTreedepthClass 𝒞)
    {W : Type w} [Finite W] (H : SimpleGraph W) :
    IsSubgraphFreeTestableOnClass H 𝒞 :=
  let ⟨_, hd₀⟩ := isBoundedTreedepthClass_iff.mp h𝒞
  isSubgraphFreeTestableOnClass_of_isTreedepthAtMostClass hd₀ H

end BoundedTreedepthTestability

/-! ### 3. Corollary 3.5, Lemma 3.7, Theorem 3.8, and Finite-Family Corollaries -/

section BoundedExpansionTestability

/-- **Corollary 3.5 (`cor:sec31`, `3-graph-version.tex:99-127`)**: for any graph `H` with at
least one edge and no isolated vertices, positive degeneracy bound `d > 0`, proximity parameter
`ε > 0`, and positive iteration count `n > 0`, there exists `n' > 0` depending only on `ε`, `H`,
`d`, and `n` such that every `d`-subgraph-degenerate graph `G` that is `ε`-far from being `H`-free
admits an edge-disjoint family `ℋ` of at least `ε |V(G)| / (2 |E(H)|)` copies of `H` in `G` for
which `testerRejectProb n H (activeCopyUnionGraph ℋ) ≥ 2 / 3` implies
`testerRejectProb n' H G ≥ 2 / 3`. -/
theorem exists_copySet_testerRejectProb_of_isSubgraphDegenerate.{u, w}
    {W : Type w} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (he : H.edgeFinset.Nonempty) (hno : HasNoIsolatedVertices H)
    {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n) :
    ∃ n' : ℕ, 0 < n' ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
        G.IsSubgraphDegenerate d → IsEpsFarSubgraphFree H ε G →
          ∃ ℋ : Finset (SimpleGraph.Copy H G),
            IsEdgeDisjointFamily ℋ ∧
            ε * (Fintype.card V : ℝ) / (2 * (H.edgeFinset.card : ℝ)) ≤ (ℋ.card : ℝ) ∧
            ((2 : ℝ) / 3 ≤ testerRejectProb n H (activeCopyUnionGraph ℋ) →
              (2 : ℝ) / 3 ≤ testerRejectProb n' H G) := by
  have hE_pos : (0 : ℝ) < (H.edgeFinset.card : ℝ) := Nat.cast_pos.mpr he.card_pos
  have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let c : ℝ := ε / (4 * (d : ℝ) * (H.edgeFinset.card : ℝ))
  let c₀ : ℝ := min c 1
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc₀_pos : 0 < c₀ := lt_min hc_pos zero_lt_one
  have hc₀_le : c₀ ≤ 1 := min_le_right _ _
  let q : ℝ := ((c₀ ^ (numNonIsolatedComponents H *
    (bfsMaxQueries H.maxDegree (Fintype.card W) + 1))) ^ n) * ((2 : ℝ) / 3)
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq_le : q ≤ 1 := by
    dsimp [q]
    have hpow : (c₀ ^ (numNonIsolatedComponents H *
        (bfsMaxQueries H.maxDegree (Fintype.card W) + 1))) ^ n ≤ 1 :=
      pow_le_one₀ (pow_nonneg hc₀_pos.le _) (pow_le_one₀ hc₀_pos.le hc₀_le)
    nlinarith
  obtain ⟨m, hm_pos, hm_prob⟩ := exists_nat_two_thirds_lt_testerRejectProbFromRound hq_pos hq_le
  refine ⟨n * m, Nat.mul_pos hn hm_pos, fun {V} _ _ {G} _ hdeg hfar ↦ ?_⟩
  obtain ⟨ℋ, hdisj, hcard, hpres, hc_le, _⟩ :=
    exists_degreePreservingCopySet_of_isEpsFarSubgraphFree he hno hd hdeg hfar
  refine ⟨ℋ, hdisj, hcard, fun hrej ↦ ?_⟩
  have hcard_act : Fintype.card W ≤ (copyUnionVerts ℋ).card := by
    by_contra hlt
    rw [not_le, ← Fintype.card_coe] at hlt
    rw [testerRejectProb_def, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hlt)] at hrej
    norm_num at hrej
  have hmin : c₀ = c := min_eq_left hc_le
  have hlift := testerRejectProb_activeCopyUnionGraph_le hpres hc_pos hc_le hno hcard_act n
  have hq_le_G : q ≤ testerRejectProb n H G := by
    calc q = (c ^ (numNonIsolatedComponents H *
            (bfsMaxQueries H.maxDegree (Fintype.card W) + 1))) ^ n * ((2 : ℝ) / 3) := by
          dsimp [q]; rw [hmin]
      _ ≤ (c ^ (numNonIsolatedComponents H *
            (bfsMaxQueries H.maxDegree (Fintype.card W) + 1))) ^ n *
            testerRejectProb n H (activeCopyUnionGraph ℋ) :=
          mul_le_mul_of_nonneg_left hrej (pow_nonneg (pow_nonneg hc_pos.le _) _)
      _ ≤ testerRejectProb n H G := hlift
  rw [testerRejectProb_mul]
  exact hm_prob.le.trans (testerRejectProbFromRound_mono (testerRejectProb_le_one n H G) hq_le_G)

/-- Degeneracy formulation (`G.IsDegenerate d`) of Corollary 3.5
(`3-graph-version.tex:99-127`). -/
theorem exists_copySet_testerRejectProb_of_isDegenerate.{u, w}
    {W : Type w} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (he : H.edgeFinset.Nonempty) (hno : HasNoIsolatedVertices H)
    {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n) :
    ∃ n' : ℕ, 0 < n' ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
        G.IsDegenerate d → IsEpsFarSubgraphFree H ε G →
          ∃ ℋ : Finset (SimpleGraph.Copy H G),
            IsEdgeDisjointFamily ℋ ∧
            ε * (Fintype.card V : ℝ) / (2 * (H.edgeFinset.card : ℝ)) ≤ (ℋ.card : ℝ) ∧
            ((2 : ℝ) / 3 ≤ testerRejectProb n H (activeCopyUnionGraph ℋ) →
              (2 : ℝ) / 3 ≤ testerRejectProb n' H G) := by
  obtain ⟨n', hn', hforall⟩ :=
    exists_copySet_testerRejectProb_of_isSubgraphDegenerate.{u, w} H he hno hd hε hn
  exact ⟨n', hn', fun hdeg hfar ↦ hforall hdeg.isSubgraphDegenerate hfar⟩

/-- Quantitative coloring-based form of **Lemma 3.7 (`lem:reduction_tree-depth`,
`3-graph-version.tex:167-184`)** for a fixed `|V(H)|`-treedepth coloring bound `ℓ > 0`. -/
theorem exists_treedepth_le_testerRejectProb_of_admitsPTreedepthColoring.{u, w}
    {W : Type w} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (he : H.edgeFinset.Nonempty) (hno : HasNoIsolatedVertices H)
    {ℓ : ℕ} (hℓ : 0 < ℓ) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n) :
    ∃ n' : ℕ, 0 < n' ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
        AdmitsPTreedepthColoring G (Fintype.card W) ℓ → IsEpsFarSubgraphFree H ε G →
          ∃ ℋ₃ : Finset (SimpleGraph.Copy H G),
            IsEdgeDisjointFamily ℋ₃ ∧
            HasTreedepthLe (activeCopyUnionGraph ℋ₃) (Fintype.card W) ∧
            treedepth (activeCopyUnionGraph ℋ₃) ≤ Fintype.card W ∧
            treedepth (copyUnionGraph ℋ₃) ≤ Fintype.card W ∧
            IsEpsFarSubgraphFree H (ε / (4 * (H.edgeFinset.card : ℝ) * (ℓ : ℝ) ^ Fintype.card W))
              (activeCopyUnionGraph ℋ₃) ∧
            ((2 : ℝ) / 3 ≤ testerRejectProb n H (activeCopyUnionGraph ℋ₃) →
              (2 : ℝ) / 3 ≤ testerRejectProb n' H G) := by
  have hE_pos : (0 : ℝ) < (H.edgeFinset.card : ℝ) := Nat.cast_pos.mpr he.card_pos
  have hℓ_posR : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  let c : ℝ := ε / (4 * ((2 * ℓ ^ 2 : ℕ) : ℝ) * (H.edgeFinset.card : ℝ) *
    (ℓ : ℝ) ^ Fintype.card W)
  let c₀ : ℝ := min c 1
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc₀_pos : 0 < c₀ := lt_min hc_pos zero_lt_one
  have hc₀_le : c₀ ≤ 1 := min_le_right _ _
  let q : ℝ := ((c₀ ^ (numNonIsolatedComponents H *
    (bfsMaxQueries H.maxDegree (Fintype.card W) + 1))) ^ n) * ((2 : ℝ) / 3)
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq_le : q ≤ 1 := by
    dsimp [q]
    have hpow : (c₀ ^ (numNonIsolatedComponents H *
        (bfsMaxQueries H.maxDegree (Fintype.card W) + 1))) ^ n ≤ 1 :=
      pow_le_one₀ (pow_nonneg hc₀_pos.le _) (pow_le_one₀ hc₀_pos.le hc₀_le)
    nlinarith
  obtain ⟨m, hm_pos, hm_prob⟩ := exists_nat_two_thirds_lt_testerRejectProbFromRound hq_pos hq_le
  refine ⟨n * m, Nat.mul_pos hn hm_pos, fun {V} _ _ {G} _ hcol hfar ↦ ?_⟩
  obtain ⟨ℋ₃, hdisj₃, hHasTd, htd_act, htd_full, _, hpres₃, hc_le, hfar₃⟩ :=
    exists_treedepth_le_and_degreePreservingCopySet_of_admitsPTreedepthColoring he hno hcol hfar
  have hW_pos : 0 < Fintype.card W :=
    lt_of_lt_of_le (by decide) (two_le_card_of_edgeFinset_nonempty he)
  have hV_pos : 0 < Fintype.card V := lt_of_lt_of_le hW_pos (hfar.card_le hε.le)
  refine ⟨ℋ₃, hdisj₃, hHasTd, htd_act, htd_full, hfar₃ hε hV_pos, fun hrej ↦ ?_⟩
  have hcard_act : Fintype.card W ≤ (copyUnionVerts ℋ₃).card := by
    by_contra hlt
    rw [not_le, ← Fintype.card_coe] at hlt
    rw [testerRejectProb_def, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hlt)] at hrej
    norm_num at hrej
  have hmin : c₀ = c := min_eq_left hc_le
  have hlift := testerRejectProb_activeCopyUnionGraph_le hpres₃ hc_pos hc_le hno hcard_act n
  have hq_le_G : q ≤ testerRejectProb n H G := by
    calc q = (c ^ (numNonIsolatedComponents H *
            (bfsMaxQueries H.maxDegree (Fintype.card W) + 1))) ^ n * ((2 : ℝ) / 3) := by
          dsimp [q]; rw [hmin]
      _ ≤ (c ^ (numNonIsolatedComponents H *
            (bfsMaxQueries H.maxDegree (Fintype.card W) + 1))) ^ n *
            testerRejectProb n H (activeCopyUnionGraph ℋ₃) :=
          mul_le_mul_of_nonneg_left hrej (pow_nonneg (pow_nonneg hc_pos.le _) _)
      _ ≤ testerRejectProb n H G := hlift
  rw [testerRejectProb_mul]
  exact hm_prob.le.trans (testerRejectProbFromRound_mono (testerRejectProb_le_one n H G) hq_le_G)

/-- **Lemma 3.7 (`lem:reduction_tree-depth`, `3-graph-version.tex:167-184`)**:
for any bounded-expansion class `𝒞`, graph `H` with at least one edge and no isolated vertices,
proximity parameter `ε > 0`, and positive iteration count `n > 0`, there exists `n' > 0`
depending only on `𝒞`, `ε`, `H`, and `n` such that every `G ∈ 𝒞` that is `ε`-far from being
`H`-free admits an edge-disjoint copy family `ℋ` with bounded treedepth `≤ |V(H)|` where
`testerRejectProb n H (activeCopyUnionGraph ℋ) ≥ 2 / 3` implies `testerRejectProb n' H G ≥ 2 / 3`.
-/
theorem exists_treedepth_le_testerRejectProb_of_isBoundedExpansionClass.{u, w}
    {𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} (h𝒞 : IsBoundedExpansionClass 𝒞)
    {W : Type w} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (he : H.edgeFinset.Nonempty) (hno : HasNoIsolatedVertices H) {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (hn : 0 < n) :
    ∃ (ℓ n' : ℕ), 0 < ℓ ∧ 0 < n' ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
        𝒞 G → IsEpsFarSubgraphFree H ε G →
          ∃ ℋ : Finset (SimpleGraph.Copy H G),
            IsEdgeDisjointFamily ℋ ∧
            HasTreedepthLe (activeCopyUnionGraph ℋ) (Fintype.card W) ∧
            treedepth (activeCopyUnionGraph ℋ) ≤ Fintype.card W ∧
            treedepth (copyUnionGraph ℋ) ≤ Fintype.card W ∧
            IsEpsFarSubgraphFree H (ε / (4 * (H.edgeFinset.card : ℝ) * (ℓ : ℝ) ^ Fintype.card W))
              (activeCopyUnionGraph ℋ) ∧
            ((2 : ℝ) / 3 ≤ testerRejectProb n H (activeCopyUnionGraph ℋ) →
              (2 : ℝ) / 3 ≤ testerRejectProb n' H G) := by
  obtain ⟨f, hf⟩ := isBoundedExpansionClass_iff.mp h𝒞
  let ℓ : ℕ := max (f (Fintype.card W)) 1
  have hℓ : 0 < ℓ := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  obtain ⟨n', hn', hforall⟩ :=
    exists_treedepth_le_testerRejectProb_of_admitsPTreedepthColoring.{u, w} H he hno hℓ hε hn
  refine ⟨ℓ, n', hℓ, hn', fun {V} _ _ {G} _ hG hfar ↦ ?_⟩
  exact hforall ((hf G (Fintype.card W) hG).mono_colors (le_max_left _ _)) hfar

/-- **Theorem 3.8 (`lem:testing_H_freeness`, `3-graph-version.tex:189-200`)**:
for any graph class `𝒞` of bounded expansion and any finite graph `H`, the property of being
`H`-free is testable in the random neighbor model on graphs of `𝒞` with constant query complexity
and one-sided error. -/
theorem isSubgraphFreeTestableOnClass_of_isBoundedExpansionClass.{u, w}
    {𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} (h𝒞 : IsBoundedExpansionClass 𝒞)
    {W : Type w} [Finite W] (H : SimpleGraph W) :
    IsSubgraphFreeTestableOnClass H 𝒞 := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  refine isSubgraphFreeTestableOnClass_of_exists_testerRejectProb H 𝒞 fun ε hε ↦ ?_
  by_cases he : H.edgeFinset.Nonempty
  · let H' := nonIsolatedSubgraph H
    have hno' : HasNoIsolatedVertices H' := hasNoIsolatedVertices_nonIsolatedSubgraph H
    have he' : H'.edgeFinset.Nonempty := edgeFinset_nonempty_nonIsolatedSubgraph he
    obtain ⟨f, hf⟩ := isBoundedExpansionClass_iff.mp h𝒞
    let ℓ : ℕ := max (f (Fintype.card (nonIsolatedVerts H))) 1
    have hℓ_pos : 0 < ℓ := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    have hE'_pos : (0 : ℝ) < (H'.edgeFinset.card : ℝ) := Nat.cast_pos.mpr he'.card_pos
    have hℓ_posR : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ_pos
    let ε' : ℝ := ε / (4 * (H'.edgeFinset.card : ℝ) * (ℓ : ℝ) ^ Fintype.card (nonIsolatedVerts H))
    have hε' : 0 < ε' := by dsimp [ε']; positivity
    obtain ⟨_, n, _, _, hn_pos, hn_prob, hp₀⟩ :=
      exists_multiBfsProb_of_hasTreedepthLe_noIsolated.{u, w} H' hno' he'
        (Fintype.card (nonIsolatedVerts H)) (Fintype.card (nonIsolatedVerts H)) le_rfl hε'
    obtain ⟨n', _, hred⟩ :=
      exists_treedepth_le_testerRejectProb_of_admitsPTreedepthColoring.{u, w}
        H' he' hno' hℓ_pos hε hn_pos
    refine ⟨n', fun V _ _ G _ hG hfar ↦ ?_⟩
    have hcard : Fintype.card W ≤ Fintype.card V := hfar.card_le hε.le
    have hfar' : IsEpsFarSubgraphFree H' ε G := hfar.nonIsolatedSubgraph hcard
    have hcol' : AdmitsPTreedepthColoring G (Fintype.card (nonIsolatedVerts H)) ℓ :=
      (hf G (Fintype.card (nonIsolatedVerts H)) hG).mono_colors (le_max_left _ _)
    obtain ⟨ℋ, _, hHasTd, _, _, hfar_act, hlift⟩ := hred hcol' hfar'
    have hcard_act : Fintype.card (nonIsolatedVerts H) ≤ Fintype.card (copyUnionVerts ℋ) :=
      hfar_act.card_le hε'.le
    have hrej_act : (2 : ℝ) / 3 ≤ testerRejectProb n H' (activeCopyUnionGraph ℋ) := by
      rw [testerRejectProb_def, ite_eq_right_iff.mpr fun h ↦
        False.elim ((not_lt_of_ge hcard_act) h)]
      exact hn_prob.le.trans (testerRejectProbFromRound_mono (testerSingleRoundProb_le_one _ _)
        (by rw [testerSingleRoundProb_def]; exact hp₀ (activeCopyUnionGraph ℋ) hHasTd hfar_act))
    exact (hlift hrej_act).trans (testerRejectProb_nonIsolatedSubgraph_le hcard n')
  · exact ⟨1, fun V _ _ G _ _ hfar ↦
      two_thirds_le_testerRejectProb_one_of_not_edgeFinset_nonempty he hε hfar⟩

/-- Finite-family corollary (`prop:H-Hh` + Theorem 4.16, `1-intro.tex:41`, `2-prelim.tex:108-115`):
for any class `𝒞` of treedepth at most `d₀` and any finite family of graphs `ℍ = {H i}_{i ∈ I}`,
`ℍ`-freeness is one-sided constant-query testable on `𝒞`. -/
theorem isFamilySubgraphFreeTestableOnClass_of_isTreedepthAtMostClass.{u, w}
    {𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} {d₀ : ℕ} (h𝒞 : IsTreedepthAtMostClass 𝒞 d₀)
    {ι : Type*} (I : Finset ι) {W : ι → Type w} (H : ∀ i, SimpleGraph (W i))
    [∀ i, Finite (W i)] :
    IsFamilySubgraphFreeTestableOnClass I H 𝒞 :=
  isFamilySubgraphFreeTestableOnClass_of_forall I H 𝒞 fun i _ ↦
    isSubgraphFreeTestableOnClass_of_isTreedepthAtMostClass h𝒞 (H i)

/-- Finite-family corollary (`prop:H-Hh` + Theorem 4.16) for bounded-treedepth classes. -/
theorem isFamilySubgraphFreeTestableOnClass_of_isBoundedTreedepthClass.{u, w}
    {𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} (h𝒞 : IsBoundedTreedepthClass 𝒞)
    {ι : Type*} (I : Finset ι) {W : ι → Type w} (H : ∀ i, SimpleGraph (W i))
    [∀ i, Finite (W i)] :
    IsFamilySubgraphFreeTestableOnClass I H 𝒞 :=
  isFamilySubgraphFreeTestableOnClass_of_forall I H 𝒞 fun i _ ↦
    isSubgraphFreeTestableOnClass_of_isBoundedTreedepthClass h𝒞 (H i)

/-- **Main finite-family theorem (`1-intro.tex:41`, `2-prelim.tex:108-115`, Theorem 3.8)**:
for any graph class `𝒞` of bounded expansion and any finite family `ℍ = {H i}_{i ∈ I}`,
`ℍ`-freeness is testable in the random neighbor model on `𝒞` with constant query complexity and
one-sided error. -/
theorem isFamilySubgraphFreeTestableOnClass_of_isBoundedExpansionClass.{u, w}
    {𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} (h𝒞 : IsBoundedExpansionClass 𝒞)
    {ι : Type*} (I : Finset ι) {W : ι → Type w} (H : ∀ i, SimpleGraph (W i))
    [∀ i, Finite (W i)] :
    IsFamilySubgraphFreeTestableOnClass I H 𝒞 :=
  isFamilySubgraphFreeTestableOnClass_of_forall I H 𝒞 fun i _ ↦
    isSubgraphFreeTestableOnClass_of_isBoundedExpansionClass h𝒞 (H i)

end BoundedExpansionTestability

/-! ### 4. Joint Non-Vacuity Witness on the $P_5$ Diamond-Chain Family -/

section NonVacuityWitness

private lemma p5DiamondGraph_isEpsFar :
    IsEpsFar p5Graph.Free ((1 : ℝ) / 7) (p5DiamondGraph 2) := by
  classical
  rw [isEpsFar_free_iff_isEpsFarSubgraphFree, isEpsFarSubgraphFree_iff]
  intro F hF
  have hcardV : Fintype.card (P5DiamondVert 2) = 7 := by decide
  rw [hcardV] at hF
  have hF1_real : (F.card : ℝ) ≤ (1 : ℝ) := by linarith
  have hF1 : F.card ≤ 1 := by exact_mod_cast hF1_real
  have hdisj :
      Disjoint (copyEdgeFinset (p5DiamondCopy 2 0)) (copyEdgeFinset (p5DiamondCopy 2 1)) := by
    rw [Finset.disjoint_left]
    intro e he₀ he₁
    rw [mem_copyEdgeFinset] at he₀ he₁
    rcases he₀ with ⟨e₀, he₀, rfl⟩
    rcases he₁ with ⟨e₁, he₁, heq⟩
    induction e₀ using Sym2.ind with
    | _ a₀ b₀ =>
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        rw [mem_edgeFinset, mem_edgeSet] at he₀ he₁
        rw [copyEdgeEmbedding_mk, copyEdgeEmbedding_mk, Sym2.eq_iff] at heq
        have hodd : (a₀ = 1 ∨ a₀ = 3) ∨ (b₀ = 1 ∨ b₀ = 3) := by
          fin_cases a₀ <;> fin_cases b₀ <;> revert he₀ <;> decide
        have hc : ∀ {x y : Fin 5} {i j : Fin 2},
            p5DiamondCopy 2 i x = p5DiamondCopy 2 j y → x = y := fun h ↦ by
          simpa only [p5DiamondColor_recombinedCopy] using congrArg (p5DiamondColor 2) h
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain rfl := hc h1; obtain rfl := hc h2
          rcases hodd with (rfl | rfl) | (rfl | rfl) <;> first
            | (simp only [p5DiamondRecombinedCopy_one] at h1
               exact absurd (Sum.inl.inj (Sum.inr.inj h1)) (by decide))
            | (simp only [p5DiamondRecombinedCopy_three] at h1
               exact absurd (Sum.inr.inj (Sum.inr.inj h1)) (by decide))
            | (simp only [p5DiamondRecombinedCopy_one] at h2
               exact absurd (Sum.inl.inj (Sum.inr.inj h2)) (by decide))
            | (simp only [p5DiamondRecombinedCopy_three] at h2
               exact absurd (Sum.inr.inj (Sum.inr.inj h2)) (by decide))
        · obtain rfl := hc h1; obtain rfl := hc h2
          rcases hodd with (rfl | rfl) | (rfl | rfl) <;> first
            | (simp only [p5DiamondRecombinedCopy_one] at h2
               exact absurd (Sum.inl.inj (Sum.inr.inj h2)) (by decide))
            | (simp only [p5DiamondRecombinedCopy_three] at h2
               exact absurd (Sum.inr.inj (Sum.inr.inj h2)) (by decide))
            | (simp only [p5DiamondRecombinedCopy_one] at h1
               exact absurd (Sum.inl.inj (Sum.inr.inj h1)) (by decide))
            | (simp only [p5DiamondRecombinedCopy_three] at h1
               exact absurd (Sum.inr.inj (Sum.inr.inj h1)) (by decide))
  have hex : ∃ i : Fin 2, Disjoint (copyEdgeFinset (p5DiamondCopy 2 i)) F := by
    by_contra hnot
    push Not at hnot
    obtain ⟨e₀, he₀P, he₀F⟩ := Finset.not_disjoint_iff.mp (hnot 0)
    obtain ⟨e₁, he₁P, he₁F⟩ := Finset.not_disjoint_iff.mp (hnot 1)
    have hne : e₀ ≠ e₁ := fun heq ↦
      Finset.disjoint_left.mp hdisj he₀P (heq ▸ he₁P)
    have h2 : 2 ≤ F.card :=
      Finset.one_lt_card.mpr ⟨e₀, he₀F, e₁, he₁F, hne⟩
    omega
  obtain ⟨i, hdisjF⟩ := hex
  rw [not_free]
  refine ⟨copyLiftOfSubset (p5DiamondCopy 2 i) fun {a b} hadj ↦ ?_⟩
  rw [deleteEdges_adj, Finset.mem_coe]
  refine ⟨(p5DiamondCopy 2 i).toHom.map_adj hadj, fun hmem ↦ ?_⟩
  exact Finset.disjoint_left.mp hdisjF
    ((mk_mem_copyEdgeFinset_iff (p5DiamondCopy 2 i)).mpr hadj) hmem

/-- **Joint non-vacuity and positive/negative tester check**: the class `𝒞` of finite graphs with
treedepth at most `5` simultaneously satisfies `IsTreedepthAtMostClass 𝒞 5`,
`IsBoundedTreedepthClass 𝒞`, `IsBoundedExpansionClass 𝒞`, `IsBoundedDegeneracyClass 𝒞`, and
`IsSubgraphFreeTestableOnClass p5Graph 𝒞`; moreover, at `ε = 1 / 7`, the concrete bounded-query
tester for `p5Graph` on `𝒞` accepts `(⊥ : SimpleGraph (P5DiamondVert 2))` with probability `1` and
rejects the `1/7`-far member `p5DiamondGraph 2` with probability at least `2 / 3`. -/
theorem p5DiamondGraph_joint_nonvacuity :
    let 𝒞 : ∀ ⦃V : Type⦄, SimpleGraph V → Prop :=
      fun ⦃V⦄ G ↦ ∃ _ : Finite V, G.HasTreedepthLe 5
    IsTreedepthAtMostClass 𝒞 5 ∧
    IsBoundedTreedepthClass 𝒞 ∧
    IsBoundedExpansionClass 𝒞 ∧
    IsBoundedDegeneracyClass 𝒞 ∧
    IsSubgraphFreeTestableOnClass p5Graph 𝒞 ∧
    (p5DiamondGraph 2).HasTreedepthLe 5 ∧
    IsEpsFar p5Graph.Free ((1 : ℝ) / 7) (p5DiamondGraph 2) ∧
    ∃ (Q : ℕ) (tester : ∀ (V : Type) [Fintype V] [DecidableEq V], RandomNeighborAlg V)
      (_ : DecidableRel (p5DiamondGraph 2).Adj),
      (∀ (V : Type) [Fintype V] [DecidableEq V], (tester V).queryCount ≤ Q) ∧
      (tester (P5DiamondVert 2)).acceptProb (⊥ : SimpleGraph (P5DiamondVert 2)) = 1 ∧
      (2 : ℝ) / 3 ≤ (tester (P5DiamondVert 2)).rejectProb (p5DiamondGraph 2) := by
  classical
  intro 𝒞
  have htd5 : IsTreedepthAtMostClass 𝒞 5 := isTreedepthAtMostClass_iff.mpr fun _ _ _ ⟨_, hG⟩ ↦ hG
  obtain ⟨hbt, hbe, hbd⟩ := isBoundedTreedepthClass_hasTreedepthLe 5
  have htest : IsSubgraphFreeTestableOnClass p5Graph 𝒞 :=
    isSubgraphFreeTestableOnClass_of_isTreedepthAtMostClass htd5 p5Graph
  have htest' := htest
  rw [isSubgraphFreeTestableOnClass_def, isOneSidedConstantQueryTestableOnClass_iff] at htest'
  obtain ⟨Q, tester, hQ, hprop⟩ := htest' (1 / 7) (by norm_num)
  have hbot_td : (⊥ : SimpleGraph (P5DiamondVert 2)).HasTreedepthLe 5 :=
    (treedepth_le_iff.mp (treedepth_le_one_iff_eq_bot.mpr rfl)).mono (by decide)
  have hbot_free : p5Graph.Free (⊥ : SimpleGraph (P5DiamondVert 2)) :=
    free_bot (edgeFinset_nonempty.mp ⟨s(0, 1), by simp⟩)
  have hp5_td : (p5DiamondGraph 2).HasTreedepthLe 5 := hasTreedepthLe_p5DiamondGraph 2
  have hp5_far : IsEpsFar p5Graph.Free ((1 : ℝ) / 7) (p5DiamondGraph 2) := p5DiamondGraph_isEpsFar
  exact ⟨htd5, hbt, hbe, hbd, htest, hp5_td, hp5_far,
    Q, tester, inferInstance, hQ,
    (hprop _ _ ⟨inferInstance, hbot_td⟩).1 hbot_free,
    (hprop _ _ ⟨inferInstance, hp5_td⟩).2 hp5_far⟩

end NonVacuityWitness

end Papers.arxiv_2511_10230
