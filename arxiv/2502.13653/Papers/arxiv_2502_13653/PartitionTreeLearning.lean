module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Fotakis, Andreas Kalavas, Ioannis
   Psarros, "A Query-Driven Approach to Space-Efficient Range Searching", arXiv:2502.13653,
   https://arxiv.org/abs/2502.13653. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph
public import CslibFrontier.MachineLearning.PACLearning.VCDimension
public import Papers.arxiv_2502_13653.Defs
public import Papers.arxiv_2502_13653.PartitionTree
public import Papers.arxiv_2502_13653.RelativeApprox
public import Papers.arxiv_2502_13653.VCDimBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 2): Sample Complexity and MST Learning of Partition Trees

This module formalizes the statistical and algorithmic results of Section 3 (`\label{sec3}`,
`main.tex:250-298`) and Appendix C (`main.tex:702-785`) of *A Query-Driven Approach to
Space-Efficient Range Searching* (`arXiv:2502.13653`):

- **Lemma 3.4**: `spanningTreesPreserved` — with
  `m ≥ spanningTreeSampleSize n D δ` (`O(n (D log(2n) + log(2/δ)))`, matching `main.tex:715`),
  with probability `≥ 1 - δ`, the empirical stabbing number of every spanning tree `Φ` lies in
  `[(5/8) E[σ(Φ, q)] - 3/8, (11/8) E[σ(Φ, q)] + 3/8]`.
- **Theorem 3.5**: `empiricalPartitionTree`,
  `samplingComplexity_partitionTree`, and `samplingComplexity_partitionTree_log` — computing
  Kruskal's empirical MST (`Cslib.Algorithms.Lean.Kruskal.kruskalGraph`, built from `≤ n² m`
  edge-query evaluations) and converting it to a linear-size balanced binary partition tree
  `T̃ = empiricalPartitionTree rangeSet S` yields `E[ζ(T̃, q)] ≤ 28 log n · E[ζ(T, q)]` (for
  `n ≥ 2`) simultaneously over all valid partition trees `T`, with probability `≥ 1 - δ` over `S`.
- **Formalization-note witness**: `spanningTreesPreserved_literal_counterexample` — refutes the
  literal `O(n (D + log(1/δ)))` statement in `main.tex:256` (missing the `log n` factor present
  in the proof at `main.tex:715`) via a balls-into-bins second-moment argument on star trees over
  a countably infinite query support `ℕ` with dual VC dimension `D = 1`.

## Main results

- `Papers.arxiv_2502_13653.card_le_of_setShatters_edgeStabbing`
- `Papers.arxiv_2502_13653.spanningTreesPreserved`
- `Papers.arxiv_2502_13653.empiricalPartitionTree`
- `Papers.arxiv_2502_13653.samplingComplexity_partitionTree`
- `Papers.arxiv_2502_13653.samplingComplexity_partitionTree_log`
- `Papers.arxiv_2502_13653.spanningTreesPreserved_literal_counterexample`
-/

public section

open Cslib.MachineLearning.PACLearning Cslib.Algorithms.Lean.Kruskal
open MeasureTheory SimpleGraph
open scoped BigOperators ENNReal

namespace Papers.arxiv_2502_13653

/-! ### Lemma 3.4: Simultaneous Preservation of All Spanning Trees (`main.tex:252-260, 702-785`) -/

/-- The dual concept class `{q ↦ decide (a ∈ rangeSet q) | a ∈ V}` of the range space
`(V, rangeSet)`. Its VC dimension is the dual VC dimension `D` (`main.tex:714-715`). -/
noncomputable def dualMembershipClass {V Q : Type*} (rangeSet : Q → Set V) :
    ConceptClass Q Bool := by
  classical
  exact {f | ∃ a : V, f = fun q => decide (a ∈ rangeSet q)}

/-- Membership characterization for `dualMembershipClass`, independent of `Decidable` instances. -/
lemma mem_dualMembershipClass {V Q : Type*} {rangeSet : Q → Set V} {f : Q → Bool} :
    f ∈ dualMembershipClass rangeSet ↔ ∃ a : V, ∀ q, f q = true ↔ a ∈ rangeSet q := by
  classical
  unfold dualMembershipClass
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, fun q => by simp⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, funext fun q => Bool.eq_iff_iff.2 ?_⟩
    simpa using ha q

/-- The edge-stabbing concept class `{q ↦ decide (edgeStabbed (rangeSet q) s(a, b)) | a, b ∈ V}`
(`main.tex:714`). -/
noncomputable def edgeStabbingClass {V Q : Type*} (rangeSet : Q → Set V) :
    ConceptClass Q Bool := by
  classical
  exact {f | ∃ a b : V, f = fun q => decide (edgeStabbed (rangeSet q) s(a, b))}

/-- If the dual VC dimension of `(V, rangeSet)` is at most `D`, then the VC dimension of
`edgeStabbingClass rangeSet` is at most `16 * D` (`main.tex:715`). -/
theorem card_le_of_setShatters_edgeStabbing {V Q : Type*} {rangeSet : Q → Set V} {D : ℕ}
    (hD : ∀ W : Finset Q, SetShatters (dualMembershipClass rangeSet) ↑W → W.card ≤ D)
    {W : Finset Q} (hW : SetShatters (edgeStabbingClass rangeSet) ↑W) :
    W.card ≤ 16 * D := by
  classical
  have hsub : edgeStabbingClass rangeSet ⊆
      {f | ∃ g₁ ∈ dualMembershipClass rangeSet, ∃ g₂ ∈ dualMembershipClass rangeSet,
        ∀ q, f q = xor (g₁ q) (g₂ q)} := by
    rintro f ⟨a, b, rfl⟩
    refine ⟨fun q => decide (a ∈ rangeSet q), ⟨a, rfl⟩,
      fun q => decide (b ∈ rangeSet q), ⟨b, rfl⟩, fun q => ?_⟩
    by_cases ha : a ∈ rangeSet q <;> by_cases hb : b ∈ rangeSet q <;>
      simp [edgeStabbed_mk, ha, hb]
  have h := card_le_of_setShatters_binaryOp hD hD xor (hW.superset hsub)
  omega

/-- Empirical average stabbing number `m⁻¹ ∑_{i=1}^m σ(Φ, rangeSet (S i))` of a graph `Φ` on a
query sample `S : Fin m → Q`. -/
noncomputable def empiricalStabbing {V Q : Type*} [Fintype V] {m : ℕ}
    (rangeSet : Q → Set V) (Φ : SimpleGraph V) (S : Fin m → Q) : ℝ :=
  (∑ i : Fin m, (graphStabbingNumber Φ (rangeSet (S i)) : ℝ)) / m

/-- Equation lemma for `empiricalStabbing`. -/
lemma empiricalStabbing_eq {V Q : Type*} [Fintype V] {m : ℕ}
    (rangeSet : Q → Set V) (Φ : SimpleGraph V) (S : Fin m → Q) :
    empiricalStabbing rangeSet Φ S =
      (∑ i : Fin m, (graphStabbingNumber Φ (rangeSet (S i)) : ℝ)) / m := by
  unfold empiricalStabbing; rfl

/-- Swapping sums: empirical stabbing number of `Φ` equals the sum over `e ∈ E(Φ)` of the
empirical edge-stabbing means (`main.tex:757-761`). -/
lemma empiricalStabbing_eq_sum_edges {V Q : Type*} [Fintype V] {m : ℕ}
    (rangeSet : Q → Set V) (Φ : SimpleGraph V) [Fintype Φ.edgeSet] (S : Fin m → Q)
    [∀ q e, Decidable (edgeStabbed (rangeSet q) e)] :
    empiricalStabbing rangeSet Φ S =
      ∑ e ∈ Φ.edgeFinset, empiricalMean (fun q => decide (edgeStabbed (rangeSet q) e)) S := by
  classical
  unfold empiricalStabbing
  rw [Finset.sum_div]
  have h1 : ∀ i : Fin m, (graphStabbingNumber Φ (rangeSet (S i)) : ℝ) / m =
      ∑ e ∈ Φ.edgeFinset, (if edgeStabbed (rangeSet (S i)) e then (1 : ℝ) else 0) / m := by
    intro i
    rw [graphStabbingNumber_eq_sum Φ (rangeSet (S i)), Finset.sum_div]
    refine Finset.sum_congr (by ext e; simp) fun _ _ => rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [empiricalMean_eq, ← Finset.sum_div, Finset.card_filter, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : edgeStabbed (rangeSet (S i)) e <;> simp [h]

/-- Explicit sample-size threshold for Lemma 3.4 and Theorem 3.5:
`relativeSampleSize (16 * D) (1 / max n 2) δ = O(n (D log(2n) + log(2/δ)))`
(matching `main.tex:715`). -/
noncomputable def spanningTreeSampleSize (n D : ℕ) (δ : ℝ) : ℝ :=
  relativeSampleSize (16 * D) (1 / (max n 2 : ℕ)) δ

/-- Equation lemma for `spanningTreeSampleSize`. -/
lemma spanningTreeSampleSize_eq (n D : ℕ) (δ : ℝ) :
    spanningTreeSampleSize n D δ = relativeSampleSize (16 * D) (1 / (max n 2 : ℕ)) δ := by
  unfold spanningTreeSampleSize; rfl

/-- **Lemma 3.4 (`\label{lemma:spanningtreespreserved}`, `main.tex:252-260, 702-785`)**:
given `m ≥ spanningTreeSampleSize (Fintype.card V) D δ` i.i.d. query samples from `μ` on a
countable query domain `Q` with dual VC dimension `≤ D`, with probability at least `1 - δ`, every
spanning tree `Φ` of `V` has its empirical stabbing number in
`[(5 / 8) E[σ(Φ, q)] - 3 / 8, (11 / 8) E[σ(Φ, q)] + 3 / 8]`. -/
theorem spanningTreesPreserved {V Q : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace Q] [MeasurableSingletonClass Q] [Countable Q]
    (μ : Measure Q) [IsProbabilityMeasure μ] (rangeSet : Q → Set V)
    {D m : ℕ}
    (hD : ∀ W : Finset Q, SetShatters (dualMembershipClass rangeSet) ↑W → W.card ≤ D)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : spanningTreeSampleSize (Fintype.card V) D δ ≤ m) :
    ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin m => μ)
      {S | ∀ Φ : SimpleGraph V, Φ.IsTree →
        (5 / 8) * expectedStabbing μ rangeSet Φ - 3 / 8 ≤ empiricalStabbing rangeSet Φ S ∧
        empiricalStabbing rangeSet Φ S ≤ (11 / 8) * expectedStabbing μ rangeSet Φ + 3 / 8} := by
  classical
  set n := Fintype.card V
  set η : ℝ := 1 / (max n 2 : ℕ)
  have hmax_ge2 : (2 : ℝ) ≤ (max n 2 : ℕ) := by exact_mod_cast le_max_right n 2
  have hn_le_max : (n : ℝ) ≤ (max n 2 : ℕ) := by exact_mod_cast le_max_left n 2
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hrel := relativeApprox_functions μ
    (fun W hW => card_le_of_setShatters_edgeStabbing hD hW) hη0 hη1 hδ0 hδ1
    (by rwa [spanningTreeSampleSize_eq] at hm)
  refine hrel.trans (measure_mono fun S hS Φ hΦ => ?_)
  have hmeas : ∀ x : V, MeasurableSet {q : Q | x ∈ rangeSet q} := fun _ => .of_discrete
  rw [expectedStabbing_eq_sum μ hmeas Φ, empiricalStabbing_eq_sum_edges rangeSet Φ S]
  have hcard : (Φ.edgeFinset.card : ℝ) ≤ (max n 2 : ℕ) := by
    have htree := hΦ.card_edgeFinset
    have hle_n : Φ.edgeFinset.card ≤ n := by omega
    exact (Nat.cast_le.2 hle_n).trans hn_le_max
  have hterm : ∀ e ∈ Φ.edgeFinset,
      (5 / 8) * expectedEdgeWeight μ rangeSet e - (3 / 8) * η ≤
        empiricalMean (fun q => decide (edgeStabbed (rangeSet q) e)) S ∧
      empiricalMean (fun q => decide (edgeStabbed (rangeSet q) e)) S ≤
        (11 / 8) * expectedEdgeWeight μ rangeSet e + (3 / 8) * η := by
    intro e _
    induction e using Sym2.ind with
    | _ a b =>
      have hf_mem : (fun q => decide (edgeStabbed (rangeSet q) s(a, b))) ∈
          edgeStabbingClass rangeSet := ⟨a, b, rfl⟩
      have hbound := hS _ hf_mem
      have hset : {q : Q | decide (edgeStabbed (rangeSet q) s(a, b)) = true} =
          {q : Q | edgeStabbed (rangeSet q) s(a, b)} := by ext q; simp
      rw [hset] at hbound
      have hw : (μ {q : Q | edgeStabbed (rangeSet q) s(a, b)}).toReal =
          expectedEdgeWeight μ rangeSet s(a, b) := (expectedEdgeWeight_eq _ _ _).symm
      rw [hw] at hbound
      have hp_nn : 0 ≤ expectedEdgeWeight μ rangeSet s(a, b) := by
        rw [expectedEdgeWeight_eq]; exact ENNReal.toReal_nonneg
      have hmax_le : max (expectedEdgeWeight μ rangeSet s(a, b)) η ≤
          expectedEdgeWeight μ rangeSet s(a, b) + η := max_le (by linarith) (by linarith)
      have habs := abs_le.1 (hbound.trans (mul_le_mul_of_nonneg_left hmax_le (by norm_num)))
      constructor <;> linarith
  have hcard_eta : (Φ.edgeFinset.card : ℝ) * ((3 / 8) * η) ≤ 3 / 8 := by
    have h1 : (Φ.edgeFinset.card : ℝ) * η ≤ 1 := by
      simp only [η]
      rw [mul_one_div, div_le_one (by linarith)]
      exact hcard
    linarith
  constructor
  · have hsum_lo := Finset.sum_le_sum fun e he => (hterm e he).1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum_lo
    linarith
  · have hsum_hi := Finset.sum_le_sum fun e he => (hterm e he).2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum_hi
    linarith

/-! ### Theorem 3.5: Learning a Near-Optimal Partition Tree via Kruskal's MST (`main.tex:262`) -/

/-- Integer empirical edge weight: number of sampled queries stabbing edge `e`. -/
noncomputable def empiricalEdgeCount {n m : ℕ} {Q : Type*}
    (rangeSet : Q → Set (Fin n)) (S : Fin m → Q) (e : Sym2 (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin m => edgeStabbed (rangeSet (S i)) e).card

/-- The empirical MST computed on the complete graph `K_n` using Kruskal's algorithm
(`Cslib.Algorithms.Lean.Kruskal.kruskalGraph`) with edge weights `empiricalEdgeCount`. -/
noncomputable def empiricalMST {n m : ℕ} {Q : Type*}
    (rangeSet : Q → Set (Fin n)) (S : Fin m → Q) : SimpleGraph (Fin n) :=
  toSimpleGraph (kruskalGraph (⊤ : SimpleGraph (Fin n)) (empiricalEdgeCount rangeSet S))

/-- The number of weighted edges fed into Kruskal's algorithm on `K_n` is `≤ n²`, so computing all
edge weights takes at most `n² * m` edge-query evaluations (`main.tex:280, 295`). -/
lemma length_graphEdges_top_mul_le {n m : ℕ} {Q : Type*}
    (rangeSet : Q → Set (Fin n)) (S : Fin m → Q) :
    (graphEdges (⊤ : SimpleGraph (Fin n)) (empiricalEdgeCount rangeSet S)).length * m ≤
      n ^ 2 * m := by
  classical
  rw [length_graphEdges]
  have hcard : (⊤ : SimpleGraph (Fin n)).edgeFinset.card ≤ n ^ 2 := by
    have hsub : (⊤ : SimpleGraph (Fin n)).edgeFinset ⊆
        (Finset.univ ×ˢ Finset.univ).image (fun p : Fin n × Fin n => s(p.1, p.2)) := by
      intro e _
      induction e using Sym2.ind with
      | _ a b =>
        exact Finset.mem_image.2
          ⟨(a, b), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
    have h3 : (⊤ : SimpleGraph (Fin n)).edgeFinset.card ≤ n * n :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    simpa [sq] using h3
  exact Nat.mul_le_mul_right m hcard

/-- Kruskal's empirical MST is indeed a spanning tree and minimizes `empiricalStabbing` over all
spanning trees of `Fin n`. -/
lemma empiricalMST_isTree_and_min {n m : ℕ} {Q : Type*} [NeZero n]
    (rangeSet : Q → Set (Fin n)) (S : Fin m → Q) :
    (empiricalMST rangeSet S).IsTree ∧
      ∀ Ψ : SimpleGraph (Fin n), Ψ.IsTree →
        empiricalStabbing rangeSet (empiricalMST rangeSet S) S ≤
          empiricalStabbing rangeSet Ψ S := by
  classical
  have hconn : (⊤ : SimpleGraph (Fin n)).Connected := SimpleGraph.connected_top
  have hMST := kruskalGraph_isMST hconn (empiricalEdgeCount rangeSet S)
  refine ⟨hMST.1.2, fun Ψ hΨ => ?_⟩
  have hnat_le : ∑ e ∈ (empiricalMST rangeSet S).edgeFinset, empiricalEdgeCount rangeSet S e ≤
      ∑ e ∈ Ψ.edgeFinset, empiricalEdgeCount rangeSet S e := by
    have h := hMST.2 Ψ ⟨le_top, hΨ⟩
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset,
      SimpleGraph.edgeWeightSum_eq_sum_edgeFinset] at h
    calc ∑ e ∈ (empiricalMST rangeSet S).edgeFinset, empiricalEdgeCount rangeSet S e
        = ∑ e ∈ (toSimpleGraph (kruskalGraph (⊤ : SimpleGraph (Fin n))
            (empiricalEdgeCount rangeSet S))).edgeFinset, empiricalEdgeCount rangeSet S e := by
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext e
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
          rfl
      _ ≤ ∑ e ∈ Ψ.edgeFinset, empiricalEdgeCount rangeSet S e := h
  have hrew : ∀ (G : SimpleGraph (Fin n)) [Fintype G.edgeSet],
      empiricalStabbing rangeSet G S =
        ((∑ e ∈ G.edgeFinset, empiricalEdgeCount rangeSet S e : ℕ) : ℝ) / m := by
    intro G _
    rw [empiricalStabbing_eq_sum_edges rangeSet G S, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [empiricalMean_eq]
    unfold empiricalEdgeCount
    congr 2
  rw [hrew (empiricalMST rangeSet S), hrew Ψ]
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 hnat_le) (Nat.cast_nonneg m)

/-- The data-driven balanced binary partition tree `T̃` built solely from the empirical MST on
query sample `S` (independent of the unknown distribution `μ`): compute `Φ̃ = empiricalMST`, extract
a spanning path via Lemma 3.1(1), and build `balancedBinaryTree`. -/
noncomputable def empiricalPartitionTree {n m : ℕ} [NeZero n] {Q : Type*}
    (rangeSet : Q → Set (Fin n)) (S : Fin m → Q) : PartitionTree (Fin n) :=
  let hspec := visitingStabbing_item1 (empiricalMST_isTree_and_min rangeSet S).1
  let π := Classical.choose hspec
  let hmem := (Classical.choose_spec hspec).2.1
  balancedBinaryTree π (List.ne_nil_of_mem (hmem ⟨0, NeZero.pos n⟩))

/-- `empiricalPartitionTree rangeSet S` is a valid linear-size balanced binary partition tree whose
pointwise visiting number is at most `4 ⌈log₂ n⌉ · σ(empiricalMST, q) + 1`. -/
lemma empiricalPartitionTree_spec {n m : ℕ} [NeZero n] {Q : Type*}
    (rangeSet : Q → Set (Fin n)) (S : Fin m → Q) :
    (empiricalPartitionTree rangeSet S).IsValidOn ∧
    (empiricalPartitionTree rangeSet S).IsBinary ∧
    (empiricalPartitionTree rangeSet S).numNodes = 2 * n - 1 ∧
    ∀ q : Set (Fin n), (empiricalPartitionTree rangeSet S).visitingNumber q ≤
      4 * Nat.clog 2 n * graphStabbingNumber (empiricalMST rangeSet S) q + 1 := by
  classical
  set hspec := visitingStabbing_item1 (empiricalMST_isTree_and_min rangeSet S).1
  set π := Classical.choose hspec with hπ_def
  have hπ := Classical.choose_spec hspec
  rw [← hπ_def] at hπ
  have hne : π ≠ [] := List.ne_nil_of_mem (hπ.2.1 ⟨0, NeZero.pos n⟩)
  have hlen : π.length = n := by
    rw [← List.toFinset_card_of_nodup hπ.1]
    have huniv : π.toFinset = Finset.univ := by
      ext x
      simp [hπ.2.1 x]
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have hdef : empiricalPartitionTree rangeSet S = balancedBinaryTree π hne := by
    unfold empiricalPartitionTree; rfl
  rw [hdef]
  refine ⟨(PartitionTree.isValidOn_iff _).2
    ⟨hasNonemptyNodes_balancedBinaryTree π hne,
     by rw [leaves_balancedBinaryTree]; exact hπ.1,
     by simpa [leaves_balancedBinaryTree] using hπ.2.1⟩,
    isBinary_balancedBinaryTree π hne,
    by rw [numNodes_balancedBinaryTree, hlen], fun q => ?_⟩
  rw [PartitionTree.visitingNumber_eq_of_isBinary (isBinary_balancedBinaryTree π hne) q]
  have hst := stabbedInternalNodes_balancedBinaryTree_le π hne q
  rw [hlen] at hst
  have hpath := hπ.2.2 q
  have hmul : 2 * (Nat.clog 2 n * pathStabbingNumber π q) ≤
      4 * Nat.clog 2 n * graphStabbingNumber (empiricalMST rangeSet S) q := by
    have h1 := Nat.mul_le_mul_left (2 * Nat.clog 2 n) hpath
    have hl : 2 * (Nat.clog 2 n * pathStabbingNumber π q) =
        2 * Nat.clog 2 n * pathStabbingNumber π q := by ring
    have hr : 2 * Nat.clog 2 n * (2 * graphStabbingNumber (empiricalMST rangeSet S) q) =
        4 * Nat.clog 2 n * graphStabbingNumber (empiricalMST rangeSet S) q := by ring
    omega
  omega

private lemma clog_two_le_three_mul_log {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ 3 * Real.log n := by
  have hc_pos : 1 ≤ Nat.clog 2 n := by
    have : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
    omega
  have hpow_nat : 2 ^ (Nat.clog 2 n - 1) < n :=
    Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n)
  have hpow : (2 : ℝ) ^ (Nat.clog 2 n - 1) < (n : ℝ) := by exact_mod_cast hpow_nat
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hcast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
    rw [Nat.cast_sub hc_pos, Nat.cast_one]
  rw [hcast] at hlog
  have hlog2_le : Real.log 2 ≤ Real.log n :=
    Real.log_le_log two_pos (by exact_mod_cast hn)
  have hlog2_gt : (2 : ℝ) / 3 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith

/-- **Theorem 3.5 (`\label{thm:samplingcomplexity}`, `main.tex:262-296`)**:
given `m ≥ spanningTreeSampleSize n D δ` i.i.d. query samples (`O(n (D log(2n) + log(2/δ)))`),
with probability at least `1 - δ` over `S`, the data-driven linear-size balanced binary partition
tree `T̃ = empiricalPartitionTree rangeSet S` (computed via Kruskal's MST in `≤ n² m` edge-query
evaluations) satisfies `E[ζ(T̃, q)] ≤ (44 / 5 * ⌈log₂ n⌉ + 1) · E[ζ(T, q)]` simultaneously for
every valid partition tree `T` on `Fin n`. -/
theorem samplingComplexity_partitionTree {n D m : ℕ} [NeZero n] {Q : Type*}
    [MeasurableSpace Q] [MeasurableSingletonClass Q] [Countable Q]
    (μ : Measure Q) [IsProbabilityMeasure μ] (rangeSet : Q → Set (Fin n))
    (hD : ∀ W : Finset Q, SetShatters (dualMembershipClass rangeSet) ↑W → W.card ≤ D)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : spanningTreeSampleSize n D δ ≤ m) :
    ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin m => μ)
      {S | ∀ T : PartitionTree (Fin n), T.IsValidOn →
        expectedVisiting μ rangeSet (empiricalPartitionTree rangeSet S) ≤
          (44 / 5 * (Nat.clog 2 n : ℝ) + 1) * expectedVisiting μ rangeSet T} := by
  classical
  have hmeas : ∀ x : Fin n, MeasurableSet {q : Q | x ∈ rangeSet q} := fun _ => .of_discrete
  have hpres := spanningTreesPreserved μ rangeSet hD hδ0 hδ1 (by simpa [Fintype.card_fin] using hm)
  obtain ⟨Φstar, hΦstar_tree, hΦstar_min⟩ := exists_minExpectedStabbing_tree μ hmeas
  refine hpres.trans (measure_mono fun S hS T hT => ?_)
  obtain ⟨hΦtilde_tree, hΦtilde_min⟩ := empiricalMST_isTree_and_min rangeSet S
  have hTtilde_pt := (empiricalPartitionTree_spec rangeSet S).2.2.2
  have hvis : expectedVisiting μ rangeSet (empiricalPartitionTree rangeSet S) ≤
      4 * (Nat.clog 2 n : ℝ) * expectedStabbing μ rangeSet (empiricalMST rangeSet S) + 1 := by
    rw [expectedVisiting_eq, expectedStabbing_eq]
    have hconst : (1 : ℝ) = ∫ _ : Q, (1 : ℝ) ∂μ := by simp
    have hint_g : Integrable
        (fun q => (graphStabbingNumber (empiricalMST rangeSet S) (rangeSet q) : ℝ)) μ := by
      have hfun : (fun q => (graphStabbingNumber (empiricalMST rangeSet S) (rangeSet q) : ℝ)) =
          fun q => ∑ e ∈ (empiricalMST rangeSet S).edgeFinset,
            Set.indicator {q' | edgeStabbed (rangeSet q') e} (1 : Q → ℝ) q := by
        ext q
        rw [graphStabbingNumber_eq_sum (empiricalMST rangeSet S) (rangeSet q)]
        refine Finset.sum_congr (by ext e; simp) fun e _ => by simp [Set.indicator]
      rw [hfun]
      exact integrable_finsetSum _ fun e _ => (integrable_const (1 : ℝ)).indicator .of_discrete
    have hmul : 4 * (Nat.clog 2 n : ℝ) *
        (∫ q, (graphStabbingNumber (empiricalMST rangeSet S) (rangeSet q) : ℝ) ∂μ) + 1 =
        ∫ q, (4 * (Nat.clog 2 n : ℝ) *
          (graphStabbingNumber (empiricalMST rangeSet S) (rangeSet q) : ℝ) + 1) ∂μ := by
      rw [integral_add (hint_g.const_mul _) (integrable_const (1 : ℝ)),
        integral_const_mul, ← hconst]
    rw [hmul]
    refine integral_mono (integrable_visitingNumber μ hmeas (empiricalPartitionTree rangeSet S))
      ((hint_g.const_mul _).add (integrable_const (1 : ℝ))) fun q => ?_
    exact_mod_cast hTtilde_pt (rangeSet q)
  have hlo := (hS (empiricalMST rangeSet S) hΦtilde_tree).1
  have hhi := (hS Φstar hΦstar_tree).2
  have hopt := hΦtilde_min Φstar hΦstar_tree
  have hcor32 := ubStabbing_minSpanningTree μ hmeas hΦstar_min hT
  have hvis_ge1 : (1 : ℝ) ≤ expectedVisiting μ rangeSet T := by
    rw [expectedVisiting_eq]
    have hconst : (1 : ℝ) = ∫ _ : Q, (1 : ℝ) ∂μ := by simp
    rw [hconst]
    refine integral_mono (integrable_const (1 : ℝ))
      (integrable_visitingNumber μ hmeas T) fun q => ?_
    exact_mod_cast T.one_le_visitingNumber (rangeSet q)
  have hstab_tilde : expectedStabbing μ rangeSet (empiricalMST rangeSet S) ≤
      (11 / 5) * expectedVisiting μ rangeSet T := by
    linarith
  have hclog_nn : (0 : ℝ) ≤ (Nat.clog 2 n : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **Theorem 3.5 in `O(log n)` form** for `n ≥ 2`:
`E[ζ(T̃, q)] ≤ 28 * Real.log n * E[ζ(T, q)]` simultaneously over all valid partition trees `T`. -/
theorem samplingComplexity_partitionTree_log {n D m : ℕ} (hn : 2 ≤ n) {Q : Type*}
    [MeasurableSpace Q] [MeasurableSingletonClass Q] [Countable Q]
    (μ : Measure Q) [IsProbabilityMeasure μ] (rangeSet : Q → Set (Fin n))
    (hD : ∀ W : Finset Q, SetShatters (dualMembershipClass rangeSet) ↑W → W.card ≤ D)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : spanningTreeSampleSize n D δ ≤ m) :
    ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin m => μ)
      {S | ∀ T : PartitionTree (Fin n), T.IsValidOn →
        expectedVisiting μ rangeSet (@empiricalPartitionTree n m ⟨by omega⟩ Q rangeSet S) ≤
          28 * Real.log n * expectedVisiting μ rangeSet T} := by
  have : NeZero n := ⟨by omega⟩
  refine (samplingComplexity_partitionTree μ rangeSet hD hδ0 hδ1 hm).trans
    (measure_mono fun S hbound T hT => ?_)
  have hclog := clog_two_le_three_mul_log hn
  have hlog_ge : (2 : ℝ) / 3 < Real.log n := by
    have h1 : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos (by exact_mod_cast hn)
    linarith [Real.log_two_gt_d9]
  have hvis_nn : 0 ≤ expectedVisiting μ rangeSet T := by
    rw [expectedVisiting_eq]
    exact integral_nonneg fun _ => Nat.cast_nonneg _
  have hcoef : 44 / 5 * (Nat.clog 2 n : ℝ) + 1 ≤ 28 * Real.log n := by nlinarith
  exact (hbound T hT).trans (mul_le_mul_of_nonneg_right hcoef hvis_nn)

/-! ### Formalization-Note Counterexample: Literal `O(n (D + log(1/δ)))` without `log n` -/

/-- Star spanning tree centered at vertex `a : Fin n`. -/
private def starGraph {n : ℕ} (a : Fin n) : SimpleGraph (Fin n) where
  Adj x y := (x = a ∧ y ≠ a) ∨ (y = a ∧ x ≠ a)
  symm := ⟨fun _ _ h => by rcases h with h | h <;> [exact Or.inr h; exact Or.inl h]⟩
  loopless := ⟨fun _ h => by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h rfl⟩

private lemma starGraph_isTree {n : ℕ} [NeZero n] (a : Fin n) : (starGraph a).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun x y => ?_⟩, ?_⟩
  · have hxa : (starGraph a).Reachable x a := by
      by_cases hx : x = a
      · rw [hx]
      · exact SimpleGraph.Adj.reachable (show (starGraph a).Adj x a from Or.inr ⟨rfl, hx⟩)
    have hay : (starGraph a).Reachable a y := by
      by_cases hy : y = a
      · rw [hy]
      · exact SimpleGraph.Adj.reachable (show (starGraph a).Adj a y from Or.inl ⟨rfl, hy⟩)
    exact hxa.trans hay
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      Fintype.card_fin]
    have hedge : (starGraph a).edgeFinset =
        (Finset.univ.erase a).image (fun b : Fin n => s(a, b)) := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        simp only [starGraph, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro (⟨rfl, hy⟩ | ⟨rfl, hx⟩)
          · exact ⟨y, hy, rfl⟩
          · exact ⟨x, hx, Sym2.eq_swap⟩
        · rintro ⟨b, hb, heq⟩
          rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, hb⟩
          · exact Or.inr ⟨rfl, hb⟩
    have hinj : Set.InjOn (fun b : Fin n => s(a, b)) (Finset.univ.erase a : Set (Fin n)) := by
      intro x _ y _ hxy
      rcases Sym2.eq_iff.1 hxy with ⟨_, h⟩ | ⟨rfl, rfl⟩
      · exact h
      · rfl
    rw [hedge, Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
    have hpos : 0 < n := NeZero.pos n
    omega

/-- Weight function defining a probability measure supported on all of `ℕ`: probability
`1 / (2 * n)` on `{0, ..., n - 1}` and `2^{-(k - n + 2)}` on `k ≥ n`. -/
private noncomputable def counterexampleWeight (n : ℕ) (k : ℕ) : ℝ≥0∞ :=
  if k < n then ENNReal.ofReal (1 / (2 * (n : ℝ))) else (1 / 2 : ℝ≥0∞) ^ (k - n + 2)

private lemma tsum_eq_sum_range_add_tsum_shift (f : ℕ → ℝ≥0∞) (n : ℕ) :
    ∑' k : ℕ, f k = (∑ k ∈ Finset.range n, f k) + ∑' j : ℕ, f (j + n) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  apply le_antisymm
  · refine iSup_le fun N => ?_
    refine le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left N n))) ?_
    rw [Finset.sum_range_add]
    have hshift : ∑ j ∈ Finset.range N, f (n + j) = ∑ j ∈ Finset.range N, f (j + n) :=
      Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm]
    rw [hshift]
    exact le_iSup (fun m => (∑ k ∈ Finset.range n, f k) + ∑ j ∈ Finset.range m, f (j + n)) N
  · refine iSup_le fun m => ?_
    have hshift : ∑ j ∈ Finset.range m, f (j + n) = ∑ j ∈ Finset.range m, f (n + j) :=
      Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm]
    rw [hshift, ← Finset.sum_range_add]
    exact le_iSup (fun N => ∑ k ∈ Finset.range N, f k) (n + m)

private lemma hasSum_counterexampleWeight {n : ℕ} (hn : 0 < n) :
    HasSum (counterexampleWeight n) 1 := by
  have htsum : ∑' k : ℕ, counterexampleWeight n k = 1 := by
    rw [tsum_eq_sum_range_add_tsum_shift (counterexampleWeight n) n]
    have hfin : ∑ k ∈ Finset.range n, counterexampleWeight n k = 1 / 2 := by
      have hconst : ∀ k ∈ Finset.range n,
          counterexampleWeight n k = ENNReal.ofReal (1 / (2 * (n : ℝ))) := fun k hk => by
        simp [counterexampleWeight, Finset.mem_range.1 hk]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      rw [show (n : ℝ) * (1 / (2 * (n : ℝ))) = 1 / 2 by field_simp [hnR],
        ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    have htail : ∑' j : ℕ, counterexampleWeight n (j + n) = 1 / 2 := by
      have hterm : ∀ j : ℕ,
          counterexampleWeight n (j + n) = (1 / 2 : ℝ≥0∞) ^ 2 * (1 / 2 : ℝ≥0∞) ^ j := fun j => by
        have hnot : ¬ j + n < n := by omega
        simp only [counterexampleWeight, hnot, ↓reduceIte, Nat.add_sub_cancel, ← pow_add,
          Nat.add_comm 2 j]
      simp_rw [hterm]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      have h2 : (1 - (1 / 2 : ℝ≥0∞))⁻¹ = 2 := by
        rw [one_div, ENNReal.one_sub_inv_two, inv_inv]
      rw [h2, sq, mul_assoc, one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
        mul_one]
    rw [hfin, htail, one_div, ENNReal.inv_two_add_inv_two]
  rw [← htsum]
  exact (CompleteLattice.summable (α := ℝ≥0∞) (f := counterexampleWeight n)).hasSum

/-- Exact probability of a single bin receiving `K` balls out of `m` i.i.d. draws. -/
private lemma pi_measure_card_eq {m K : ℕ} (μ : Measure ℕ) [IsProbabilityMeasure μ] (a : ℕ) :
    Measure.pi (fun _ : Fin m => μ)
      {S : Fin m → ℕ | (Finset.univ.filter fun i : Fin m => S i = a).card = K} =
      (m.choose K : ℝ≥0∞) * (μ {a}) ^ K * (1 - μ {a}) ^ (m - K) := by
  classical
  let E : Finset (Fin m) → Set (Fin m → ℕ) := fun I =>
    Set.univ.pi fun i => if i ∈ I then ({a} : Set ℕ) else ({a} : Set ℕ)ᶜ
  have hpart : {S : Fin m → ℕ | (Finset.univ.filter fun i : Fin m => S i = a).card = K} =
      ⋃ I ∈ Finset.powersetCard K (Finset.univ : Finset (Fin m)), E I := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, E, Set.mem_univ_pi]
    constructor
    · intro hcard
      refine ⟨Finset.univ.filter fun i : Fin m => S i = a, hcard, fun i => ?_⟩
      by_cases h : S i = a <;> simp [h]
    · rintro ⟨I, hI, hS⟩
      have hfilt : (Finset.univ.filter fun i : Fin m => S i = a) = I := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hi := hS i
        by_cases h : i ∈ I <;> simp [h] at hi <;> simp [h, hi]
      rw [hfilt, hI]
  have hdisj : Set.PairwiseDisjoint (Finset.powersetCard K (Finset.univ : Finset (Fin m)) : Set _)
      E := by
    intro I _ J _ hIJ
    rw [Function.onFun, Set.disjoint_left]
    intro S hSI hSJ
    apply hIJ
    ext i
    have hiI := hSI i (Set.mem_univ i)
    have hiJ := hSJ i (Set.mem_univ i)
    by_cases h1 : i ∈ I <;> by_cases h2 : i ∈ J
    · simp only [h1, h2]
    · simp only [h1, ↓reduceIte, Set.mem_singleton_iff] at hiI
      simp only [h2, ↓reduceIte, Set.mem_compl_iff, Set.mem_singleton_iff] at hiJ
      exact absurd hiI hiJ
    · simp only [h1, ↓reduceIte, Set.mem_compl_iff, Set.mem_singleton_iff] at hiI
      simp only [h2, ↓reduceIte, Set.mem_singleton_iff] at hiJ
      exact absurd hiJ hiI
    · simp only [h1, h2]
  have hmeas_E : ∀ I : Finset (Fin m), MeasurableSet (E I) := fun _ =>
    MeasurableSet.univ_pi fun _ => by split_ifs <;> exact .of_discrete
  rw [hpart, measure_biUnion_finset hdisj fun I _ => hmeas_E I]
  have hterm : ∀ I ∈ Finset.powersetCard K (Finset.univ : Finset (Fin m)),
      Measure.pi (fun _ : Fin m => μ) (E I) = (μ {a}) ^ K * (1 - μ {a}) ^ (m - K) := by
    intro I hI
    have hIcard : I.card = K := (Finset.mem_powersetCard.1 hI).2
    rw [Measure.pi_pi]
    have hprod : (∏ i : Fin m, μ (if i ∈ I then ({a} : Set ℕ) else ({a} : Set ℕ)ᶜ)) =
        (∏ i ∈ I, μ {a}) * (∏ i ∈ Finset.univ \ I, μ ({a}ᶜ)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ I)]
      have hf1 : Finset.univ.filter (fun i : Fin m => i ∈ I) = I := by ext i; simp
      have hf2 : Finset.univ.filter (fun i : Fin m => i ∉ I) = Finset.univ \ I := by ext i; simp
      rw [hf1, hf2]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => by simp [hi]
      · refine Finset.prod_congr rfl fun i hi => by
          have hni : i ∉ I := (Finset.mem_sdiff.1 hi).2
          simp [hni]
    rw [hprod, Finset.prod_const, Finset.prod_const, hIcard,
      Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin,
      hIcard, prob_compl_eq_one_sub .of_discrete]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Exact joint probability of two distinct bins each receiving `K` balls out of `m` i.i.d.
draws. -/
private lemma pi_measure_card_eq_pair {m K : ℕ} (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {a b : ℕ} (hab : a ≠ b) (h2K : 2 * K ≤ m) :
    Measure.pi (fun _ : Fin m => μ)
      ({S : Fin m → ℕ | (Finset.univ.filter fun i : Fin m => S i = a).card = K} ∩
       {S : Fin m → ℕ | (Finset.univ.filter fun i : Fin m => S i = b).card = K}) =
      ((m.choose K * (m - K).choose K : ℕ) : ℝ≥0∞) *
        (μ {a}) ^ K * (μ {b}) ^ K * (1 - μ {a} - μ {b}) ^ (m - 2 * K) := by
  classical
  let idx : Finset (Finset (Fin m) × Finset (Fin m)) :=
    (Finset.powersetCard K (Finset.univ : Finset (Fin m))).biUnion fun I =>
      (Finset.powersetCard K (Finset.univ \ I)).image fun J => (I, J)
  let E : Finset (Fin m) × Finset (Fin m) → Set (Fin m → ℕ) := fun p =>
    Set.univ.pi fun i =>
      if i ∈ p.1 then ({a} : Set ℕ) else if i ∈ p.2 then ({b} : Set ℕ) else ({a, b} : Set ℕ)ᶜ
  have hpart : ({S : Fin m → ℕ | (Finset.univ.filter fun i : Fin m => S i = a).card = K} ∩
      {S : Fin m → ℕ | (Finset.univ.filter fun i : Fin m => S i = b).card = K}) =
      ⋃ p ∈ idx, E p := by
    ext S
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, idx, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_image, E, Set.mem_univ_pi]
    constructor
    · rintro ⟨hca, hcb⟩
      let I := Finset.univ.filter fun i : Fin m => S i = a
      let J := Finset.univ.filter fun i : Fin m => S i = b
      have hJsub : J ⊆ Finset.univ \ I := by
        intro i hi
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, I, J, Finset.mem_filter] at hi ⊢
        exact fun ha => hab (ha.symm.trans hi)
      refine ⟨(I, J), ⟨I, hca, J, ⟨hJsub, hcb⟩, rfl⟩, fun i => ?_⟩
      by_cases h1 : S i = a
      · simp [I, h1]
      · by_cases h2 : S i = b
        · simp [I, J, h2, hab.symm]
        · simp [I, J, h1, h2]
    · rintro ⟨⟨I, J⟩, ⟨I', hI', J', ⟨hJsub, hJ'⟩, heq⟩, hS⟩
      obtain ⟨hII, hJJ⟩ := Prod.mk.inj heq
      subst hII; subst hJJ
      have hdisj : Disjoint I' J' := Finset.disjoint_left.2 fun i hi hj =>
        (Finset.mem_sdiff.1 (hJsub hj)).2 hi
      have hfa : (Finset.univ.filter fun i : Fin m => S i = a) = I' := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hi := hS i
        by_cases h1 : i ∈ I'
        · simp only [h1, ↓reduceIte, Set.mem_singleton_iff, iff_true] at hi ⊢
          exact hi
        · by_cases h2 : i ∈ J'
          · simp only [h1, h2, ↓reduceIte, Set.mem_singleton_iff, iff_false] at hi ⊢
            exact fun ha => hab (ha.symm.trans hi)
          · simp only [h1, h2, ↓reduceIte, Set.mem_compl_iff, Set.mem_insert_iff,
              Set.mem_singleton_iff, not_or, iff_false] at hi ⊢
            exact hi.1
      have hfb : (Finset.univ.filter fun i : Fin m => S i = b) = J' := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hi := hS i
        by_cases h1 : i ∈ I'
        · have h2 : i ∉ J' := Finset.disjoint_left.1 hdisj h1
          simp only [h1, ↓reduceIte, Set.mem_singleton_iff] at hi
          simp only [h2, hi, hab]
        · by_cases h2 : i ∈ J'
          · simp only [h1, h2, ↓reduceIte, Set.mem_singleton_iff, iff_true] at hi ⊢
            exact hi
          · simp only [h1, h2, ↓reduceIte, Set.mem_compl_iff, Set.mem_insert_iff,
              Set.mem_singleton_iff, not_or, iff_false] at hi ⊢
            exact hi.2
      exact ⟨by rw [hfa, hI'], by rw [hfb, hJ']⟩
  have hdisj : Set.PairwiseDisjoint (idx : Set _) E := by
    intro p hp q hq hpq
    rw [Function.onFun, Set.disjoint_left]
    intro S hSp hSq
    apply hpq
    simp only [Finset.mem_coe, idx, Finset.mem_biUnion, Finset.mem_powersetCard,
      Finset.mem_image] at hp hq
    obtain ⟨I₁, _, J₁, ⟨hJ₁sub, _⟩, rfl⟩ := hp
    obtain ⟨I₂, _, J₂, ⟨hJ₂sub, _⟩, rfl⟩ := hq
    have hd1 : Disjoint I₁ J₁ := Finset.disjoint_left.2 fun i hi hj =>
      (Finset.mem_sdiff.1 (hJ₁sub hj)).2 hi
    have hd2 : Disjoint I₂ J₂ := Finset.disjoint_left.2 fun i hi hj =>
      (Finset.mem_sdiff.1 (hJ₂sub hj)).2 hi
    ext i
    · have h1 := hSp i (Set.mem_univ i)
      have h2 := hSq i (Set.mem_univ i)
      by_cases hi1 : i ∈ I₁ <;> by_cases hi2 : i ∈ I₂
      · simp [hi1, hi2]
      · simp only [hi1, ↓reduceIte, Set.mem_singleton_iff] at h1
        simp only [hi2, ↓reduceIte] at h2
        by_cases hj2 : i ∈ J₂
        · simp only [hj2, ↓reduceIte, Set.mem_singleton_iff] at h2
          exact absurd (h1.symm.trans h2) hab
        · simp only [hj2, ↓reduceIte, Set.mem_compl_iff, Set.mem_insert_iff,
            Set.mem_singleton_iff, not_or] at h2
          exact absurd h1 h2.1
      · simp only [hi2, ↓reduceIte, Set.mem_singleton_iff] at h2
        simp only [hi1, ↓reduceIte] at h1
        by_cases hj1 : i ∈ J₁
        · simp only [hj1, ↓reduceIte, Set.mem_singleton_iff] at h1
          exact absurd (h2.symm.trans h1) hab
        · simp only [hj1, ↓reduceIte, Set.mem_compl_iff, Set.mem_insert_iff,
            Set.mem_singleton_iff, not_or] at h1
          exact absurd h2 h1.1
      · simp [hi1, hi2]
    · have h1 := hSp i (Set.mem_univ i)
      have h2 := hSq i (Set.mem_univ i)
      by_cases hj1 : i ∈ J₁ <;> by_cases hj2 : i ∈ J₂
      · simp [hj1, hj2]
      · have hi1 : i ∉ I₁ := Finset.disjoint_right.1 hd1 hj1
        simp only [hi1, hj1, ↓reduceIte, Set.mem_singleton_iff] at h1
        by_cases hi2 : i ∈ I₂
        · simp only [hi2, ↓reduceIte, Set.mem_singleton_iff] at h2
          exact absurd (h2.symm.trans h1) hab
        · simp only [hi2, hj2, ↓reduceIte, Set.mem_compl_iff, Set.mem_insert_iff,
            Set.mem_singleton_iff, not_or] at h2
          exact absurd h1 h2.2
      · have hi2 : i ∉ I₂ := Finset.disjoint_right.1 hd2 hj2
        simp only [hi2, hj2, ↓reduceIte, Set.mem_singleton_iff] at h2
        by_cases hi1 : i ∈ I₁
        · simp only [hi1, ↓reduceIte, Set.mem_singleton_iff] at h1
          exact absurd (h1.symm.trans h2) hab
        · simp only [hi1, hj1, ↓reduceIte, Set.mem_compl_iff, Set.mem_insert_iff,
            Set.mem_singleton_iff, not_or] at h1
          exact absurd h2 h1.2
      · simp [hj1, hj2]
  have hmeas_E : ∀ p, MeasurableSet (E p) := fun _ =>
    MeasurableSet.univ_pi fun _ => by split_ifs <;> exact .of_discrete
  rw [hpart, measure_biUnion_finset hdisj fun p _ => hmeas_E p]
  have hpair_compl : μ ({a, b} : Set ℕ)ᶜ = 1 - μ {a} - μ {b} := by
    have hpair : ({a, b} : Set ℕ) = {a} ∪ {b} := by ext x; simp [or_comm]
    rw [prob_compl_eq_one_sub .of_discrete, hpair,
      measure_union (Set.disjoint_singleton.2 hab) .of_discrete, tsub_add_eq_tsub_tsub]
  have hterm : ∀ p ∈ idx,
      Measure.pi (fun _ : Fin m => μ) (E p) =
        (μ {a}) ^ K * (μ {b}) ^ K * (1 - μ {a} - μ {b}) ^ (m - 2 * K) := by
    intro p hp
    simp only [idx, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_image] at hp
    obtain ⟨I, hIcard, J, ⟨hJsub, hJcard⟩, rfl⟩ := hp
    rw [Measure.pi_pi]
    have hprod1 : (∏ i : Fin m, μ (if i ∈ I then ({a} : Set ℕ)
        else if i ∈ J then ({b} : Set ℕ) else ({a, b} : Set ℕ)ᶜ)) =
        (∏ i ∈ I, μ {a}) * (∏ i ∈ Finset.univ \ I,
          μ (if i ∈ J then ({b} : Set ℕ) else ({a, b} : Set ℕ)ᶜ)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ I)]
      have hf1 : Finset.univ.filter (fun i : Fin m => i ∈ I) = I := by ext i; simp
      have hf2 : Finset.univ.filter (fun i : Fin m => i ∉ I) = Finset.univ \ I := by ext i; simp
      rw [hf1, hf2]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => by simp [hi]
      · refine Finset.prod_congr rfl fun i hi => by
          have hni : i ∉ I := (Finset.mem_sdiff.1 hi).2
          simp [hni]
    have hprod2 : (∏ i ∈ Finset.univ \ I,
        μ (if i ∈ J then ({b} : Set ℕ) else ({a, b} : Set ℕ)ᶜ)) =
        (∏ i ∈ J, μ {b}) * (∏ i ∈ (Finset.univ \ I) \ J, μ ({a, b} : Set ℕ)ᶜ) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ \ I) (fun i => i ∈ J)]
      have hf1 : (Finset.univ \ I).filter (fun i : Fin m => i ∈ J) = J := by
        ext i; simp only [Finset.mem_filter]; exact ⟨And.right, fun h => ⟨hJsub h, h⟩⟩
      have hf2 : (Finset.univ \ I).filter (fun i : Fin m => i ∉ J) = (Finset.univ \ I) \ J := by
        ext i; simp
      rw [hf1, hf2]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => by simp [hi]
      · refine Finset.prod_congr rfl fun i hi => by
          have hnj : i ∉ J := (Finset.mem_sdiff.1 hi).2
          simp [hnj]
    have hcard_rest : ((Finset.univ \ I) \ J).card = m - 2 * K := by
      rw [Finset.card_sdiff_of_subset hJsub, Finset.card_sdiff_of_subset (Finset.subset_univ I),
        Finset.card_univ, Fintype.card_fin, hIcard, hJcard]
      omega
    rw [hprod1, hprod2, Finset.prod_const, Finset.prod_const, Finset.prod_const, hIcard, hJcard,
      hcard_rest, hpair_compl, mul_assoc]
  have hcard_idx : idx.card = m.choose K * (m - K).choose K := by
    rw [Finset.card_biUnion]
    · have hinner : ∀ I ∈ Finset.powersetCard K (Finset.univ : Finset (Fin m)),
          ((Finset.powersetCard K (Finset.univ \ I)).image fun J => (I, J)).card =
            (m - K).choose K := by
        intro I hI
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ I),
          Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.1 hI).2]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro I₁ _ I₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hp1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.1 hp2
      exact hne (Prod.mk.inj heq).1.symm
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_idx, nsmul_eq_mul]
  ring

/-- Formalization-note witness: refutation of the literal `O(n (D + log(1 / δ)))` sample-complexity
threshold in Lemma 3.4 (`main.tex:256`, omitting the `log n` factor derived in the proof at
`main.tex:715`). For every constant `c`, there is a finite pointset `Fin n`, a countably infinite
query support `ℕ` with strictly positive probability everywhere and dual VC dimension `D = 1`, and
`m ≥ c * n * (D + log (1 / δ))` such that the simultaneous spanning-tree preservation event holds
with probability strictly less than `1 - δ`. -/
theorem spanningTreesPreserved_literal_counterexample (c : ℝ) :
    ∃ (n D m : ℕ) (_ : NeZero n) (μ : Measure ℕ) (_ : IsProbabilityMeasure μ)
      (rangeSet : ℕ → Set (Fin n)) (δ : ℝ),
      (∀ k : ℕ, 0 < μ {k}) ∧
      (∀ W : Finset ℕ, SetShatters (dualMembershipClass rangeSet) ↑W → W.card ≤ D) ∧
      0 < δ ∧ δ < 1 ∧
      c * (n : ℝ) * ((D : ℝ) + Real.log (1 / δ)) ≤ m ∧
      Measure.pi (fun _ : Fin m => μ)
        {S | ∀ Φ : SimpleGraph (Fin n), Φ.IsTree →
          (5 / 8) * expectedStabbing μ rangeSet Φ - 3 / 8 ≤ empiricalStabbing rangeSet Φ S ∧
          empiricalStabbing rangeSet Φ S ≤ (11 / 8) * expectedStabbing μ rangeSet Φ + 3 / 8} <
        ENNReal.ofReal (1 - δ) := by
  classical
  set c' : ℝ := max c 1
  set B : ℕ := max (⌈2 * c'⌉₊) 2
  set K : ℕ := 4 * B
  set c0 : ℝ := ((B : ℝ) / 4) ^ K / (K.factorial : ℝ) * (1 / 2 : ℝ) ^ B
  have hc'_ge1 : 1 ≤ c' := le_max_right c 1
  have hB_ge2 : 2 ≤ B := le_max_right _ 2
  have hB_ge2c : 2 * c' ≤ (B : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_left _ 2))
  have hK_ge8 : 8 ≤ K := by omega
  have hc0_pos : 0 < c0 := by
    have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
    have hKf : (0 : ℝ) < K.factorial := by exact_mod_cast Nat.factorial_pos K
    positivity
  set n : ℕ := max (8 * K) (⌈2 / c0⌉₊ + 2)
  have hn_ge8K : 8 * K ≤ n := le_max_left _ _
  have hn_ge2 : 2 ≤ n := by omega
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hnc0 : 2 ≤ (n : ℝ) * c0 := by
    have h1 : 2 / c0 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega : ⌈2 / c0⌉₊ ≤ n))
    rwa [div_le_iff₀ hc0_pos] at h1
  set m : ℕ := B * n
  have hm_ge2K : 2 * K ≤ m := by
    calc 2 * K ≤ 1 * n := by omega
      _ ≤ B * n := Nat.mul_le_mul_right n (by omega)
  have hm_pos : 0 < m := by omega
  let p : PMF ℕ := ⟨counterexampleWeight n, hasSum_counterexampleWeight hn_pos⟩
  let μ : Measure ℕ := p.toMeasure
  let rangeSet : ℕ → Set (Fin n) := fun k => {x : Fin n | (x : ℕ) = k}
  have hμ_sing : ∀ k : ℕ, μ {k} = counterexampleWeight n k := fun k =>
    PMF.toMeasure_apply_singleton p k .of_discrete
  have hμ_pos : ∀ k : ℕ, 0 < μ {k} := fun k => by
    rw [hμ_sing]
    unfold counterexampleWeight
    split_ifs
    · exact ENNReal.ofReal_pos.2 (by positivity)
    · exact ENNReal.pow_pos (by simp) _
  have hD : ∀ W : Finset ℕ, SetShatters (dualMembershipClass rangeSet) ↑W → W.card ≤ 1 := by
    intro W hW
    by_contra hgt
    push Not at hgt
    obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.1 hgt
    obtain ⟨f, ⟨a, hf⟩, heq⟩ := hW {k₁, k₂} (by
      intro x hx; rcases hx with rfl | rfl <;> assumption)
    have h1 : k₁ ∈ f ⁻¹' {true} ∩ ↑W := by rw [heq]; exact Set.mem_insert k₁ {k₂}
    have h2 : k₂ ∈ f ⁻¹' {true} ∩ ↑W := by
      rw [heq]; exact Set.mem_insert_of_mem k₁ (Set.mem_singleton k₂)
    have hf1 : f k₁ = true := h1.1
    have hf2 : f k₂ = true := h2.1
    rw [hf] at hf1 hf2
    have ha1 : (a : ℕ) = k₁ := by simpa [rangeSet] using hf1
    have ha2 : (a : ℕ) = k₂ := by simpa [rangeSet] using hf2
    exact hne (ha1.symm.trans ha2)
  have hm_thr : c * (n : ℝ) * ((1 : ℕ) + Real.log (1 / (1 / 2 : ℝ))) ≤ m := by
    have hlog2 : Real.log (1 / (1 / 2 : ℝ)) ≤ 1 := by
      rw [one_div_one_div]; linarith [Real.log_two_lt_d9]
    have hlog2_nn : 0 ≤ (1 : ℝ) + Real.log (1 / (1 / 2 : ℝ)) := by
      rw [one_div_one_div]; linarith [Real.log_two_gt_d9]
    have hc_le : c ≤ c' := le_max_left c 1
    have h1 : c * (n : ℝ) * (1 + Real.log (1 / (1 / 2 : ℝ))) ≤ c' * (n : ℝ) * 2 := by
      have hcn : c * (n : ℝ) ≤ c' * (n : ℝ) := mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg n)
      calc c * (n : ℝ) * (1 + Real.log (1 / (1 / 2 : ℝ)))
          ≤ c' * (n : ℝ) * (1 + Real.log (1 / (1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_right hcn hlog2_nn
        _ ≤ c' * (n : ℝ) * 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : c' * (n : ℝ) * 2 ≤ (B : ℝ) * (n : ℝ) := by nlinarith
    have hm_cast : (m : ℝ) = (B : ℝ) * (n : ℝ) := by simp [m]
    rw [hm_cast, Nat.cast_one]
    linarith
  refine ⟨n, 1, m, inferInstance, μ, inferInstance, rangeSet, 1 / 2, hμ_pos, hD,
    by norm_num, by norm_num, hm_thr, ?_⟩
  let ν : Measure (Fin m → ℕ) := Measure.pi (fun _ : Fin m => μ)
  let Ev : Fin n → Set (Fin m → ℕ) := fun a =>
    {S | (Finset.univ.filter fun i : Fin m => S i = (a : ℕ)).card = K}
  let Good : Set (Fin m → ℕ) :=
    {S | ∀ Φ : SimpleGraph (Fin n), Φ.IsTree →
      (5 / 8) * expectedStabbing μ rangeSet Φ - 3 / 8 ≤ empiricalStabbing rangeSet Φ S ∧
      empiricalStabbing rangeSet Φ S ≤ (11 / 8) * expectedStabbing μ rangeSet Φ + 3 / 8}
  have hGood_disj : ∀ a : Fin n, Disjoint Good (Ev a) := by
    intro a
    rw [Set.disjoint_left]
    intro S hSG hSa
    have hstar := (hSG (starGraph a) (starGraph_isTree a)).2
    have hmeas : ∀ x : Fin n, MeasurableSet {q : ℕ | x ∈ rangeSet q} := fun _ => .of_discrete
    have hexp_lt : expectedStabbing μ rangeSet (starGraph a) < 1 := by
      rw [expectedStabbing_eq_sum μ hmeas (starGraph a)]
      have hterm : ∀ e ∈ (starGraph a).edgeFinset,
          expectedEdgeWeight μ rangeSet e = 1 / (n : ℝ) := by
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : (starGraph a).Adj x y := SimpleGraph.mem_edgeFinset.1 he
          have hne : x ≠ y := hxy.ne
          have hset : {q : ℕ | edgeStabbed (rangeSet q) s(x, y)} =
              ({(x : ℕ)} : Set ℕ) ∪ {(y : ℕ)} := by
            ext q
            simp only [Set.mem_ofPred_eq, edgeStabbed_mk, rangeSet, Set.mem_union,
              Set.mem_singleton_iff]
            constructor
            · rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact Or.inl ⟨rfl, fun h => hne (Fin.ext h.symm)⟩
              · exact Or.inr ⟨fun h => hne (Fin.ext h), rfl⟩
          rw [expectedEdgeWeight_eq, hset,
            measure_union (Set.disjoint_singleton.2 (fun h => hne (Fin.ext h))) .of_discrete,
            hμ_sing, hμ_sing]
          have hxn : (x : ℕ) < n := x.isLt
          have hyn : (y : ℕ) < n := y.isLt
          simp only [counterexampleWeight, hxn, hyn, ↓reduceIte]
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.toReal_ofReal (by positivity)]
          have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn_pos.ne'
          field_simp [hnR]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hcard_star : (starGraph a).edgeFinset.card = n - 1 := by
        have ht := (starGraph_isTree a).card_edgeFinset
        rw [Fintype.card_fin] at ht
        omega
      rw [hcard_star]
      have hlt : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (show n - 1 < n by omega)
      rw [mul_one_div, div_lt_one (by positivity)]
      exact hlt
    have hemp_ge2 : (2 : ℝ) ≤ empiricalStabbing rangeSet (starGraph a) S := by
      rw [empiricalStabbing_eq]
      have hsub_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin m => S i = (a : ℕ)),
          (graphStabbingNumber (starGraph a) (rangeSet (S i)) : ℝ) ≤
          ∑ i : Fin m, (graphStabbingNumber (starGraph a) (rangeSet (S i)) : ℝ) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
      have hval_a : ∀ i ∈ Finset.univ.filter (fun i : Fin m => S i = (a : ℕ)),
          (graphStabbingNumber (starGraph a) (rangeSet (S i)) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
        intro i hi
        have hSi : S i = (a : ℕ) := (Finset.mem_filter.1 hi).2
        rw [hSi, graphStabbingNumber_eq (starGraph a) (rangeSet a)]
        have hall : (starGraph a).edgeFinset.filter (fun e => edgeStabbed (rangeSet a) e) =
            (starGraph a).edgeFinset := by
          rw [Finset.filter_eq_self]
          intro e he
          induction e using Sym2.ind with
          | _ x y =>
            have hxy : (starGraph a).Adj x y := SimpleGraph.mem_edgeFinset.1 he
            rw [edgeStabbed_mk]
            rcases hxy with ⟨rfl, hy⟩ | ⟨rfl, hx⟩
            · exact Or.inl ⟨rfl, fun h => hy (Fin.ext h)⟩
            · exact Or.inr ⟨fun h => hx (Fin.ext h), rfl⟩
        rw [hall]
        have ht := (starGraph_isTree a).card_edgeFinset
        rw [Fintype.card_fin] at ht
        exact_mod_cast (show (starGraph a).edgeFinset.card = n - 1 by omega)
      rw [Finset.sum_congr rfl hval_a, Finset.sum_const, nsmul_eq_mul, hSa] at hsub_sum
      rw [le_div_iff₀ (Nat.cast_pos.2 hm_pos)]
      have hm_cast : (m : ℝ) = (B : ℝ) * (n : ℝ) := by simp [m]
      have hK_cast : (K : ℝ) = 4 * (B : ℝ) := by simp [K]
      have hn1 : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
        have : n ≤ 2 * (n - 1) := by omega
        exact_mod_cast this
      rw [hm_cast]
      rw [hK_cast] at hsub_sum
      nlinarith
    linarith
  set p1 : ℝ := (m.choose K : ℝ) * (1 / (2 * (n : ℝ))) ^ K *
      (1 - 1 / (2 * (n : ℝ))) ^ (m - K)
  set p2 : ℝ := ((m.choose K * (m - K).choose K : ℕ) : ℝ) * (1 / (2 * (n : ℝ))) ^ (2 * K) *
      (1 - 1 / (n : ℝ)) ^ (m - 2 * K)
  have h1_sub_nn : 0 ≤ 1 - 1 / (2 * (n : ℝ)) := by
    have : 1 / (2 * (n : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn_ge2]
    linarith
  have h1_sub2_nn : 0 ≤ 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hn_pos
    linarith
  have hν_Ev : ∀ a : Fin n, (ν (Ev a)).toReal = p1 := by
    intro a
    rw [pi_measure_card_eq μ (a : ℕ), hμ_sing (a : ℕ)]
    have ha : (a : ℕ) < n := a.isLt
    simp only [counterexampleWeight, ha, ↓reduceIte]
    rw [show (1 : ℝ≥0∞) - ENNReal.ofReal (1 / (2 * (n : ℝ))) =
        ENNReal.ofReal (1 - 1 / (2 * (n : ℝ))) by
      rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_pow h1_sub_nn, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hν_pair : ∀ a b : Fin n, a ≠ b → (ν (Ev a ∩ Ev b)).toReal = p2 := by
    intro a b hab
    rw [pi_measure_card_eq_pair μ (fun h => hab (Fin.ext h)) hm_ge2K,
      hμ_sing (a : ℕ), hμ_sing (b : ℕ)]
    have ha : (a : ℕ) < n := a.isLt
    have hb : (b : ℕ) < n := b.isLt
    simp only [counterexampleWeight, ha, hb, ↓reduceIte]
    have hsub_eq : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / (2 * (n : ℝ))) -
        ENNReal.ofReal (1 / (2 * (n : ℝ))) = ENNReal.ofReal (1 - 1 / (n : ℝ)) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity),
        ← ENNReal.ofReal_sub _ (by positivity)]
      congr 1; ring
    have hKK : K + K = 2 * K := by omega
    rw [hsub_eq, mul_assoc ((m.choose K * (m - K).choose K : ℕ) : ℝ≥0∞), ← pow_add, hKK,
      ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_pow h1_sub2_nn, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
    simp only [p2, K, mul_assoc]
  have hp1_ge_c0 : c0 ≤ p1 := by
    have hdesc_ge : ∀ k : ℕ, (m - k) ^ k ≤ m.descFactorial k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.descFactorial_succ, pow_succ']
        exact Nat.mul_le_mul (by omega)
          ((Nat.pow_le_pow_left (by omega : m - (k + 1) ≤ m - k) k).trans ih)
    have hch_ge : ((B : ℝ) / 4) ^ K / (K.factorial : ℝ) ≤
        (m.choose K : ℝ) * (1 / (2 * (n : ℝ))) ^ K := by
      have h1 : ((m - K : ℕ) : ℝ) ^ K ≤ (K.factorial : ℝ) * (m.choose K : ℝ) := by
        exact_mod_cast (hdesc_ge K).trans_eq (Nat.descFactorial_eq_factorial_mul_choose m K)
      have hmK : (B : ℝ) * (n : ℝ) / 2 ≤ ((m - K : ℕ) : ℝ) := by
        have hnat : B * n ≤ 2 * (m - K) := by omega
        have hR : (B : ℝ) * (n : ℝ) ≤ 2 * ((m - K : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have h2 : ((B : ℝ) * (n : ℝ) / 2) ^ K ≤ (K.factorial : ℝ) * (m.choose K : ℝ) :=
        (pow_le_pow_left₀ (by positivity) hmK K).trans h1
      have hKf_pos : (0 : ℝ) < (K.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos K)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn_pos.ne'
      rw [div_le_iff₀ hKf_pos]
      calc ((B : ℝ) / 4) ^ K
          = ((B : ℝ) * (n : ℝ) / 2) ^ K * (1 / (2 * (n : ℝ))) ^ K := by
            rw [← mul_pow]; congr 1; field_simp [hn_ne]; ring
        _ ≤ ((K.factorial : ℝ) * (m.choose K : ℝ)) * (1 / (2 * (n : ℝ))) ^ K :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (m.choose K : ℝ) * (1 / (2 * (n : ℝ))) ^ K * (K.factorial : ℝ) := by ring
    have hbern : (1 / 2 : ℝ) ^ B ≤ (1 - 1 / (2 * (n : ℝ))) ^ (m - K) := by
      have hle1 : 1 - 1 / (2 * (n : ℝ)) ≤ 1 := by
        linarith [show (0 : ℝ) ≤ 1 / (2 * (n : ℝ)) by positivity]
      have hpow_mono : (1 - 1 / (2 * (n : ℝ))) ^ m ≤ (1 - 1 / (2 * (n : ℝ))) ^ (m - K) :=
        pow_le_pow_of_le_one h1_sub_nn hle1 (Nat.sub_le m K)
      have hstep : (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (n : ℝ))) ^ n := by
        have hb := one_add_mul_le_pow (a := -(1 / (2 * (n : ℝ))))
          (by
            have : 1 / (2 * (n : ℝ)) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn_ge2]
            linarith) n
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn_pos.ne'
        have hlhs : 1 + (n : ℝ) * -(1 / (2 * (n : ℝ))) = 1 / 2 := by field_simp [hn_ne]; ring
        rw [hlhs, show (1 : ℝ) + -(1 / (2 * (n : ℝ))) = 1 - 1 / (2 * (n : ℝ)) by ring] at hb
        exact hb
      have hpowB : (1 / 2 : ℝ) ^ B ≤ (1 - 1 / (2 * (n : ℝ))) ^ m := by
        have hm_eq : m = n * B := Nat.mul_comm B n
        rw [hm_eq, pow_mul]
        exact pow_le_pow_left₀ (by norm_num) hstep B
      exact hpowB.trans hpow_mono
    exact mul_le_mul hch_ge hbern (by positivity) (by positivity)
  have hp2_le : p2 ≤ (8 / 7) * p1 ^ 2 := by
    have hch_le : ((m.choose K * (m - K).choose K : ℕ) : ℝ) ≤ (m.choose K : ℝ) ^ 2 := by
      have hnat : m.choose K * (m - K).choose K ≤ m.choose K * m.choose K :=
        Nat.mul_le_mul_left _ (Nat.choose_le_choose K (Nat.sub_le m K))
      rw [sq]
      exact_mod_cast hnat
    have hbern2 : (7 / 8 : ℝ) ≤ (1 - 1 / (2 * (n : ℝ))) ^ (2 * K) := by
      have hb := one_add_mul_le_pow (a := -(1 / (2 * (n : ℝ))))
        (by
          have : 1 / (2 * (n : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn_ge2]
          linarith) (2 * K)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn_pos.ne'
      have hKn : (K : ℝ) / (n : ℝ) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hR : 8 * (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge8K
        linarith
      have hlhs : 1 + ((2 * K : ℕ) : ℝ) * -(1 / (2 * (n : ℝ))) = 1 - (K : ℝ) / (n : ℝ) := by
        push_cast; field_simp [hn_ne]; ring
      rw [hlhs, show (1 : ℝ) + -(1 / (2 * (n : ℝ))) = 1 - 1 / (2 * (n : ℝ)) by ring] at hb
      linarith
    have htail_le : (7 / 8 : ℝ) * (1 - 1 / (n : ℝ)) ^ (m - 2 * K) ≤
        (1 - 1 / (2 * (n : ℝ))) ^ (2 * (m - K)) := by
      have hsq : 1 - 1 / (n : ℝ) ≤ (1 - 1 / (2 * (n : ℝ))) ^ 2 := by
        have : (1 - 1 / (2 * (n : ℝ))) ^ 2 - (1 - 1 / (n : ℝ)) =
            (1 / (2 * (n : ℝ))) ^ 2 := by ring
        nlinarith [sq_nonneg (1 / (2 * (n : ℝ)))]
      have hpow1 : (1 - 1 / (n : ℝ)) ^ (m - 2 * K) ≤
          (1 - 1 / (2 * (n : ℝ))) ^ (2 * (m - 2 * K)) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ h1_sub2_nn hsq (m - 2 * K)
      have hexp : 2 * K + 2 * (m - 2 * K) = 2 * (m - K) := by omega
      calc (7 / 8 : ℝ) * (1 - 1 / (n : ℝ)) ^ (m - 2 * K)
          ≤ (1 - 1 / (2 * (n : ℝ))) ^ (2 * K) *
              (1 - 1 / (2 * (n : ℝ))) ^ (2 * (m - 2 * K)) :=
            mul_le_mul hbern2 hpow1 (by positivity) (by positivity)
        _ = (1 - 1 / (2 * (n : ℝ))) ^ (2 * (m - K)) := by rw [← pow_add, hexp]
    have hp1_sq : p1 ^ 2 = (m.choose K : ℝ) ^ 2 * (1 / (2 * (n : ℝ))) ^ (2 * K) *
        (1 - 1 / (2 * (n : ℝ))) ^ (2 * (m - K)) := by
      simp only [p1, mul_pow, ← pow_mul, mul_comm K 2, mul_comm (m - K) 2]
    have h78 : (7 / 8 : ℝ) * p2 ≤ p1 ^ 2 := by
      rw [hp1_sq]
      calc (7 / 8 : ℝ) * p2
          = ((m.choose K * (m - K).choose K : ℕ) : ℝ) * (1 / (2 * (n : ℝ))) ^ (2 * K) *
              ((7 / 8 : ℝ) * (1 - 1 / (n : ℝ)) ^ (m - 2 * K)) := by simp only [p2]; ring
        _ ≤ (m.choose K : ℝ) ^ 2 * (1 / (2 * (n : ℝ))) ^ (2 * K) *
              (1 - 1 / (2 * (n : ℝ))) ^ (2 * (m - K)) := by
            gcongr
    linarith
  let U : Set (Fin m → ℕ) := ⋃ a : Fin n, Ev a
  have hmeas_Ev : ∀ a : Fin n, MeasurableSet (Ev a) := fun _ => .of_discrete
  have hmeas_U : MeasurableSet U := MeasurableSet.iUnion hmeas_Ev
  let Z : (Fin m → ℕ) → ℝ := fun S => ∑ a : Fin n, Set.indicator (Ev a) (1 : (Fin m → ℕ) → ℝ) S
  have hint_ind : ∀ a : Fin n, Integrable (Set.indicator (Ev a) (1 : (Fin m → ℕ) → ℝ)) ν :=
    fun a => (integrable_const (1 : ℝ)).indicator (hmeas_Ev a)
  have hint_Z : Integrable Z ν := integrable_finsetSum Finset.univ fun a _ => hint_ind a
  have hsq_eq : (fun S => Z S ^ 2) = fun S => ∑ a : Fin n, ∑ b : Fin n,
      Set.indicator (Ev a ∩ Ev b) (1 : (Fin m → ℕ) → ℝ) S := by
    ext S
    simp only [Z, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases ha : S ∈ Ev a <;> by_cases hb : S ∈ Ev b <;> simp [Set.indicator, ha, hb]
  have hint_pair : ∀ a b : Fin n,
      Integrable (Set.indicator (Ev a ∩ Ev b) (1 : (Fin m → ℕ) → ℝ)) ν := fun a b =>
    (integrable_const (1 : ℝ)).indicator ((hmeas_Ev a).inter (hmeas_Ev b))
  have hint_Z2 : Integrable (fun S => Z S ^ 2) ν := by
    rw [hsq_eq]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint_pair a b
  set EZ : ℝ := ∫ S, Z S ∂ν
  set EZ2 : ℝ := ∫ S, Z S ^ 2 ∂ν
  set P : ℝ := (ν U).toReal
  have hEZ : EZ = (n : ℝ) * p1 := by
    simp only [EZ, Z]
    rw [integral_finsetSum _ fun a _ => hint_ind a]
    have hterm : ∀ a : Fin n,
        ∫ S, Set.indicator (Ev a) (1 : (Fin m → ℕ) → ℝ) S ∂ν = p1 := fun a => by
      rw [integral_indicator_one (hmeas_Ev a), Measure.real, hν_Ev a]
    simp [hterm]
  have hEZ_ge2 : 2 ≤ EZ := by
    rw [hEZ]
    exact hnc0.trans (mul_le_mul_of_nonneg_left hp1_ge_c0 (Nat.cast_nonneg n))
  have hEZ2_le : EZ2 ≤ (23 / 14) * EZ ^ 2 := by
    have hEZ2_sum : EZ2 = ∑ a : Fin n, ∑ b : Fin n, (ν (Ev a ∩ Ev b)).toReal := by
      simp only [EZ2, hsq_eq]
      rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint_pair a b]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun b _ => hint_pair a b]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_indicator_one ((hmeas_Ev a).inter (hmeas_Ev b)), Measure.real]
    have hrow : ∀ a : Fin n, ∑ b : Fin n, (ν (Ev a ∩ Ev b)).toReal ≤ p1 + (n : ℝ) * p2 := by
      intro a
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Set.inter_self, hν_Ev a]
      have hoff : ∀ b ∈ Finset.univ.erase a, (ν (Ev a ∩ Ev b)).toReal = p2 := fun b hb =>
        hν_pair a b (Finset.ne_of_mem_erase hb).symm
      rw [Finset.sum_congr rfl hoff, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      have hp2_nn : 0 ≤ p2 := by positivity
      have hle_n : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      nlinarith
    have htot : EZ2 ≤ (n : ℝ) * p1 + (n : ℝ) ^ 2 * p2 := by
      rw [hEZ2_sum]
      calc ∑ a : Fin n, ∑ b : Fin n, (ν (Ev a ∩ Ev b)).toReal
          ≤ ∑ _a : Fin n, (p1 + (n : ℝ) * p2) := Finset.sum_le_sum fun a _ => hrow a
        _ = (n : ℝ) * (p1 + (n : ℝ) * p2) := by rw [Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
        _ = (n : ℝ) * p1 + (n : ℝ) ^ 2 * p2 := by ring
    have h1 : (n : ℝ) ^ 2 * p2 ≤ (8 / 7) * EZ ^ 2 := by
      rw [hEZ, mul_pow]
      nlinarith
    nlinarith
  have hP_pos : 0 < P := by
    have h0_mem : Ev ⟨0, hn_pos⟩ ⊆ U := Set.subset_iUnion Ev ⟨0, hn_pos⟩
    have hle : p1 ≤ P := by
      rw [← hν_Ev ⟨0, hn_pos⟩]
      exact ENNReal.toReal_mono (measure_ne_top ν U) (measure_mono h0_mem)
    linarith [hc0_pos, hp1_ge_c0]
  have hPZ : EZ ^ 2 ≤ P * EZ2 := by
    have hint_U : Integrable (Set.indicator U (1 : (Fin m → ℕ) → ℝ)) ν :=
      (integrable_const (1 : ℝ)).indicator hmeas_U
    have hquad_nn : 0 ≤ ∫ S, (P * Z S - EZ * Set.indicator U (1 : (Fin m → ℕ) → ℝ) S) ^ 2 ∂ν :=
      integral_nonneg fun _ => sq_nonneg _
    have hexp_eq : (fun S => (P * Z S - EZ * Set.indicator U (1 : (Fin m → ℕ) → ℝ) S) ^ 2) =
        fun S => P ^ 2 * Z S ^ 2 - 2 * P * EZ * Z S +
          EZ ^ 2 * Set.indicator U (1 : (Fin m → ℕ) → ℝ) S := by
      ext S
      have hZU : Z S * Set.indicator U (1 : (Fin m → ℕ) → ℝ) S = Z S := by
        by_cases hS : S ∈ U
        · simp [Set.indicator, hS]
        · have hZ0 : Z S = 0 := by
            simp only [Z]
            refine Finset.sum_eq_zero fun a _ => ?_
            have hna : S ∉ Ev a := fun ha => hS (Set.mem_iUnion.2 ⟨a, ha⟩)
            simp [Set.indicator, hna]
          simp [hZ0]
      have hU2 : (Set.indicator U (1 : (Fin m → ℕ) → ℝ) S) ^ 2 =
          Set.indicator U (1 : (Fin m → ℕ) → ℝ) S := by
        by_cases hS : S ∈ U <;> simp [Set.indicator, hS]
      calc (P * Z S - EZ * Set.indicator U (1 : (Fin m → ℕ) → ℝ) S) ^ 2
          = P ^ 2 * Z S ^ 2 - 2 * P * EZ * (Z S * Set.indicator U (1 : (Fin m → ℕ) → ℝ) S) +
              EZ ^ 2 * (Set.indicator U (1 : (Fin m → ℕ) → ℝ) S) ^ 2 := by ring
        _ = P ^ 2 * Z S ^ 2 - 2 * P * EZ * Z S +
              EZ ^ 2 * Set.indicator U (1 : (Fin m → ℕ) → ℝ) S := by rw [hZU, hU2]
    have hint1 : Integrable (fun S => P ^ 2 * Z S ^ 2) ν := hint_Z2.const_mul _
    have hint2 : Integrable (fun S => 2 * P * EZ * Z S) ν := hint_Z.const_mul _
    have hint3 : Integrable (fun S => EZ ^ 2 * Set.indicator U (1 : (Fin m → ℕ) → ℝ) S) ν :=
      hint_U.const_mul _
    rw [hexp_eq, integral_add (f := fun S => P ^ 2 * Z S ^ 2 - 2 * P * EZ * Z S)
      (g := fun S => EZ ^ 2 * Set.indicator U (1 : (Fin m → ℕ) → ℝ) S) (hint1.sub hint2) hint3,
      integral_sub hint1 hint2, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_indicator_one hmeas_U, Measure.real] at hquad_nn
    change 0 ≤ P ^ 2 * EZ2 - 2 * P * EZ * EZ + EZ ^ 2 * P at hquad_nn
    have hfac : 0 ≤ P * (P * EZ2 - EZ ^ 2) := by
      have heq : P ^ 2 * EZ2 - 2 * P * EZ * EZ + EZ ^ 2 * P = P * (P * EZ2 - EZ ^ 2) := by ring
      linarith
    have hsub : 0 ≤ P * EZ2 - EZ ^ 2 := nonneg_of_mul_nonneg_right hfac hP_pos
    linarith
  have hP_ge : (14 / 23 : ℝ) ≤ P := by
    have hstep : EZ ^ 2 ≤ P * ((23 / 14) * EZ ^ 2) :=
      hPZ.trans (mul_le_mul_of_nonneg_left hEZ2_le hP_pos.le)
    have hEZ2_pos : 0 < EZ ^ 2 := sq_pos_of_pos (by linarith)
    have hmul : (14 / 23 : ℝ) * EZ ^ 2 ≤ P * EZ ^ 2 := by
      have : (14 / 23 : ℝ) * (P * ((23 / 14) * EZ ^ 2)) = P * EZ ^ 2 := by ring
      have h1 := mul_le_mul_of_nonneg_left hstep (by norm_num : (0 : ℝ) ≤ 14 / 23)
      linarith
    exact le_of_mul_le_mul_right hmul hEZ2_pos
  have hGood_sub : Good ⊆ Uᶜ := by
    intro S hSG hSU
    obtain ⟨a, hSa⟩ := Set.mem_iUnion.1 hSU
    exact Set.disjoint_left.1 (hGood_disj a) hSG hSa
  have hGood_le : ν Good ≤ ENNReal.ofReal (9 / 23) := by
    calc ν Good ≤ ν Uᶜ := measure_mono hGood_sub
      _ = 1 - ν U := prob_compl_eq_one_sub hmeas_U
      _ = ENNReal.ofReal (1 - P) := by
          rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
            ENNReal.ofReal_toReal (measure_ne_top ν U)]
      _ ≤ ENNReal.ofReal (9 / 23) := ENNReal.ofReal_le_ofReal (by linarith)
  exact hGood_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))

end Papers.arxiv_2502_13653
