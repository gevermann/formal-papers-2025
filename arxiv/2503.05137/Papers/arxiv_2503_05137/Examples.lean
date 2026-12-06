module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek S Borkar, S Sowmya, Raghavendra
   Tripathi, "Small noise limits of Markov chains and the PageRank", arXiv:2503.05137,
   https://arxiv.org/abs/2503.05137v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.OcinneidePerturbation

/-!
# PageRank and Bradley--Terry Random Walk Examples

This module formalizes the three finite-state Markov chain examples illustrating explicit
arborescence-based stationary distribution formulas and Bradley--Terry random walks:

1. **Simple random walk on a directed graph**: transition matrix `srwMatrix` with out-neighborhoods
   `outNeighbors` and out-degrees `outDegree`, row-stochasticity `isStochasticMatrix_srwMatrix`,
   valid graph-supported rooted in-arborescences `validArbSet`, exact arborescence weight
   formulas `arborescenceWeight_srwMatrix`, `arborescenceWeight_srwMatrix_eq_zero`, and
   `arborescenceWeight_srwMatrix_ite`, total weight sum `treeWeightSum_srwMatrix`, and the
   explicit stationary distribution identity `stationary_srwMatrix_eq` showing that $\pi(r)$ is
   proportional to the product of the out-degree of $r$ and the number of in-arborescences rooted
   at $r$.
2. **Node-weighted Bradley--Terry random walk**: transition matrix `btNodeMatrix` with total
   out-neighbor weight `btTotalOutWeight`, row-stochasticity `isStochasticMatrix_btNodeMatrix`,
   in-degree `arbInDeg` and leaf set `arbLeaves` of a functional graph, the exact arborescence
   weight formula `arborescenceWeight_btNodeMatrix_repaired` accounting for internal-vertex
   branching multiplicities $\prod_{v \notin L(A)} w(v)^{\mathrm{inDeg}_A(v) - 1}$, the
   repaired stationary distribution formula `stationary_btNodeMatrix_repaired`, and the
   non-branching specialization `stationary_btNodeMatrix_of_noBranching` (such as path
   arborescences) where the branching factor equals $1$.
3. **Edge-weighted Bradley--Terry / Negahban--Oh--Shah random walk**: lazy pairwise-comparison
   transition matrix `btEdgeMatrix`, off-diagonal evaluation `btEdgeMatrix_apply_of_ne`,
   row-stochasticity `isStochasticMatrix_btEdgeMatrix`, and concrete nontrivial witnesses on
   `Fin 3`.

## Main declarations

* Simple random walk: `outNeighbors`, `outNeighbors_def`, `mem_outNeighbors`, `outDegree`,
  `outDegree_def`, `srwMatrix`, `srwMatrix_def`, `srwMatrix_apply`,
  `isStochasticMatrix_srwMatrix`, `validArbSet`, `validArbSet_def`, `mem_validArbSet`,
  `arborescenceWeight_srwMatrix`, `arborescenceWeight_srwMatrix_eq_zero`,
  `arborescenceWeight_srwMatrix_ite`, `treeWeightSum_srwMatrix`, `stationary_srwMatrix_eq`.
* Node-weighted Bradley--Terry walk: `btTotalOutWeight`, `btTotalOutWeight_def`,
  `btTotalOutWeight_pos`, `btNodeMatrix`, `btNodeMatrix_def`, `btNodeMatrix_apply`,
  `isStochasticMatrix_btNodeMatrix`, `arbInDeg`, `arbInDeg_def`, `arbLeaves`, `arbLeaves_def`,
  `mem_arbLeaves`, `branchingFactor_eq_one_of_le_one`,
  `arborescenceWeight_btNodeMatrix_repaired`, `treeWeightSum_btNodeMatrix_repaired`,
  `stationary_btNodeMatrix_repaired`, `stationary_btNodeMatrix_of_noBranching`.
* Edge-weighted Bradley--Terry walk: `btEdgeMatrix`, `btEdgeMatrix_def`,
  `btEdgeMatrix_apply_diag`, `btEdgeMatrix_apply_ne`, `btEdgeMatrix_apply_of_ne`,
  `isStochasticMatrix_btEdgeMatrix`.
* Concrete witnesses on `Fin 3`: `finThreeCompleteRel`, `finThreeCompleteRel_iff`,
  `finThreeNodeWeights`, `finThreeNodeWeights_def`, `finThreeEdgeWeights`,
  `finThreeEdgeWeights_def`, `isStochasticMatrix_srwMatrix_fin_three`,
  `isStochasticMatrix_btNodeMatrix_fin_three`, `isStochasticMatrix_btEdgeMatrix_fin_three`,
  `exists_nontrivial_fin_three_stochastic_witness`, `arbInDeg_fin_three_star_witness`,
  `arbInDeg_fin_three_path_witness`.

## Source correspondence

Formalizes Section 5 of Borkar, Sowmya, and Tripathi (`arXiv:2503.05137v2`):
* Simple random walk PageRank formula: `srwMatrix`, `isStochasticMatrix_srwMatrix`,
  `arborescenceWeight_srwMatrix`, `treeWeightSum_srwMatrix`, `stationary_srwMatrix_eq`.
* Node-weighted Bradley--Terry random walk: `btNodeMatrix`, `isStochasticMatrix_btNodeMatrix`,
  `arborescenceWeight_btNodeMatrix_repaired`, `stationary_btNodeMatrix_repaired`,
  `stationary_btNodeMatrix_of_noBranching`.
* Edge-weighted Bradley--Terry random walk: `btEdgeMatrix`, `btEdgeMatrix_apply_of_ne`,
  `isStochasticMatrix_btEdgeMatrix`.

## Formalization Notes

In the node-weighted Bradley--Terry random walk example (Example 5.2) of `arXiv:2503.05137v2`,
the weight of a rooted in-arborescence $A$ rooted at $r$ equals
$\frac{\prod_{v \in S} w_v}{\prod_{v \in S} W(v)} \cdot
\frac{W(r) \prod_{v \notin L(A)} w_v^{\mathrm{inDeg}_A(v) - 1}}{\prod_{j \in L(A)} w_j}$,
which carries the additional internal-vertex branching factor
$\prod_{v \notin L(A)} w_v^{\mathrm{inDeg}_A(v) - 1}$ whenever an internal vertex $v \notin L(A)$
has in-degree $\mathrm{inDeg}_A(v) \ge 2$ in $A$. This factor reduces to $1$ when every vertex
has in-degree at most $1$ in $A$ (for instance, when $A$ is a directed path). Both the general
repaired identity (`arborescenceWeight_btNodeMatrix_repaired`, `stationary_btNodeMatrix_repaired`)
and the non-branching specialization (`stationary_btNodeMatrix_of_noBranching`) are proved here.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2503_05137

/-! ### 1. Simple random walk on a directed graph -/

section SimpleRandomWalk

variable {S : Type*} [Fintype S]

/-- The finite set of out-neighbors of vertex `i` with respect to edge relation `E`. -/
def outNeighbors (E : S → S → Prop) [DecidableRel E] (i : S) : Finset S :=
  Finset.univ.filter (E i)

/-- Definitional equality for `outNeighbors`. -/
lemma outNeighbors_def (E : S → S → Prop) [DecidableRel E] (i : S) :
    outNeighbors E i = Finset.univ.filter (E i) := by rfl

/-- Membership characterization for `outNeighbors`. -/
@[simp, grind =]
lemma mem_outNeighbors (E : S → S → Prop) [DecidableRel E] (i j : S) :
    j ∈ outNeighbors E i ↔ E i j := by
  simp [outNeighbors_def]

/-- The out-degree of vertex `i` with respect to edge relation `E`. -/
def outDegree (E : S → S → Prop) [DecidableRel E] (i : S) : ℕ :=
  (outNeighbors E i).card

/-- Definitional equality for `outDegree`. -/
lemma outDegree_def (E : S → S → Prop) [DecidableRel E] (i : S) :
    outDegree E i = (outNeighbors E i).card := by rfl

/-- Transition matrix of the simple random walk on a directed graph with edge relation `E`:
from `i`, jump uniformly at random to one of its out-neighbors. -/
noncomputable def srwMatrix (E : S → S → Prop) [DecidableRel E] : Matrix S S ℝ :=
  Matrix.of fun i j ↦ if E i j then (outDegree E i : ℝ)⁻¹ else 0

/-- Definitional equality for `srwMatrix`. -/
lemma srwMatrix_def (E : S → S → Prop) [DecidableRel E] :
    srwMatrix E = Matrix.of fun i j ↦ if E i j then (outDegree E i : ℝ)⁻¹ else 0 := by rfl

/-- Entrywise evaluation of `srwMatrix`. -/
@[simp, grind =]
lemma srwMatrix_apply (E : S → S → Prop) [DecidableRel E] (i j : S) :
    srwMatrix E i j = if E i j then (outDegree E i : ℝ)⁻¹ else 0 := by rfl

/-- When every vertex has positive out-degree, `srwMatrix E` is row-stochastic. -/
theorem isStochasticMatrix_srwMatrix (E : S → S → Prop) [DecidableRel E]
    (hdeg : ∀ i, 0 < outDegree E i) :
    ProbabilityTheory.IsStochasticMatrix (srwMatrix E) := by
  refine (ProbabilityTheory.isStochasticMatrix_iff _).mpr ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [srwMatrix_apply]
    split_ifs
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  · have hpos : (0 : ℝ) < outDegree E i := Nat.cast_pos.mpr (hdeg i)
    calc ∑ j : S, srwMatrix E i j
        = ∑ j : S, if E i j then (outDegree E i : ℝ)⁻¹ else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ srwMatrix_apply E i j
      _ = ∑ _j ∈ outNeighbors E i, (outDegree E i : ℝ)⁻¹ := by
          rw [outNeighbors_def, Finset.sum_filter]
      _ = (outDegree E i : ℝ) * (outDegree E i : ℝ)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul, outDegree_def]
      _ = 1 := mul_inv_cancel₀ hpos.ne'

variable [DecidableEq S]

/-- The finite set of all functional maps `f : S → S` forming a rooted in-arborescence at `r`
whose non-root transitions all lie in the directed edge relation `E`. -/
noncomputable def validArbSet (E : S → S → Prop) [DecidableRel E] (r : S) : Finset (S → S) := by
  classical
  exact Finset.univ.filter fun f ↦
    Matrix.IsInArborescence r f ∧ ∀ x ∈ Finset.univ.erase r, E x (f x)

/-- Definitional equality for `validArbSet`. -/
lemma validArbSet_def (E : S → S → Prop) [DecidableRel E] (r : S) :
    validArbSet E r =
      let _ := Classical.decPred (Matrix.IsInArborescence r)
      Finset.univ.filter fun f ↦
        Matrix.IsInArborescence r f ∧ ∀ x ∈ Finset.univ.erase r, E x (f x) := by
  classical
  unfold validArbSet
  congr

/-- Membership characterization for `validArbSet`. -/
@[simp, grind =]
lemma mem_validArbSet (E : S → S → Prop) [DecidableRel E] (r : S) (f : S → S) :
    f ∈ validArbSet E r ↔
      Matrix.IsInArborescence r f ∧ ∀ x ∈ Finset.univ.erase r, E x (f x) := by
  classical
  rw [validArbSet_def]
  simp

/-- For any transition matrix supported on `E`, the rooted in-arborescence weight sum equals
the sum of weights restricted to `validArbSet E r`. -/
private lemma treeWeightSum_eq_sum_validArbSet (E : S → S → Prop) [DecidableRel E]
    {P : Matrix S S ℝ} (hP0 : ∀ i j, ¬ E i j → P i j = 0) (r : S) :
    Matrix.treeWeightSum P r = ∑ f ∈ validArbSet E r, Matrix.arborescenceWeight P r f := by
  classical
  rw [Matrix.treeWeightSum_def]
  let arbSet : Finset (S → S) := Finset.univ.filter (Matrix.IsInArborescence r)
  let e : {f : S → S // Matrix.IsInArborescence r f} ≃ {f : S → S // f ∈ arbSet} :=
    Equiv.subtypeEquivRight fun f ↦ by simp [arbSet]
  have hsum1 :
      (∑ f : {f : S → S // Matrix.IsInArborescence r f}, Matrix.arborescenceWeight P r f.1) =
        ∑ f ∈ arbSet, Matrix.arborescenceWeight P r f := by
    calc (∑ f : {f : S → S // Matrix.IsInArborescence r f}, Matrix.arborescenceWeight P r f.1)
        = ∑ f : {f : S → S // f ∈ arbSet}, Matrix.arborescenceWeight P r f.1 :=
          Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
      _ = ∑ f ∈ arbSet, Matrix.arborescenceWeight P r f :=
          (Finset.sum_subtype arbSet (fun _ ↦ Iff.rfl) (Matrix.arborescenceWeight P r)).symm
  rw [hsum1, ← Finset.sum_filter_add_sum_filter_not arbSet
    (fun f ↦ ∀ x ∈ Finset.univ.erase r, E x (f x)) (Matrix.arborescenceWeight P r)]
  have hvalid : arbSet.filter (fun f ↦ ∀ x ∈ Finset.univ.erase r, E x (f x)) = validArbSet E r := by
    ext f
    simp [arbSet, mem_validArbSet]
  have hzero :
      ∑ f ∈ arbSet.filter (fun f ↦ ¬ ∀ x ∈ Finset.univ.erase r, E x (f x)),
        Matrix.arborescenceWeight P r f = 0 := by
    refine Finset.sum_eq_zero fun f hf ↦ ?_
    have hnot : ∃ x ∈ Finset.univ.erase r, ¬ E x (f x) := by
      have hmem := (Finset.mem_filter.mp hf).2
      push Not at hmem
      exact hmem
    obtain ⟨x, hx, hnEx⟩ := hnot
    rw [Matrix.arborescenceWeight_def]
    exact Finset.prod_eq_zero hx (hP0 x (f x) hnEx)
  rw [hvalid, hzero, add_zero]

/-- For the simple random walk matrix `srwMatrix E`, every graph-supported in-arborescence
rooted at `r` has weight `outDegree E r * ∏ j, (outDegree E j)⁻¹`. -/
theorem arborescenceWeight_srwMatrix (E : S → S → Prop) [DecidableRel E]
    (hdeg : ∀ i, 0 < outDegree E i) {r : S} {f : S → S} :
    Matrix.IsInArborescence r f →
    (∀ x ∈ Finset.univ.erase r, E x (f x)) →
    Matrix.arborescenceWeight (srwMatrix E) r f =
      (outDegree E r : ℝ) * ∏ j : S, (outDegree E j : ℝ)⁻¹ := by
  intro _ hE
  have hr_pos : (0 : ℝ) < outDegree E r := Nat.cast_pos.mpr (hdeg r)
  calc Matrix.arborescenceWeight (srwMatrix E) r f
      = ∏ x ∈ Finset.univ.erase r, srwMatrix E x (f x) :=
        Matrix.arborescenceWeight_def (srwMatrix E) r f
    _ = ∏ x ∈ Finset.univ.erase r, (outDegree E x : ℝ)⁻¹ := by
        refine Finset.prod_congr rfl fun x hx ↦ ?_
        rw [srwMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd (hE x hx) h]
    _ = ((outDegree E r : ℝ) * (outDegree E r : ℝ)⁻¹) *
          ∏ x ∈ Finset.univ.erase r, (outDegree E x : ℝ)⁻¹ := by
        rw [mul_inv_cancel₀ hr_pos.ne', one_mul]
    _ = (outDegree E r : ℝ) *
          ((outDegree E r : ℝ)⁻¹ * ∏ x ∈ Finset.univ.erase r, (outDegree E x : ℝ)⁻¹) :=
        mul_assoc _ _ _
    _ = (outDegree E r : ℝ) * ∏ j : S, (outDegree E j : ℝ)⁻¹ := by
        rw [Finset.mul_prod_erase Finset.univ (fun j : S ↦ (outDegree E j : ℝ)⁻¹)
          (Finset.mem_univ r)]

/-- Any functional map `f : S → S` having at least one non-root transition outside `E` has zero
arborescence weight under `srwMatrix E`. -/
theorem arborescenceWeight_srwMatrix_eq_zero (E : S → S → Prop) [DecidableRel E]
    {r : S} {f : S → S} (hnot : ∃ x ∈ Finset.univ.erase r, ¬ E x (f x)) :
    Matrix.arborescenceWeight (srwMatrix E) r f = 0 := by
  obtain ⟨x, hx, hnEx⟩ := hnot
  rw [Matrix.arborescenceWeight_def]
  exact Finset.prod_eq_zero hx (by simp [srwMatrix_apply, hnEx])

/-- Combined conditional evaluation of `Matrix.arborescenceWeight (srwMatrix E) r f` for any
in-arborescence `f` rooted at `r`. -/
theorem arborescenceWeight_srwMatrix_ite (E : S → S → Prop) [DecidableRel E]
    (hdeg : ∀ i, 0 < outDegree E i) {r : S} {f : S → S} :
    Matrix.IsInArborescence r f →
    Matrix.arborescenceWeight (srwMatrix E) r f =
      if ∀ x ∈ Finset.univ.erase r, E x (f x) then
        (outDegree E r : ℝ) * ∏ j : S, (outDegree E j : ℝ)⁻¹
      else 0 := by
  intro hf
  split_ifs with hE
  · exact arborescenceWeight_srwMatrix E hdeg hf hE
  · push Not at hE
    exact arborescenceWeight_srwMatrix_eq_zero E hE

/-- Total arborescence weight at root `r` for the simple random walk on `E`. -/
theorem treeWeightSum_srwMatrix (E : S → S → Prop) [DecidableRel E]
    (hdeg : ∀ i, 0 < outDegree E i) (r : S) :
    Matrix.treeWeightSum (srwMatrix E) r =
      ((validArbSet E r).card : ℝ) * (outDegree E r : ℝ) * ∏ j : S, (outDegree E j : ℝ)⁻¹ := by
  rw [treeWeightSum_eq_sum_validArbSet E (fun i j hij ↦ by simp [srwMatrix_apply, hij]) r]
  calc ∑ f ∈ validArbSet E r, Matrix.arborescenceWeight (srwMatrix E) r f
      = ∑ _f ∈ validArbSet E r, (outDegree E r : ℝ) * ∏ j : S, (outDegree E j : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun f hf ↦ ?_
        obtain ⟨hf_arb, hf_edge⟩ := (mem_validArbSet E r f).mp hf
        exact arborescenceWeight_srwMatrix E hdeg hf_arb hf_edge
    _ = ((validArbSet E r).card : ℝ) *
          ((outDegree E r : ℝ) * ∏ j : S, (outDegree E j : ℝ)⁻¹) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((validArbSet E r).card : ℝ) * (outDegree E r : ℝ) *
          ∏ j : S, (outDegree E j : ℝ)⁻¹ := (mul_assoc _ _ _).symm

/-- Explicit PageRank / simple-random-walk stationary distribution formula: for an irreducible
simple random walk on a directed graph, $\pi(r)$ is proportional to the product of the out-degree
of $r$ and the number of graph-supported in-arborescences rooted at $r$. -/
theorem stationary_srwMatrix_eq (E : S → S → Prop) [DecidableRel E]
    (hdeg : ∀ i, 0 < outDegree E i) (hIrr : (srwMatrix E).IsIrreducible)
    {π : S → ℝ} (hstat : ProbabilityTheory.IsStationaryMeasure (srwMatrix E) π)
    (hprob : ProbabilityTheory.IsProbDist π) (r : S) :
    π r = ((outDegree E r : ℝ) * ((validArbSet E r).card : ℝ)) /
      ∑ j : S, (outDegree E j : ℝ) * ((validArbSet E j).card : ℝ) := by
  rw [Matrix.stationary_eq_treeWeightSum_div
    (isStochasticMatrix_srwMatrix E hdeg) hIrr hstat hprob r]
  set C : ℝ := ∏ k : S, (outDegree E k : ℝ)⁻¹
  have hC : C ≠ 0 :=
    (Finset.prod_pos fun k _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (hdeg k))).ne'
  have hterm (j : S) :
      Matrix.treeWeightSum (srwMatrix E) j =
        ((outDegree E j : ℝ) * ((validArbSet E j).card : ℝ)) * C := by
    rw [treeWeightSum_srwMatrix E hdeg j]
    ring
  rw [hterm r]
  simp_rw [hterm]
  rw [← Finset.sum_mul, mul_div_mul_right _ _ hC]

end SimpleRandomWalk

/-! ### 2. Node-weighted Bradley--Terry random walk -/

section BradleyTerryNode

variable {S : Type*} [Fintype S]

/-- Total out-neighbor weight $W(i) = \sum_{k \in N(i)} w_k$ at node `i`. -/
def btTotalOutWeight (E : S → S → Prop) [DecidableRel E] (w : S → ℝ) (i : S) : ℝ :=
  ∑ k ∈ outNeighbors E i, w k

/-- Definitional equality for `btTotalOutWeight`. -/
lemma btTotalOutWeight_def (E : S → S → Prop) [DecidableRel E] (w : S → ℝ) (i : S) :
    btTotalOutWeight E w i = ∑ k ∈ outNeighbors E i, w k := by rfl

/-- When all node weights are positive and every vertex has at least one out-neighbor,
`btTotalOutWeight E w i` is strictly positive. -/
lemma btTotalOutWeight_pos (E : S → S → Prop) [DecidableRel E] {w : S → ℝ}
    (hw : ∀ i, 0 < w i) (hne : ∀ i, (outNeighbors E i).Nonempty) (i : S) :
    0 < btTotalOutWeight E w i :=
  Finset.sum_pos (fun k _ ↦ hw k) (hne i)

/-- Node-weighted Bradley--Terry transition matrix: from `i`, jump to out-neighbor `j` with
probability $w_j / W(i)$. -/
noncomputable def btNodeMatrix (E : S → S → Prop) [DecidableRel E] (w : S → ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j ↦ if E i j then w j / btTotalOutWeight E w i else 0

/-- Definitional equality for `btNodeMatrix`. -/
lemma btNodeMatrix_def (E : S → S → Prop) [DecidableRel E] (w : S → ℝ) :
    btNodeMatrix E w =
      Matrix.of fun i j ↦ if E i j then w j / btTotalOutWeight E w i else 0 := by rfl

/-- Entrywise evaluation of `btNodeMatrix`. -/
@[simp, grind =]
lemma btNodeMatrix_apply (E : S → S → Prop) [DecidableRel E] (w : S → ℝ) (i j : S) :
    btNodeMatrix E w i j = if E i j then w j / btTotalOutWeight E w i else 0 := by rfl

/-- Under positive node weights and nonempty out-neighborhoods, `btNodeMatrix E w` is
row-stochastic. -/
theorem isStochasticMatrix_btNodeMatrix (E : S → S → Prop) [DecidableRel E] {w : S → ℝ}
    (hw : ∀ i, 0 < w i) (hne : ∀ i, (outNeighbors E i).Nonempty) :
    ProbabilityTheory.IsStochasticMatrix (btNodeMatrix E w) := by
  refine (ProbabilityTheory.isStochasticMatrix_iff _).mpr ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [btNodeMatrix_apply]
    split_ifs
    · exact div_nonneg (hw j).le (btTotalOutWeight_pos E hw hne i).le
    · exact le_rfl
  · have hW : btTotalOutWeight E w i ≠ 0 := (btTotalOutWeight_pos E hw hne i).ne'
    calc ∑ j : S, btNodeMatrix E w i j
        = ∑ j : S, if E i j then w j / btTotalOutWeight E w i else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ btNodeMatrix_apply E w i j
      _ = ∑ j ∈ outNeighbors E i, w j / btTotalOutWeight E w i := by
          rw [outNeighbors_def, Finset.sum_filter]
      _ = (∑ j ∈ outNeighbors E i, w j) / btTotalOutWeight E w i := by
          rw [← Finset.sum_div]
      _ = btTotalOutWeight E w i / btTotalOutWeight E w i := by rfl
      _ = 1 := div_self hW

variable [DecidableEq S]

/-- In-degree of vertex `v` in the functional graph of `f` with root `r` removed: number of
non-root vertices `u ≠ r` satisfying `f u = v`. -/
def arbInDeg (r : S) (f : S → S) (v : S) : ℕ :=
  (Finset.univ.filter (fun u ↦ u ≠ r ∧ f u = v)).card

/-- Definitional equality for `arbInDeg`. -/
lemma arbInDeg_def (r : S) (f : S → S) (v : S) :
    arbInDeg r f v = (Finset.univ.filter (fun u ↦ u ≠ r ∧ f u = v)).card := by rfl

/-- The finite set of leaves of the functional graph of `f` rooted at `r`, consisting of all
vertices with zero incoming non-root edges. -/
def arbLeaves (r : S) (f : S → S) : Finset S :=
  Finset.univ.filter (fun v ↦ arbInDeg r f v = 0)

/-- Definitional equality for `arbLeaves`. -/
lemma arbLeaves_def (r : S) (f : S → S) :
    arbLeaves r f = Finset.univ.filter (fun v ↦ arbInDeg r f v = 0) := by rfl

/-- Membership characterization for `arbLeaves`. -/
@[simp, grind =]
lemma mem_arbLeaves (r : S) (f : S → S) (v : S) :
    v ∈ arbLeaves r f ↔ arbInDeg r f v = 0 := by
  simp [arbLeaves_def]

/-- When every vertex has in-degree at most `1`, the internal-vertex branching multiplicity
product equals `1`. -/
lemma branchingFactor_eq_one_of_le_one (w : S → ℝ) {r : S} {f : S → S}
    (hno : ∀ v : S, arbInDeg r f v ≤ 1) :
    (∏ v ∈ Finset.univ \ arbLeaves r f, w v ^ (arbInDeg r f v - 1)) = 1 := by
  refine Finset.prod_eq_one fun v hv ↦ ?_
  have hne0 : arbInDeg r f v ≠ 0 :=
    fun h0 ↦ (Finset.mem_sdiff.mp hv).2 ((mem_arbLeaves r f v).mpr h0)
  have hsub : arbInDeg r f v - 1 = 0 := by
    have hle := hno v
    omega
  rw [hsub, pow_zero]

/-- Exact algebraic arborescence weight formula for the node-weighted Bradley--Terry random walk,
including the internal-vertex branching multiplicity factor. -/
theorem arborescenceWeight_btNodeMatrix_repaired (E : S → S → Prop) [DecidableRel E]
    {w : S → ℝ} (hw : ∀ i, 0 < w i) (hne : ∀ i, (outNeighbors E i).Nonempty)
    {r : S} {f : S → S} :
    Matrix.IsInArborescence r f →
    (∀ x ∈ Finset.univ.erase r, E x (f x)) →
    Matrix.arborescenceWeight (btNodeMatrix E w) r f =
      ((∏ v : S, w v) / (∏ v : S, btTotalOutWeight E w v)) *
        ((btTotalOutWeight E w r *
          ∏ v ∈ Finset.univ \ arbLeaves r f, w v ^ (arbInDeg r f v - 1)) /
          ∏ j ∈ arbLeaves r f, w j) := by
  intro _ hE
  have hW_pos : ∀ i, 0 < btTotalOutWeight E w i := btTotalOutWeight_pos E hw hne
  have hwt : Matrix.arborescenceWeight (btNodeMatrix E w) r f =
      (∏ x ∈ Finset.univ.erase r, w (f x)) /
        (∏ x ∈ Finset.univ.erase r, btTotalOutWeight E w x) := by
    rw [Matrix.arborescenceWeight_def, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    rw [btNodeMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd (hE x hx) h]
  have hnum_fiber : ∏ x ∈ Finset.univ.erase r, w (f x) =
      ∏ v : S, w v ^ arbInDeg r f v := by
    rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ.erase r) (t := Finset.univ)
      (fun x _ ↦ Finset.mem_univ (f x)) (fun x ↦ w (f x))]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hfilter : (Finset.univ.erase r).filter (fun u ↦ f u = v) =
        Finset.univ.filter (fun u ↦ u ≠ r ∧ f u = v) := by
      ext u
      simp [Finset.mem_erase, Finset.mem_filter, and_comm]
    rw [hfilter]
    calc ∏ x ∈ Finset.univ.filter (fun u ↦ u ≠ r ∧ f u = v), w (f x)
        = ∏ _x ∈ Finset.univ.filter (fun u ↦ u ≠ r ∧ f u = v), w v := by
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          rw [(Finset.mem_filter.mp hx).2.2]
      _ = w v ^ arbInDeg r f v := by
          rw [Finset.prod_const, arbInDeg_def]
  have hleaves_one : ∏ v ∈ arbLeaves r f, w v ^ arbInDeg r f v = 1 := by
    refine Finset.prod_eq_one fun v hv ↦ ?_
    rw [(mem_arbLeaves r f v).mp hv, pow_zero]
  have hnonleaves_split :
      ∏ v ∈ Finset.univ \ arbLeaves r f, w v ^ arbInDeg r f v =
        (∏ v ∈ Finset.univ \ arbLeaves r f, w v ^ (arbInDeg r f v - 1)) *
          (∏ v ∈ Finset.univ \ arbLeaves r f, w v) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hnotleaf : arbInDeg r f v ≠ 0 :=
      fun h0 ↦ (Finset.mem_sdiff.mp hv).2 ((mem_arbLeaves r f v).mpr h0)
    have hsub : arbInDeg r f v - 1 + 1 = arbInDeg r f v :=
      Nat.sub_add_cancel (Nat.pos_of_ne_zero hnotleaf)
    conv_lhs => rw [← hsub, pow_succ]
  have hnum_prod :
      (∏ v : S, w v ^ arbInDeg r f v) * (∏ j ∈ arbLeaves r f, w j) =
        (∏ v : S, w v) * ∏ v ∈ Finset.univ \ arbLeaves r f, w v ^ (arbInDeg r f v - 1) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ (arbLeaves r f))
        (f := fun v ↦ w v ^ arbInDeg r f v),
      hleaves_one, mul_one, hnonleaves_split]
    have hall_w :
        (∏ v ∈ Finset.univ \ arbLeaves r f, w v) * (∏ j ∈ arbLeaves r f, w j) =
          ∏ v : S, w v :=
      Finset.prod_sdiff (Finset.subset_univ (arbLeaves r f))
    calc (∏ v ∈ Finset.univ \ arbLeaves r f, w v ^ (arbInDeg r f v - 1)) *
           (∏ v ∈ Finset.univ \ arbLeaves r f, w v) * (∏ j ∈ arbLeaves r f, w j)
        = (∏ v ∈ Finset.univ \ arbLeaves r f, w v ^ (arbInDeg r f v - 1)) *
            ((∏ v ∈ Finset.univ \ arbLeaves r f, w v) * (∏ j ∈ arbLeaves r f, w j)) :=
          mul_assoc _ _ _
      _ = (∏ v ∈ Finset.univ \ arbLeaves r f, w v ^ (arbInDeg r f v - 1)) *
            (∏ v : S, w v) := by rw [hall_w]
      _ = (∏ v : S, w v) * ∏ v ∈ Finset.univ \ arbLeaves r f, w v ^ (arbInDeg r f v - 1) :=
          mul_comm _ _
  have hden_prod :
      btTotalOutWeight E w r * (∏ x ∈ Finset.univ.erase r, btTotalOutWeight E w x) =
        ∏ v : S, btTotalOutWeight E w v :=
    Finset.mul_prod_erase Finset.univ (fun v ↦ btTotalOutWeight E w v) (Finset.mem_univ r)
  have hW_all_ne : (∏ v : S, btTotalOutWeight E w v) ≠ 0 :=
    (Finset.prod_pos fun v _ ↦ hW_pos v).ne'
  have hW_erase_ne : (∏ x ∈ Finset.univ.erase r, btTotalOutWeight E w x) ≠ 0 :=
    (Finset.prod_pos fun x _ ↦ hW_pos x).ne'
  have hw_leaves_ne : (∏ j ∈ arbLeaves r f, w j) ≠ 0 :=
    (Finset.prod_pos fun j _ ↦ hw j).ne'
  rw [hwt, hnum_fiber]
  field_simp [hW_all_ne, hW_erase_ne, hw_leaves_ne]
  calc ((∏ v : S, w v ^ arbInDeg r f v) * ∏ v : S, btTotalOutWeight E w v) *
          ∏ j ∈ arbLeaves r f, w j
      = ((∏ v : S, w v ^ arbInDeg r f v) * ∏ j ∈ arbLeaves r f, w j) *
          ∏ v : S, btTotalOutWeight E w v := by
        ring
    _ = ((∏ v : S, w v) * ∏ v ∈ Finset.univ \ arbLeaves r f, w v ^ (arbInDeg r f v - 1)) *
          ∏ v : S, btTotalOutWeight E w v := by
        rw [hnum_prod]
    _ = ((∏ v ∈ Finset.univ.erase r, btTotalOutWeight E w v) * ∏ j : S, w j) *
          btTotalOutWeight E w r *
          ∏ v ∈ Finset.univ \ arbLeaves r f, w v ^ (arbInDeg r f v - 1) := by
        rw [← hden_prod]
        ring

/-- Total arborescence weight at root `r` for the node-weighted Bradley--Terry walk. -/
theorem treeWeightSum_btNodeMatrix_repaired (E : S → S → Prop) [DecidableRel E]
    {w : S → ℝ} (hw : ∀ i, 0 < w i) (hne : ∀ i, (outNeighbors E i).Nonempty) (r : S) :
    Matrix.treeWeightSum (btNodeMatrix E w) r =
      ((∏ v : S, w v) / (∏ v : S, btTotalOutWeight E w v)) *
        ∑ f ∈ validArbSet E r,
          (btTotalOutWeight E w r *
            ∏ v ∈ Finset.univ \ arbLeaves r f, w v ^ (arbInDeg r f v - 1)) /
            ∏ j ∈ arbLeaves r f, w j := by
  rw [treeWeightSum_eq_sum_validArbSet E (fun i j hij ↦ by simp [btNodeMatrix_apply, hij]) r,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  obtain ⟨hf_arb, hf_edge⟩ := (mem_validArbSet E r f).mp hf
  exact arborescenceWeight_btNodeMatrix_repaired E hw hne hf_arb hf_edge

/-- Repaired stationary distribution formula for an irreducible node-weighted Bradley--Terry
random walk, including the internal-vertex branching multiplicity factor. -/
theorem stationary_btNodeMatrix_repaired (E : S → S → Prop) [DecidableRel E]
    {w : S → ℝ} (hw : ∀ i, 0 < w i) (hne : ∀ i, (outNeighbors E i).Nonempty)
    (hIrr : (btNodeMatrix E w).IsIrreducible)
    {π : S → ℝ} (hstat : ProbabilityTheory.IsStationaryMeasure (btNodeMatrix E w) π)
    (hprob : ProbabilityTheory.IsProbDist π) (r : S) :
    π r =
      (∑ f ∈ validArbSet E r,
        (btTotalOutWeight E w r *
          ∏ v ∈ Finset.univ \ arbLeaves r f, w v ^ (arbInDeg r f v - 1)) /
          ∏ j ∈ arbLeaves r f, w j) /
      ∑ s : S, ∑ f ∈ validArbSet E s,
        (btTotalOutWeight E w s *
          ∏ v ∈ Finset.univ \ arbLeaves s f, w v ^ (arbInDeg s f v - 1)) /
          ∏ j ∈ arbLeaves s f, w j := by
  rw [Matrix.stationary_eq_treeWeightSum_div
    (isStochasticMatrix_btNodeMatrix E hw hne) hIrr hstat hprob r]
  set C : ℝ := (∏ v : S, w v) / (∏ v : S, btTotalOutWeight E w v)
  have hC : C ≠ 0 := by
    have hnum : (0 : ℝ) < ∏ v : S, w v := Finset.prod_pos fun v _ ↦ hw v
    have hden : (0 : ℝ) < ∏ v : S, btTotalOutWeight E w v :=
      Finset.prod_pos fun v _ ↦ btTotalOutWeight_pos E hw hne v
    exact (div_pos hnum hden).ne'
  simp_rw [treeWeightSum_btNodeMatrix_repaired E hw hne]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hC]

/-- Non-branching specialization of the node-weighted Bradley--Terry stationary distribution
formula: when every valid arborescence has in-degree at most `1` at every vertex (such as path
arborescences), the branching factor equals `1` and $\pi(r)$ is proportional to
$\sum_{f} W(r) / \prod_{j \in L(f)} w_j$. -/
theorem stationary_btNodeMatrix_of_noBranching (E : S → S → Prop) [DecidableRel E]
    {w : S → ℝ} (hw : ∀ i, 0 < w i) (hne : ∀ i, (outNeighbors E i).Nonempty)
    (hIrr : (btNodeMatrix E w).IsIrreducible)
    {π : S → ℝ} (hstat : ProbabilityTheory.IsStationaryMeasure (btNodeMatrix E w) π)
    (hprob : ProbabilityTheory.IsProbDist π)
    (hno : ∀ s : S, ∀ f ∈ validArbSet E s, ∀ v : S, arbInDeg s f v ≤ 1) (r : S) :
    π r =
      (∑ f ∈ validArbSet E r, btTotalOutWeight E w r / ∏ j ∈ arbLeaves r f, w j) /
        ∑ s : S, ∑ f ∈ validArbSet E s,
          btTotalOutWeight E w s / ∏ j ∈ arbLeaves s f, w j := by
  rw [stationary_btNodeMatrix_repaired E hw hne hIrr hstat hprob r]
  have hsum (s : S) :
      (∑ f ∈ validArbSet E s,
        (btTotalOutWeight E w s *
          ∏ v ∈ Finset.univ \ arbLeaves s f, w v ^ (arbInDeg s f v - 1)) /
          ∏ j ∈ arbLeaves s f, w j) =
      ∑ f ∈ validArbSet E s, btTotalOutWeight E w s / ∏ j ∈ arbLeaves s f, w j := by
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    rw [branchingFactor_eq_one_of_le_one w (hno s f hf), mul_one]
  rw [hsum r]
  congr 1
  exact Finset.sum_congr rfl fun s _ ↦ hsum s

end BradleyTerryNode

/-! ### 3. Edge-weighted Bradley--Terry / Negahban--Oh--Shah random walk -/

section BradleyTerryEdge

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Edge-weighted Bradley--Terry / Negahban--Oh--Shah transition matrix with pairwise comparison
weights `w : S → S → ℝ` and scaling constant `D : ℝ`. -/
noncomputable def btEdgeMatrix (E : S → S → Prop) [DecidableRel E] (w : S → S → ℝ) (D : ℝ) :
    Matrix S S ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      1 - ∑ k ∈ Finset.univ.erase i, if E i k then (1 / D) * (w i k / (w i k + w k i)) else 0
    else
      if E i j then (1 / D) * (w i j / (w i j + w j i)) else 0

/-- Definitional equality for `btEdgeMatrix`. -/
lemma btEdgeMatrix_def (E : S → S → Prop) [DecidableRel E] (w : S → S → ℝ) (D : ℝ) :
    btEdgeMatrix E w D = Matrix.of fun i j ↦
      if i = j then
        1 - ∑ k ∈ Finset.univ.erase i,
          if E i k then (1 / D) * (w i k / (w i k + w k i)) else 0
      else
        if E i j then (1 / D) * (w i j / (w i j + w j i)) else 0 := by rfl

/-- Diagonal entry evaluation of `btEdgeMatrix`. -/
@[simp, grind =]
lemma btEdgeMatrix_apply_diag (E : S → S → Prop) [DecidableRel E] (w : S → S → ℝ) (D : ℝ)
    (i : S) :
    btEdgeMatrix E w D i i =
      1 - ∑ k ∈ Finset.univ.erase i,
        if E i k then (1 / D) * (w i k / (w i k + w k i)) else 0 := by
  simp [btEdgeMatrix_def]

/-- Off-diagonal entry evaluation of `btEdgeMatrix`. -/
@[simp, grind =]
lemma btEdgeMatrix_apply_ne (E : S → S → Prop) [DecidableRel E] (w : S → S → ℝ) (D : ℝ)
    {i j : S} (hij : i ≠ j) :
    btEdgeMatrix E w D i j =
      if E i j then (1 / D) * (w i j / (w i j + w j i)) else 0 := by
  simp [btEdgeMatrix_def, hij]

/-- Off-diagonal entry evaluation of `btEdgeMatrix` along an edge `E i j`. -/
lemma btEdgeMatrix_apply_of_ne (E : S → S → Prop) [DecidableRel E] (w : S → S → ℝ) (D : ℝ)
    {i j : S} (hij : i ≠ j) (hE : E i j) :
    btEdgeMatrix E w D i j = (1 / D) * (w i j / (w i j + w j i)) := by
  simp [hij, hE]

/-- When `0 < D` bounds every vertex's off-diagonal out-degree and pairwise edge weights satisfy
$w_{ij} \ge 0$, $w_{ji} \ge 0$, and $w_{ij} + w_{ji} > 0$, `btEdgeMatrix E w D` is
row-stochastic. -/
theorem isStochasticMatrix_btEdgeMatrix (E : S → S → Prop) [DecidableRel E]
    (w : S → S → ℝ) (D : ℝ) (hD : 0 < D)
    (hdeg : ∀ i, ((Finset.univ.filter (fun j ↦ j ≠ i ∧ E i j)).card : ℝ) ≤ D)
    (hw : ∀ i j, j ≠ i → E i j → 0 ≤ w i j ∧ 0 ≤ w j i ∧ 0 < w i j + w j i) :
    ProbabilityTheory.IsStochasticMatrix (btEdgeMatrix E w D) := by
  have hDinv : 0 ≤ 1 / D := div_nonneg zero_le_one hD.le
  have hterm_nonneg : ∀ i k : S, k ≠ i → E i k →
      0 ≤ (1 / D) * (w i k / (w i k + w k i)) := by
    intro i k hki hE
    obtain ⟨hw1, _, hwsum⟩ := hw i k hki hE
    exact mul_nonneg hDinv (div_nonneg hw1 hwsum.le)
  have hterm_le : ∀ i k : S, k ≠ i → E i k →
      (1 / D) * (w i k / (w i k + w k i)) ≤ 1 / D := by
    intro i k hki hE
    obtain ⟨_, hw2, hwsum⟩ := hw i k hki hE
    have hfrac : w i k / (w i k + w k i) ≤ 1 :=
      (div_le_one hwsum).mpr (le_add_of_nonneg_right hw2)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hfrac hDinv
  refine (ProbabilityTheory.isStochasticMatrix_iff _).mpr ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      rw [btEdgeMatrix_apply_diag, sub_nonneg]
      have hfilter : (Finset.univ.erase i).filter (E i) =
          Finset.univ.filter (fun k ↦ k ≠ i ∧ E i k) := by
        ext k
        simp [Finset.mem_erase, Finset.mem_filter]
      have hsum_eq :
          (∑ k ∈ Finset.univ.erase i,
            if E i k then (1 / D) * (w i k / (w i k + w k i)) else 0) =
          ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ E i k),
            (1 / D) * (w i k / (w i k + w k i)) := by
        rw [← Finset.sum_filter, hfilter]
      rw [hsum_eq]
      calc ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ E i k),
              (1 / D) * (w i k / (w i k + w k i))
          ≤ (Finset.univ.filter (fun k ↦ k ≠ i ∧ E i k)).card • (1 / D) := by
            refine Finset.sum_le_card_nsmul _ _ _ fun k hk ↦ ?_
            obtain ⟨hki, hE⟩ := (Finset.mem_filter.mp hk).2
            exact hterm_le i k hki hE
        _ = ((Finset.univ.filter (fun k ↦ k ≠ i ∧ E i k)).card : ℝ) * (1 / D) :=
            nsmul_eq_mul _ _
        _ ≤ D * (1 / D) := mul_le_mul_of_nonneg_right (hdeg i) hDinv
        _ = 1 := mul_one_div_cancel hD.ne'
    · rw [btEdgeMatrix_apply_ne E w D hij]
      split_ifs with hE
      · exact hterm_nonneg i j (Ne.symm hij) hE
      · exact le_rfl
  · rw [← Finset.add_sum_erase Finset.univ (fun j ↦ btEdgeMatrix E w D i j)
      (Finset.mem_univ i), btEdgeMatrix_apply_diag]
    have hoff : (∑ j ∈ Finset.univ.erase i, btEdgeMatrix E w D i j) =
        ∑ k ∈ Finset.univ.erase i,
          if E i k then (1 / D) * (w i k / (w i k + w k i)) else 0 :=
      Finset.sum_congr rfl fun j hj ↦
        btEdgeMatrix_apply_ne E w D (Ne.symm (Finset.ne_of_mem_erase hj))
    rw [hoff, sub_add_cancel]

end BradleyTerryEdge

/-! ### 4. Concrete `[Nontrivial]` witnesses on `Fin 3` -/

section Witnesses

/-- Complete loopless directed edge relation `i ≠ j` on `Fin 3`. -/
def finThreeCompleteRel (i j : Fin 3) : Prop := i ≠ j

/-- Characterization of `finThreeCompleteRel`. -/
@[simp, grind =]
lemma finThreeCompleteRel_iff (i j : Fin 3) : finThreeCompleteRel i j ↔ i ≠ j := by rfl

@[nolint defsWithUnderscore]
instance : DecidableRel finThreeCompleteRel :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j))

/-- Strictly positive node weights `i + 1` on `Fin 3`. -/
noncomputable def finThreeNodeWeights (i : Fin 3) : ℝ := (i.val : ℝ) + 1

/-- Definitional equality for `finThreeNodeWeights`. -/
lemma finThreeNodeWeights_def (i : Fin 3) : finThreeNodeWeights i = (i.val : ℝ) + 1 := by rfl

/-- Asymmetric positive edge weights on `Fin 3`. -/
noncomputable def finThreeEdgeWeights (i j : Fin 3) : ℝ :=
  (i.val : ℝ) + 2 * (j.val : ℝ) + 1

/-- Definitional equality for `finThreeEdgeWeights`. -/
lemma finThreeEdgeWeights_def (i j : Fin 3) :
    finThreeEdgeWeights i j = (i.val : ℝ) + 2 * (j.val : ℝ) + 1 := by rfl

/-- Concrete positive witness for `isStochasticMatrix_srwMatrix` on the nontrivial carrier
`Fin 3`. -/
theorem isStochasticMatrix_srwMatrix_fin_three :
    ProbabilityTheory.IsStochasticMatrix (srwMatrix finThreeCompleteRel) := by
  refine isStochasticMatrix_srwMatrix finThreeCompleteRel fun i ↦ ?_
  fin_cases i <;> decide

/-- Concrete positive witness for `isStochasticMatrix_btNodeMatrix` on `Fin 3` with distinct
node weights. -/
theorem isStochasticMatrix_btNodeMatrix_fin_three :
    ProbabilityTheory.IsStochasticMatrix
      (btNodeMatrix finThreeCompleteRel finThreeNodeWeights) := by
  refine isStochasticMatrix_btNodeMatrix finThreeCompleteRel
    (w := finThreeNodeWeights)
    (fun i ↦ by fin_cases i <;> norm_num [finThreeNodeWeights_def]) fun i ↦ ?_
  fin_cases i
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩

/-- Concrete positive witness for `isStochasticMatrix_btEdgeMatrix` on `Fin 3` with asymmetric
pairwise comparison weights and maximum out-degree `D = 2`. -/
theorem isStochasticMatrix_btEdgeMatrix_fin_three :
    ProbabilityTheory.IsStochasticMatrix
      (btEdgeMatrix finThreeCompleteRel finThreeEdgeWeights 2) := by
  refine isStochasticMatrix_btEdgeMatrix finThreeCompleteRel finThreeEdgeWeights 2
    (by norm_num) (fun i ↦ ?_) (fun i j _ _ ↦ ?_)
  · have hcard :
        (Finset.univ.filter (fun j : Fin 3 ↦ j ≠ i ∧ finThreeCompleteRel i j)).card = 2 := by
      fin_cases i <;> decide
    rw [hcard]
    norm_num
  · fin_cases i <;> fin_cases j <;> norm_num [finThreeEdgeWeights_def]

/-- Combined `[Nontrivial]` witness on `Fin 3` verifying both `isStochasticMatrix_srwMatrix` and
`isStochasticMatrix_btEdgeMatrix`. -/
theorem exists_nontrivial_fin_three_stochastic_witness :
    Nontrivial (Fin 3) ∧
      ProbabilityTheory.IsStochasticMatrix (srwMatrix finThreeCompleteRel) ∧
      ProbabilityTheory.IsStochasticMatrix
        (btEdgeMatrix finThreeCompleteRel finThreeEdgeWeights 2) :=
  ⟨inferInstance, isStochasticMatrix_srwMatrix_fin_three,
    isStochasticMatrix_btEdgeMatrix_fin_three⟩

/-- Concrete witness on `Fin 3` showing that a star in-arborescence rooted at `0` has root
in-degree `2` (`> 1`), producing a nontrivial branching factor. -/
lemma arbInDeg_fin_three_star_witness :
    let f : Fin 3 → Fin 3 := fun _ ↦ 0
    Matrix.IsInArborescence (0 : Fin 3) f ∧
      arbInDeg (0 : Fin 3) f 0 = 2 ∧
      arbLeaves (0 : Fin 3) f = {1, 2} := by
  refine ⟨⟨rfl, fun x ↦ ⟨1, rfl⟩⟩, ?_, ?_⟩
  · decide
  · ext v
    fin_cases v <;> decide

/-- Concrete witness on `Fin 3` showing that a directed path in-arborescence `2 → 1 → 0` has
in-degree at most `1` at every vertex, so its branching factor equals `1`. -/
lemma arbInDeg_fin_three_path_witness :
    let f : Fin 3 → Fin 3 := fun i ↦ if i.val = 2 then 1 else 0
    Matrix.IsInArborescence (0 : Fin 3) f ∧
      (∀ v : Fin 3, arbInDeg (0 : Fin 3) f v ≤ 1) ∧
      arbLeaves (0 : Fin 3) f = {2} := by
  refine ⟨⟨rfl, fun x ↦ ?_⟩, fun v ↦ ?_, ?_⟩
  · fin_cases x
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · fin_cases v <;> decide
  · ext v
    fin_cases v <;> decide

end Witnesses

attribute [nolint defsWithUnderscore] outNeighbors outDegree srwMatrix validArbSet
  btTotalOutWeight btNodeMatrix arbInDeg arbLeaves btEdgeMatrix finThreeCompleteRel
  finThreeNodeWeights finThreeEdgeWeights

end Papers.arxiv_2503_05137
