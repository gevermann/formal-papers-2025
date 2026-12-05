module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vibhu Dalal, "Formalising Propositional
   Information via Implication Hypergraphs", arXiv:2502.00186, https://arxiv.org/abs/2502.00186.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.UniformSpace.Basic
public import Papers.arxiv_2502_00186.Theorems
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Parameter Scaling, Monotonicity, and Real-Analysis Implication Hypergraph

Analysis of the leaf unit `ν` and implication buffer `ε` (linear scaling homogeneity, monotonicity
on acyclic hypergraphs, and strict information gain across singleton implications) together with a
concrete real-analysis `ImplicationHypergraph` on `Set ℝ × (ℝ → ℝ)` for Vibhu Dalal, *Formalising
Propositional Information via Implication Hypergraphs* (`arXiv:2502.00186`), formalized in Lean with
standard axioms.

## Main declarations

- `ImplicationHypergraph.propInfo_smul_of_isUnit_adjMatrix_sub_one` and
  `ImplicationHypergraph.tailPropInfo_smul_of_isUnit_tailAdjMatrix_sub_one`: real scaling
  homogeneity `I_{c ν, c ε} = c • I_{ν, ε}` when `A - 1` is invertible (together with
  `DirectedHypergraph` versions and unit-normalized ratio corollaries).
- `ImplicationHypergraph.propInfo_mono_of_diag_adjMatrix_pow_eq_zero` and
  `ImplicationHypergraph.tailPropInfo_mono_of_diag_tailAdjMatrix_pow_eq_zero`: pointwise
  monotonicity of propositional information in `(ν, ε)` under zero-diagonal matrix powers.
- `ImplicationHypergraph.tailPropInfo_add_le_of_diag_tailAdjMatrix_pow_eq_zero` and
  `ImplicationHypergraph.tailPropInfo_lt_of_diag_tailAdjMatrix_pow_eq_zero`: strict information
  gain `I(q) + ε ≤ I(p)` and `I(q) < I(p)` along any singleton implication `({p}, {q}) ∈ H.edges`
  when `0 < ν`, `0 < ε`, and `H.tailAdjMatrix` has zero-diagonal powers.
- `diag_pow_eq_zero_of_strictUpperTriangular` and `diag_pow_eq_zero_of_strictLowerTriangular`:
  vanishing of `Matrix.diag (A ^ k)` for all `k ≥ 1` on strictly triangular `Fin n` matrices.
- `analysisHypergraph`: eight-vertex real-analysis
  `ImplicationHypergraph (Set ℝ × (ℝ → ℝ)) (Fin 8)` encoding closed-unit-ball identity, compactness,
  convexity, closedness, boundedness, uniform continuity, continuity, and compact image, proved
  minimal strict (`analysisHypergraph_isMinimalStrict`) with pairwise non-equivalent propositions
  (`analysisHypergraph_prop_injective`), configured under both adjacency conventions, and evaluated
  in exact closed form (`analysisHypergraph_tailPropInfo`), yielding the compactness-versus-
  closedness inequality `analysisHypergraph_tailPropInfo_closed_lt_compact`.

## Source correspondence

- Introduction (`main.tex`, line 78, compactness vs. closedness):
  `analysisHypergraph_tailPropInfo_closed_lt_compact`,
  `analysisHypergraph_tailPropInfo_compact_sub_closed`.
- Section 3, Principle (iii) & Section 4.1 (`main.tex`, lines 160, 356–362, role of `ε` and `ν`):
  `DirectedHypergraph.propInfo_smul_of_isUnit_adjMatrix_sub_one`,
  `ImplicationHypergraph.propInfo_smul_of_isUnit_adjMatrix_sub_one`,
  `ImplicationHypergraph.tailPropInfo_smul_of_isUnit_tailAdjMatrix_sub_one`,
  `ImplicationHypergraph.propInfo_mono_of_diag_adjMatrix_pow_eq_zero`,
  `ImplicationHypergraph.tailPropInfo_mono_of_diag_tailAdjMatrix_pow_eq_zero`,
  `ImplicationHypergraph.tailPropInfo_add_le_of_diag_tailAdjMatrix_pow_eq_zero`,
  `ImplicationHypergraph.tailPropInfo_lt_of_diag_tailAdjMatrix_pow_eq_zero`.
- Section 4.2 (`main.tex`, lines 365–405, introductory analysis implication hypergraph):
  `analysisProp`, `analysisEdgeFinset`, `analysisHypergraph`, `analysisHypergraph_prop_injective`,
  `analysisHypergraph_isMinimalStrict`, `analysisHypergraph_isConfigured`,
  `analysisHypergraph_isTailConfigured`, `analysisHypergraph_adjMatrix_twoCycle_bounds`,
  `analysisHypergraph_tailAdjMatrix_twoCycle_bounds`, `analysisHypergraph_tailPropInfo`.

## Implementation notes

In `arXiv:2502.00186`, the figure file `diagrams/big_example.png` referenced in Section 4.2 is not
bundled in the e-print source archive, while the text lists the proposition labels and symbolic
linear expressions `I_i`. The hypergraph `analysisHypergraph` formalizes the eight self-contained
metric and topological propositions on `(X, f) : Set ℝ × (ℝ → ℝ)` with Mathlib-verified implication
hyperedges and evaluates their exact propositional information vector.
-/

public section

namespace Papers.arxiv_2502_00186

/-! ### Homogeneity, monotonicity, and strict implication gain in `(ν, ε)` -/

namespace DirectedHypergraph

section SolutionScalingAndSingletonGain

variable {V : Type*} [Fintype V]

/-- Scaling `(ν, ε)` and a solution vector `I` by `c` preserves `IsPropInfoSolution`. -/
theorem IsPropInfoSolution.smul {H : DirectedHypergraph V} {ν ε : ℝ} {I : V → ℝ}
    (hI : H.IsPropInfoSolution ν ε I) (c : ℝ) :
    H.IsPropInfoSolution (c * ν) (c * ε) (c • I) := by
  rw [H.isPropInfoSolution_iff]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [hI.eq_of_notMem_leafSet hi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · simp only [Pi.smul_apply, smul_eq_mul, hI.eq_of_mem_leafSet hi]

/-- Every singleton hyperedge `({p}, {q}) ∈ H.edges` gives `1 ≤ H.tailAdjMatrix p q`. -/
theorem one_le_tailAdjMatrix_of_singleton_mem_edges {H : DirectedHypergraph V} {p q : V}
    (hpq : ({p}, {q}) ∈ H.edges) : 1 ≤ H.tailAdjMatrix p q := by
  rw [H.tailAdjMatrix_apply]
  have hmem : (({p} : Set V), ({q} : Set V)) ∈ (Set.toFinite (H.tailEdges p)).toFinset :=
    (Set.Finite.mem_toFinset _).mpr (H.mem_tailEdges_iff.mpr ⟨hpq, Set.mem_singleton p⟩)
  have hle := Finset.single_le_sum
    (f := fun e : Set V × Set V ↦
      @ite ℝ (q ∈ e.2) (Classical.propDecidable _) ((1 : ℝ) / (e.1.ncard : ℝ)) 0)
    (fun e _ ↦ by split_ifs <;> positivity) hmem
  have hterm : @ite ℝ (q ∈ (({p} : Set V), ({q} : Set V)).2) (Classical.propDecidable _)
      ((1 : ℝ) / ((({p} : Set V), ({q} : Set V)).1.ncard : ℝ)) 0 = 1 := by
    split_ifs with hq'
    · simp [Set.ncard_singleton]
    · exact (hq' (Set.mem_singleton q)).elim
  linarith

/-- On a tail-configured directed hypergraph with `0 ≤ ε`, any singleton implication
`({p}, {q}) ∈ H.edges` forces `H.tailPropInfo ν ε q + ε ≤ H.tailPropInfo ν ε p`. -/
theorem tailPropInfo_add_le_of_singleton_mem_edges_of_isTailConfigured
    {H : DirectedHypergraph V} {ν ε : ℝ} {p q : V}
    (hConf : H.IsTailConfigured ν ε) (hε : 0 ≤ ε) (hpq : ({p}, {q}) ∈ H.edges) :
    H.tailPropInfo ν ε q + ε ≤ H.tailPropInfo ν ε p := by
  have hp_not_leaf : p ∉ H.sinkLeafSet :=
    fun hall ↦ H.mem_sinkLeafSet_iff.mp hall ({p}, {q}) hpq (Set.mem_singleton p)
  rw [hConf.isTailWellDefined.tailPropInfo_of_notMem_sinkLeafSet hp_not_leaf]
  have hsingle : H.tailAdjMatrix p q * (H.tailPropInfo ν ε q + ε) ≤
      ∑ j, H.tailAdjMatrix p j * (H.tailPropInfo ν ε j + ε) :=
    Finset.single_le_sum (f := fun j ↦ H.tailAdjMatrix p j * (H.tailPropInfo ν ε j + ε))
      (fun j _ ↦ mul_nonneg (H.tailAdjMatrix_nonneg p j) (by linarith [hConf.tailPropInfo_pos j]))
      (Finset.mem_univ q)
  have hmul : 1 * (H.tailPropInfo ν ε q + ε) ≤
      H.tailAdjMatrix p q * (H.tailPropInfo ν ε q + ε) :=
    mul_le_mul_of_nonneg_right (H.one_le_tailAdjMatrix_of_singleton_mem_edges hpq)
      (by linarith [hConf.tailPropInfo_pos q])
  linarith

/-- On a tail-configured directed hypergraph with `0 < ε`, `({p}, {q}) ∈ H.edges` implies
`H.tailPropInfo ν ε q < H.tailPropInfo ν ε p`. -/
theorem tailPropInfo_lt_of_singleton_mem_edges_of_isTailConfigured
    {H : DirectedHypergraph V} {ν ε : ℝ} {p q : V}
    (hConf : H.IsTailConfigured ν ε) (hε : 0 < ε) (hpq : ({p}, {q}) ∈ H.edges) :
    H.tailPropInfo ν ε q < H.tailPropInfo ν ε p := by
  linarith [H.tailPropInfo_add_le_of_singleton_mem_edges_of_isTailConfigured hConf hε.le hpq]

end SolutionScalingAndSingletonGain

section HomogeneityAndMonotonicity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Real scaling homogeneity of `H.propInfo` when `H.adjMatrix - 1` is invertible. -/
theorem propInfo_smul_of_isUnit_adjMatrix_sub_one {H : DirectedHypergraph V} (c ν ε : ℝ)
    (hA : IsUnit (H.adjMatrix - 1)) :
    H.propInfo (c * ν) (c * ε) = c • H.propInfo ν ε :=
  H.propInfo_eq_of_isPropInfoSolution_of_isUnit_adjMatrix_sub_one hA
    ((H.isWellDefined_of_isUnit_adjMatrix_sub_one ν ε hA).isPropInfoSolution.smul c)

/-- Real scaling homogeneity of `H.tailPropInfo` when `H.tailAdjMatrix - 1` is invertible. -/
theorem tailPropInfo_smul_of_isUnit_tailAdjMatrix_sub_one {H : DirectedHypergraph V} (c ν ε : ℝ)
    (hA : IsUnit (H.tailAdjMatrix - 1)) :
    H.tailPropInfo (c * ν) (c * ε) = c • H.tailPropInfo ν ε := by
  have hRev : IsUnit (H.reverse.adjMatrix - 1) := by rwa [H.adjMatrix_reverse]
  rw [← H.propInfo_reverse, ← H.propInfo_reverse,
    H.reverse.propInfo_smul_of_isUnit_adjMatrix_sub_one c ν ε hRev]

/-- Pointwise monotonicity of `H.propInfo` in `(ν, ε)` under zero-diagonal matrix powers. -/
theorem propInfo_mono_of_diag_adjMatrix_pow_eq_zero {H : DirectedHypergraph V}
    {ν₁ ν₂ ε₁ ε₂ : ℝ} (hν : ν₁ ≤ ν₂) (hε : ε₁ ≤ ε₂)
    (hDiag : ∀ k ∈ Finset.Icc 1 (Fintype.card V), Matrix.diag (H.adjMatrix ^ k) = 0) :
    H.propInfo ν₁ ε₁ ≤ H.propInfo ν₂ ε₂ := by
  intro i
  rw [H.propInfo_eq_sum_pow_of_diag_adjMatrix_pow_eq_zero ν₁ ε₁ hDiag,
    H.propInfo_eq_sum_pow_of_diag_adjMatrix_pow_eq_zero ν₂ ε₂ hDiag,
    Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ ?_
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_apply_eq_sum,
      onesVec_apply, mul_one]
    exact add_le_add
      (mul_le_mul_of_nonneg_right hε (Finset.sum_nonneg fun l _ ↦ H.adjMatrix_nonneg j l))
      (mul_le_mul_of_nonneg_right hν (H.leafVec_nonneg j))
  · rw [Matrix.sum_apply]
    exact Finset.sum_nonneg fun k _ ↦ matrix_pow_nonneg H.adjMatrix_nonneg k i j

/-- Pointwise monotonicity of `H.tailPropInfo` in `(ν, ε)` under zero-diagonal matrix powers. -/
theorem tailPropInfo_mono_of_diag_tailAdjMatrix_pow_eq_zero {H : DirectedHypergraph V}
    {ν₁ ν₂ ε₁ ε₂ : ℝ} (hν : ν₁ ≤ ν₂) (hε : ε₁ ≤ ε₂)
    (hDiag : ∀ k ∈ Finset.Icc 1 (Fintype.card V), Matrix.diag (H.tailAdjMatrix ^ k) = 0) :
    H.tailPropInfo ν₁ ε₁ ≤ H.tailPropInfo ν₂ ε₂ := by
  have hRev : ∀ k ∈ Finset.Icc 1 (Fintype.card V), Matrix.diag (H.reverse.adjMatrix ^ k) = 0 := by
    rwa [H.adjMatrix_reverse]
  rw [← H.propInfo_reverse, ← H.propInfo_reverse]
  exact H.reverse.propInfo_mono_of_diag_adjMatrix_pow_eq_zero hν hε hRev

/-- Under zero-diagonal powers of `H.tailAdjMatrix` and `0 < ν`, `0 < ε`, any singleton
implication `({p}, {q}) ∈ H.edges` satisfies `H.tailPropInfo ν ε q + ε ≤ H.tailPropInfo ν ε p`. -/
theorem tailPropInfo_add_le_of_diag_tailAdjMatrix_pow_eq_zero {H : DirectedHypergraph V}
    {ν ε : ℝ} {p q : V} (hν : 0 < ν) (hε : 0 < ε)
    (hDiag : ∀ k ∈ Finset.Icc 1 (Fintype.card V), Matrix.diag (H.tailAdjMatrix ^ k) = 0)
    (hpq : ({p}, {q}) ∈ H.edges) :
    H.tailPropInfo ν ε q + ε ≤ H.tailPropInfo ν ε p :=
  H.tailPropInfo_add_le_of_singleton_mem_edges_of_isTailConfigured
    (H.isTailConfigured_of_diag_tailAdjMatrix_pow_eq_zero hν hε hDiag) hε.le hpq

/-- Under zero-diagonal powers of `H.tailAdjMatrix` and `0 < ν`, `0 < ε`, any singleton
implication `({p}, {q}) ∈ H.edges` strictly increases tail-normalized propositional information. -/
theorem tailPropInfo_lt_of_diag_tailAdjMatrix_pow_eq_zero {H : DirectedHypergraph V}
    {ν ε : ℝ} {p q : V} (hν : 0 < ν) (hε : 0 < ε)
    (hDiag : ∀ k ∈ Finset.Icc 1 (Fintype.card V), Matrix.diag (H.tailAdjMatrix ^ k) = 0)
    (hpq : ({p}, {q}) ∈ H.edges) :
    H.tailPropInfo ν ε q < H.tailPropInfo ν ε p :=
  H.tailPropInfo_lt_of_singleton_mem_edges_of_isTailConfigured
    (H.isTailConfigured_of_diag_tailAdjMatrix_pow_eq_zero hν hε hDiag) hε hpq

end HomogeneityAndMonotonicity

end DirectedHypergraph

namespace ImplicationHypergraph

section SingletonGainConfigured

variable {Ω V : Type*} [Fintype V]

/-- On a tail-configured implication hypergraph with `0 ≤ ε`, any singleton implication
`({p}, {q}) ∈ H.edges` forces `H.tailPropInfo ν ε q + ε ≤ H.tailPropInfo ν ε p`. -/
theorem tailPropInfo_add_le_of_singleton_mem_edges_of_isTailConfigured
    {H : ImplicationHypergraph Ω V} {ν ε : ℝ} {p q : V}
    (hConf : H.IsTailConfigured ν ε) (hε : 0 ≤ ε) (hpq : ({p}, {q}) ∈ H.edges) :
    H.tailPropInfo ν ε q + ε ≤ H.tailPropInfo ν ε p := by
  rw [← H.tailPropInfo_toDirectedHypergraph]
  exact H.toDirectedHypergraph.tailPropInfo_add_le_of_singleton_mem_edges_of_isTailConfigured
    ((H.isTailConfigured_toDirectedHypergraph_iff ν ε).mpr hConf) hε hpq

/-- On a tail-configured implication hypergraph with `0 < ε`, `({p}, {q}) ∈ H.edges` implies
`H.tailPropInfo ν ε q < H.tailPropInfo ν ε p`. -/
theorem tailPropInfo_lt_of_singleton_mem_edges_of_isTailConfigured
    {H : ImplicationHypergraph Ω V} {ν ε : ℝ} {p q : V}
    (hConf : H.IsTailConfigured ν ε) (hε : 0 < ε) (hpq : ({p}, {q}) ∈ H.edges) :
    H.tailPropInfo ν ε q < H.tailPropInfo ν ε p := by
  rw [← H.tailPropInfo_toDirectedHypergraph]
  exact H.toDirectedHypergraph.tailPropInfo_lt_of_singleton_mem_edges_of_isTailConfigured
    ((H.isTailConfigured_toDirectedHypergraph_iff ν ε).mpr hConf) hε hpq

end SingletonGainConfigured

section HomogeneityAndMonotonicity

variable {Ω V : Type*} [Fintype V] [DecidableEq V]

/-- Real scaling homogeneity of `H.propInfo` when `H.adjMatrix - 1` is invertible. -/
theorem propInfo_smul_of_isUnit_adjMatrix_sub_one {H : ImplicationHypergraph Ω V} (c ν ε : ℝ)
    (hA : IsUnit (H.adjMatrix - 1)) :
    H.propInfo (c * ν) (c * ε) = c • H.propInfo ν ε := by
  have hDir : IsUnit (H.toDirectedHypergraph.adjMatrix - 1) := by
    rwa [H.adjMatrix_toDirectedHypergraph]
  rw [← H.propInfo_toDirectedHypergraph, ← H.propInfo_toDirectedHypergraph,
    H.toDirectedHypergraph.propInfo_smul_of_isUnit_adjMatrix_sub_one c ν ε hDir]

/-- Real scaling homogeneity of `H.tailPropInfo` when `H.tailAdjMatrix - 1` is invertible. -/
theorem tailPropInfo_smul_of_isUnit_tailAdjMatrix_sub_one {H : ImplicationHypergraph Ω V}
    (c ν ε : ℝ) (hA : IsUnit (H.tailAdjMatrix - 1)) :
    H.tailPropInfo (c * ν) (c * ε) = c • H.tailPropInfo ν ε := by
  have hDir : IsUnit (H.toDirectedHypergraph.tailAdjMatrix - 1) := by
    rwa [H.tailAdjMatrix_toDirectedHypergraph]
  rw [← H.tailPropInfo_toDirectedHypergraph, ← H.tailPropInfo_toDirectedHypergraph,
    H.toDirectedHypergraph.tailPropInfo_smul_of_isUnit_tailAdjMatrix_sub_one c ν ε hDir]

/-- Unit-leaf-normalized ratio form of `H.propInfo` for `ν ≠ 0` and invertible `H.adjMatrix - 1`. -/
theorem propInfo_eq_smul_unit_of_isUnit_adjMatrix_sub_one {H : ImplicationHypergraph Ω V}
    {ν : ℝ} (ε : ℝ) (hν : ν ≠ 0) (hA : IsUnit (H.adjMatrix - 1)) :
    H.propInfo ν ε = ν • H.propInfo 1 (ε / ν) := by
  rw [← H.propInfo_smul_of_isUnit_adjMatrix_sub_one ν 1 (ε / ν) hA, mul_one, mul_div_cancel₀ ε hν]

/-- Unit-leaf-normalized ratio form of `H.tailPropInfo` for `ν ≠ 0`. -/
theorem tailPropInfo_eq_smul_unit_of_isUnit_tailAdjMatrix_sub_one {H : ImplicationHypergraph Ω V}
    {ν : ℝ} (ε : ℝ) (hν : ν ≠ 0) (hA : IsUnit (H.tailAdjMatrix - 1)) :
    H.tailPropInfo ν ε = ν • H.tailPropInfo 1 (ε / ν) := by
  rw [← H.tailPropInfo_smul_of_isUnit_tailAdjMatrix_sub_one ν 1 (ε / ν) hA, mul_one,
    mul_div_cancel₀ ε hν]

/-- Pointwise monotonicity of `H.propInfo` in `(ν, ε)` under zero-diagonal matrix powers. -/
theorem propInfo_mono_of_diag_adjMatrix_pow_eq_zero {H : ImplicationHypergraph Ω V}
    {ν₁ ν₂ ε₁ ε₂ : ℝ} (hν : ν₁ ≤ ν₂) (hε : ε₁ ≤ ε₂)
    (hDiag : ∀ k ∈ Finset.Icc 1 (Fintype.card V), Matrix.diag (H.adjMatrix ^ k) = 0) :
    H.propInfo ν₁ ε₁ ≤ H.propInfo ν₂ ε₂ := by
  have hDir : ∀ k ∈ Finset.Icc 1 (Fintype.card V),
      Matrix.diag (H.toDirectedHypergraph.adjMatrix ^ k) = 0 := by
    rwa [H.adjMatrix_toDirectedHypergraph]
  rw [← H.propInfo_toDirectedHypergraph, ← H.propInfo_toDirectedHypergraph]
  exact H.toDirectedHypergraph.propInfo_mono_of_diag_adjMatrix_pow_eq_zero hν hε hDir

/-- Pointwise monotonicity of `H.tailPropInfo` in `(ν, ε)` under zero-diagonal matrix powers. -/
theorem tailPropInfo_mono_of_diag_tailAdjMatrix_pow_eq_zero {H : ImplicationHypergraph Ω V}
    {ν₁ ν₂ ε₁ ε₂ : ℝ} (hν : ν₁ ≤ ν₂) (hε : ε₁ ≤ ε₂)
    (hDiag : ∀ k ∈ Finset.Icc 1 (Fintype.card V), Matrix.diag (H.tailAdjMatrix ^ k) = 0) :
    H.tailPropInfo ν₁ ε₁ ≤ H.tailPropInfo ν₂ ε₂ := by
  have hDir : ∀ k ∈ Finset.Icc 1 (Fintype.card V),
      Matrix.diag (H.toDirectedHypergraph.tailAdjMatrix ^ k) = 0 := by
    rwa [H.tailAdjMatrix_toDirectedHypergraph]
  rw [← H.tailPropInfo_toDirectedHypergraph, ← H.tailPropInfo_toDirectedHypergraph]
  exact H.toDirectedHypergraph.tailPropInfo_mono_of_diag_tailAdjMatrix_pow_eq_zero hν hε hDir

/-- Under zero-diagonal powers of `H.tailAdjMatrix` and `0 < ν`, `0 < ε`, any singleton
implication `({p}, {q}) ∈ H.edges` satisfies `H.tailPropInfo ν ε q + ε ≤ H.tailPropInfo ν ε p`. -/
theorem tailPropInfo_add_le_of_diag_tailAdjMatrix_pow_eq_zero {H : ImplicationHypergraph Ω V}
    {ν ε : ℝ} {p q : V} (hν : 0 < ν) (hε : 0 < ε)
    (hDiag : ∀ k ∈ Finset.Icc 1 (Fintype.card V), Matrix.diag (H.tailAdjMatrix ^ k) = 0)
    (hpq : ({p}, {q}) ∈ H.edges) :
    H.tailPropInfo ν ε q + ε ≤ H.tailPropInfo ν ε p :=
  H.tailPropInfo_add_le_of_singleton_mem_edges_of_isTailConfigured
    (H.isTailConfigured_of_diag_tailAdjMatrix_pow_eq_zero hν hε hDiag) hε.le hpq

/-- Under zero-diagonal powers of `H.tailAdjMatrix` and `0 < ν`, `0 < ε`, any singleton
implication `({p}, {q}) ∈ H.edges` gives `H.tailPropInfo ν ε q < H.tailPropInfo ν ε p`. -/
theorem tailPropInfo_lt_of_diag_tailAdjMatrix_pow_eq_zero {H : ImplicationHypergraph Ω V}
    {ν ε : ℝ} {p q : V} (hν : 0 < ν) (hε : 0 < ε)
    (hDiag : ∀ k ∈ Finset.Icc 1 (Fintype.card V), Matrix.diag (H.tailAdjMatrix ^ k) = 0)
    (hpq : ({p}, {q}) ∈ H.edges) :
    H.tailPropInfo ν ε q < H.tailPropInfo ν ε p :=
  H.tailPropInfo_lt_of_singleton_mem_edges_of_isTailConfigured
    (H.isTailConfigured_of_diag_tailAdjMatrix_pow_eq_zero hν hε hDiag) hε hpq

end HomogeneityAndMonotonicity

end ImplicationHypergraph

/-! ### Zero-diagonal powers of strictly triangular `Fin n` matrices -/

private lemma val_add_le_of_pow_ne_zero_of_strictUpperTriangular {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hUpper : ∀ i j : Fin n, j ≤ i → A i j = 0) :
    ∀ (k : ℕ) (i j : Fin n), (A ^ k) i j ≠ 0 → i.val + k ≤ j.val
  | 0, i, j, hne => by
    rw [pow_zero, Matrix.one_apply] at hne
    split_ifs at hne with hij; · subst hij; omega
    exact (hne rfl).elim
  | k + 1, i, j, hne => by
    rw [pow_succ, Matrix.mul_apply] at hne
    rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨l, -, hmul⟩
    have hik := val_add_le_of_pow_ne_zero_of_strictUpperTriangular hUpper k i l
      (left_ne_zero_of_mul hmul)
    have hlt : l < j := not_le.mp fun hge ↦ right_ne_zero_of_mul hmul (hUpper l j hge)
    have hlj_val : l.val < j.val := hlt
    omega

private lemma val_add_le_of_pow_ne_zero_of_strictLowerTriangular {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hLower : ∀ i j : Fin n, i ≤ j → A i j = 0) :
    ∀ (k : ℕ) (i j : Fin n), (A ^ k) i j ≠ 0 → j.val + k ≤ i.val
  | 0, i, j, hne => by
    rw [pow_zero, Matrix.one_apply] at hne
    split_ifs at hne with hij; · subst hij; omega
    exact (hne rfl).elim
  | k + 1, i, j, hne => by
    rw [pow_succ, Matrix.mul_apply] at hne
    rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨l, -, hmul⟩
    have hli := val_add_le_of_pow_ne_zero_of_strictLowerTriangular hLower k i l
      (left_ne_zero_of_mul hmul)
    have hgt : j < l := not_le.mp fun hle ↦ right_ne_zero_of_mul hmul (hLower l j hle)
    have hjl_val : j.val < l.val := hgt
    omega

/-- Every positive power `A ^ k` (`1 ≤ k`) of a strictly upper-triangular `Fin n × Fin n` real
matrix has zero diagonal. -/
theorem diag_pow_eq_zero_of_strictUpperTriangular {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hUpper : ∀ i j : Fin n, j ≤ i → A i j = 0) {k : ℕ} (hk : 1 ≤ k) :
    Matrix.diag (A ^ k) = 0 := by
  ext i; change (A ^ k) i i = 0; by_contra hne
  have hle := val_add_le_of_pow_ne_zero_of_strictUpperTriangular hUpper k i i hne
  omega

/-- Every positive power `A ^ k` (`1 ≤ k`) of a strictly lower-triangular `Fin n × Fin n` real
matrix has zero diagonal. -/
theorem diag_pow_eq_zero_of_strictLowerTriangular {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hLower : ∀ i j : Fin n, i ≤ j → A i j = 0) {k : ℕ} (hk : 1 ≤ k) :
    Matrix.diag (A ^ k) = 0 := by
  ext i; change (A ^ k) i i = 0; by_contra hne
  have hle := val_add_le_of_pow_ne_zero_of_strictLowerTriangular hLower k i i hne
  omega

/-! ### Eight-vertex real-analysis `ImplicationHypergraph` on `Set ℝ × (ℝ → ℝ)` -/

/-- Assignment of eight introductory real-analysis propositions to `(X, f) : Set ℝ × (ℝ → ℝ)`:
`0` (`X = Metric.closedBall 0 1`), `1` (`IsCompact X`), `2` (`Convex ℝ X`), `3` (`IsClosed X`),
`4` (`Bornology.IsBounded X`), `5` (`UniformContinuousOn f X`), `6` (`ContinuousOn f X`), and
`7` (`IsCompact (f '' X)`). -/
def analysisProp (i : Fin 8) (ω : Set ℝ × (ℝ → ℝ)) : Prop :=
  match i with
  | ⟨0, _⟩ => ω.1 = Metric.closedBall (0 : ℝ) 1
  | ⟨1, _⟩ => IsCompact ω.1
  | ⟨2, _⟩ => Convex ℝ ω.1
  | ⟨3, _⟩ => IsClosed ω.1
  | ⟨4, _⟩ => Bornology.IsBounded ω.1
  | ⟨5, _⟩ => UniformContinuousOn ω.2 ω.1
  | ⟨6, _⟩ => ContinuousOn ω.2 ω.1
  | ⟨7, _⟩ => IsCompact (ω.2 '' ω.1)

theorem analysisProp_def (i : Fin 8) (ω : Set ℝ × (ℝ → ℝ)) :
    analysisProp i ω =
      match i with
      | ⟨0, _⟩ => ω.1 = Metric.closedBall (0 : ℝ) 1
      | ⟨1, _⟩ => IsCompact ω.1
      | ⟨2, _⟩ => Convex ℝ ω.1
      | ⟨3, _⟩ => IsClosed ω.1
      | ⟨4, _⟩ => Bornology.IsBounded ω.1
      | ⟨5, _⟩ => UniformContinuousOn ω.2 ω.1
      | ⟨6, _⟩ => ContinuousOn ω.2 ω.1
      | ⟨7, _⟩ => IsCompact (ω.2 '' ω.1) := by rfl

/-- The six directed hyperedges of the eight-vertex real-analysis implication hypergraph. -/
def analysisEdgeFinset : Finset (Finset (Fin 8) × Finset (Fin 8)) :=
  {({0}, {1}), ({0}, {2}), ({1}, {3}), ({1}, {4}), ({5}, {6}), ({1, 6}, {7})}

theorem analysisEdgeFinset_def :
    analysisEdgeFinset =
      {({0}, {1}), ({0}, {2}), ({1}, {3}), ({1}, {4}), ({5}, {6}), ({1, 6}, {7})} := by rfl

theorem analysisEdgeFinset_hne :
    ∀ e ∈ analysisEdgeFinset, e.1.Nonempty ∧ e.2.Nonempty := by
  rw [analysisEdgeFinset_def]; simp

/-- Eight-vertex real-analysis `ImplicationHypergraph` on `Set ℝ × (ℝ → ℝ)` encoding standard
metric and topological implications among unit-ball identity, compactness, convexity, closedness,
boundedness, uniform continuity, continuity, and compact image. -/
def analysisHypergraph : ImplicationHypergraph (Set ℝ × (ℝ → ℝ)) (Fin 8) where
  toDirectedHypergraph := DirectedHypergraph.ofFinset analysisEdgeFinset analysisEdgeFinset_hne
  prop := analysisProp
  valid := by
    intro e' he' ⟨X, f⟩ hT q hq
    rw [DirectedHypergraph.ofFinset_def] at he'
    rcases he' with ⟨e, he, rfl⟩
    have he_mem : e ∈ analysisEdgeFinset := Finset.mem_coe.mp he
    rw [analysisEdgeFinset_def] at he_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at he_mem
    rcases he_mem with rfl | rfl | rfl | rfl | rfl | rfl
    · have h0 := hT 0 (by simp); rw [analysisProp_def] at h0
      rcases Finset.mem_singleton.mp (Finset.mem_coe.mp hq) with rfl
      rw [analysisProp_def, h0]; exact isCompact_closedBall (0 : ℝ) 1
    · have h0 := hT 0 (by simp); rw [analysisProp_def] at h0
      rcases Finset.mem_singleton.mp (Finset.mem_coe.mp hq) with rfl
      rw [analysisProp_def, h0]; exact convex_closedBall (0 : ℝ) 1
    · have h1 := hT 1 (by simp); rw [analysisProp_def] at h1
      rcases Finset.mem_singleton.mp (Finset.mem_coe.mp hq) with rfl
      rw [analysisProp_def]; exact h1.isClosed
    · have h1 := hT 1 (by simp); rw [analysisProp_def] at h1
      rcases Finset.mem_singleton.mp (Finset.mem_coe.mp hq) with rfl
      rw [analysisProp_def]; exact h1.isBounded
    · have h5 := hT 5 (by simp); rw [analysisProp_def] at h5
      rcases Finset.mem_singleton.mp (Finset.mem_coe.mp hq) with rfl
      rw [analysisProp_def]; exact h5.continuousOn
    · have h1 := hT 1 (by simp); rw [analysisProp_def] at h1
      have h6 := hT 6 (by simp); rw [analysisProp_def] at h6
      rcases Finset.mem_singleton.mp (Finset.mem_coe.mp hq) with rfl
      rw [analysisProp_def]; exact h1.image_of_continuousOn h6

theorem analysisHypergraph_toDirectedHypergraph :
    analysisHypergraph.toDirectedHypergraph =
      DirectedHypergraph.ofFinset analysisEdgeFinset analysisEdgeFinset_hne := by rfl

theorem analysisHypergraph_edges_eq :
    analysisHypergraph.edges =
      (fun e : Finset (Fin 8) × Finset (Fin 8) ↦ ((e.1 : Set (Fin 8)), (e.2 : Set (Fin 8)))) ''
        (analysisEdgeFinset : Set (Finset (Fin 8) × Finset (Fin 8))) :=
  DirectedHypergraph.ofFinset_def analysisEdgeFinset analysisEdgeFinset_hne

theorem analysisHypergraph_prop_eq : analysisHypergraph.prop = analysisProp := by rfl

@[simp, grind =] theorem analysisHypergraph_prop_zero (ω : Set ℝ × (ℝ → ℝ)) :
    analysisHypergraph.prop 0 ω ↔ ω.1 = Metric.closedBall (0 : ℝ) 1 := by
  rw [analysisHypergraph_prop_eq, analysisProp_def]
@[simp, grind =] theorem analysisHypergraph_prop_one (ω : Set ℝ × (ℝ → ℝ)) :
    analysisHypergraph.prop 1 ω ↔ IsCompact ω.1 := by
  rw [analysisHypergraph_prop_eq, analysisProp_def]
@[simp, grind =] theorem analysisHypergraph_prop_two (ω : Set ℝ × (ℝ → ℝ)) :
    analysisHypergraph.prop 2 ω ↔ Convex ℝ ω.1 := by
  rw [analysisHypergraph_prop_eq, analysisProp_def]
@[simp, grind =] theorem analysisHypergraph_prop_three (ω : Set ℝ × (ℝ → ℝ)) :
    analysisHypergraph.prop 3 ω ↔ IsClosed ω.1 := by
  rw [analysisHypergraph_prop_eq, analysisProp_def]
@[simp, grind =] theorem analysisHypergraph_prop_four (ω : Set ℝ × (ℝ → ℝ)) :
    analysisHypergraph.prop 4 ω ↔ Bornology.IsBounded ω.1 := by
  rw [analysisHypergraph_prop_eq, analysisProp_def]
@[simp, grind =] theorem analysisHypergraph_prop_five (ω : Set ℝ × (ℝ → ℝ)) :
    analysisHypergraph.prop 5 ω ↔ UniformContinuousOn ω.2 ω.1 := by
  rw [analysisHypergraph_prop_eq, analysisProp_def]
@[simp, grind =] theorem analysisHypergraph_prop_six (ω : Set ℝ × (ℝ → ℝ)) :
    analysisHypergraph.prop 6 ω ↔ ContinuousOn ω.2 ω.1 := by
  rw [analysisHypergraph_prop_eq, analysisProp_def]
@[simp, grind =] theorem analysisHypergraph_prop_seven (ω : Set ℝ × (ℝ → ℝ)) :
    analysisHypergraph.prop 7 ω ↔ IsCompact (ω.2 '' ω.1) := by
  rw [analysisHypergraph_prop_eq, analysisProp_def]

@[simp, grind =] theorem pair_coe_mem_analysisHypergraph_edges_iff {T H' : Finset (Fin 8)} :
    ((T : Set (Fin 8)), (H' : Set (Fin 8))) ∈ analysisHypergraph.edges ↔
      (T, H') ∈ analysisEdgeFinset := by
  change _ ∈ (DirectedHypergraph.ofFinset analysisEdgeFinset analysisEdgeFinset_hne).edges ↔ _
  exact DirectedHypergraph.pair_coe_mem_edges_ofFinset_iff

/-! ### Pairwise non-equivalence of the eight real-analysis propositions -/

private lemma not_convex_pair_zero_two : ¬ Convex ℝ ({(0 : ℝ), 2} : Set ℝ) := by
  intro hconv
  have hmid := hconv (by simp : (0 : ℝ) ∈ ({(0 : ℝ), 2} : Set ℝ))
    (by simp : (2 : ℝ) ∈ ({(0 : ℝ), 2} : Set ℝ)) (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at hmid

private lemma not_isClosed_Ioo_zero_one : ¬ IsClosed (Set.Ioo (0 : ℝ) 1) := by
  intro hcl
  have heq : Set.Icc (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 :=
    (closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)).symm.trans hcl.closure_eq
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  rw [heq] at h0; exact h0.1.false

private lemma not_isBounded_univ_real : ¬ Bornology.IsBounded (Set.univ : Set ℝ) := by
  intro hb
  rcases (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hb with ⟨r, hr⟩
  let x : ℝ := max r 0 + 1
  have hdist : dist x 0 ≤ r := Metric.mem_closedBall.mp (hr (Set.mem_univ x))
  rw [Real.dist_eq, sub_zero] at hdist
  have habs : x ≤ |x| := le_abs_self x
  dsimp only [x] at habs
  linarith [le_max_left r 0, le_max_right r 0]

private lemma not_uniformContinuousOn_sq_univ :
    ¬ UniformContinuousOn (fun x : ℝ ↦ x ^ 2) Set.univ := by
  rw [Metric.uniformContinuousOn_iff]; push Not
  refine ⟨1, zero_lt_one, fun δ hδ ↦ ?_⟩
  let x : ℝ := 1 / δ
  let y : ℝ := 1 / δ + δ / 2
  refine ⟨x, Set.mem_univ x, y, Set.mem_univ y, ?_, ?_⟩
  · rw [Real.dist_eq]
    have hdiff : x - y = -(δ / 2) := by dsimp only [x, y]; ring
    rw [hdiff, abs_neg, abs_of_pos (half_pos hδ)]; linarith
  · rw [Real.dist_eq]
    have hsq : y ^ 2 - x ^ 2 = 1 + δ ^ 2 / 4 := by dsimp only [x, y]; field_simp [hδ.ne']; ring
    have habs : y ^ 2 - x ^ 2 ≤ |x ^ 2 - y ^ 2| := by rw [abs_sub_comm]; exact le_abs_self _
    have hpos : 0 ≤ δ ^ 2 / 4 := by positivity
    linarith

private lemma not_isCompact_image_sq_univ :
    ¬ IsCompact ((fun x : ℝ ↦ x ^ 2) '' (Set.univ : Set ℝ)) := by
  intro hK
  rcases (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hK.isBounded with ⟨r, hr⟩
  let y : ℝ := max r 1 + 1
  have hdist : dist (y ^ 2) 0 ≤ r := Metric.mem_closedBall.mp (hr ⟨y, Set.mem_univ y, rfl⟩)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg y)] at hdist
  have hy_gt : 1 ≤ y := by dsimp only [y]; linarith [le_max_right r 1]
  have hsq : y ≤ y ^ 2 := by nlinarith
  dsimp only [y] at hsq
  linarith [le_max_left r 1]

/-- All eight real-analysis propositions in `analysisHypergraph` are pairwise distinct as
predicates on `Set ℝ × (ℝ → ℝ)`. -/
theorem analysisHypergraph_prop_injective : Function.Injective analysisHypergraph.prop := by
  intro i j hij
  let ω₁ : Set ℝ × (ℝ → ℝ) := (∅, id); let ω₂ : Set ℝ × (ℝ → ℝ) := ({0, 2}, id)
  let ω₃ : Set ℝ × (ℝ → ℝ) := (Set.Ioo 0 1, id); let ω₄ : Set ℝ × (ℝ → ℝ) := (Set.univ, fun _ ↦ 0)
  let ω₅ : Set ℝ × (ℝ → ℝ) := (Set.univ, fun x ↦ x ^ 2)
  have hω₁_0 : ¬ analysisHypergraph.prop 0 ω₁ := by
    rw [analysisHypergraph_prop_zero]; intro hEq
    have hmem : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) 1 := Metric.mem_closedBall_self zero_le_one
    rw [← hEq] at hmem; exact hmem
  have hω₁_pos : ∀ k : Fin 8, k ≠ 0 → analysisHypergraph.prop k ω₁ := by
    intro k hk; rw [analysisHypergraph_prop_eq, analysisProp_def]
    fin_cases k <;> first
      | exact (hk rfl).elim | exact isCompact_empty | exact convex_empty | exact isClosed_empty
      | exact Bornology.isBounded_empty | exact uniformContinuous_id.uniformContinuousOn
      | exact continuousOn_empty id | simp [ω₁]
  have h0_iff : i = 0 ↔ j = 0 := by
    constructor <;> intro hEq <;> subst hEq
    · by_contra hj; exact hω₁_0 ((iff_of_eq (congrFun hij ω₁)).mpr (hω₁_pos j hj))
    · by_contra hi; exact hω₁_0 ((iff_of_eq (congrFun hij ω₁)).mp (hω₁_pos i hi))
  by_cases hi0 : i = 0; · exact hi0.trans (h0_iff.mp hi0).symm
  have hj0 : j ≠ 0 := fun hj ↦ hi0 (h0_iff.mpr hj)
  have hpair_compact : IsCompact ({(0 : ℝ), 2} : Set ℝ) :=
    (Set.finite_singleton (2 : ℝ) |>.insert 0).isCompact
  have hω₂_2 : ¬ analysisHypergraph.prop 2 ω₂ :=
    analysisHypergraph_prop_two ω₂ |>.not.mpr not_convex_pair_zero_two
  have hω₂_pos : ∀ k : Fin 8, k ≠ 0 → k ≠ 2 → analysisHypergraph.prop k ω₂ := by
    intro k hk0 hk2; rw [analysisHypergraph_prop_eq, analysisProp_def]
    fin_cases k <;> first
      | exact (hk0 rfl).elim | exact (hk2 rfl).elim | exact hpair_compact
      | exact hpair_compact.isClosed | exact hpair_compact.isBounded
      | exact uniformContinuous_id.uniformContinuousOn | exact continuousOn_id | simp [ω₂]
  have h2_iff : i = 2 ↔ j = 2 := by
    constructor <;> intro hEq <;> subst hEq
    · by_contra hj2; exact hω₂_2 ((iff_of_eq (congrFun hij ω₂)).mpr (hω₂_pos j hj0 hj2))
    · by_contra hi2; exact hω₂_2 ((iff_of_eq (congrFun hij ω₂)).mp (hω₂_pos i hi0 hi2))
  by_cases hi2 : i = 2; · exact hi2.trans (h2_iff.mp hi2).symm
  have hj2 : j ≠ 2 := fun hj ↦ hi2 (h2_iff.mpr hj)
  have hω₃_1 : ¬ analysisHypergraph.prop 1 ω₃ :=
    analysisHypergraph_prop_one ω₃ |>.not.mpr fun hc ↦ not_isClosed_Ioo_zero_one hc.isClosed
  have hω₃_3 : ¬ analysisHypergraph.prop 3 ω₃ :=
    analysisHypergraph_prop_three ω₃ |>.not.mpr not_isClosed_Ioo_zero_one
  have hω₃_4 : analysisHypergraph.prop 4 ω₃ := (analysisHypergraph_prop_four ω₃).mpr <|
    (isCompact_closedBall (0 : ℝ) 1).isBounded.subset fun x hx ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hω₃_5 : analysisHypergraph.prop 5 ω₃ :=
    (analysisHypergraph_prop_five ω₃).mpr uniformContinuous_id.uniformContinuousOn
  have hω₃_6 : analysisHypergraph.prop 6 ω₃ := (analysisHypergraph_prop_six ω₃).mpr continuousOn_id
  have hω₃_7 : ¬ analysisHypergraph.prop 7 ω₃ := by simp [ω₃]
  have hω₄_1 : ¬ analysisHypergraph.prop 1 ω₄ :=
    analysisHypergraph_prop_one ω₄ |>.not.mpr fun hc ↦ not_isBounded_univ_real hc.isBounded
  have hω₄_3 : analysisHypergraph.prop 3 ω₄ := (analysisHypergraph_prop_three ω₄).mpr isClosed_univ
  have hω₄_4 : ¬ analysisHypergraph.prop 4 ω₄ :=
    analysisHypergraph_prop_four ω₄ |>.not.mpr not_isBounded_univ_real
  have hω₄_5 : analysisHypergraph.prop 5 ω₄ :=
    (analysisHypergraph_prop_five ω₄).mpr uniformContinuous_const.uniformContinuousOn
  have hω₄_6 : analysisHypergraph.prop 6 ω₄ :=
    (analysisHypergraph_prop_six ω₄).mpr continuousOn_const
  have hω₄_7 : analysisHypergraph.prop 7 ω₄ := by
    rw [analysisHypergraph_prop_seven]
    have himg : ((fun _ : ℝ ↦ (0 : ℝ)) '' (Set.univ : Set ℝ)) = {(0 : ℝ)} := by ext x; simp
    rw [himg]; exact isCompact_singleton
  have hω₅_3 : analysisHypergraph.prop 3 ω₅ := (analysisHypergraph_prop_three ω₅).mpr isClosed_univ
  have hω₅_5 : ¬ analysisHypergraph.prop 5 ω₅ :=
    analysisHypergraph_prop_five ω₅ |>.not.mpr not_uniformContinuousOn_sq_univ
  have hω₅_6 : analysisHypergraph.prop 6 ω₅ :=
    (analysisHypergraph_prop_six ω₅).mpr (continuous_pow 2).continuousOn
  have hω₅_7 : ¬ analysisHypergraph.prop 7 ω₅ :=
    analysisHypergraph_prop_seven ω₅ |>.not.mpr not_isCompact_image_sq_univ
  have eq3 := iff_of_eq (congrFun hij ω₃); have eq4 := iff_of_eq (congrFun hij ω₄)
  have eq5 := iff_of_eq (congrFun hij ω₅)
  fin_cases i <;> fin_cases j <;> simp_all

/-! ### Minimal strictness, strict triangularity, and configuredness of `analysisHypergraph` -/

/-- The eight-vertex real-analysis implication hypergraph is strict. -/
theorem analysisHypergraph_isStrict : analysisHypergraph.IsStrict := by
  rw [← analysisHypergraph.isStrict_toDirectedHypergraph_iff,
    analysisHypergraph_toDirectedHypergraph, DirectedHypergraph.isStrict_ofFinset_iff,
    analysisEdgeFinset_def]; decide

private lemma analysisEdgeFinset_unique_tail_of_eq_head :
    ∀ e₁ ∈ analysisEdgeFinset, ∀ e₂ ∈ analysisEdgeFinset, e₁.2 = e₂.2 → e₁.1 = e₂.1 := by
  rw [analysisEdgeFinset_def]; simp

/-- The eight-vertex real-analysis implication hypergraph is minimal. -/
theorem analysisHypergraph_isMinimal : analysisHypergraph.IsMinimal := by
  rw [← analysisHypergraph.isMinimal_toDirectedHypergraph_iff,
    analysisHypergraph_toDirectedHypergraph]
  refine DirectedHypergraph.IsMinimal.of_no_three_step ?_ ?_ ?_ ?_
  · intro v; rw [DirectedHypergraph.pair_singleton_mem_edges_ofFinset_iff, analysisEdgeFinset_def]
    revert v; decide
  · intro v w u
    simp only [DirectedHypergraph.pair_singleton_mem_edges_ofFinset_iff, analysisEdgeFinset_def]
    revert v w u; decide
  · intro v w x y
    simp only [DirectedHypergraph.pair_singleton_mem_edges_ofFinset_iff, analysisEdgeFinset_def]
    revert v w x y; decide
  · intro T T' H' he₁ hssub he₂
    rw [DirectedHypergraph.ofFinset_def] at he₁ he₂
    rcases he₁ with ⟨e₁, he₁, hEq₁⟩; rcases he₂ with ⟨e₂, he₂, hEq₂⟩
    rcases Prod.mk.inj hEq₁ with ⟨rfl, rfl⟩; rcases Prod.mk.inj hEq₂ with ⟨rfl, hhead⟩
    have htail := analysisEdgeFinset_unique_tail_of_eq_head e₁ (Finset.mem_coe.mp he₁)
      e₂ (Finset.mem_coe.mp he₂) (Finset.coe_inj.mp hhead.symm)
    exact hssub.ne (Finset.coe_inj.mpr htail)

/-- The eight-vertex real-analysis implication hypergraph `analysisHypergraph` is minimal strict. -/
theorem analysisHypergraph_isMinimalStrict : analysisHypergraph.IsMinimalStrict :=
  analysisHypergraph.isMinimalStrict_iff.mpr
    ⟨analysisHypergraph_isMinimal, analysisHypergraph_isStrict⟩

private lemma analysisEdgeFinset_tail_lt_head :
    ∀ e ∈ analysisEdgeFinset, ∀ x ∈ e.1, ∀ y ∈ e.2, x < y := by
  rw [analysisEdgeFinset_def]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; decide

/-- Along every hyperedge of `analysisHypergraph`, every tail index is strictly less than every
head index. -/
theorem analysisHypergraph_tail_lt_head ⦃e : Set (Fin 8) × Set (Fin 8)⦄
    (he : e ∈ analysisHypergraph.edges) ⦃x : Fin 8⦄ (hx : x ∈ e.1) ⦃y : Fin 8⦄ (hy : y ∈ e.2) :
    x < y := by
  rw [analysisHypergraph_edges_eq] at he; rcases he with ⟨e', he', rfl⟩
  exact analysisEdgeFinset_tail_lt_head e' (Finset.mem_coe.mp he')
    x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy)

/-- `analysisHypergraph.adjMatrix` is strictly lower-triangular: `i ≤ j` implies
`analysisHypergraph.adjMatrix i j = 0`. -/
theorem analysisHypergraph_adjMatrix_eq_zero_of_le {i j : Fin 8} (hij : i ≤ j) :
    analysisHypergraph.adjMatrix i j = 0 :=
  analysisHypergraph.adjMatrix_eq_zero_iff.mpr fun _ he hi hj ↦
    (not_lt_of_ge hij) (analysisHypergraph_tail_lt_head he hj hi)

/-- `analysisHypergraph.tailAdjMatrix` is strictly upper-triangular: `j ≤ i` implies
`analysisHypergraph.tailAdjMatrix i j = 0`. -/
theorem analysisHypergraph_tailAdjMatrix_eq_zero_of_le {i j : Fin 8} (hji : j ≤ i) :
    analysisHypergraph.tailAdjMatrix i j = 0 := by
  rw [← analysisHypergraph.tailAdjMatrix_toDirectedHypergraph,
    DirectedHypergraph.tailAdjMatrix_eq_zero_iff]
  exact fun _ he hi hj ↦ (not_lt_of_ge hji) (analysisHypergraph_tail_lt_head he hi hj)

/-- Every positive power `analysisHypergraph.adjMatrix ^ k` (`1 ≤ k`) has zero diagonal. -/
theorem analysisHypergraph_diag_adjMatrix_pow_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    Matrix.diag (analysisHypergraph.adjMatrix ^ k) = 0 :=
  diag_pow_eq_zero_of_strictLowerTriangular
    (fun _ _ ↦ analysisHypergraph_adjMatrix_eq_zero_of_le) hk

/-- Every positive power `analysisHypergraph.tailAdjMatrix ^ k` (`1 ≤ k`) has zero diagonal. -/
theorem analysisHypergraph_diag_tailAdjMatrix_pow_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    Matrix.diag (analysisHypergraph.tailAdjMatrix ^ k) = 0 :=
  diag_pow_eq_zero_of_strictUpperTriangular
    (fun _ _ ↦ analysisHypergraph_tailAdjMatrix_eq_zero_of_le) hk

/-- `analysisHypergraph.adjMatrix - 1` is invertible. -/
theorem analysisHypergraph_isUnit_adjMatrix_sub_one : IsUnit (analysisHypergraph.adjMatrix - 1) :=
  isUnit_sub_one_of_diag_pow_eq_zero analysisHypergraph.adjMatrix_nonneg
    fun _ hk ↦ analysisHypergraph_diag_adjMatrix_pow_eq_zero (Finset.mem_Icc.mp hk).1

/-- `analysisHypergraph.tailAdjMatrix - 1` is invertible. -/
theorem analysisHypergraph_isUnit_tailAdjMatrix_sub_one :
    IsUnit (analysisHypergraph.tailAdjMatrix - 1) :=
  isUnit_sub_one_of_diag_pow_eq_zero analysisHypergraph.tailAdjMatrix_nonneg
    fun _ hk ↦ analysisHypergraph_diag_tailAdjMatrix_pow_eq_zero (Finset.mem_Icc.mp hk).1

/-- For all `0 < ν` and `0 < ε`, `analysisHypergraph` is configured under the head-normalized
convention. -/
theorem analysisHypergraph_isConfigured {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    analysisHypergraph.IsConfigured ν ε :=
  analysisHypergraph.isConfigured_of_diag_adjMatrix_pow_eq_zero hν hε
    fun _ hk ↦ analysisHypergraph_diag_adjMatrix_pow_eq_zero (Finset.mem_Icc.mp hk).1

/-- For all `0 < ν` and `0 < ε`, `analysisHypergraph` is tail-configured under the
tail-normalized convention. -/
theorem analysisHypergraph_isTailConfigured {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    analysisHypergraph.IsTailConfigured ν ε :=
  analysisHypergraph.isTailConfigured_of_diag_tailAdjMatrix_pow_eq_zero hν hε
    fun _ hk ↦ analysisHypergraph_diag_tailAdjMatrix_pow_eq_zero (Finset.mem_Icc.mp hk).1

/-- Necessary two-step cycle bounds `0 ≤ ∑ j, A i j * A j i < 1` instantiated on
`analysisHypergraph.adjMatrix`. -/
theorem analysisHypergraph_adjMatrix_twoCycle_bounds (i : Fin 8) :
    0 ≤ (∑ j, analysisHypergraph.adjMatrix i j * analysisHypergraph.adjMatrix j i) ∧
      (∑ j, analysisHypergraph.adjMatrix i j * analysisHypergraph.adjMatrix j i) < 1 :=
  analysisHypergraph.adjMatrix_twoCycle_bounds_of_isConfigured zero_lt_one
    (analysisHypergraph_isConfigured zero_lt_one zero_lt_one) i

/-- Necessary two-step cycle bounds `0 ≤ ∑ j, A i j * A j i < 1` instantiated on
`analysisHypergraph.tailAdjMatrix`. -/
theorem analysisHypergraph_tailAdjMatrix_twoCycle_bounds (i : Fin 8) :
    0 ≤ (∑ j, analysisHypergraph.tailAdjMatrix i j * analysisHypergraph.tailAdjMatrix j i) ∧
      (∑ j, analysisHypergraph.tailAdjMatrix i j * analysisHypergraph.tailAdjMatrix j i) < 1 :=
  analysisHypergraph.tailAdjMatrix_twoCycle_bounds_of_isTailConfigured zero_lt_one
    (analysisHypergraph_isTailConfigured zero_lt_one zero_lt_one) i

/-! ### Exact propositional information vector and compactness vs. closedness -/

private lemma mem_analysisHypergraph_sinkLeafSet_iff (i : Fin 8) :
    i ∈ analysisHypergraph.sinkLeafSet ↔ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 7 := by
  rw [← analysisHypergraph.sinkLeafSet_toDirectedHypergraph,
    analysisHypergraph_toDirectedHypergraph, DirectedHypergraph.mem_sinkLeafSet_ofFinset_iff,
    analysisEdgeFinset_def]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; revert i; decide

private lemma analysisHypergraph_tailAdjMatrix_eval (i j : Fin 8) :
    analysisHypergraph.tailAdjMatrix i j =
      if (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (i = 1 ∧ (j = 3 ∨ j = 4)) ∨ (i = 5 ∧ j = 6) then 1
      else if (i = 1 ∨ i = 6) ∧ j = 7 then (1 / 2 : ℝ) else 0 := by
  rw [← analysisHypergraph.tailAdjMatrix_toDirectedHypergraph,
    analysisHypergraph_toDirectedHypergraph, DirectedHypergraph.tailAdjMatrix_ofFinset_apply,
    analysisEdgeFinset_def, Finset.sum_filter]
  have hc16 : ({1, 6} : Finset (Fin 8)).card = 2 := by decide
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; simp only [Finset.card_singleton, hc16]
  fin_cases i <;> fin_cases j <;> simp

/-- Exact closed-form tail-normalized propositional information vector of `analysisHypergraph`
for all parameters `(ν, ε : ℝ)`. -/
theorem analysisHypergraph_tailPropInfo (ν ε : ℝ) :
    analysisHypergraph.tailPropInfo ν ε =
      ![(7 / 2 : ℝ) * ν + (9 / 2 : ℝ) * ε, (5 / 2 : ℝ) * ν + (5 / 2 : ℝ) * ε, ν, ν, ν,
        (1 / 2 : ℝ) * ν + (3 / 2 : ℝ) * ε, (1 / 2 : ℝ) * ν + (1 / 2 : ℝ) * ε, ν] := by
  have hWell := analysisHypergraph.isTailWellDefined_of_isUnit_tailAdjMatrix_sub_one ν ε
    analysisHypergraph_isUnit_tailAdjMatrix_sub_one
  rw [hWell.tailPropInfo_eq_iff, analysisHypergraph.isTailPropInfoSolution_iff]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [mem_analysisHypergraph_sinkLeafSet_iff] at hi; rw [Fin.sum_univ_eight]
    simp only [analysisHypergraph_tailAdjMatrix_eval]; fin_cases i <;> simp_all <;> ring
  · rw [mem_analysisHypergraph_sinkLeafSet_iff] at hi; fin_cases i <;> simp_all

/-- Exact propositional information excess of compactness (vertex `1`) over closedness (vertex `3`)
in `analysisHypergraph`: `(3 / 2) * ν + (5 / 2) * ε`. -/
theorem analysisHypergraph_tailPropInfo_compact_sub_closed (ν ε : ℝ) :
    analysisHypergraph.tailPropInfo ν ε 1 - analysisHypergraph.tailPropInfo ν ε 3 =
      (3 / 2 : ℝ) * ν + (5 / 2 : ℝ) * ε := by
  rw [analysisHypergraph_tailPropInfo]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  change ((5 / 2 : ℝ) * ν + (5 / 2 : ℝ) * ε) - ν = (3 / 2 : ℝ) * ν + (5 / 2 : ℝ) * ε; ring

/-- In `analysisHypergraph`, for all `0 < ν` and `0 < ε`, compactness (`IsCompact X`, vertex `1`)
carries strictly greater tail-normalized propositional information than closedness (`IsClosed X`,
vertex `3`). -/
theorem analysisHypergraph_tailPropInfo_closed_lt_compact {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    analysisHypergraph.tailPropInfo ν ε 3 < analysisHypergraph.tailPropInfo ν ε 1 := by
  linarith [analysisHypergraph_tailPropInfo_compact_sub_closed ν ε]

end Papers.arxiv_2502_00186
