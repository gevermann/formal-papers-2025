/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enide Andrade, Geir Dahl, "Doubly
   Stochastic Matrices and Modified Laplacian Matrices of Graphs", arXiv:2509.18773 (v1),
   https://arxiv.org/abs/2509.18773. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.ModifiedLaplacian
public import PaperLib.Combinatorics.SpectralGraph.ModifiedLaplacianMetric
public import PaperLib.LinearAlgebra.Matrix.DMonotoneMatrix

/-!
# Foundational Recalls: Modified Laplacians, Doubly Stochastic Inverses, and Metric Centrality

1-to-1 paper-namespace recalls (`Papers.arxiv_2509_18773`) of the foundational modified-Laplacian
and $d$-monotonicity definitions and theorems proved in `PaperLib.Combinatorics.SpectralGraph`
and `PaperLib.LinearAlgebra.Matrix.DMonotoneMatrix`, corresponding to Section 1, the Section 4
centrality discussion, and the Section 5 heat-equation and implicit-Euler foundations of Enide
Andrade and Geir Dahl, *Doubly Stochastic Matrices and Modified Laplacian Matrices of Graphs*
(`arXiv:2509.18773v1`).

## Main declarations

- `Papers.arxiv_2509_18773.coneGraph`, `Papers.arxiv_2509_18773.modLapMatrix`,
  `Papers.arxiv_2509_18773.shiftedLapMatrix`, `Papers.arxiv_2509_18773.doublyStochMatrix`,
  `Papers.arxiv_2509_18773.shiftedDoublyStochMatrix`, `Papers.arxiv_2509_18773.modLapDist`,
  `Papers.arxiv_2509_18773.modLapRemoteness`, `Papers.arxiv_2509_18773.IsDMonotone`.
- `Papers.arxiv_2509_18773.coneGraph_lapMatrix_submatrix_some`,
  `Papers.arxiv_2509_18773.modLapMatrix_mulVec_eq_single_iff`,
  `Papers.arxiv_2509_18773.doublyStochMatrix_pos_iff_reachable`,
  `Papers.arxiv_2509_18773.doublyStochMatrix_mem_doublyStochastic`,
  `Papers.arxiv_2509_18773.shiftedDoublyStochMatrix_mem_doublyStochastic`,
  `Papers.arxiv_2509_18773.doublyStochMatrix_mul_le_diag_mul`,
  `Papers.arxiv_2509_18773.modLapRemoteness_le_iff`,
  `Papers.arxiv_2509_18773.exp_smul_lapMatrix_eq_smul_exp_modLapMatrix`.

## Source correspondence

- Section 1 (`\label{sec: introduction}`,
  lines 158–185) and Section 4 centrality (lines 1420–1429) and Section 5 (`\label{eq:heat_eq_k}`,
  lines 1485–1523) of `DoublyStoch_ModLaplacianGraphs_V1.tex`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_18773

open Finset Matrix SimpleGraph

/-! ### Cone graph, modified Laplacians, and doubly stochastic inverses -/

/-- Cone graph $G'$ obtained by adjoining a universal apex vertex `none : Option V`. -/
abbrev coneGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (Option V) :=
  SimpleGraph.coneGraph G

/-- Modified graph Laplacian $\tilde{L}_G = L_G + I$. -/
noncomputable abbrev modLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  SimpleGraph.modLapMatrix G

/-- Shifted graph Laplacian $\tilde{L}_G^h = I + h L_G$ for implicit Euler time step `h : ℝ`. -/
noncomputable abbrev shiftedLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℝ) : Matrix V V ℝ :=
  SimpleGraph.shiftedLapMatrix G h

/-- Doubly stochastic matrix $B_G = \tilde{L}_G^{-1} = (L_G + I)^{-1}$ of a finite graph `G`. -/
noncomputable abbrev doublyStochMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  SimpleGraph.doublyStochMatrix G

/-- Shifted inverse matrix $(\tilde{L}_G^h)^{-1} = (I + h L_G)^{-1}$. -/
noncomputable abbrev shiftedDoublyStochMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℝ) : Matrix V V ℝ :=
  SimpleGraph.shiftedDoublyStochMatrix G h

/-- Modified-Laplacian vertex distance $\rho(v_i, v_j) = b_{ii} + b_{jj} - 2 b_{ij}$. -/
noncomputable abbrev modLapDist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) : ℝ :=
  SimpleGraph.modLapDist G i j

/-- Modified-Laplacian vertex remoteness $r(i) = \sum_j \rho(v_i, v_j)$. -/
noncomputable abbrev modLapRemoteness {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) : ℝ :=
  SimpleGraph.modLapRemoteness G i

/-- $d$-monotone square matrices over a linearly ordered index type. -/
abbrev IsDMonotone {ι R : Type*} [LinearOrder ι] [Preorder R]
    (A : Matrix ι ι R) : Prop :=
  Matrix.IsDMonotone A

/-- Deleting the apex row and column of `L_{G'}` yields `G.modLapMatrix`. -/
theorem coneGraph_lapMatrix_submatrix_some {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.coneGraph.lapMatrix ℝ).submatrix Option.some Option.some = G.modLapMatrix :=
  SimpleGraph.coneGraph_lapMatrix_submatrix_some G

/-- Symmetry of `G.modLapMatrix`. -/
theorem isSymm_modLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G.modLapMatrix.IsSymm :=
  SimpleGraph.isSymm_modLapMatrix G

/-- Positive definiteness of `G.modLapMatrix`. -/
theorem posDef_modLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G.modLapMatrix.PosDef :=
  SimpleGraph.posDef_modLapMatrix G

/-- Positive definiteness of `G.shiftedLapMatrix h` for `0 < h`. -/
theorem posDef_shiftedLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {h : ℝ} (hh : 0 < h) :
    (G.shiftedLapMatrix h).PosDef :=
  SimpleGraph.posDef_shiftedLapMatrix G hh

/-- Symmetry of `G.doublyStochMatrix`. -/
theorem isSymm_doublyStochMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G.doublyStochMatrix.IsSymm :=
  SimpleGraph.isSymm_doublyStochMatrix G

/-- Positive definiteness of `G.doublyStochMatrix`. -/
theorem posDef_doublyStochMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G.doublyStochMatrix.PosDef :=
  SimpleGraph.posDef_doublyStochMatrix G

/-- Laplacian equations characterization: `G.modLapMatrix *ᵥ x = Pi.single k 1` iff `x` is the
`k`-th column of `G.doublyStochMatrix`. -/
theorem modLapMatrix_mulVec_eq_single_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (k : V) :
    G.modLapMatrix *ᵥ x = Pi.single k 1 ↔ x = fun i ↦ G.doublyStochMatrix i k :=
  SimpleGraph.modLapMatrix_mulVec_eq_single_iff G x k

/-- Implicit Euler linear system characterization `(I + h L_G) u_next = u_curr` (`0 < h`). -/
theorem shiftedLapMatrix_mulVec_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {h : ℝ} (hh : 0 < h) (u_next u_curr : V → ℝ) :
    G.shiftedLapMatrix h *ᵥ u_next = u_curr ↔ u_next = G.shiftedDoublyStochMatrix h *ᵥ u_curr :=
  SimpleGraph.shiftedLapMatrix_mulVec_eq_iff G hh u_next u_curr

/-- Entrywise positivity of `G.doublyStochMatrix` iff reachability in `G`. -/
theorem doublyStochMatrix_pos_iff_reachable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    0 < G.doublyStochMatrix i j ↔ G.Reachable i j :=
  SimpleGraph.doublyStochMatrix_pos_iff_reachable G i j

/-- For connected `G`, `G.doublyStochMatrix` is entrywise strictly positive. -/
theorem connected_doublyStochMatrix_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (i j : V) :
    0 < G.doublyStochMatrix i j :=
  SimpleGraph.Connected.doublyStochMatrix_pos hG i j

/-- `G.doublyStochMatrix` belongs to `doublyStochastic ℝ V`. -/
theorem doublyStochMatrix_mem_doublyStochastic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.doublyStochMatrix ∈ doublyStochastic ℝ V :=
  SimpleGraph.doublyStochMatrix_mem_doublyStochastic G

/-- Entrywise nonnegativity of `G.shiftedDoublyStochMatrix h` (`0 < h`). -/
theorem shiftedDoublyStochMatrix_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {h : ℝ} (hh : 0 < h) (i j : V) :
    0 ≤ G.shiftedDoublyStochMatrix h i j :=
  SimpleGraph.shiftedDoublyStochMatrix_nonneg G hh i j

/-- Entrywise positivity of `G.shiftedDoublyStochMatrix h` (`0 < h`) iff reachability in `G`. -/
theorem shiftedDoublyStochMatrix_pos_iff_reachable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {h : ℝ} (hh : 0 < h) (i j : V) :
    0 < G.shiftedDoublyStochMatrix h i j ↔ G.Reachable i j :=
  SimpleGraph.shiftedDoublyStochMatrix_pos_iff_reachable G hh i j

/-- `G.shiftedLapMatrix h` fixes the all-ones column vector. -/
theorem shiftedLapMatrix_mulVec_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℝ) : G.shiftedLapMatrix h *ᵥ 1 = 1 :=
  SimpleGraph.shiftedLapMatrix_mulVec_one G h

/-- `G.shiftedLapMatrix h` fixes the all-ones row vector. -/
theorem one_vecMul_shiftedLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℝ) : 1 ᵥ* G.shiftedLapMatrix h = 1 :=
  SimpleGraph.one_vecMul_shiftedLapMatrix G h

/-- For `0 < h`, `G.shiftedDoublyStochMatrix h` fixes the all-ones column vector. -/
theorem shiftedDoublyStochMatrix_mulVec_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {h : ℝ} (hh : 0 < h) :
    G.shiftedDoublyStochMatrix h *ᵥ 1 = 1 :=
  SimpleGraph.shiftedDoublyStochMatrix_mulVec_one G hh

/-- For `0 < h`, `G.shiftedDoublyStochMatrix h` fixes the all-ones row vector. -/
theorem one_vecMul_shiftedDoublyStochMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {h : ℝ} (hh : 0 < h) :
    1 ᵥ* G.shiftedDoublyStochMatrix h = 1 :=
  SimpleGraph.one_vecMul_shiftedDoublyStochMatrix G hh

/-- For `0 < h`, `G.shiftedDoublyStochMatrix h` belongs to `doublyStochastic ℝ V`. -/
theorem shiftedDoublyStochMatrix_mem_doublyStochastic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {h : ℝ} (hh : 0 < h) :
    G.shiftedDoublyStochMatrix h ∈ doublyStochastic ℝ V :=
  SimpleGraph.shiftedDoublyStochMatrix_mem_doublyStochastic G hh

/-- For connected `G` and `0 < h`, `G.shiftedDoublyStochMatrix h` is entrywise strictly positive. -/
theorem connected_shiftedDoublyStochMatrix_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {h : ℝ} (hh : 0 < h) (i j : V) :
    0 < G.shiftedDoublyStochMatrix h i j :=
  SimpleGraph.Connected.shiftedDoublyStochMatrix_pos hG hh i j

/-! ### Path-product inequality, vertex centrality metric, and heat equation -/

/-- Three-vertex path-product inequality $b_{ij} b_{jk} \le b_{jj} b_{ik}$. -/
theorem doublyStochMatrix_mul_le_diag_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j k : V) :
    G.doublyStochMatrix i j * G.doublyStochMatrix j k ≤
      G.doublyStochMatrix j j * G.doublyStochMatrix i k :=
  SimpleGraph.doublyStochMatrix_mul_le_diag_mul G i j k

/-- Strict diagonal dominance in each row of a $d$-monotone matrix. -/
theorem isDMonotone_lt_diag_of_ne {ι R : Type*} [LinearOrder ι] [Preorder R]
    {A : Matrix ι ι R} (hA : A.IsDMonotone) {i j : ι} (hji : j ≠ i) : A i j < A i i :=
  Matrix.IsDMonotone.lt_diag_of_ne hA hji

/-- Column monotonicity of a symmetric $d$-monotone matrix. -/
theorem isDMonotone_col_of_isSymm {ι R : Type*} [LinearOrder ι] [Preorder R]
    {A : Matrix ι ι R} (hA : A.IsDMonotone) (hsym : A.IsSymm) :
    (∀ j i₁ i₂ : ι, i₂ ≤ j → i₁ < i₂ → A i₁ j < A i₂ j) ∧
      (∀ j i₁ i₂ : ι, j ≤ i₁ → i₁ < i₂ → A i₂ j < A i₁ j) :=
  Matrix.IsDMonotone.col_of_isSymm hA hsym

/-- Metric space structure on `V` induced by `G.modLapDist`. -/
@[instance_reducible]
noncomputable def modLapMetricSpace {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : MetricSpace V :=
  SimpleGraph.modLapMetricSpace G

/-- Distance evaluation under `G.modLapMetricSpace` coincides with `G.modLapDist`. -/
theorem modLapMetricSpace_dist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    @dist V G.modLapMetricSpace.toDist i j = G.modLapDist i j :=
  SimpleGraph.modLapMetricSpace_dist G i j

/-- Explicit trace formula for `G.modLapRemoteness i`. -/
theorem modLapRemoteness_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    G.modLapRemoteness i =
      (Fintype.card V : ℝ) * G.doublyStochMatrix i i + Matrix.trace G.doublyStochMatrix - 2 :=
  SimpleGraph.modLapRemoteness_eq G i

/-- Remoteness comparison equivalence: `r(i) ≤ r(k) ↔ b_{ii} ≤ b_{kk}`. -/
theorem modLapRemoteness_le_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i k : V) :
    G.modLapRemoteness i ≤ G.modLapRemoteness k ↔
      G.doublyStochMatrix i i ≤ G.doublyStochMatrix k k :=
  SimpleGraph.modLapRemoteness_le_iff G i k

/-- Minimizing remoteness `r(i)` is equivalent to minimizing the diagonal entry `b_{ii}`. -/
theorem isMin_modLapRemoteness_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    (∀ j : V, G.modLapRemoteness i ≤ G.modLapRemoteness j) ↔
      (∀ j : V, G.doublyStochMatrix i i ≤ G.doublyStochMatrix j j) :=
  SimpleGraph.isMin_modLapRemoteness_iff G i

/-- Heat-equation matrix exponential identity $\exp(t L_G) = \exp(-t I) \exp(t \tilde{L}_G)$. -/
theorem exp_smul_lapMatrix_eq_mul_exp_modLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) :
    NormedSpace.exp (t • G.lapMatrix ℝ) =
      NormedSpace.exp ((-t) • (1 : Matrix V V ℝ)) * NormedSpace.exp (t • G.modLapMatrix) :=
  SimpleGraph.exp_smul_lapMatrix_eq_mul_exp_modLapMatrix G t

/-- Heat-equation scalar-exponential identity $\exp(t L_G) = e^{-t} \exp(t \tilde{L}_G)$. -/
theorem exp_smul_lapMatrix_eq_smul_exp_modLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℝ) :
    NormedSpace.exp (t • G.lapMatrix ℝ) = Real.exp (-t) • NormedSpace.exp (t • G.modLapMatrix) :=
  SimpleGraph.exp_smul_lapMatrix_eq_smul_exp_modLapMatrix G t

end Papers.arxiv_2509_18773
