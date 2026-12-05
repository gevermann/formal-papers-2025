/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni S. Alberti, Damiana Lazzaro,
   Serena Morigi, Luca Ratti, Matteo Santacesaria, "Deep Unfolding Network for Nonlinear
   Multi-Frequency Electrical Impedance Tomography", arXiv:2507.16678,
   https://arxiv.org/abs/2507.16678, DOI: https://doi.org/10.1016/j.jcp.2026.115293. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Topology.Instances.Matrix

/-!
# Graph U-Net (`GU-Net`) Architecture for Multi-Frequency EIT

Formalization of the `GU-Net` denoiser from Section 4.2 of Alberti, Lazzaro, Morigi, Ratti,
and Santacesaria, *Deep Unfolding Network for Nonlinear Multi-Frequency Electrical Impedance
Tomography* (`arXiv:2507.16678`, `arxiv_submission.tex`) under
standard Lean axioms.

## Main declarations

- **Normalized adjacency & GCN**: `degVec`, `invSqrtDegMatrix`, `normGraphAdj`,
  `graphAdjWithSelfLoops`, `isSymm_normGraphAdj`, `abs_dotProduct_normGraphAdj_le`,
  `norm_normGraphAdj_mul_le`, `gcnForward`, `continuous_gcnForward`, `lipschitz_gcnForward_input`,
  `lipschitz_gcnForward_input_of_posDeg`.
- **ReLU & `gPool`/`gUnpool`**: `reluMatrix`, `reluMatrix_nonneg`, `lipschitzWith_one_reluMatrix`,
  `continuous_reluMatrix`, `gPoolScore`, `gPoolSelect`, `gUnpoolEmbed`, `gPoolSelect_gUnpoolEmbed`,
  `norm_gPoolSelect_le`, `norm_gUnpoolEmbed_eq`, `continuous_gPoolSelect`,
  `continuous_gUnpoolEmbed`.
- **`GU-Net`**: `GUNetLayer`, `GUNetChain`, `guNetChainEval`, `GUNet`, `guNetEval`, `guNet_nonneg`,
  `continuous_guNetEval`, `continuous_guNet`, `lipschitz_guNet`.
- **Concrete witness**: `cycle4`, `cycle4Adj`, `sampleGUNet4`, `sampleGUNet4_nontrivial`.

## Source correspondence

Section 4.2 (`\label{sec:GUNET}`, lines 566–594) of `arxiv_submission.tex`:
- `GCN(X; \Theta) := B^{-1/2} A B^{-1/2} X \Theta`: `degVec`, `invSqrtDegMatrix`, `normGraphAdj`,
  `gcnForward`.
- `gPool` / `gUnpool` (lines 570–572, 579–583): `gPoolScore`, `gPoolSelect`, `gUnpoolEmbed`,
  `gPoolSelect_gUnpoolEmbed`.
- Layer `T_\ell(X) = s(GCN(p(X); \Theta_\ell))` (`\eqref{eq:layer}`): `reluMatrix`, `GUNetLayer`,
  `GUNetLayer.eval`, `GUNetChain`.
- Encoder–decoder `\mathcal{G}` (`\eqref{eq:Gcomp}`): `GUNet`, `GUNet.eval`, `guNetEval`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2507_16678

open scoped Matrix NNReal

section FrobeniusHelpers
open scoped Matrix.Norms.Frobenius
private lemma frobenius_norm_sq_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M‖ ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp
private lemma frobenius_norm_eq_toLp {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    ‖X‖ = ‖WithLp.toLp 2 (fun p : Fin m × Fin n ↦ X p.1 p.2)‖ := by
  rw [Matrix.frobenius_norm_def, PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow, Fintype.sum_prod_type]; simp
end FrobeniusHelpers

/-! ### Normalized Graph Adjacency and Graph Convolution -/

section GraphConvolution
variable {N C cIn cOut : ℕ}

/-- Vertex degree vector `d_n = ∑_m A_{n m}` of an `N × N` real adjacency matrix `A`. -/
def degVec (A : Matrix (Fin N) (Fin N) ℝ) : Fin N → ℝ := fun n ↦ ∑ m, A n m
lemma degVec_def (A : Matrix (Fin N) (Fin N) ℝ) : degVec A = fun n ↦ ∑ m, A n m := rfl
@[simp, grind =] lemma degVec_apply (A : Matrix (Fin N) (Fin N) ℝ) (n : Fin N) :
    degVec A n = ∑ m, A n m := rfl
/-- Inverse square-root degree matrix `B^{-1/2}` with diagonal entries `(√(degVec A n))⁻¹`. -/
def invSqrtDegMatrix (A : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun n ↦ (Real.sqrt (degVec A n))⁻¹
lemma invSqrtDegMatrix_def (A : Matrix (Fin N) (Fin N) ℝ) :
    invSqrtDegMatrix A = Matrix.diagonal fun n ↦ (Real.sqrt (degVec A n))⁻¹ := rfl
@[simp, grind =] lemma invSqrtDegMatrix_apply (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    invSqrtDegMatrix A i j = if i = j then (Real.sqrt (degVec A i))⁻¹ else 0 := by
  simp [invSqrtDegMatrix, Matrix.diagonal_apply]
/-- Symmetric normalized adjacency matrix `B^{-1/2} A B^{-1/2}`. -/
def normGraphAdj (A : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  invSqrtDegMatrix A * A * invSqrtDegMatrix A
lemma normGraphAdj_def (A : Matrix (Fin N) (Fin N) ℝ) :
    normGraphAdj A = invSqrtDegMatrix A * A * invSqrtDegMatrix A := rfl
@[simp, grind =] lemma normGraphAdj_apply (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    normGraphAdj A i j = (Real.sqrt (degVec A i))⁻¹ * A i j * (Real.sqrt (degVec A j))⁻¹ := by
  simp [normGraphAdj, invSqrtDegMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal]
/-- If `A` is symmetric, then `normGraphAdj A = B^{-1/2} A B^{-1/2}` is symmetric. -/
theorem isSymm_normGraphAdj {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) :
    (normGraphAdj A).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, normGraphAdj_apply, hA.apply]; ring

/-- Real adjacency matrix with unit self-loops `G.adjMatrix ℝ + 1` of a simple graph `G`. -/
def graphAdjWithSelfLoops (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    Matrix (Fin N) (Fin N) ℝ := G.adjMatrix ℝ + 1
lemma graphAdjWithSelfLoops_def (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    graphAdjWithSelfLoops G = G.adjMatrix ℝ + 1 := rfl
@[simp, grind =] lemma graphAdjWithSelfLoops_apply (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (i j : Fin N) :
    graphAdjWithSelfLoops G i j = (if G.Adj i j then 1 else 0) + (if i = j then 1 else 0) := by
  simp [graphAdjWithSelfLoops, Matrix.one_apply]
lemma isSymm_graphAdjWithSelfLoops (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    (graphAdjWithSelfLoops G).IsSymm := G.isSymm_adjMatrix.add Matrix.isSymm_one
lemma graphAdjWithSelfLoops_nonneg (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (i j : Fin N) :
    0 ≤ graphAdjWithSelfLoops G i j := by rw [graphAdjWithSelfLoops_apply]; positivity
@[grind =] lemma degVec_graphAdjWithSelfLoops (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (i : Fin N) :
    degVec (graphAdjWithSelfLoops G) i = (G.degree i : ℝ) + 1 := by
  have hdeg : ∑ j : Fin N, (if G.Adj i j then (1 : ℝ) else 0) = (G.degree i : ℝ) := by
    rw [Finset.sum_boole]; congr 1; rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext j; simp [SimpleGraph.mem_neighborFinset]
  simp [degVec_apply, graphAdjWithSelfLoops_apply, Finset.sum_add_distrib, hdeg]
lemma degVec_graphAdjWithSelfLoops_pos (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (i : Fin N) :
    0 < degVec (graphAdjWithSelfLoops G) i := by rw [degVec_graphAdjWithSelfLoops]; positivity

/-- Euclidean vector contraction for `normGraphAdj A`: when `A` is symmetric with nonnegative
entries and strictly positive vertex degrees, `‖B^{-1/2} A B^{-1/2} x‖₂² ≤ ‖x‖₂²`. -/
theorem dotProduct_normGraphAdj_mulVec_self_le {A : Matrix (Fin N) (Fin N) ℝ}
    (hSym : A.IsSymm) (hNonneg : ∀ i j, 0 ≤ A i j) (hDeg : ∀ i, 0 < degVec A i)
    (x : Fin N → ℝ) :
    dotProduct ((normGraphAdj A).mulVec x) ((normGraphAdj A).mulVec x) ≤ dotProduct x x := by
  have hrow : ∀ i, ((normGraphAdj A).mulVec x i) ^ 2 ≤ ∑ j, (A i j / degVec A j) * x j ^ 2 :=
    fun i ↦ by
      let f : Fin N → ℝ := fun j ↦ Real.sqrt (A i j / degVec A i)
      let g : Fin N → ℝ := fun j ↦ Real.sqrt (A i j / degVec A j) * x j
      have hfg : (normGraphAdj A).mulVec x i = ∑ j, f j * g j := by
        simp only [Matrix.mulVec, dotProduct, normGraphAdj_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [f, g, Real.sqrt_div (hNonneg i j)]
        rw [div_eq_mul_inv, div_eq_mul_inv]
        calc (Real.sqrt (degVec A i))⁻¹ * A i j * (Real.sqrt (degVec A j))⁻¹ * x j
            = (Real.sqrt (degVec A i))⁻¹ * (Real.sqrt (A i j) * Real.sqrt (A i j)) *
                (Real.sqrt (degVec A j))⁻¹ * x j := by rw [Real.mul_self_sqrt (hNonneg i j)]
          _ = Real.sqrt (A i j) * (Real.sqrt (degVec A i))⁻¹ *
                (Real.sqrt (A i j) * (Real.sqrt (degVec A j))⁻¹ * x j) := by ring
      have hf2 : ∑ j, f j ^ 2 = 1 := by
        rw [Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (div_nonneg (hNonneg i j) (hDeg i).le),
          ← Finset.sum_div, ← degVec_apply A i, div_self (hDeg i).ne']
      have hg2 : ∑ j, g j ^ 2 = ∑ j, (A i j / degVec A j) * x j ^ 2 := Finset.sum_congr rfl
        fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (div_nonneg (hNonneg i j) (hDeg j).le)]
      rw [hfg]; calc (∑ j, f j * g j) ^ 2 ≤ (∑ j, f j ^ 2) * (∑ j, g j ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ f g
        _ = ∑ j, (A i j / degVec A j) * x j ^ 2 := by rw [hf2, one_mul, hg2]
  calc dotProduct ((normGraphAdj A).mulVec x) ((normGraphAdj A).mulVec x)
      = ∑ i, ((normGraphAdj A).mulVec x i) ^ 2 := by simp [dotProduct, sq]
    _ ≤ ∑ i, ∑ j, (A i j / degVec A j) * x j ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = ∑ j, ((∑ i, A i j) / degVec A j) * x j ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, ← Finset.sum_div]
    _ = ∑ j, x j ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
        rw [show ∑ i, A i j = degVec A j from
          Finset.sum_congr rfl fun i _ ↦ (hSym.apply i j).symm, div_self (hDeg j).ne', one_mul]
    _ = dotProduct x x := by simp [dotProduct, sq]

/-- Spectral-radius bound for `normGraphAdj A`: when `A` is symmetric with nonnegative entries
and strictly positive vertex degrees, `|⟨x, B^{-1/2} A B^{-1/2} x⟩| ≤ ⟨x, x⟩`. -/
theorem abs_dotProduct_normGraphAdj_le {A : Matrix (Fin N) (Fin N) ℝ}
    (hSym : A.IsSymm) (hNonneg : ∀ i j, 0 ≤ A i j) (hDeg : ∀ i, 0 < degVec A i)
    (x : Fin N → ℝ) : |dotProduct x ((normGraphAdj A).mulVec x)| ≤ dotProduct x x := by
  have hxx : 0 ≤ dotProduct x x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hcs : (dotProduct x ((normGraphAdj A).mulVec x)) ^ 2 ≤
      dotProduct x x * dotProduct ((normGraphAdj A).mulVec x) ((normGraphAdj A).mulVec x) := by
    simpa [dotProduct, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x ((normGraphAdj A).mulVec x)
  exact abs_le.mpr (abs_le_of_sq_le_sq' (hcs.trans (by
    rw [sq]; exact mul_le_mul_of_nonneg_left
      (dotProduct_normGraphAdj_mulVec_self_le hSym hNonneg hDeg x) hxx)) hxx)

/-- Graph convolutional operator `GCN(X; Θ) := B^{-1/2} A B^{-1/2} X Θ`. -/
def gcnForward (A : Matrix (Fin N) (Fin N) ℝ) (X : Matrix (Fin N) (Fin cIn) ℝ)
    (Θ : Matrix (Fin cIn) (Fin cOut) ℝ) : Matrix (Fin N) (Fin cOut) ℝ := normGraphAdj A * X * Θ
lemma gcnForward_def (A : Matrix (Fin N) (Fin N) ℝ) (X : Matrix (Fin N) (Fin cIn) ℝ)
    (Θ : Matrix (Fin cIn) (Fin cOut) ℝ) : gcnForward A X Θ = normGraphAdj A * X * Θ := rfl
@[simp, grind =] lemma gcnForward_sub_input (A : Matrix (Fin N) (Fin N) ℝ)
    (X Y : Matrix (Fin N) (Fin cIn) ℝ) (Θ : Matrix (Fin cIn) (Fin cOut) ℝ) :
    gcnForward A X Θ - gcnForward A Y Θ = gcnForward A (X - Y) Θ := by
  simp [gcnForward, Matrix.mul_sub, Matrix.sub_mul]
/-- Joint continuity of `gcnForward A X Θ` in `(X, Θ)`. -/
theorem continuous_gcnForward (A : Matrix (Fin N) (Fin N) ℝ) :
    Continuous (fun p : Matrix (Fin N) (Fin cIn) ℝ × Matrix (Fin cIn) (Fin cOut) ℝ ↦
      gcnForward A p.1 p.2) :=
  (continuous_const.matrix_mul continuous_fst).matrix_mul continuous_snd
section GraphFrobenius
open scoped Matrix.Norms.Frobenius
/-- Unconditional Frobenius norm bound for normalized graph propagation `B^{-1/2} A B^{-1/2} X`. -/
theorem norm_normGraphAdj_mul_le_mul (A : Matrix (Fin N) (Fin N) ℝ) (X : Matrix (Fin N) (Fin C) ℝ) :
    ‖normGraphAdj A * X‖ ≤ ‖normGraphAdj A‖ * ‖X‖ := Matrix.frobenius_norm_mul (normGraphAdj A) X
/-- Frobenius norm contraction for normalized graph propagation: when `A` is symmetric with
nonnegative entries and strictly positive vertex degrees, `‖B^{-1/2} A B^{-1/2} X‖_F ≤ ‖X‖_F`. -/
theorem norm_normGraphAdj_mul_le {A : Matrix (Fin N) (Fin N) ℝ}
    (hSym : A.IsSymm) (hNonneg : ∀ i j, 0 ≤ A i j) (hDeg : ∀ i, 0 < degVec A i)
    (X : Matrix (Fin N) (Fin C) ℝ) : ‖normGraphAdj A * X‖ ≤ ‖X‖ := by
  have hsq : ‖normGraphAdj A * X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [frobenius_norm_sq_eq, frobenius_norm_sq_eq]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ ↦ by
      simpa only [dotProduct, Matrix.mulVec, Matrix.mul_apply, sq] using
        dotProduct_normGraphAdj_mulVec_self_le hSym hNonneg hDeg (fun r ↦ X r j)
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg X)).2
/-- Unconditional Lipschitz continuity of `X ↦ gcnForward A X Θ` with respect to the Frobenius
norm (equivalently `‖WithLp.toLp 2 ...‖`). -/
theorem lipschitz_gcnForward_input (A : Matrix (Fin N) (Fin N) ℝ)
    (Θ : Matrix (Fin cIn) (Fin cOut) ℝ) :
    LipschitzWith (‖normGraphAdj A‖₊ * ‖Θ‖₊) (fun X ↦ gcnForward A X Θ) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro X Y
  rw [dist_eq_norm, dist_eq_norm, gcnForward_sub_input, gcnForward_def]
  calc ‖normGraphAdj A * (X - Y) * Θ‖ ≤ ‖normGraphAdj A * (X - Y)‖ * ‖Θ‖ :=
        Matrix.frobenius_norm_mul _ _
    _ ≤ (‖normGraphAdj A‖ * ‖X - Y‖) * ‖Θ‖ := by gcongr; exact Matrix.frobenius_norm_mul _ _
    _ = ↑(‖normGraphAdj A‖₊ * ‖Θ‖₊) * ‖X - Y‖ := by push_cast; ring
/-- Sharp `‖Θ‖_F`-Lipschitz bound for `X ↦ gcnForward A X Θ` when `A` is symmetric with
nonnegative entries and strictly positive vertex degrees. -/
theorem lipschitz_gcnForward_input_of_posDeg {A : Matrix (Fin N) (Fin N) ℝ}
    (hSym : A.IsSymm) (hNonneg : ∀ i j, 0 ≤ A i j) (hDeg : ∀ i, 0 < degVec A i)
    (Θ : Matrix (Fin cIn) (Fin cOut) ℝ) : LipschitzWith ‖Θ‖₊ (fun X ↦ gcnForward A X Θ) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro X Y
  rw [dist_eq_norm, dist_eq_norm, gcnForward_sub_input, gcnForward_def]
  calc ‖normGraphAdj A * (X - Y) * Θ‖ ≤ ‖normGraphAdj A * (X - Y)‖ * ‖Θ‖ :=
        Matrix.frobenius_norm_mul _ _
    _ ≤ ‖X - Y‖ * ‖Θ‖ := by gcongr; exact norm_normGraphAdj_mul_le hSym hNonneg hDeg (X - Y)
    _ = ↑‖Θ‖₊ * ‖X - Y‖ := by simp [mul_comm]
/-- Euclidean `WithLp.toLp 2` form of the Lipschitz bound for `gcnForward A · Θ`. -/
theorem dist_gcnForward_toLp_le (A : Matrix (Fin N) (Fin N) ℝ)
    (X Y : Matrix (Fin N) (Fin cIn) ℝ) (Θ : Matrix (Fin cIn) (Fin cOut) ℝ) :
    ‖WithLp.toLp 2 (fun p : Fin N × Fin cOut ↦ gcnForward A X Θ p.1 p.2 -
        gcnForward A Y Θ p.1 p.2)‖ ≤
      ‖normGraphAdj A‖ * ‖Θ‖ * ‖WithLp.toLp 2 (fun p : Fin N × Fin cIn ↦ (X - Y) p.1 p.2)‖ := by
  have h1 := (lipschitzWith_iff_dist_le_mul.mp (lipschitz_gcnForward_input A Θ)) X Y
  rw [dist_eq_norm, dist_eq_norm, frobenius_norm_eq_toLp (X - Y),
    frobenius_norm_eq_toLp (gcnForward A X Θ - gcnForward A Y Θ)] at h1
  simpa [NNReal.coe_mul] using h1
end GraphFrobenius
end GraphConvolution

/-! ### Entrywise ReLU Activation and `gPool` / `gUnpool` Operators -/

section ReluAndPooling
variable {k N C : ℕ}
/-- Entrywise ReLU activation `reluMatrix X := (relu (X i j))_{i, j}` on feature matrices. -/
def reluMatrix (X : Matrix (Fin N) (Fin C) ℝ) : Matrix (Fin N) (Fin C) ℝ :=
  Matrix.of fun i j ↦ NeuralNetwork.relu (X i j)
lemma reluMatrix_def (X : Matrix (Fin N) (Fin C) ℝ) :
    reluMatrix X = Matrix.of fun i j ↦ NeuralNetwork.relu (X i j) := rfl
@[simp, grind =] lemma reluMatrix_apply (X : Matrix (Fin N) (Fin C) ℝ) (i : Fin N) (j : Fin C) :
    reluMatrix X i j = NeuralNetwork.relu (X i j) := rfl
/-- Every entry of `reluMatrix X` is nonnegative. -/
theorem reluMatrix_nonneg (X : Matrix (Fin N) (Fin C) ℝ) (i : Fin N) (j : Fin C) :
    0 ≤ reluMatrix X i j := NeuralNetwork.relu_nonneg (X i j)
/-- Entrywise ReLU is continuous on `Matrix (Fin N) (Fin C) ℝ`. -/
theorem continuous_reluMatrix : Continuous (reluMatrix (N := N) (C := C)) :=
  continuous_matrix fun i j ↦ NeuralNetwork.continuous_relu.comp (continuous_id.matrix_elem i j)
/-- Trainable scalar projection score `X *ᵥ p` used in `gPool` node selection. -/
def gPoolScore (X : Matrix (Fin N) (Fin C) ℝ) (p : Fin C → ℝ) : Fin N → ℝ := X.mulVec p
lemma gPoolScore_def (X : Matrix (Fin N) (Fin C) ℝ) (p : Fin C → ℝ) :
    gPoolScore X p = X.mulVec p := rfl
@[simp, grind =] lemma gPoolScore_apply (X : Matrix (Fin N) (Fin C) ℝ) (p : Fin C → ℝ)
    (i : Fin N) : gPoolScore X p i = ∑ j, X i j * p j := rfl
/-- Joint continuity of `gPoolScore X p` in `(X, p)`. -/
theorem continuous_gPoolScore :
    Continuous (fun pair : Matrix (Fin N) (Fin C) ℝ × (Fin C → ℝ) ↦ gPoolScore pair.1 pair.2) := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun pair : Matrix (Fin N) (Fin C) ℝ × (Fin C → ℝ) ↦
    ∑ j : Fin C, pair.1 i j * pair.2 j
  fun_prop
/-- Graph pooling operator `gPoolSelect sel X` restricting `X` along `sel : Fin k ↪ Fin N`. -/
def gPoolSelect (sel : Fin k ↪ Fin N) (X : Matrix (Fin N) (Fin C) ℝ) : Matrix (Fin k) (Fin C) ℝ :=
  Matrix.of fun i j ↦ X (sel i) j
lemma gPoolSelect_def (sel : Fin k ↪ Fin N) (X : Matrix (Fin N) (Fin C) ℝ) :
    gPoolSelect sel X = Matrix.of fun i j ↦ X (sel i) j := rfl
@[simp, grind =] lemma gPoolSelect_apply (sel : Fin k ↪ Fin N) (X : Matrix (Fin N) (Fin C) ℝ)
    (i : Fin k) (j : Fin C) : gPoolSelect sel X i j = X (sel i) j := rfl
@[simp, grind =] lemma gPoolSelect_sub (sel : Fin k ↪ Fin N) (X Y : Matrix (Fin N) (Fin C) ℝ) :
    gPoolSelect sel X - gPoolSelect sel Y = gPoolSelect sel (X - Y) := rfl
/-- Graph unpooling operator `gUnpoolEmbed sel X` placing rows of `X` at `sel r` and zero on
unselected vertices. -/
def gUnpoolEmbed (sel : Fin k ↪ Fin N) (X : Matrix (Fin k) (Fin C) ℝ) : Matrix (Fin N) (Fin C) ℝ :=
  Matrix.of fun i j ↦ ∑ r : Fin k, if sel r = i then X r j else 0
lemma gUnpoolEmbed_def (sel : Fin k ↪ Fin N) (X : Matrix (Fin k) (Fin C) ℝ) :
    gUnpoolEmbed sel X = Matrix.of fun i j ↦ ∑ r : Fin k, if sel r = i then X r j else 0 := rfl
@[simp, grind =] lemma gUnpoolEmbed_apply (sel : Fin k ↪ Fin N) (X : Matrix (Fin k) (Fin C) ℝ)
    (i : Fin N) (j : Fin C) :
    gUnpoolEmbed sel X i j = ∑ r : Fin k, if sel r = i then X r j else 0 := rfl
@[grind =] lemma gUnpoolEmbed_apply_sel (sel : Fin k ↪ Fin N) (X : Matrix (Fin k) (Fin C) ℝ)
    (r : Fin k) (j : Fin C) : gUnpoolEmbed sel X (sel r) j = X r j := by
  simp [gUnpoolEmbed_apply, sel.injective.eq_iff]
lemma gUnpoolEmbed_apply_not_mem (sel : Fin k ↪ Fin N) (X : Matrix (Fin k) (Fin C) ℝ)
    {i : Fin N} (hi : ∀ r, sel r ≠ i) (j : Fin C) : gUnpoolEmbed sel X i j = 0 := by
  simp [gUnpoolEmbed_apply, hi]
@[simp, grind =] lemma gUnpoolEmbed_sub (sel : Fin k ↪ Fin N) (X Y : Matrix (Fin k) (Fin C) ℝ) :
    gUnpoolEmbed sel X - gUnpoolEmbed sel Y = gUnpoolEmbed sel (X - Y) := by
  ext i j; simp only [Matrix.sub_apply, gUnpoolEmbed_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
/-- `gUnpoolEmbed sel` is a right inverse to `gPoolSelect sel`. -/
@[simp, grind =] theorem gPoolSelect_gUnpoolEmbed (sel : Fin k ↪ Fin N)
    (X : Matrix (Fin k) (Fin C) ℝ) : gPoolSelect sel (gUnpoolEmbed sel X) = X := by ext r j; simp
/-- `gPoolSelect sel` is continuous. -/
theorem continuous_gPoolSelect (sel : Fin k ↪ Fin N) : Continuous (gPoolSelect sel (C := C)) :=
  continuous_matrix fun i j ↦ continuous_id.matrix_elem (sel i) j
/-- `gUnpoolEmbed sel` is continuous. -/
theorem continuous_gUnpoolEmbed (sel : Fin k ↪ Fin N) : Continuous (gUnpoolEmbed sel (C := C)) := by
  refine continuous_matrix fun i j ↦ ?_
  change Continuous fun X : Matrix (Fin k) (Fin C) ℝ ↦ ∑ r : Fin k, if sel r = i then X r j else 0
  refine continuous_finsetSum _ fun r _ ↦ ?_
  by_cases hr : sel r = i
  · simpa [hr] using continuous_id.matrix_elem r j
  · simp [hr, continuous_const]

section PoolingMetric
open scoped Matrix.Norms.Frobenius

/-- Entrywise ReLU is `1`-Lipschitz with respect to the Frobenius norm. -/
theorem lipschitzWith_one_reluMatrix : LipschitzWith 1 (reluMatrix (N := N) (C := C)) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro X Y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hsq : ‖reluMatrix X - reluMatrix Y‖ ^ 2 ≤ ‖X - Y‖ ^ 2 := by
    rw [frobenius_norm_sq_eq, frobenius_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hlip := (lipschitzWith_iff_dist_le_mul.mp NeuralNetwork.lipschitzWith_relu) (X i j) (Y i j)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
    simpa [sq_abs] using show |NeuralNetwork.relu (X i j) - NeuralNetwork.relu (Y i j)| ^ 2 ≤
        |X i j - Y i j| ^ 2 by
      nlinarith [abs_nonneg (NeuralNetwork.relu (X i j) - NeuralNetwork.relu (Y i j)),
        abs_nonneg (X i j - Y i j)]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
/-- `gPoolSelect sel` is a contraction in the Frobenius norm. -/
theorem norm_gPoolSelect_le (sel : Fin k ↪ Fin N) (X : Matrix (Fin N) (Fin C) ℝ) :
    ‖gPoolSelect sel X‖ ≤ ‖X‖ := by
  have hsq : ‖gPoolSelect sel X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [frobenius_norm_sq_eq, frobenius_norm_sq_eq]
    calc ∑ i : Fin k, ∑ j : Fin C, X (sel i) j ^ 2
        = ∑ x ∈ Finset.univ.map sel, ∑ j : Fin C, X x j ^ 2 := by rw [Finset.sum_map]
      _ ≤ ∑ x : Fin N, ∑ j : Fin C, X x j ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg X)).2
/-- `gPoolSelect sel` is `1`-Lipschitz with respect to the Frobenius norm. -/
theorem lipschitzWith_one_gPoolSelect (sel : Fin k ↪ Fin N) :
    LipschitzWith 1 (gPoolSelect sel (C := C)) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro X Y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, gPoolSelect_sub]
  exact norm_gPoolSelect_le sel (X - Y)
/-- `gUnpoolEmbed sel` preserves the Frobenius norm (`‖gUnpoolEmbed sel X‖_F = ‖X‖_F`). -/
theorem norm_gUnpoolEmbed_eq (sel : Fin k ↪ Fin N) (X : Matrix (Fin k) (Fin C) ℝ) :
    ‖gUnpoolEmbed sel X‖ = ‖X‖ := by
  have hsq : ‖gUnpoolEmbed sel X‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [frobenius_norm_sq_eq, frobenius_norm_sq_eq]; classical
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map sel))]
    · rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp
    · intro i _ hi
      have hnot : ∀ r : Fin k, sel r ≠ i := fun r hri ↦
        hi (Finset.mem_map.mpr ⟨r, Finset.mem_univ r, hri⟩)
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [gUnpoolEmbed_apply_not_mem sel X hnot j, zero_pow two_ne_zero]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
/-- `gUnpoolEmbed sel` is a Frobenius-norm isometry. -/
theorem isometry_gUnpoolEmbed (sel : Fin k ↪ Fin N) : Isometry (gUnpoolEmbed sel (C := C)) := by
  rw [isometry_iff_dist_eq]; intro X Y
  rw [dist_eq_norm, dist_eq_norm, gUnpoolEmbed_sub, norm_gUnpoolEmbed_eq]
/-- `gUnpoolEmbed sel` is `1`-Lipschitz with respect to the Frobenius norm. -/
theorem lipschitzWith_one_gUnpoolEmbed (sel : Fin k ↪ Fin N) :
    LipschitzWith 1 (gUnpoolEmbed sel (C := C)) := (isometry_gUnpoolEmbed sel).lipschitzWith
end PoolingMetric

end ReluAndPooling

/-! ### Encoder–Decoder `GU-Net` Architecture -/

section GUNetArchitecture

/-- A single `GU-Net` layer `T_ℓ : X ↦ reluMatrix (gcnForward adj (poolOp X) weight)`
mapping feature matrices from `ℝ^{nIn × cIn}` to `ℝ^{nMid × cOut}`. -/
structure GUNetLayer (nIn nMid cIn cOut : ℕ) where
  /-- Pooling (`gPool`) or unpooling (`gUnpool`) operator acting on vertex indices. -/
  poolOp : Matrix (Fin nIn) (Fin cIn) ℝ → Matrix (Fin nMid) (Fin cIn) ℝ
  /-- Graph adjacency matrix on the pooled or unpooled vertex set (`nMid` vertices). -/
  adj : Matrix (Fin nMid) (Fin nMid) ℝ
  /-- Trainable feature weight matrix `Θ_ℓ ∈ ℝ^{cIn × cOut}`. -/
  weight : Matrix (Fin cIn) (Fin cOut) ℝ

namespace GUNetLayer
variable {nIn nMid cIn cOut : ℕ}
/-- Weight-parametrized realization `X ↦ reluMatrix (gcnForward L.adj (L.poolOp X) W)`. -/
def evalWith (L : GUNetLayer nIn nMid cIn cOut) (W : Matrix (Fin cIn) (Fin cOut) ℝ)
    (X : Matrix (Fin nIn) (Fin cIn) ℝ) : Matrix (Fin nMid) (Fin cOut) ℝ :=
  reluMatrix (gcnForward L.adj (L.poolOp X) W)
lemma evalWith_def (L : GUNetLayer nIn nMid cIn cOut) (W : Matrix (Fin cIn) (Fin cOut) ℝ)
    (X : Matrix (Fin nIn) (Fin cIn) ℝ) :
    L.evalWith W X = reluMatrix (gcnForward L.adj (L.poolOp X) W) := rfl
/-- Realization `T_ℓ(X) = s(GCN(p(X); Θ_ℓ))` of a `GU-Net` layer. -/
def eval (L : GUNetLayer nIn nMid cIn cOut) (X : Matrix (Fin nIn) (Fin cIn) ℝ) :
    Matrix (Fin nMid) (Fin cOut) ℝ := L.evalWith L.weight X
lemma eval_def (L : GUNetLayer nIn nMid cIn cOut) (X : Matrix (Fin nIn) (Fin cIn) ℝ) :
    L.eval X = reluMatrix (gcnForward L.adj (L.poolOp X) L.weight) := rfl
@[simp, grind =] lemma evalWith_weight (L : GUNetLayer nIn nMid cIn cOut)
    (X : Matrix (Fin nIn) (Fin cIn) ℝ) : L.evalWith L.weight X = L.eval X := rfl
lemma evalWith_nonneg (L : GUNetLayer nIn nMid cIn cOut) (W : Matrix (Fin cIn) (Fin cOut) ℝ)
    (X : Matrix (Fin nIn) (Fin cIn) ℝ) (i : Fin nMid) (j : Fin cOut) :
    0 ≤ L.evalWith W X i j := reluMatrix_nonneg _ i j
lemma eval_nonneg (L : GUNetLayer nIn nMid cIn cOut) (X : Matrix (Fin nIn) (Fin cIn) ℝ)
    (i : Fin nMid) (j : Fin cOut) : 0 ≤ L.eval X i j := L.evalWith_nonneg L.weight X i j
/-- Joint continuity of `L.evalWith W X` in `(X, W)` whenever `L.poolOp` is continuous. -/
theorem continuous_evalWith (L : GUNetLayer nIn nMid cIn cOut) (hPool : Continuous L.poolOp) :
    Continuous (fun p : Matrix (Fin nIn) (Fin cIn) ℝ × Matrix (Fin cIn) (Fin cOut) ℝ ↦
      L.evalWith p.2 p.1) :=
  continuous_reluMatrix.comp ((continuous_gcnForward L.adj).comp (hPool.prodMap continuous_id))
/-- Continuity of `L.eval` whenever `L.poolOp` is continuous. -/
theorem continuous_eval (L : GUNetLayer nIn nMid cIn cOut) (hPool : Continuous L.poolOp) :
    Continuous L.eval :=
  continuous_reluMatrix.comp ((continuous_gcnForward L.adj).comp (hPool.prodMk continuous_const))
section LayerLipschitz
open scoped Matrix.Norms.Frobenius
private lemma lipschitzWith_eval_aux (L : GUNetLayer nIn nMid cIn cOut) {kGcn kPool : ℝ≥0}
    (hGcn : LipschitzWith kGcn (fun Z ↦ gcnForward L.adj Z L.weight))
    (hPool : LipschitzWith kPool L.poolOp) : LipschitzWith (kGcn * kPool) L.eval := by
  rw [lipschitzWith_iff_dist_le_mul]; intro X Y
  have h1 := (lipschitzWith_iff_dist_le_mul.mp lipschitzWith_one_reluMatrix)
    (gcnForward L.adj (L.poolOp X) L.weight) (gcnForward L.adj (L.poolOp Y) L.weight)
  have h2 := (lipschitzWith_iff_dist_le_mul.mp hGcn) (L.poolOp X) (L.poolOp Y)
  have h3 := (lipschitzWith_iff_dist_le_mul.mp hPool) X Y
  simp only [NNReal.coe_one, one_mul, NNReal.coe_mul] at h1 ⊢
  calc dist (L.eval X) (L.eval Y) ≤ dist (gcnForward L.adj (L.poolOp X) L.weight)
          (gcnForward L.adj (L.poolOp Y) L.weight) := h1
    _ ≤ ↑kGcn * (↑kPool * dist X Y) := h2.trans (by gcongr)
    _ = ↑kGcn * ↑kPool * dist X Y := by ring
/-- Lipschitz bound for `L.eval` when `L.poolOp` is `kPool`-Lipschitz. -/
theorem lipschitzWith_eval (L : GUNetLayer nIn nMid cIn cOut) {kPool : ℝ≥0}
    (hPool : LipschitzWith kPool L.poolOp) :
    LipschitzWith (‖normGraphAdj L.adj‖₊ * ‖L.weight‖₊ * kPool) L.eval :=
  L.lipschitzWith_eval_aux (lipschitz_gcnForward_input L.adj L.weight) hPool
/-- Sharp `‖L.weight‖₊`-Lipschitz bound when `L.poolOp` is `1`-Lipschitz and `L.adj` is
symmetric with nonnegative entries and strictly positive vertex degrees. -/
theorem lipschitzWith_eval_of_posDeg (L : GUNetLayer nIn nMid cIn cOut)
    (hPool : LipschitzWith 1 L.poolOp) (hSym : L.adj.IsSymm)
    (hNonneg : ∀ i j, 0 ≤ L.adj i j) (hDeg : ∀ i, 0 < degVec L.adj i) :
    LipschitzWith ‖L.weight‖₊ L.eval := by
  simpa [mul_one] using L.lipschitzWith_eval_aux
    (lipschitz_gcnForward_input_of_posDeg hSym hNonneg hDeg L.weight) hPool
end LayerLipschitz
end GUNetLayer
/-- Inductive nonempty chain of dimension-compatible `GU-Net` layers mapping
`ℝ^{nIn × cIn}` to `ℝ^{nOut × cOut}`. -/
inductive GUNetChain : ℕ → ℕ → ℕ → ℕ → Type
  /-- A single-layer `GU-Net` chain. -/
  | single {nIn nOut cIn cOut : ℕ} (layer : GUNetLayer nIn nOut cIn cOut) :
      GUNetChain nIn cIn nOut cOut
  /-- Prepending a layer before a compatible tail chain. -/
  | cons {nIn nMid nOut cIn cMid cOut : ℕ} (head : GUNetLayer nIn nMid cIn cMid)
      (tail : GUNetChain nMid cMid nOut cOut) : GUNetChain nIn cIn nOut cOut
namespace GUNetChain
/-- Number of layers in a `GUNetChain`. -/
def length {nIn cIn nOut cOut : ℕ} : GUNetChain nIn cIn nOut cOut → ℕ
  | .single _ => 1 | .cons _ tail => tail.length + 1
@[simp, grind =] lemma length_single {nIn nOut cIn cOut : ℕ}
    (L : GUNetLayer nIn nOut cIn cOut) : (GUNetChain.single L).length = 1 := rfl
@[simp, grind =] lemma length_cons {nIn nMid nOut cIn cMid cOut : ℕ}
    (head : GUNetLayer nIn nMid cIn cMid) (tail : GUNetChain nMid cMid nOut cOut) :
    (GUNetChain.cons head tail).length = tail.length + 1 := rfl
/-- Serial composition of two dimension-compatible `GU-Net` chains (`C₂ ∘ C₁`). -/
def comp {n₁ c₁ n₂ c₂ n₃ c₃ : ℕ} :
    GUNetChain n₁ c₁ n₂ c₂ → GUNetChain n₂ c₂ n₃ c₃ → GUNetChain n₁ c₁ n₃ c₃
  | .single L, C₂ => .cons L C₂ | .cons head tail, C₂ => .cons head (tail.comp C₂)
@[simp, grind =] lemma length_comp {n₁ c₁ n₂ c₂ n₃ c₃ : ℕ}
    (C₁ : GUNetChain n₁ c₁ n₂ c₂) (C₂ : GUNetChain n₂ c₂ n₃ c₃) :
    (C₁.comp C₂).length = C₁.length + C₂.length := by
  induction C₁ with | single _ => simp [comp, add_comm] | cons _ _ ih => simp [comp, ih]; omega
/-- Product space of trainable weight matrices along a `GUNetChain`. -/
def Weights {nIn cIn nOut cOut : ℕ} (C : GUNetChain nIn cIn nOut cOut) : Type :=
  GUNetChain.rec (motive := fun _ _ _ _ _ ↦ Type)
    (fun {_ _ cIn cOut} _ ↦ Matrix (Fin cIn) (Fin cOut) ℝ)
    (fun {_ _ _ cIn cMid _} _ _ tailW ↦ Matrix (Fin cIn) (Fin cMid) ℝ × tailW) C
instance instTopologicalSpaceWeights {nIn cIn nOut cOut : ℕ}
    (C : GUNetChain nIn cIn nOut cOut) : TopologicalSpace C.Weights :=
  GUNetChain.rec (motive := fun _ _ _ _ C ↦ TopologicalSpace C.Weights)
    (fun _ ↦ inferInstanceAs (TopologicalSpace (Matrix _ _ ℝ)))
    (fun _ _ ih ↦ @instTopologicalSpaceProd _ _
      (inferInstanceAs (TopologicalSpace (Matrix _ _ ℝ))) ih) C
/-- Extract the stored trainable weights `Θ : C.Weights` from a `GUNetChain`. -/
def weights {nIn cIn nOut cOut : ℕ} (C : GUNetChain nIn cIn nOut cOut) : C.Weights :=
  GUNetChain.rec (motive := fun _ _ _ _ C ↦ C.Weights)
    (fun L ↦ L.weight) (fun head _ ih ↦ (head.weight, ih)) C
/-- Inductive predicate stating that every layer's vertex operator `poolOp` in `C` is continuous. -/
inductive PoolContinuous : ∀ {nIn cIn nOut cOut : ℕ}, GUNetChain nIn cIn nOut cOut → Prop
  | single {nIn nOut cIn cOut : ℕ} {L : GUNetLayer nIn nOut cIn cOut} :
      Continuous L.poolOp → PoolContinuous (.single L)
  | cons {nIn nMid nOut cIn cMid cOut : ℕ} {head : GUNetLayer nIn nMid cIn cMid}
      {tail : GUNetChain nMid cMid nOut cOut} :
      Continuous head.poolOp → PoolContinuous tail → PoolContinuous (.cons head tail)
open scoped Matrix.Norms.Frobenius in
/-- Inductive predicate stating that every layer's vertex operator `poolOp` in `C` is Lipschitz. -/
inductive PoolLipschitz : ∀ {nIn cIn nOut cOut : ℕ}, GUNetChain nIn cIn nOut cOut → Prop
  | single {nIn nOut cIn cOut : ℕ} {L : GUNetLayer nIn nOut cIn cOut} {k : ℝ≥0} :
      LipschitzWith k L.poolOp → PoolLipschitz (.single L)
  | cons {nIn nMid nOut cIn cMid cOut : ℕ} {head : GUNetLayer nIn nMid cIn cMid}
      {tail : GUNetChain nMid cMid nOut cOut} {k : ℝ≥0} :
      LipschitzWith k head.poolOp → PoolLipschitz tail → PoolLipschitz (.cons head tail)
end GUNetChain

/-- Weight-parametrized evaluation `guNetChainEval C Θ X` of a `GU-Net` layer chain `C` on
input `X` and weight parameter tuple `Θ : C.Weights`. -/
def guNetChainEval {nIn cIn nOut cOut : ℕ} (C : GUNetChain nIn cIn nOut cOut) :
    C.Weights → Matrix (Fin nIn) (Fin cIn) ℝ → Matrix (Fin nOut) (Fin cOut) ℝ :=
  GUNetChain.rec
    (motive := fun nIn cIn nOut cOut C ↦
      C.Weights → Matrix (Fin nIn) (Fin cIn) ℝ → Matrix (Fin nOut) (Fin cOut) ℝ)
    (fun L W X ↦ L.evalWith W X) (fun head _ ih θ X ↦ ih θ.2 (head.evalWith θ.1 X)) C
@[simp, grind =] lemma guNetChainEval_single {nIn nOut cIn cOut : ℕ}
    (L : GUNetLayer nIn nOut cIn cOut) (W : Matrix (Fin cIn) (Fin cOut) ℝ)
    (X : Matrix (Fin nIn) (Fin cIn) ℝ) :
    guNetChainEval (GUNetChain.single L) W X = L.evalWith W X := rfl
@[simp, grind =] lemma guNetChainEval_cons {nIn nMid nOut cIn cMid cOut : ℕ}
    (head : GUNetLayer nIn nMid cIn cMid) (tail : GUNetChain nMid cMid nOut cOut)
    (W : Matrix (Fin cIn) (Fin cMid) ℝ) (θTail : tail.Weights)
    (X : Matrix (Fin nIn) (Fin cIn) ℝ) :
    guNetChainEval (GUNetChain.cons head tail) (W, θTail) X =
      guNetChainEval tail θTail (head.evalWith W X) := rfl

/-- Evaluation of a `GUNetChain` at its stored layer weights. -/
def GUNetChain.eval {nIn cIn nOut cOut : ℕ} (C : GUNetChain nIn cIn nOut cOut)
    (X : Matrix (Fin nIn) (Fin cIn) ℝ) : Matrix (Fin nOut) (Fin cOut) ℝ :=
  guNetChainEval C C.weights X
@[simp, grind =] lemma GUNetChain.eval_single {nIn nOut cIn cOut : ℕ}
    (L : GUNetLayer nIn nOut cIn cOut) (X : Matrix (Fin nIn) (Fin cIn) ℝ) :
    (GUNetChain.single L).eval X = L.eval X := rfl
@[simp, grind =] lemma GUNetChain.eval_cons {nIn nMid nOut cIn cMid cOut : ℕ}
    (head : GUNetLayer nIn nMid cIn cMid) (tail : GUNetChain nMid cMid nOut cOut)
    (X : Matrix (Fin nIn) (Fin cIn) ℝ) :
    (GUNetChain.cons head tail).eval X = tail.eval (head.eval X) := rfl
@[simp, grind =] theorem GUNetChain.eval_comp {n₁ c₁ n₂ c₂ n₃ c₃ : ℕ}
    (C₁ : GUNetChain n₁ c₁ n₂ c₂) (C₂ : GUNetChain n₂ c₂ n₃ c₃)
    (X : Matrix (Fin n₁) (Fin c₁) ℝ) : (C₁.comp C₂).eval X = C₂.eval (C₁.eval X) := by
  induction C₁ with | single _ => rfl | cons _ _ ih => simp [GUNetChain.comp, ih]

/-- Every output entry of `guNetChainEval` is nonnegative (due to the final ReLU). -/
theorem guNetChainEval_nonneg {nIn cIn nOut cOut : ℕ} :
    ∀ (C : GUNetChain nIn cIn nOut cOut) (Θ : C.Weights)
      (X : Matrix (Fin nIn) (Fin cIn) ℝ) (i : Fin nOut) (j : Fin cOut),
      0 ≤ guNetChainEval C Θ X i j
  | .single L, W, X, i, j => L.evalWith_nonneg W X i j
  | .cons head tail, (W, θTail), X, i, j =>
      guNetChainEval_nonneg tail θTail (head.evalWith W X) i j

private def weightsTail {nIn nMid nOut cIn cMid cOut : ℕ}
    (head : GUNetLayer nIn nMid cIn cMid) (tail : GUNetChain nMid cMid nOut cOut)
    (w : (GUNetChain.cons head tail).Weights) : tail.Weights := w.2

private lemma continuous_guNetChainEval_cons_aux {nIn nMid nOut cIn cMid cOut : ℕ}
    (head : GUNetLayer nIn nMid cIn cMid) (tail : GUNetChain nMid cMid nOut cOut)
    (hHead : Continuous head.poolOp)
    (ih : Continuous (fun p : Matrix (Fin nMid) (Fin cMid) ℝ × tail.Weights ↦
      guNetChainEval tail p.2 p.1)) :
    Continuous (fun p : Matrix (Fin nIn) (Fin cIn) ℝ × (GUNetChain.cons head tail).Weights ↦
      guNetChainEval (GUNetChain.cons head tail) p.2 p.1) := by
  have hfst : Continuous (fun w : (GUNetChain.cons head tail).Weights ↦ w.1) :=
    @continuous_fst (Matrix (Fin cIn) (Fin cMid) ℝ) tail.Weights
      inferInstance (GUNetChain.instTopologicalSpaceWeights tail)
  have hsnd : Continuous (weightsTail head tail) :=
    @continuous_snd (Matrix (Fin cIn) (Fin cMid) ℝ) tail.Weights
      inferInstance (GUNetChain.instTopologicalSpaceWeights tail)
  have h1 : Continuous (fun p : Matrix (Fin nIn) (Fin cIn) ℝ ×
      (GUNetChain.cons head tail).Weights ↦ head.evalWith p.2.1 p.1) := by
    change Continuous ((fun q : Matrix (Fin nIn) (Fin cIn) ℝ × Matrix (Fin cIn) (Fin cMid) ℝ ↦
        head.evalWith q.2 q.1) ∘
      (fun p : Matrix (Fin nIn) (Fin cIn) ℝ × (GUNetChain.cons head tail).Weights ↦ (p.1, p.2.1)))
    exact (head.continuous_evalWith hHead).comp (continuous_fst.prodMk (hfst.comp continuous_snd))
  exact ih.comp (h1.prodMk (hsnd.comp continuous_snd))

/-- Joint continuity of `guNetChainEval C Θ X` in `(X, Θ)` when every layer's `poolOp` is
continuous. -/
theorem continuous_guNetChainEval {nIn cIn nOut cOut : ℕ}
    {C : GUNetChain nIn cIn nOut cOut} (hC : C.PoolContinuous) :
    Continuous (fun p : Matrix (Fin nIn) (Fin cIn) ℝ × C.Weights ↦ guNetChainEval C p.2 p.1) := by
  induction hC with
  | @single _ _ _ _ L hL => exact L.continuous_evalWith hL
  | @cons _ _ _ _ _ _ head tail hHead _ ih =>
      exact continuous_guNetChainEval_cons_aux head tail hHead ih
/-- Continuity of `C.eval` when every layer's `poolOp` is continuous. -/
theorem GUNetChain.continuous_eval {nIn cIn nOut cOut : ℕ} (C : GUNetChain nIn cIn nOut cOut)
    (hC : C.PoolContinuous) : Continuous C.eval := by
  induction hC with
  | @single _ _ _ _ L hL => exact L.continuous_eval hL
  | @cons _ _ _ _ _ _ head _ hHead _ ih => exact ih.comp (head.continuous_eval hHead)

open scoped Matrix.Norms.Frobenius in
/-- Existence of a Frobenius Lipschitz constant for `C.eval` whenever every layer's `poolOp` is
Lipschitz. -/
theorem exists_lipschitzWith_guNetChain {nIn cIn nOut cOut : ℕ}
    {C : GUNetChain nIn cIn nOut cOut} (hC : C.PoolLipschitz) :
    ∃ K : ℝ≥0, LipschitzWith K C.eval := by
  induction hC with
  | @single _ _ _ _ L k hk => exact ⟨_, L.lipschitzWith_eval hk⟩
  | @cons _ _ _ _ _ _ head _ k hk _ ih =>
      obtain ⟨Kt, hKt⟩ := ih
      exact ⟨Kt * (‖normGraphAdj head.adj‖₊ * ‖head.weight‖₊ * k),
        hKt.comp (head.lipschitzWith_eval hk)⟩

/-- Symmetric encoder–decoder `GU-Net` architecture
`\mathcal{G} = T_{2P}^{gU} \circ \dots \circ T_{P+1}^{gU} \circ T_P^{gP} \circ \dots \circ T_1^{gP}`
with `depth` `P ≥ 1` encoder and decoder layers, mapping `ℝ^{N × nC}` to `ℝ^{N × nC}`. -/
structure GUNet (N nC nBottleneck hF : ℕ) where
  /-- Half-depth `P ≥ 1` (shared length of encoder and decoder chains). -/
  depth : ℕ
  /-- Positivity of the half-depth `P`. -/
  depth_pos : 0 < depth
  /-- Encoder chain `T_P^{gP} ∘ ... ∘ T_1^{gP}` from `(N, nC)` to `(nBottleneck, hF)`. -/
  encoder : GUNetChain N nC nBottleneck hF
  /-- Exact encoder layer count `P`. -/
  encoder_length : encoder.length = depth
  /-- Decoder chain `T_{2P}^{gU} ∘ ... ∘ T_{P+1}^{gU}` from `(nBottleneck, hF)` to `(N, nC)`. -/
  decoder : GUNetChain nBottleneck hF N nC
  /-- Exact decoder layer count `P`. -/
  decoder_length : decoder.length = depth

section GUNetAPI

variable {N nC nBottleneck hF : ℕ}

/-- Flattened `2P`-layer chain `encoder.comp decoder` of a `GU-Net`. -/
def GUNet.toChain (G : GUNet N nC nBottleneck hF) : GUNetChain N nC N nC :=
  G.encoder.comp G.decoder
lemma GUNet.length_toChain (G : GUNet N nC nBottleneck hF) : G.toChain.length = 2 * G.depth := by
  rw [GUNet.toChain, GUNetChain.length_comp, G.encoder_length, G.decoder_length]; omega
/-- Forward evaluation `\mathcal{G}(X)` of a symmetric encoder–decoder `GU-Net`. -/
def GUNet.eval (G : GUNet N nC nBottleneck hF) (X : Matrix (Fin N) (Fin nC) ℝ) :
    Matrix (Fin N) (Fin nC) ℝ := G.decoder.eval (G.encoder.eval X)
lemma GUNet.eval_def (G : GUNet N nC nBottleneck hF) (X : Matrix (Fin N) (Fin nC) ℝ) :
    G.eval X = G.decoder.eval (G.encoder.eval X) := rfl
lemma GUNet.eval_eq_toChain (G : GUNet N nC nBottleneck hF) (X : Matrix (Fin N) (Fin nC) ℝ) :
    G.eval X = G.toChain.eval X := by simp [GUNet.eval, GUNet.toChain]
/-- Weight-parametrized forward evaluation of a `GU-Net` in `(X, θEnc, θDec)`. -/
def guNetEval (G : GUNet N nC nBottleneck hF) (θEnc : G.encoder.Weights)
    (θDec : G.decoder.Weights) (X : Matrix (Fin N) (Fin nC) ℝ) : Matrix (Fin N) (Fin nC) ℝ :=
  guNetChainEval G.decoder θDec (guNetChainEval G.encoder θEnc X)
lemma guNetEval_def (G : GUNet N nC nBottleneck hF) (θEnc : G.encoder.Weights)
    (θDec : G.decoder.Weights) (X : Matrix (Fin N) (Fin nC) ℝ) :
    guNetEval G θEnc θDec X = guNetChainEval G.decoder θDec (guNetChainEval G.encoder θEnc X) := rfl
@[simp, grind =] lemma guNetEval_weights (G : GUNet N nC nBottleneck hF)
    (X : Matrix (Fin N) (Fin nC) ℝ) :
    guNetEval G G.encoder.weights G.decoder.weights X = G.eval X := rfl
/-- Every output entry of a `GU-Net` is nonnegative. -/
theorem guNet_nonneg (G : GUNet N nC nBottleneck hF) (X : Matrix (Fin N) (Fin nC) ℝ)
    (i : Fin N) (j : Fin nC) : 0 ≤ G.eval X i j :=
  guNetChainEval_nonneg G.decoder G.decoder.weights (G.encoder.eval X) i j
/-- Joint continuity of `guNetEval` in input `X` and all encoder/decoder weights
`(θEnc, θDec)`. -/
theorem continuous_guNetEval (G : GUNet N nC nBottleneck hF)
    (hEnc : G.encoder.PoolContinuous) (hDec : G.decoder.PoolContinuous) :
    Continuous (fun p : Matrix (Fin N) (Fin nC) ℝ × G.encoder.Weights × G.decoder.Weights ↦
      guNetEval G p.2.1 p.2.2 p.1) := by
  have h1 : Continuous (fun p : Matrix (Fin N) (Fin nC) ℝ ×
      G.encoder.Weights × G.decoder.Weights ↦ guNetChainEval G.encoder p.2.1 p.1) :=
    (continuous_guNetChainEval hEnc).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  exact (continuous_guNetChainEval hDec).comp (h1.prodMk (continuous_snd.comp continuous_snd))
/-- Continuity of `G.eval` whenever all pooling/unpooling operators in `G` are continuous. -/
theorem continuous_guNet (G : GUNet N nC nBottleneck hF)
    (hEnc : G.encoder.PoolContinuous) (hDec : G.decoder.PoolContinuous) : Continuous G.eval :=
  (G.decoder.continuous_eval hDec).comp (G.encoder.continuous_eval hEnc)
open scoped Matrix.Norms.Frobenius in
/-- Frobenius Lipschitz continuity of `G.eval` whenever all pooling/unpooling operators in `G`
are Lipschitz. -/
theorem lipschitz_guNet (G : GUNet N nC nBottleneck hF)
    (hEnc : G.encoder.PoolLipschitz) (hDec : G.decoder.PoolLipschitz) :
    ∃ K : ℝ≥0, LipschitzWith K G.eval := by
  obtain ⟨Ke, hKe⟩ := exists_lipschitzWith_guNetChain hEnc
  obtain ⟨Kd, hKd⟩ := exists_lipschitzWith_guNetChain hDec
  exact ⟨Kd * Ke, hKd.comp hKe⟩
end GUNetAPI

end GUNetArchitecture

/-! ### Concrete Non-Degenerate Witness on the 4-Cycle Graph -/

section ConcreteWitness

/-- 4-vertex cycle graph `C_4` on `Fin 4`. -/
abbrev cycle4 : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4
/-- Adjacency matrix with unit self-loops `A = A(C_4) + I_4` on `Fin 4`. -/
def cycle4Adj : Matrix (Fin 4) (Fin 4) ℝ := graphAdjWithSelfLoops cycle4
lemma degVec_cycle4Adj (i : Fin 4) : degVec cycle4Adj i = 3 := by
  have hdeg : cycle4.degree i = 2 := SimpleGraph.cycleGraph_degree_three_le (n := 1) (v := i)
  rw [cycle4Adj, degVec_graphAdjWithSelfLoops, hdeg]; norm_num
lemma degVec_cycle4Adj_pos (i : Fin 4) : 0 < degVec cycle4Adj i := by
  rw [degVec_cycle4Adj]; norm_num
/-- Normalized-adjacency Rayleigh bound specialized to `cycle4Adj`. -/
theorem abs_dotProduct_normGraphAdj_cycle4Adj_le (x : Fin 4 → ℝ) :
    |dotProduct x ((normGraphAdj cycle4Adj).mulVec x)| ≤ dotProduct x x :=
  abs_dotProduct_normGraphAdj_le (isSymm_graphAdjWithSelfLoops cycle4)
    (graphAdjWithSelfLoops_nonneg cycle4) degVec_cycle4Adj_pos x
open scoped Matrix.Norms.Frobenius in
/-- Normalized-adjacency Frobenius contraction specialized to `cycle4Adj`. -/
theorem norm_normGraphAdj_cycle4Adj_mul_le {C : ℕ} (X : Matrix (Fin 4) (Fin C) ℝ) :
    ‖normGraphAdj cycle4Adj * X‖ ≤ ‖X‖ :=
  norm_normGraphAdj_mul_le (isSymm_graphAdjWithSelfLoops cycle4)
    (graphAdjWithSelfLoops_nonneg cycle4) degVec_cycle4Adj_pos X
/-- Coarse 2-vertex complete graph with unit self-loops for the bottleneck layer. -/
def pooledAdj2 : Matrix (Fin 2) (Fin 2) ℝ := graphAdjWithSelfLoops (⊤ : SimpleGraph (Fin 2))
/-- Injective vertex selection `Fin 2 ↪ Fin 4` picking even vertices `0 ↦ 0, 1 ↦ 2` of `C_4`. -/
def sel4to2 : Fin 2 ↪ Fin 4 where
  toFun i := ⟨2 * i.1, by omega⟩
  inj' i j h := by ext; have hv := congrArg Fin.val h; dsimp at hv; omega
/-- Non-degenerate encoder weight matrix `Θ_1 ∈ ℝ^{3 × 4}` (`n_c = 3` tissues, `h_f = 4`). -/
def encWeight4to2 : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else (1 / 4 : ℝ)
/-- Non-degenerate decoder weight matrix `Θ_2 ∈ ℝ^{4 × 3}` (`h_f = 4`, `n_c = 3` tissues). -/
def decWeight2to4 : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else (1 / 4 : ℝ)
/-- Concrete `gPool` encoder layer mapping `ℝ^{4 × 3} → ℝ^{2 × 4}`. -/
def encLayer4to2 : GUNetLayer 4 2 3 4 where
  poolOp := gPoolSelect sel4to2; adj := pooledAdj2; weight := encWeight4to2
/-- Concrete `gUnpool` decoder layer mapping `ℝ^{2 × 4} → ℝ^{4 × 3}`. -/
def decLayer2to4 : GUNetLayer 2 4 4 3 where
  poolOp := gUnpoolEmbed sel4to2; adj := cycle4Adj; weight := decWeight2to4
/-- Concrete depth `P = 1` (`D = 2`) encoder–decoder `GU-Net` on `cycle4` (`4 → 2 → 4` vertices,
`n_c = 3` tissues, `h_f = 4` hidden features). -/
def sampleGUNet4 : GUNet 4 3 2 4 where
  depth := 1; depth_pos := Nat.one_pos
  encoder := GUNetChain.single encLayer4to2; encoder_length := rfl
  decoder := GUNetChain.single decLayer2to4; decoder_length := rfl
/-- Nonnegativity of `sampleGUNet4` on arbitrary tissue-feature inputs `X ∈ ℝ^{4 × 3}`. -/
theorem sampleGUNet4_nonneg (X : Matrix (Fin 4) (Fin 3) ℝ) (i : Fin 4) (j : Fin 3) :
    0 ≤ sampleGUNet4.eval X i j := guNet_nonneg sampleGUNet4 X i j
/-- Continuity of `sampleGUNet4.eval : Matrix (Fin 4) (Fin 3) ℝ → Matrix (Fin 4) (Fin 3) ℝ`. -/
theorem continuous_sampleGUNet4 : Continuous sampleGUNet4.eval :=
  continuous_guNet sampleGUNet4
    (.single (continuous_gPoolSelect sel4to2)) (.single (continuous_gUnpoolEmbed sel4to2))
open scoped Matrix.Norms.Frobenius in
/-- Lipschitz continuity of `sampleGUNet4.eval` with respect to the Frobenius norm. -/
theorem lipschitz_sampleGUNet4 : ∃ K : ℝ≥0, LipschitzWith K sampleGUNet4.eval :=
  lipschitz_guNet sampleGUNet4 (.single (lipschitzWith_one_gPoolSelect sel4to2))
    (.single (lipschitzWith_one_gUnpoolEmbed sel4to2))

private lemma gcnForward_entry_pos_of_nonneg {N cIn cOut : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {X : Matrix (Fin N) (Fin cIn) ℝ}
    {Θ : Matrix (Fin cIn) (Fin cOut) ℝ} (hA : ∀ a b, 0 ≤ A a b)
    (hDeg : ∀ a, 0 < degVec A a) (hX : ∀ a b, 0 ≤ X a b) (hΘ : ∀ a b, 0 ≤ Θ a b)
    (i : Fin N) (j : Fin cOut) {m : Fin N} {k : Fin cIn}
    (hAm : 0 < A i m) (hXm : 0 < X m k) (hΘk : 0 < Θ k j) : 0 < gcnForward A X Θ i j := by
  have hnorm_nn : ∀ a b, 0 ≤ normGraphAdj A a b := fun a b ↦ by
    rw [normGraphAdj_apply]; positivity [hA a b]
  have hnorm_pos : 0 < normGraphAdj A i m := by
    rw [normGraphAdj_apply]; exact mul_pos
      (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (hDeg i))) hAm)
      (inv_pos.mpr (Real.sqrt_pos.mpr (hDeg m)))
  have hprop_pos : 0 < (normGraphAdj A * X) i k := by
    rw [Matrix.mul_apply]; exact Finset.sum_pos' (fun r _ ↦ mul_nonneg (hnorm_nn i r) (hX r k))
      ⟨m, Finset.mem_univ m, mul_pos hnorm_pos hXm⟩
  rw [gcnForward_def, Matrix.mul_apply]
  refine Finset.sum_pos' (fun r _ ↦ mul_nonneg ?_ (hΘ r j))
    ⟨k, Finset.mem_univ k, mul_pos hprop_pos hΘk⟩
  rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hnorm_nn i s) (hX s r)

/-- Explicit non-degeneracy witness: on the uniform 3-tissue simplex input `(1/3)_{i,j}`,
`sampleGUNet4.eval` is strictly positive at entry `(0, 0)` (hence nonzero). -/
theorem sampleGUNet4_nontrivial :
    0 < sampleGUNet4.eval (Matrix.of fun _ _ ↦ (1 / 3 : ℝ)) 0 0 := by
  let X₀ : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of fun _ _ ↦ (1 / 3 : ℝ)
  have henc0 : 0 < encLayer4to2.eval X₀ 0 0 := by
    rw [GUNetLayer.eval_def, reluMatrix_apply, NeuralNetwork.relu_def]
    exact lt_max_of_lt_left (gcnForward_entry_pos_of_nonneg (graphAdjWithSelfLoops_nonneg _)
      (degVec_graphAdjWithSelfLoops_pos _) (fun _ _ ↦ by simp [encLayer4to2, X₀])
      (fun a b ↦ by dsimp [encLayer4to2, encWeight4to2]; split_ifs <;> norm_num)
      0 0 (m := 0) (k := 0) (by simp) (by simp [encLayer4to2, X₀])
      (by simp [encLayer4to2, encWeight4to2]))
  have hunpool_nn : ∀ a b, 0 ≤ gUnpoolEmbed sel4to2 (encLayer4to2.eval X₀) a b := fun a b ↦ by
    rw [gUnpoolEmbed_apply]
    exact Finset.sum_nonneg fun r _ ↦ by split_ifs <;> [exact encLayer4to2.eval_nonneg X₀ r b; rfl]
  have hunpool0 : 0 < gUnpoolEmbed sel4to2 (encLayer4to2.eval X₀) 0 0 := by
    simpa only [show (0 : Fin 4) = sel4to2 0 from rfl] using
      show 0 < gUnpoolEmbed sel4to2 (encLayer4to2.eval X₀) (sel4to2 0) 0 by
        rwa [gUnpoolEmbed_apply_sel]
  rw [GUNet.eval]; dsimp [sampleGUNet4]
  change 0 < decLayer2to4.eval (encLayer4to2.eval X₀) 0 0
  rw [GUNetLayer.eval_def, reluMatrix_apply, NeuralNetwork.relu_def]
  exact lt_max_of_lt_left (gcnForward_entry_pos_of_nonneg (graphAdjWithSelfLoops_nonneg _)
    degVec_cycle4Adj_pos hunpool_nn
    (fun a b ↦ by dsimp [decLayer2to4, decWeight2to4]; split_ifs <;> norm_num)
    0 0 (m := 0) (k := 0) (by simp) hunpool0 (by simp [decLayer2to4, decWeight2to4]))

end ConcreteWitness
end Papers.arxiv_2507_16678
