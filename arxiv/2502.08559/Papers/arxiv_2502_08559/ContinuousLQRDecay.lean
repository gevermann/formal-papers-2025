module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Sperl, Luca Saluzzi, Dante Kalise,
   Lars Grüne, "Separable Approximations of Optimal Value Functions and Their Representation by
   Neural Networks", arXiv:2502.08559, https://arxiv.org/abs/2502.08559v2, DOI:
   https://doi.org/10.1137/25m173346x. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.NumericalAnalysis.LinearAlgebra.BernsteinDecay
public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import Papers.arxiv_2502_08559.TrigonometricBenchmarks
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.Analysis.Matrix.L2OpNorm
/-!
# Multi-Agent LQR Value Functions, Continuous-Time Riccati Decay, and Heat/Allen–Cahn S-NNs

This module formalizes Section 4 (`sections/LQRSetting.tex`), Section 4.2 (`sections/CARE.tex`),
and the Allen–Cahn State-Dependent Riccati Equation of Section 6.3 (`sections/NN_ocp.tex`,
lines 203–235) of `arXiv:2502.08559`, together with intended-domain end-to-end verification of
Theorems `\ref{thm.ExpDecay}` and `\ref{thm:separableNN}` on the 1D Neumann heat equation.

## Main declarations

- **Section 1**: `DecayingSensitivity.rectMatrixBlock`, `DecayingSensitivity.lqrInteractionDigraph`,
  `DecayingSensitivity.lqrInteractionDigraph_adj_iff`, `DecayingSensitivity.lqrSymmetricDigraph`,
  `DecayingSensitivity.isSymmetric_lqrSymmetricDigraph`, `DecayingSensitivity.lqrStageCost`,
  `DecayingSensitivity.blocks_eq_zero_of_one_lt_edist_lqrSymmetricDigraph`,
  `DecayingSensitivity.discrete_stabilizable_and_detectable_iff`,
  `DecayingSensitivity.continuous_stabilizable_and_detectable_iff`,
  `DecayingSensitivity.lqrDiscreteOptimalControl`, `DecayingSensitivity.lqr_discrete_optimal_value`,
  `DecayingSensitivity.lqrContinuousOptimalTrajectory`,
  `DecayingSensitivity.lqrContinuousOptimalControl`,
  `DecayingSensitivity.lqr_continuous_optimal_value_matrix`,
  `DecayingSensitivity.lqr_continuous_optimal_value`.
- **Section 2**: `DecayingSensitivity.care_existsUnique_isStabilizingCARE`,
  `DecayingSensitivity.care_closedForm_unique`, `DecayingSensitivity.careScalarSigmaMatrix`,
  `DecayingSensitivity.cfc_apply_eq_zero_of_isBanded_zero_complex`,
  `DecayingSensitivity.cfc_apply_eq_zero_of_isBanded_zero_real`,
  `DecayingSensitivity.exists_counterexample_benzi_complex_isSymm`,
  `DecayingSensitivity.careDecaySupNorm`, `DecayingSensitivity.careDecayPrefactor`,
  `DecayingSensitivity.l2_opNorm_closedFormCARE_le`,
  `DecayingSensitivity.closedFormCARE_eq_smul_one_of_spectrum_subset_singleton`,
  `DecayingSensitivity.isSED_closedFormCARE_pathDigraph`,
  `DecayingSensitivity.hasDecayingSensitivity_closedFormCARE_pathDigraph`.
- **Section 3**: `DecayingSensitivity.neumannStencilMatrix`,
  `DecayingSensitivity.neumannLaplacianMatrix`, `DecayingSensitivity.allenCahnStateMatrix`,
  `DecayingSensitivity.dotProduct_neumannLaplacianMatrix_mulVec`,
  `DecayingSensitivity.spectrum_neumannLaplacianMatrix_subset_Icc`,
  `DecayingSensitivity.not_isBanded_zero_closedFormCARE_neumannLaplacianMatrix`,
  `DecayingSensitivity.not_isDSeparableAgent_one_quadValue_neumannCARE`,
  `DecayingSensitivity.heatEquation_lqr_snn_end_to_end`,
  `DecayingSensitivity.heatEquation_lqr_snn_dim200_verification`,
  `DecayingSensitivity.allenCahnSDREMatrix`, `DecayingSensitivity.allenCahnSDREValue`,
  `DecayingSensitivity.allenCahnSDREMatrix_isStabilizingCARE_and_unique`,
  `DecayingSensitivity.isSED_allenCahnSDREMatrix_of_abs_le`.

## Source correspondence

- `sections/LQRSetting.tex`: `\label{eq:LQR_discrete}`, `\label{def:detect}`.
- `sections/CARE.tex`: `\label{ARE}`, and Example 4.1.
- `sections/NN_ocp.tex`: `\label{eq.AllenCahn}`, `\label{SDRE}` (lines 205–235).

## Formalization Notes

1. **Complex-symmetric vs. Hermitian in `\label{thm_benzi}`** (`CARE.tex`, line 78): line 78 writes
   "$A \in \mathbb{C}^{n \times n}$ be symmetric" ($A^\top = A$) instead of *Hermitian* ($A^* = A$,
   Benzi–Golub 1999, Theorem 2.2); refuted by `exists_counterexample_benzi_complex_isSymm`.
2. **Degenerate `a = b` interval in `\label{prop.ExistenceDecayCont}`** (`CARE.tex`, lines 90–98):
   `θ` divides by `γ (b - a)²`, requiring `a < b`; for `spectrum ℝ A ⊆ {a}` and `A.IsSymm`,
   `closedFormCARE_eq_smul_one_of_spectrum_subset_singleton` handles the scalar diagonal case.
-/

@[expose] public section
namespace Papers.arxiv_2502_08559
open Filter Finset Function MeasureTheory Matrix Set Topology
open scoped ContDiff InnerProductSpace Matrix.Norms.L2Operator Real
namespace DecayingSensitivity
/-! ### 1. Multi-Agent LQR Setting, Interaction Digraphs, and Value-Function Optimality -/
section InteractionDigraph
variable {s : ℕ} {n m : Fin s → ℕ}

/-- Extract the `(i, j)` rectangular submatrix block `M[i, j] ∈ ℝ^{n_i × m_j}` (`LQRSetting.tex`).
-/
def rectMatrixBlock (M : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (m j)) ℝ)
    (i j : Fin s) : Matrix (Fin (n i)) (Fin (m j)) ℝ :=
  M.submatrix (fun r ↦ ⟨i, r⟩) (fun c ↦ ⟨j, c⟩)
lemma rectMatrixBlock_def (M : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (m j)) ℝ)
    (i j : Fin s) : rectMatrixBlock M i j = M.submatrix (fun r ↦ ⟨i, r⟩) (fun c ↦ ⟨j, c⟩) := rfl
@[simp, grind =] theorem rectMatrixBlock_apply
    (M : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (m j)) ℝ) (i j : Fin s)
    (r : Fin (n i)) (c : Fin (m j)) : rectMatrixBlock M i j r c = M ⟨i, r⟩ ⟨j, c⟩ := rfl
@[simp, grind =] theorem rectMatrixBlock_eq_matrixBlock
    (P : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ) (i j : Fin s) :
    rectMatrixBlock P i j = matrixBlock P i j := rfl
@[simp, grind =] theorem rectMatrixBlock_transpose
    (M : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (m j)) ℝ) (i j : Fin s) :
    rectMatrixBlock Mᵀ j i = (rectMatrixBlock M i j)ᵀ := rfl
@[simp, grind =] theorem rectMatrixBlock_zero (i j : Fin s) :
    rectMatrixBlock (0 : Matrix (Σ a : Fin s, Fin (n a)) (Σ b : Fin s, Fin (m b)) ℝ) i j = 0 := rfl
@[simp, grind =] theorem rectMatrixBlock_add
    (M₁ M₂ : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (m j)) ℝ) (i j : Fin s) :
    rectMatrixBlock (M₁ + M₂) i j = rectMatrixBlock M₁ i j + rectMatrixBlock M₂ i j := rfl
@[simp, grind =] theorem rectMatrixBlock_smul (c : ℝ)
    (M : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (m j)) ℝ) (i j : Fin s) :
    rectMatrixBlock (c • M) i j = c • rectMatrixBlock M i j := rfl

/-- Whenever `n i = 0`, `rectMatrixBlock M i j = 0`. -/
theorem rectMatrixBlock_eq_zero_of_left_eq_zero
    (M : Matrix (Σ a : Fin s, Fin (n a)) (Σ b : Fin s, Fin (m b)) ℝ) {i : Fin s} (j : Fin s)
    (hi : n i = 0) : rectMatrixBlock M i j = 0 := by ext r _; exact Fin.elim0 (hi ▸ r)

/-- Whenever `m j = 0`, `rectMatrixBlock M i j = 0`. -/
theorem rectMatrixBlock_eq_zero_of_right_eq_zero
    (M : Matrix (Σ a : Fin s, Fin (n a)) (Σ b : Fin s, Fin (m b)) ℝ) (i : Fin s) {j : Fin s}
    (hj : m j = 0) : rectMatrixBlock M i j = 0 := by ext _ c; exact Fin.elim0 (hj ▸ c)

section LQRDigraphDefs
variable (A Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)
  (B : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (m j)) ℝ)
  (R : Matrix (Σ i : Fin s, Fin (m i)) (Σ j : Fin s, Fin (m j)) ℝ)

/-- Directed multi-agent LQR interaction digraph. -/
def lqrInteractionDigraph : Digraph (Fin s) where
  Adj j i := matrixBlock A i j ≠ 0 ∨ (0 < m j ∧ rectMatrixBlock B i j ≠ 0) ∨
    matrixBlock Q i j ≠ 0 ∨ (0 < m i ∧ 0 < m j ∧ matrixBlock R i j ≠ 0)
lemma lqrInteractionDigraph_def : lqrInteractionDigraph A Q B R =
    ⟨fun j i ↦ matrixBlock A i j ≠ 0 ∨ (0 < m j ∧ rectMatrixBlock B i j ≠ 0) ∨
      matrixBlock Q i j ≠ 0 ∨ (0 < m i ∧ 0 < m j ∧ matrixBlock R i j ≠ 0)⟩ := rfl
theorem lqrInteractionDigraph_adj_eq (j i : Fin s) :
    (lqrInteractionDigraph A Q B R).Adj j i ↔ matrixBlock A i j ≠ 0 ∨
      (0 < m j ∧ rectMatrixBlock B i j ≠ 0) ∨ matrixBlock Q i j ≠ 0 ∨
      (0 < m i ∧ 0 < m j ∧ matrixBlock R i j ≠ 0) := .rfl

/-- Undirected symmetrization of `lqrInteractionDigraph` (`LQRSetting.tex` line 45). -/
def lqrSymmetricDigraph : Digraph (Fin s) where
  Adj i j := (lqrInteractionDigraph A Q B R).Adj i j ∨ (lqrInteractionDigraph A Q B R).Adj j i
lemma lqrSymmetricDigraph_def : lqrSymmetricDigraph A Q B R =
    ⟨fun i j ↦ (lqrInteractionDigraph A Q B R).Adj i j ∨
      (lqrInteractionDigraph A Q B R).Adj j i⟩ := rfl
/-- `lqrSymmetricDigraph A Q B R` is always symmetric (`LQRSetting.tex` line 45). -/
theorem isSymmetric_lqrSymmetricDigraph :
    (lqrSymmetricDigraph A Q B R).IsSymmetric := fun _ _ h ↦ h.symm
end LQRDigraphDefs

section LQRDigraphIffs
variable {A Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ}
  {B : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (m j)) ℝ}
  {R : Matrix (Σ i : Fin s, Fin (m i)) (Σ j : Fin s, Fin (m j)) ℝ}

/-- Simplified edge characterization for `lqrInteractionDigraph`. -/
@[simp, grind =] theorem lqrInteractionDigraph_adj_iff {j i : Fin s} :
    (lqrInteractionDigraph A Q B R).Adj j i ↔ matrixBlock A i j ≠ 0 ∨ rectMatrixBlock B i j ≠ 0 ∨
      matrixBlock Q i j ≠ 0 ∨ matrixBlock R i j ≠ 0 := by
  rw [lqrInteractionDigraph_adj_eq]; refine ⟨?_, ?_⟩
  · rintro (hA | ⟨-, hB⟩ | hQ | ⟨-, -, hR⟩)
    · exact Or.inl hA
    · exact Or.inr (Or.inl hB)
    · exact Or.inr (Or.inr (Or.inl hQ))
    · exact Or.inr (Or.inr (Or.inr hR))
  · rintro (hA | hB | hQ | hR)
    · exact Or.inl hA
    · exact Or.inr (Or.inl ⟨Nat.pos_of_ne_zero fun h ↦ hB
        (rectMatrixBlock_eq_zero_of_right_eq_zero B i h), hB⟩)
    · exact Or.inr (Or.inr (Or.inl hQ))
    · exact Or.inr (Or.inr (Or.inr
        ⟨Nat.pos_of_ne_zero fun h ↦ hR (rectMatrixBlock_eq_zero_of_left_eq_zero R j h),
         Nat.pos_of_ne_zero fun h ↦ hR (rectMatrixBlock_eq_zero_of_right_eq_zero R i h), hR⟩))

theorem lqrSymmetricDigraph_adj_iff {i j : Fin s} :
    (lqrSymmetricDigraph A Q B R).Adj i j ↔
      (lqrInteractionDigraph A Q B R).Adj i j ∨ (lqrInteractionDigraph A Q B R).Adj j i := .rfl

/-- Whenever `1 < (lqrSymmetricDigraph A Q B R).edist i j`, all `(i, j)` blocks vanish. -/
theorem blocks_eq_zero_of_one_lt_edist_lqrSymmetricDigraph {i j : Fin s}
    (hd : (1 : ℕ∞) < (lqrSymmetricDigraph A Q B R).edist i j) :
    matrixBlock A i j = 0 ∧ rectMatrixBlock B i j = 0 ∧
      matrixBlock Q i j = 0 ∧ matrixBlock R i j = 0 := by
  have hnot : ¬ (lqrSymmetricDigraph A Q B R).Adj i j := fun h ↦
    not_le_of_gt hd (Digraph.edist_le_of_adj h)
  rw [lqrSymmetricDigraph_adj_iff, not_or, lqrInteractionDigraph_adj_iff,
    lqrInteractionDigraph_adj_iff] at hnot
  have hji := hnot.2; push Not at hji; exact hji
end LQRDigraphIffs
/-- Nontrivial witness on `Fin 2` (`LQRSetting.tex` line 45): `lqrInteractionDigraph` has a
directed arc `(1, 0)` without `(0, 1)` under unidirectional dynamics coupling. -/
theorem exists_lqrInteractionDigraph_asymmetric_fin2 :
    ∃ (A Q : Matrix (Σ i : Fin 2, Fin ((fun _ ↦ 1) i)) (Σ j : Fin 2, Fin ((fun _ ↦ 1) j)) ℝ)
      (B : Matrix (Σ i : Fin 2, Fin ((fun _ ↦ 1) i)) (Σ j : Fin 2, Fin ((fun _ ↦ 0) j)) ℝ)
      (R : Matrix (Σ i : Fin 2, Fin ((fun _ ↦ 0) i)) (Σ j : Fin 2, Fin ((fun _ ↦ 0) j)) ℝ),
      (lqrInteractionDigraph A Q B R).Adj 1 0 ∧ ¬ (lqrInteractionDigraph A Q B R).Adj 0 1 := by
  let A : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ :=
    Matrix.of fun p q ↦ if p.1 = 0 ∧ q.1 = 1 then 1 else 0
  refine ⟨A, 0, 0, 0, Or.inl fun h0 ↦ ?_, ?_⟩
  · have h1 := congrFun (congrFun h0 0) 0; simp [A] at h1
  · rw [lqrInteractionDigraph_adj_iff]; push Not
    exact ⟨by ext r c; simp [A], rectMatrixBlock_eq_zero_of_right_eq_zero 0 1 rfl, rfl,
      rectMatrixBlock_eq_zero_of_left_eq_zero 0 0 rfl⟩
end InteractionDigraph
section StabilizableDetectableAndOptimality
/-- Discrete-time stabilizability and detectability characterizations. -/
theorem discrete_stabilizable_and_detectable_iff {s : ℕ} {n m p : Fin s → ℕ}
    (A : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)
    (B : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (m j)) ℝ)
    (C : Matrix (Σ i : Fin s, Fin (p i)) (Σ j : Fin s, Fin (n j)) ℝ) :
    (Matrix.IsStabilizable A B ↔ ∃ K, (A - B * K).IsSchurStable) ∧
      (Matrix.IsDetectable A C ↔ Matrix.IsStabilizable Aᵀ Cᵀ) :=
  ⟨Matrix.isStabilizable_iff, Matrix.isDetectable_iff_isStabilizable_transpose⟩
/-- Continuous-time Hurwitz stabilizability and detectability characterizations. -/
theorem continuous_stabilizable_and_detectable_iff {s : ℕ} {n m p : Fin s → ℕ}
    (A : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)
    (B : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (m j)) ℝ)
    (C : Matrix (Σ i : Fin s, Fin (p i)) (Σ j : Fin s, Fin (n j)) ℝ) :
    (A.IsHurwitzStabilizable B ↔ ∃ K, (A - B * K).IsHurwitzStable) ∧
      (A.IsHurwitzDetectable C ↔ Aᵀ.IsHurwitzStabilizable Cᵀ) :=
  ⟨Matrix.isHurwitzStabilizable_iff, Matrix.isHurwitzDetectable_iff_isHurwitzStabilizable_transpose⟩
/-- Quadratic LQR stage cost `ℓ(x, u) = xᵀ Q x + uᵀ R u` (`LQRSetting.tex` line 28). -/
def lqrStageCost {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (x : ι → ℝ) (u : κ → ℝ) : ℝ :=
  x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u)
lemma lqrStageCost_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (x : ι → ℝ) (u : κ → ℝ) :
    lqrStageCost Q R x u = x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) := rfl
@[simp, grind =] theorem lqrStageCost_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (x : ι → ℝ) (u : κ → ℝ) :
    lqrStageCost Q R x u = x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) := rfl
theorem lqrStageCost_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) : lqrStageCost Q R 0 0 = 0 := by simp
/-- When `Q` and `R` are positive semidefinite, `lqrStageCost Q R x u ≥ 0`. -/
theorem lqrStageCost_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (x : ι → ℝ) (u : κ → ℝ) : 0 ≤ lqrStageCost Q R x u :=
  add_nonneg (by simpa [star_trivial] using hQ.dotProduct_mulVec_nonneg x)
    (by simpa [star_trivial] using hR.dotProduct_mulVec_nonneg u)

private lemma posSemidef_quad_add_le_two_mul {κ : Type*} [Fintype κ] {R : Matrix κ κ ℝ}
    (hR : R.PosSemidef) (a b : κ → ℝ) :
    (a + b) ⬝ᵥ (R *ᵥ (a + b)) ≤ 2 * (a ⬝ᵥ (R *ᵥ a)) + 2 * (b ⬝ᵥ (R *ᵥ b)) := by
  have hsymm : R.IsSymm := hR.isHermitian.isSymm
  have hsub_nn : 0 ≤ (a - b) ⬝ᵥ (R *ᵥ (a - b)) := by
    simpa [star_trivial] using hR.dotProduct_mulVec_nonneg (a - b)
  have hba : b ⬝ᵥ (R *ᵥ a) = a ⬝ᵥ (R *ᵥ b) := by
    rw [dotProduct_mulVec, ← hsymm.eq, vecMul_transpose, dotProduct_comm, hsymm.eq]
  have h1 : (a + b) ⬝ᵥ (R *ᵥ (a + b)) = a ⬝ᵥ (R *ᵥ a) + 2 * (a ⬝ᵥ (R *ᵥ b)) + b ⬝ᵥ (R *ᵥ b) := by
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hba]; ring
  have h2 : (a - b) ⬝ᵥ (R *ᵥ (a - b)) = a ⬝ᵥ (R *ᵥ a) - 2 * (a ⬝ᵥ (R *ᵥ b)) + b ⬝ᵥ (R *ᵥ b) := by
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hba]; ring
  linarith
private lemma lqr_continuous_lower_bound {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A Q P : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hcare : Matrix.IsContinuousARE A B R Q P)
    {v₀ : ι → ℝ} {x : ℝ → ι → ℝ} {u : ℝ → κ → ℝ} (hx_init : x 0 = v₀)
    (hx_d : ∀ t ≥ 0, HasDerivWithinAt x (A *ᵥ x t + B *ᵥ u t) (Set.Ici 0) t)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Ici 0)))
    (hx_to0 : Tendsto x atTop (𝓝 0))
    (hint_u : IntegrableOn (fun t ↦ lqrStageCost Q R (x t) (u t)) (Set.Ici 0)) :
    v₀ ⬝ᵥ (P *ᵥ v₀) ≤ ∫ t in Set.Ici (0 : ℝ), lqrStageCost Q R (x t) (u t) := by
  obtain ⟨hPsymm, hres0⟩ := Matrix.isContinuousARE_iff.mp hcare
  set K := Matrix.careGain B R P
  have hx_contOn : ContinuousOn x (Set.Ici 0) := fun t ht ↦ (hx_d t ht).continuousWithinAt
  have hint_u_lim := intervalIntegral_tendsto_integral_Ioi 0
    (hint_u.congr_set_ae Ioi_ae_eq_Ici) tendsto_id
  have hc_P : Continuous fun w : ι → ℝ ↦ w ⬝ᵥ (P *ᵥ w) := by fun_prop
  have hq : Tendsto (fun T : ℝ ↦ x T ⬝ᵥ (P *ᵥ x T)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mulVec_zero, dotProduct_zero] using (hc_P.tendsto 0).comp hx_to0
  have hquad_u_lim : Tendsto (fun T : ℝ ↦ v₀ ⬝ᵥ (P *ᵥ v₀) - x T ⬝ᵥ (P *ᵥ x T))
      atTop (𝓝 (v₀ ⬝ᵥ (P *ᵥ v₀))) := by simpa using tendsto_const_nhds.sub hq
  rw [integral_Ici_eq_integral_Ioi]
  refine le_of_tendsto_of_tendsto hquad_u_lim hint_u_lim ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have hsub_icc : Set.Icc (0 : ℝ) T ⊆ Set.Ici 0 := fun _ ht ↦ ht.1
  have hint_st_icc := hint_u.mono_set hsub_icc
  have hint_st_int := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hint_st_icc
  have hc_Kx : Continuous fun v : ι → ℝ ↦ (K *ᵥ v) ⬝ᵥ (R *ᵥ (K *ᵥ v)) := by fun_prop
  have hint_Kx_icc : IntegrableOn (fun t ↦ (K *ᵥ x t) ⬝ᵥ (R *ᵥ (K *ᵥ x t))) (Set.Icc 0 T) :=
    (hc_Kx.comp_continuousOn (hx_contOn.mono hsub_icc)).integrableOn_Icc
  have hres_icc : IntegrableOn (fun t ↦ (u t + K *ᵥ x t) ⬝ᵥ (R *ᵥ (u t + K *ᵥ x t)))
      (Set.Icc 0 T) := by
    have hc_res : Continuous fun p : (κ → ℝ) × (ι → ℝ) ↦
        (p.1 + K *ᵥ p.2) ⬝ᵥ (R *ᵥ (p.1 + K *ᵥ p.2)) := by fun_prop
    have hmeas := hc_res.comp_aestronglyMeasurable ((hu_meas.mono_set hsub_icc).prodMk
      ((hx_contOn.mono hsub_icc).aestronglyMeasurable measurableSet_Icc))
    refine ((hint_st_icc.const_mul 2).add (hint_Kx_icc.const_mul 2)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
    rw [Real.norm_of_nonneg
      (by simpa [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg (u t + K *ᵥ x t))]
    have hpara := posSemidef_quad_add_le_two_mul hR.posSemidef (u t) (K *ᵥ x t)
    have hQ_nn : 0 ≤ x t ⬝ᵥ (Q *ᵥ x t) := by
      simpa [star_trivial] using hQ.dotProduct_mulVec_nonneg (x t)
    dsimp only [Pi.add_apply, lqrStageCost_def]; linarith
  have hint_res_int := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hres_icc
  have hq_contOn : ContinuousOn (fun τ ↦ x τ ⬝ᵥ (P *ᵥ x τ)) (Set.uIcc 0 T) := by
    rw [Set.uIcc_of_le hT]; exact hc_P.comp_continuousOn (hx_contOn.mono hsub_icc)
  have hderiv_ioo : ∀ t ∈ Set.Ioo (min 0 T) (max 0 T),
      HasDerivWithinAt (fun τ ↦ x τ ⬝ᵥ (P *ᵥ x τ))
        ((u t + K *ᵥ x t) ⬝ᵥ (R *ᵥ (u t + K *ᵥ x t)) - lqrStageCost Q R (x t) (u t))
        (Set.Ioi t) t := by
    rw [min_eq_left hT, max_eq_right hT]; intro t ht
    have hd := Matrix.hasDerivAt_quadForm_of_hasDerivAt_trajectory A B Q hPsymm hR
      ((hx_d t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1))
    rw [hres0, zero_mulVec, dotProduct_zero, zero_sub] at hd
    exact (hd.congr_deriv (by rw [lqrStageCost_def]; dsimp only [K]; ring)).hasDerivWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hq_contOn hderiv_ioo
    (hint_res_int.sub hint_st_int)
  rw [intervalIntegral.integral_sub hint_res_int hint_st_int, hx_init] at hftc
  have hres_nn : 0 ≤ ∫ t in (0 : ℝ)..T, (u t + K *ᵥ x t) ⬝ᵥ (R *ᵥ (u t + K *ᵥ x t)) :=
    intervalIntegral.integral_nonneg hT fun t _ ↦ by
      simpa [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg (u t + K *ᵥ x t)
  dsimp only [id_eq]; linarith

section DecidableIndex
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Closed-loop discrete-time optimal feedback control `u*(k) = -K (A - B K)^k v₀`. -/
noncomputable def lqrDiscreteOptimalControl
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (R : Matrix κ κ ℝ) (P : Matrix ι ι ℝ)
    (v₀ : ι → ℝ) (k : ℕ) : κ → ℝ :=
  -(Matrix.lqrGain A B R P *ᵥ (((A - B * Matrix.lqrGain A B R P) ^ k) *ᵥ v₀))
lemma lqrDiscreteOptimalControl_def
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (R : Matrix κ κ ℝ) (P : Matrix ι ι ℝ)
    (v₀ : ι → ℝ) (k : ℕ) : lqrDiscreteOptimalControl A B R P v₀ k =
      -(Matrix.lqrGain A B R P *ᵥ (((A - B * Matrix.lqrGain A B R P) ^ k) *ᵥ v₀)) := rfl
@[simp, grind =] theorem lqrDiscreteOptimalControl_zero
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (R : Matrix κ κ ℝ) (P : Matrix ι ι ℝ) (v₀ : ι → ℝ) :
    lqrDiscreteOptimalControl A B R P v₀ 0 = -(Matrix.lqrGain A B R P *ᵥ v₀) := by
  simp [lqrDiscreteOptimalControl_def]

/-- Closed-loop continuous-time optimal state trajectory `x*(t) = exp(t (A - B K)) v₀`. -/
noncomputable def lqrContinuousOptimalTrajectory
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (R : Matrix κ κ ℝ) (P : Matrix ι ι ℝ)
    (v₀ : ι → ℝ) (t : ℝ) : ι → ℝ := NormedSpace.exp (t • Matrix.careClosedLoop A B R P) *ᵥ v₀
lemma lqrContinuousOptimalTrajectory_def
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (R : Matrix κ κ ℝ) (P : Matrix ι ι ℝ)
    (v₀ : ι → ℝ) (t : ℝ) : lqrContinuousOptimalTrajectory A B R P v₀ t =
      NormedSpace.exp (t • Matrix.careClosedLoop A B R P) *ᵥ v₀ := rfl
@[simp, grind =] theorem lqrContinuousOptimalTrajectory_zero
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (R : Matrix κ κ ℝ) (P : Matrix ι ι ℝ) (v₀ : ι → ℝ) :
    lqrContinuousOptimalTrajectory A B R P v₀ 0 = v₀ := by
  simp [lqrContinuousOptimalTrajectory_def]

/-- Closed-loop continuous-time optimal feedback control `u*(t) = -K x*(t)`. -/
noncomputable def lqrContinuousOptimalControl
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (R : Matrix κ κ ℝ) (P : Matrix ι ι ℝ)
    (v₀ : ι → ℝ) (t : ℝ) : κ → ℝ :=
  -(Matrix.careGain B R P *ᵥ lqrContinuousOptimalTrajectory A B R P v₀ t)
lemma lqrContinuousOptimalControl_def
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (R : Matrix κ κ ℝ) (P : Matrix ι ι ℝ)
    (v₀ : ι → ℝ) (t : ℝ) : lqrContinuousOptimalControl A B R P v₀ t =
      -(Matrix.careGain B R P *ᵥ lqrContinuousOptimalTrajectory A B R P v₀ t) := rfl
@[simp, grind =] theorem lqrContinuousOptimalControl_zero
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (R : Matrix κ κ ℝ) (P : Matrix ι ι ℝ) (v₀ : ι → ℝ) :
    lqrContinuousOptimalControl A B R P v₀ 0 = -(Matrix.careGain B R P *ᵥ v₀) := by
  simp [lqrContinuousOptimalControl_def]

private lemma dotProduct_mulVec_le_opNorm_sq (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    |v ⬝ᵥ (M *ᵥ v)| ≤ ‖M‖ * ‖WithLp.toLp 2 v‖ ^ 2 := by
  let vp : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  let w : EuclideanSpace ℝ ι := WithLp.toLp 2 (M *ᵥ v)
  have hinner : v ⬝ᵥ (M *ᵥ v) = inner ℝ w vp := by simp [PiLp.inner_apply, dotProduct, vp, w]
  calc |v ⬝ᵥ (M *ᵥ v)| = |inner ℝ w vp| := by rw [hinner]
    _ ≤ ‖w‖ * ‖vp‖ := abs_real_inner_le_norm w vp
    _ ≤ (‖M‖ * ‖vp‖) * ‖vp‖ := mul_le_mul_of_nonneg_right (M.l2_opNorm_mulVec vp) (norm_nonneg vp)
    _ = ‖M‖ * ‖vp‖ ^ 2 := by ring

/-- **Matrix-level infinite-horizon continuous-time LQR optimality**.
-/
theorem lqr_continuous_optimal_value_matrix {A Q P : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {R : Matrix κ κ ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : Matrix.IsStabilizingCARE A B R Q P)
    (v₀ : ι → ℝ) :
    let xStar := lqrContinuousOptimalTrajectory A B R P v₀
    let uStar := lqrContinuousOptimalControl A B R P v₀
    xStar 0 = v₀ ∧ (∀ t : ℝ, HasDerivAt xStar (A *ᵥ xStar t + B *ᵥ uStar t) t) ∧
    (∃ C_u : ℝ, 0 ≤ C_u ∧ ∀ t ≥ 0, ‖WithLp.toLp 2 (uStar t)‖ ≤ C_u ∧ ‖uStar t‖ ≤ C_u) ∧
    Tendsto xStar atTop (𝓝 0) ∧ Tendsto uStar atTop (𝓝 0) ∧
    IntegrableOn (fun t ↦ lqrStageCost Q R (xStar t) (uStar t)) (Set.Ici 0) ∧
    (∫ t in Set.Ici (0 : ℝ), lqrStageCost Q R (xStar t) (uStar t)) = v₀ ⬝ᵥ (P *ᵥ v₀) ∧
    (∀ (x : ℝ → ι → ℝ) (u : ℝ → κ → ℝ),
      x 0 = v₀ → (∀ t ≥ 0, HasDerivWithinAt x (A *ᵥ x t + B *ᵥ u t) (Set.Ici 0) t) →
      AEStronglyMeasurable u (volume.restrict (Set.Ici 0)) → Tendsto x atTop (𝓝 0) →
      IntegrableOn (fun t ↦ lqrStageCost Q R (x t) (u t)) (Set.Ici 0) →
      v₀ ⬝ᵥ (P *ᵥ v₀) ≤ ∫ t in Set.Ici (0 : ℝ), lqrStageCost Q R (x t) (u t)) := by
  intro xStar uStar
  obtain ⟨hcare, hHurw⟩ := Matrix.isStabilizingCARE_iff.mp hP
  set Acl := Matrix.careClosedLoop A B R P; set K := Matrix.careGain B R P
  have hx0 : xStar 0 = v₀ := lqrContinuousOptimalTrajectory_zero A B R P v₀
  have hx_deriv : ∀ t : ℝ, HasDerivAt xStar (A *ᵥ xStar t + B *ᵥ uStar t) t := fun t ↦ by
    let L : Matrix ι ι ℝ →L[ℝ] (ι → ℝ) :=
      { toFun := fun M ↦ M *ᵥ v₀, map_add' := fun M N ↦ Matrix.add_mulVec M N v₀
        map_smul' := fun c M ↦ Matrix.smul_mulVec c M v₀
        cont := continuous_id.matrix_mulVec continuous_const }
    have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • Acl))
        (Acl * NormedSpace.exp (t • Acl)) t := by
      let : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
      exact hasDerivAt_exp_smul_const' Acl t
    refine (L.hasFDerivAt.comp_hasDerivAt t hexp).congr_deriv ?_
    change (Acl * NormedSpace.exp (t • Acl)) *ᵥ v₀ = A *ᵥ xStar t + B *ᵥ uStar t
    have hcl_def : Acl = A - B * K := Matrix.careClosedLoop_def A B R P
    rw [← Matrix.mulVec_mulVec]; change Acl *ᵥ xStar t = A *ᵥ xStar t + B *ᵥ (-(K *ᵥ xStar t))
    rw [hcl_def, Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.mulVec_mulVec, sub_eq_add_neg]
  have hx_cont : Continuous xStar :=
    continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t).continuousAt
  have hc_K : Continuous fun v : ι → ℝ ↦ -(K *ᵥ v) := by fun_prop
  obtain ⟨C_e, α, hCe, hα, hexp_bd⟩ := hHurw.exists_l2_opNorm_exp_smul_le
  have hx_norm_le : ∀ t ≥ 0,
      ‖WithLp.toLp 2 (xStar t)‖ ≤ C_e * Real.exp (-α * t) * ‖WithLp.toLp 2 v₀‖ := fun t ht ↦
    ((NormedSpace.exp (t • Acl)).l2_opNorm_mulVec (WithLp.toLp 2 v₀)).trans
      (mul_le_mul_of_nonneg_right (hexp_bd t ht) (norm_nonneg _))
  have hu_bdd : ∃ C_u : ℝ, 0 ≤ C_u ∧
      ∀ t ≥ 0, ‖WithLp.toLp 2 (uStar t)‖ ≤ C_u ∧ ‖uStar t‖ ≤ C_u := by
    let C_u := ‖K‖ * C_e * ‖WithLp.toLp 2 v₀‖
    refine ⟨C_u, by positivity, fun t ht ↦ ?_⟩
    have hexp1 : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hlp : ‖WithLp.toLp 2 (uStar t)‖ ≤ C_u := by
      have hneg : WithLp.toLp 2 (uStar t) = -WithLp.toLp 2 (K *ᵥ xStar t) := rfl
      rw [hneg, norm_neg]
      calc ‖WithLp.toLp 2 (K *ᵥ xStar t)‖
          ≤ ‖K‖ * ‖WithLp.toLp 2 (xStar t)‖ := K.l2_opNorm_mulVec (WithLp.toLp 2 (xStar t))
        _ ≤ ‖K‖ * (C_e * Real.exp (-α * t) * ‖WithLp.toLp 2 v₀‖) :=
          mul_le_mul_of_nonneg_left (hx_norm_le t ht) (norm_nonneg K)
        _ ≤ ‖K‖ * (C_e * 1 * ‖WithLp.toLp 2 v₀‖) := by gcongr
        _ = C_u := by dsimp [C_u]; ring
    have hsup : ‖uStar t‖ ≤ ‖WithLp.toLp 2 (uStar t)‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg (WithLp.toLp 2 (uStar t)))).mpr
        fun j ↦ PiLp.norm_apply_le (WithLp.toLp 2 (uStar t)) j
    exact ⟨hlp, hsup.trans hlp⟩
  have hx_lim : Tendsto xStar atTop (𝓝 0) := by
    have hc_mv : Continuous fun M : Matrix ι ι ℝ ↦ M *ᵥ v₀ := by fun_prop
    have hlim : Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • Acl) *ᵥ v₀) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mulVec] using
        (hc_mv.tendsto 0).comp hHurw.tendsto_exp_smul_atTop_zero
    exact hlim.congr fun t ↦ (lqrContinuousOptimalTrajectory_def A B R P v₀ t).symm
  have hu_lim : Tendsto uStar atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ ↦ -(K *ᵥ xStar t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mulVec_zero, neg_zero] using (hc_K.tendsto 0).comp hx_lim
    exact hlim.congr fun t ↦ (lqrContinuousOptimalControl_def A B R P v₀ t).symm
  have hkp : Continuous uStar := hc_K.comp hx_cont
  have hint_star : IntegrableOn (fun t ↦ lqrStageCost Q R (xStar t) (uStar t)) (Set.Ici 0) := by
    let C_st := (‖Q‖ + ‖R‖ * ‖K‖ ^ 2) * (C_e * ‖WithLp.toLp 2 v₀‖) ^ 2
    have hdom_ioi : IntegrableOn (fun t : ℝ ↦ C_st * Real.exp (-(2 * α) * t)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (a := -(2 * α)) (by linarith) 0).const_mul C_st
    have hst_cont : Continuous fun t ↦ lqrStageCost Q R (xStar t) (uStar t) := by
      simp only [lqrStageCost_def]; fun_prop
    refine (hdom_ioi.congr_set_ae Ioi_ae_eq_Ici.symm).mono' hst_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_of_nonneg (lqrStageCost_nonneg hQ hR.posSemidef (xStar t) (uStar t)),
      lqrStageCost_def]
    have h1 : xStar t ⬝ᵥ (Q *ᵥ xStar t) ≤ ‖Q‖ * ‖WithLp.toLp 2 (xStar t)‖ ^ 2 :=
      (le_abs_self _).trans (dotProduct_mulVec_le_opNorm_sq Q (xStar t))
    have hu_lp : ‖WithLp.toLp 2 (uStar t)‖ ≤ ‖K‖ * ‖WithLp.toLp 2 (xStar t)‖ := by
      have hneg : WithLp.toLp 2 (uStar t) = -WithLp.toLp 2 (K *ᵥ xStar t) := rfl
      rw [hneg, norm_neg]; exact K.l2_opNorm_mulVec (WithLp.toLp 2 (xStar t))
    have h2 : uStar t ⬝ᵥ (R *ᵥ uStar t) ≤ ‖R‖ * ‖K‖ ^ 2 * ‖WithLp.toLp 2 (xStar t)‖ ^ 2 :=
      ((le_abs_self _).trans (dotProduct_mulVec_le_opNorm_sq R (uStar t))).trans <|
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu_lp 2)
          (norm_nonneg R)).trans_eq (by ring)
    have hx_sq : ‖WithLp.toLp 2 (xStar t)‖ ^ 2 ≤
        (C_e * ‖WithLp.toLp 2 v₀‖) ^ 2 * Real.exp (-(2 * α) * t) := by
      have hexp2 : Real.exp (-α * t) ^ 2 = Real.exp (-(2 * α) * t) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      exact (pow_le_pow_left₀ (norm_nonneg _) (hx_norm_le t ht) 2).trans_eq
        (by rw [← hexp2]; ring)
    calc xStar t ⬝ᵥ (Q *ᵥ xStar t) + uStar t ⬝ᵥ (R *ᵥ uStar t)
        ≤ (‖Q‖ + ‖R‖ * ‖K‖ ^ 2) * ‖WithLp.toLp 2 (xStar t)‖ ^ 2 := by linarith
      _ ≤ (‖Q‖ + ‖R‖ * ‖K‖ ^ 2) * ((C_e * ‖WithLp.toLp 2 v₀‖) ^ 2 * Real.exp (-(2 * α) * t)) :=
        mul_le_mul_of_nonneg_left hx_sq (by positivity)
      _ = C_st * Real.exp (-(2 * α) * t) := by dsimp [C_st]; ring
  have hval_star : (∫ t in Set.Ici (0 : ℝ), lqrStageCost Q R (xStar t) (uStar t)) =
      v₀ ⬝ᵥ (P *ᵥ v₀) := by
    have hint_lim := intervalIntegral_tendsto_integral_Ioi 0
      (hint_star.congr_set_ae Ioi_ae_eq_Ici) tendsto_id
    have hftc : ∀ T : ℝ, (∫ t in (0 : ℝ)..T, lqrStageCost Q R (xStar t) (uStar t)) =
        v₀ ⬝ᵥ (P *ᵥ v₀) - xStar T ⬝ᵥ (P *ᵥ xStar T) := fun T ↦ by
      have hst_cont : Continuous fun t ↦ xStar t ⬝ᵥ (Q *ᵥ xStar t) + uStar t ⬝ᵥ (R *ᵥ uStar t) :=
        by fun_prop
      have hres_zero : ∀ t : ℝ, (uStar t + Matrix.careGain B R P *ᵥ xStar t) ⬝ᵥ
          (R *ᵥ (uStar t + Matrix.careGain B R P *ᵥ xStar t)) = 0 := fun t ↦ by
        have hsum0 : uStar t + Matrix.careGain B R P *ᵥ xStar t = 0 := by
          dsimp only [uStar, xStar]; rw [lqrContinuousOptimalControl_def]; exact neg_add_cancel _
        rw [hsum0, zero_dotProduct]
      have h := Matrix.integral_stageCost_eq_of_isContinuousARE hcare hR (fun t _ ↦ hx_deriv t)
        (hst_cont.intervalIntegrable 0 T)
        ((continuous_const.congr fun t ↦ (hres_zero t).symm).intervalIntegrable 0 T)
      have h0 : (∫ t in (0 : ℝ)..T, (uStar t + Matrix.careGain B R P *ᵥ xStar t) ⬝ᵥ
          (R *ᵥ (uStar t + Matrix.careGain B R P *ᵥ xStar t))) = 0 := by
        simp_rw [hres_zero]; exact intervalIntegral.integral_zero
      rwa [hx0, h0, add_zero] at h
    have hc_P : Continuous fun w : ι → ℝ ↦ w ⬝ᵥ (P *ᵥ w) := by fun_prop
    have hq : Tendsto (fun T : ℝ ↦ xStar T ⬝ᵥ (P *ᵥ xStar T)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mulVec_zero, dotProduct_zero] using
        (hc_P.tendsto 0).comp hx_lim
    have hquad_lim : Tendsto (fun T : ℝ ↦ v₀ ⬝ᵥ (P *ᵥ v₀) - xStar T ⬝ᵥ (P *ᵥ xStar T))
        atTop (𝓝 (v₀ ⬝ᵥ (P *ᵥ v₀))) := by simpa using tendsto_const_nhds.sub hq
    rw [integral_Ici_eq_integral_Ioi]
    exact tendsto_nhds_unique (hint_lim.congr fun _ ↦ rfl) (hquad_lim.congr fun T ↦ (hftc T).symm)
  exact ⟨hx0, hx_deriv, hu_bdd, hx_lim, hu_lim, hint_star, hval_star,
    fun x u h0 hd hm hto hi ↦ lqr_continuous_lower_bound hQ hR hcare h0 hd hm hto hi⟩

end DecidableIndex

/-- **Infinite-horizon discrete-time LQR quadratic value-function optimality
(`\label{eq:LQR_discrete}`, `LQRSetting.tex` lines 19–36)**. -/
theorem lqr_discrete_optimal_value {s : ℕ} {n m : Fin s → ℕ}
    {A Q P : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ}
    {B : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (m j)) ℝ}
    {R : Matrix (Σ i : Fin s, Fin (m i)) (Σ j : Fin s, Fin (m j)) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : Matrix.IsStabilizingDARE A B Q R P)
    (x₀ : AgentState n) :
    let v₀ : (Σ i : Fin s, Fin (n i)) → ℝ := (agentStateSigmaEquiv x₀).ofLp
    let uStar := lqrDiscreteOptimalControl A B R P v₀
    let admCosts : Set ℝ := {J : ℝ | ∃ u : ℕ → (Σ j : Fin s, Fin (m j)) → ℝ,
      (∃ C_u : ℝ, ∀ k : ℕ, ‖WithLp.toLp 2 (u k)‖ ≤ C_u) ∧
      Tendsto (Matrix.controlTrajectory A B v₀ u) atTop (𝓝 0) ∧
      Summable (fun k : ℕ ↦ lqrStageCost Q R (Matrix.controlTrajectory A B v₀ u k) (u k)) ∧
      J = ∑' k : ℕ, lqrStageCost Q R (Matrix.controlTrajectory A B v₀ u k) (u k)}
    (∃ C_u : ℝ, 0 ≤ C_u ∧ ∀ k : ℕ, ‖WithLp.toLp 2 (uStar k)‖ ≤ C_u ∧ ‖uStar k‖ ≤ C_u) ∧
    Tendsto (Matrix.controlTrajectory A B v₀ uStar) atTop (𝓝 0) ∧
    Summable (fun k : ℕ ↦ lqrStageCost Q R (Matrix.controlTrajectory A B v₀ uStar k) (uStar k)) ∧
    (∑' k : ℕ, lqrStageCost Q R (Matrix.controlTrajectory A B v₀ uStar k) (uStar k)) =
      quadValue P x₀ ∧ IsLeast admCosts (quadValue P x₀) ∧ sInf admCosts = quadValue P x₀ := by
  intro v₀ uStar admCosts; let K := Matrix.lqrGain A B R P; let Acl := A - B * K
  have hstab : Acl.IsSchurStable := (Matrix.isStabilizingDARE_iff.mp hP).2.2
  have hu_eq : uStar = fun k ↦ -(K *ᵥ ((Acl ^ k) *ᵥ v₀)) :=
    funext (lqrDiscreteOptimalControl_def A B R P v₀)
  have htraj : ∀ k : ℕ, Matrix.controlTrajectory A B v₀ uStar k = (Acl ^ k) *ᵥ v₀ := fun k ↦ by
    rw [hu_eq]; exact Matrix.controlTrajectory_closedLoop_feedback A B K v₀ k
  have hx_lim : Tendsto (Matrix.controlTrajectory A B v₀ uStar) atTop (𝓝 0) := by
    have hc : Continuous fun M : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ ↦
        M *ᵥ v₀ := by fun_prop
    exact (by simpa only [Function.comp_def, zero_mulVec] using
      (hc.tendsto 0).comp (Matrix.isSchurStable_iff.mp hstab) :
      Tendsto (fun k : ℕ ↦ (Acl ^ k) *ᵥ v₀) atTop (𝓝 0)).congr fun k ↦ (htraj k).symm
  have hu_lim : Tendsto uStar atTop (𝓝 0) := by
    have hc : Continuous fun v : (Σ i : Fin s, Fin (n i)) → ℝ ↦ -(K *ᵥ v) := by fun_prop
    have hlim : Tendsto (fun k : ℕ ↦ -(K *ᵥ Matrix.controlTrajectory A B v₀ uStar k))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, mulVec_zero, neg_zero] using (hc.tendsto 0).comp hx_lim
    exact hlim.congr fun k ↦ by
      rw [htraj k]; exact (lqrDiscreteOptimalControl_def A B R P v₀ k).symm
  have hu_lp_lim : Tendsto (fun k : ℕ ↦ WithLp.toLp 2 (uStar k)) atTop (𝓝 0) := by
    have hcont : Continuous fun w : (Σ j : Fin s, Fin (m j)) → ℝ ↦
        (WithLp.toLp 2 w : EuclideanSpace ℝ (Σ j : Fin s, Fin (m j))) :=
      (EuclideanSpace.equiv _ ℝ).symm.continuous
    simpa only [Function.comp_def, WithLp.toLp_zero] using (hcont.tendsto 0).comp hu_lim
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := (Metric.isBounded_range_of_tendsto _ hu_lp_lim).exists_pos_norm_le
  obtain ⟨C₂, _, hC₂⟩ := (Metric.isBounded_range_of_tendsto _ hu_lim).exists_pos_norm_le
  have hsum : Summable (fun k ↦
      lqrStageCost Q R (Matrix.controlTrajectory A B v₀ uStar k) (uStar k)) := by
    simpa only [lqrStageCost_apply, htraj, uStar, lqrDiscreteOptimalControl_def, K, Acl] using
      Matrix.summable_stageCost_of_isStabilizingDARE hQ hR hP v₀
  have htsum : (∑' k, lqrStageCost Q R (Matrix.controlTrajectory A B v₀ uStar k) (uStar k)) =
      quadValue P x₀ := by
    rw [quadValue_def]
    simpa only [lqrStageCost_apply, htraj, uStar, lqrDiscreteOptimalControl_def, K, Acl, v₀] using
      Matrix.tsum_stageCost_of_isStabilizingDARE hQ hR hP v₀
  have hleast : IsLeast admCosts (quadValue P x₀) := by
    refine ⟨⟨uStar, ⟨max C₁ C₂, fun k ↦ (hC₁ _ ⟨k, rfl⟩).trans (le_max_left _ _)⟩, hx_lim, hsum,
      htsum.symm⟩, ?_⟩
    rintro J ⟨u, -, hlim_u, hsum_u, rfl⟩
    rw [quadValue_def]; exact Matrix.le_tsum_stageCost_of_isStabilizingDARE hR hP hlim_u hsum_u
  exact ⟨⟨max C₁ C₂, hC₁_pos.le.trans (le_max_left _ _), fun k ↦
      ⟨(hC₁ _ ⟨k, rfl⟩).trans (le_max_left _ _), (hC₂ _ ⟨k, rfl⟩).trans (le_max_right _ _)⟩⟩,
    hx_lim, hsum, htsum, hleast, hleast.csInf_eq⟩

/-- **Multi-agent infinite-horizon continuous-time LQR value-function optimality
(`\label{eq:LQR_continuous}`, `LQRSetting.tex` lines 24–36)**. -/
theorem lqr_continuous_optimal_value {s : ℕ} {n m : Fin s → ℕ}
    {A Q P : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ}
    {B : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (m j)) ℝ}
    {R : Matrix (Σ i : Fin s, Fin (m i)) (Σ j : Fin s, Fin (m j)) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : Matrix.IsStabilizingCARE A B R Q P)
    (x₀ : AgentState n) :
    let v₀ : (Σ i : Fin s, Fin (n i)) → ℝ := (agentStateSigmaEquiv x₀).ofLp
    let xStar := lqrContinuousOptimalTrajectory A B R P v₀
    let uStar := lqrContinuousOptimalControl A B R P v₀
    let admCosts : Set ℝ := {J : ℝ | ∃ (x : ℝ → (Σ i : Fin s, Fin (n i)) → ℝ)
      (u : ℝ → (Σ j : Fin s, Fin (m j)) → ℝ), x 0 = v₀ ∧
      (∀ t ≥ 0, HasDerivWithinAt x (A *ᵥ x t + B *ᵥ u t) (Set.Ici 0) t) ∧
      AEStronglyMeasurable u (volume.restrict (Set.Ici 0)) ∧
      (∃ C_u : ℝ, ∀ t ≥ 0, ‖WithLp.toLp 2 (u t)‖ ≤ C_u) ∧ Tendsto x atTop (𝓝 0) ∧
      IntegrableOn (fun t ↦ lqrStageCost Q R (x t) (u t)) (Set.Ici 0) ∧
      J = ∫ t in Set.Ici (0 : ℝ), lqrStageCost Q R (x t) (u t)}
    xStar 0 = v₀ ∧ (∀ t : ℝ, HasDerivAt xStar (A *ᵥ xStar t + B *ᵥ uStar t) t) ∧
    (∃ C_u : ℝ, 0 ≤ C_u ∧ ∀ t ≥ 0, ‖WithLp.toLp 2 (uStar t)‖ ≤ C_u ∧ ‖uStar t‖ ≤ C_u) ∧
    Tendsto xStar atTop (𝓝 0) ∧
    IntegrableOn (fun t ↦ lqrStageCost Q R (xStar t) (uStar t)) (Set.Ici 0) ∧
    (∫ t in Set.Ici (0 : ℝ), lqrStageCost Q R (xStar t) (uStar t)) = quadValue P x₀ ∧
    IsLeast admCosts (quadValue P x₀) ∧ sInf admCosts = quadValue P x₀ := by
  intro v₀ xStar uStar admCosts
  obtain ⟨hx0, hx_d, ⟨C_u, hCu0, hCu⟩, hx_lim, -, hint_star, hval_star, hlow⟩ :=
    lqr_continuous_optimal_value_matrix hQ hR hP v₀
  have hval_quad := hval_star.trans (quadValue_def P x₀).symm
  have hc_K : Continuous fun v : (Σ i : Fin s, Fin (n i)) → ℝ ↦ -(Matrix.careGain B R P *ᵥ v) :=
    by fun_prop
  have hu_cont := hc_K.comp (continuous_iff_continuousAt.mpr fun t ↦ (hx_d t).continuousAt)
  have hleast : IsLeast admCosts (quadValue P x₀) := by
    refine ⟨⟨xStar, uStar, hx0, fun t _ ↦ (hx_d t).hasDerivWithinAt, hu_cont.aestronglyMeasurable,
      ⟨C_u, fun t ht ↦ (hCu t ht).1⟩, hx_lim, hint_star, hval_quad.symm⟩, ?_⟩
    rintro J ⟨x, u, hinit, hd, hmeas, -, hto0, hint, rfl⟩
    rw [quadValue_def]; exact hlow x u hinit hd hmeas hto0 hint
  exact ⟨hx0, hx_d, ⟨C_u, hCu0, hCu⟩, hx_lim, hint_star, hval_quad, hleast, hleast.csInf_eq⟩
end StabilizableDetectableAndOptimality

/-! ### 2. Continuous-Time Algebraic Riccati Decay and `HasDecayingSensitivity` Bridge -/

section ContinuousAREDecay
/-- **Existence and uniqueness of the stabilizing PSD CARE solution**. -/
theorem care_existsUnique_isStabilizingCARE {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A Q : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hStab : A.IsHurwitzStabilizable B)
    (hDet : A.IsHurwitzDetectable (cfc Real.sqrt Q)) :
    (∃! P : Matrix ι ι ℝ, Matrix.IsStabilizingCARE A B R Q P) ∧
      (∀ P : Matrix ι ι ℝ, Matrix.IsStabilizingCARE A B R Q P → P.PosSemidef) ∧
      (∃! P : Matrix ι ι ℝ, P.PosSemidef ∧ Matrix.IsStabilizingCARE A B R Q P) := by
  obtain ⟨P₀, hP₀, huniq⟩ := Matrix.existsUnique_isStabilizingCARE hQ hR hStab hDet
  have hpsd : ∀ P : Matrix ι ι ℝ, Matrix.IsStabilizingCARE A B R Q P → P.PosSemidef := fun P hP ↦ by
    have hPsymm := (Matrix.isContinuousARE_iff.mp (Matrix.isStabilizingCARE_iff.mp hP).1).1
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hPsymm)
      fun v₀ ↦ ?_
    rw [star_trivial, ← (lqr_continuous_optimal_value_matrix hQ hR hP v₀).2.2.2.2.2.2.1]
    exact setIntegral_nonneg measurableSet_Ici fun _ _ ↦ lqrStageCost_nonneg hQ hR.posSemidef _ _
  exact ⟨⟨P₀, hP₀, huniq⟩, hpsd, ⟨P₀, ⟨hpsd P₀ hP₀, hP₀⟩, fun P hP ↦ huniq P hP.2⟩⟩

/-- **Closed-form scalar-cost CARE solution and uniqueness**. -/
theorem care_closedForm_unique {s : ℕ} {A : Matrix (Fin s) (Fin s) ℝ} {c γ : ℝ}
    (hA : A.IsSymm) (hc : 0 < c) (hγ : 0 < γ) :
    (Matrix.closedFormCARE A c γ).PosDef ∧
      Matrix.IsStabilizingCARE A (1 : Matrix (Fin s) (Fin s) ℝ) (γ • 1) (c • 1)
        (Matrix.closedFormCARE A c γ) ∧
      ∃! P : Matrix (Fin s) (Fin s) ℝ, P.PosSemidef ∧
        Matrix.IsContinuousARE A (1 : Matrix (Fin s) (Fin s) ℝ) (γ • 1) (c • 1) P :=
  ⟨Matrix.posDef_closedFormCARE hA hc hγ, Matrix.isStabilizingCARE_closedFormCARE hA hc hγ,
    ⟨Matrix.closedFormCARE A c γ, ⟨(Matrix.posDef_closedFormCARE hA hc hγ).posSemidef,
      Matrix.isContinuousARE_closedFormCARE hA hc hγ⟩,
      fun _ hP ↦ Matrix.eq_closedFormCARE_of_posSemidef_isContinuousARE hA hc hγ hP.1 hP.2⟩⟩

/-- **`0`-banded (diagonal) complex companion to `\label{thm_benzi}`**. -/
theorem cfc_apply_eq_zero_of_isBanded_zero_complex {s : ℕ} {A : Matrix (Fin s) (Fin s) ℂ}
    (hB : A.IsBanded 0 0) (g : ℂ → ℂ) {i j : Fin s} (hij : i ≠ j) : (cfc g A) i j = 0 := by
  have hdiag : A = Matrix.diagonal (fun r ↦ A r r) := Matrix.ext fun r c ↦ by
    rcases eq_or_ne r c with rfl | hrc; · simp
    rw [Matrix.diagonal_apply_ne _ hrc]; exact (Matrix.isBanded_def A 0 0).mp hB r c (by omega)
  have hnorm : IsStarNormal A := ⟨by
    rw [hdiag, star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Commute, SemiconjBy,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext r c; by_cases hrc : r = c <;> simp [hrc, mul_comm]⟩
  classical
  let q := Lagrange.interpolate A.finite_spectrum.toFinset id g
  have hcfc : cfc g A = Polynomial.aeval A q := (cfc_congr fun z hz ↦
    (Lagrange.eval_interpolate_at_node g (Set.injOn_id _) (by simp [hz])).symm).trans
    (cfc_polynomial q A)
  rw [hcfc]; exact (Matrix.isBanded_def _ 0 0).mp (by simpa using hB.aeval q) i j (by omega)

/-- **`0`-banded (diagonal) real companion to `\label{thm_benzi}`**. -/
theorem cfc_apply_eq_zero_of_isBanded_zero_real {s : ℕ} {A : Matrix (Fin s) (Fin s) ℝ}
    (hB : A.IsBanded 0 0) (g : ℝ → ℝ) {i j : Fin s} (hij : i ≠ j) : (cfc g A) i j = 0 := by
  have hsymm : A.IsSymm := Matrix.ext fun r c ↦ by
    rcases eq_or_ne r c with rfl | hrc
    · rfl
    · simp [(Matrix.isBanded_def A 0 0).mp hB r c (by omega),
        (Matrix.isBanded_def A 0 0).mp hB c r (by omega)]
  have hsa : IsSelfAdjoint A := (Matrix.isHermitian_iff_isSymm.mpr hsymm).isSelfAdjoint
  classical
  let q := Lagrange.interpolate A.finite_real_spectrum.toFinset id g
  have hcfc : cfc g A = Polynomial.aeval A q := (cfc_congr fun t ht ↦
    (Lagrange.eval_interpolate_at_node g (Set.injOn_id _) (by simp [ht])).symm).trans
    (cfc_polynomial q A hsa)
  rw [hcfc]; exact (Matrix.isBanded_def _ 0 0).mp (by simpa using hB.aeval q) i j (by omega)

/-- **Erratum counterexample for complex-symmetric vs. Hermitian in `\label{thm_benzi}`**. -/
theorem exists_counterexample_benzi_complex_isSymm :
    Nontrivial (Matrix (Fin 2) (Fin 2) ℂ) ∧
    ∃ (A V : Matrix (Fin 2) (Fin 2) ℂ),
      A.IsSymm ∧ ¬ A.IsHermitian ∧ A.IsBanded 1 1 ∧ IsUnit V ∧
      A = V * Matrix.diagonal ![1, -1] * V⁻¹ ∧ spectrum ℝ A ⊆ Set.Icc (-1 : ℝ) 1 ∧
      DifferentiableOn ℂ (id : ℂ → ℂ) (Complex.bernsteinEllipse 2) ∧
      ContinuousOn (id : ℂ → ℂ) (closure (Complex.bernsteinEllipse 2)) ∧
      sSup ((fun z : ℂ ↦ ‖z‖) '' closure (Complex.bernsteinEllipse 2)) = 5 / 4 ∧
      ¬ (‖(V * Matrix.diagonal ((id : ℂ → ℂ) ∘ ![1, -1]) * V⁻¹) 0 1‖ ≤
          (2 * 2 * sSup ((fun z : ℂ ↦ ‖z‖) '' closure (Complex.bernsteinEllipse 2)) / (2 - 1)) *
            ((2 : ℝ) ^ (-(1 : ℝ) / (1 : ℝ))) ^
              (((0 : Fin 2) : ℤ) - ((1 : Fin 2) : ℤ)).natAbs) := by
  obtain ⟨hsymm, hnotH, hband, -, ⟨V, hV, hdiag⟩, hspec, hM, hviol⟩ :=
    Matrix.not_benzi_golub_of_isSymm_complex
  exact ⟨inferInstance, _, V, hsymm, hnotH, hband, hV, hdiag, hspec, differentiableOn_id,
    continuousOn_id, hM, by simpa [Function.comp_def, ← hdiag] using hviol⟩

/-- Lift `P : Matrix (Fin s) (Fin s) ℝ` to `Matrix (Σ _ : Fin s, Fin 1) (Σ _ : Fin s, Fin 1) ℝ`. -/
def careScalarSigmaMatrix {s : ℕ} (P : Matrix (Fin s) (Fin s) ℝ) :
    Matrix (Σ _ : Fin s, Fin 1) (Σ _ : Fin s, Fin 1) ℝ := P.submatrix Sigma.fst Sigma.fst
lemma careScalarSigmaMatrix_def {s : ℕ} (P : Matrix (Fin s) (Fin s) ℝ) :
    careScalarSigmaMatrix P = P.submatrix Sigma.fst Sigma.fst := rfl
@[simp, grind =] theorem careScalarSigmaMatrix_apply {s : ℕ} (P : Matrix (Fin s) (Fin s) ℝ)
    (p q : Σ _ : Fin s, Fin 1) : careScalarSigmaMatrix P p q = P p.1 q.1 := rfl
@[simp, grind =] theorem matrixBlock_careScalarSigmaMatrix_apply {s : ℕ}
    (P : Matrix (Fin s) (Fin s) ℝ) (i j : Fin s) (r c : Fin 1) :
    matrixBlock (careScalarSigmaMatrix P) i j r c = P i j := rfl
@[simp] theorem norm_matrixBlock_careScalarSigmaMatrix {s : ℕ} (P : Matrix (Fin s) (Fin s) ℝ)
    (i j : Fin s) : ‖matrixBlock (careScalarSigmaMatrix P) i j‖ = |P i j| := by
  have hdiag : matrixBlock (careScalarSigmaMatrix P) i j =
      Matrix.diagonal (fun _ : Fin 1 ↦ P i j) := by ext r c; fin_cases r; fin_cases c; rfl
  rw [hdiag, Matrix.l2_opNorm_diagonal, Pi.norm_def]; simp
@[simp, grind =] theorem isSymm_careScalarSigmaMatrix_iff {s : ℕ}
    {P : Matrix (Fin s) (Fin s) ℝ} : (careScalarSigmaMatrix P).IsSymm ↔ P.IsSymm :=
  ⟨fun h ↦ Matrix.ext fun i j ↦ congrFun (congrFun h ⟨i, 0⟩) ⟨j, 0⟩,
    fun h ↦ h.submatrix Sigma.fst⟩

/-- Equivalence between `sigmaMatrixOfFlat` and `careScalarSigmaMatrix` (`n ≡ 1`). -/
theorem sigmaMatrixOfFlat_submatrix_cast_eq_careScalarSigmaMatrix {s : ℕ}
    (P : Matrix (Fin s) (Fin s) ℝ) :
    sigmaMatrixOfFlat (n := fun _ : Fin s ↦ 1)
        (P.submatrix (Fin.cast (by simp)) (Fin.cast (by simp))) = careScalarSigmaMatrix P := by
  ext ⟨i, r⟩ ⟨j, c⟩; fin_cases r; fin_cases c
  rw [sigmaMatrixOfFlat_def, careScalarSigmaMatrix_apply]; simp only [Matrix.submatrix_apply]
  congr 1 <;> apply Fin.ext <;> simp [finSigmaFinEquiv_apply]

/-- `quadValue (careScalarSigmaMatrix P)` agrees with `v ⬝ᵥ (P *ᵥ v)` on `v i = (x i).ofLp 0`. -/
theorem quadValue_careScalarSigmaMatrix {s : ℕ} (P : Matrix (Fin s) (Fin s) ℝ)
    (x : AgentState (fun _ : Fin s ↦ 1)) :
    quadValue (careScalarSigmaMatrix P) x =
      (fun i : Fin s ↦ (x i).ofLp 0) ⬝ᵥ (P *ᵥ fun i : Fin s ↦ (x i).ofLp 0) := by
  rw [quadValue_eq_sum_matrixBlock]
  simp only [dotProduct, mulVec, Fin.sum_univ_one, matrixBlock_careScalarSigmaMatrix_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

/-- For `(1, 1)`-banded `A` and `(0, 0)`-banded `Q, B, R`, `(pathDigraph s).edist i j` never
exceeds `(lqrSymmetricDigraph ...).edist i j`. -/
theorem edist_pathDigraph_le_lqrSymmetricDigraph {s : ℕ}
    {A Q B R : Matrix (Fin s) (Fin s) ℝ} (hA : A.IsBanded 1 1) (hQ : Q.IsBanded 0 0)
    (hB : B.IsBanded 0 0) (hR : R.IsBanded 0 0) (i j : Fin s) :
    (pathDigraph s).edist i j ≤
      (lqrSymmetricDigraph (careScalarSigmaMatrix A) (careScalarSigmaMatrix Q)
        (careScalarSigmaMatrix B) (careScalarSigmaMatrix R)).edist i j := by
  set G := lqrSymmetricDigraph (careScalarSigmaMatrix A) (careScalarSigmaMatrix Q)
    (careScalarSigmaMatrix B) (careScalarSigmaMatrix R)
  have h0_blk : ∀ {M : Matrix (Fin s) (Fin s) ℝ}, M.IsBanded 1 1 →
      ∀ {a b : Fin s}, 1 < Int.natAbs ((a : ℤ) - (b : ℤ)) →
        rectMatrixBlock (careScalarSigmaMatrix M) a b = 0 := fun {M} hM {a b} hab ↦ by
    ext r c; simp [(Matrix.isBanded_def M 1 1).mp hM a b (by omega)]
  have hQ1 := hQ.mono zero_le_one zero_le_one; have hB1 := hB.mono zero_le_one zero_le_one
  have hR1 := hR.mono zero_le_one zero_le_one
  have hadj_le : ∀ {u v : Fin s}, G.Adj u v → Int.natAbs ((u : ℤ) - (v : ℤ)) ≤ 1 := by
    intro u v huv; by_contra hgt
    rw [lqrSymmetricDigraph_adj_iff, lqrInteractionDigraph_adj_iff,
      lqrInteractionDigraph_adj_iff] at huv
    rcases huv with (h | h | h | h) | (h | h | h | h) <;>
      exact h (h0_blk (by assumption) (by omega))
  have hwalk : ∀ {u v : Fin s} (p : TauCeti.ArrowWalk G.AdjHom u v),
      Int.natAbs ((u : ℤ) - (v : ℤ)) ≤ TauCeti.ArrowWalk.length p := by
    intro u v p; induction p with
    | nil => simp
    | @cons x y q e ih =>
      have hed := hadj_le e.down
      change Int.natAbs ((u : ℤ) - (y : ℤ)) ≤ TauCeti.ArrowWalk.length q + 1; omega
  rw [edist_pathDigraph, Digraph.edist_def]; exact le_iInf fun p ↦ Nat.cast_le.mpr (hwalk p)

/-- Maximum modulus `M_F = sup_{z ∈ cl(E_χ)} ‖F_{a, b, c, γ}(z)‖` (`CARE.tex` lines 95 & 112). -/
noncomputable def careDecaySupNorm (a b c γ : ℝ) : ℝ :=
  let θ := Matrix.careDecayTheta a b c γ
  γ * (Real.sqrt (((b - a) / 2 * Real.sqrt (θ + 1) + (a + b) / 2) ^ 2 + c / γ) +
    ((b - a) / 2 * Real.sqrt (θ + 1) + (a + b) / 2))
lemma careDecaySupNorm_def (a b c γ : ℝ) : careDecaySupNorm a b c γ =
    γ * (Real.sqrt (((b - a) / 2 * Real.sqrt (Matrix.careDecayTheta a b c γ + 1) +
      (a + b) / 2) ^ 2 + c / γ) +
      ((b - a) / 2 * Real.sqrt (Matrix.careDecayTheta a b c γ + 1) + (a + b) / 2)) := rfl

/-- `careDecaySupNorm a b c γ` equals `sSup` on `closure (Complex.bernsteinEllipse χ)`. -/
theorem careDecaySupNorm_eq_sSup {a b c γ : ℝ} (hab : a < b) (hc : 0 < c) (hγ : 0 < γ) :
    sSup ((fun z ↦ ‖Matrix.careShiftedComplexFun a b c γ z‖) ''
        closure (Complex.bernsteinEllipse (Matrix.careDecayChi a b c γ))) =
      careDecaySupNorm a b c γ := Matrix.sSup_norm_careShiftedComplexFun_eq hab hc hγ

/-- Bernstein-ellipse prefactor `K = 2 χ M_F / (χ - 1)` in `\eqref{esti_square_root}`. -/
noncomputable def careDecayPrefactor (a b c γ : ℝ) : ℝ :=
  2 * Matrix.careDecayChi a b c γ * careDecaySupNorm a b c γ / (Matrix.careDecayChi a b c γ - 1)
lemma careDecayPrefactor_def (a b c γ : ℝ) : careDecayPrefactor a b c γ =
    2 * Matrix.careDecayChi a b c γ * careDecaySupNorm a b c γ /
      (Matrix.careDecayChi a b c γ - 1) := rfl

private lemma careScalarSymbol_mono {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) {x y : ℝ} (hxy : x ≤ y) :
    γ * (Real.sqrt (x ^ 2 + c / γ) + x) ≤ γ * (Real.sqrt (y ^ 2 + c / γ) + y) := by
  have hα : 0 < c / γ := div_pos hc hγ
  set sx := Real.sqrt (x ^ 2 + c / γ); set sy := Real.sqrt (y ^ 2 + c / γ)
  have hsx_pos : 0 < sx := Real.sqrt_pos.mpr (by positivity)
  have hsy_pos : 0 < sy := Real.sqrt_pos.mpr (by positivity)
  have hsx_ge : |x| ≤ sx := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hsy_ge : |y| ≤ sy := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hprod : 0 ≤ (sx + sy) * ((sy + y) - (sx + x)) := by
    have hid : (sx + sy) * ((sy + y) - (sx + x)) = (y - x) * ((sx + x) + (sy + y)) := by
      have hsx2 : sx ^ 2 = x ^ 2 + c / γ := Real.sq_sqrt (by positivity)
      have hsy2 : sy ^ 2 = y ^ 2 + c / γ := Real.sq_sqrt (by positivity)
      nlinarith
    rw [hid]; exact mul_nonneg (sub_nonneg.mpr hxy) (by linarith [neg_le_abs x, neg_le_abs y])
  exact mul_le_mul_of_nonneg_left
    (by linarith [nonneg_of_mul_nonneg_right hprod (add_pos hsx_pos hsy_pos)]) hγ.le

private lemma careScalarSymbol_pos {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) (x : ℝ) :
    0 < γ * (Real.sqrt (x ^ 2 + c / γ) + x) := by
  have hlt : |x| < Real.sqrt (x ^ 2 + c / γ) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith [div_pos hc hγ])
  exact mul_pos hγ (by linarith [neg_le_abs x])

/-- For `a < b` and `c, γ > 0`, `careDecaySupNorm` and `careDecayPrefactor` are positive. -/
theorem careDecayPrefactor_pos {a b c γ : ℝ} (hab : a < b) (hc : 0 < c) (hγ : 0 < γ) :
    0 < careDecaySupNorm a b c γ ∧ 0 < careDecayPrefactor a b c γ := by
  have hM : 0 < careDecaySupNorm a b c γ :=
    careDecaySupNorm_def a b c γ ▸ careScalarSymbol_pos hc hγ _
  have hχ := Matrix.one_lt_careDecayChi hab hc hγ
  have hsub : 0 < Matrix.careDecayChi a b c γ - 1 := sub_pos.mpr hχ
  have hχ0 : 0 < Matrix.careDecayChi a b c γ := zero_lt_one.trans hχ
  exact ⟨hM, by rw [careDecayPrefactor_def]; positivity⟩

/-- **Operator-norm bound on `Matrix.closedFormCARE`**. -/
theorem l2_opNorm_closedFormCARE_le {s : ℕ} {A : Matrix (Fin s) (Fin s) ℝ} {b c γ : ℝ}
    (hA : A.IsSymm) (hc : 0 < c) (hγ : 0 < γ) (hspec : spectrum ℝ A ⊆ Set.Iic b) :
    ‖Matrix.closedFormCARE A c γ‖ ≤ γ * (Real.sqrt (b ^ 2 + c / γ) + b) := by
  have hsa : IsSelfAdjoint A := (Matrix.isHermitian_iff_isSymm.mpr hA).isSelfAdjoint
  rw [Matrix.closedFormCARE_eq_cfc hA hc hγ]
  refine norm_cfc_le (careScalarSymbol_pos hc hγ b).le fun x hx ↦ ?_
  rw [Real.norm_of_nonneg (careScalarSymbol_pos hc hγ x).le]
  exact careScalarSymbol_mono hc hγ (hspec hx)

/-- Degenerate `a = b` case of `\label{prop.ExistenceDecayCont}`. -/
theorem closedFormCARE_eq_smul_one_of_spectrum_subset_singleton {s : ℕ}
    {A : Matrix (Fin s) (Fin s) ℝ} {a c γ : ℝ} (hA : A.IsSymm) (hc : 0 < c) (hγ : 0 < γ)
    (hspec : spectrum ℝ A ⊆ {a}) :
    Matrix.closedFormCARE A c γ = (γ * (Real.sqrt (a ^ 2 + c / γ) + a)) • 1 ∧
      ∀ i j : Fin s, i ≠ j → (Matrix.closedFormCARE A c γ) i j = 0 := by
  have hsa : IsSelfAdjoint A := (Matrix.isHermitian_iff_isSymm.mpr hA).isSelfAdjoint
  have hcfc : Matrix.closedFormCARE A c γ = (γ * (Real.sqrt (a ^ 2 + c / γ) + a)) • 1 := by
    rw [Matrix.closedFormCARE_eq_cfc hA hc hγ]
    have hcongr : (spectrum ℝ A).EqOn (fun x : ℝ ↦ γ * (Real.sqrt (x ^ 2 + c / γ) + x))
        (fun _ : ℝ ↦ γ * (Real.sqrt (a ^ 2 + c / γ) + a)) :=
      fun x hx ↦ by rw [Set.mem_singleton_iff.mp (hspec hx)]
    rw [cfc_congr hcongr, cfc_const _ A hsa, Algebra.algebraMap_eq_smul_one]
  exact ⟨hcfc, fun i j hij ↦ by rw [hcfc, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]⟩

/-- **Existence and `IsSED` spatial exponential decay of the CARE solution
(`\label{prop.ExistenceDecayCont}`, `CARE.tex` lines 90–117)**. -/
theorem isSED_closedFormCARE_pathDigraph {s p : ℕ} {a b c γ : ℝ}
    {A : Matrix (Fin s) (Fin s) ℝ} (hA : A.IsSymm) (hp : 1 ≤ p) (hB : A.IsBanded p p)
    (hab : a < b) (hspec : spectrum ℝ A ⊆ Set.Icc a b) (hc : 0 < c) (hγ : 0 < γ) :
    IsSED (pathDigraph s) (careDecayPrefactor a b c γ) (Matrix.careDecayRho a b c γ p)
      (careScalarSigmaMatrix (Matrix.closedFormCARE A c γ)) := by
  refine ⟨(careDecayPrefactor_pos hab hc hγ).2, Matrix.careDecayRho_mem_Ioo hab hc hγ hp,
    fun i j ↦ ?_⟩
  rw [norm_matrixBlock_careScalarSigmaMatrix, edist_pathDigraph, evalClassLENat_coe,
    Real.rpow_natCast]
  rcases eq_or_ne i j with rfl | hij
  · simp only [sub_self, Int.natAbs_zero, pow_zero, mul_one]
    have hdiag_le : |(Matrix.closedFormCARE A c γ) i i| ≤ ‖Matrix.closedFormCARE A c γ‖ := by
      simpa [Real.norm_eq_abs] using
        Matrix.norm_apply_le_l2_opNorm (Matrix.closedFormCARE A c γ) i i
    have hop_le := l2_opNorm_closedFormCARE_le hA hc hγ (fun x hx ↦ (hspec hx).2)
    have h1_lt : 1 < Real.sqrt (Matrix.careDecayTheta a b c γ + 1) :=
      Real.lt_sqrt_of_sq_lt (by linarith [Matrix.careDecayTheta_pos hab hc hγ])
    have hM_ge : γ * (Real.sqrt (b ^ 2 + c / γ) + b) ≤ careDecaySupNorm a b c γ :=
      careDecaySupNorm_def a b c γ ▸ careScalarSymbol_mono hc hγ (by nlinarith [sub_pos.mpr hab])
    have hK_ge : careDecaySupNorm a b c γ ≤ careDecayPrefactor a b c γ := by
      rw [careDecayPrefactor_def, le_div_iff₀ (sub_pos.mpr (Matrix.one_lt_careDecayChi hab hc hγ))]
      nlinarith [(careDecayPrefactor_pos hab hc hγ).1, Matrix.one_lt_careDecayChi hab hc hγ]
    exact hdiag_le.trans (hop_le.trans (hM_ge.trans hK_ge))
  · simpa only [careDecayPrefactor_def, careDecaySupNorm_def] using
      Matrix.abs_closedFormCARE_apply_le hA hp hB hab hspec hc hγ hij

/-- **Exponentially decaying sensitivity of the continuous-time CARE optimal value function
(`\label{prop.ExistenceDecayCont}` + `\label{cor:decay_P}`)**. -/
theorem hasDecayingSensitivity_closedFormCARE_pathDigraph {s p : ℕ} {a b c γ : ℝ}
    {A : Matrix (Fin s) (Fin s) ℝ} (hA : A.IsSymm) (hp : 1 ≤ p) (hB : A.IsBanded p p)
    (hab : a < b) (hspec : spectrum ℝ A ⊆ Set.Icc a b) (hc : 0 < c) (hγ : 0 < γ) :
    let K := careDecayPrefactor a b c γ; let ρ := Matrix.careDecayRho a b c γ p
    let P_sig := careScalarSigmaMatrix (Matrix.closedFormCARE A c γ)
    HasDecayingSensitivity (pathDigraph s) Set.univ (fun τ ↦ (2 * K) * ρ ^ τ) (quadValue P_sig) ∧
      HasDecayingSensitivity (pathDigraph s) Set.univ (fun τ ↦ K * ρ ^ τ)
        (fun x ↦ (1 / 2 : ℝ) * quadValue P_sig x) := by
  intro K ρ P_sig
  have hSED := isSED_closedFormCARE_pathDigraph hA hp hB hab hspec hc hγ
  have hPsymm : P_sig.IsSymm := isSymm_careScalarSigmaMatrix_iff.mpr (hA.closedFormCARE c γ)
  exact ⟨hSED.hasDecayingSensitivity_quadValue_of_isSymm hPsymm Set.univ,
    hSED.hasDecayingSensitivity_half_quadValue_of_isSymm hPsymm Set.univ⟩

end ContinuousAREDecay

/-! ### 3. Discretized 1D Neumann Heat Equation, S-NN Verification, and Allen–Cahn SDRE -/

section HeatAndAllenCahn

/-- Unscaled tridiagonal stencil of the 1D homogeneous Neumann Laplacian (`CARE.tex`). -/
def neumannStencilMatrix (s : ℕ) : Matrix (Fin s) (Fin s) ℝ :=
  if s ≤ 1 then 0 else Matrix.of fun i j ↦
    if i = j then (if i.val = 0 ∨ i.val + 1 = s then -1 else -2)
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0
lemma neumannStencilMatrix_def (s : ℕ) : neumannStencilMatrix s =
    if s ≤ 1 then 0 else Matrix.of fun i j ↦
      if i = j then (if i.val = 0 ∨ i.val + 1 = s then -1 else -2)
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0 := rfl

/-- Discretized 1D homogeneous Neumann Laplacian `(σ / Δx²) • neumannStencilMatrix s`. -/
noncomputable def neumannLaplacianMatrix (s : ℕ) (σ Δx : ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  (σ / Δx ^ 2) • neumannStencilMatrix s
lemma neumannLaplacianMatrix_def (s : ℕ) (σ Δx : ℝ) :
    neumannLaplacianMatrix s σ Δx = (σ / Δx ^ 2) • neumannStencilMatrix s := rfl
@[simp, grind =] theorem neumannLaplacianMatrix_apply (s : ℕ) (σ Δx : ℝ) (i j : Fin s) :
    neumannLaplacianMatrix s σ Δx i j = (σ / Δx ^ 2) * neumannStencilMatrix s i j := rfl
@[simp] theorem neumannLaplacianMatrix_of_le_one {s : ℕ} (hs : s ≤ 1) (σ Δx : ℝ) :
    neumannLaplacianMatrix s σ Δx = 0 := by
  simp [neumannLaplacianMatrix_def, neumannStencilMatrix_def, hs]

theorem isSymm_neumannStencilMatrix (s : ℕ) : (neumannStencilMatrix s).IsSymm := by
  ext i j; rw [neumannStencilMatrix_def]; split_ifs with hs; · simp
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · simp [hij, hij.symm, or_comm]
/-- `neumannLaplacianMatrix s σ Δx` is symmetric for all `s, σ, Δx`. -/
theorem isSymm_neumannLaplacianMatrix (s : ℕ) (σ Δx : ℝ) :
    (neumannLaplacianMatrix s σ Δx).IsSymm := (isSymm_neumannStencilMatrix s).smul (σ / Δx ^ 2)
theorem isBanded_neumannStencilMatrix (s : ℕ) : (neumannStencilMatrix s).IsBanded 1 1 := by
  rw [Matrix.isBanded_def]; intro i j hgt; rw [neumannStencilMatrix_def]
  split_ifs with hs; · rfl
  by_cases hij : i = j
  · subst hij; omega
  · simp only [Matrix.of_apply, hij, ↓reduceIte]
    split_ifs with hadj; · rcases hadj with h | h <;> omega
    rfl
/-- `neumannLaplacianMatrix s σ Δx` is `(1, 1)`-banded for all `s, σ, Δx`. -/
theorem isBanded_neumannLaplacianMatrix (s : ℕ) (σ Δx : ℝ) :
    (neumannLaplacianMatrix s σ Δx).IsBanded 1 1 :=
  (isBanded_neumannStencilMatrix s).smul (σ / Δx ^ 2)

private lemma dotProduct_neumannStencilMatrix_mulVec (s : ℕ) (v : Fin s → ℝ) :
    v ⬝ᵥ (neumannStencilMatrix s *ᵥ v) =
      - ∑ k : Fin (s - 1), (v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩) ^ 2 := by
  rcases s with _ | m; · simp
  induction m with
  | zero => simp [neumannStencilMatrix_def]
  | succ m ih =>
    let e : Fin (m + 2) → ℝ := fun i ↦
      (if i.val = m + 1 then 1 else 0) - (if i.val = m then 1 else 0)
    have hpad : ∀ i j : Fin (m + 2), neumannStencilMatrix (m + 2) i j =
        (if hi : i.val < m + 1 then if hj : j.val < m + 1 then
            neumannStencilMatrix (m + 1) ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0) - e i * e j := by
      intro i j; have := i.isLt; have := j.isLt; dsimp only [e]
      rcases m with _ | m'
      · fin_cases i <;> fin_cases j <;> simp [neumannStencilMatrix_def]
      · rw [neumannStencilMatrix_def, neumannStencilMatrix_def]
        simp only [show ¬ (m' + 3 ≤ 1) by omega, show ¬ (m' + 2 ≤ 1) by omega, ↓reduceIte,
          Matrix.of_apply, Fin.ext_iff]; split_ifs <;> first | omega | norm_num
    have hlin : ∀ w : Fin (m + 2) → ℝ,
        (∑ j : Fin (m + 2), e j * w j) = w (Fin.last (m + 1)) - w ⟨m, by omega⟩ := fun w ↦ by
      dsimp only [e]; simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [Fintype.sum_eq_single (Fin.last (m + 1))
          (fun j hj ↦ by simp [show j.val ≠ m + 1 from fun h ↦ hj (Fin.ext h)]),
        Fintype.sum_eq_single ⟨m, by omega⟩
          (fun j hj ↦ by simp [show j.val ≠ m from fun h ↦ hj (Fin.ext h)])]; simp
    simp only [dotProduct, mulVec]
    simp_rw [hpad, sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin (m + 2), v i * ∑ j : Fin (m + 2),
        (if hi : i.val < m + 1 then if hj : j.val < m + 1 then
          neumannStencilMatrix (m + 1) ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0) * v j) =
        ∑ i : Fin (m + 1), v i.castSucc * ∑ j : Fin (m + 1),
          neumannStencilMatrix (m + 1) i j * v j.castSucc := by
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte,
        zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (v i.castSucc * ·) ?_
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_last, lt_self_iff_false, zero_mul,
        add_zero, Fin.val_castSucc, i.isLt, ↓reduceDIte]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [j.isLt, ↓reduceDIte]
    have h2 : (∑ i : Fin (m + 2), v i * ∑ j : Fin (m + 2), e i * e j * v j) =
        (v (Fin.last (m + 1)) - v ⟨m, by omega⟩) ^ 2 := by
      have hin : ∀ i : Fin (m + 2), (∑ j : Fin (m + 2), e i * e j * v j) =
          e i * (v (Fin.last (m + 1)) - v ⟨m, by omega⟩) := fun i ↦ by
        rw [← hlin v, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hin, ← mul_assoc, mul_comm (v _) (e _), ← Finset.sum_mul, hlin v, sq]
    have hih := ih (fun i : Fin (m + 1) ↦ v i.castSucc); simp only [dotProduct, mulVec] at hih
    have hrhs : (∑ k : Fin (m + 1 + 1 - 1), (v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩) ^ 2) =
        (∑ k : Fin (m + 1 - 1), (v (⟨k.1 + 1, by omega⟩ : Fin (m + 1)).castSucc -
          v (⟨k.1, by omega⟩ : Fin (m + 1)).castSucc) ^ 2) +
          (v (Fin.last (m + 1)) - v ⟨m, by omega⟩) ^ 2 := Fin.sum_univ_castSucc (n := m) _
    rw [h1, h2, hih, hrhs]; ring
/-- **Discrete Dirichlet energy quadratic form of `neumannLaplacianMatrix`**. -/
theorem dotProduct_neumannLaplacianMatrix_mulVec (s : ℕ) (σ Δx : ℝ) (v : Fin s → ℝ) :
    v ⬝ᵥ (neumannLaplacianMatrix s σ Δx *ᵥ v) =
      -(σ / Δx ^ 2) * ∑ k : Fin (s - 1), (v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩) ^ 2 := by
  rw [neumannLaplacianMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_neumannStencilMatrix_mulVec]; ring
private lemma spectrum_real_subset_Icc_of_quad_bounds {s : ℕ} {M : Matrix (Fin s) (Fin s) ℝ}
    {a b : ℝ}
    (hquad : ∀ v : Fin s → ℝ, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) ∧ v ⬝ᵥ (M *ᵥ v) ≤ b * (v ⬝ᵥ v)) :
    spectrum ℝ M ⊆ Set.Icc a b := by
  intro μ hμ
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hμ
  rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    sub_eq_zero] at hv0
  have hvv_pos : 0 < v ⬝ᵥ v := lt_of_le_of_ne (star_trivial v ▸ dotProduct_self_star_nonneg v)
    (fun h0 ↦ hv_ne (dotProduct_self_eq_zero.mp h0.symm))
  have hmv : v ⬝ᵥ (M *ᵥ v) = μ * (v ⬝ᵥ v) := by rw [← hv0, dotProduct_smul, smul_eq_mul]
  obtain ⟨hlo, hhi⟩ := hquad v; rw [hmv] at hlo hhi
  exact ⟨le_of_mul_le_mul_right hlo hvv_pos, le_of_mul_le_mul_right hhi hvv_pos⟩
private lemma neumannLaplacian_quad_bounds (s : ℕ) {σ : ℝ} (Δx : ℝ) (hσ : 0 ≤ σ)
    (v : Fin s → ℝ) :
    (-4 * σ / Δx ^ 2) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (neumannLaplacianMatrix s σ Δx *ᵥ v) ∧
      v ⬝ᵥ (neumannLaplacianMatrix s σ Δx *ᵥ v) ≤ 0 * (v ⬝ᵥ v) := by
  rw [dotProduct_neumannLaplacianMatrix_mulVec]
  have hc_nn : 0 ≤ σ / Δx ^ 2 := div_nonneg hσ (sq_nonneg Δx)
  have hsum_nn : 0 ≤ ∑ k : Fin (s - 1), (v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let emb1 : Fin (s - 1) ↪ Fin s := ⟨fun k ↦ ⟨k.1 + 1, by omega⟩,
    fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let emb0 : Fin (s - 1) ↪ Fin s := ⟨fun k ↦ ⟨k.1, by omega⟩,
    fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hs1 : (∑ k : Fin (s - 1), v (emb1 k) ^ 2) ≤ v ⬝ᵥ v := by
    rw [← Finset.sum_map Finset.univ emb1 (fun i ↦ v i ^ 2)]
    exact (Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (v i)).trans_eq
      (by simp [dotProduct, sq])
  have hs0 : (∑ k : Fin (s - 1), v (emb0 k) ^ 2) ≤ v ⬝ᵥ v := by
    rw [← Finset.sum_map Finset.univ emb0 (fun i ↦ v i ^ 2)]
    exact (Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (v i)).trans_eq
      (by simp [dotProduct, sq])
  have hpt : ∀ k : Fin (s - 1), (v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩) ^ 2 ≤
      2 * v (emb1 k) ^ 2 + 2 * v (emb0 k) ^ 2 := fun k ↦ by
    have he1 : emb1 k = ⟨k.1 + 1, by omega⟩ := rfl
    have he0 : emb0 k = ⟨k.1, by omega⟩ := rfl
    rw [he1, he0]; nlinarith [sq_nonneg (v ⟨k.1 + 1, by omega⟩ + v ⟨k.1, by omega⟩)]
  have hsum_le : (∑ k : Fin (s - 1), (v ⟨k.1 + 1, by omega⟩ - v ⟨k.1, by omega⟩) ^ 2) ≤
      4 * (v ⬝ᵥ v) := (Finset.sum_le_sum fun k _ ↦ hpt k).trans <| by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith
  refine ⟨?_, by rw [zero_mul]; nlinarith⟩
  have hmul := mul_le_mul_of_nonneg_left hsum_le hc_nn
  linarith [show (-4 * σ / Δx ^ 2) * (v ⬝ᵥ v) = -((σ / Δx ^ 2) * (4 * (v ⬝ᵥ v))) by ring]

/-- **Spectral enclosure of `neumannLaplacianMatrix` (`CARE.tex` line 154)**. -/
theorem spectrum_neumannLaplacianMatrix_subset_Icc (s : ℕ) {σ : ℝ} (Δx : ℝ) (hσ : 0 ≤ σ) :
    spectrum ℝ (neumannLaplacianMatrix s σ Δx) ⊆ Set.Icc (-4 * σ / Δx ^ 2) 0 :=
  spectrum_real_subset_Icc_of_quad_bounds (neumannLaplacian_quad_bounds s Δx hσ)

/-- **Coupled non-diagonality of the Neumann heat-equation CARE solution** (`s ≥ 2`). -/
theorem not_isBanded_zero_closedFormCARE_neumannLaplacianMatrix {s : ℕ} (hs : 2 ≤ s)
    {σ Δx c γ : ℝ} (hσ : 0 < σ) (hΔx : 0 < Δx) (hc : 0 < c) (hγ : 0 < γ) :
    ¬ (Matrix.closedFormCARE (neumannLaplacianMatrix s σ Δx) c γ).IsBanded 0 0 := by
  intro hdiag
  have hAsymm := isSymm_neumannLaplacianMatrix s σ Δx
  have hPpos := Matrix.posDef_closedFormCARE hAsymm hc hγ
  have hres := (Matrix.isContinuousARE_iff.mp
    (Matrix.isContinuousARE_closedFormCARE hAsymm hc hγ)).2
  generalize Matrix.closedFormCARE (neumannLaplacianMatrix s σ Δx) c γ = P at hdiag hPpos hres
  let i0 : Fin s := ⟨0, by omega⟩; let i1 : Fin s := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hP_eq : P = Matrix.diagonal (fun u ↦ P u u) := Matrix.ext fun u v ↦ by
    rcases eq_or_ne u v with rfl | huv; · simp
    rw [Matrix.diagonal_apply_ne _ huv]; exact (Matrix.isBanded_def P 0 0).mp hdiag u v (by omega)
  have hinv : ((γ • (1 : Matrix (Fin s) (Fin s) ℝ))⁻¹) = γ⁻¹ • 1 :=
    Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hγ.ne', one_mul, one_smul])
  have hentry := congrFun (congrFun hres i0) i1
  rw [Matrix.careResidual_def, hinv, hAsymm.eq, Matrix.mul_one, Matrix.transpose_one,
    Matrix.mul_one, mul_smul_comm, Matrix.mul_one, hP_eq, smul_mul_assoc] at hentry
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.one_apply_ne hi01,
    Matrix.diagonal_apply_ne _ hi01, smul_eq_mul, zero_mul, mul_zero, sub_zero, add_zero] at hentry
  have hP_diag : ∀ i : Fin s, 0 < P i i := fun i ↦ by
    have hp := hPpos.dotProduct_mulVec_pos (x := Pi.single i (1 : ℝ))
      (fun h ↦ one_ne_zero (α := ℝ) (by simpa using congrFun h i))
    rwa [star_trivial, Matrix.mulVec_single_one, single_dotProduct, one_mul] at hp
  have hA01_pos : 0 < neumannLaplacianMatrix s σ Δx i0 i1 := by
    have hst : neumannStencilMatrix s i0 i1 = 1 := by
      rw [neumannStencilMatrix_def]; simp [show ¬ (s ≤ 1) by omega, hi01, i0, i1]
    rw [neumannLaplacianMatrix_apply, hst, mul_one]; exact div_pos hσ (pow_pos hΔx 2)
  nlinarith [hP_diag i0, hP_diag i1]

/-- Any symmetric non-diagonal `P` yields a quadratic value function that is NOT `1`-separable on
`agentCube (fun _ ↦ 1) R` (`0 < R`). -/
theorem not_isDSeparableAgent_one_quadValue_of_not_isBanded_zero {s : ℕ}
    {P : Matrix (Fin s) (Fin s) ℝ} (hPsymm : P.IsSymm) (hnot : ¬ P.IsBanded 0 0)
    {R : ℝ} (hR : 0 < R) :
    ¬ IsDSeparableAgent 1 (agentCube (fun _ : Fin s ↦ 1) R)
        (quadValue (careScalarSigmaMatrix P)) := by
  intro hsep
  rw [Matrix.isBanded_def] at hnot; push Not at hnot
  obtain ⟨i0, j0, hij_dist, hPij_ne⟩ := hnot
  have hij : i0 ≠ j0 := fun h ↦ by subst h; omega
  let emb : EuclideanSpace ℝ (Fin 2) → AgentState (fun _ : Fin s ↦ 1) := fun z ↦
    WithLp.toLp 2 fun u ↦ WithLp.toLp 2 fun _ ↦
      if u = i0 then z.ofLp 0 else if u = j0 then z.ofLp 1 else 0
  let Ω₂ : Set (EuclideanSpace ℝ (Fin 2)) := {z | ∀ r, z.ofLp r ∈ Set.Icc (-R) R}
  obtain ⟨k, d_r, hdr, κ, F_r, hsum⟩ := isDSeparableAgent_iff.mp hsep
  have hsep2 : IsDSeparable 1 Ω₂ (quadValue (careScalarSigmaMatrix P) ∘ emb) := by
    refine ⟨k, d_r, hdr,
      fun m c ↦ if (finSigmaFinEquiv.symm (κ m c)).1 = i0 then 0 else 1,
      fun m w ↦ F_r m (WithLp.toLp 2 fun c ↦
        if (finSigmaFinEquiv.symm (κ m c)).1 = i0 ∨ (finSigmaFinEquiv.symm (κ m c)).1 = j0 then
          w.ofLp c else 0), fun z hz ↦ ?_⟩
    have hemb_mem : emb z ∈ agentCube (fun _ : Fin s ↦ 1) R := fun u r ↦ by
      fin_cases r; dsimp [emb]
      split_ifs <;> first | exact hz 0 | exact hz 1 | exact ⟨by linarith, hR.le⟩
    rw [Function.comp_apply, hsum (emb z) hemb_mem]
    refine Finset.sum_congr rfl fun m _ ↦ congrArg (F_r m) (by
      ext c; dsimp only; obtain ⟨⟨u, r⟩, hκ⟩ := finSigmaFinEquiv.surjective (κ m c)
      fin_cases r; rw [← hκ, finSigmaFinEquiv.symm_apply_apply,
        agentStateFlatEquiv_apply_finSigmaFinEquiv]
      dsimp [emb]; by_cases hu0 : u = i0 <;> by_cases hu1 : u = j0 <;>
        simp [hu0, hu1, hij, hij.symm])
  have h0R : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, hR.le⟩
  have hRR : R ∈ Set.Icc (-R) R := ⟨by linarith, le_rfl⟩
  have hrect := hsep2.alternating_rect_eq_zero (a₀ := 0) (a₁ := R) (b₀ := 0) (b₁ := R)
    (fun r ↦ by fin_cases r <;> exact hRR) (fun r ↦ by fin_cases r <;> simp [hRR, h0R])
    (fun r ↦ by fin_cases r <;> simp [hRR, h0R]) (fun r ↦ by fin_cases r <;> exact h0R)
  have hval : ∀ a b : ℝ, (quadValue (careScalarSigmaMatrix P) ∘ emb) (WithLp.toLp 2 ![a, b]) =
      a ^ 2 * P i0 i0 + 2 * a * b * P i0 j0 + b ^ 2 * P j0 j0 := fun a b ↦ by
    rw [Function.comp_apply, quadValue_careScalarSigmaMatrix]
    simp only [dotProduct, mulVec, emb, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Fintype.sum_eq_add i0 j0 hij]
    · rw [Fintype.sum_eq_add i0 j0 hij, Fintype.sum_eq_add i0 j0 hij]
      · simp only [↓reduceIte, hij.symm, hPsymm.apply i0 j0]; ring
      · rintro v ⟨hv1, hv2⟩; simp [hv1, hv2]
      · rintro v ⟨hv1, hv2⟩; simp [hv1, hv2]
    · rintro u ⟨hu1, hu2⟩; simp [hu1, hu2]
  rw [hval R R, hval R 0, hval 0 R, hval 0 0] at hrect
  exact hPij_ne (mul_eq_zero.mp (by linarith : 2 * R ^ 2 * P i0 j0 = 0) |>.resolve_left
    (by positivity))

/-- Corollary: for `s ≥ 2` and `σ, Δx, c, γ, R > 0`, the Neumann heat-equation CARE value function
is NOT `1`-separable on `agentCube (fun _ ↦ 1) R`. -/
theorem not_isDSeparableAgent_one_quadValue_neumannCARE {s : ℕ} (hs : 2 ≤ s)
    {σ Δx c γ R : ℝ} (hσ : 0 < σ) (hΔx : 0 < Δx) (hc : 0 < c) (hγ : 0 < γ) (hR : 0 < R) :
    ¬ IsDSeparableAgent 1 (agentCube (fun _ : Fin s ↦ 1) R)
        (quadValue (careScalarSigmaMatrix
          (Matrix.closedFormCARE (neumannLaplacianMatrix s σ Δx) c γ))) :=
  not_isDSeparableAgent_one_quadValue_of_not_isBanded_zero
    ((isSymm_neumannLaplacianMatrix s σ Δx).closedFormCARE c γ)
    (not_isBanded_zero_closedFormCARE_neumannLaplacianMatrix hs hσ hΔx hc hγ) hR

private lemma quadValue_eq_inner_euclid {s : ℕ} {n : Fin s → ℕ}
    (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ) (x : AgentState n) :
    quadValue P x = inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) P (agentStateSigmaEquiv x))
      (agentStateSigmaEquiv x) := by
  rw [quadValue_def]
  simp only [PiLp.inner_apply, Matrix.ofLp_toEuclideanCLM, dotProduct, RCLike.inner_apply,
    conj_trivial]

private theorem contDiff_quadValue_aux {s : ℕ} {n : Fin s → ℕ} {m : WithTop ℕ∞}
    (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ) :
    ContDiff ℝ m (quadValue P) := by
  let E := EuclideanSpace ℝ (Σ j : Fin s, Fin (n j))
  let S : AgentState n →L[ℝ] E := (agentStateSigmaEquiv (n := n)).toContinuousLinearMap
  let M : AgentState n →L[ℝ] E := (Matrix.toEuclideanCLM (𝕜 := ℝ) P).comp S
  rw [funext (quadValue_eq_inner_euclid P)]
  exact (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).contDiff.comp (M.contDiff.prodMk S.contDiff)

private lemma abs_quadValue_and_norm_fderiv_le {s : ℕ} {n : Fin s → ℕ}
    (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ) (x : AgentState n) :
    |quadValue P x| ≤ ‖P‖ * ‖x‖ ^ 2 ∧ ‖fderiv ℝ (quadValue P) x‖ ≤ 2 * ‖P‖ * ‖x‖ := by
  let E := EuclideanSpace ℝ (Σ j : Fin s, Fin (n j))
  let S : AgentState n →L[ℝ] E := (agentStateSigmaEquiv (n := n)).toContinuousLinearMap
  let M : AgentState n →L[ℝ] E := (Matrix.toEuclideanCLM (𝕜 := ℝ) P).comp S
  have hM : ∀ y : AgentState n, ‖M y‖ ≤ ‖P‖ * ‖y‖ := fun y ↦
    (P.l2_opNorm_mulVec (agentStateSigmaEquiv y)).trans_eq (by rw [LinearIsometryEquiv.norm_map])
  have hS : ∀ y : AgentState n, ‖S y‖ = ‖y‖ := fun y ↦ agentStateSigmaEquiv.norm_map y
  have hfd : HasFDerivAt (quadValue P)
      (((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).deriv (M x, S x)).comp (M.prod S)) x := by
    rw [funext (quadValue_eq_inner_euclid P)]
    exact ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).hasFDerivAt (M x, S x)).comp x
      (M.hasFDerivAt.prodMk S.hasFDerivAt)
  have hval : |quadValue P x| ≤ ‖P‖ * ‖x‖ ^ 2 := by
    rw [quadValue_eq_inner_euclid]
    exact (abs_real_inner_le_norm (M x) (S x)).trans
      ((mul_le_mul_of_nonneg_right (hM x) (norm_nonneg (S x))).trans_eq (by rw [hS x]; ring))
  refine ⟨hval, ?_⟩
  rw [hfd.fderiv]; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  change |inner ℝ (M x) (S h) + inner ℝ (M h) (S x)| ≤ 2 * ‖P‖ * ‖x‖ * ‖h‖
  calc |inner ℝ (M x) (S h) + inner ℝ (M h) (S x)|
      ≤ ‖M x‖ * ‖S h‖ + ‖M h‖ * ‖S x‖ := (abs_add_le _ _).trans
        (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
    _ ≤ (‖P‖ * ‖x‖) * ‖h‖ + (‖P‖ * ‖h‖) * ‖x‖ := by
      rw [hS h, hS x]; exact add_le_add (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg h))
        (mul_le_mul_of_nonneg_right (hM h) (norm_nonneg x))
    _ = 2 * ‖P‖ * ‖x‖ * ‖h‖ := by ring

private lemma norm_careScalarSigmaMatrix_le {s : ℕ} (P : Matrix (Fin s) (Fin s) ℝ) :
    ‖careScalarSigmaMatrix P‖ ≤ ‖P‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun v ↦ ?_
  let w : EuclideanSpace ℝ (Fin s) := WithLp.toLp 2 fun i ↦ v.ofLp ⟨i, 0⟩
  have hw : ‖w‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]; simp [w]
  have hmv : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (careScalarSigmaMatrix P) v‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P w‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_one]
    simp [Matrix.ofLp_toEuclideanCLM, mulVec, dotProduct, Fintype.sum_sigma, w]
  change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (careScalarSigmaMatrix P) v‖ ≤ ‖P‖ * ‖v‖
  rw [hmv, ← hw]; exact P.l2_opNorm_mulVec w

private lemma c1CubeNorm_sepComponent_quadValue_le {s : ℕ} {n : Fin s → ℕ} (G : Digraph (Fin s))
    (P : Matrix (Σ j : Fin s, Fin (n j)) (Σ j : Fin s, Fin (n j)) ℝ) (l : ℕ) (j : Fin s)
    {R : ℝ} (hR : 0 < R) :
    let d_jl := neighborhoodDim G n l j
    ShallowNetwork.c1CubeNorm d_jl R (sepComponent G (quadValue P) l j) ≤
      2 * ‖P‖ * ((d_jl : ℝ) * R ^ 2 + 2 * Real.sqrt (d_jl : ℝ) * R) := by
  intro d_jl; set Q := ShallowNetwork.closedCube d_jl R
  let L₁ : EuclideanSpace ℝ (Fin d_jl) →L[ℝ] AgentState n :=
    (localStateLift G n l j).toContinuousLinearMap
  let L₂ : EuclideanSpace ℝ (Fin d_jl) →L[ℝ] AgentState n := (blockZero j).comp L₁
  have hL₁_le : ∀ v, ‖L₁ v‖ ≤ ‖v‖ := fun v ↦ ((localStateLift G n l j).norm_map v).le
  have hL₂_le : ∀ v, ‖L₂ v‖ ≤ ‖v‖ := fun v ↦
    (norm_blockZero_apply_le j (L₁ v)).trans_eq ((localStateLift G n l j).norm_map v)
  have hbd : ∀ (L : EuclideanSpace ℝ (Fin d_jl) →L[ℝ] AgentState n), (∀ v, ‖L v‖ ≤ ‖v‖) →
      ∀ z ∈ Q, |quadValue P (L z)| ≤ ‖P‖ * ((d_jl : ℝ) * R ^ 2) ∧
        ‖(fderiv ℝ (quadValue P) (L z)).comp L‖ ≤ 2 * ‖P‖ * (Real.sqrt (d_jl : ℝ) * R) := by
    intro L hLv z hz
    have hLop : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun v ↦ by rw [one_mul]; exact hLv v
    rw [ShallowNetwork.mem_closedCube_iff] at hz
    have hsq : ‖z‖ ^ 2 ≤ (d_jl : ℝ) * R ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact (Finset.sum_le_sum fun r _ ↦ by
        change ‖z.ofLp r‖ ^ 2 ≤ R ^ 2
        rw [Real.norm_eq_abs, sq_abs]; nlinarith [(hz r).1, (hz r).2]).trans_eq
        (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
    have hrt : ‖z‖ ≤ Real.sqrt (d_jl : ℝ) * R := by
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg z), Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hR.le] at h
    refine ⟨(abs_quadValue_and_norm_fderiv_le P (L z)).1.trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) (hLv z) 2).trans hsq) (norm_nonneg P)),
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        (mul_le_mul (abs_quadValue_and_norm_fderiv_le P (L z)).2 hLop (norm_nonneg _)
          (by positivity)).trans <| by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left ((hLv z).trans hrt) (by positivity)⟩
  have hdQ := (contDiff_quadValue_aux (m := 1) P).differentiable one_ne_zero
  refine (ShallowNetwork.c1CubeNorm_le_of_bounds
    (B₀ := 2 * ‖P‖ * ((d_jl : ℝ) * R ^ 2)) (B₁ := 4 * ‖P‖ * (Real.sqrt (d_jl : ℝ) * R))
    hR.le (fun z hz ↦ ?_) (fun z hz ↦ ?_)).trans_eq (by ring)
  · change |quadValue P (L₁ z) - quadValue P (L₂ z)| ≤ _
    linarith [abs_sub (quadValue P (L₁ z)) (quadValue P (L₂ z)),
      (hbd L₁ hL₁_le z hz).1, (hbd L₂ hL₂_le z hz).1]
  · have hfd : HasFDerivAt (sepComponent G (quadValue P) l j)
        ((fderiv ℝ (quadValue P) (L₁ z)).comp L₁ - (fderiv ℝ (quadValue P) (L₂ z)).comp L₂) z := by
      rw [funext (sepComponent_def G (quadValue P) l j)]
      exact ((hdQ (L₁ z)).hasFDerivAt.comp z L₁.hasFDerivAt).sub
        ((hdQ (L₂ z)).hasFDerivAt.comp z L₂.hasFDerivAt)
    rw [hfd.hasFDerivWithinAt.fderivWithin (ShallowNetwork.uniqueDiffOn_closedCube d_jl hR z hz)]
    exact (norm_sub_le _ _).trans (by linarith [(hbd L₁ hL₁_le z hz).2, (hbd L₂ hL₂_le z hz).2])
/-- **Intended-domain dimension-uniform end-to-end verification theorem for the discretized 1D
Neumann heat-equation LQR (`CARE.tex` Example 4.1 + `\label{thm.ExpDecay}` +
`\label{thm:separableNN}`)**: `(K_sed, ρ_sed, l, d, K_net)` are ALL quantified **before** `s : ℕ`.
-/
theorem heatEquation_lqr_snn_end_to_end {σ Δx γ_tilde R ε : ℝ} (hσ : 0 < σ) (hΔx : 0 < Δx)
    (hγt : 0 < γ_tilde) (hR : 0 < R) (hε : 0 < ε) :
    ∃ (K_sed ρ_sed : ℝ) (l d K_net : ℕ),
      0 < K_sed ∧ ρ_sed ∈ Set.Ioo 0 1 ∧ d = l + 1 ∧ 0 < K_net ∧
      ∀ s : ℕ,
        let A_s := neumannLaplacianMatrix s σ Δx
        let P_s := Matrix.closedFormCARE A_s Δx (γ_tilde * Δx)
        let V_s := quadValue (careScalarSigmaMatrix P_s); let M := s ^ d * K_net ^ d
        Matrix.IsStabilizingCARE A_s (1 : Matrix (Fin s) (Fin s) ℝ) ((γ_tilde * Δx) • 1)
          (Δx • 1) P_s ∧
        IsSED (pathDigraph s) K_sed ρ_sed (careScalarSigmaMatrix P_s) ∧
        HasDecayingSensitivity (pathDigraph s) Set.univ
          (fun τ ↦ (2 * K_sed) * ρ_sed ^ τ) V_s ∧
        (∀ x ∈ agentCube (fun _ : Fin s ↦ 1) R,
          |V_s x - sepApprox (pathDigraph s) V_s l x - V_s 0| ≤ ε * ‖x‖ ^ 2) ∧
        ∃ W : SeparableNetParams (pathDigraph s) (fun _ : Fin s ↦ 1) l M,
          (∀ x ∈ agentCube (fun _ : Fin s ↦ 1) R,
            |W.eval logisticSigmoid x - V_s x| ≤ ε * (1 + ‖x‖ ^ 2)) ∧
          SeparableNetParams.neuronCount (fun _ : Fin s ↦ 1) M ≤
            s ^ (d + 1) * K_net ^ d + s + 1 ∧
          SeparableNetParams.trainableParamCount (pathDigraph s) (fun _ : Fin s ↦ 1) l M ≤
            s ^ (d + 1) * K_net ^ d * (d + s + 1) + 1 := by
  let a := -4 * σ / Δx ^ 2; let c := Δx; let γ := γ_tilde * Δx
  have hγ : 0 < γ := mul_pos hγt hΔx
  have hab : a < 0 := div_neg_of_neg_of_pos (by linarith) (pow_pos hΔx 2)
  let K_sed := careDecayPrefactor a 0 c γ; let ρ_sed := Matrix.careDecayRho a 0 c γ 1
  have hK_pos : 0 < K_sed := (careDecayPrefactor_pos hab hΔx hγ).2
  have hρ_mem : ρ_sed ∈ Set.Ioo 0 1 := Matrix.careDecayRho_mem_Ioo hab hΔx hγ le_rfl
  let δ := (ρ_sed + 1) / 2
  have hδ_rm : δ ∈ Set.Ioo (ρ_sed * 1) 1 :=
    ⟨by dsimp [δ]; linarith [hρ_mem.2], by dsimp [δ]; linarith [hρ_mem.2]⟩
  have hδ01 : δ ∈ Set.Ioo 0 1 := ⟨by dsimp [δ]; linarith [hρ_mem.1], hδ_rm.2⟩
  let C_tilde := expDecayConst (2 * K_sed) ρ_sed 2 1 δ
  have hCt_pos : 0 < C_tilde := expDecayConst_pos (by positivity) hρ_mem zero_lt_two le_rfl hδ_rm
  let l := expDecayRadius C_tilde δ ε; let d := l + 1
  let B_P := γ * (Real.sqrt ((0 : ℝ) ^ 2 + c / γ) + 0)
  have hBP_pos : 0 < B_P := careScalarSymbol_pos hΔx hγ 0
  let C_comp := 2 * B_P * ((d : ℝ) * R ^ 2 + 2 * Real.sqrt (d : ℝ) * R)
  have hCcomp_pos : 0 < C_comp := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.succ_pos l
    positivity
  let K_net := snnWidthConst d R C_comp ε
  refine ⟨K_sed, ρ_sed, l, d, K_net, hK_pos, hρ_mem, rfl,
    one_le_snnWidthConst d R C_comp ε, fun s ↦ ?_⟩
  intro A_s P_s V_s M
  have hAsymm := isSymm_neumannLaplacianMatrix s σ Δx
  have hAband := isBanded_neumannLaplacianMatrix s σ Δx
  have hAspec := spectrum_neumannLaplacianMatrix_subset_Icc s Δx hσ.le
  have hSED := isSED_closedFormCARE_pathDigraph hAsymm le_rfl hAband hab hAspec hΔx hγ
  have hV_decay := (hasDecayingSensitivity_closedFormCARE_pathDigraph
    hAsymm le_rfl hAband hab hAspec hΔx hγ).1
  have htrunc : ∀ x ∈ agentCube (fun _ : Fin s ↦ 1) R,
      |V_s x - sepApprox (pathDigraph s) V_s l x - V_s 0| ≤ ε * ‖x‖ ^ 2 := fun x hx ↦
    (abs_sub_sepApprox_le_expDecay (isBlockZeroClosed_agentCube R) (by positivity) hρ_mem
      zero_lt_two le_rfl hδ_rm (isGraphGrowthBound_pathDigraph s) (fun _ ↦ by norm_num)
      (hV_decay.mono_set (Set.subset_univ _)) l hx).trans
      (mul_le_mul_of_nonneg_right (mul_pow_expDecayRadius_succ_le hCt_pos hδ01 hε) (sq_nonneg ‖x‖))
  have hP_norm : ‖careScalarSigmaMatrix P_s‖ ≤ B_P := (norm_careScalarSigmaMatrix_le P_s).trans
    (l2_opNorm_closedFormCARE_le hAsymm hΔx hγ fun x hx ↦ (hAspec hx).2)
  have hd_max := maxNeighborhoodDim_pathDigraph_le s l
  have hcomp : ∀ j : Fin s,
      ShallowNetwork.c1CubeNorm (neighborhoodDim (pathDigraph s) (fun _ : Fin s ↦ 1) l j) R
        (sepComponent (pathDigraph s) V_s l j) ≤ C_comp := fun j ↦ by
    have hd_real : (neighborhoodDim (pathDigraph s) (fun _ : Fin s ↦ 1) l j : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (neighborhoodDim_le_maxNeighborhoodDim _ _ l j).trans hd_max
    exact (c1CubeNorm_sepComponent_quadValue_le (pathDigraph s) (careScalarSigmaMatrix P_s) l j
      hR).trans (by dsimp only [C_comp]; gcongr)
  obtain ⟨W, -, hW_approx, hcnt1, hcnt2⟩ := exists_separableNetParams_approx_sepApprox
    (Nat.le_add_left 1 l) hd_max contDiff_logisticSigmoid logisticSigmoid_not_polynomial hR
    hCcomp_pos hε (contDiff_quadValue_aux (m := 1) _).contDiffOn hcomp (V_s 0)
  rw [show (∑ _ : Fin s, (1 : ℕ)) = s by simp] at hcnt1
  refine ⟨Matrix.isStabilizingCARE_closedFormCARE hAsymm hΔx hγ, hSED, hV_decay, htrunc, W,
    fun x hx ↦ ?_, hcnt1, hcnt2⟩
  have htri := abs_sub (W.eval logisticSigmoid x - (V_s 0 + sepApprox (pathDigraph s) V_s l x))
    (V_s x - sepApprox (pathDigraph s) V_s l x - V_s 0)
  rw [show (W.eval logisticSigmoid x - (V_s 0 + sepApprox (pathDigraph s) V_s l x)) -
    (V_s x - sepApprox (pathDigraph s) V_s l x - V_s 0) = W.eval logisticSigmoid x - V_s x by ring]
    at htri
  linarith [hW_approx x hx, htrunc x hx]

/-- **Concrete `s = 200` (`[-1, 1]^{200}`) intended-domain verification theorem
(`CARE.tex` Example 4.1 & Section 6.1)**. -/
theorem heatEquation_lqr_snn_dim200_verification {ε : ℝ} (hε : 0 < ε) :
    let A200 := neumannLaplacianMatrix 200 (1 / 1000) (5 / 1000)
    let c200 : ℝ := 5 / 1000; let γ200 : ℝ := (1 / 100) * (5 / 1000)
    let P200 := Matrix.closedFormCARE A200 c200 γ200
    let V200 := quadValue (careScalarSigmaMatrix P200)
    let Ω200 := agentCube (fun _ : Fin 200 ↦ 1) 1
    P200.PosDef ∧ ¬ P200.IsBanded 0 0 ∧ ¬ IsDSeparableAgent 1 Ω200 V200 ∧
    ContDiff ℝ ∞ V200 ∧ 0 < c1NormOn Ω200 V200 ∧
    (∀ x₀ : AgentState (fun _ : Fin 200 ↦ 1),
      let v₀ : Fin 200 → ℝ := fun i ↦ (x₀ i).ofLp 0
      (∫ t in Set.Ici (0 : ℝ),
        lqrStageCost (c200 • (1 : Matrix (Fin 200) (Fin 200) ℝ))
          (γ200 • (1 : Matrix (Fin 200) (Fin 200) ℝ))
          (lqrContinuousOptimalTrajectory A200 (1 : Matrix (Fin 200) (Fin 200) ℝ)
            (γ200 • 1) P200 v₀ t)
          (lqrContinuousOptimalControl A200 (1 : Matrix (Fin 200) (Fin 200) ℝ)
            (γ200 • 1) P200 v₀ t)) = V200 x₀) ∧
    ∃ (l d M K : ℕ) (W : SeparableNetParams (pathDigraph 200) (fun _ : Fin 200 ↦ 1) l M),
      0 < d ∧ d ≤ l + 1 ∧ 0 < K ∧ M = 200 ^ d * K ^ d ∧
      (∀ x ∈ Ω200, |W.eval logisticSigmoid x - V200 x| ≤ ε * (1 + ‖x‖ ^ 2)) ∧
      SeparableNetParams.neuronCount (fun _ : Fin 200 ↦ 1) M ≤ 200 ^ (d + 1) * K ^ d + 200 + 1 ∧
      SeparableNetParams.trainableParamCount (pathDigraph 200) (fun _ : Fin 200 ↦ 1) l M ≤
        200 ^ (d + 1) * K ^ d * (d + 200 + 1) + 1 := by
  intro A200 c200 γ200 P200 V200 Ω200
  have hσ : (0 : ℝ) < 1 / 1000 := by norm_num
  have hΔx : (0 : ℝ) < 5 / 1000 := by norm_num
  have hγt : (0 : ℝ) < 1 / 100 := by norm_num
  have hc : 0 < c200 := hΔx; have hγ : 0 < γ200 := mul_pos hγt hΔx
  have hAsymm := isSymm_neumannLaplacianMatrix 200 (1 / 1000) (5 / 1000)
  have hPpos := Matrix.posDef_closedFormCARE hAsymm hc hγ
  have hcare := Matrix.isStabilizingCARE_closedFormCARE hAsymm hc hγ
  have hQpsd := (Matrix.PosDef.one (n := Fin 200) (R := ℝ) |>.smul hc).posSemidef
  have hRpd := Matrix.PosDef.one (n := Fin 200) (R := ℝ) |>.smul hγ
  have hc1_pos : 0 < c1NormOn Ω200 V200 := by
    obtain ⟨hb₀, -, -, -⟩ := contDiffOn_c1NormOn_bounds (isCompact_agentCube 1)
      (uniqueDiffOn_agentCube zero_lt_one) (contDiff_quadValue_aux (m := 1) _).contDiffOn
    let x1 : AgentState (fun _ : Fin 200 ↦ 1) :=
      WithLp.toLp 2 fun u ↦ WithLp.toLp 2 fun _ ↦ if u = (0 : Fin 200) then 1 else 0
    have hx1 : x1 ∈ Ω200 := fun u r ↦ by fin_cases r; dsimp [x1]; split_ifs <;> norm_num
    have hne : (fun i : Fin 200 ↦ (x1 i).ofLp 0) ≠ 0 :=
      fun h ↦ one_ne_zero (α := ℝ) (by simpa [x1] using congrFun h 0)
    have hVx1 : 0 < V200 x1 := by
      dsimp only [V200]; rw [quadValue_careScalarSigmaMatrix]
      simpa only [star_trivial] using hPpos.dotProduct_mulVec_pos hne
    exact (lt_of_lt_of_le hVx1 (le_abs_self _)).trans_le
      (by simpa [Real.norm_eq_abs] using norm_le_c1NormOn hb₀ hx1)
  have hopt : ∀ x₀ : AgentState (fun _ : Fin 200 ↦ 1),
      (∫ t in Set.Ici (0 : ℝ),
        lqrStageCost (c200 • (1 : Matrix (Fin 200) (Fin 200) ℝ))
          (γ200 • (1 : Matrix (Fin 200) (Fin 200) ℝ))
          (lqrContinuousOptimalTrajectory A200 (1 : Matrix (Fin 200) (Fin 200) ℝ)
            (γ200 • 1) P200 (fun i ↦ (x₀ i).ofLp 0) t)
          (lqrContinuousOptimalControl A200 (1 : Matrix (Fin 200) (Fin 200) ℝ)
            (γ200 • 1) P200 (fun i ↦ (x₀ i).ofLp 0) t)) = V200 x₀ := fun x₀ ↦
    (lqr_continuous_optimal_value_matrix hQpsd hRpd hcare
      (fun i ↦ (x₀ i).ofLp 0)).2.2.2.2.2.2.1.trans (quadValue_careScalarSigmaMatrix P200 x₀).symm
  obtain ⟨_, _, l, d, K_net, -, -, hd_eq, hK_pos, hall⟩ :=
    heatEquation_lqr_snn_end_to_end hσ hΔx hγt zero_lt_one hε
  obtain ⟨-, -, -, -, W, hW, hcnt1, hcnt2⟩ := hall 200
  exact ⟨hPpos, not_isBanded_zero_closedFormCARE_neumannLaplacianMatrix (by decide) hσ hΔx hc hγ,
    not_isDSeparableAgent_one_quadValue_neumannCARE (by decide) hσ hΔx hc hγ zero_lt_one,
    contDiff_quadValue_aux _, hc1_pos, hopt,
    l, d, 200 ^ d * K_net ^ d, K_net, W, by omega, hd_eq.le, hK_pos, rfl, hW, hcnt1, hcnt2⟩
/-- State-dependent Allen–Cahn dynamics matrix `A(y)`. -/
noncomputable def allenCahnStateMatrix (s : ℕ) (σ Δx : ℝ) (y : Fin s → ℝ) :
    Matrix (Fin s) (Fin s) ℝ :=
  neumannLaplacianMatrix s σ Δx + Matrix.diagonal (fun i ↦ 1 - (y i) ^ 2)
lemma allenCahnStateMatrix_def (s : ℕ) (σ Δx : ℝ) (y : Fin s → ℝ) :
    allenCahnStateMatrix s σ Δx y =
      neumannLaplacianMatrix s σ Δx + Matrix.diagonal (fun i ↦ 1 - (y i) ^ 2) := rfl
@[simp, grind =] theorem allenCahnStateMatrix_apply (s : ℕ) (σ Δx : ℝ) (y : Fin s → ℝ)
    (i j : Fin s) : allenCahnStateMatrix s σ Δx y i j =
      neumannLaplacianMatrix s σ Δx i j + Matrix.diagonal (fun k ↦ 1 - (y k) ^ 2) i j := rfl
/-- Off-diagonal entries of `allenCahnStateMatrix` do not depend on `y` (`NN_ocp.tex` l. 234). -/
theorem allenCahnStateMatrix_apply_of_ne (s : ℕ) (σ Δx : ℝ) (y : Fin s → ℝ) {i j : Fin s}
    (hij : i ≠ j) : allenCahnStateMatrix s σ Δx y i j = neumannLaplacianMatrix s σ Δx i j := by
  simp [Matrix.diagonal_apply_ne _ hij]
/-- `allenCahnStateMatrix s σ Δx y` is symmetric for every state `y`. -/
theorem isSymm_allenCahnStateMatrix (s : ℕ) (σ Δx : ℝ) (y : Fin s → ℝ) :
    (allenCahnStateMatrix s σ Δx y).IsSymm :=
  (isSymm_neumannLaplacianMatrix s σ Δx).add (Matrix.isSymm_diagonal _)
/-- `allenCahnStateMatrix s σ Δx y` is `(1, 1)`-banded for every state `y`. -/
theorem isBanded_allenCahnStateMatrix (s : ℕ) (σ Δx : ℝ) (y : Fin s → ℝ) :
    (allenCahnStateMatrix s σ Δx y).IsBanded 1 1 :=
  (isBanded_neumannLaplacianMatrix s σ Δx).add <| (Matrix.isBanded_def _ 1 1).mpr fun i j hgt ↦
    Matrix.diagonal_apply_ne _ fun h ↦ by subst h; omega
/-- Uniform spectral enclosure of `allenCahnStateMatrix` over `|y i| ≤ R`. -/
theorem spectrum_allenCahnStateMatrix_subset_Icc (s : ℕ) {σ : ℝ} (Δx : ℝ) {R : ℝ} (hσ : 0 ≤ σ)
    (hR : 0 ≤ R) {y : Fin s → ℝ} (hy : ∀ i : Fin s, |y i| ≤ R) :
    spectrum ℝ (allenCahnStateMatrix s σ Δx y) ⊆ Set.Icc (-4 * σ / Δx ^ 2 + 1 - R ^ 2) 1 := by
  refine spectrum_real_subset_Icc_of_quad_bounds fun v ↦ ?_
  rw [allenCahnStateMatrix_def, Matrix.add_mulVec, dotProduct_add]
  obtain ⟨hN_lo, hN_hi⟩ := neumannLaplacian_quad_bounds s Δx hσ v
  have hdiag : v ⬝ᵥ (Matrix.diagonal (fun i ↦ 1 - (y i) ^ 2) *ᵥ v) =
      ∑ i : Fin s, (1 - (y i) ^ 2) * (v i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdiag]
  have hd_lo : (1 - R ^ 2) * (v ⬝ᵥ v) ≤ ∑ i : Fin s, (1 - (y i) ^ 2) * (v i) ^ 2 := by
    simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ by
      have hyi : (y i) ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hR]; exact hy i)
      nlinarith [sq_nonneg (v i)]
  have hd_hi : (∑ i : Fin s, (1 - (y i) ^ 2) * (v i) ^ 2) ≤ 1 * (v ⬝ᵥ v) := by
    simp only [one_mul, dotProduct]
    exact Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (y i), sq_nonneg (v i)]
  exact ⟨by linarith, by linarith⟩
/-- Pointwise State-Dependent Riccati Equation (SDRE) solution `P(y)`. -/
noncomputable def allenCahnSDREMatrix (s : ℕ) (σ Δx δ₁ δ₂ : ℝ) (y : Fin s → ℝ) :
    Matrix (Fin s) (Fin s) ℝ :=
  Matrix.closedFormCARE (allenCahnStateMatrix s σ Δx y) (δ₁ / (s : ℝ)) (δ₂ / (s : ℝ))
lemma allenCahnSDREMatrix_def (s : ℕ) (σ Δx δ₁ δ₂ : ℝ) (y : Fin s → ℝ) :
    allenCahnSDREMatrix s σ Δx δ₁ δ₂ y =
      Matrix.closedFormCARE (allenCahnStateMatrix s σ Δx y) (δ₁ / (s : ℝ)) (δ₂ / (s : ℝ)) := rfl
/-- Allen–Cahn SDRE value function `V(x) = xᵀ P(x) x` (`NN_ocp.tex` line 226). -/
noncomputable def allenCahnSDREValue (s : ℕ) (σ Δx δ₁ δ₂ : ℝ)
    (x : AgentState (fun _ : Fin s ↦ 1)) : ℝ :=
  quadValue (careScalarSigmaMatrix (allenCahnSDREMatrix s σ Δx δ₁ δ₂ (fun i ↦ (x i).ofLp 0))) x
lemma allenCahnSDREValue_def (s : ℕ) (σ Δx δ₁ δ₂ : ℝ)
    (x : AgentState (fun _ : Fin s ↦ 1)) : allenCahnSDREValue s σ Δx δ₁ δ₂ x =
      quadValue (careScalarSigmaMatrix
        (allenCahnSDREMatrix s σ Δx δ₁ δ₂ (fun i ↦ (x i).ofLp 0))) x := rfl
@[simp] theorem allenCahnSDREValue_zero (s : ℕ) (σ Δx δ₁ δ₂ : ℝ) :
    allenCahnSDREValue s σ Δx δ₁ δ₂ 0 = 0 := by simp [allenCahnSDREValue_def]

/-- **Pointwise stabilizing CARE solvability and uniqueness of the Allen–Cahn SDRE**. -/
theorem allenCahnSDREMatrix_isStabilizingCARE_and_unique {s : ℕ} (hs : 1 ≤ s)
    (σ Δx : ℝ) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (y : Fin s → ℝ) :
    let P_y := allenCahnSDREMatrix s σ Δx δ₁ δ₂ y; let A_y := allenCahnStateMatrix s σ Δx y
    P_y.PosDef ∧
      Matrix.IsStabilizingCARE A_y (1 : Matrix (Fin s) (Fin s) ℝ) ((δ₂ / (s : ℝ)) • 1)
        ((δ₁ / (s : ℝ)) • 1) P_y ∧
      ∃! P : Matrix (Fin s) (Fin s) ℝ, P.PosSemidef ∧
        Matrix.IsContinuousARE A_y (1 : Matrix (Fin s) (Fin s) ℝ) ((δ₂ / (s : ℝ)) • 1)
          ((δ₁ / (s : ℝ)) • 1) P := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  exact care_closedForm_unique (isSymm_allenCahnStateMatrix s σ Δx y)
    (div_pos hδ₁ hs_pos) (div_pos hδ₂ hs_pos)
/-- **State-uniform Bernstein-ellipse `IsSED` spatial decay for the Allen–Cahn SDRE**. -/
theorem isSED_allenCahnSDREMatrix_of_abs_le {s : ℕ} (hs : 1 ≤ s) {σ Δx δ₁ δ₂ R : ℝ}
    (hσ : 0 < σ) (hΔx : 0 < Δx) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hR : 0 ≤ R)
    {y : Fin s → ℝ} (hy : ∀ i : Fin s, |y i| ≤ R) :
    let a := -4 * σ / Δx ^ 2 + 1 - R ^ 2
    IsSED (pathDigraph s) (careDecayPrefactor a 1 (δ₁ / (s : ℝ)) (δ₂ / (s : ℝ)))
      (Matrix.careDecayRho a 1 (δ₁ / (s : ℝ)) (δ₂ / (s : ℝ)) 1)
      (careScalarSigmaMatrix (allenCahnSDREMatrix s σ Δx δ₁ δ₂ y)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hneg : -4 * σ / Δx ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) (pow_pos hΔx 2)
  exact isSED_closedFormCARE_pathDigraph (isSymm_allenCahnStateMatrix s σ Δx y) le_rfl
    (isBanded_allenCahnStateMatrix s σ Δx y) (by nlinarith [sq_nonneg R])
    (spectrum_allenCahnStateMatrix_subset_Icc s Δx hσ.le hR hy)
    (div_pos hδ₁ hs_pos) (div_pos hδ₂ hs_pos)
end HeatAndAllenCahn
end DecayingSensitivity
end Papers.arxiv_2502_08559
