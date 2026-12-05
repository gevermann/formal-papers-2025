module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuojun Tian, Mehdi Bennis, "Compositional
   Distributed Learning for Multi-View Perception: A Maximal Coding Rate Reduction Perspective",
   arXiv:2511.08707 (v1), https://arxiv.org/abs/2511.08707v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2511_08707.Defs

import PaperLib.Analysis.Matrix.LogDet
import PaperLib.Analysis.Matrix.RankOneFrobenius
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Section IV (Part 1) & Supplementary Materials: Coding-Rate Projection Bounds

Formalizes the first half of Section IV (`Full.tex:211-236`) and the corresponding proofs in the
Supplementary Materials (`Full.tex:493-531`) of Zhuojun Tian and Mehdi Bennis, *"Compositional
Distributed Learning for Multi-View Perception: A Maximal Coding Rate Reduction Perspective"*
(`arXiv:2511.08707v1`), including both the sound uniform-projection theory and Case-2 refutations
plus a sharp $O(\sqrt{\varepsilon_i})$ bound for heterogeneous per-class projections:

1. **Orthogonal Projections and Residual Energy (`Full.tex:214-220, 522-526`)**:
   symmetric idempotent matrices (`Matrix.IsSymm` and `IsIdempotentElem`), `projectedFeatures`,
   `blockProjectedFeatures`, `projResidualEnergy`, `blockProjResidualEnergy`, and the
   trace-to-Frobenius identities.
2. **Lemma 2 (`\label{l2}`, `Full.tex:494-507`)**:
   * `lemma2_codingRate_projected_le` ($R(\bm{P}\bm{Z}, \epsilon) \le R(\bm{Z}, \epsilon)$ for a
     single orthogonal projection $\bm{P} \in \mathbb{R}^{d \times d}$),
   * `lemma2_blockClassCodingRate_projected_le` ($R^c(\bm{Z}_i^P, \epsilon \mid \bm{\Pi}_i) \le
     R^c(\bm{Z}_i, \epsilon \mid \bm{\Pi}_i)$ for arbitrary per-class orthogonal projections).
3. **Theorem 1 Uniform-Projection Bound (`\label{t1}`, `Full.tex:223-231, 509-531`)**:
   `theorem1_mcr2_projection_bound_uniform_sharp`, `theorem1_mcr2_projection_bound_uniform`,
   `theorem1_mcr2_projection_bound_concat`, and `theorem1_mcr2_tolerance_bound_uniform` when all
   class blocks are projected by a common $\bm{P} \in \mathbb{R}^{d \times d}$.
4. **Case-2 Refutations of Unqualified Class-Wise Extensions**:
   * `loewner_proj_sandwiched_not_le`: refutes $\bm{P}\bm{S}\bm{P} \preceq \bm{S}$ (`Full.tex:502`),
   * `lemma2_classwise_projected_codingRate_refuted`: refutes
     $R(\bm{Z}_i^P, \epsilon) \le R(\bm{Z}_i, \epsilon)$ for class-dependent $\bm{P}_{i,k}$,
   * `theorem1_classwise_linear_bound_refuted` and `theorem1_classwise_asymptotic_linear_refuted`:
     refute the $O(\sum_k \varepsilon_{i,k})$ linear bound (`Full.tex:227-229`) for class-dependent
     $\bm{P}_{i,k}$, together with `lemma2_and_theorem1_hypotheses_nonvacuous`.
5. **Sound Class-Wise $O(\sqrt{\varepsilon_i})$ Bound**:
   `codingRate_blockProjected_abs_sub_le_sqrt`, `mcr2_blockProjected_abs_sub_le_sqrt`, and
   `mcr2_blockProjected_abs_sub_le_sqrt_of_normalized`.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2511_08707

/-! ### 1. Orthogonal Projections, Block Projections, and Projection Residual Energy -/

/-- For any matrix $\bm{U} \in \mathbb{R}^{d \times r}$ with orthonormal columns
($\bm{U}^\top \bm{U} = \bm{I}_r$), $\bm{P} = \bm{U}\bm{U}^\top$ is a symmetric idempotent
orthogonal projection matrix (`Full.tex:151-154, 187`). -/
theorem isOrthogonalProjMatrix_mul_transpose_of_isOrthonormalCols {n r : Type*}
    [Fintype n] [Fintype r] [DecidableEq r] {U : Matrix n r ℝ} (hU : U.IsOrthonormalCols) :
    (U * Uᵀ).IsSymm ∧ IsIdempotentElem (U * Uᵀ) := by
  refine ⟨Matrix.isSymm_mul_transpose_self U, isIdempotentElem_iff.mpr ?_⟩
  calc (U * Uᵀ) * (U * Uᵀ)
      = U * (Uᵀ * U) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * Uᵀ := by rw [Matrix.isOrthonormalCols_iff.mp hU, Matrix.mul_one]

/-- A block-diagonal matrix `Matrix.blockDiagonal P_k` of orthogonal projections $\bm{P}_{i,k}$
is itself symmetric and idempotent (`Full.tex:214`). -/
theorem isOrthogonalProjMatrix_blockDiagonal {n o : Type*} [Fintype n] [Fintype o]
    [DecidableEq o] {P_k : o → Matrix n n ℝ}
    (hP : ∀ k, (P_k k).IsSymm ∧ IsIdempotentElem (P_k k)) :
    (Matrix.blockDiagonal P_k).IsSymm ∧ IsIdempotentElem (Matrix.blockDiagonal P_k) := by
  refine ⟨?_, isIdempotentElem_iff.mpr ?_⟩
  · change (Matrix.blockDiagonal P_k)ᵀ = Matrix.blockDiagonal P_k
    rw [Matrix.blockDiagonal_transpose]
    congr 1
    ext k : 1
    exact (hP k).1.eq
  · rw [← Matrix.blockDiagonal_mul]
    congr 1
    ext k : 1
    exact (hP k).2.eq

/-- Dependent block-diagonal version `Matrix.blockDiagonal'` of orthogonal projections is
symmetric and idempotent. -/
theorem isOrthogonalProjMatrix_blockDiagonal' {K : ℕ} {d_k : Fin K → ℕ}
    {P_k : (k : Fin K) → Matrix (Fin (d_k k)) (Fin (d_k k)) ℝ}
    (hP : ∀ k, (P_k k).IsSymm ∧ IsIdempotentElem (P_k k)) :
    (Matrix.blockDiagonal' P_k).IsSymm ∧ IsIdempotentElem (Matrix.blockDiagonal' P_k) := by
  refine ⟨?_, isIdempotentElem_iff.mpr ?_⟩
  · change (Matrix.blockDiagonal' P_k)ᵀ = Matrix.blockDiagonal' P_k
    rw [Matrix.blockDiagonal'_transpose]
    congr 1
    ext k : 1
    exact (hP k).1.eq
  · rw [← Matrix.blockDiagonal'_mul]
    congr 1
    ext k : 1
    exact (hP k).2.eq

/-- Projected feature matrix $\bm{Z}_i^P := \bm{P} \bm{Z}_i$ under a single ambient orthogonal
projection $\bm{P} \in \mathbb{R}^{d \times d}$ (`Full.tex:215`). -/
def projectedFeatures {d : ℕ} {ι : Type*}
    (P : Matrix (Fin d) (Fin d) ℝ) (Z : Matrix (Fin d) ι ℝ) : Matrix (Fin d) ι ℝ :=
  P * Z

/-- Definitional expansion of `projectedFeatures`. -/
theorem projectedFeatures_def {d : ℕ} {ι : Type*}
    (P : Matrix (Fin d) (Fin d) ℝ) (Z : Matrix (Fin d) ι ℝ) :
    projectedFeatures P Z = P * Z := by rfl

@[simp]
theorem projectedFeatures_apply {d : ℕ} {ι : Type*}
    (P : Matrix (Fin d) (Fin d) ℝ) (Z : Matrix (Fin d) ι ℝ) (r : Fin d) (c : ι) :
    projectedFeatures P Z r c = (P * Z) r c := by rfl

/-- Projecting a class-concatenated feature matrix $\bm{Z}_i = [\bm{Z}_{i,1}, \dots, \bm{Z}_{i,K}]$
by $\bm{P}$ equals concatenating the per-class projected features $\bm{P}\bm{Z}_{i,k}$. -/
theorem projectedFeatures_sigmaFromCols {d K : ℕ} {m_k : Fin K → ℕ}
    (P : Matrix (Fin d) (Fin d) ℝ)
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) :
    projectedFeatures P (Matrix.sigmaFromCols Z_k) =
      Matrix.sigmaFromCols (fun k ↦ projectedFeatures P (Z_k k)) := by
  rw [projectedFeatures_def, Matrix.mul_sigmaFromCols]
  rfl

/-- Class-wise projected concatenation $\bm{Z}_i^P = [\bm{P}_{i,1}\bm{Z}_{i,1}, \dots,
\bm{P}_{i,K}\bm{Z}_{i,K}]$ (`Full.tex:214-215`). -/
def blockProjectedFeatures {d K : ℕ} {m_k : Fin K → ℕ}
    (P_k : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) :
    Matrix (Fin d) (Σ k : Fin K, Fin (m_k k)) ℝ :=
  Matrix.sigmaFromCols (fun k ↦ P_k k * Z_k k)

/-- Definitional expansion of `blockProjectedFeatures`. -/
theorem blockProjectedFeatures_def {d K : ℕ} {m_k : Fin K → ℕ}
    (P_k : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) :
    blockProjectedFeatures P_k Z_k = Matrix.sigmaFromCols (fun k ↦ P_k k * Z_k k) := by rfl

@[simp]
theorem blockProjectedFeatures_apply {d K : ℕ} {m_k : Fin K → ℕ}
    (P_k : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ)
    (r : Fin d) (c : Σ k : Fin K, Fin (m_k k)) :
    blockProjectedFeatures P_k Z_k r c = (P_k c.1 * Z_k c.1) r c.2 := by
  rw [blockProjectedFeatures_def, Matrix.sigmaFromCols_apply]

/-- When every class uses the same projection $\bm{P}_{i,k} = \bm{P}$, `blockProjectedFeatures`
reduces to `projectedFeatures P (Matrix.sigmaFromCols Z_k)`. -/
theorem blockProjectedFeatures_const {d K : ℕ} {m_k : Fin K → ℕ}
    (P : Matrix (Fin d) (Fin d) ℝ)
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) :
    blockProjectedFeatures (fun _ ↦ P) Z_k = projectedFeatures P (Matrix.sigmaFromCols Z_k) :=
  (projectedFeatures_sigmaFromCols P Z_k).symm

/-- **Projection residual energy** (`Full.tex:218-219`):
$$\varepsilon = \|(\bm{I} - \bm{P})\bm{Z}\|_F^2.$$ -/
noncomputable def projResidualEnergy {d : ℕ} {ι : Type*} [Fintype ι]
    (P : Matrix (Fin d) (Fin d) ℝ) (Z : Matrix (Fin d) ι ℝ) : ℝ :=
  ‖(1 - P) * Z‖ ^ 2

/-- Definitional expansion of `projResidualEnergy`. -/
theorem projResidualEnergy_def {d : ℕ} {ι : Type*} [Fintype ι]
    (P : Matrix (Fin d) (Fin d) ℝ) (Z : Matrix (Fin d) ι ℝ) :
    projResidualEnergy P Z = ‖(1 - P) * Z‖ ^ 2 := by rfl

/-- The projection residual energy $\varepsilon = \|(\bm{I} - \bm{P})\bm{Z}\|_F^2$ is always
nonnegative. -/
theorem projResidualEnergy_nonneg {d : ℕ} {ι : Type*} [Fintype ι]
    (P : Matrix (Fin d) (Fin d) ℝ) (Z : Matrix (Fin d) ι ℝ) :
    0 ≤ projResidualEnergy P Z := by
  rw [projResidualEnergy_def]
  exact sq_nonneg _

@[simp]
theorem projResidualEnergy_one {d : ℕ} {ι : Type*} [Fintype ι]
    (Z : Matrix (Fin d) ι ℝ) :
    projResidualEnergy (1 : Matrix (Fin d) (Fin d) ℝ) Z = 0 := by
  simp [projResidualEnergy_def]

/-- Total class-wise projection residual energy $\varepsilon_i =
\|(\bm{I} - \tilde{\bm{P}}_i)\bm{Z}_i\|_F^2 =
\sum_{k=1}^K \|(\bm{I} - \bm{P}_{i,k})\bm{Z}_{i,k}\|_F^2$ (`Full.tex:218-219`). -/
noncomputable def blockProjResidualEnergy {d K : ℕ} {m_k : Fin K → ℕ}
    (P_k : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) : ℝ :=
  ∑ k : Fin K, projResidualEnergy (P_k k) (Z_k k)

/-- Definitional expansion of `blockProjResidualEnergy`. -/
theorem blockProjResidualEnergy_def {d K : ℕ} {m_k : Fin K → ℕ}
    (P_k : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) :
    blockProjResidualEnergy P_k Z_k = ∑ k : Fin K, projResidualEnergy (P_k k) (Z_k k) := by rfl

theorem blockProjResidualEnergy_nonneg {d K : ℕ} {m_k : Fin K → ℕ}
    (P_k : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) :
    0 ≤ blockProjResidualEnergy P_k Z_k :=
  Finset.sum_nonneg fun k _ ↦ projResidualEnergy_nonneg (P_k k) (Z_k k)

private theorem isSymm_one_sub {n : Type*} [DecidableEq n] {P : Matrix n n ℝ}
    (hP : P.IsSymm) : (1 - P).IsSymm :=
  Matrix.isSymm_one.sub hP

private theorem isIdempotentElem_one_sub {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : IsIdempotentElem P) : IsIdempotentElem (1 - P) := by
  rw [isIdempotentElem_iff]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP.eq]
  abel

private theorem transpose_mul_self_one_sub {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hPs : P.IsSymm) (hPi : IsIdempotentElem P) :
    (1 - P)ᵀ * (1 - P) = 1 - P := by
  rw [(isSymm_one_sub hPs).eq, (isIdempotentElem_one_sub hPi).eq]

/-- The squared Frobenius norm of the class-wise residual matrix
$\bm{Z}_i - \bm{Z}_i^P = [(\bm{I} - \bm{P}_{i,1})\bm{Z}_{i,1}, \dots,
(\bm{I} - \bm{P}_{i,K})\bm{Z}_{i,K}]$ equals `blockProjResidualEnergy P_k Z_k`. -/
theorem frobenius_norm_sq_sigmaFromCols_sub_blockProjected {d K : ℕ} {m_k : Fin K → ℕ}
    (P_k : Fin K → Matrix (Fin d) (Fin d) ℝ)
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) :
    ‖Matrix.sigmaFromCols Z_k - blockProjectedFeatures P_k Z_k‖ ^ 2 =
      blockProjResidualEnergy P_k Z_k := by
  rw [Matrix.frobenius_norm_sq_eq_sum, blockProjResidualEnergy_def]
  simp_rw [projResidualEnergy_def, Matrix.frobenius_norm_sq_eq_sum, Fintype.sum_sigma]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  simp [blockProjectedFeatures_apply, Matrix.sub_mul, Matrix.one_mul]

/-- When all classes use a uniform projection $\bm{P}$, `blockProjResidualEnergy (fun _ ↦ P) Z_k`
equals `projResidualEnergy P (Matrix.sigmaFromCols Z_k)`. -/
theorem blockProjResidualEnergy_const {d K : ℕ} {m_k : Fin K → ℕ}
    (P : Matrix (Fin d) (Fin d) ℝ)
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) :
    blockProjResidualEnergy (fun _ ↦ P) Z_k =
      projResidualEnergy P (Matrix.sigmaFromCols Z_k) := by
  rw [← frobenius_norm_sq_sigmaFromCols_sub_blockProjected, blockProjectedFeatures_const,
    projResidualEnergy_def, projectedFeatures_def, Matrix.sub_mul, Matrix.one_mul]

/-- For an orthogonal projection $\bm{P}$, the projection residual energy equals
$\mathrm{Tr}((\bm{I} - \bm{P})\bm{Z}\bm{Z}^\top)$ (`Full.tex:524-525`). -/
theorem projResidualEnergy_eq_trace_one_sub_mul {d : ℕ} {ι : Type*} [Fintype ι]
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.IsSymm ∧ IsIdempotentElem P)
    (Z : Matrix (Fin d) ι ℝ) :
    projResidualEnergy P Z = ((1 - P) * (Z * Zᵀ)).trace := by
  rw [projResidualEnergy_def, Matrix.frobenius_norm_sq_eq_trace_mul_transpose_real,
    Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, transpose_mul_self_one_sub hP.1 hP.2, Matrix.mul_assoc]

/-- Trace-to-Frobenius projection residual identity (`Full.tex:522-525`):
for any orthogonal projection $\bm{P}$,
$$\mathrm{Tr}(\bm{Z}\bm{Z}^\top - \bm{P}\bm{Z}\bm{Z}^\top\bm{P})
= \mathrm{Tr}((\bm{I} - \bm{P})\bm{Z}\bm{Z}^\top)
= \|(\bm{I} - \bm{P})\bm{Z}\|_F^2.$$ -/
theorem trace_sub_projected_outer_eq_projResidualEnergy {d : ℕ} {ι : Type*} [Fintype ι]
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.IsSymm ∧ IsIdempotentElem P)
    (Z : Matrix (Fin d) ι ℝ) :
    (Z * Zᵀ - P * Z * Zᵀ * P).trace = projResidualEnergy P Z := by
  rw [projResidualEnergy_eq_trace_one_sub_mul hP, Matrix.sub_mul, Matrix.one_mul,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm (P * Z * Zᵀ) P]
  simp only [← Matrix.mul_assoc, hP.2.eq]

/-- Scaled trace identity from the Proof of Theorem 1 (`Full.tex:522-526`):
with $\bm{A} = \frac{d}{m_i\epsilon^2}\bm{Z}_i\bm{Z}_i^\top$ and
$\bm{B} = \frac{d}{m_i\epsilon^2}\bm{P}\bm{Z}_i\bm{Z}_i^\top\bm{P}$,
$$\mathrm{Tr}(\bm{A} - \bm{B}) =
\frac{d}{m_i\epsilon^2}\|(\bm{I} - \bm{P})\bm{Z}_i\|_F^2.$$ -/
theorem trace_codingScale_sub_projected_eq_projResidualEnergy {d : ℕ} {ι : Type*} [Fintype ι]
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.IsSymm ∧ IsIdempotentElem P)
    (Z : Matrix (Fin d) ι ℝ) (m : ℝ) (ε : ℝ) :
    (codingScale d m ε • (Z * Zᵀ) - codingScale d m ε • (P * Z * Zᵀ * P)).trace =
      codingScale d m ε * projResidualEnergy P Z := by
  rw [← smul_sub, Matrix.trace_smul, smul_eq_mul,
    trace_sub_projected_outer_eq_projResidualEnergy hP]

/-! ### 2. Lemma 2: Monotonicity of Coding Rate under Uniform / Block-Class Projections -/

/-- Orthogonal decomposition of the sample-space Gram matrix $\bm{Z}^\top \bm{Z}$ under an
orthogonal projection $\bm{P}$:
$$\bm{Z}^\top \bm{Z} = (\bm{P}\bm{Z})^\top (\bm{P}\bm{Z}) +
((\bm{I} - \bm{P})\bm{Z})^\top ((\bm{I} - \bm{P})\bm{Z}).$$ -/
theorem transpose_mul_self_eq_projected_add_residual {d : ℕ} {ι : Type*}
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.IsSymm ∧ IsIdempotentElem P)
    (Z : Matrix (Fin d) ι ℝ) :
    Zᵀ * Z = (P * Z)ᵀ * (P * Z) + ((1 - P) * Z)ᵀ * ((1 - P) * Z) := by
  have h1 : (P * Z)ᵀ * (P * Z) = Zᵀ * P * Z := by
    rw [Matrix.transpose_mul, hP.1.eq, ← Matrix.mul_assoc,
      Matrix.mul_assoc Zᵀ P P, hP.2.eq]
  have h2 : ((1 - P) * Z)ᵀ * ((1 - P) * Z) = Zᵀ * Z - Zᵀ * P * Z := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Zᵀ (1 - P)ᵀ (1 - P),
      transpose_mul_self_one_sub hP.1 hP.2, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  rw [h1, h2, add_sub_cancel]

/-- For any orthogonal projection $\bm{P}$ and $m \ge 0$, the determinant of the projected coding
matrix is bounded above by the determinant of the unprojected coding matrix (`Full.tex:501-505`). -/
theorem det_codingMatrix_projected_le {d : ℕ} {ι : Type*} [Fintype ι]
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.IsSymm ∧ IsIdempotentElem P)
    (Z : Matrix (Fin d) ι ℝ) {m : ℝ} (hm : 0 ≤ m) (ε : ℝ) :
    (codingMatrix (P * Z) m ε).det ≤ (codingMatrix Z m ε).det := by
  classical
  rw [det_codingMatrix_eq_det_one_add_transpose_mul (P * Z) m ε,
    det_codingMatrix_eq_det_one_add_transpose_mul Z m ε,
    transpose_mul_self_eq_projected_add_residual hP Z, smul_add, ← add_assoc]
  have hα : 0 ≤ codingScale d m ε := codingScale_nonneg d hm ε
  have hM₁ : (1 + codingScale d m ε • ((P * Z)ᵀ * (P * Z))).PosSemidef := by
    have hconj : (P * Z)ᴴ = (P * Z)ᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
    have hPZ : ((P * Z)ᵀ * (P * Z)).PosSemidef :=
      hconj ▸ (P * Z).posSemidef_conjTranspose_mul_self
    exact (Matrix.PosDef.one.add_posSemidef (hPZ.smul hα)).posSemidef
  have hR : (codingScale d m ε • (((1 - P) * Z)ᵀ * ((1 - P) * Z))).PosSemidef := by
    have hconj : ((1 - P) * Z)ᴴ = ((1 - P) * Z)ᵀ := by
      ext i j; simp [Matrix.conjTranspose_apply]
    have hW : (((1 - P) * Z)ᵀ * ((1 - P) * Z)).PosSemidef :=
      hconj ▸ ((1 - P) * Z).posSemidef_conjTranspose_mul_self
    exact hW.smul hα
  exact hM₁.det_le_det_add hR

/-- **Lemma 2 (uniform whole-space projection)** (`\label{l2}`, `Full.tex:494-507`):
For any single orthogonal projection $\bm{P} \in \mathbb{R}^{d \times d}$ and feature matrix
$\bm{Z} \in \mathbb{R}^{d \times m}$,
$$R(\bm{P}\bm{Z}, \epsilon) \le R(\bm{Z}, \epsilon).$$ -/
theorem lemma2_codingRate_projected_le {d : ℕ} {ι : Type*} [Fintype ι]
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.IsSymm ∧ IsIdempotentElem P)
    (Z : Matrix (Fin d) ι ℝ) (ε : ℝ) :
    codingRate (P * Z) ε ≤ codingRate Z ε := by
  rw [codingRate_eq_half_log_det_codingMatrix, codingRate_eq_half_log_det_codingMatrix]
  have hm : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (det_codingMatrix_pos (P * Z) hm ε)
      (det_codingMatrix_projected_le hP Z hm ε))
    (by positivity)

/-- **Lemma 2 (per-class coding rate claim)** (`Full.tex:506`):
For any per-class orthogonal projections $\{\bm{P}_{i,k}\}_{k=1}^K$,
$$R^c(\bm{Z}_i^P, \epsilon \mid \bm{\Pi}_i) \le R^c(\bm{Z}_i, \epsilon \mid \bm{\Pi}_i).$$ -/
theorem lemma2_blockClassCodingRate_projected_le {d K : ℕ} {m_k : Fin K → ℕ}
    {P_k : Fin K → Matrix (Fin d) (Fin d) ℝ}
    (hP : ∀ k, (P_k k).IsSymm ∧ IsIdempotentElem (P_k k))
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) (ε : ℝ) :
    blockClassCodingRate (fun k ↦ P_k k * Z_k k) ε ≤ blockClassCodingRate Z_k ε := by
  rw [blockClassCodingRate_def, blockClassCodingRate_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (lemma2_codingRate_projected_le (hP k) (Z_k k) ε)
    (div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))

/-- Class-conditional coding-rate form of `lemma2_blockClassCodingRate_projected_le` directly on
`classCodingRate` and `blockProjectedFeatures`. -/
theorem lemma2_classCodingRate_blockProjected_le {d K : ℕ} {m_k : Fin K → ℕ}
    {P_k : Fin K → Matrix (Fin d) (Fin d) ℝ}
    (hP : ∀ k, (P_k k).IsSymm ∧ IsIdempotentElem (P_k k))
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) (ε : ℝ) :
    classCodingRate (blockProjectedFeatures P_k Z_k) ε (classMembershipMatrix m_k) ≤
      classCodingRate (Matrix.sigmaFromCols Z_k) ε (classMembershipMatrix m_k) := by
  rw [blockProjectedFeatures_def, classCodingRate_eq_blockClassCodingRate,
    classCodingRate_eq_blockClassCodingRate]
  exact lemma2_blockClassCodingRate_projected_le hP Z_k ε

/-! ### 3. Theorem 1: Linear Trace Bound under Uniform Projection $\bm{P}$ -/

/-- For any positive semidefinite matrix $\bm{S} \in \mathbb{R}^{m \times m}$ and any matrix
$\bm{W} \in \mathbb{R}^{d \times m}$,
$$\mathrm{Tr}\big((\bm{I}_m + \bm{S})^{-1} \bm{W}^\top \bm{W}\big) \le
\mathrm{Tr}(\bm{W}\bm{W}^\top).$$ -/
theorem trace_inv_one_add_posSemidef_mul_transpose_mul_le {d : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (W : Matrix (Fin d) ι ℝ) :
    ((1 + S)⁻¹ * (Wᵀ * W)).trace ≤ (W * Wᵀ).trace := by
  have hcyc : ((1 + S)⁻¹ * (Wᵀ * W)).trace = (W * ((1 + S)⁻¹ * Wᵀ)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm ((1 + S)⁻¹ * Wᵀ) W]
  rw [hcyc, Matrix.trace, Matrix.trace]
  have h1S : (1 + S).PosDef := Matrix.PosDef.one.add_posSemidef hS
  have hinv : (1 + S) * (1 + S)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (1 + S) (isUnit_iff_ne_zero.mpr h1S.det_pos.ne')
  refine Finset.sum_le_sum fun r _ ↦ ?_
  simp only [Matrix.diag_apply]
  let v : ι → ℝ := W r
  let x : ι → ℝ := (1 + S)⁻¹ *ᵥ v
  have hlhs_eq : (W * ((1 + S)⁻¹ * Wᵀ)) r r = v ⬝ᵥ x := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, v, x]
  have hrhs_eq : (W * Wᵀ) r r = v ⬝ᵥ v := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, v]
  rw [hlhs_eq, hrhs_eq]
  have hvx : v = x + S *ᵥ x := by
    calc v = (1 : Matrix ι ι ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = ((1 + S) * (1 + S)⁻¹) *ᵥ v := by rw [hinv]
      _ = (1 + S) *ᵥ x := by rw [Matrix.mulVec_mulVec]
      _ = x + S *ᵥ x := by rw [Matrix.add_mulVec, Matrix.one_mulVec]
  have hdiff : v ⬝ᵥ v - v ⬝ᵥ x = x ⬝ᵥ (S *ᵥ x) + (S *ᵥ x) ⬝ᵥ (S *ᵥ x) := by
    conv_lhs => rw [hvx]
    simp only [add_dotProduct, dotProduct_add]
    ring
  have hxSx : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by
    simpa using hS.dotProduct_mulVec_nonneg x
  have hSxSx : 0 ≤ (S *ᵥ x) ⬝ᵥ (S *ᵥ x) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((S *ᵥ x) i)
  linarith

/-- Single-matrix log-determinant projection bound (`Full.tex:512-525`):
for any orthogonal projection $\bm{P}$ and $m \ge 0$,
$$\log\det\left(\bm{I}_d + \frac{d}{m\epsilon^2}\bm{Z}\bm{Z}^\top\right) -
\log\det\left(\bm{I}_d + \frac{d}{m\epsilon^2}\bm{P}\bm{Z}\bm{Z}^\top\bm{P}\right)
\le \frac{d}{m\epsilon^2}\|(\bm{I} - \bm{P})\bm{Z}\|_F^2.$$ -/
theorem log_det_codingMatrix_sub_projected_le {d : ℕ} {ι : Type*} [Fintype ι]
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.IsSymm ∧ IsIdempotentElem P)
    (Z : Matrix (Fin d) ι ℝ) {m : ℝ} (hm : 0 ≤ m) (ε : ℝ) :
    Real.log (codingMatrix Z m ε).det - Real.log (codingMatrix (P * Z) m ε).det ≤
      codingScale d m ε * projResidualEnergy P Z := by
  classical
  rw [det_codingMatrix_eq_det_one_add_transpose_mul Z m ε,
    det_codingMatrix_eq_det_one_add_transpose_mul (P * Z) m ε]
  set α := codingScale d m ε
  have hα : 0 ≤ α := codingScale_nonneg d hm ε
  set S : Matrix ι ι ℝ := α • ((P * Z)ᵀ * (P * Z))
  set W : Matrix (Fin d) ι ℝ := (1 - P) * Z
  set M₁ : Matrix ι ι ℝ := 1 + S
  set M₂ : Matrix ι ι ℝ := 1 + α • (Zᵀ * Z)
  have hS : S.PosSemidef := by
    have hconj : (P * Z)ᴴ = (P * Z)ᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
    have hPZ : ((P * Z)ᵀ * (P * Z)).PosSemidef :=
      hconj ▸ (P * Z).posSemidef_conjTranspose_mul_self
    exact hPZ.smul hα
  have hM₁ : M₁.PosDef := Matrix.PosDef.one.add_posSemidef hS
  have hM₂ : M₂.PosDef := by
    have hconj : Zᴴ = Zᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
    have hZZ : (Zᵀ * Z).PosSemidef := hconj ▸ Z.posSemidef_conjTranspose_mul_self
    exact Matrix.PosDef.one.add_posSemidef (hZZ.smul hα)
  have hsub : M₂ - M₁ = α • (Wᵀ * W) := by
    dsimp [M₁, M₂, S, W]
    rw [transpose_mul_self_eq_projected_add_residual hP Z, smul_add, ← add_assoc,
      add_sub_cancel_left]
  have hlog := Matrix.log_det_le_add_trace_mul_sub hM₁ hM₂
  have htr : (M₁⁻¹ * (M₂ - M₁)).trace ≤ α * projResidualEnergy P Z := by
    rw [hsub, mul_smul_comm, Matrix.trace_smul, smul_eq_mul,
      projResidualEnergy_def, Matrix.frobenius_norm_sq_eq_trace_mul_transpose_real W]
    exact mul_le_mul_of_nonneg_left
      (trace_inv_one_add_posSemidef_mul_transpose_mul_le hS W) hα
  linarith

/-- Sharp single-matrix coding-rate upper bound from the Proof of Theorem 1 (`Full.tex:518-526`):
for any orthogonal projection $\bm{P}$,
$$R(\bm{Z}, \epsilon) - R(\bm{P}\bm{Z}, \epsilon) \le
\frac{1}{2} \frac{d}{m\epsilon^2} \|(\bm{I} - \bm{P})\bm{Z}\|_F^2.$$ -/
theorem codingRate_sub_projected_le_half {d : ℕ} {ι : Type*} [Fintype ι]
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.IsSymm ∧ IsIdempotentElem P)
    (Z : Matrix (Fin d) ι ℝ) (ε : ℝ) :
    codingRate Z ε - codingRate (P * Z) ε ≤
      (1 / 2 : ℝ) * codingScale d (Fintype.card ι : ℝ) ε * projResidualEnergy P Z := by
  rw [codingRate_eq_half_log_det_codingMatrix, codingRate_eq_half_log_det_codingMatrix,
    ← mul_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (log_det_codingMatrix_sub_projected_le hP Z (Nat.cast_nonneg _) ε) (by positivity)

/-- Conservative single-matrix coding-rate upper bound (`Full.tex:227-228`):
for any orthogonal projection $\bm{P}$,
$$R(\bm{Z}, \epsilon) - R(\bm{P}\bm{Z}, \epsilon) \le
\frac{d}{m\epsilon^2} \|(\bm{I} - \bm{P})\bm{Z}\|_F^2.$$ -/
theorem codingRate_sub_projected_le {d : ℕ} {ι : Type*} [Fintype ι]
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.IsSymm ∧ IsIdempotentElem P)
    (Z : Matrix (Fin d) ι ℝ) (ε : ℝ) :
    codingRate Z ε - codingRate (P * Z) ε ≤
      codingScale d (Fintype.card ι : ℝ) ε * projResidualEnergy P Z := by
  have h1 := codingRate_sub_projected_le_half hP Z ε
  have h2 : 0 ≤ codingScale d (Fintype.card ι : ℝ) ε * projResidualEnergy P Z :=
    mul_nonneg (codingScale_nonneg d (Nat.cast_nonneg _) ε) (projResidualEnergy_nonneg P Z)
  linarith

/-- Per-class weighted coding-rate difference bound (`Full.tex:528`): for each class $k$,
$$0 \le \frac{m_{i,k}}{m_i}\big(R(\bm{Z}_{i,k}, \epsilon) -
R(\bm{P}_{i,k}\bm{Z}_{i,k}, \epsilon)\big) \le
\frac{1}{2}\frac{d}{m_i\epsilon^2}\|(\bm{I} - \bm{P}_{i,k})\bm{Z}_{i,k}\|_F^2.$$ -/
theorem weighted_class_codingRate_sub_projected_le_half {d : ℕ} {m_k : ℕ}
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.IsSymm ∧ IsIdempotentElem P)
    (Z : Matrix (Fin d) (Fin m_k) ℝ) {m_total : ℝ} (hm : 0 ≤ m_total) (ε : ℝ) :
    ((m_k : ℝ) / m_total) * codingRate Z ε -
        ((m_k : ℝ) / m_total) * codingRate (P * Z) ε ≤
      (1 / 2 : ℝ) * codingScale d m_total ε * projResidualEnergy P Z := by
  rw [← mul_sub]
  rcases eq_or_ne m_k 0 with rfl | hmk
  · simp only [Nat.cast_zero, zero_div, zero_mul]
    exact mul_nonneg (mul_nonneg (by positivity) (codingScale_nonneg d hm ε))
      (projResidualEnergy_nonneg P Z)
  · have hmk_pos : (0 : ℝ) < (m_k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hmk)
    have hbound := mul_le_mul_of_nonneg_left
      (codingRate_sub_projected_le_half hP Z ε) (div_nonneg hmk_pos.le hm)
    have hscale :
        ((m_k : ℝ) / m_total) *
            ((1 / 2 : ℝ) * codingScale d (Fintype.card (Fin m_k) : ℝ) ε *
              projResidualEnergy P Z) =
          (1 / 2 : ℝ) * codingScale d m_total ε * projResidualEnergy P Z := by
      rw [Fintype.card_fin, codingScale_def, codingScale_def]
      have hne : (m_k : ℝ) ≠ 0 := hmk_pos.ne'
      field_simp [hne]
    rwa [hscale] at hbound

/-- Multi-class coding-rate difference bound (`Full.tex:528`), valid for arbitrary per-class
orthogonal projections $\{\bm{P}_{i,k}\}_{k=1}^K$:
$$0 \le R^c(\bm{Z}_i, \epsilon \mid \bm{\Pi}_i) - R^c(\bm{Z}_i^P, \epsilon \mid \bm{\Pi}_i)
\le \sum_{k=1}^K \frac{1}{2}\frac{d}{m_i\epsilon^2}\varepsilon_{i,k}.$$ -/
theorem blockClassCodingRate_sub_projected_le_half {d K : ℕ} {m_k : Fin K → ℕ}
    {P_k : Fin K → Matrix (Fin d) (Fin d) ℝ}
    (hP : ∀ k, (P_k k).IsSymm ∧ IsIdempotentElem (P_k k))
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) (ε : ℝ) :
    blockClassCodingRate Z_k ε - blockClassCodingRate (fun k ↦ P_k k * Z_k k) ε ≤
      ∑ k : Fin K,
        (1 / 2 : ℝ) * codingScale d (∑ j : Fin K, (m_k j : ℝ)) ε *
          projResidualEnergy (P_k k) (Z_k k) := by
  rw [blockClassCodingRate_def, blockClassCodingRate_def, ← Finset.sum_sub_distrib]
  have hm : 0 ≤ ∑ j : Fin K, (m_k j : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  exact Finset.sum_le_sum fun k _ ↦
    weighted_class_codingRate_sub_projected_le_half (hP k) (Z_k k) hm ε

/-- **Theorem 1 (Sharp $1/2$ factor, uniform-projection case)** (`\label{t1}`,
`Full.tex:518-529`): when all classes share a common orthogonal projection
$\bm{P} \in \mathbb{R}^{d \times d}$,
$$\big|\mathcal{M}(\bm{Z}_i) - \mathcal{M}(\bm{P}\bm{Z}_i)\big| \le
\frac{d}{2 m_i\epsilon^2}\varepsilon_i +
\sum_{k=1}^K \frac{d}{2 m_i\epsilon^2}\varepsilon_{i,k}.$$ -/
theorem theorem1_mcr2_projection_bound_uniform_sharp {d K : ℕ} {m_k : Fin K → ℕ}
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.IsSymm ∧ IsIdempotentElem P)
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) (ε : ℝ) :
    |blockMcr2Objective Z_k ε - blockMcr2Objective (fun k ↦ P * Z_k k) ε| ≤
      (1 / 2 : ℝ) * codingScale d (∑ j : Fin K, (m_k j : ℝ)) ε *
          projResidualEnergy P (Matrix.sigmaFromCols Z_k) +
        ∑ k : Fin K,
          (1 / 2 : ℝ) * codingScale d (∑ j : Fin K, (m_k j : ℝ)) ε *
            projResidualEnergy P (Z_k k) := by
  have hP_concat :
      Matrix.sigmaFromCols (fun k ↦ P * Z_k k) = P * Matrix.sigmaFromCols Z_k :=
    (projectedFeatures_sigmaFromCols P Z_k).symm
  rw [blockMcr2Objective_def, blockMcr2Objective_def, hP_concat, ← card_sigma_fin_eq_sum]
  have hR_nonneg :
      0 ≤ codingRate (Matrix.sigmaFromCols Z_k) ε -
        codingRate (P * Matrix.sigmaFromCols Z_k) ε :=
    sub_nonneg.mpr (lemma2_codingRate_projected_le hP (Matrix.sigmaFromCols Z_k) ε)
  have hRc_nonneg :
      0 ≤ blockClassCodingRate Z_k ε - blockClassCodingRate (fun k ↦ P * Z_k k) ε :=
    sub_nonneg.mpr (lemma2_blockClassCodingRate_projected_le (fun _ ↦ hP) Z_k ε)
  have hR_le := codingRate_sub_projected_le_half hP (Matrix.sigmaFromCols Z_k) ε
  have hRc_le := blockClassCodingRate_sub_projected_le_half (fun _ ↦ hP) Z_k ε
  rw [← card_sigma_fin_eq_sum] at hRc_le
  rw [abs_le]
  constructor <;> linarith

/-- **Theorem 1 (Linear trace bound, uniform-projection case)** (`\label{t1}`, `Full.tex:223-229`):
when all classes share a common orthogonal projection $\bm{P} \in \mathbb{R}^{d \times d}$,
$$\big|\mathcal{M}(\bm{Z}_i) - \mathcal{M}(\bm{P}\bm{Z}_i)\big| \le
\frac{d}{m_i\epsilon^2}\varepsilon_i +
\sum_{k=1}^K \frac{d}{m_i\epsilon^2}\varepsilon_{i,k}.$$ -/
theorem theorem1_mcr2_projection_bound_uniform {d K : ℕ} {m_k : Fin K → ℕ}
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.IsSymm ∧ IsIdempotentElem P)
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) (ε : ℝ) :
    |blockMcr2Objective Z_k ε - blockMcr2Objective (fun k ↦ P * Z_k k) ε| ≤
      codingScale d (∑ j : Fin K, (m_k j : ℝ)) ε *
          projResidualEnergy P (Matrix.sigmaFromCols Z_k) +
        ∑ k : Fin K,
          codingScale d (∑ j : Fin K, (m_k j : ℝ)) ε * projResidualEnergy P (Z_k k) := by
  refine (theorem1_mcr2_projection_bound_uniform_sharp hP Z_k ε).trans ?_
  have hα : 0 ≤ codingScale d (∑ j : Fin K, (m_k j : ℝ)) ε :=
    codingScale_nonneg d (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) ε
  have h1 :
      (1 / 2 : ℝ) * codingScale d (∑ j : Fin K, (m_k j : ℝ)) ε *
          projResidualEnergy P (Matrix.sigmaFromCols Z_k) ≤
        codingScale d (∑ j : Fin K, (m_k j : ℝ)) ε *
          projResidualEnergy P (Matrix.sigmaFromCols Z_k) := by
    have hpos := mul_nonneg hα (projResidualEnergy_nonneg P (Matrix.sigmaFromCols Z_k))
    linarith
  have h2 :
      (∑ k : Fin K,
          (1 / 2 : ℝ) * codingScale d (∑ j : Fin K, (m_k j : ℝ)) ε *
            projResidualEnergy P (Z_k k)) ≤
        ∑ k : Fin K,
          codingScale d (∑ j : Fin K, (m_k j : ℝ)) ε * projResidualEnergy P (Z_k k) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hpos := mul_nonneg hα (projResidualEnergy_nonneg P (Z_k k))
    linarith
  exact add_le_add h1 h2

/-- **Theorem 1 on `mcr2Objective` with `Matrix.sigmaFromCols`** (`\label{t1}`,
`Full.tex:223-229`) under a uniform orthogonal projection $\bm{P}$. -/
theorem theorem1_mcr2_projection_bound_concat {d K : ℕ} {m_k : Fin K → ℕ}
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.IsSymm ∧ IsIdempotentElem P)
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) (ε : ℝ) :
    |mcr2Objective (Matrix.sigmaFromCols Z_k) ε (classMembershipMatrix m_k) -
        mcr2Objective (projectedFeatures P (Matrix.sigmaFromCols Z_k)) ε
          (classMembershipMatrix m_k)| ≤
      codingScale d (Fintype.card (Σ k : Fin K, Fin (m_k k)) : ℝ) ε *
          projResidualEnergy P (Matrix.sigmaFromCols Z_k) +
        ∑ k : Fin K,
          codingScale d (Fintype.card (Σ k : Fin K, Fin (m_k k)) : ℝ) ε *
            projResidualEnergy P (Z_k k) := by
  rw [projectedFeatures_sigmaFromCols, mcr2Objective_eq_blockMcr2Objective,
    mcr2Objective_eq_blockMcr2Objective, card_sigma_fin_eq_sum]
  exact theorem1_mcr2_projection_bound_uniform hP Z_k ε

/-- **Theorem 1 (Training tolerance bound, uniform-projection case)** (`\label{t1}`,
`Full.tex:230, 530`): if $\varepsilon_i \le \delta_i$ and $\varepsilon_{i,k} \le \delta_{i,k}$ for
all $k \in \{1,\dots,K\}$, then
$$\big|\mathcal{M}(\bm{Z}_i) - \mathcal{M}(\bm{P}\bm{Z}_i)\big| \le
\frac{d}{m_i\epsilon^2}\delta_i + \sum_{k=1}^K \frac{d}{m_i\epsilon^2}\delta_{i,k}.$$ -/
theorem theorem1_mcr2_tolerance_bound_uniform {d K : ℕ} {m_k : Fin K → ℕ}
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.IsSymm ∧ IsIdempotentElem P)
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) (ε : ℝ)
    {δ : ℝ} {δ_k : Fin K → ℝ}
    (hδ : projResidualEnergy P (Matrix.sigmaFromCols Z_k) ≤ δ)
    (hδ_k : ∀ k, projResidualEnergy P (Z_k k) ≤ δ_k k) :
    |blockMcr2Objective Z_k ε - blockMcr2Objective (fun k ↦ P * Z_k k) ε| ≤
      codingScale d (∑ j : Fin K, (m_k j : ℝ)) ε * δ +
        ∑ k : Fin K, codingScale d (∑ j : Fin K, (m_k j : ℝ)) ε * δ_k k := by
  refine (theorem1_mcr2_projection_bound_uniform hP Z_k ε).trans ?_
  have hα : 0 ≤ codingScale d (∑ j : Fin K, (m_k j : ℝ)) ε :=
    codingScale_nonneg d (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) ε
  exact add_le_add (mul_le_mul_of_nonneg_left hδ hα)
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hδ_k k) hα)

/-! ### 4. Case-2 Refutations of Class-Wise Extensions (`Full.tex:215, 227-229, 496, 502`) -/

/-- Concrete rank-1 orthogonal projection matrix $\bm{P} = \mathrm{diag}(1, 0) \in
\mathbb{R}^{2 \times 2}$ onto the first coordinate axis. -/
def finTwoRankOneProj : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, 0]

/-- `finTwoRankOneProj` is a genuine non-identity orthogonal projection matrix on $\mathbb{R}^2$. -/
theorem isOrthogonalProjMatrix_finTwoRankOneProj :
    (finTwoRankOneProj.IsSymm ∧ IsIdempotentElem finTwoRankOneProj) ∧
      finTwoRankOneProj ≠ 0 ∧ finTwoRankOneProj ≠ 1 := by
  refine ⟨⟨Matrix.isSymm_diagonal _, isIdempotentElem_iff.mpr ?_⟩, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [finTwoRankOneProj, Matrix.mul_diagonal]
  · intro h
    have h00 : finTwoRankOneProj 0 0 = 0 := congrFun (congrFun h 0) 0
    norm_num [finTwoRankOneProj] at h00
  · intro h
    have h11 : finTwoRankOneProj 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 :=
      congrFun (congrFun h 1) 1
    norm_num [finTwoRankOneProj] at h11

/-- **Case-2 Refutation of the Loewner-order step in Lemma 2 (`Full.tex:502`)**:
contrary to the claim $P S P \preceq S$ for an orthogonal projection $P$ and PSD matrix $S$,
taking $P = \mathrm{diag}(1, 0)$ and $S = \begin{pmatrix}1 & 1 \\ 1 & 1\end{pmatrix} \succeq 0$
yields $S - P S P = \begin{pmatrix}0 & 1 \\ 1 & 1\end{pmatrix}$, which has quadratic form
$x^\top (S - P S P) x = -3 < 0$ at $x = (-2, 1)^\top$ and hence is not positive semidefinite. -/
theorem loewner_proj_sandwiched_not_le :
    ∃ (P S : Matrix (Fin 2) (Fin 2) ℝ),
      (P.IsSymm ∧ IsIdempotentElem P) ∧ S.PosSemidef ∧ ¬ (S - P * S * P).PosSemidef := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
  have hS : S.PosSemidef := by
    let v : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    have hv : S = v * vᴴ := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [S, v, Matrix.mul_apply]
    rw [hv]
    exact v.posSemidef_self_mul_conjTranspose
  refine ⟨finTwoRankOneProj, S, isOrthogonalProjMatrix_finTwoRankOneProj.1, hS, ?_⟩
  intro hdiff
  have hneg := hdiff.dotProduct_mulVec_nonneg ![(-2 : ℝ), 1]
  simp only [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two, finTwoRankOneProj, S]
    at hneg
  norm_num at hneg

private theorem isOrthogonalProjMatrix_rankOneCol {d : ℕ} (u : Matrix (Fin d) (Fin 1) ℝ)
    (hu : ∑ r : Fin d, (u r 0) ^ 2 = 1) :
    (u * uᵀ).IsSymm ∧ IsIdempotentElem (u * uᵀ) := by
  refine isOrthogonalProjMatrix_mul_transpose_of_isOrthonormalCols ?_
  rw [Matrix.isOrthonormalCols_iff]
  ext i j
  fin_cases i
  fin_cases j
  simpa [Matrix.mul_apply, sq] using hu

/-- **Case-2 Refutation of Lemma 2 for class-wise projections (`Full.tex:215, 496`)**:
when different classes $k \in \{1, 2\}$ are projected by distinct orthogonal projections
$\bm{P}_{i,1}, \bm{P}_{i,2}$ to form $\bm{Z}_i^P = [\bm{P}_{i,1}\bm{Z}_{i,1},
\bm{P}_{i,2}\bm{Z}_{i,2}]$, the whole-space coding rate can strictly *increase*:
$R(\bm{Z}_i, \epsilon) < R(\bm{Z}_i^P, \epsilon)$, even when every feature vector has unit
Euclidean norm and distinct class features/projections. -/
theorem lemma2_classwise_projected_codingRate_refuted :
    ∃ (Z_k : (k : Fin 2) → Matrix (Fin 2) (Fin 1) ℝ)
      (P_k : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ k r, ∑ i : Fin 2, (Z_k k i r) ^ 2 = 1) ∧
      (∀ k, (P_k k).IsSymm ∧ IsIdempotentElem (P_k k)) ∧
      P_k 0 ≠ P_k 1 ∧ Z_k 0 ≠ Z_k 1 ∧
      codingRate (Matrix.sigmaFromCols Z_k) (1 / 2 : ℝ) <
        codingRate (blockProjectedFeatures P_k Z_k) (1 / 2 : ℝ) := by
  let Z0 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun r _ ↦ if r = 0 then 1 else 0
  let Z1 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun r _ ↦ if r = 0 then 12 / 13 else 5 / 13
  let u1 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun r _ ↦ if r = 0 then 4 / 5 else 3 / 5
  let Z_k : (k : Fin 2) → Matrix (Fin 2) (Fin 1) ℝ := fun k ↦ if k = 0 then Z0 else Z1
  let P_k : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ if k = 0 then Z0 * Z0ᵀ else u1 * u1ᵀ
  have hunit : ∀ k r, ∑ i : Fin 2, (Z_k k i r) ^ 2 = 1 := fun k r ↦ by
    fin_cases r
    fin_cases k <;> simp [Z_k, Z0, Z1, Fin.sum_univ_two]
    norm_num
  have hP : ∀ k, (P_k k).IsSymm ∧ IsIdempotentElem (P_k k) := fun k ↦ by
    fin_cases k
    · exact isOrthogonalProjMatrix_rankOneCol Z0 (by simp [Z0])
    · exact isOrthogonalProjMatrix_rankOneCol u1 (by simp [u1, Fin.sum_univ_two]; norm_num)
  have hP_ne : P_k 0 ≠ P_k 1 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [P_k, Z0, u1, Matrix.mul_apply] at h01
  have hZ_ne : Z_k 0 ≠ Z_k 1 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [Z_k, Z0, Z1] at h00
    norm_num at h00
  have hcard : (Fintype.card (Σ k : Fin 2, Fin 1) : ℝ) = 2 := by simp
  have hdetZ : (codingMatrix (Matrix.sigmaFromCols Z_k) 2 (1 / 2 : ℝ)).det = 1921 / 169 := by
    rw [codingMatrix_def, codingScale_def, Matrix.det_fin_two]
    simp [Z_k, Z0, Z1, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two]
    norm_num
  have hdetZP :
      (codingMatrix (blockProjectedFeatures P_k Z_k) 2 (1 / 2 : ℝ)).det = 1496561 / 105625 := by
    rw [codingMatrix_def, codingScale_def, Matrix.det_fin_two]
    simp [blockProjectedFeatures_def, P_k, Z_k, Z0, Z1, u1,
      Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two]
    norm_num
  refine ⟨Z_k, P_k, hunit, hP, hP_ne, hZ_ne, ?_⟩
  rw [codingRate_eq_half_log_det_codingMatrix, codingRate_eq_half_log_det_codingMatrix,
    hcard, hdetZ, hdetZP]
  have hlog : Real.log (1921 / 169 : ℝ) < Real.log (1496561 / 105625 : ℝ) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith

private theorem classwise_counterexample_family {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 100) :
    ∃ (Z_k : (k : Fin 2) → Matrix (Fin 2) (Fin 1) ℝ)
      (P_k : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ k j, ∑ r : Fin 2, (Z_k k r j) ^ 2 = 1) ∧
      (∀ k, (P_k k).IsSymm ∧ IsIdempotentElem (P_k k)) ∧
      blockProjResidualEnergy P_k Z_k = (4 * s ^ 2) / (1 + s ^ 2) ^ 2 ∧
      (2 / 25 : ℝ) * s ≤
        |mcr2Objective (Matrix.sigmaFromCols Z_k) 1 (classMembershipMatrix (fun _ ↦ 1)) -
          mcr2Objective (blockProjectedFeatures P_k Z_k) 1
            (classMembershipMatrix (fun _ ↦ 1))| := by
  let Z0 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun r _ ↦ if r = 0 then 1 else 0
  let Z1 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun r _ ↦ if r = 0 then 3 / 5 else 4 / 5
  let Z_k : (k : Fin 2) → Matrix (Fin 2) (Fin 1) ℝ := fun k ↦ if k = 0 then Z0 else Z1
  let c : ℝ := (1 - s ^ 2) / (1 + s ^ 2)
  let sn : ℝ := (2 * s) / (1 + s ^ 2)
  let u1 : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun r _ ↦ if r = 0 then c * (3 / 5) - sn * (4 / 5) else c * (4 / 5) + sn * (3 / 5)
  let P_k : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ if k = 0 then Z0 * Z0ᵀ else u1 * u1ᵀ
  have hunit : ∀ k j, ∑ r : Fin 2, (Z_k k r j) ^ 2 = 1 := fun k j ↦ by
    fin_cases j
    fin_cases k <;> simp [Z_k, Z0, Z1, Fin.sum_univ_two]
    norm_num
  have hu1_sq : ∑ r : Fin 2, (u1 r 0) ^ 2 = 1 := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.sum_univ_two, u1, Matrix.of_apply, ↓reduceIte, h10, c, sn]
    field_simp
    ring
  have hP : ∀ k, (P_k k).IsSymm ∧ IsIdempotentElem (P_k k) := fun k ↦ by
    fin_cases k
    · exact isOrthogonalProjMatrix_rankOneCol Z0 (by simp [Z0])
    · exact isOrthogonalProjMatrix_rankOneCol u1 hu1_sq
  have hres0 : projResidualEnergy (P_k 0) (Z_k 0) = 0 := by
    rw [projResidualEnergy_def, Matrix.frobenius_norm_sq_eq_sum]
    simp [P_k, Z_k, Z0, Matrix.mul_apply, Fin.sum_univ_two]
  have hres1 : projResidualEnergy (P_k 1) (Z_k 1) = (4 * s ^ 2) / (1 + s ^ 2) ^ 2 := by
    rw [projResidualEnergy_def, Matrix.frobenius_norm_sq_eq_sum]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, P_k, Z_k, Z1, u1, Matrix.sub_apply,
      Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      h01, h10, ↓reduceIte, Fin.isValue, c, sn]
    field_simp
    ring
  have hres_tot : blockProjResidualEnergy P_k Z_k = (4 * s ^ 2) / (1 + s ^ 2) ^ 2 := by
    rw [blockProjResidualEnergy_def, Fin.sum_univ_two, hres0, hres1, zero_add]
  have hcard : (Fintype.card (Σ k : Fin 2, Fin 1) : ℝ) = 2 := by simp
  have hdetZ : (codingMatrix (Matrix.sigmaFromCols Z_k) 2 1).det = 91 / 25 := by
    rw [codingMatrix_def, codingScale_def, Matrix.det_fin_two]
    simp [Z_k, Z0, Z1, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two]
    norm_num
  have hdetZP_eq :
      (codingMatrix (blockProjectedFeatures P_k Z_k) 2 1).det =
        91 / 25 +
          (16 * s * (3 - 12 * s - 9 * s ^ 2 - 17 * s ^ 3 + 9 * s ^ 4 - 12 * s ^ 5 - 3 * s ^ 6)) /
            (25 * (1 + s ^ 2) ^ 4) := by
    rw [codingMatrix_def, codingScale_def, Matrix.det_fin_two]
    simp only [blockProjectedFeatures_def, Matrix.sigmaFromCols_apply, P_k, Z_k, Z0, Z1, u1,
      Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_sigma, Fin.sum_univ_two,
      Fin.sum_univ_one, ↓reduceIte, one_ne_zero, mul_one, mul_zero, add_zero, zero_add,
      Fin.reduceEq, c, sn]
    field_simp
    ring
  have hs_le1 : s ≤ 1 / 100 := hs1
  have hs2_le : s ^ 2 ≤ 1 / 10000 := by nlinarith
  have hs3_le : s ^ 3 ≤ 1 / 1000000 := by nlinarith
  have hs4_le : s ^ 4 ≤ 1 / 100000000 := by nlinarith
  have hs5_le : s ^ 5 ≤ 1 / 10000000000 := by nlinarith
  have hs6_le : s ^ 6 ≤ 1 / 1000000000000 := by nlinarith
  have hnum_ge :
      (2 : ℝ) ≤ 3 - 12 * s - 9 * s ^ 2 - 17 * s ^ 3 + 9 * s ^ 4 - 12 * s ^ 5 - 3 * s ^ 6 := by
    nlinarith
  have hnum_le :
      3 - 12 * s - 9 * s ^ 2 - 17 * s ^ 3 + 9 * s ^ 4 - 12 * s ^ 5 - 3 * s ^ 6 ≤ 4 := by
    nlinarith [sq_nonneg s]
  have hden_ge : (1 : ℝ) ≤ (1 + s ^ 2) ^ 4 :=
    one_le_pow₀ (by linarith [sq_nonneg s])
  have hden_le : (1 + s ^ 2) ^ 4 ≤ 2 := by
    have h1 : 1 + s ^ 2 ≤ (1 + 1 / 10000 : ℝ) := by linarith
    calc (1 + s ^ 2) ^ 4 ≤ (1 + 1 / 10000 : ℝ) ^ 4 :=
          pow_le_pow_left₀ (by positivity) h1 4
      _ ≤ 2 := by norm_num
  have hdiff_ge :
      (16 / 25 : ℝ) * s ≤
        (codingMatrix (blockProjectedFeatures P_k Z_k) 2 1).det - 91 / 25 := by
    rw [hdetZP_eq, add_sub_cancel_left]
    have hlo : (16 : ℝ) * s * 2 ≤
        16 * s * (3 - 12 * s - 9 * s ^ 2 - 17 * s ^ 3 + 9 * s ^ 4 - 12 * s ^ 5 - 3 * s ^ 6) :=
      mul_le_mul_of_nonneg_left hnum_ge (by positivity)
    have hhi : 25 * (1 + s ^ 2) ^ 4 ≤ 25 * 2 := by linarith
    have hpos_den : 0 < 25 * (1 + s ^ 2) ^ 4 := by positivity
    calc (16 / 25 : ℝ) * s
        = (16 * s * 2) / (25 * 2) := by ring
      _ ≤ (16 * s * (3 - 12 * s - 9 * s ^ 2 - 17 * s ^ 3 + 9 * s ^ 4 - 12 * s ^ 5 - 3 * s ^ 6)) /
            (25 * (1 + s ^ 2) ^ 4) :=
          div_le_div₀ (by positivity) hlo hpos_den hhi
  have hdiff_le :
      (codingMatrix (blockProjectedFeatures P_k Z_k) 2 1).det - 91 / 25 ≤ 9 / 25 := by
    rw [hdetZP_eq, add_sub_cancel_left]
    have hnum_hi :
        16 * s * (3 - 12 * s - 9 * s ^ 2 - 17 * s ^ 3 + 9 * s ^ 4 - 12 * s ^ 5 - 3 * s ^ 6) ≤
          16 * (1 / 100) * 4 := by
      have : 16 * s ≤ 16 * (1 / 100) := by linarith
      nlinarith
    have hden_lo : (25 : ℝ) ≤ 25 * (1 + s ^ 2) ^ 4 := by linarith
    calc (16 * s * (3 - 12 * s - 9 * s ^ 2 - 17 * s ^ 3 + 9 * s ^ 4 - 12 * s ^ 5 - 3 * s ^ 6)) /
            (25 * (1 + s ^ 2) ^ 4)
        ≤ (16 * (1 / 100) * 4) / 25 :=
          div_le_div₀ (by positivity) hnum_hi (by positivity) hden_lo
      _ ≤ 9 / 25 := by norm_num
  have hdetZP_pos : 0 < (codingMatrix (blockProjectedFeatures P_k Z_k) 2 1).det := by linarith
  have hdetZP_le4 : (codingMatrix (blockProjectedFeatures P_k Z_k) 2 1).det ≤ 4 := by linarith
  have hlog_sub :
      (16 / 25 : ℝ) * s / 4 ≤
        Real.log (codingMatrix (blockProjectedFeatures P_k Z_k) 2 1).det -
          Real.log (91 / 25 : ℝ) := by
    have hlog1 := Real.log_le_sub_one_of_pos
      (div_pos (by positivity : (0 : ℝ) < 91 / 25) hdetZP_pos)
    rw [Real.log_div (by positivity) hdetZP_pos.ne'] at hlog1
    have h2 :
        ((codingMatrix (blockProjectedFeatures P_k Z_k) 2 1).det - 91 / 25) /
            (codingMatrix (blockProjectedFeatures P_k Z_k) 2 1).det ≤
          Real.log (codingMatrix (blockProjectedFeatures P_k Z_k) 2 1).det -
            Real.log (91 / 25 : ℝ) := by
      calc ((codingMatrix (blockProjectedFeatures P_k Z_k) 2 1).det - 91 / 25) /
              (codingMatrix (blockProjectedFeatures P_k Z_k) 2 1).det
          = 1 - (91 / 25) / (codingMatrix (blockProjectedFeatures P_k Z_k) 2 1).det := by
            field_simp [hdetZP_pos.ne']
        _ ≤ -(Real.log (91 / 25 : ℝ) -
              Real.log (codingMatrix (blockProjectedFeatures P_k Z_k) 2 1).det) := by linarith
        _ = Real.log (codingMatrix (blockProjectedFeatures P_k Z_k) 2 1).det -
              Real.log (91 / 25 : ℝ) := by ring
    have hdiff_nn : 0 ≤ (codingMatrix (blockProjectedFeatures P_k Z_k) 2 1).det - 91 / 25 :=
      le_trans (mul_nonneg (by positivity) hs0.le) hdiff_ge
    have h1 :
        (16 / 25 : ℝ) * s / 4 ≤
          ((codingMatrix (blockProjectedFeatures P_k Z_k) 2 1).det - 91 / 25) /
            (codingMatrix (blockProjectedFeatures P_k Z_k) 2 1).det :=
      div_le_div₀ hdiff_nn hdiff_ge hdetZP_pos hdetZP_le4
    exact h1.trans h2
  have hR_gap :
      (2 / 25 : ℝ) * s ≤
        codingRate (blockProjectedFeatures P_k Z_k) 1 -
          codingRate (Matrix.sigmaFromCols Z_k) 1 := by
    rw [codingRate_eq_half_log_det_codingMatrix, codingRate_eq_half_log_det_codingMatrix,
      hcard, hdetZ]
    linarith
  have hRc_nonneg :
      0 ≤ blockClassCodingRate Z_k 1 - blockClassCodingRate (fun k ↦ P_k k * Z_k k) 1 :=
    sub_nonneg.mpr (lemma2_blockClassCodingRate_projected_le hP Z_k 1)
  refine ⟨Z_k, P_k, hunit, hP, hres_tot, ?_⟩
  rw [mcr2Objective_eq_blockMcr2Objective, blockProjectedFeatures_def,
    mcr2Objective_eq_blockMcr2Objective, blockMcr2Objective_def, blockMcr2Objective_def,
    ← blockProjectedFeatures_def P_k Z_k]
  calc (2 / 25 : ℝ) * s
      ≤ (codingRate (blockProjectedFeatures P_k Z_k) 1 -
            blockClassCodingRate (fun k ↦ P_k k * Z_k k) 1) -
          (codingRate (Matrix.sigmaFromCols Z_k) 1 - blockClassCodingRate Z_k 1) := by linarith
    _ ≤ |(codingRate (blockProjectedFeatures P_k Z_k) 1 -
            blockClassCodingRate (fun k ↦ P_k k * Z_k k) 1) -
          (codingRate (Matrix.sigmaFromCols Z_k) 1 - blockClassCodingRate Z_k 1)| :=
        le_abs_self _
    _ = |(codingRate (Matrix.sigmaFromCols Z_k) 1 - blockClassCodingRate Z_k 1) -
          (codingRate (blockProjectedFeatures P_k Z_k) 1 -
            blockClassCodingRate (fun k ↦ P_k k * Z_k k) 1)| :=
        abs_sub_comm _ _

/-- **Case-2 Refutation of Theorem 1 for class-wise projections (`\label{t1}`,
`Full.tex:227-229`)**:
for class-dependent orthogonal projections $\{\bm{P}_{i,k}\}_{k=1}^K$ forming
$\bm{Z}_i^P = [\bm{P}_{i,1}\bm{Z}_{i,1}, \dots, \bm{P}_{i,K}\bm{Z}_{i,K}]$, the linear residual
bound $\frac{d}{m_i\epsilon^2}\varepsilon_i + \sum_k \frac{d}{m_i\epsilon^2}\varepsilon_{i,k}$
fails even when all features are unit-normalized on the sphere ($d = 2, K = 2, m_k = 1$). -/
theorem theorem1_classwise_linear_bound_refuted :
    ∃ (Z_k : (k : Fin 2) → Matrix (Fin 2) (Fin 1) ℝ)
      (P_k : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ k j, ∑ r : Fin 2, (Z_k k r j) ^ 2 = 1) ∧
      (∀ k, (P_k k).IsSymm ∧ IsIdempotentElem (P_k k)) ∧
      codingScale 2 (Fintype.card (Σ _k : Fin 2, Fin 1) : ℝ) 1 *
          blockProjResidualEnergy P_k Z_k +
        ∑ k : Fin 2,
          codingScale 2 (Fintype.card (Σ _k : Fin 2, Fin 1) : ℝ) 1 *
            projResidualEnergy (P_k k) (Z_k k) <
        |mcr2Objective (Matrix.sigmaFromCols Z_k) 1 (classMembershipMatrix (fun _ ↦ 1)) -
          mcr2Objective (blockProjectedFeatures P_k Z_k) 1
            (classMembershipMatrix (fun _ ↦ 1))| := by
  obtain ⟨Z_k, P_k, hunit, hP, hres, hgap⟩ :=
    classwise_counterexample_family (s := (1 / 200 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨Z_k, P_k, hunit, hP, ?_⟩
  have hcard : (Fintype.card (Σ k : Fin 2, Fin 1) : ℝ) = 2 := by simp
  have hscale : codingScale 2 (Fintype.card (Σ k : Fin 2, Fin 1) : ℝ) 1 = 1 := by
    rw [hcard, codingScale_def]; norm_num
  have hsum : ∑ k : Fin 2, projResidualEnergy (P_k k) (Z_k k) = blockProjResidualEnergy P_k Z_k :=
    rfl
  rw [hscale, one_mul, ← Finset.mul_sum, one_mul, hsum, hres]
  have h1 : (4 * (1 / 200 : ℝ) ^ 2) / (1 + (1 / 200 : ℝ) ^ 2) ^ 2 +
      (4 * (1 / 200 : ℝ) ^ 2) / (1 + (1 / 200 : ℝ) ^ 2) ^ 2 < (2 / 25 : ℝ) * (1 / 200 : ℝ) := by
    norm_num
  exact h1.trans_le hgap

/-- **Asymptotic Case-2 Refutation of $O(\sum_k \varepsilon_{i,k})$ scaling (`Full.tex:227-230`)**:
no constant $C > 0$ makes $|\mathcal{M}(\bm{Z}_i) - \mathcal{M}(\bm{Z}_i^P)| \le
C (\varepsilon_i + \sum_k \varepsilon_{i,k})$ hold universally across class-dependent orthogonal
projections on unit-sphere feature vectors, because the discrepancy scales as
$\Omega(\sqrt{\varepsilon_i})$. -/
theorem theorem1_classwise_asymptotic_linear_refuted :
    ∀ C : ℝ, 0 < C →
      ∃ (Z_k : (k : Fin 2) → Matrix (Fin 2) (Fin 1) ℝ)
        (P_k : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
        (∀ k j, ∑ r : Fin 2, (Z_k k r j) ^ 2 = 1) ∧
        (∀ k, (P_k k).IsSymm ∧ IsIdempotentElem (P_k k)) ∧
        C * (blockProjResidualEnergy P_k Z_k +
            ∑ k : Fin 2, projResidualEnergy (P_k k) (Z_k k)) <
          |mcr2Objective (Matrix.sigmaFromCols Z_k) 1 (classMembershipMatrix (fun _ ↦ 1)) -
            mcr2Objective (blockProjectedFeatures P_k Z_k) 1
              (classMembershipMatrix (fun _ ↦ 1))| := by
  intro C hC
  let s : ℝ := min (1 / 100 : ℝ) (1 / (200 * C))
  have hs0 : 0 < s := lt_min (by norm_num) (one_div_pos.mpr (by positivity))
  have hs1 : s ≤ 1 / 100 := min_le_left _ _
  have hsC : s ≤ 1 / (200 * C) := min_le_right _ _
  obtain ⟨Z_k, P_k, hunit, hP, hres, hgap⟩ := classwise_counterexample_family hs0 hs1
  refine ⟨Z_k, P_k, hunit, hP, ?_⟩
  have hsum : ∑ k : Fin 2, projResidualEnergy (P_k k) (Z_k k) = blockProjResidualEnergy P_k Z_k :=
    rfl
  rw [hsum, hres]
  have hden : (1 : ℝ) ≤ (1 + s ^ 2) ^ 2 := by nlinarith [sq_nonneg s]
  have hres_le : (4 * s ^ 2) / (1 + s ^ 2) ^ 2 ≤ 4 * s ^ 2 :=
    div_le_self (by positivity) hden
  have hCs : 200 * C * s ≤ 1 := by
    rwa [le_div_iff₀ (by positivity), mul_comm s _] at hsC
  have hrhs_lt : C * (4 * s ^ 2 + 4 * s ^ 2) < (2 / 25 : ℝ) * s := by
    have h1 : C * (4 * s ^ 2 + 4 * s ^ 2) = (8 * C * s) * s := by ring
    have h2 : 8 * C * s ≤ 1 / 25 := by linarith
    have h3 : (1 / 25 : ℝ) < 2 / 25 := by norm_num
    calc C * (4 * s ^ 2 + 4 * s ^ 2)
        = (8 * C * s) * s := h1
      _ ≤ (1 / 25 : ℝ) * s := mul_le_mul_of_nonneg_right h2 hs0.le
      _ < (2 / 25 : ℝ) * s := mul_lt_mul_of_pos_right h3 hs0
  have hlt :
      C * ((4 * s ^ 2) / (1 + s ^ 2) ^ 2 + (4 * s ^ 2) / (1 + s ^ 2) ^ 2) ≤
        C * (4 * s ^ 2 + 4 * s ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add hres_le hres_le) hC.le
  exact (hlt.trans_lt hrhs_lt).trans_le hgap

/-- Standing-hypothesis non-vacuity for the refuted class-wise Lemma 2 / Theorem 1 setup on
$d = 2, K = 2$: there exist linearly independent unit-sphere class blocks and distinct nontrivial
rank-1 orthogonal projections satisfying every structural assumption jointly. -/
theorem lemma2_and_theorem1_hypotheses_nonvacuous :
    ∃ (Z_k : (k : Fin 2) → Matrix (Fin 2) (Fin 1) ℝ)
      (P_k : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ k j, ∑ r : Fin 2, (Z_k k r j) ^ 2 = 1) ∧
      (∀ k, (P_k k).IsSymm ∧ IsIdempotentElem (P_k k)) ∧
      P_k 0 ≠ 0 ∧ P_k 0 ≠ 1 ∧ P_k 1 ≠ P_k 0 ∧ Z_k 0 ≠ Z_k 1 := by
  let Z0 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun r _ ↦ if r = 0 then 1 else 0
  let Z1 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun r _ ↦ if r = 0 then 0 else 1
  let u1 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun r _ ↦ if r = 0 then 3 / 5 else 4 / 5
  let Z_k : (k : Fin 2) → Matrix (Fin 2) (Fin 1) ℝ := fun k ↦ if k = 0 then Z0 else Z1
  let P_k : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k ↦ if k = 0 then finTwoRankOneProj else u1 * u1ᵀ
  refine ⟨Z_k, P_k, fun k j ↦ by
    fin_cases j; fin_cases k <;> simp [Z_k, Z0, Z1, Fin.sum_univ_two],
    fun k ↦ by
      fin_cases k
      · exact isOrthogonalProjMatrix_finTwoRankOneProj.1
      · exact isOrthogonalProjMatrix_rankOneCol u1 (by simp [u1, Fin.sum_univ_two]; norm_num),
    isOrthogonalProjMatrix_finTwoRankOneProj.2.1,
    isOrthogonalProjMatrix_finTwoRankOneProj.2.2, ?_, ?_⟩
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [P_k, finTwoRankOneProj, u1, Matrix.mul_apply] at h01
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [Z_k, Z0, Z1] at h00

/-! ### 5. Sound Class-Wise $O(\sqrt{\varepsilon_i})$ Perturbation Bound -/

private theorem norm_sq_inv_one_add_posSemidef_mulVec_le {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (v : Fin d → ℝ) :
    ((1 + S)⁻¹ *ᵥ v) ⬝ᵥ ((1 + S)⁻¹ *ᵥ v) ≤ v ⬝ᵥ v := by
  let x : Fin d → ℝ := (1 + S)⁻¹ *ᵥ v
  have h1S : (1 + S).PosDef := Matrix.PosDef.one.add_posSemidef hS
  have hinv : (1 + S) * (1 + S)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (1 + S) (isUnit_iff_ne_zero.mpr h1S.det_pos.ne')
  have hvx : v = x + S *ᵥ x := by
    calc v = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = ((1 + S) * (1 + S)⁻¹) *ᵥ v := by rw [hinv]
      _ = (1 + S) *ᵥ x := by rw [Matrix.mulVec_mulVec]
      _ = x + S *ᵥ x := by rw [Matrix.add_mulVec, Matrix.one_mulVec]
  have hdiff : v ⬝ᵥ v - x ⬝ᵥ x =
      2 * (x ⬝ᵥ (S *ᵥ x)) + (S *ᵥ x) ⬝ᵥ (S *ᵥ x) := by
    conv_lhs => rw [hvx]
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm x (S *ᵥ x)]
    ring
  have hxSx : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by simpa using hS.dotProduct_mulVec_nonneg x
  have hSxSx : 0 ≤ (S *ᵥ x) ⬝ᵥ (S *ᵥ x) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((S *ᵥ x) i)
  linarith

private theorem abs_trace_transpose_mul_inv_one_add_mul_le {d : ℕ} {ι : Type*} [Fintype ι]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (C D : Matrix (Fin d) ι ℝ) :
    |(Cᵀ * (1 + S)⁻¹ * D).trace| ≤ ‖C‖ * ‖D‖ := by
  classical
  have htr : (Cᵀ * (1 + S)⁻¹ * D).trace =
      ∑ j : ι, ∑ r : Fin d, C r j * ((1 + S)⁻¹ *ᵥ (fun s ↦ D s j)) r := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hcol_le : ∀ j : ι,
      |∑ r : Fin d, C r j * ((1 + S)⁻¹ *ᵥ (fun s ↦ D s j)) r| ≤
        Real.sqrt (∑ r : Fin d, (C r j) ^ 2) * Real.sqrt (∑ r : Fin d, (D r j) ^ 2) := by
    intro j
    let v : Fin d → ℝ := fun r ↦ D r j
    let x : Fin d → ℝ := (1 + S)⁻¹ *ᵥ v
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun r ↦ |C r j|) (fun r ↦ |x r|)
    have hxv : ∑ r : Fin d, (x r) ^ 2 ≤ ∑ r : Fin d, (v r) ^ 2 := by
      simpa [dotProduct, sq] using norm_sq_inv_one_add_posSemidef_mulVec_le hS v
    have habs : |∑ r : Fin d, C r j * x r| ≤ ∑ r : Fin d, |C r j| * |x r| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun r _ ↦ abs_mul _ _)
    have hsq :
        (∑ r : Fin d, |C r j| * |x r|) ^ 2 ≤
          (∑ r : Fin d, (C r j) ^ 2) * (∑ r : Fin d, (D r j) ^ 2) := by
      calc (∑ r : Fin d, |C r j| * |x r|) ^ 2
          ≤ (∑ r : Fin d, |C r j| ^ 2) * (∑ r : Fin d, |x r| ^ 2) := hcs
        _ = (∑ r : Fin d, (C r j) ^ 2) * (∑ r : Fin d, (x r) ^ 2) := by
            simp only [sq_abs]
        _ ≤ (∑ r : Fin d, (C r j) ^ 2) * (∑ r : Fin d, (v r) ^ 2) :=
            mul_le_mul_of_nonneg_left hxv (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact habs.trans ((Real.le_sqrt_of_sq_le hsq).trans_eq
      (Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _))
  have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun j ↦ Real.sqrt (∑ r : Fin d, (C r j) ^ 2))
    (fun j ↦ Real.sqrt (∑ r : Fin d, (D r j) ^ 2))
  have hCnorm : ‖C‖ = Real.sqrt (∑ j : ι, ∑ r : Fin d, (C r j) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg C), Matrix.frobenius_norm_sq_eq_sum, Finset.sum_comm]
  have hDnorm : ‖D‖ = Real.sqrt (∑ j : ι, ∑ r : Fin d, (D r j) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg D), Matrix.frobenius_norm_sq_eq_sum, Finset.sum_comm]
  have hsq2 :
      (∑ j : ι, Real.sqrt (∑ r : Fin d, (C r j) ^ 2) *
          Real.sqrt (∑ r : Fin d, (D r j) ^ 2)) ^ 2 ≤
        (∑ j : ι, ∑ r : Fin d, (C r j) ^ 2) * (∑ j : ι, ∑ r : Fin d, (D r j) ^ 2) := by
    calc (∑ j : ι, Real.sqrt (∑ r : Fin d, (C r j) ^ 2) *
            Real.sqrt (∑ r : Fin d, (D r j) ^ 2)) ^ 2
        ≤ (∑ j : ι, Real.sqrt (∑ r : Fin d, (C r j) ^ 2) ^ 2) *
            (∑ j : ι, Real.sqrt (∑ r : Fin d, (D r j) ^ 2) ^ 2) := hcs2
      _ = (∑ j : ι, ∑ r : Fin d, (C r j) ^ 2) *
            (∑ j : ι, ∑ r : Fin d, (D r j) ^ 2) := by
          simp [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  calc |(Cᵀ * (1 + S)⁻¹ * D).trace|
      ≤ ∑ j : ι, |∑ r : Fin d, C r j * ((1 + S)⁻¹ *ᵥ (fun s ↦ D s j)) r| := by
        rw [htr]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : ι, Real.sqrt (∑ r : Fin d, (C r j) ^ 2) *
          Real.sqrt (∑ r : Fin d, (D r j) ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ hcol_le j
    _ ≤ Real.sqrt (∑ j : ι, ∑ r : Fin d, (C r j) ^ 2) *
          Real.sqrt (∑ j : ι, ∑ r : Fin d, (D r j) ^ 2) :=
        (Real.le_sqrt_of_sq_le hsq2).trans_eq
          (Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
    _ = ‖C‖ * ‖D‖ := by rw [hCnorm, hDnorm]

private theorem log_det_one_add_sub_le_of_norm {d : ℕ} {ι : Type*} [Fintype ι]
    {α : ℝ} (hα : 0 ≤ α) (X Y : Matrix (Fin d) ι ℝ) :
    Real.log (1 + α • (X * Xᵀ)).det - Real.log (1 + α • (Y * Yᵀ)).det ≤
      α * (2 * ‖Y‖ * ‖X - Y‖ + ‖X - Y‖ ^ 2) := by
  classical
  have hpsd_Y : (α • (Y * Yᵀ)).PosSemidef := by
    have hconj : Yᴴ = Yᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
    exact (hconj ▸ Y.posSemidef_self_mul_conjTranspose).smul hα
  have hpsd_X : (α • (X * Xᵀ)).PosSemidef := by
    have hconj : Xᴴ = Xᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
    exact (hconj ▸ X.posSemidef_self_mul_conjTranspose).smul hα
  let M₁ : Matrix (Fin d) (Fin d) ℝ := 1 + α • (Y * Yᵀ)
  let M₂ : Matrix (Fin d) (Fin d) ℝ := 1 + α • (X * Xᵀ)
  have hM₁ : M₁.PosDef := Matrix.PosDef.one.add_posSemidef hpsd_Y
  have hM₂ : M₂.PosDef := Matrix.PosDef.one.add_posSemidef hpsd_X
  let Δ : Matrix (Fin d) ι ℝ := X - Y
  have hXX : X * Xᵀ - Y * Yᵀ = Δ * Yᵀ + Y * Δᵀ + Δ * Δᵀ := by
    have hX : X = Y + Δ := by dsimp only [Δ]; abel
    calc X * Xᵀ - Y * Yᵀ
        = (Y + Δ) * (Y + Δ)ᵀ - Y * Yᵀ := by rw [← hX]
      _ = (Y + Δ) * (Yᵀ + Δᵀ) - Y * Yᵀ := by rw [Matrix.transpose_add]
      _ = Y * Yᵀ + Y * Δᵀ + (Δ * Yᵀ + Δ * Δᵀ) - Y * Yᵀ := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      _ = Δ * Yᵀ + Y * Δᵀ + Δ * Δᵀ := by abel
  have hsub : M₂ - M₁ = α • (Δ * Yᵀ + Y * Δᵀ + Δ * Δᵀ) := by
    dsimp only [M₁, M₂]
    rw [add_sub_add_left_eq_sub, ← smul_sub, hXX]
  have htr : (M₁⁻¹ * (M₂ - M₁)).trace ≤ α * (2 * ‖Y‖ * ‖Δ‖ + ‖Δ‖ ^ 2) := by
    rw [hsub, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ hα
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add]
    have h1 : (M₁⁻¹ * (Δ * Yᵀ)).trace ≤ ‖Y‖ * ‖Δ‖ := by
      have hcyc : (M₁⁻¹ * (Δ * Yᵀ)).trace = (Yᵀ * M₁⁻¹ * Δ).trace := by
        rw [Matrix.trace_mul_comm M₁⁻¹, Matrix.mul_assoc, Matrix.trace_mul_comm Δ]
      rw [hcyc]
      exact (le_abs_self _).trans (abs_trace_transpose_mul_inv_one_add_mul_le hpsd_Y Y Δ)
    have h2 : (M₁⁻¹ * (Y * Δᵀ)).trace ≤ ‖Δ‖ * ‖Y‖ := by
      have hcyc : (M₁⁻¹ * (Y * Δᵀ)).trace = (Δᵀ * M₁⁻¹ * Y).trace := by
        rw [Matrix.trace_mul_comm M₁⁻¹, Matrix.mul_assoc, Matrix.trace_mul_comm Y]
      rw [hcyc]
      exact (le_abs_self _).trans (abs_trace_transpose_mul_inv_one_add_mul_le hpsd_Y Δ Y)
    have h3 : (M₁⁻¹ * (Δ * Δᵀ)).trace ≤ ‖Δ‖ ^ 2 := by
      have hcyc : (M₁⁻¹ * (Δ * Δᵀ)).trace = (Δᵀ * M₁⁻¹ * Δ).trace := by
        rw [Matrix.trace_mul_comm M₁⁻¹, Matrix.mul_assoc, Matrix.trace_mul_comm Δ]
      rw [hcyc, sq]
      exact (le_abs_self _).trans (abs_trace_transpose_mul_inv_one_add_mul_le hpsd_Y Δ Δ)
    linarith
  have hlog := Matrix.log_det_le_add_trace_mul_sub hM₁ hM₂
  linarith

private theorem frobenius_norm_blockProjected_le {d K : ℕ} {m_k : Fin K → ℕ}
    {P_k : Fin K → Matrix (Fin d) (Fin d) ℝ}
    (hP : ∀ k, (P_k k).IsSymm ∧ IsIdempotentElem (P_k k))
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) :
    ‖blockProjectedFeatures P_k Z_k‖ ≤ ‖Matrix.sigmaFromCols Z_k‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Matrix.frobenius_norm_sq_eq_sum, Matrix.frobenius_norm_sq_eq_sum]
  simp_rw [Fintype.sum_sigma]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simp only [blockProjectedFeatures_apply, Matrix.sigmaFromCols_apply]
  have hgram : ‖P_k k * Z_k k‖ ^ 2 + ‖(1 - P_k k) * Z_k k‖ ^ 2 = ‖Z_k k‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_trace_mul_transpose_real,
      Matrix.frobenius_norm_sq_eq_trace_mul_transpose_real,
      Matrix.frobenius_norm_sq_eq_trace_mul_transpose_real,
      Matrix.trace_mul_comm (P_k k * Z_k k),
      Matrix.trace_mul_comm ((1 - P_k k) * Z_k k),
      Matrix.trace_mul_comm (Z_k k), ← Matrix.trace_add,
      ← transpose_mul_self_eq_projected_add_residual (hP k) (Z_k k)]
  have hle : ‖P_k k * Z_k k‖ ^ 2 ≤ ‖Z_k k‖ ^ 2 := by linarith [sq_nonneg ‖(1 - P_k k) * Z_k k‖]
  rwa [Matrix.frobenius_norm_sq_eq_sum, Matrix.frobenius_norm_sq_eq_sum] at hle

/-- **Sound whole-space coding-rate perturbation bound for heterogeneous per-class projections**:
for arbitrary per-class orthogonal projections $\{\bm{P}_{i,k}\}_{k=1}^K$ and
$\bm{Z}_i^P = [\bm{P}_{i,1}\bm{Z}_{i,1}, \dots, \bm{P}_{i,K}\bm{Z}_{i,K}]$ with
$\varepsilon_i = \sum_{k=1}^K \varepsilon_{i,k}$,
$$\big|R(\bm{Z}_i, \epsilon) - R(\bm{Z}_i^P, \epsilon)\big| \le
\frac{d}{m_i\epsilon^2}\|\bm{Z}_i\|_F\sqrt{\varepsilon_i} +
\frac{d}{2 m_i\epsilon^2}\varepsilon_i.$$ -/
theorem codingRate_blockProjected_abs_sub_le_sqrt {d K : ℕ} {m_k : Fin K → ℕ}
    {P_k : Fin K → Matrix (Fin d) (Fin d) ℝ}
    (hP : ∀ k, (P_k k).IsSymm ∧ IsIdempotentElem (P_k k))
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) (ε : ℝ) :
    |codingRate (Matrix.sigmaFromCols Z_k) ε - codingRate (blockProjectedFeatures P_k Z_k) ε| ≤
      codingScale d (∑ j : Fin K, (m_k j : ℝ)) ε * ‖Matrix.sigmaFromCols Z_k‖ *
          Real.sqrt (blockProjResidualEnergy P_k Z_k) +
        (1 / 2 : ℝ) * codingScale d (∑ j : Fin K, (m_k j : ℝ)) ε *
          blockProjResidualEnergy P_k Z_k := by
  classical
  set Z := Matrix.sigmaFromCols Z_k
  set ZP := blockProjectedFeatures P_k Z_k
  set m : ℝ := ∑ j : Fin K, (m_k j : ℝ)
  set α := codingScale d m ε
  have hm : 0 ≤ m := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hα : 0 ≤ α := codingScale_nonneg d hm ε
  have hdiff_norm : ‖Z - ZP‖ = Real.sqrt (blockProjResidualEnergy P_k Z_k) := by
    rw [← frobenius_norm_sq_sigmaFromCols_sub_blockProjected P_k Z_k, Real.sqrt_sq (norm_nonneg _)]
  have hdiff_norm_sq : ‖Z - ZP‖ ^ 2 = blockProjResidualEnergy P_k Z_k :=
    frobenius_norm_sq_sigmaFromCols_sub_blockProjected P_k Z_k
  have hle_norm : ‖ZP‖ ≤ ‖Z‖ := frobenius_norm_blockProjected_le hP Z_k
  have hupper1 :
      Real.log (1 + α • (Z * Zᵀ)).det - Real.log (1 + α • (ZP * ZPᵀ)).det ≤
        α * (2 * ‖Z‖ * ‖Z - ZP‖ + ‖Z - ZP‖ ^ 2) := by
    refine (log_det_one_add_sub_le_of_norm hα Z ZP).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hα
    nlinarith [norm_nonneg (Z - ZP)]
  have hupper2 :
      Real.log (1 + α • (ZP * ZPᵀ)).det - Real.log (1 + α • (Z * Zᵀ)).det ≤
        α * (2 * ‖Z‖ * ‖Z - ZP‖ + ‖Z - ZP‖ ^ 2) := by
    simpa only [norm_sub_rev ZP Z] using log_det_one_add_sub_le_of_norm hα ZP Z
  have hcard : (Fintype.card (Σ k : Fin K, Fin (m_k k)) : ℝ) = m := card_sigma_fin_eq_sum m_k
  have hb1 :
      (1 / 2 : ℝ) * Real.log (1 + α • (Z * Zᵀ)).det -
          (1 / 2 : ℝ) * Real.log (1 + α • (ZP * ZPᵀ)).det ≤
        α * ‖Z‖ * Real.sqrt (blockProjResidualEnergy P_k Z_k) +
          (1 / 2 : ℝ) * α * blockProjResidualEnergy P_k Z_k := by
    rw [hdiff_norm_sq, hdiff_norm] at hupper1
    linarith [hupper1]
  have hb2 :
      (1 / 2 : ℝ) * Real.log (1 + α • (ZP * ZPᵀ)).det -
          (1 / 2 : ℝ) * Real.log (1 + α • (Z * Zᵀ)).det ≤
        α * ‖Z‖ * Real.sqrt (blockProjResidualEnergy P_k Z_k) +
          (1 / 2 : ℝ) * α * blockProjResidualEnergy P_k Z_k := by
    rw [hdiff_norm_sq, hdiff_norm] at hupper2
    linarith [hupper2]
  change |codingRate Z ε - codingRate ZP ε| ≤ _
  rw [codingRate_eq_half_log_det_codingMatrix, codingRate_eq_half_log_det_codingMatrix,
    codingMatrix_def, codingMatrix_def, hcard]
  change |(1 / 2 : ℝ) * Real.log (1 + α • (Z * Zᵀ)).det -
      (1 / 2 : ℝ) * Real.log (1 + α • (ZP * ZPᵀ)).det| ≤ _
  rw [abs_le]
  constructor <;> linarith

/-- **Sound $\text{MCR}^2$ perturbation bound for heterogeneous per-class projections**:
for arbitrary per-class orthogonal projections $\{\bm{P}_{i,k}\}_{k=1}^K$ and
$\varepsilon_i = \sum_{k=1}^K \varepsilon_{i,k}$,
$$\big|\mathcal{M}(\bm{Z}_i) - \mathcal{M}(\bm{Z}_i^P)\big| \le
\frac{d}{m_i\epsilon^2}\|\bm{Z}_i\|_F\sqrt{\varepsilon_i} +
\frac{d}{m_i\epsilon^2}\varepsilon_i.$$ -/
theorem mcr2_blockProjected_abs_sub_le_sqrt {d K : ℕ} {m_k : Fin K → ℕ}
    {P_k : Fin K → Matrix (Fin d) (Fin d) ℝ}
    (hP : ∀ k, (P_k k).IsSymm ∧ IsIdempotentElem (P_k k))
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) (ε : ℝ) :
    |mcr2Objective (Matrix.sigmaFromCols Z_k) ε (classMembershipMatrix m_k) -
        mcr2Objective (blockProjectedFeatures P_k Z_k) ε (classMembershipMatrix m_k)| ≤
      codingScale d (∑ j : Fin K, (m_k j : ℝ)) ε * ‖Matrix.sigmaFromCols Z_k‖ *
          Real.sqrt (blockProjResidualEnergy P_k Z_k) +
        codingScale d (∑ j : Fin K, (m_k j : ℝ)) ε * blockProjResidualEnergy P_k Z_k := by
  rw [mcr2Objective_eq_blockMcr2Objective, blockProjectedFeatures_def,
    mcr2Objective_eq_blockMcr2Objective, blockMcr2Objective_def, blockMcr2Objective_def,
    ← blockProjectedFeatures_def P_k Z_k]
  have hR := codingRate_blockProjected_abs_sub_le_sqrt hP Z_k ε
  have hRc_nonneg :
      0 ≤ blockClassCodingRate Z_k ε - blockClassCodingRate (fun k ↦ P_k k * Z_k k) ε :=
    sub_nonneg.mpr (lemma2_blockClassCodingRate_projected_le hP Z_k ε)
  have hRc_le := blockClassCodingRate_sub_projected_le_half hP Z_k ε
  rw [← Finset.mul_sum, ← blockProjResidualEnergy_def] at hRc_le
  have hRc_abs :
      |blockClassCodingRate Z_k ε - blockClassCodingRate (fun k ↦ P_k k * Z_k k) ε| ≤
        (1 / 2 : ℝ) * codingScale d (∑ j : Fin K, (m_k j : ℝ)) ε *
          blockProjResidualEnergy P_k Z_k :=
    (abs_of_nonneg hRc_nonneg).trans_le hRc_le
  have hcomb :
      |(codingRate (Matrix.sigmaFromCols Z_k) ε - blockClassCodingRate Z_k ε) -
          (codingRate (blockProjectedFeatures P_k Z_k) ε -
            blockClassCodingRate (fun k ↦ P_k k * Z_k k) ε)| ≤
        |codingRate (Matrix.sigmaFromCols Z_k) ε -
            codingRate (blockProjectedFeatures P_k Z_k) ε| +
          |blockClassCodingRate Z_k ε - blockClassCodingRate (fun k ↦ P_k k * Z_k k) ε| := by
    have hrew :
        (codingRate (Matrix.sigmaFromCols Z_k) ε - blockClassCodingRate Z_k ε) -
            (codingRate (blockProjectedFeatures P_k Z_k) ε -
              blockClassCodingRate (fun k ↦ P_k k * Z_k k) ε) =
          (codingRate (Matrix.sigmaFromCols Z_k) ε -
              codingRate (blockProjectedFeatures P_k Z_k) ε) -
            (blockClassCodingRate Z_k ε - blockClassCodingRate (fun k ↦ P_k k * Z_k k) ε) := by
      ring
    rw [hrew]
    exact abs_sub _ _
  linarith

/-- Specialization of `mcr2_blockProjected_abs_sub_le_sqrt` under the feature normalization
constraint $\|\bm{Z}_{i,k}\|_F^2 = m_{i,k}$ (Equation (5), `Full.tex:175`), where
$\|\bm{Z}_i\|_F = \sqrt{m_i}$. -/
theorem mcr2_blockProjected_abs_sub_le_sqrt_of_normalized {d K : ℕ} {m_k : Fin K → ℕ}
    {P_k : Fin K → Matrix (Fin d) (Fin d) ℝ}
    (hP : ∀ k, (P_k k).IsSymm ∧ IsIdempotentElem (P_k k))
    {Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ}
    (hnorm : ∀ k : Fin K, ‖Z_k k‖ ^ 2 = (m_k k : ℝ)) (ε : ℝ) :
    |mcr2Objective (Matrix.sigmaFromCols Z_k) ε (classMembershipMatrix m_k) -
        mcr2Objective (blockProjectedFeatures P_k Z_k) ε (classMembershipMatrix m_k)| ≤
      codingScale d (∑ j : Fin K, (m_k j : ℝ)) ε *
          Real.sqrt (∑ j : Fin K, (m_k j : ℝ)) *
          Real.sqrt (blockProjResidualEnergy P_k Z_k) +
        codingScale d (∑ j : Fin K, (m_k j : ℝ)) ε * blockProjResidualEnergy P_k Z_k := by
  have hZnorm : ‖Matrix.sigmaFromCols Z_k‖ = Real.sqrt (∑ j : Fin K, (m_k j : ℝ)) := by
    rw [← Real.sqrt_sq (norm_nonneg _), Matrix.frobenius_norm_sq_eq_sum]
    simp_rw [Fintype.sum_sigma]
    rw [Finset.sum_comm]
    simp only [Matrix.sigmaFromCols_apply]
    have hsum : ∑ k : Fin K, ∑ r : Fin d, ∑ j : Fin (m_k k), (Z_k k r j) ^ 2 =
        ∑ k : Fin K, (m_k k : ℝ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Matrix.frobenius_norm_sq_eq_sum, hnorm k]
    rw [hsum]
  simpa only [hZnorm] using mcr2_blockProjected_abs_sub_le_sqrt hP Z_k ε

/-! ### 6. Concrete Two-Dimensional Non-Vacuity Witness for Uniform Theorem 1 -/

/-- Concrete non-vacuity verification of Lemma 2 and uniform Theorem 1 on $d = 2, K = 2$ with
rank-1 orthogonal projection `finTwoRankOneProj` and non-zero class feature blocks. -/
theorem theorem1_nonvacuity_finTwo :
    let P := finTwoRankOneProj
    let Z_k : (k : Fin 2) → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ !![1; 1]
    let Z := Matrix.sigmaFromCols Z_k
    (P.IsSymm ∧ IsIdempotentElem P) ∧
      projResidualEnergy P Z = 2 ∧
      codingRate (P * Z) 1 ≤ codingRate Z 1 ∧
      |blockMcr2Objective Z_k 1 - blockMcr2Objective (fun k ↦ P * Z_k k) 1| ≤
        codingScale 2 (∑ _j : Fin 2, (1 : ℝ)) 1 * projResidualEnergy P Z +
          ∑ k : Fin 2,
            codingScale 2 (∑ _j : Fin 2, (1 : ℝ)) 1 * projResidualEnergy P (Z_k k) := by
  intro P Z_k Z
  have hP : P.IsSymm ∧ IsIdempotentElem P := isOrthogonalProjMatrix_finTwoRankOneProj.1
  have hres : projResidualEnergy P Z = 2 := by
    rw [projResidualEnergy_eq_trace_one_sub_mul hP]
    simp [Z, P, finTwoRankOneProj, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Z_k]
  exact ⟨hP, hres, lemma2_codingRate_projected_le hP Z 1,
    by simpa [Z] using theorem1_mcr2_projection_bound_uniform hP Z_k 1⟩

end Papers.arxiv_2511_08707
