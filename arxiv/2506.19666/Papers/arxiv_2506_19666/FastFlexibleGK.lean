module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eva Mikušová and Iveta Hnětynková,
   "Fast Flexible LSQR with a Hybrid Variant for Efficient Large-Scale Regularization",
   arXiv:2506.19666 (2025-06-24), https://arxiv.org/abs/2506.19666. Original paper
   copyright (c) 2025 Eva Mikušová and Iveta Hnětynková, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GolubKahan
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.PosDef

/-!
# Fast Flexible Golub–Kahan Bidiagonalization: Recurrence and Factorizations

Formalization of the Fast Flexible Golub–Kahan (FFGK) bidiagonalization recurrence with
iteration-dependent symmetric positive-definite preconditioners, its basis and coefficient
matrices, left orthonormality, and matrix factorizations from Section 3.1 of Eva Mikušová and
Iveta Hnětynková, "Fast Flexible LSQR with a Hybrid Variant for Efficient Large-Scale
Regularization" (`arXiv:2506.19666v1`).

Given $A \in \mathbb{R}^{m \times n}$, $b \in \mathbb{R}^m$, $x_0 \in \mathbb{R}^n$, and a sequence
of symmetric positive-definite preconditioners $M_0, M_1, \dots \in \mathbb{R}^{n \times n}$
(0-based indexing: `M k` corresponds to $M_{k+1}$ in the paper), the recurrence constructs
sequences of vectors $u_k \in \mathbb{R}^m$ and $v_k, z_k \in \mathbb{R}^n$ together with scalars
$\beta_k, \alpha_k, n_{j, k} \in \mathbb{R}$ via a full orthogonalization recurrence on $u_k$ and
a short 3-term recurrence on $v_k$.

## Main declarations

* `Papers.«arxiv-2506.19666».ffgkURaw`, `Papers.«arxiv-2506.19666».ffgkBeta`,
  `Papers.«arxiv-2506.19666».ffgkU`, `Papers.«arxiv-2506.19666».ffgkVRaw`,
  `Papers.«arxiv-2506.19666».ffgkAlpha`, `Papers.«arxiv-2506.19666».ffgkV`,
  `Papers.«arxiv-2506.19666».ffgkZ`, `Papers.«arxiv-2506.19666».ffgkNCoeff`:
  recursive FFGK sequences together with complete recurrence identities.
* `Papers.«arxiv-2506.19666».ffgkUMat`, `Papers.«arxiv-2506.19666».ffgkVMat`,
  `Papers.«arxiv-2506.19666».ffgkZMat`, `Papers.«arxiv-2506.19666».ffgkLMat`,
  `Papers.«arxiv-2506.19666».ffgkNMat`: assembled basis and coefficient matrices.
* `Papers.«arxiv-2506.19666».FFGKNoBreakdown`,
  `Papers.«arxiv-2506.19666».ffgkAlpha_pos_iff_vRaw_ne_zero`:
  non-breakdown predicate and positive-definiteness criterion for positive $\alpha_k$.
* `Papers.«arxiv-2506.19666».ffgkLMat_isLowerBidiagonal`,
  `Papers.«arxiv-2506.19666».ffgkNMat_isRectUpperHessenberg`,
  `Papers.«arxiv-2506.19666».ffgkU_orthonormal`,
  `Papers.«arxiv-2506.19666».ffgkUMat_isUnitaryCols`,
  `Papers.«arxiv-2506.19666».ffgkUMat_norm_toEuclideanLin`:
  structural shapes and orthonormality of $U_{k+1}$.
* `Papers.«arxiv-2506.19666».ffgk_mul_ZMat`,
  `Papers.«arxiv-2506.19666».ffgk_transpose_mul_UMat`:
  exact matrix relations $A Z_k = U_{k+1} N_{k+}$ and $A^T U_k = V_k L_k^T$.

## Source correspondence

Corresponds to `arxivSubmission.tex` (`arXiv:2506.19666v1`),
Section 3.1 (`\label{SectionFlexibleRecurrence}`):
* `\label{AlgorithmFastFlexibleRecurrence}`: `ffgkURaw`, `ffgkBeta`, `ffgkU`, `ffgkVRaw`,
  `ffgkAlpha`, `ffgkV`, `ffgkZ`, `ffgkNCoeff`, `FFGKNoBreakdown`.
* `\eqref{coefficientMatrices}`: `ffgkLMat`, `ffgkNMat`, `ffgkLMat_isLowerBidiagonal`,
  `ffgkNMat_isRectUpperHessenberg`.
* `\eqref{FLSQRdecomposition}`: `ffgk_mul_ZMat`, `ffgk_transpose_mul_UMat`,
  `ffgkU_orthonormal`, `ffgkUMat_isUnitaryCols`, `ffgkUMat_isUnitaryCols_of_le`.

-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2506_19666

section Helpers

private lemma inner_eq_dotProduct {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma inner_toEuclideanLin_eq_dotProduct_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪M.toEuclideanLin v, v⟫_ℝ = v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rw [real_inner_comm, inner_eq_dotProduct]
  rfl

private lemma posDef_inner_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    0 < ⟪M.toEuclideanLin v, v⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct_mulVec]
  have hv' : v.ofLp ≠ 0 := by
    intro h0
    apply hv
    ext i
    exact congrFun h0 i
  simpa using hM.re_dotProduct_pos hv'

private lemma toEuclideanLin_coord {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (r : Fin m) :
    (A.toEuclideanLin v) r = ∑ c : Fin n, A r c * v c := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma piLp_sum_apply {ι : Type*} {m : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin m)) (r : Fin m) :
    (∑ i ∈ s, f i) r = ∑ i ∈ s, f i r := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

private lemma toEuclideanLin_of_cols_single {m k : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin m))
    (j : Fin k) :
    (Matrix.of fun (r : Fin m) (c : Fin k) ↦ f c r).toEuclideanLin
      (EuclideanSpace.single j (1 : ℝ)) = f j := by
  ext r
  rw [toEuclideanLin_coord]
  rw [Finset.sum_eq_single j]
  · simp
  · intro c _ hcj
    simp [hcj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma toEuclideanLin_of_cols_eq_sum {m k : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin k)) :
    (Matrix.of fun (r : Fin m) (c : Fin k) ↦ f c r).toEuclideanLin y =
      ∑ j : Fin k, y j • f j := by
  ext r
  rw [toEuclideanLin_coord, piLp_sum_apply]
  simp [mul_comm]

end Helpers

/-! ### 1. Recursive Sequences -/

section Recurrence

variable {m n : ℕ}

private noncomputable def ffgkPair (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    (k : ℕ) → (Fin (k + 1) → EuclideanSpace ℝ (Fin m)) ×
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)
  | 0 =>
    let uRaw0 := b - A.toEuclideanLin x₀
    let β0 := ‖uRaw0‖
    let u0 := β0⁻¹ • uRaw0
    let vRaw0 := Aᵀ.toEuclideanLin u0
    let α0 := Real.sqrt ⟪(M 0)⁻¹.toEuclideanLin vRaw0, vRaw0⟫_ℝ
    let v0 := α0⁻¹ • vRaw0
    (fun _ ↦ u0, uRaw0, v0)
  | k + 1 =>
    let prev := ffgkPair A b x₀ M k
    let us := prev.1
    let vk := prev.2.2
    let zk := (M k)⁻¹.toEuclideanLin vk
    let uRawNext := A.toEuclideanLin zk -
      ∑ j : Fin (k + 1), ⟪A.toEuclideanLin zk, us j⟫_ℝ • us j
    let βNext := ‖uRawNext‖
    let uNext := βNext⁻¹ • uRawNext
    let vRawNext := Aᵀ.toEuclideanLin uNext - βNext • vk
    let αNext := Real.sqrt ⟪(M (k + 1))⁻¹.toEuclideanLin vRawNext, vRawNext⟫_ℝ
    let vNext := αNext⁻¹ • vRawNext
    (Fin.snoc us uNext, uRawNext, vNext)

private lemma ffgkPair_fst_castSucc (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (j : Fin (k + 1)) :
    (ffgkPair A b x₀ M (k + 1)).1 j.castSucc = (ffgkPair A b x₀ M k).1 j := by
  simp [ffgkPair]

private lemma ffgkPair_fst_eq_last (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    ∀ (k : ℕ) (j : Fin (k + 1)),
      (ffgkPair A b x₀ M k).1 j = (ffgkPair A b x₀ M j.1).1 (Fin.last j.1) := by
  intro k
  induction k with
  | zero =>
    intro j
    obtain rfl : j = 0 := Fin.eq_zero j
    rfl
  | succ k ih =>
    intro j
    refine Fin.lastCases ?_ ?_ j
    · rfl
    · intro i
      rw [ffgkPair_fst_castSucc, ih i]
      rfl

/-- Unnormalized left basis vector $u_k^{\mathrm{raw}} \in \mathbb{R}^m$ of the Fast Flexible
Golub–Kahan recurrence (0-based: $k = 0$ gives $r_0 = b - A x_0$). -/
noncomputable def ffgkURaw (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  (ffgkPair A b x₀ M k).2.1

/-- Subdiagonal normalization scalar $\beta_k = \|u_k^{\mathrm{raw}}\|$ of the Fast Flexible
Golub–Kahan recurrence (0-based: `ffgkBeta ... k` corresponds to $\beta_{k+1}$). -/
noncomputable def ffgkBeta (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  ‖ffgkURaw A b x₀ M k‖

/-- Normalized left basis vector $u_k = \beta_k^{-1} u_k^{\mathrm{raw}} \in \mathbb{R}^m$ of the
Fast Flexible Golub–Kahan recurrence (0-based: `ffgkU ... k` corresponds to $u_{k+1}$). -/
noncomputable def ffgkU (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  (ffgkPair A b x₀ M k).1 (Fin.last k)

/-- Normalized right basis vector $v_k \in \mathbb{R}^n$ of the Fast Flexible Golub–Kahan
recurrence (0-based: `ffgkV ... k` corresponds to $v_{k+1}$). -/
noncomputable def ffgkV (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (ffgkPair A b x₀ M k).2.2

/-- Unnormalized right basis vector
$v_k^{\mathrm{raw}} = A^T u_k - \beta_k v_{k-1} \in \mathbb{R}^n$ (with $v_{-1} = 0$) of the Fast
Flexible Golub–Kahan recurrence. -/
noncomputable def ffgkVRaw (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => Aᵀ.toEuclideanLin (ffgkU A b x₀ M 0)
  | k + 1 => Aᵀ.toEuclideanLin (ffgkU A b x₀ M (k + 1)) -
      ffgkBeta A b x₀ M (k + 1) • ffgkV A b x₀ M k

/-- Diagonal $M_k^{-1}$-norm scaling scalar
$\alpha_k = \sqrt{\langle M_k^{-1} v_k^{\mathrm{raw}}, v_k^{\mathrm{raw}} \rangle}$ of the Fast
Flexible Golub–Kahan recurrence (0-based: `ffgkAlpha ... k` corresponds to $\alpha_{k+1}$). -/
noncomputable def ffgkAlpha (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  Real.sqrt ⟪(M k)⁻¹.toEuclideanLin (ffgkVRaw A b x₀ M k), ffgkVRaw A b x₀ M k⟫_ℝ

/-- Preconditioned right basis vector $z_k = M_k^{-1} v_k \in \mathbb{R}^n$ of the Fast Flexible
Golub–Kahan recurrence (0-based: `ffgkZ ... k` corresponds to $z_{k+1}$). -/
noncomputable def ffgkZ (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (M k)⁻¹.toEuclideanLin (ffgkV A b x₀ M k)

/-- Orthogonalization coefficient $n_{j, k} = \langle A z_k, u_j \rangle$ in the upper Hessenberg
matrix $N_{k+}$ (0-based: `ffgkNCoeff ... j k` corresponds to $n_{j+1, k+1}$). -/
noncomputable def ffgkNCoeff (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (j k : ℕ) : ℝ :=
  ⟪A.toEuclideanLin (ffgkZ A b x₀ M k), ffgkU A b x₀ M j⟫_ℝ

variable (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
  (x₀ : EuclideanSpace ℝ (Fin n)) (M : ℕ → Matrix (Fin n) (Fin n) ℝ)

/-- Initial unnormalized left vector: $u_0^{\mathrm{raw}} = b - A x_0$. -/
@[simp, grind =] theorem ffgkURaw_zero :
    ffgkURaw A b x₀ M 0 = b - A.toEuclideanLin x₀ := by
  rfl

/-- Initial subdiagonal scalar: $\beta_0 = \|b - A x_0\|$. -/
@[simp, grind =] theorem ffgkBeta_zero :
    ffgkBeta A b x₀ M 0 = ‖b - A.toEuclideanLin x₀‖ := by
  rfl

/-- Initial normalized left vector: $u_0 = \beta_0^{-1} (b - A x_0)$. -/
theorem ffgkU_zero :
    ffgkU A b x₀ M 0 = (ffgkBeta A b x₀ M 0)⁻¹ • (b - A.toEuclideanLin x₀) := by
  rfl

/-- Initial unnormalized right vector: $v_0^{\mathrm{raw}} = A^T u_0$. -/
@[simp, grind =] theorem ffgkVRaw_zero :
    ffgkVRaw A b x₀ M 0 = Aᵀ.toEuclideanLin (ffgkU A b x₀ M 0) := by
  rfl

/-- Short 3-term recurrence for the unnormalized right vector:
$v_{k+1}^{\mathrm{raw}} = A^T u_{k+1} - \beta_{k+1} v_k$. -/
@[simp, grind =] theorem ffgkVRaw_succ (k : ℕ) :
    ffgkVRaw A b x₀ M (k + 1) =
      Aᵀ.toEuclideanLin (ffgkU A b x₀ M (k + 1)) -
        ffgkBeta A b x₀ M (k + 1) • ffgkV A b x₀ M k := by
  rfl

/-- Definitional formula for `ffgkAlpha`. -/
theorem ffgkAlpha_eq (k : ℕ) :
    ffgkAlpha A b x₀ M k =
      Real.sqrt ⟪(M k)⁻¹.toEuclideanLin (ffgkVRaw A b x₀ M k), ffgkVRaw A b x₀ M k⟫_ℝ := by
  rfl

/-- Normalization formula for `ffgkV`: $v_k = \alpha_k^{-1} v_k^{\mathrm{raw}}$. -/
theorem ffgkV_eq (k : ℕ) :
    ffgkV A b x₀ M k = (ffgkAlpha A b x₀ M k)⁻¹ • ffgkVRaw A b x₀ M k := by
  cases k with
  | zero => rfl
  | succ k =>
    simp [ffgkV, ffgkAlpha, ffgkVRaw, ffgkU, ffgkBeta, ffgkURaw, ffgkPair]

/-- Preconditioning formula for `ffgkZ`: $z_k = M_k^{-1} v_k$. -/
theorem ffgkZ_eq (k : ℕ) :
    ffgkZ A b x₀ M k = (M k)⁻¹.toEuclideanLin (ffgkV A b x₀ M k) := by
  rfl

/-- Definitional formula for `ffgkNCoeff`: $n_{j, k} = \langle A z_k, u_j \rangle$. -/
theorem ffgkNCoeff_def (j k : ℕ) :
    ffgkNCoeff A b x₀ M j k = ⟪A.toEuclideanLin (ffgkZ A b x₀ M k), ffgkU A b x₀ M j⟫_ℝ := by
  rfl

/-- Full orthogonalization recurrence for the unnormalized left vector:
$u_{k+1}^{\mathrm{raw}} = A z_k - \sum_{j=0}^{k} n_{j, k} u_j$. -/
theorem ffgkURaw_succ (k : ℕ) :
    ffgkURaw A b x₀ M (k + 1) =
      A.toEuclideanLin (ffgkZ A b x₀ M k) -
        ∑ j : Fin (k + 1), ffgkNCoeff A b x₀ M j k • ffgkU A b x₀ M j := by
  simp only [ffgkURaw, ffgkPair, ffgkNCoeff, ffgkZ, ffgkV, ffgkU]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ffgkPair_fst_eq_last A b x₀ M k j]

/-- Norm recurrence for the subdiagonal scalar: $\beta_{k+1} = \|u_{k+1}^{\mathrm{raw}}\|$. -/
theorem ffgkBeta_succ (k : ℕ) :
    ffgkBeta A b x₀ M (k + 1) = ‖ffgkURaw A b x₀ M (k + 1)‖ := by
  rfl

/-- Normalization formula for the left vector:
$u_{k+1} = \beta_{k+1}^{-1} u_{k+1}^{\mathrm{raw}}$. -/
theorem ffgkU_succ (k : ℕ) :
    ffgkU A b x₀ M (k + 1) = (ffgkBeta A b x₀ M (k + 1))⁻¹ • ffgkURaw A b x₀ M (k + 1) := by
  simp [ffgkU, ffgkBeta, ffgkURaw, ffgkPair]

/-- General normalization formula $u_k = \beta_k^{-1} u_k^{\mathrm{raw}}$ for all
$k \in \mathbb{N}$. -/
theorem ffgkU_eq (k : ℕ) :
    ffgkU A b x₀ M k = (ffgkBeta A b x₀ M k)⁻¹ • ffgkURaw A b x₀ M k := by
  cases k with
  | zero => rw [ffgkURaw_zero]; exact ffgkU_zero A b x₀ M
  | succ k => exact ffgkU_succ A b x₀ M k

/-- Every subdiagonal scalar $\beta_k$ is nonnegative. -/
theorem ffgkBeta_nonneg (k : ℕ) : 0 ≤ ffgkBeta A b x₀ M k :=
  norm_nonneg _

/-- Every diagonal scalar $\alpha_k$ is nonnegative. -/
theorem ffgkAlpha_nonneg (k : ℕ) : 0 ≤ ffgkAlpha A b x₀ M k :=
  Real.sqrt_nonneg _

/-- Scaling identity $\alpha_k v_k = v_k^{\mathrm{raw}}$ whenever $\alpha_k \neq 0$. -/
theorem ffgk_alpha_smul_v {k : ℕ} (hα : ffgkAlpha A b x₀ M k ≠ 0) :
    ffgkAlpha A b x₀ M k • ffgkV A b x₀ M k = ffgkVRaw A b x₀ M k := by
  rw [ffgkV_eq, smul_smul, mul_inv_cancel₀ hα, one_smul]

/-- Initial scaling identity $\beta_0 u_0 = b - A x_0$ whenever $\beta_0 \neq 0$. -/
theorem ffgk_beta_smul_u_zero (hβ : ffgkBeta A b x₀ M 0 ≠ 0) :
    ffgkBeta A b x₀ M 0 • ffgkU A b x₀ M 0 = b - A.toEuclideanLin x₀ := by
  rw [ffgkU_zero, smul_smul, mul_inv_cancel₀ hβ, one_smul]

/-- Step scaling identity $\beta_{k+1} u_{k+1} = u_{k+1}^{\mathrm{raw}}$ whenever
$\beta_{k+1} \neq 0$. -/
theorem ffgk_beta_smul_u_succ {k : ℕ} (hβ : ffgkBeta A b x₀ M (k + 1) ≠ 0) :
    ffgkBeta A b x₀ M (k + 1) • ffgkU A b x₀ M (k + 1) = ffgkURaw A b x₀ M (k + 1) := by
  rw [ffgkU_succ, smul_smul, mul_inv_cancel₀ hβ, one_smul]

/-- General scaling identity $\beta_k u_k = u_k^{\mathrm{raw}}$ whenever $\beta_k \neq 0$. -/
theorem ffgk_beta_smul_u {k : ℕ} (hβ : ffgkBeta A b x₀ M k ≠ 0) :
    ffgkBeta A b x₀ M k • ffgkU A b x₀ M k = ffgkURaw A b x₀ M k := by
  rw [ffgkU_eq, smul_smul, mul_inv_cancel₀ hβ, one_smul]

/-- When $M_k$ is positive definite, $\alpha_k > 0$ if and only if $v_k^{\mathrm{raw}} \neq 0$. -/
theorem ffgkAlpha_pos_iff_vRaw_ne_zero {k : ℕ} (hM : (M k).PosDef) :
    0 < ffgkAlpha A b x₀ M k ↔ ffgkVRaw A b x₀ M k ≠ 0 := by
  rw [ffgkAlpha_eq, Real.sqrt_pos]
  constructor
  · intro hpos hv0
    rw [hv0, map_zero, inner_zero_left] at hpos
    exact lt_irrefl 0 hpos
  · intro hvne
    exact posDef_inner_pos hM.inv hvne

end Recurrence

/-! ### 2. Basis and Coefficient Matrices -/

section Matrices

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
  (M : ℕ → Matrix (Fin n) (Fin n) ℝ)

/-- Matrix $U_k = [u_0, \dots, u_{k-1}] \in \mathbb{R}^{m \times k}$ of left FFGK basis vectors. -/
noncomputable def ffgkUMat (k : ℕ) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun (i : Fin m) (j : Fin k) ↦ ffgkU A b x₀ M j i

/-- Definitional expansion of `ffgkUMat`. -/
theorem ffgkUMat_def (k : ℕ) :
    ffgkUMat A b x₀ M k = Matrix.of fun (i : Fin m) (j : Fin k) ↦ ffgkU A b x₀ M j i := by
  rfl

@[simp, grind =] theorem ffgkUMat_apply (k : ℕ) (i : Fin m) (j : Fin k) :
    ffgkUMat A b x₀ M k i j = ffgkU A b x₀ M j i := by
  rfl

/-- Matrix $V_k = [v_0, \dots, v_{k-1}] \in \mathbb{R}^{n \times k}$ of right FFGK basis vectors. -/
noncomputable def ffgkVMat (k : ℕ) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun (i : Fin n) (j : Fin k) ↦ ffgkV A b x₀ M j i

/-- Definitional expansion of `ffgkVMat`. -/
theorem ffgkVMat_def (k : ℕ) :
    ffgkVMat A b x₀ M k = Matrix.of fun (i : Fin n) (j : Fin k) ↦ ffgkV A b x₀ M j i := by
  rfl

@[simp, grind =] theorem ffgkVMat_apply (k : ℕ) (i : Fin n) (j : Fin k) :
    ffgkVMat A b x₀ M k i j = ffgkV A b x₀ M j i := by
  rfl

/-- Matrix $Z_k = [z_0, \dots, z_{k-1}] \in \mathbb{R}^{n \times k}$ of preconditioned right FFGK
basis vectors $z_j = M_j^{-1} v_j$. -/
noncomputable def ffgkZMat (k : ℕ) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun (i : Fin n) (j : Fin k) ↦ ffgkZ A b x₀ M j i

/-- Definitional expansion of `ffgkZMat`. -/
theorem ffgkZMat_def (k : ℕ) :
    ffgkZMat A b x₀ M k = Matrix.of fun (i : Fin n) (j : Fin k) ↦ ffgkZ A b x₀ M j i := by
  rfl

@[simp, grind =] theorem ffgkZMat_apply (k : ℕ) (i : Fin n) (j : Fin k) :
    ffgkZMat A b x₀ M k i j = ffgkZ A b x₀ M j i := by
  rfl

/-- Lower bidiagonal coefficient matrix $L_k \in \mathbb{R}^{k \times k}$ with diagonal entries
$\alpha_0, \dots, \alpha_{k-1}$ and first subdiagonal entries $\beta_1, \dots, \beta_{k-1}$. -/
noncomputable def ffgkLMat (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.lowerBidiag (fun j : Fin k ↦ ffgkAlpha A b x₀ M j)
    (fun j : Fin (k - 1) ↦ ffgkBeta A b x₀ M ((j : ℕ) + 1))

/-- Definitional expansion of `ffgkLMat`. -/
theorem ffgkLMat_def (k : ℕ) :
    ffgkLMat A b x₀ M k =
      Matrix.lowerBidiag (fun j : Fin k ↦ ffgkAlpha A b x₀ M j)
        (fun j : Fin (k - 1) ↦ ffgkBeta A b x₀ M ((j : ℕ) + 1)) := by
  rfl

@[simp, grind =] theorem ffgkLMat_apply_self (k : ℕ) (i : Fin k) :
    ffgkLMat A b x₀ M k i i = ffgkAlpha A b x₀ M i := by
  simp [ffgkLMat]

@[simp, grind =] theorem ffgkLMat_apply_subdiag (k : ℕ) (j : Fin (k - 1)) :
    ffgkLMat A b x₀ M k ⟨(j : ℕ) + 1, by omega⟩ ⟨(j : ℕ), by omega⟩ =
      ffgkBeta A b x₀ M ((j : ℕ) + 1) := by
  simp [ffgkLMat]

/-- Rectangular $(k + 1) \times k$ upper Hessenberg coefficient matrix $N_{k+}$ with upper-triangle
entries $n_{i, j}$ for $i \le j$ and first subdiagonal entries $\beta_{j+1}$ for $i = j + 1$. -/
noncomputable def ffgkNMat (k : ℕ) : Matrix (Fin (k + 1)) (Fin k) ℝ :=
  Matrix.of fun (i : Fin (k + 1)) (j : Fin k) ↦
    if (i : ℕ) ≤ (j : ℕ) then ffgkNCoeff A b x₀ M i j
    else if (i : ℕ) = (j : ℕ) + 1 then ffgkBeta A b x₀ M ((j : ℕ) + 1)
    else 0

/-- Definitional expansion of `ffgkNMat`. -/
theorem ffgkNMat_def (k : ℕ) :
    ffgkNMat A b x₀ M k = Matrix.of fun (i : Fin (k + 1)) (j : Fin k) ↦
      if (i : ℕ) ≤ (j : ℕ) then ffgkNCoeff A b x₀ M i j
      else if (i : ℕ) = (j : ℕ) + 1 then ffgkBeta A b x₀ M ((j : ℕ) + 1)
      else 0 := by
  rfl

@[simp, grind =] theorem ffgkNMat_apply (k : ℕ) (i : Fin (k + 1)) (j : Fin k) :
    ffgkNMat A b x₀ M k i j =
      if (i : ℕ) ≤ (j : ℕ) then ffgkNCoeff A b x₀ M i j
      else if (i : ℕ) = (j : ℕ) + 1 then ffgkBeta A b x₀ M ((j : ℕ) + 1)
      else 0 := by
  rfl

/-- Applying `ffgkUMat` to the $j$-th standard basis vector yields $u_j$. -/
@[simp, grind =] theorem ffgkUMat_toEuclideanLin_single (k : ℕ) (j : Fin k) :
    (ffgkUMat A b x₀ M k).toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) =
      ffgkU A b x₀ M j :=
  toEuclideanLin_of_cols_single (ffgkU A b x₀ M) j

/-- Applying `ffgkVMat` to the $j$-th standard basis vector yields $v_j$. -/
@[simp, grind =] theorem ffgkVMat_toEuclideanLin_single (k : ℕ) (j : Fin k) :
    (ffgkVMat A b x₀ M k).toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) =
      ffgkV A b x₀ M j :=
  toEuclideanLin_of_cols_single (ffgkV A b x₀ M) j

/-- Applying `ffgkZMat` to the $j$-th standard basis vector yields $z_j$. -/
@[simp, grind =] theorem ffgkZMat_toEuclideanLin_single (k : ℕ) (j : Fin k) :
    (ffgkZMat A b x₀ M k).toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) =
      ffgkZ A b x₀ M j :=
  toEuclideanLin_of_cols_single (ffgkZ A b x₀ M) j

/-- Column linear-combination expansion of `(ffgkZMat A b x₀ M k).toEuclideanLin y`. -/
theorem ffgkZMat_toEuclideanLin_eq_sum (k : ℕ) (y : EuclideanSpace ℝ (Fin k)) :
    (ffgkZMat A b x₀ M k).toEuclideanLin y =
      ∑ j : Fin k, y j • ffgkZ A b x₀ M j :=
  toEuclideanLin_of_cols_eq_sum (ffgkZ A b x₀ M) y

/-- Column linear-combination expansion of `(ffgkUMat A b x₀ M k).toEuclideanLin y`. -/
theorem ffgkUMat_toEuclideanLin_eq_sum (k : ℕ) (y : EuclideanSpace ℝ (Fin k)) :
    (ffgkUMat A b x₀ M k).toEuclideanLin y =
      ∑ j : Fin k, y j • ffgkU A b x₀ M j :=
  toEuclideanLin_of_cols_eq_sum (ffgkU A b x₀ M) y

/-- `ffgkLMat A b x₀ M k` is lower bidiagonal. -/
theorem ffgkLMat_isLowerBidiagonal (k : ℕ) :
    (ffgkLMat A b x₀ M k).IsLowerBidiagonal :=
  Matrix.isLowerBidiagonal_lowerBidiag _ _

/-- `ffgkNMat A b x₀ M k` is rectangular upper Hessenberg. -/
theorem ffgkNMat_isRectUpperHessenberg (k : ℕ) :
    (ffgkNMat A b x₀ M k).IsRectUpperHessenberg := by
  rw [Matrix.isRectUpperHessenberg_iff]
  intro i j hij
  rw [ffgkNMat_apply]
  have h1 : ¬ (i : ℕ) ≤ (j : ℕ) := by omega
  have h2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
  simp [h1, h2]

end Matrices

/-! ### 3. Non-Breakdown Predicate -/

section NoBreakdown

variable {m n : ℕ}

/-- Non-breakdown condition through iteration $k$: $\beta_j > 0$ for all $j \le k$ and
$\alpha_j > 0$ for all $j < k$. -/
def FFGKNoBreakdown (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Prop :=
  (∀ j ≤ k, 0 < ffgkBeta A b x₀ M j) ∧ (∀ j < k, 0 < ffgkAlpha A b x₀ M j)

/-- Definitional expansion of `FFGKNoBreakdown`. -/
theorem ffgkNoBreakdown_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    FFGKNoBreakdown A b x₀ M k ↔
      (∀ j ≤ k, 0 < ffgkBeta A b x₀ M j) ∧ (∀ j < k, 0 < ffgkAlpha A b x₀ M j) := by
  rfl

@[simp, grind =] theorem ffgkNoBreakdown_iff {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {M : ℕ → Matrix (Fin n) (Fin n) ℝ} {k : ℕ} :
    FFGKNoBreakdown A b x₀ M k ↔
      (∀ j ≤ k, 0 < ffgkBeta A b x₀ M j) ∧ (∀ j < k, 0 < ffgkAlpha A b x₀ M j) := by
  rfl

/-- Monotonicity of non-breakdown: `FFGKNoBreakdown` at step $k$ implies `FFGKNoBreakdown` at
every earlier step $j \le k$. -/
theorem FFGKNoBreakdown.mono {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {M : ℕ → Matrix (Fin n) (Fin n) ℝ} {j k : ℕ}
    (h : FFGKNoBreakdown A b x₀ M k) (hjk : j ≤ k) :
    FFGKNoBreakdown A b x₀ M j :=
  ⟨fun i hi ↦ h.1 i (hi.trans hjk), fun i hi ↦ h.2 i (lt_of_lt_of_le hi hjk)⟩

/-- Positivity of `ffgkBeta` up to `k` extracted from `FFGKNoBreakdown A b x₀ M k`. -/
theorem FFGKNoBreakdown.beta_pos {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {M : ℕ → Matrix (Fin n) (Fin n) ℝ} {j k : ℕ}
    (h : FFGKNoBreakdown A b x₀ M k) (hj : j ≤ k) :
    0 < ffgkBeta A b x₀ M j :=
  h.1 j hj

/-- Positivity of `ffgkAlpha` strictly below `k` extracted from `FFGKNoBreakdown A b x₀ M k`. -/
theorem FFGKNoBreakdown.alpha_pos {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {M : ℕ → Matrix (Fin n) (Fin n) ℝ} {j k : ℕ}
    (h : FFGKNoBreakdown A b x₀ M k) (hj : j < k) :
    0 < ffgkAlpha A b x₀ M j :=
  h.2 j hj

end NoBreakdown

/-! ### 4. Orthonormality of $u_k$ and Matrix Factorizations -/

section OrthonormalityAndFactorizations

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
  (M : ℕ → Matrix (Fin n) (Fin n) ℝ)

private lemma ffgkU_norm_eq_one {k : ℕ} (hβ : 0 < ffgkBeta A b x₀ M k) :
    ‖ffgkU A b x₀ M k‖ = 1 := by
  rw [ffgkU_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hβ)]
  change (ffgkBeta A b x₀ M k)⁻¹ * ffgkBeta A b x₀ M k = 1
  exact inv_mul_cancel₀ hβ.ne'

/-- Orthonormality of the left basis vectors $u_0, \dots, u_k$ generated by Fast Flexible
Golub–Kahan whenever $\beta_j > 0$ for all $j \le k$. -/
theorem ffgkU_orthonormal {k : ℕ} (hβ : ∀ j ≤ k, 0 < ffgkBeta A b x₀ M j) :
    ∀ i ≤ k, ∀ j ≤ k, ⟪ffgkU A b x₀ M i, ffgkU A b x₀ M j⟫_ℝ = if i = j then 1 else 0 := by
  induction k with
  | zero =>
    intro i hi j hj
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    simp only [↓reduceIte, real_inner_self_eq_norm_sq, ffgkU_norm_eq_one A b x₀ M (hβ 0 le_rfl),
      one_pow]
  | succ k ih =>
    have ih' := ih (fun j hj ↦ hβ j (Nat.le_succ_of_le hj))
    have horth_last : ∀ i ≤ k, ⟪ffgkU A b x₀ M (k + 1), ffgkU A b x₀ M i⟫_ℝ = 0 := by
      intro i hi
      rw [ffgkU_succ, inner_smul_left, ffgkURaw_succ, inner_sub_left, sum_inner]
      have hsum :
          ∑ j : Fin (k + 1), ⟪ffgkNCoeff A b x₀ M j k • ffgkU A b x₀ M j,
            ffgkU A b x₀ M i⟫_ℝ = ffgkNCoeff A b x₀ M i k := by
        rw [Finset.sum_eq_single ⟨i, Nat.lt_succ_of_le hi⟩]
        · rw [inner_smul_left, ih' i hi i hi]
          simp
        · intro j _ hji
          have hne : (j : ℕ) ≠ i := fun h ↦ hji (Fin.ext h)
          rw [inner_smul_left, ih' j (Nat.lt_succ_iff.mp j.2) i hi]
          simp [hne]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hsum, ffgkNCoeff_def, sub_self, mul_zero]
    intro i hi j hj
    rcases eq_or_lt_of_le hi with rfl | hik <;> rcases eq_or_lt_of_le hj with rfl | hjk
    · simp only [↓reduceIte, real_inner_self_eq_norm_sq,
        ffgkU_norm_eq_one A b x₀ M (hβ (k + 1) le_rfl), one_pow]
    · have hne : k + 1 ≠ j := by omega
      simp only [hne, ↓reduceIte]
      exact horth_last j (Nat.lt_succ_iff.mp hjk)
    · have hne : i ≠ k + 1 := by omega
      simp only [hne, ↓reduceIte]
      rw [real_inner_comm]
      exact horth_last i (Nat.lt_succ_iff.mp hik)
    · exact ih' i (Nat.lt_succ_iff.mp hik) j (Nat.lt_succ_iff.mp hjk)

/-- The matrix $U_{k+1} \in \mathbb{R}^{m \times (k+1)}$ has orthonormal columns
(`Matrix.IsUnitaryCols`) whenever $\beta_j > 0$ for all $j \le k$. -/
theorem ffgkUMat_isUnitaryCols {k : ℕ} (hβ : ∀ j ≤ k, 0 < ffgkBeta A b x₀ M j) :
    (ffgkUMat A b x₀ M (k + 1)).IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hdot :
      ∑ r : Fin m, (ffgkUMat A b x₀ M (k + 1))ᴴ i r * ffgkUMat A b x₀ M (k + 1) r j =
        ⟪ffgkU A b x₀ M i, ffgkU A b x₀ M j⟫_ℝ := by
    rw [inner_eq_dotProduct]
    simp [dotProduct, Matrix.conjTranspose_apply]
  rw [hdot, ffgkU_orthonormal A b x₀ M hβ i (Nat.lt_succ_iff.mp i.2) j (Nat.lt_succ_iff.mp j.2)]
  by_cases hij : i = j
  · subst hij; simp
  · have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    simp [hij, hval]

/-- Every leading prefix `ffgkUMat A b x₀ M j` (`j ≤ k + 1`) has orthonormal columns whenever
$\beta_r > 0$ for all $r \le k$. -/
theorem ffgkUMat_isUnitaryCols_of_le {j k : ℕ} (hβ : ∀ r ≤ k, 0 < ffgkBeta A b x₀ M r)
    (hjk : j ≤ k + 1) :
    (ffgkUMat A b x₀ M j).IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff]
  ext r s
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hdot :
      ∑ p : Fin m, (ffgkUMat A b x₀ M j)ᴴ r p * ffgkUMat A b x₀ M j p s =
        ⟪ffgkU A b x₀ M r, ffgkU A b x₀ M s⟫_ℝ := by
    rw [inner_eq_dotProduct]
    simp [dotProduct, Matrix.conjTranspose_apply]
  rw [hdot, ffgkU_orthonormal A b x₀ M hβ r (by omega) s (by omega)]
  by_cases hrs : r = s
  · subst hrs; simp
  · have hval : (r : ℕ) ≠ (s : ℕ) := fun h ↦ hrs (Fin.ext h)
    simp [hrs, hval]

/-- The linear map of $U_{k+1}$ is a Euclidean isometry whenever $\beta_j > 0$ for all $j \le k$. -/
theorem ffgkUMat_norm_toEuclideanLin {k : ℕ} (hβ : ∀ j ≤ k, 0 < ffgkBeta A b x₀ M j)
    (w : EuclideanSpace ℝ (Fin (k + 1))) :
    ‖(ffgkUMat A b x₀ M (k + 1)).toEuclideanLin w‖ = ‖w‖ :=
  (ffgkUMat_isUnitaryCols A b x₀ M hβ).norm_toEuclideanLin w

/-- First Fast Flexible Golub–Kahan matrix relation: $A Z_k = U_{k+1} N_{k+}$ whenever
$\beta_j > 0$ for all $j \le k$. -/
theorem ffgk_mul_ZMat {k : ℕ} (hβ : ∀ j ≤ k, 0 < ffgkBeta A b x₀ M j) :
    A * ffgkZMat A b x₀ M k = ffgkUMat A b x₀ M (k + 1) * ffgkNMat A b x₀ M k := by
  ext r j
  have hrec : A.toEuclideanLin (ffgkZ A b x₀ M j) =
      ffgkBeta A b x₀ M ((j : ℕ) + 1) • ffgkU A b x₀ M ((j : ℕ) + 1) +
        ∑ i : Fin ((j : ℕ) + 1), ffgkNCoeff A b x₀ M i j • ffgkU A b x₀ M i := by
    have h1 := ffgk_beta_smul_u_succ A b x₀ M (hβ ((j : ℕ) + 1) (by omega)).ne'
    rw [h1, ffgkURaw_succ, sub_add_cancel]
  have hlhs : (A * ffgkZMat A b x₀ M k) r j = (A.toEuclideanLin (ffgkZ A b x₀ M j)) r := by
    rw [Matrix.mul_apply, toEuclideanLin_coord]
    rfl
  rw [hlhs, hrec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, piLp_sum_apply]
  rw [Matrix.mul_apply]
  have hsplit :
      ∑ i : Fin (k + 1), ffgkUMat A b x₀ M (k + 1) r i * ffgkNMat A b x₀ M k i j =
        ∑ i : Fin (k + 1), if (i : ℕ) ≤ (j : ℕ) then
          ffgkU A b x₀ M i r * ffgkNCoeff A b x₀ M i j
        else if (i : ℕ) = (j : ℕ) + 1 then
          ffgkU A b x₀ M i r * ffgkBeta A b x₀ M ((j : ℕ) + 1)
        else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ffgkUMat_apply, ffgkNMat_apply]
    split_ifs <;> simp
  rw [hsplit]
  have hle_sum :
      ∑ i : Fin (k + 1), (if (i : ℕ) ≤ (j : ℕ) then
          ffgkU A b x₀ M i r * ffgkNCoeff A b x₀ M i j
        else if (i : ℕ) = (j : ℕ) + 1 then
          ffgkU A b x₀ M i r * ffgkBeta A b x₀ M ((j : ℕ) + 1)
        else 0) =
        (∑ i : Fin (k + 1), if (i : ℕ) ≤ (j : ℕ) then
          ffgkU A b x₀ M i r * ffgkNCoeff A b x₀ M i j else 0) +
        (∑ i : Fin (k + 1), if (i : ℕ) = (j : ℕ) + 1 then
          ffgkU A b x₀ M i r * ffgkBeta A b x₀ M ((j : ℕ) + 1) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : (i : ℕ) ≤ (j : ℕ)
    · have h2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
      simp [h1, h2]
    · by_cases h2 : (i : ℕ) = (j : ℕ) + 1 <;> simp [h1, h2]
  rw [hle_sum]
  rw [add_comm (ffgkBeta A b x₀ M ((j : ℕ) + 1) * ffgkU A b x₀ M ((j : ℕ) + 1) r)]
  congr 1
  · refine Finset.sum_of_injOn (Fin.castLE (by omega : (j : ℕ) + 1 ≤ k + 1))
      (fun a _ b _ hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i _ hi ↦ ?_)
      (fun i _ ↦ ?_)
    · have hnot : ¬ (i : ℕ) ≤ (j : ℕ) := by
        intro hle
        exact hi ⟨⟨i.1, Nat.lt_succ_of_le hle⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [hnot]
    · simp [Nat.lt_succ_iff.mp i.2, mul_comm]
  · symm
    rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, by omega⟩]
    · simp [mul_comm]
    · intro i _ hi
      have hne : (i : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hi (Fin.ext h)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Second Fast Flexible Golub–Kahan matrix relation: $A^T U_k = V_k L_k^T$ whenever
$\alpha_j > 0$ for all $j < k$. -/
theorem ffgk_transpose_mul_UMat {k : ℕ} (hα : ∀ j < k, 0 < ffgkAlpha A b x₀ M j) :
    Aᵀ * ffgkUMat A b x₀ M k = ffgkVMat A b x₀ M k * (ffgkLMat A b x₀ M k)ᵀ := by
  ext r j
  have hlhs : (Aᵀ * ffgkUMat A b x₀ M k) r j = (Aᵀ.toEuclideanLin (ffgkU A b x₀ M j)) r := by
    rw [Matrix.mul_apply, toEuclideanLin_coord]
    rfl
  rw [hlhs, Matrix.mul_apply]
  rcases j with ⟨jval, hj⟩
  cases jval with
  | zero =>
    have h0 : Aᵀ.toEuclideanLin (ffgkU A b x₀ M 0) =
        ffgkAlpha A b x₀ M 0 • ffgkV A b x₀ M 0 := by
      rw [ffgk_alpha_smul_v A b x₀ M (hα 0 hj).ne', ffgkVRaw_zero]
    rw [h0, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨0, hj⟩]
    · simp [mul_comm]
    · intro i _ hi
      have hne : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
      rw [Matrix.transpose_apply, ffgkLMat_def,
        Matrix.lowerBidiag_apply_ne _ _ ⟨hne.symm, by dsimp; omega⟩, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  | succ p =>
    have hp : Aᵀ.toEuclideanLin (ffgkU A b x₀ M (p + 1)) =
        ffgkAlpha A b x₀ M (p + 1) • ffgkV A b x₀ M (p + 1) +
          ffgkBeta A b x₀ M (p + 1) • ffgkV A b x₀ M p := by
      have h1 := ffgk_alpha_smul_v A b x₀ M (hα (p + 1) hj).ne'
      rw [h1, ffgkVRaw_succ, sub_add_cancel]
    rw [hp, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    have hpair :
        (Finset.univ : Finset (Fin k)).filter
          (fun i : Fin k ↦ i = ⟨p, by omega⟩ ∨ i = ⟨p + 1, hj⟩) =
          {⟨p, by omega⟩, ⟨p + 1, hj⟩} := by
      ext i; simp
    rw [← Finset.sum_filter_of_ne
      (p := fun i : Fin k ↦ i = ⟨p, by omega⟩ ∨ i = ⟨p + 1, hj⟩)
      fun i _ hi ↦ by
        by_contra hmem
        push Not at hmem
        have h1 : (i : ℕ) ≠ p := fun h ↦ hmem.1 (Fin.ext h)
        have h2 : (i : ℕ) ≠ p + 1 := fun h ↦ hmem.2 (Fin.ext h)
        exact hi (by
          rw [Matrix.transpose_apply, ffgkLMat_def,
            Matrix.lowerBidiag_apply_ne _ _ ⟨h2.symm, by dsimp; omega⟩, mul_zero])]
    rw [hpair, Finset.sum_pair (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
    rw [Matrix.transpose_apply, Matrix.transpose_apply]
    have hsub :
        ffgkLMat A b x₀ M k ⟨p + 1, hj⟩ ⟨p, by omega⟩ = ffgkBeta A b x₀ M (p + 1) :=
      ffgkLMat_apply_subdiag A b x₀ M k ⟨p, by omega⟩
    rw [hsub, ffgkLMat_apply_self, ffgkVMat_apply, ffgkVMat_apply]
    ring

end OrthonormalityAndFactorizations

end Papers.arxiv_2506_19666
