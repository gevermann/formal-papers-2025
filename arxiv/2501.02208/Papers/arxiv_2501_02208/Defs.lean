module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Deng, Tianming Wang, "Robust
   Multi-Dimensional Scaling via Accelerated Alternating Projections", arXiv:2501.02208 (v1),
   https://arxiv.org/abs/2501.02208. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import PaperLib.Analysis.Matrix.HadamardProduct
public import PaperLib.Analysis.Matrix.SparsityNorm
public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.CompactSVD

import PaperLib.Analysis.Matrix.OperatorNormSchur
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Core Definitions and Basic Operator Lemmas for RMDS-AAP

Defines the entrywise infinity norm, matrix support, $\mu$-incoherence, $\alpha$-sparsity,
centering matrix $J$, MDS operators $\mathcal{A}$ and $\mathcal{B}$, squared Euclidean distance
matrix, hard-thresholding operator $\mathcal{T}_\xi$, rank-$r$ positive-semidefinite spectral
truncation $\mathcal{H}_r^+$, and the RMDS-AAP iteration sequences $(S^k, L^k)$, together with
Lemmas `lem:S_op`, `lem:A`, and `lem:S_infinity`.

## Main declarations

- `entryInfNorm`, `matSupport`, `IsIncoherent`, `IsAlphaSparse`
- `centeringMatrix`, `opA`, `opB`, `edmFromPoints`, `centeredMatrix`
- `hardThresh`, `psdRankTrunc`, `rmdsS`, `rmdsL`
- `spectralNorm_le_of_isAlphaSparse` (`lem:S_op`), `entryInfNorm_opA_le`, `opB_opA_eq_self`
  (`lem:A`), `matSupport_hardThresh_subset`, `entryInfNorm_hardThresh_sub_le` (`lem:S_infinity`)

## Source correspondence

- `main.tex` (arXiv:2501.02208v1):
  Section 1.1 (Problem Formulation and Assumptions), Section 2 (Algorithm 1),
  Section 4.1 (`lem:S_op`, `lem:A`, `lem:S_infinity`),
  and Appendix B (`sec:proof_A_infinity`, `sec:proof_S_infinity`).
-/

public section

namespace Papers.arxiv_2501_02208

open Matrix

/-! ### Entrywise Infinity Norm -/

section EntryInfNorm

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Entrywise $\ell_\infty$ norm $\|A\|_\infty = \max_{i,j} |A_{ij}|$ via
`Matrix.Norms.Elementwise`. -/
noncomputable def entryInfNorm (A : Matrix m n ℝ) : ℝ :=
  open scoped Matrix.Norms.Elementwise in ‖A‖

/-- Definitional expansion of `entryInfNorm`. -/
theorem entryInfNorm_def (A : Matrix m n ℝ) :
    entryInfNorm A = open scoped Matrix.Norms.Elementwise in ‖A‖ := by
  unfold entryInfNorm; rfl

/-- `entryInfNorm` is nonnegative. -/
theorem entryInfNorm_nonneg (A : Matrix m n ℝ) : 0 ≤ entryInfNorm A := by
  open scoped Matrix.Norms.Elementwise in exact norm_nonneg A

/-- `entryInfNorm` of the zero matrix is `0`. -/
@[simp]
theorem entryInfNorm_zero : entryInfNorm (0 : Matrix m n ℝ) = 0 := by
  open scoped Matrix.Norms.Elementwise in exact norm_zero

/-- `entryInfNorm A = 0` iff `A = 0`. -/
@[simp]
theorem entryInfNorm_eq_zero_iff (A : Matrix m n ℝ) : entryInfNorm A = 0 ↔ A = 0 := by
  open scoped Matrix.Norms.Elementwise in exact norm_eq_zero

/-- Negation invariance of `entryInfNorm`. -/
@[simp]
theorem entryInfNorm_neg (A : Matrix m n ℝ) : entryInfNorm (-A) = entryInfNorm A := by
  open scoped Matrix.Norms.Elementwise in exact norm_neg A

/-- Transposition invariance of `entryInfNorm`. -/
@[simp]
theorem entryInfNorm_transpose (A : Matrix m n ℝ) : entryInfNorm Aᵀ = entryInfNorm A := by
  open scoped Matrix.Norms.Elementwise in exact Matrix.norm_transpose A

/-- Scalar homogeneity of `entryInfNorm`. -/
@[simp]
theorem entryInfNorm_smul (c : ℝ) (A : Matrix m n ℝ) :
    entryInfNorm (c • A) = |c| * entryInfNorm A := by
  open scoped Matrix.Norms.Elementwise in
  simpa only [entryInfNorm_def, Real.norm_eq_abs] using norm_smul c A

/-- Triangle inequality for `entryInfNorm`. -/
theorem entryInfNorm_add_le (A B : Matrix m n ℝ) :
    entryInfNorm (A + B) ≤ entryInfNorm A + entryInfNorm B := by
  open scoped Matrix.Norms.Elementwise in exact norm_add_le A B

/-- Subtraction triangle inequality for `entryInfNorm`. -/
theorem entryInfNorm_sub_le (A B : Matrix m n ℝ) :
    entryInfNorm (A - B) ≤ entryInfNorm A + entryInfNorm B := by
  open scoped Matrix.Norms.Elementwise in exact norm_sub_le A B

/-- Symmetry of `entryInfNorm (A - B)`. -/
theorem entryInfNorm_sub_rev (A B : Matrix m n ℝ) :
    entryInfNorm (A - B) = entryInfNorm (B - A) := by
  rw [← entryInfNorm_neg, neg_sub]

/-- Entrywise bound from `entryInfNorm`. -/
theorem abs_apply_le_entryInfNorm (A : Matrix m n ℝ) (i : m) (j : n) :
    |A i j| ≤ entryInfNorm A := by
  open scoped Matrix.Norms.Elementwise in
  simpa only [entryInfNorm_def, Real.norm_eq_abs] using
    Matrix.norm_apply_le_norm A (i := i) (j := j)

/-- Characterization of `entryInfNorm A ≤ r` for `0 ≤ r`. -/
theorem entryInfNorm_le_iff {r : ℝ} (hr : 0 ≤ r) {A : Matrix m n ℝ} :
    entryInfNorm A ≤ r ↔ ∀ i j, |A i j| ≤ r := by
  open scoped Matrix.Norms.Elementwise in
  simpa only [entryInfNorm_def, Real.norm_eq_abs] using Matrix.norm_le_iff hr (A := A)

end EntryInfNorm

/-! ### Matrix Support, Incoherence, and Sparsity (`lem:S_op`) -/

section SupportAndSparsity

/-- Entrywise nonzero support $\mathrm{supp}(A) = \{(i,j) \mid A_{ij} \ne 0\}$. -/
def matSupport {m n : Type*} (A : Matrix m n ℝ) : Set (m × n) :=
  {p | A p.1 p.2 ≠ 0}

/-- Definitional expansion of `matSupport`. -/
theorem matSupport_def {m n : Type*} (A : Matrix m n ℝ) :
    matSupport A = {p | A p.1 p.2 ≠ 0} := by
  unfold matSupport; rfl

/-- Membership characterization for `matSupport`. -/
@[simp]
theorem mem_matSupport_iff {m n : Type*} (A : Matrix m n ℝ) (p : m × n) :
    p ∈ matSupport A ↔ A p.1 p.2 ≠ 0 := by
  unfold matSupport; rfl

/-- `μ`-incoherence condition $\|U^\star\|_{2,\infty} \le \sqrt{\mu r / n}$. -/
def IsIncoherent {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (μ : ℝ) : Prop :=
  U.maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n)

/-- Definitional unfolding of `IsIncoherent`. -/
theorem isIncoherent_def {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (μ : ℝ) :
    IsIncoherent U μ ↔ U.maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) := by
  unfold IsIncoherent; rfl

/-- `α`-sparsity of a symmetric matrix: at most `α * n` nonzero entries per row (and column). -/
def IsAlphaSparse {n : ℕ} (α : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  S.IsSymm ∧ ∀ i : Fin n, ((Finset.univ.filter fun j : Fin n ↦ S i j ≠ 0).card : ℝ) ≤ α * n

/-- Definitional unfolding of `IsAlphaSparse`. -/
theorem isAlphaSparse_def {n : ℕ} (α : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    IsAlphaSparse α S ↔ S.IsSymm ∧
      ∀ i : Fin n, ((Finset.univ.filter fun j : Fin n ↦ S i j ≠ 0).card : ℝ) ≤ α * n := by
  unfold IsAlphaSparse; rfl

/-- Symmetry extracted from `IsAlphaSparse`. -/
theorem IsAlphaSparse.isSymm {n : ℕ} {α : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (h : IsAlphaSparse α S) : S.IsSymm := h.1

/-- Row nonzero count bound from `IsAlphaSparse`. -/
theorem IsAlphaSparse.row_card_le {n : ℕ} {α : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (h : IsAlphaSparse α S) (i : Fin n) :
    ((Finset.univ.filter fun j : Fin n ↦ S i j ≠ 0).card : ℝ) ≤ α * n := h.2 i

/-- Column nonzero count bound from `IsAlphaSparse` (by symmetry). -/
theorem IsAlphaSparse.col_card_le {n : ℕ} {α : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (h : IsAlphaSparse α S) (j : Fin n) :
    ((Finset.univ.filter fun i : Fin n ↦ S i j ≠ 0).card : ℝ) ≤ α * n := by
  have hrow := h.2 j
  have heq : (Finset.univ.filter fun i : Fin n ↦ S i j ≠ 0) =
      (Finset.univ.filter fun i : Fin n ↦ S j i ≠ 0) := by
    ext i; simp [h.1.apply i j]
  rwa [heq]

/-- When `1 ≤ n`, `IsAlphaSparse α S` forces `0 ≤ α`. -/
theorem IsAlphaSparse.nonneg_alpha {n : ℕ} (hn : 1 ≤ n) {α : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (h : IsAlphaSparse α S) : 0 ≤ α := by
  have h0 : 0 ≤ α * (n : ℝ) := (Nat.cast_nonneg _).trans (h.2 ⟨0, hn⟩)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact nonneg_of_mul_nonneg_left h0 hn_pos

/-- Support inclusion preserves `IsAlphaSparse` for symmetric sub-support matrices. -/
theorem IsAlphaSparse.of_supp_subset {n : ℕ} {α : ℝ} {S T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsAlphaSparse α T) (hS_symm : S.IsSymm)
    (hsupp : matSupport S ⊆ matSupport T) : IsAlphaSparse α S := by
  refine ⟨hS_symm, fun i ↦ ?_⟩
  have hcard : (Finset.univ.filter fun j : Fin n ↦ S i j ≠ 0).card ≤
      (Finset.univ.filter fun j : Fin n ↦ T i j ≠ 0).card := by
    refine Finset.card_le_card fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hsupp ((mem_matSupport_iff S (i, j)).mpr hj)
  exact (Nat.cast_le.mpr hcard).trans (hT.2 i)

/-- Spectral norm bound for symmetric $\alpha$-sparse matrices: if $S \in \mathbb{S}^{n\times n}$
is $\alpha$-sparse, then $\|S\|_2 \le \alpha n \|S\|_\infty$. -/
theorem spectralNorm_le_of_isAlphaSparse {n : ℕ} {α : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsAlphaSparse α S) :
    Matrix.spectralNorm S ≤ α * n * entryInfNorm S := by
  rw [Matrix.spectralNorm_eq_l2OpNorm]
  have hschur : open scoped Matrix.Norms.L2Operator in ‖S‖ ≤ Matrix.maxRowL1Norm S :=
    Matrix.l2_opNorm_le_maxRowL1_of_isSymm hS.1
  refine hschur.trans ?_
  by_cases hn : n = 0
  · subst hn
    have h0 : Matrix.maxRowL1Norm S = 0 := by rw [Matrix.maxRowL1Norm_def]; simp
    have hS0 : S = 0 := by ext i; exact Fin.elim0 i
    simp [hS0]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hα : 0 ≤ α := hS.nonneg_alpha hn1
  have hrhs : 0 ≤ α * (n : ℝ) * entryInfNorm S :=
    mul_nonneg (mul_nonneg hα (Nat.cast_nonneg n)) (entryInfNorm_nonneg S)
  refine (Matrix.maxRowL1Norm_le_iff S).mpr ⟨hrhs, fun i ↦ ?_⟩
  rw [Matrix.rowL1Norm_def]
  simp only [Real.norm_eq_abs]
  have hsplit : ∑ j : Fin n, |S i j| =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ S i j ≠ 0), |S i j| := by
    symm
    refine Finset.sum_filter_of_ne fun j _ hne ↦ ?_
    simpa [abs_eq_zero] using hne
  rw [hsplit]
  calc ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ S i j ≠ 0), |S i j|
      ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ S i j ≠ 0), entryInfNorm S :=
        Finset.sum_le_sum fun j _ ↦ abs_apply_le_entryInfNorm S i j
    _ = ((Finset.univ.filter fun j : Fin n ↦ S i j ≠ 0).card : ℝ) * entryInfNorm S := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (α * (n : ℝ)) * entryInfNorm S :=
        mul_le_mul_of_nonneg_right (hS.2 i) (entryInfNorm_nonneg S)

end SupportAndSparsity

/-! ### Centering Matrix $J$, Operators $\mathcal{A}, \mathcal{B}$, and EDM Formulation -/

section OperatorsAndEDM

/-- Centering matrix $J = I_n - \frac{1}{n} \mathbf{1}\mathbf{1}^T$. -/
noncomputable def centeringMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (1 / (n : ℝ)) • Matrix.of fun _ _ ↦ (1 : ℝ)

/-- Definitional expansion of `centeringMatrix`. -/
theorem centeringMatrix_def (n : ℕ) :
    centeringMatrix n = 1 - (1 / (n : ℝ)) • Matrix.of fun _ _ ↦ (1 : ℝ) := by
  unfold centeringMatrix; rfl

/-- Entrywise evaluation of `centeringMatrix`. -/
@[simp]
theorem centeringMatrix_apply (n : ℕ) (i j : Fin n) :
    centeringMatrix n i j = (if i = j then 1 else 0) - 1 / (n : ℝ) := by
  simp [centeringMatrix_def, Matrix.one_apply]

/-- `centeringMatrix n` is symmetric. -/
theorem centeringMatrix_isSymm (n : ℕ) : (centeringMatrix n).IsSymm := by
  ext i j; simp [eq_comm]

/-- `centeringMatrix n` is Hermitian. -/
theorem centeringMatrix_isHermitian (n : ℕ) : (centeringMatrix n).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (centeringMatrix_isSymm n)

/-- $J \mathbf{1} = 0$ for $1 \le n$. -/
theorem centeringMatrix_mulVec_ones {n : ℕ} (hn : 1 ≤ n) :
    centeringMatrix n *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, centeringMatrix_apply, mul_one, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Pi.zero_apply]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [mul_one_div_cancel hn0, sub_self]

/-- $\mathbf{1}^T J = 0$ for $1 \le n$. -/
theorem ones_vecMul_centeringMatrix {n : ℕ} (hn : 1 ≤ n) :
    (fun _ ↦ (1 : ℝ)) ᵥ* centeringMatrix n = 0 := by
  rw [← Matrix.mulVec_transpose, (centeringMatrix_isSymm n).eq]
  exact centeringMatrix_mulVec_ones hn

/-- Idempotence $J^2 = J$ for $1 \le n$. -/
theorem centeringMatrix_mul_self {n : ℕ} (hn : 1 ≤ n) :
    centeringMatrix n * centeringMatrix n = centeringMatrix n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  ext i j
  simp only [Matrix.mul_apply, centeringMatrix_apply]
  calc ∑ k : Fin n, ((if i = k then (1 : ℝ) else 0) - 1 / n) *
        ((if k = j then (1 : ℝ) else 0) - 1 / n)
      = ∑ k : Fin n, ((if i = k then (1 : ℝ) else 0) * (if k = j then 1 else 0) -
          (1 / n) * (if i = k then 1 else 0) - (1 / n) * (if k = j then 1 else 0) +
          (1 / n) * (1 / n)) := Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (if i = j then 1 else 0) - 1 / n := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h1 : ∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * (if k = j then 1 else 0) =
            if i = j then 1 else 0 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hki; simp [hki.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        have h2 : ∑ k : Fin n, (if i = k then (1 : ℝ) else 0) = 1 := by simp
        have h3 : ∑ k : Fin n, (if k = j then (1 : ℝ) else 0) = 1 := by simp
        rw [h1, h2, h3]
        field_simp [hn0]
        ring

/-- `centeringMatrix n` is positive semidefinite for `1 ≤ n`. -/
theorem centeringMatrix_posSemidef {n : ℕ} (hn : 1 ≤ n) : (centeringMatrix n).PosSemidef := by
  have hsq : centeringMatrix n = (centeringMatrix n)ᴴ * centeringMatrix n := by
    rw [(centeringMatrix_isHermitian n).eq, centeringMatrix_mul_self hn]
  rw [hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- For `1 ≤ n`, `Matrix.spectralNorm (centeringMatrix n) ≤ 1`. -/
theorem spectralNorm_centeringMatrix_le_one {n : ℕ} (hn : 1 ≤ n) :
    Matrix.spectralNorm (centeringMatrix n) ≤ 1 := by
  rw [Matrix.spectralNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  have hproj : Matrix.toEuclideanLin (centeringMatrix n) x = x -
      ((∑ k : Fin n, x.ofLp k) / (n : ℝ)) • (WithLp.toLp 2 fun _ : Fin n ↦ (1 : ℝ)) := by
    apply WithLp.ofLp_injective 2
    ext i
    simp [Matrix.mulVec, dotProduct, centeringMatrix_apply, sub_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, div_eq_inv_mul, Finset.mul_sum]
  have hnorm_sq : ‖Matrix.toEuclideanLin (centeringMatrix n) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [hproj, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mul_one,
      Real.norm_eq_abs, sq_abs]
    set m : ℝ := (∑ k : Fin n, x.ofLp k) / (n : ℝ)
    have hsum : ∑ i : Fin n, x.ofLp i = (n : ℝ) * m := by
      simp only [m]; field_simp [hn0.ne']
    have hid : ∑ i : Fin n, (x.ofLp i - m) ^ 2 =
        (∑ i : Fin n, x.ofLp i ^ 2) - (n : ℝ) * m ^ 2 := by
      calc ∑ i : Fin n, (x.ofLp i - m) ^ 2
          = ∑ i : Fin n, (x.ofLp i ^ 2 - 2 * m * x.ofLp i + m ^ 2) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ i : Fin n, x.ofLp i ^ 2) - 2 * m * (∑ i : Fin n, x.ofLp i) +
            (n : ℝ) * m ^ 2 := by
            simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, nsmul_eq_mul]
        _ = (∑ i : Fin n, x.ofLp i ^ 2) - (n : ℝ) * m ^ 2 := by
            rw [hsum]; ring
    rw [hid]
    nlinarith [sq_nonneg m]
  change ‖Matrix.toEuclideanLin (centeringMatrix n) x‖ ≤ 1 * ‖x‖
  rw [one_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg x)).mp hnorm_sq

/-- Linear operator $\mathcal{A}(Z) = \mathrm{diag}(Z)\mathbf{1}^T + \mathbf{1}\mathrm{diag}(Z)^T
- 2Z$. -/
def opA {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Z i i + Z j j - 2 * Z i j

/-- Definitional expansion of `opA`. -/
theorem opA_def {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) :
    opA Z = Matrix.of fun i j ↦ Z i i + Z j j - 2 * Z i j := by
  unfold opA; rfl

/-- Entrywise formula for `opA`. -/
@[simp]
theorem opA_apply {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    opA Z i j = Z i i + Z j j - 2 * Z i j := by
  unfold opA; rfl

/-- `opA` preserves symmetry. -/
theorem opA_isSymm {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.IsSymm) :
    (opA Z).IsSymm := by
  ext i j; simp [hZ.apply i j, add_comm]

/-- `opA 0 = 0`. -/
@[simp]
theorem opA_zero {n : ℕ} : opA (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  ext i j; simp

/-- Additivity of `opA`. -/
theorem opA_add {n : ℕ} (Z₁ Z₂ : Matrix (Fin n) (Fin n) ℝ) :
    opA (Z₁ + Z₂) = opA Z₁ + opA Z₂ := by
  ext i j; simp; ring

/-- Subtraction linearity of `opA`. -/
theorem opA_sub {n : ℕ} (Z₁ Z₂ : Matrix (Fin n) (Fin n) ℝ) :
    opA (Z₁ - Z₂) = opA Z₁ - opA Z₂ := by
  ext i j; simp; ring

/-- Scalar homogeneity of `opA`. -/
theorem opA_smul {n : ℕ} (c : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    opA (c • Z) = c • opA Z := by
  ext i j; simp; ring

/-- Entrywise $\ell_\infty$ bound $\|\mathcal{A}(Z)\|_\infty \le 4\|Z\|_\infty$. -/
theorem entryInfNorm_opA_le {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) :
    entryInfNorm (opA Z) ≤ 4 * entryInfNorm Z := by
  refine (entryInfNorm_le_iff (mul_nonneg (by norm_num) (entryInfNorm_nonneg Z))).mpr fun i j ↦ ?_
  rw [opA_apply]
  have h1 := abs_apply_le_entryInfNorm Z i i
  have h2 := abs_apply_le_entryInfNorm Z j j
  have h3 := abs_apply_le_entryInfNorm Z i j
  calc |Z i i + Z j j - 2 * Z i j|
      ≤ |Z i i + Z j j| + |2 * Z i j| := abs_sub _ _
    _ ≤ |Z i i| + |Z j j| + 2 * |Z i j| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact add_le_add (abs_add_le _ _) le_rfl
    _ ≤ entryInfNorm Z + entryInfNorm Z + 2 * entryInfNorm Z := by linarith
    _ = 4 * entryInfNorm Z := by ring

/-- Double-centering linear operator $\mathcal{B}(Z) = -\frac{1}{2} J Z J$. -/
noncomputable def opB {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (-(1 / 2 : ℝ)) • (centeringMatrix n * Z * centeringMatrix n)

/-- Definitional expansion of `opB`. -/
theorem opB_def {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) :
    opB Z = (-(1 / 2 : ℝ)) • (centeringMatrix n * Z * centeringMatrix n) := by
  unfold opB; rfl

/-- `opB` preserves symmetry. -/
theorem opB_isSymm {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.IsSymm) :
    (opB Z).IsSymm := by
  rw [opB_def]
  ext i j
  simp only [Matrix.transpose_smul, Matrix.transpose_mul,
    (centeringMatrix_isSymm n).eq, hZ.eq, Matrix.mul_assoc]

/-- `opB` preserves Hermitian symmetry. -/
theorem opB_isHermitian {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.IsSymm) :
    (opB Z).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (opB_isSymm hZ)

/-- `opB 0 = 0`. -/
@[simp]
theorem opB_zero {n : ℕ} : opB (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  simp [opB_def]

/-- Additivity of `opB`. -/
theorem opB_add {n : ℕ} (Z₁ Z₂ : Matrix (Fin n) (Fin n) ℝ) :
    opB (Z₁ + Z₂) = opB Z₁ + opB Z₂ := by
  simp [opB_def, Matrix.mul_add, Matrix.add_mul, smul_add]

/-- Subtraction linearity of `opB`. -/
theorem opB_sub {n : ℕ} (Z₁ Z₂ : Matrix (Fin n) (Fin n) ℝ) :
    opB (Z₁ - Z₂) = opB Z₁ - opB Z₂ := by
  simp [opB_def, Matrix.mul_sub, Matrix.sub_mul, smul_sub]

/-- Scalar homogeneity of `opB`. -/
theorem opB_smul {n : ℕ} (c : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    opB (c • Z) = c • opB Z := by
  ext i j
  simp only [opB_def, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul, smul_eq_mul]
  ring

/-- $\mathcal{B}(Z)\mathbf{1} = 0$ for any $Z$ when $1 \le n$. -/
theorem opB_mulVec_ones {n : ℕ} (hn : 1 ≤ n) (Z : Matrix (Fin n) (Fin n) ℝ) :
    opB Z *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  rw [opB_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, centeringMatrix_mulVec_ones hn,
    Matrix.mulVec_zero, smul_zero]

/-- $\mathbf{1}^T \mathcal{B}(Z) = 0$ for any $Z$ when $1 \le n$. -/
theorem ones_vecMul_opB {n : ℕ} (hn : 1 ≤ n) (Z : Matrix (Fin n) (Fin n) ℝ) :
    (fun _ ↦ (1 : ℝ)) ᵥ* opB Z = 0 := by
  rw [opB_def, Matrix.vecMul_smul, Matrix.mul_assoc, ← Matrix.vecMul_vecMul,
    ones_vecMul_centeringMatrix hn, Matrix.zero_vecMul, smul_zero]

/-- Spectral norm contraction $\|\mathcal{B}(Z)\|_2 \le \frac{1}{2}\|Z\|_2$ for $1 \le n$. -/
theorem spectralNorm_opB_le {n : ℕ} (hn : 1 ≤ n) (Z : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.spectralNorm (opB Z) ≤ (1 / 2 : ℝ) * Matrix.spectralNorm Z := by
  rw [opB_def, Matrix.spectralNorm_smul]
  have hhalf : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [hhalf]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hJ := spectralNorm_centeringMatrix_le_one hn
  calc Matrix.spectralNorm (centeringMatrix n * Z * centeringMatrix n)
      ≤ Matrix.spectralNorm (centeringMatrix n * Z) * Matrix.spectralNorm (centeringMatrix n) :=
        Matrix.spectralNorm_mul_le _ _
    _ ≤ (Matrix.spectralNorm (centeringMatrix n) * Matrix.spectralNorm Z) * 1 :=
        mul_le_mul (Matrix.spectralNorm_mul_le _ _) hJ
          (Matrix.spectralNorm_nonneg _)
          (mul_nonneg (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _))
    _ ≤ (1 * Matrix.spectralNorm Z) * 1 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hJ (Matrix.spectralNorm_nonneg _)) zero_le_one
    _ = Matrix.spectralNorm Z := by ring

/-- Left-inverse identity on centered symmetric matrices: for $1 \le n$, if
$Z \in \mathbb{S}^{n\times n}$ and $Z\mathbf{1} = 0$, then $\mathcal{B}(\mathcal{A}(Z)) = Z$. -/
theorem opB_opA_eq_self {n : ℕ} (hn : 1 ≤ n) {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z.IsSymm) (h1 : Z *ᵥ (fun _ ↦ (1 : ℝ)) = 0) : opB (opA Z) = Z := by
  have h1_left : (fun _ ↦ (1 : ℝ)) ᵥ* Z = 0 := by
    rw [← Matrix.mulVec_transpose, hZ.eq]; exact h1
  have hopA_decomp : opA Z =
      Matrix.vecMulVec (Z.diag) (fun _ ↦ (1 : ℝ)) +
        Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) (Z.diag) - (2 : ℝ) • Z := by
    ext i j
    simp [opA_apply, Matrix.vecMulVec_apply]
  have hJ1 : (centeringMatrix n) * Matrix.vecMulVec (Z.diag) (fun _ ↦ (1 : ℝ)) *
      centeringMatrix n = 0 := by
    rw [Matrix.mul_assoc]
    have hmul : Matrix.vecMulVec (Z.diag) (fun _ ↦ (1 : ℝ)) * centeringMatrix n = 0 := by
      ext i j
      have hj := congrFun (ones_vecMul_centeringMatrix hn) j
      simpa [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct,
        ← Finset.mul_sum] using mul_eq_zero_of_right (Z i i) hj
    rw [hmul, Matrix.mul_zero]
  have hJ2 : (centeringMatrix n) * Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) (Z.diag) *
      centeringMatrix n = 0 := by
    have hmul : centeringMatrix n * Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) (Z.diag) = 0 := by
      ext i j
      have hi := congrFun (centeringMatrix_mulVec_ones hn) i
      simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] at hi
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, one_mul, Matrix.zero_apply]
      rw [← Finset.sum_mul, hi, zero_mul]
    rw [hmul, Matrix.zero_mul]
  have hJZ : centeringMatrix n * Z = Z := by
    ext i j
    have hj := congrFun h1_left j
    simp only [Matrix.vecMul, dotProduct, one_mul, Pi.zero_apply] at hj
    simp only [Matrix.mul_apply, centeringMatrix_apply, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    rw [hj, mul_zero, sub_zero]
  have hZJ : Z * centeringMatrix n = Z := by
    ext i j
    have hi := congrFun h1 i
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] at hi
    simp only [Matrix.mul_apply, centeringMatrix_apply, mul_sub, mul_ite, mul_one, mul_zero,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]
    rw [hi, zero_mul, sub_zero]
  rw [opB_def, hopA_decomp, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    hJ1, hJ2, add_zero, zero_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
    hZJ, hJZ]
  ext i j; simp

/-- Squared Euclidean distance matrix $D^\star_{ij} = \|x_i - x_j\|_2^2$ generated by rows of
$X \in \mathbb{R}^{n\times r}$. -/
def edmFromPoints {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∑ k : Fin r, (X i k - X j k) ^ 2

/-- Entrywise formula for `edmFromPoints`. -/
@[simp]
theorem edmFromPoints_apply {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (i j : Fin n) :
    edmFromPoints X i j = ∑ k : Fin r, (X i k - X j k) ^ 2 := by
  unfold edmFromPoints; rfl

/-- `edmFromPoints X` is symmetric. -/
theorem edmFromPoints_isSymm {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) :
    (edmFromPoints X).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, edmFromPoints_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Centered point matrix $X_c = J X \in \mathbb{R}^{n\times r}$. -/
noncomputable def centeredMatrix {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin n) (Fin r) ℝ :=
  centeringMatrix n * X

/-- Definitional expansion of `centeredMatrix`. -/
theorem centeredMatrix_def {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) :
    centeredMatrix X = centeringMatrix n * X := by
  unfold centeredMatrix; rfl

/-- Entrywise centering formula $(X_c)_{ik} = X_{ik} - \frac{1}{n}\sum_l X_{lk}$. -/
theorem centeredMatrix_apply {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) (k : Fin r) :
    centeredMatrix X i k = X i k - (1 / (n : ℝ)) * ∑ l : Fin n, X l k := by
  simp [centeredMatrix_def, Matrix.mul_apply, centeringMatrix_apply, sub_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, Finset.mul_sum]

/-- Identity $D^\star = \mathcal{A}(X X^T)$. -/
theorem edmFromPoints_eq_opA_mul_transpose {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) :
    edmFromPoints X = opA (X * Xᵀ) := by
  ext i j
  simp only [edmFromPoints_apply, opA_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hsum : ∀ k : Fin r, (X i k - X j k) ^ 2 =
      X i k * X i k + X j k * X j k - 2 * (X i k * X j k) := fun k ↦ by ring
  simp_rw [hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Centering annihilates the constant vector: $(X_c X_c^T)\mathbf{1} = 0$ for $1 \le n$. -/
theorem centered_gram_mulVec_ones {n r : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin n) (Fin r) ℝ) :
    (centeredMatrix X * (centeredMatrix X)ᵀ) *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  rw [centeredMatrix_def, Matrix.transpose_mul, ← Matrix.mul_assoc (centeringMatrix n * X) Xᵀ,
    ← Matrix.mulVec_mulVec, (centeringMatrix_isSymm n).eq, centeringMatrix_mulVec_ones hn,
    Matrix.mulVec_zero]

/-- Identity $D^\star = \mathcal{A}(X_c X_c^T)$. -/
theorem edmFromPoints_eq_opA_centered {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) :
    edmFromPoints X = opA (centeredMatrix X * (centeredMatrix X)ᵀ) := by
  rw [edmFromPoints_eq_opA_mul_transpose]
  ext i j
  simp only [opA_apply, Matrix.mul_apply, Matrix.transpose_apply, centeredMatrix_apply]
  set c : Fin r → ℝ := fun k ↦ (1 / (n : ℝ)) * ∑ l : Fin n, X l k
  have hsq : ∀ k : Fin r, (X i k - c k) * (X i k - c k) + (X j k - c k) * (X j k - c k) -
      2 * ((X i k - c k) * (X j k - c k)) =
      X i k * X i k + X j k * X j k - 2 * (X i k * X j k) := fun k ↦ by ring
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc := hsq k
  simp only [c, Finset.mul_sum] at hc
  exact hc.symm

end OperatorsAndEDM

/-! ### Hard Thresholding $\mathcal{T}_\xi$ (`lem:S_infinity`) -/

section HardThresholding

/-- Entrywise hard-thresholding operator $\mathcal{T}_\xi(Z)$: keeps entries with $|Z_{ij}| > \xi$
and sets others to `0`. -/
noncomputable def hardThresh {m n : Type*} (ξ : ℝ) (Z : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ if ξ < |Z i j| then Z i j else 0

/-- Definitional expansion of `hardThresh`. -/
theorem hardThresh_def {m n : Type*} (ξ : ℝ) (Z : Matrix m n ℝ) :
    hardThresh ξ Z = Matrix.of fun i j ↦ if ξ < |Z i j| then Z i j else 0 := by
  unfold hardThresh; rfl

/-- Entrywise evaluation of `hardThresh`. -/
@[simp]
theorem hardThresh_apply {m n : Type*} (ξ : ℝ) (Z : Matrix m n ℝ) (i : m) (j : n) :
    hardThresh ξ Z i j = if ξ < |Z i j| then Z i j else 0 := by
  unfold hardThresh; rfl

/-- `hardThresh` preserves symmetry. -/
theorem hardThresh_isSymm {n : Type*} (ξ : ℝ) {Z : Matrix n n ℝ} (hZ : Z.IsSymm) :
    (hardThresh ξ Z).IsSymm := by
  ext i j; simp [hZ.apply i j]

/-- Hard-thresholding support containment: if $\|D_{\mathrm{est}} - D^\star\|_\infty \le \xi$,
then $\mathrm{supp}(\mathcal{T}_\xi(D^\star + S^\star - D_{\mathrm{est}})) \subseteq
\mathrm{supp}(S^\star)$. -/
theorem matSupport_hardThresh_subset {m n : Type*} [Fintype m] [Fintype n]
    {Dstar Sstar Dest : Matrix m n ℝ} {ξ : ℝ}
    (hinf : entryInfNorm (Dest - Dstar) ≤ ξ) :
    matSupport (hardThresh ξ (Dstar + Sstar - Dest)) ⊆ matSupport Sstar := by
  intro ⟨i, j⟩ hij
  simp only [mem_matSupport_iff, hardThresh_apply, ne_eq] at hij ⊢
  intro hS0
  have hxy : (Dstar + Sstar - Dest) i j = Dstar i j - Dest i j := by
    simp [Matrix.sub_apply, Matrix.add_apply, hS0]
  have hle : |(Dstar + Sstar - Dest) i j| ≤ ξ := by
    rw [hxy, ← abs_neg, neg_sub]
    exact (abs_apply_le_entryInfNorm (Dest - Dstar) i j).trans hinf
  split_ifs at hij with hlt
  · exact absurd hlt (not_lt.mpr hle)
  · exact hij rfl

/-- Hard-thresholding entrywise $\ell_\infty$ error bound: if
$\|D_{\mathrm{est}} - D^\star\|_\infty \le \xi$, then
$\|\mathcal{T}_\xi(D^\star + S^\star - D_{\mathrm{est}}) - S^\star\|_\infty \le
\|D_{\mathrm{est}} - D^\star\|_\infty + \xi$. -/
theorem entryInfNorm_hardThresh_sub_le {m n : Type*} [Fintype m] [Fintype n]
    {Dstar Sstar Dest : Matrix m n ℝ} {ξ : ℝ}
    (hinf : entryInfNorm (Dest - Dstar) ≤ ξ) :
    entryInfNorm (hardThresh ξ (Dstar + Sstar - Dest) - Sstar) ≤
      entryInfNorm (Dest - Dstar) + ξ := by
  have hnonneg : 0 ≤ entryInfNorm (Dest - Dstar) + ξ :=
    add_nonneg (entryInfNorm_nonneg _) ((entryInfNorm_nonneg _).trans hinf)
  refine (entryInfNorm_le_iff hnonneg).mpr fun i j ↦ ?_
  have hent : (hardThresh ξ (Dstar + Sstar - Dest) - Sstar) i j =
      (if ξ < |Dstar i j + Sstar i j - Dest i j| then
        Dstar i j + Sstar i j - Dest i j else 0) - Sstar i j := by
    rw [Matrix.sub_apply, hardThresh_apply, Matrix.sub_apply, Matrix.add_apply]
  rw [hent]
  have hdiff : |Dest i j - Dstar i j| ≤ entryInfNorm (Dest - Dstar) :=
    abs_apply_le_entryInfNorm (Dest - Dstar) i j
  split_ifs with hgt
  · have hEq : (Dstar i j + Sstar i j - Dest i j) - Sstar i j = -(Dest i j - Dstar i j) := by
      ring
    rw [hEq, abs_neg]
    linarith [hdiff.trans hinf]
  · rw [zero_sub, abs_neg]
    have hnot : |Sstar i j + (Dstar i j - Dest i j)| ≤ ξ := by
      convert not_lt.mp hgt using 2
      ring
    have htri : |Sstar i j| ≤ |Sstar i j + (Dstar i j - Dest i j)| + |Dest i j - Dstar i j| := by
      calc |Sstar i j| = |(Sstar i j + (Dstar i j - Dest i j)) + (Dest i j - Dstar i j)| := by
            ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith

end HardThresholding

/-! ### Rank-`r` PSD Spectral Truncation $\mathcal{H}_r^+$ and Algorithm 1 (`alg:RMDS-AAP`) -/

section RankRPSDTruncAndAlgorithm

open scoped InnerProductSpace

/-- `U.IsOrthonormalCols` implies `r ≤ n` for `U : Matrix (Fin n) (Fin r) ℝ`. -/
theorem le_of_isOrthonormalCols {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) : r ≤ n := by
  have h1 : (1 : Matrix (Fin r) (Fin r) ℝ).rank = r := by simp
  have h2 : (Uᵀ * U).rank ≤ U.rank := Matrix.rank_mul_le_right Uᵀ U
  have h3 : U.rank ≤ n := by simpa using Matrix.rank_le_height U
  rw [Matrix.isOrthonormalCols_iff.mp hU, h1] at h2
  exact h2.trans h3

private noncomputable def eigIdx {n : ℕ} (i : Fin n) : Fin n :=
  Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    (Fin.cast (Fintype.card_fin n).symm i)

private lemma eigIdx_injective {n : ℕ} : Function.Injective (@eigIdx n) := by
  intro a b hab
  have h1 := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).injective hab
  exact Fin.ext (by simpa [Fin.ext_iff] using h1)

private lemma eigIdx_surjective {n : ℕ} : Function.Surjective (@eigIdx n) := by
  intro y
  obtain ⟨x, hx⟩ := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).surjective y
  exact ⟨Fin.cast (Fintype.card_fin n) x, by simpa [eigIdx] using hx⟩

/-- The `i`-th unit eigenvector of a real symmetric matrix `Z` in the decreasing spectral
ordering of `IsHermitian.eigenvalues₀`. -/
noncomputable def orderedEigVec {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.IsSymm)
    (i : Fin n) : Fin n → ℝ :=
  ((Matrix.isHermitian_iff_isSymm.mpr hZ).eigenvectorBasis (eigIdx i)).ofLp

/-- Orthogonality and unit-norm property of `orderedEigVec`. -/
theorem dotProduct_orderedEigVec {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.IsSymm)
    (i j : Fin n) :
    orderedEigVec hZ i ⬝ᵥ orderedEigVec hZ j = if i = j then 1 else 0 := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hZ
  have horth : ⟪hH.eigenvectorBasis (eigIdx i), hH.eigenvectorBasis (eigIdx j)⟫_ℝ =
      if i = j then 1 else 0 := by
    rw [(orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal) (eigIdx i) (eigIdx j)]
    simp only [eigIdx_injective.eq_iff]
  simpa only [orderedEigVec, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm] using horth

/-- Eigenvector action $Z u_i = \lambda_i(Z) u_i$ for `orderedEigVec`. -/
theorem mulVec_orderedEigVec {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.IsSymm)
    (i : Fin n) :
    Z *ᵥ orderedEigVec hZ i =
      (Matrix.isHermitian_iff_isSymm.mpr hZ).eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm i) • orderedEigVec hZ i := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hZ
  have h1 := hH.mulVec_eigenvectorBasis (eigIdx i)
  have h2 : hH.eigenvalues (eigIdx i) =
      hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by
    simp [eigIdx, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq]
  simpa only [orderedEigVec, h2] using h1

/-- Spectral decomposition $Z = \sum_i \lambda_i(Z) u_i u_i^T$. -/
theorem isSymm_eq_sum_orderedEigVec {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.IsSymm) :
    Z = ∑ i : Fin n,
      (Matrix.isHermitian_iff_isSymm.mpr hZ).eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm i) •
      Matrix.vecMulVec (orderedEigVec hZ i) (orderedEigVec hZ i) := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hZ
  have hcol : ∀ k : Fin n,
      (∑ i : Fin n, hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) •
        Matrix.vecMulVec (orderedEigVec hZ i) (orderedEigVec hZ i)) *ᵥ orderedEigVec hZ k =
      Z *ᵥ orderedEigVec hZ k := by
    intro k
    rw [mulVec_orderedEigVec hZ k, Matrix.sum_mulVec]
    simp_rw [Matrix.smul_mulVec]
    have hterm : ∀ i : Fin n,
        Matrix.vecMulVec (orderedEigVec hZ i) (orderedEigVec hZ i) *ᵥ orderedEigVec hZ k =
          (if i = k then (1 : ℝ) else 0) • orderedEigVec hZ i := by
      intro i
      ext a
      simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, mul_assoc, ← Finset.mul_sum]
      have hd := dotProduct_orderedEigVec hZ i k
      simp only [dotProduct] at hd
      rw [hd]
      simp [mul_comm]
    simp_rw [hterm, ite_smul, zero_smul, one_smul]
    simp
  apply Matrix.toEuclideanLin.injective
  refine hH.eigenvectorBasis.toBasis.ext fun m ↦ ?_
  obtain ⟨k, rfl⟩ := eigIdx_surjective m
  apply WithLp.ofLp_injective 2
  exact (hcol k).symm

/-- Rank-`r` positive-semidefinite spectral truncation
$\mathcal{H}_r^+(Z) = \sum_{i < r} \max(\lambda_i(Z), 0) u_i u_i^T$ (guarded by `Z.IsSymm`). -/
noncomputable def psdRankTrunc {n : ℕ} (r : ℕ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  if hZ : Z.IsSymm then
    ∑ i : Fin n, if (i : ℕ) < r then
      max ((Matrix.isHermitian_iff_isSymm.mpr hZ).eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm i)) 0 •
        Matrix.vecMulVec (orderedEigVec hZ i) (orderedEigVec hZ i)
    else 0
  else 0

/-- Definitional expansion of `psdRankTrunc` for a symmetric matrix. -/
theorem psdRankTrunc_eq_sum {n : ℕ} (r : ℕ) {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.IsSymm) :
    psdRankTrunc r Z =
      ∑ i : Fin n, if (i : ℕ) < r then
        max ((Matrix.isHermitian_iff_isSymm.mpr hZ).eigenvalues₀
          (Fin.cast (Fintype.card_fin n).symm i)) 0 •
          Matrix.vecMulVec (orderedEigVec hZ i) (orderedEigVec hZ i)
      else 0 := by
  unfold psdRankTrunc
  simp [hZ]

/-- `psdRankTrunc r Z` is symmetric. -/
theorem psdRankTrunc_isSymm {n : ℕ} (r : ℕ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    (psdRankTrunc r Z).IsSymm := by
  by_cases hZ : Z.IsSymm
  · rw [psdRankTrunc_eq_sum r hZ]
    ext a b
    simp only [Matrix.transpose_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]; ring
    · simp
  · unfold psdRankTrunc
    simp [hZ]

/-- `psdRankTrunc r Z` is Hermitian. -/
theorem psdRankTrunc_isHermitian {n : ℕ} (r : ℕ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    (psdRankTrunc r Z).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (psdRankTrunc_isSymm r Z)

/-- `psdRankTrunc r Z` is positive semidefinite. -/
theorem psdRankTrunc_posSemidef {n : ℕ} (r : ℕ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    (psdRankTrunc r Z).PosSemidef := by
  by_cases hZ : Z.IsSymm
  · rw [psdRankTrunc_eq_sum r hZ]
    refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_
    split_ifs
    · refine Matrix.PosSemidef.smul ?_ (le_max_right _ _)
      simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (orderedEigVec hZ i)
    · exact Matrix.PosSemidef.zero
  · unfold psdRankTrunc
    simp [hZ, Matrix.PosSemidef.zero]

private lemma rank_finset_sum_le_card {n : ℕ} (s : Finset (Fin n))
    (f : Fin n → Matrix (Fin n) (Fin n) ℝ) (hf : ∀ i ∈ s, (f i).rank ≤ 1) :
    (∑ i ∈ s, f i).rank ≤ s.card := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.card_cons, Nat.add_comm s.card 1]
      exact (Matrix.rank_add_le _ _).trans
        (Nat.add_le_add (hf a (Finset.mem_cons_self _ _))
          (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)))

/-- `(psdRankTrunc r Z).rank ≤ r`. -/
theorem psdRankTrunc_rank_le {n : ℕ} (r : ℕ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    (psdRankTrunc r Z).rank ≤ r := by
  by_cases hZ : Z.IsSymm
  · rw [psdRankTrunc_eq_sum r hZ, ← Finset.sum_filter]
    refine (rank_finset_sum_le_card _ _ fun i _ ↦ ?_).trans ?_
    · by_cases hc : max ((Matrix.isHermitian_iff_isSymm.mpr hZ).eigenvalues₀
          (Fin.cast (Fintype.card_fin n).symm i)) 0 = 0
      · simp [hc]
      · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)]
        exact Matrix.rank_vecMulVec_le _ _
    · have hinj : (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r)).card ≤
          (Finset.range r).card :=
        Finset.card_le_card_of_injOn Fin.val
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ hij ↦ Fin.ext hij)
      rwa [Finset.card_range] at hinj
  · unfold psdRankTrunc
    simp [hZ]

/-- Canonical top-`r` eigenvector matrix `U ∈ ℝ^{n × r}` of a symmetric matrix `Z`. -/
noncomputable def topEigVecs {n : ℕ} (r : ℕ) (hrn : r ≤ n) {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z.IsSymm) : Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun i j ↦ orderedEigVec hZ (Fin.castLE hrn j) i

/-- Canonical top-`r` eigenvalues of a symmetric matrix `Z`. -/
noncomputable def topEigVals {n : ℕ} (r : ℕ) (hrn : r ≤ n) {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z.IsSymm) : Fin r → ℝ :=
  fun j ↦ (Matrix.isHermitian_iff_isSymm.mpr hZ).eigenvalues₀
    (Fin.cast (Fintype.card_fin n).symm (Fin.castLE hrn j))

/-- Entrywise expansion of `topEigVecs`. -/
@[simp]
theorem topEigVecs_apply {n : ℕ} (r : ℕ) (hrn : r ≤ n) {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z.IsSymm) (i : Fin n) (j : Fin r) :
    topEigVecs r hrn hZ i j = orderedEigVec hZ (Fin.castLE hrn j) i := by
  unfold topEigVecs; rfl

/-- Definitional expansion of `topEigVals`. -/
theorem topEigVals_def {n : ℕ} (r : ℕ) (hrn : r ≤ n) {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z.IsSymm) (j : Fin r) :
    topEigVals r hrn hZ j =
      (Matrix.isHermitian_iff_isSymm.mpr hZ).eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm (Fin.castLE hrn j)) := by
  unfold topEigVals; rfl

/-- Weyl's perturbation inequality for `topEigVals`:
`|(topEigVals r hrn hZ₁ j) - (topEigVals r hrn hZ₂ j)| ≤ Matrix.spectralNorm (Z₁ - Z₂)`. -/
theorem abs_topEigVals_sub_le {n : ℕ} (r : ℕ) (hrn : r ≤ n)
    {Z₁ Z₂ : Matrix (Fin n) (Fin n) ℝ} (hZ₁ : Z₁.IsSymm) (hZ₂ : Z₂.IsSymm) (j : Fin r) :
    |topEigVals r hrn hZ₁ j - topEigVals r hrn hZ₂ j| ≤ Matrix.spectralNorm (Z₁ - Z₂) := by
  rw [topEigVals_def, topEigVals_def, Matrix.spectralNorm_eq_l2OpNorm]
  exact (Matrix.isHermitian_iff_isSymm.mpr hZ₁).abs_eigenvalues₀_sub_le_norm
    (Matrix.isHermitian_iff_isSymm.mpr hZ₂) _

/-- `topEigVecs r hrn hZ` has orthonormal columns. -/
theorem isOrthonormalCols_topEigVecs {n : ℕ} (r : ℕ) (hrn : r ≤ n)
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.IsSymm) :
    (topEigVecs r hrn hZ).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, topEigVecs, Matrix.of_apply,
    Matrix.one_apply]
  have hd := dotProduct_orderedEigVec hZ (Fin.castLE hrn j₁) (Fin.castLE hrn j₂)
  simpa [dotProduct, Fin.ext_iff] using hd

/-- `topEigVals r hrn hZ` is antitone. -/
theorem antitone_topEigVals {n : ℕ} (r : ℕ) (hrn : r ≤ n) {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z.IsSymm) : Antitone (topEigVals r hrn hZ) :=
  fun _ _ hij ↦ (Matrix.isHermitian_iff_isSymm.mpr hZ).eigenvalues₀_antitone hij

/-- Eigenvalue equation `Z * topEigVecs = topEigVecs * diagonal topEigVals`. -/
theorem mul_topEigVecs {n : ℕ} (r : ℕ) (hrn : r ≤ n) {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z.IsSymm) :
    Z * topEigVecs r hrn hZ = topEigVecs r hrn hZ * Matrix.diagonal (topEigVals r hrn hZ) := by
  ext i j
  have hm := congrFun (mulVec_orderedEigVec hZ (Fin.castLE hrn j)) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, topEigVecs, topEigVals, Matrix.diagonal_apply,
    mul_comm] using hm

/-- When the top-`r` eigenvalues of `Z` are nonnegative, `psdRankTrunc r Z` factors as
`U * diagonal lam * Uᵀ`. -/
theorem psdRankTrunc_eq_topEigVecs_mul {n : ℕ} (r : ℕ) (hrn : r ≤ n) {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z.IsSymm) (hpos : ∀ j : Fin r, 0 ≤ topEigVals r hrn hZ j) :
    psdRankTrunc r Z =
      topEigVecs r hrn hZ * Matrix.diagonal (topEigVals r hrn hZ) * (topEigVecs r hrn hZ)ᵀ := by
  rw [psdRankTrunc_eq_sum r hZ, ← Finset.sum_filter]
  ext a b
  rw [Matrix.sum_apply]
  have hL : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r),
      (max ((Matrix.isHermitian_iff_isSymm.mpr hZ).eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm i)) 0 •
        Matrix.vecMulVec (orderedEigVec hZ i) (orderedEigVec hZ i)) a b) =
      ∑ j : Fin r, topEigVals r hrn hZ j *
        (orderedEigVec hZ (Fin.castLE hrn j) a * orderedEigVec hZ (Fin.castLE hrn j) b) := by
    refine Finset.sum_bij (fun (i : Fin n) hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
      (fun j _ ↦ ⟨Fin.castLE hrn j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      fun i hi ↦ ?_
    have hnn := hpos ⟨i.1, (Finset.mem_filter.mp hi).2⟩
    have hval : topEigVals r hrn hZ ⟨i.1, (Finset.mem_filter.mp hi).2⟩ =
        (Matrix.isHermitian_iff_isSymm.mpr hZ).eigenvalues₀
          (Fin.cast (Fintype.card_fin n).symm i) := rfl
    rw [hval] at hnn
    simp [Matrix.smul_apply, Matrix.vecMulVec_apply, max_eq_left hnn, hval]
  rw [hL]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, topEigVecs,
    Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- For `L = U * diagonal lam * Uᵀ` with `U.IsOrthonormalCols` and positive `lam`,
`lowRankTangentProj L Z = U * Uᵀ * Z + Z * U * Uᵀ - U * Uᵀ * Z * U * Uᵀ`. -/
theorem lowRankTangentProj_eq_proj_formula {n r : ℕ} {L Z : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {lam : Fin r → ℝ}
    (hU : U.IsOrthonormalCols) (hlam : ∀ j, 0 < lam j)
    (hL : L = U * Matrix.diagonal lam * Uᵀ) :
    Matrix.lowRankTangentProj L Z =
      U * Uᵀ * Z + Z * U * Uᵀ - U * Uᵀ * Z * U * Uᵀ := by
  have hcol : Matrix.colProj L = U * Uᵀ := by
    have hrange : LinearMap.range L.toEuclideanLin = LinearMap.range U.toEuclideanLin := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        refine ⟨Matrix.toEuclideanLin (Matrix.diagonal lam * Uᵀ) x, ?_⟩
        apply WithLp.ofLp_injective 2
        change U *ᵥ ((Matrix.diagonal lam * Uᵀ) *ᵥ x.ofLp) = L *ᵥ x.ofLp
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hL]
      · rintro _ ⟨x, rfl⟩
        have hmul : L * (U * Matrix.diagonal fun j ↦ (lam j)⁻¹) = U := by
          rw [hL, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U,
            Matrix.isOrthonormalCols_iff.mp hU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
          have h1 : Matrix.diagonal (fun j ↦ lam j * (lam j)⁻¹) = 1 := by
            ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, (hlam i).ne']
          rw [h1, Matrix.mul_one]
        refine ⟨Matrix.toEuclideanLin (U * Matrix.diagonal fun j ↦ (lam j)⁻¹) x, ?_⟩
        apply WithLp.ofLp_injective 2
        change L *ᵥ ((U * Matrix.diagonal fun j ↦ (lam j)⁻¹) *ᵥ x.ofLp) = U *ᵥ x.ofLp
        rw [Matrix.mulVec_mulVec, hmul]
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toEuclideanLin_colProj]
    apply LinearMap.ext
    intro y
    change (LinearMap.range L.toEuclideanLin).starProjection y = (U * Uᵀ).toEuclideanLin y
    have hstar : (LinearMap.range U.toEuclideanLin).starProjection y =
        (U * Uᵀ).toEuclideanLin y :=
      congrArg (fun f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ f y)
        hU.toEuclideanLin_mul_transpose_eq_starProjection.symm
    refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
    · rw [hrange]
      exact ⟨Uᵀ.toEuclideanLin y, by
        apply WithLp.ofLp_injective 2
        change U *ᵥ (Uᵀ *ᵥ y.ofLp) = (U * Uᵀ) *ᵥ y.ofLp
        rw [Matrix.mulVec_mulVec]⟩
    · rw [congrArg Submodule.orthogonal hrange, ← hstar]
      exact Submodule.sub_starProjection_mem_orthogonal y
  have hL_symm : L.IsSymm := by
    rw [hL]; ext i j; simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_comm, mul_left_comm]
  have hrow : Matrix.rowProj L = U * Uᵀ := by
    rw [Matrix.rowProj_def]
    have hLconj : Lᴴ = L := (Matrix.isHermitian_iff_isSymm.mpr hL_symm).eq
    rw [hLconj, hcol]
  rw [Matrix.lowRankTangentProj_def, hcol, hrow]
  simp only [Matrix.mul_assoc]

/-- Given `L = psdRankTrunc r Z` with positive top-`r` eigenvalues, ANY orthonormal rank-`r`
eigendecomposition `L = U * diagonal lam * Uᵀ` (`Antitone lam`, `0 < lam j`) recovers the exact
top-`r` eigenvalues of `Z` and satisfies `Z * U = U * diagonal lam`. -/
theorem topEigenDecomp_of_psdRankTrunc_eq {n r : ℕ} (hrn : r ≤ n) {Z L : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z.IsSymm) (hpos : ∀ j : Fin r, 0 < topEigVals r hrn hZ j) (hL : L = psdRankTrunc r Z)
    {U : Matrix (Fin n) (Fin r) ℝ} {lam : Fin r → ℝ}
    (hU : U.IsOrthonormalCols) (hanti : Antitone lam) (hlam_pos : ∀ j, 0 < lam j)
    (hLU : L = U * Matrix.diagonal lam * Uᵀ) :
    (∀ j : Fin r, lam j = topEigVals r hrn hZ j) ∧ Z * U = U * Matrix.diagonal lam := by
  have hL_eq : L = topEigVecs r hrn hZ * Matrix.diagonal (topEigVals r hrn hZ) *
      (topEigVecs r hrn hZ)ᵀ := by
    rw [hL]
    exact psdRankTrunc_eq_topEigVecs_mul r hrn hZ fun j ↦ (hpos j).le
  have hU_can := isOrthonormalCols_topEigVecs r hrn hZ
  have hLU_mul : L * U = U * Matrix.diagonal lam := by
    calc L * U = U * Matrix.diagonal lam * Uᵀ * U := by rw [hLU]
      _ = U * Matrix.diagonal lam * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal lam := by rw [Matrix.isOrthonormalCols_iff.mp hU, Matrix.mul_one]
  have hlam_eq : ∀ j : Fin r, lam j = topEigVals r hrn hZ j := by
    have hchar_eq (V : Matrix (Fin n) (Fin r) ℝ) (d : Fin r → ℝ)
        (hV : V.IsOrthonormalCols) (hLV : L = V * Matrix.diagonal d * Vᵀ) :
        L.charpoly = Polynomial.X ^ (n - r) * ∏ j : Fin r, (Polynomial.X - Polynomial.C (d j)) := by
      have hLV' : L = V * (Matrix.diagonal d * Vᵀ) := by rw [hLV, Matrix.mul_assoc]
      rw [hLV', Matrix.charpoly_mul_comm_of_le V (Matrix.diagonal d * Vᵀ) (by simpa using hrn),
        Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hV, Matrix.mul_one,
        Matrix.charpoly_diagonal, Fintype.card_fin, Fintype.card_fin]
    have hprod_eq : (∏ j : Fin r, (Polynomial.X - Polynomial.C (lam j))) =
        ∏ j : Fin r, (Polynomial.X - Polynomial.C (topEigVals r hrn hZ j)) :=
      mul_left_cancel₀ (pow_ne_zero (n - r) Polynomial.X_ne_zero)
        ((hchar_eq U lam hU hLU).symm.trans
          (hchar_eq (topEigVecs r hrn hZ) (topEigVals r hrn hZ) hU_can hL_eq))
    have hroots (d : Fin r → ℝ) :
        (∏ j : Fin r, (Polynomial.X - Polynomial.C (d j))).roots = Finset.univ.val.map d := by
      rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦
        Polynomial.X_sub_C_ne_zero (d j))]
      ext x
      simp [Polynomial.roots_X_sub_C]
    have hm : Multiset.map lam Finset.univ.val =
        Multiset.map (topEigVals r hrn hZ) Finset.univ.val := by
      simpa only [hroots] using congrArg Polynomial.roots hprod_eq
    have hsort (d : Fin r → ℝ) (hd : Antitone d) :
        (Multiset.map d Finset.univ.val).sort (· ≥ ·) = List.ofFn d := by
      rw [Fin.univ_val_map, Multiset.coe_sort]
      exact List.mergeSort_of_pairwise
        (by simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hd.sortedGE_ofFn)
    have hl : List.ofFn lam = List.ofFn (topEigVals r hrn hZ) := by
      rw [← hsort lam hanti, ← hsort (topEigVals r hrn hZ) (antitone_topEigVals r hrn hZ), hm]
    exact fun j ↦ congrFun (List.ofFn_inj.mp hl) j
  refine ⟨hlam_eq, ?_⟩
  have hZU : Z * U = L * U := by
    have hdiff : Z - L = ∑ i : Fin n, if r ≤ (i : ℕ) then
        (Matrix.isHermitian_iff_isSymm.mpr hZ).eigenvalues₀
          (Fin.cast (Fintype.card_fin n).symm i) •
          Matrix.vecMulVec (orderedEigVec hZ i) (orderedEigVec hZ i) else 0 := by
      have hZ_sum := isSymm_eq_sum_orderedEigVec hZ
      rw [hL, psdRankTrunc_eq_sum r hZ]
      calc Z - _ = _ - _ := congrArg (· - _) hZ_sum
        _ = _ := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hir : (i : ℕ) < r
          · have hp := (hpos ⟨i.1, hir⟩).le
            have hcast : Fin.castLE hrn ⟨i.1, hir⟩ = i := rfl
            simp only [topEigVals, hcast] at hp
            have hnot : ¬ r ≤ (i : ℕ) := not_le.mpr hir
            simp [hir, hnot, max_eq_left hp]
          · have hle : r ≤ (i : ℕ) := not_lt.mp hir
            simp [hir, hle]
    have hZLU : (Z - L) * U = 0 := by
      have hU_eq : U = L * (U * Matrix.diagonal fun j ↦ (lam j)⁻¹) := by
        rw [← Matrix.mul_assoc, hLU_mul, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
        have h1 : Matrix.diagonal (fun j ↦ lam j * (lam j)⁻¹) = 1 := by
          ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, (hlam_pos i).ne']
        rw [h1, Matrix.mul_one]
      rw [hU_eq, ← Matrix.mul_assoc]
      suffices (Z - L) * L = 0 by rw [this, Matrix.zero_mul]
      rw [hdiff, hL, psdRankTrunc_eq_sum r hZ, Matrix.sum_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with hir
      · rw [Matrix.mul_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with hjr
        · have hij : i ≠ j := fun h ↦ by subst h; omega
          have hd := dotProduct_orderedEigVec hZ i j
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij] at hd
          ext a b
          simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
            Matrix.zero_apply]
          have hfact : ∀ x : Fin n,
              ((Matrix.isHermitian_iff_isSymm.mpr hZ).eigenvalues₀
                (Fin.cast (Fintype.card_fin n).symm i) *
                (orderedEigVec hZ i a * orderedEigVec hZ i x)) *
              (max ((Matrix.isHermitian_iff_isSymm.mpr hZ).eigenvalues₀
                (Fin.cast (Fintype.card_fin n).symm j)) 0 *
                (orderedEigVec hZ j x * orderedEigVec hZ j b)) =
              ((Matrix.isHermitian_iff_isSymm.mpr hZ).eigenvalues₀
                (Fin.cast (Fintype.card_fin n).symm i) *
                max ((Matrix.isHermitian_iff_isSymm.mpr hZ).eigenvalues₀
                  (Fin.cast (Fintype.card_fin n).symm j)) 0 *
                orderedEigVec hZ i a * orderedEigVec hZ j b) *
                (orderedEigVec hZ i x * orderedEigVec hZ j x) := fun x ↦ by ring
          simp_rw [hfact, ← Finset.mul_sum]
          change _ * (orderedEigVec hZ i ⬝ᵥ orderedEigVec hZ j) = 0
          rw [hd, mul_zero]
        · simp
      · simp
    exact sub_eq_zero.mp (by rw [← Matrix.sub_mul]; exact hZLU)
  rw [hZU, hLU_mul]

/-- Any rank-`≤ r` symmetric PSD matrix `L = U * diagonal lam * Uᵀ` (`∀ j, 0 ≤ lam j`)
is a fixed point of `psdRankTrunc r`. -/
theorem psdRankTrunc_eq_self {n r : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {lam : Fin r → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j)
    (hLU : L = U * Matrix.diagonal lam * Uᵀ) :
    psdRankTrunc r L = L := by
  have hL_symm : L.IsSymm := by
    rw [hLU]; ext i j; simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_comm, mul_left_comm]
  have hL_psd : L.PosSemidef := by
    let D : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun j ↦ Real.sqrt (lam j)
    have hEq : L = (U * D) * (U * D)ᴴ := by
      have hDD : D * Dᵀ = Matrix.diagonal lam := by
        rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
        congr 1; funext j; exact Real.mul_self_sqrt (hlam_nn j)
      calc L = U * (D * Dᵀ) * Uᵀ := by rw [hDD, hLU]
        _ = (U * D) * (U * D)ᴴ := by
            simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
              Matrix.mul_assoc]
    rw [hEq]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  have hL_rk : L.rank ≤ r := by
    rw [hLU, Matrix.mul_assoc]
    exact (Matrix.rank_mul_le_left _ _).trans (by
      simpa [Fintype.card_fin] using Matrix.rank_le_width U)
  rw [psdRankTrunc_eq_sum r hL_symm]
  conv_rhs => rw [isSymm_eq_sum_orderedEigVec hL_symm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnn := hL_psd.eigenvalues₀_nonneg (Fin.cast (Fintype.card_fin n).symm i)
  by_cases hir : (i : ℕ) < r
  · simp [hir, max_eq_left hnn]
  · have hzero := hL_psd.eigenvalues₀_eq_zero_of_rank_le hL_rk
      (Fin.cast (Fintype.card_fin n).symm i) (by simpa using not_lt.mp hir)
    simp [hir, hzero]

/-- When `L = U * diagonal lam * Uᵀ` with `U.IsOrthonormalCols`, `Antitone lam`, and
`∀ j, 0 < lam j`, `topEigVals r hrn hL` equals `lam`. -/
theorem topEigVals_of_eq_mul_diagonal {n r : ℕ} (hrn : r ≤ n) {L : Matrix (Fin n) (Fin n) ℝ}
    (hL_symm : L.IsSymm) {U : Matrix (Fin n) (Fin r) ℝ} {lam : Fin r → ℝ}
    (hU : U.IsOrthonormalCols) (hanti : Antitone lam) (hlam_pos : ∀ j, 0 < lam j)
    (hLU : L = U * Matrix.diagonal lam * Uᵀ) :
    ∀ j : Fin r, topEigVals r hrn hL_symm j = lam j := by
  have hpsd_eq : L = psdRankTrunc r L :=
    (psdRankTrunc_eq_self (fun j ↦ (hlam_pos j).le) hLU).symm
  have htop_pos : ∀ j : Fin r, 0 < topEigVals r hrn hL_symm j := by
    have hL_psd : L.PosSemidef := by
      let D : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun j ↦ Real.sqrt (lam j)
      have hEq : L = (U * D) * (U * D)ᴴ := by
        have hDD : D * Dᵀ = Matrix.diagonal lam := by
          rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
          congr 1; funext j; exact Real.mul_self_sqrt (hlam_pos j).le
        calc L = U * (D * Dᵀ) * Uᵀ := by rw [hDD, hLU]
          _ = (U * D) * (U * D)ᴴ := by
              simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
                Matrix.mul_assoc]
      rw [hEq]
      exact Matrix.posSemidef_self_mul_conjTranspose _
    have hrk : L.rank = r := by
      have h1 : (U * Matrix.diagonal lam * Uᵀ).rank = (Matrix.diagonal lam).rank := by
        rw [Matrix.mul_assoc, hU.rank_mul_left, ← Matrix.rank_transpose, Matrix.transpose_mul,
          Matrix.transpose_transpose, hU.rank_mul_left, Matrix.rank_transpose]
      rw [hLU, h1, Matrix.rank_diagonal]
      have huniv : Fintype.card {j : Fin r // lam j ≠ 0} = Fintype.card (Fin r) :=
        Fintype.card_congr (Equiv.subtypeUnivEquiv fun j ↦ (hlam_pos j).ne')
      exact huniv.trans (Fintype.card_fin r)
    intro j
    have hnn := hL_psd.eigenvalues₀_nonneg (Fin.cast (Fintype.card_fin n).symm (Fin.castLE hrn j))
    refine lt_of_le_of_ne hnn (Ne.symm ?_)
    intro hzero
    have htail : ∀ i : Fin (Fintype.card (Fin n)), j.1 ≤ (i : ℕ) →
        (Matrix.isHermitian_iff_isSymm.mpr hL_symm).eigenvalues₀ i = 0 := by
      intro i hi
      have hle : (Matrix.isHermitian_iff_isSymm.mpr hL_symm).eigenvalues₀ i ≤
          topEigVals r hrn hL_symm j :=
        (Matrix.isHermitian_iff_isSymm.mpr hL_symm).eigenvalues₀_antitone hi
      rw [topEigVals_def] at hzero
      exact le_antisymm (hle.trans_eq hzero) (hL_psd.eigenvalues₀_nonneg i)
    have hlt_rk : L.rank ≤ j.1 :=
      (hL_psd.rank_le_iff_eigenvalues₀_eq_zero j.1).mpr htail
    rw [hrk] at hlt_rk
    exact absurd hlt_rk (not_le.mpr j.2)
  exact fun j ↦ ((topEigenDecomp_of_psdRankTrunc_eq hrn hL_symm htop_pos hpsd_eq
    hU hanti hlam_pos hLU).1 j).symm

/-- Outlier/low-rank iterate sequence `(S^k, L^{k+1})` of RMDS-AAP, with $L^0 = 0$,
$S^0 = \mathcal{T}_{\xi^0}(D)$, and
$S^k = \mathcal{T}_{\xi^0 \gamma^k}(D - \mathcal{A}(L^k))$. -/
noncomputable def rmdsSeq {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (ξ0 γ : ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ
  | 0 =>
    let S0 := hardThresh ξ0 D
    let L1 := psdRankTrunc r (opB (D - S0))
    (S0, L1)
  | k + 1 =>
    let prev := rmdsSeq D r ξ0 γ k
    let Sk := hardThresh (ξ0 * γ ^ (k + 1)) (D - opA prev.2)
    let Lk2 := psdRankTrunc r (Matrix.lowRankTangentProj prev.2 (opB (D - Sk)))
    (Sk, Lk2)

/-- Outlier matrix $S^k$ produced by RMDS-AAP at step `k` (`k ≥ 0`). -/
noncomputable def rmdsS {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (ξ0 γ : ℝ) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (rmdsSeq D r ξ0 γ k).1

/-- Low-rank Gram matrix $L^k$ produced by RMDS-AAP (`L^0 = 0`, `L^{k+1}` at step `k`). -/
noncomputable def rmdsL {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (ξ0 γ : ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 0
  | k + 1 => (rmdsSeq D r ξ0 γ k).2

/-- Base step $S^0 = \mathcal{T}_{\xi^0}(D)$. -/
@[simp]
theorem rmdsS_zero {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (ξ0 γ : ℝ) :
    rmdsS D r ξ0 γ 0 = hardThresh ξ0 D := by
  unfold rmdsS rmdsSeq; rfl

/-- Iterative step $S^{k+1} = \mathcal{T}_{\xi^0 \gamma^{k+1}}(D - \mathcal{A}(L^{k+1}))$. -/
theorem rmdsS_succ {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (ξ0 γ : ℝ) (k : ℕ) :
    rmdsS D r ξ0 γ (k + 1) =
      hardThresh (ξ0 * γ ^ (k + 1)) (D - opA (rmdsL D r ξ0 γ (k + 1))) := by
  rw [rmdsS, rmdsSeq.eq_2, rmdsL.eq_2]

/-- Uniform recurrence $S^k = \mathcal{T}_{\xi^0 \gamma^k}(D - \mathcal{A}(L^k))$ for `k : ℕ`. -/
theorem rmdsS_eq {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (ξ0 γ : ℝ) (k : ℕ) :
    rmdsS D r ξ0 γ k = hardThresh (ξ0 * γ ^ k) (D - opA (rmdsL D r ξ0 γ k)) := by
  cases k with
  | zero => simp [rmdsL]
  | succ k => exact rmdsS_succ D r ξ0 γ k

/-- $L^0 = 0$. -/
@[simp]
theorem rmdsL_zero {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (ξ0 γ : ℝ) :
    rmdsL D r ξ0 γ 0 = 0 := by
  rw [rmdsL.eq_1]

/-- Initialization step $L^1 = \mathcal{H}_r^+(\mathcal{B}(D - S^0))$. -/
theorem rmdsL_one {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (ξ0 γ : ℝ) :
    rmdsL D r ξ0 γ 1 = psdRankTrunc r (opB (D - rmdsS D r ξ0 γ 0)) := by
  rw [rmdsL.eq_2, rmdsSeq.eq_1, rmdsS_zero]

/-- Iterative step $L^{k+2} = \mathcal{H}_r^+(\mathcal{P}_{T^{k+1}}(\mathcal{B}(D - S^{k+1})))$.
-/
theorem rmdsL_succ_succ {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (ξ0 γ : ℝ) (k : ℕ) :
    rmdsL D r ξ0 γ (k + 2) =
      psdRankTrunc r (Matrix.lowRankTangentProj (rmdsL D r ξ0 γ (k + 1))
        (opB (D - rmdsS D r ξ0 γ (k + 1)))) := by
  rw [rmdsL.eq_2, rmdsSeq.eq_2, rmdsL.eq_2, rmdsS.eq_1, rmdsSeq.eq_2]

/-- Symmetry of every iterate `rmdsL D r ξ0 γ k`. -/
theorem rmdsL_isSymm {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (ξ0 γ : ℝ) (k : ℕ) :
    (rmdsL D r ξ0 γ k).IsSymm := by
  cases k with
  | zero => rw [rmdsL_zero]; exact Matrix.isSymm_zero
  | succ k =>
      cases k with
      | zero => rw [rmdsL_one]; exact psdRankTrunc_isSymm r _
      | succ k => rw [rmdsL_succ_succ]; exact psdRankTrunc_isSymm r _

/-- Positive semidefiniteness of every iterate `rmdsL D r ξ0 γ k`. -/
theorem rmdsL_posSemidef {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (ξ0 γ : ℝ) (k : ℕ) :
    (rmdsL D r ξ0 γ k).PosSemidef := by
  cases k with
  | zero => rw [rmdsL_zero]; exact Matrix.PosSemidef.zero
  | succ k =>
      cases k with
      | zero => rw [rmdsL_one]; exact psdRankTrunc_posSemidef r _
      | succ k => rw [rmdsL_succ_succ]; exact psdRankTrunc_posSemidef r _

/-- Rank bound `(rmdsL D r ξ0 γ k).rank ≤ r` for every iterate `k`. -/
theorem rmdsL_rank_le {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (ξ0 γ : ℝ) (k : ℕ) :
    (rmdsL D r ξ0 γ k).rank ≤ r := by
  cases k with
  | zero => rw [rmdsL_zero]; simp
  | succ k =>
      cases k with
      | zero => rw [rmdsL_one]; exact psdRankTrunc_rank_le r _
      | succ k => rw [rmdsL_succ_succ]; exact psdRankTrunc_rank_le r _

/-- Symmetry of every iterate `rmdsS D r ξ0 γ k` when `D.IsSymm`. -/
theorem rmdsS_isSymm {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm) (r : ℕ)
    (ξ0 γ : ℝ) (k : ℕ) : (rmdsS D r ξ0 γ k).IsSymm := by
  rw [rmdsS_eq]
  exact hardThresh_isSymm _ (hD.sub (opA_isSymm (rmdsL_isSymm D r ξ0 γ k)))

end RankRPSDTruncAndAlgorithm

end Papers.arxiv_2501_02208
