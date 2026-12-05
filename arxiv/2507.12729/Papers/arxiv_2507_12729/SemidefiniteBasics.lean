module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alex Dunbar, Elizabeth Newman, "Tensor-Tensor Products, Group Representations, and Semidefinite
Programming", arXiv:2507.12729 (2025-07-17), https://arxiv.org/abs/2507.12729. Original paper
copyright (c) 2025 Alex Dunbar and Elizabeth Newman, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2507.12729/README.md. -/

public import Mathlib.Analysis.Convex.Cone.Basic
public import Papers.arxiv_2507_12729.TensorProduct
public import TauCeti.LinearAlgebra.Matrix.Minor

import PaperLib.Analysis.TotalPositivity.PosDefCriterion
import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.Order.Star.Real

/-!
# $\star_M$-Positive Semidefinite Tensors, Characterizations, Minors, and Eigentubes

Formalization of Section `\label{sec:SemidefiniteTensors}` (omitting the $\star_M$-PSD square root
and $M$-SDP formulations): $\star_M$-positive semidefinite ($\star_M$-PSD) tensors, dependence
on $M$, convex cone structure, matrix representative characterization, transform-domain
block-diagonal and frontal-slice characterizations, f-diagonal characterization,
$\star_M$-determinants, $\star_M$-principal minors, and eigentubes.

## Main declarations and source correspondence

* `main.tex` (`arXiv:2507.12729v1`, Section
  `\label{sec:SemidefiniteTensors}`):
  * $\star_M$-PSD definition (`\label{def:MPSD}`): `IsStarMPSD`, `isStarMPSD_def`,
    `isStarMPSD_iff`, `IsStarMPSD.isStarMHermitian`, `IsStarMPSD.nonneg`.
  * Dependence on $M$: `hadamard2`, `depWitnessTensor`, `isStarMPSD_one_depWitnessTensor`,
    `not_isStarMPSD_hadamard2_depWitnessTensor`.
  * Convexity of $\mathrm{PSD}_M^n$: `isStarMPSD_zero`, `IsStarMPSD.add`, `IsStarMPSD.smul`,
    `convex_setOf_isStarMPSD`, `starMPSDConvexCone`, `starMPSDPointedCone`.
  * PSD matrix representative (`\label{prop:MPSD_BlockMat}`): `orthogonalToGL`,
    `kronMatRep_eq_transpose_real`, `isStarMPSD_iff_posSemidef_kronMatRep`,
    `isStarMPSD_iff_posSemidef_matRep`.
  * Transform-domain frontal slices (`\label{prop:slices}`):
    `isStarMPSD_iff_forall_posSemidef_frontalSlice`, `isStarMPSD_iff_posSemidef_bdiag`.
  * Diagonal PSD tensors (`\label{lem:diag_PSD}`): `IsFDiagonal.isStarMHermitian_real`,
    `IsFDiagonal.mode3Prod`, `isStarMPSD_iff_forall_isSquare_of_isFDiagonal`.
  * $\star_M$-determinant and minors (`\label{eq:M_det}`, `\label{eq:vec_detM}`,
    `\label{eq:principal_minor}`, `\label{prop:M_det_square}`): `tubeAlgSliceEval`, `starMDet`,
    `vec_mode3Prod_starMDet_eq_det`, `starMPrincipalMinor`,
    `vec_mode3Prod_starMPrincipalMinor_eq_principalMinor`,
    `isStarMPSD_iff_forall_isSquare_starMPrincipalMinor`.
  * Eigentubes (`\label{prop:square_eigentubes}` and counterexample): `tubeSMul`,
    `isSquare_eigentube_of_isStarMPSD`, `exists_eigentube_zero_slice_not_isSquare`.
-/

public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2507_12729

/-! ### 1. $\star_M$-Positive Semidefinite Tensors and Convex Cone Structure -/

section DefinitionAndCone

/-- A real tensor $\mathcal{A} \in \mathbb{R}_M^{n \times n}$ is $\star_M$-positive semidefinite
($\star_M$-PSD) if it is $\star_M$-symmetric and $\langle \mathcal{X}, \mathcal{A} \star_M
\mathcal{X} \rangle \ge 0$ for all $\mathcal{X} \in \mathbb{R}^{n \times 1 \times n_3}$. -/
def IsStarMPSD {n n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (A : Fin n → Fin n → Fin n₃ → ℝ) : Prop :=
  IsStarMHermitian M A ∧ ∀ X : Fin n → Fin 1 → Fin n₃ → ℝ, 0 ≤ tensorInner X (starMProd M A X)

theorem isStarMPSD_def {n n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (A : Fin n → Fin n → Fin n₃ → ℝ) :
    IsStarMPSD M A =
      (IsStarMHermitian M A ∧
        ∀ X : Fin n → Fin 1 → Fin n₃ → ℝ, 0 ≤ tensorInner X (starMProd M A X)) := by rfl

@[simp, grind =]
theorem isStarMPSD_iff {n n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (A : Fin n → Fin n → Fin n₃ → ℝ) :
    IsStarMPSD M A ↔
      IsStarMHermitian M A ∧
        ∀ X : Fin n → Fin 1 → Fin n₃ → ℝ, 0 ≤ tensorInner X (starMProd M A X) := by rfl

theorem IsStarMPSD.isStarMHermitian {n n₃ : ℕ} {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    {A : Fin n → Fin n → Fin n₃ → ℝ} (hA : IsStarMPSD M A) : IsStarMHermitian M A := by
  rw [isStarMPSD_iff] at hA
  exact hA.1

theorem IsStarMPSD.nonneg {n n₃ : ℕ} {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    {A : Fin n → Fin n → Fin n₃ → ℝ} (hA : IsStarMPSD M A)
    (X : Fin n → Fin 1 → Fin n₃ → ℝ) : 0 ≤ tensorInner X (starMProd M A X) := by
  rw [isStarMPSD_iff] at hA
  exact hA.2 X

private lemma isStarMHermitian_zero_real {n n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) ℝ) :
    IsStarMHermitian M (0 : Fin n → Fin n → Fin n₃ → ℝ) := by
  rw [isStarMHermitian_iff, starMConjTranspose_def]
  have hz : (fun (i j : Fin n) (k : Fin n₃) ↦
      star (mode3Prod (0 : Fin n → Fin n → Fin n₃ → ℝ) M j i k)) = 0 := by
    ext i j k; rw [mode3Prod_zero]; simp
  rw [hz, mode3Prod_zero]

private lemma isStarMHermitian_add_real {n n₃ : ℕ} {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    {A B : Fin n → Fin n → Fin n₃ → ℝ} (hA : IsStarMHermitian M A)
    (hB : IsStarMHermitian M B) : IsStarMHermitian M (A + B) := by
  rw [isStarMHermitian_iff] at hA hB ⊢
  rw [starMConjTranspose_def]
  have hsum : (fun (i j : Fin n) (k : Fin n₃) ↦ star (mode3Prod (A + B) M j i k)) =
      (fun i j k ↦ star (mode3Prod A M j i k)) + (fun i j k ↦ star (mode3Prod B M j i k)) := by
    ext i j k; rw [mode3Prod_add]; simp
  rw [hsum, mode3Prod_add, ← starMConjTranspose_def, ← starMConjTranspose_def, hA, hB]

private lemma isStarMHermitian_smul_real {n n₃ : ℕ} {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (c : ℝ) {A : Fin n → Fin n → Fin n₃ → ℝ} (hA : IsStarMHermitian M A) :
    IsStarMHermitian M (c • A) := by
  rw [isStarMHermitian_iff] at hA ⊢
  rw [starMConjTranspose_def]
  have hsm : (fun (i j : Fin n) (k : Fin n₃) ↦ star (mode3Prod (c • A) M j i k)) =
      c • fun i j k ↦ star (mode3Prod A M j i k) := by
    ext i j k; rw [mode3Prod_smul]; simp
  rw [hsm, mode3Prod_smul, ← starMConjTranspose_def, hA]

/-- The zero tensor is $\star_M$-PSD for any transformation matrix $M$. -/
theorem isStarMPSD_zero {n n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) ℝ) :
    IsStarMPSD M (0 : Fin n → Fin n → Fin n₃ → ℝ) :=
  ⟨isStarMHermitian_zero_real M, fun X ↦ by simp⟩

/-- The sum of two $\star_M$-PSD tensors is $\star_M$-PSD. -/
theorem IsStarMPSD.add {n n₃ : ℕ} {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    {A B : Fin n → Fin n → Fin n₃ → ℝ} (hA : IsStarMPSD M A) (hB : IsStarMPSD M B) :
    IsStarMPSD M (A + B) := by
  refine ⟨isStarMHermitian_add_real hA.isStarMHermitian hB.isStarMHermitian, fun X ↦ ?_⟩
  rw [starMProd_add_left, tensorInner_add_right]
  exact add_nonneg (hA.nonneg X) (hB.nonneg X)

/-- A nonnegative scalar multiple of a $\star_M$-PSD tensor is $\star_M$-PSD. -/
theorem IsStarMPSD.smul {n n₃ : ℕ} {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    {A : Fin n → Fin n → Fin n₃ → ℝ} (hA : IsStarMPSD M A) {c : ℝ} (hc : 0 ≤ c) :
    IsStarMPSD M (c • A) := by
  refine ⟨isStarMHermitian_smul_real c hA.isStarMHermitian, fun X ↦ ?_⟩
  rw [starMProd_smul_left, tensorInner_smul_right]
  exact mul_nonneg hc (hA.nonneg X)

/-- The set of $\star_M$-PSD tensors $\mathrm{PSD}_M^n$ is convex. -/
theorem convex_setOf_isStarMPSD {n n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) ℝ) :
    Convex ℝ {A : Fin n → Fin n → Fin n₃ → ℝ | IsStarMPSD M A} := by
  intro A hA B hB a b ha hb _
  exact (hA.smul ha).add (hB.smul hb)

/-- The $\star_M$-PSD cone $\mathrm{PSD}_M^n$ as a `ConvexCone`. -/
def starMPSDConvexCone (n n₃ : ℕ) (M : Matrix (Fin n₃) (Fin n₃) ℝ) :
    ConvexCone ℝ (Fin n → Fin n → Fin n₃ → ℝ) where
  carrier := {A | IsStarMPSD M A}
  smul_mem' _ hc _ hA := hA.smul hc.le
  add_mem' _ hA _ hB := hA.add hB

@[simp, grind =]
theorem mem_starMPSDConvexCone {n n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (A : Fin n → Fin n → Fin n₃ → ℝ) :
    A ∈ starMPSDConvexCone n n₃ M ↔ IsStarMPSD M A := by rfl

/-- The $\star_M$-PSD cone $\mathrm{PSD}_M^n$ as a `PointedCone`. -/
def starMPSDPointedCone (n n₃ : ℕ) (M : Matrix (Fin n₃) (Fin n₃) ℝ) :
    PointedCone ℝ (Fin n → Fin n → Fin n₃ → ℝ) where
  carrier := {A | IsStarMPSD M A}
  zero_mem' := isStarMPSD_zero M
  add_mem' hA hB := hA.add hB
  smul_mem' c _ hA := hA.smul c.2

@[simp, grind =]
theorem mem_starMPSDPointedCone {n n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (A : Fin n → Fin n → Fin n₃ → ℝ) :
    A ∈ starMPSDPointedCone n n₃ M ↔ IsStarMPSD M A := by rfl

end DefinitionAndCone

/-! ### 2. Dependence on the Transformation Matrix $M$ -/

section DependenceOnM

/-- The $2 \times 2$ orthogonal Hadamard/Haar matrix
$H = \frac{1}{\sqrt{2}} \begin{bmatrix} 1 & 1 \\ 1 & -1 \end{bmatrix}$. -/
noncomputable def hadamard2 : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / Real.sqrt 2) • !![1, 1; 1, -1]

theorem hadamard2_def : hadamard2 = (1 / Real.sqrt 2) • !![1, 1; 1, -1] := by rfl

@[simp, grind =]
theorem hadamard2_apply (i j : Fin 2) :
    hadamard2 i j = (1 / Real.sqrt 2) * !![(1 : ℝ), 1; 1, -1] i j := by rfl

theorem hadamard2_transpose : hadamard2ᵀ = hadamard2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem hadamard2_mul_self : hadamard2 * hadamard2 = 1 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hinv : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [one_div, ← mul_inv, hsq, one_div]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hadamard2_apply, Matrix.one_apply,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  · calc (1 / Real.sqrt 2) * 1 * ((1 / Real.sqrt 2) * 1) +
          (1 / Real.sqrt 2) * 1 * ((1 / Real.sqrt 2) * 1)
        = 2 * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) := by ring
      _ = 1 := by rw [hinv]; norm_num
  · simp
  · simp
  · calc (1 / Real.sqrt 2) * 1 * ((1 / Real.sqrt 2) * 1) +
          (1 / Real.sqrt 2) * (-1) * ((1 / Real.sqrt 2) * (-1))
        = 2 * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) := by ring
      _ = 1 := by rw [hinv]; norm_num

theorem hadamard2_mem_orthogonalGroup : hadamard2 ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  simpa [Matrix.star_eq_conjTranspose, hadamard2_transpose] using hadamard2_mul_self

/-- The $2 \times 2 \times 2$ tensor with frontal slices $\mathrm{diag}(0, 1)$ and
$\mathrm{diag}(1, 0)$, demonstrating that $\star_M$-positive semidefiniteness depends on $M$. -/
def depWitnessTensor : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun i j k ↦ if k = 0 then !![0, 0; 0, 1] i j else !![1, 0; 0, 0] i j

theorem depWitnessTensor_def :
    depWitnessTensor =
      fun i j k ↦ if k = 0 then !![0, 0; 0, 1] i j else !![1, 0; 0, 0] i j := by rfl

@[simp, grind =]
theorem depWitnessTensor_apply (i j k : Fin 2) :
    depWitnessTensor i j k = if k = 0 then !![0, 0; 0, 1] i j else !![1, 0; 0, 0] i j := by rfl

@[simp]
theorem frontalSlice_depWitnessTensor_zero :
    frontalSlice depWitnessTensor 0 = !![0, 0; 0, 1] := by
  ext i j; simp

@[simp]
theorem frontalSlice_depWitnessTensor_one :
    frontalSlice depWitnessTensor 1 = !![1, 0; 0, 0] := by
  ext i j; simp

/-- The witness tensor `depWitnessTensor` is $\star_I$-PSD. -/
theorem isStarMPSD_one_depWitnessTensor :
    IsStarMPSD (1 : Matrix (Fin 2) (Fin 2) ℝ) depWitnessTensor := by
  refine ⟨?_, fun X ↦ ?_⟩
  · rw [isStarMHermitian_real_iff isUnit_one]
    intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  · simp only [tensorInner_def, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, star_trivial,
      starMProd_apply_tube, tubeStarM_def, mode3Prod_one, inv_one, mode3Prod_apply,
      hadamardTube_apply, tubeOf_apply, depWitnessTensor_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, ite_mul, Matrix.one_mulVec, Finset.sum_ite_irrel, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_ite, ↓reduceIte, one_ne_zero,
      Finset.sum_singleton, zero_mul, add_zero, mul_zero, one_mul, zero_add]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- The witness tensor `depWitnessTensor` is not $\star_H$-PSD for $H = \mathrm{hadamard2}$. -/
theorem not_isStarMPSD_hadamard2_depWitnessTensor :
    ¬ IsStarMPSD hadamard2 depWitnessTensor := by
  intro hPSD
  let X : Fin 2 → Fin 1 → Fin 2 → ℝ := fun i _ k ↦ if i = 0 then ![1, -1] k else 0
  have hnonneg := hPSD.nonneg X
  have hunit : IsUnit hadamard2 :=
    ⟨⟨hadamard2, hadamard2, hadamard2_mul_self, hadamard2_mul_self⟩, rfl⟩
  rw [← tensorInner_mode3Prod_orthogonal hadamard2_mem_orthogonalGroup X
    (starMProd hadamard2 depWitnessTensor X), mode3Prod_starMProd hunit] at hnonneg
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hX0 : mode3Prod X hadamard2 0 0 0 = 0 := by
    rw [mode3Prod_apply_eq_sum, Fin.sum_univ_two]; simp [X]
  have hX1 : mode3Prod X hadamard2 0 0 1 = 2 / Real.sqrt 2 := by
    rw [mode3Prod_apply_eq_sum, Fin.sum_univ_two]
    simp only [Fin.isValue, hadamard2_apply, one_div, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, mul_one, mul_neg,
      neg_neg, X, ↓reduceIte]
    rw [← two_mul, ← div_eq_mul_inv]
  have hXrow : ∀ k : Fin 2, mode3Prod X hadamard2 1 0 k = 0 := fun k ↦ by
    rw [mode3Prod_apply_eq_sum, Fin.sum_univ_two]; simp [X]
  have hA00 : mode3Prod depWitnessTensor hadamard2 0 0 1 = -(1 / Real.sqrt 2) := by
    rw [mode3Prod_apply_eq_sum, Fin.sum_univ_two]; simp [one_div]
  have hA01 : ∀ k : Fin 2, mode3Prod depWitnessTensor hadamard2 0 1 k = 0 := fun k ↦ by
    rw [mode3Prod_apply_eq_sum, Fin.sum_univ_two]; simp
  have hval : tensorInner (mode3Prod X hadamard2)
      (faceProd (mode3Prod depWitnessTensor hadamard2) (mode3Prod X hadamard2)) =
      -(Real.sqrt 2) := by
    simp only [tensorInner_def, star_trivial, Fin.sum_univ_two, Fin.sum_univ_one, faceProd_apply]
    rw [hX0, hX1, hXrow 0, hXrow 1, hA00, hA01 1]
    simp only [zero_mul, mul_zero, add_zero, zero_add]
    calc (2 / Real.sqrt 2) * (-(1 / Real.sqrt 2) * (2 / Real.sqrt 2))
        = -(4 / ((Real.sqrt 2 * Real.sqrt 2) * Real.sqrt 2)) := by ring
      _ = -(2 / Real.sqrt 2) := by rw [hsq]; ring
      _ = -(Real.sqrt 2) := by rw [neg_inj, div_eq_iff hsqrt_pos.ne', hsq]
  linarith

end DependenceOnM

/-! ### 3. Matrix Representative Characterization (`prop:MPSD_BlockMat`) -/

section MatrixRepresentative

private lemma isUnit_of_mem_orthogonalGroup {n₃ : ℕ} {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) : IsUnit M :=
  ⟨⟨M, Mᵀ, (Matrix.mem_orthogonalGroup_iff (A := M)).mp hM,
    (Matrix.mem_orthogonalGroup_iff' (A := M)).mp hM⟩, rfl⟩

private lemma inv_eq_transpose_of_mem_orthogonalGroup {n₃ : ℕ} {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) : M⁻¹ = Mᵀ :=
  Matrix.inv_eq_left_inv ((Matrix.mem_orthogonalGroup_iff' (A := M)).mp hM)

/-- Embeds an orthogonal real matrix $M \in \mathrm{O}_{n_3}(\mathbb{R})$ into
$\mathrm{GL}_{n_3}(\mathbb{R})$. -/
def orthogonalToGL {n₃ : ℕ} {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) :
    Matrix.GeneralLinearGroup (Fin n₃) ℝ :=
  ⟨M, Mᵀ, (Matrix.mem_orthogonalGroup_iff (A := M)).mp hM,
    (Matrix.mem_orthogonalGroup_iff' (A := M)).mp hM⟩

theorem orthogonalToGL_def {n₃ : ℕ} {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) :
    orthogonalToGL hM =
      ⟨M, Mᵀ, (Matrix.mem_orthogonalGroup_iff (A := M)).mp hM,
        (Matrix.mem_orthogonalGroup_iff' (A := M)).mp hM⟩ := by rfl

@[simp, grind =]
theorem coe_orthogonalToGL {n₃ : ℕ} {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) :
    ((orthogonalToGL hM : Matrix (Fin n₃) (Fin n₃) ℝ)) = M := by rfl

theorem coe_inv_orthogonalToGL {n₃ : ℕ} {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) :
    (((orthogonalToGL hM)⁻¹ : Matrix.GeneralLinearGroup (Fin n₃) ℝ) :
      Matrix (Fin n₃) (Fin n₃) ℝ) = Mᵀ := by rfl

/-- Over $\mathbb{R}$, for an orthogonal matrix $M$, `kronMatRep M A` equals
$(I_{n_1} \otimes M^\top) \mathrm{mat}_M(\mathcal{A}) (I_{n_2} \otimes M)$. -/
theorem kronMatRep_eq_transpose_real {n₁ n₂ n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (A : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    kronMatRep M A =
      ((1 : Matrix (Fin n₁) (Fin n₁) ℝ) ⊗ₖ Mᵀ) * matM M A *
        ((1 : Matrix (Fin n₂) (Fin n₂) ℝ) ⊗ₖ M) := by
  rw [kronMatRep_def, inv_eq_transpose_of_mem_orthogonalGroup hM]

theorem isStarMHermitian_iff_isHermitian_kronMatRep {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (A : Fin n → Fin n → Fin n₃ → ℝ) :
    IsStarMHermitian M A ↔ (kronMatRep M A).IsHermitian := by
  have hunit := isUnit_of_mem_orthogonalGroup hM
  rw [isStarMHermitian_iff_matM hunit, kronMatRep_eq_transpose_real hM]
  let U : Matrix (Fin n × Fin n₃) (Fin n × Fin n₃) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M
  have hU_star : Uᴴ = (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Mᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_kronecker,
      Matrix.transpose_one]
  have hU_left : U * Uᴴ = 1 := by
    rw [hU_star, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      (Matrix.mem_orthogonalGroup_iff (A := M)).mp hM, Matrix.one_kronecker_one]
  constructor
  · intro hHerm
    rw [← hU_star]
    exact Matrix.isHermitian_conjTranspose_mul_mul U hHerm
  · intro hHerm
    rw [← hU_star] at hHerm
    have hconj : (U * (Uᴴ * matM M A * U) * Uᴴ).IsHermitian :=
      Matrix.isHermitian_mul_mul_conjTranspose U hHerm
    have heq : U * (Uᴴ * matM M A * U) * Uᴴ = matM M A := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_left, Matrix.one_mul, Matrix.mul_assoc,
        hU_left, Matrix.mul_one]
    rwa [heq] at hconj

/-- Proposition `prop:MPSD_BlockMat` (via `kronMatRep`): for $M \in \mathrm{O}_{n_3}(\mathbb{R})$,
$\mathcal{A} \in \mathrm{PSD}_M^n$ iff `kronMatRep M A` is positive semidefinite. -/
theorem isStarMPSD_iff_posSemidef_kronMatRep {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (A : Fin n → Fin n → Fin n₃ → ℝ) :
    IsStarMPSD M A ↔ (kronMatRep M A).PosSemidef := by
  rw [isStarMPSD_iff, Matrix.posSemidef_iff_dotProduct_mulVec,
    isStarMHermitian_iff_isHermitian_kronMatRep hM]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hX x
    have hx : stackVec ((stackVecLinearEquiv ℝ n n₃).symm x) = x :=
      (stackVecLinearEquiv ℝ n n₃).apply_symm_apply x
    have hquad := hX ((stackVecLinearEquiv ℝ n n₃).symm x)
    rwa [tensorInner_eq_dotProduct_stackVec, stackVec_starMProd, hx] at hquad
  · intro hx X
    rw [tensorInner_eq_dotProduct_stackVec, stackVec_starMProd]
    exact hx (stackVec X)

/-- Proposition `prop:MPSD_BlockMat`: for $M \in \mathrm{O}_{n_3}(\mathbb{R})$,
$\mathcal{A} \in \mathrm{PSD}_M^n$ iff
$(I_n \otimes M^\top) \mathrm{mat}_M(\mathcal{A}) (I_n \otimes M)$ is positive semidefinite. -/
theorem isStarMPSD_iff_posSemidef_matRep {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (A : Fin n → Fin n → Fin n₃ → ℝ) :
    IsStarMPSD M A ↔
      (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Mᵀ) * matM M A *
        ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M)).PosSemidef := by
  rw [← kronMatRep_eq_transpose_real hM A]
  exact isStarMPSD_iff_posSemidef_kronMatRep hM A

end MatrixRepresentative

/-! ### 4. Semidefiniteness in the Transform Domain (`prop:slices`) -/

section TransformSlices

private lemma trace_conjTranspose_mul_col_mulVec {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin 1) ℝ) :
    (Xᴴ * (B * X)).trace = star (fun i ↦ X i 0) ⬝ᵥ (B *ᵥ fun i ↦ X i 0) := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_one, Matrix.mul_apply,
    Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, Pi.star_apply]

/-- Proposition `prop:slices` (slicewise form): for $M \in \mathrm{O}_{n_3}(\mathbb{R})$,
$\mathcal{A} \in \mathrm{PSD}_M^n$ iff every transformed frontal slice
$(\mathcal{A} \times_3 M)_{:,:,k}$ is positive semidefinite. -/
theorem isStarMPSD_iff_forall_posSemidef_frontalSlice {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (A : Fin n → Fin n → Fin n₃ → ℝ) :
    IsStarMPSD M A ↔ ∀ k : Fin n₃, (frontalSlice (mode3Prod A M) k).PosSemidef := by
  have hunit := isUnit_of_mem_orthogonalGroup hM
  have hMMT : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (A := M)).mp hM
  constructor
  · intro hPSD k
    have hHerm : (frontalSlice (mode3Prod A M) k).IsHermitian :=
      (isStarMHermitian_iff_frontalSlice hunit A).mp hPSD.isStarMHermitian k
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
    let Xhat : Fin n → Fin 1 → Fin n₃ → ℝ := fun i _ l ↦ if l = k then x i else 0
    let X : Fin n → Fin 1 → Fin n₃ → ℝ := mode3Prod Xhat Mᵀ
    have hXhat : mode3Prod X M = Xhat := mode3Prod_inv_cancel Xhat hMMT
    have hquad : tensorInner X (starMProd M A X) =
        star x ⬝ᵥ (frontalSlice (mode3Prod A M) k *ᵥ x) := by
      rw [← tensorInner_mode3Prod_orthogonal hM X (starMProd M A X),
        mode3Prod_starMProd hunit, hXhat, tensorInner_eq_sum_frontalSlice,
        Finset.sum_eq_single k]
      · rw [frontalSlice_faceProd, show frontalSlice Xhat k = Matrix.of fun i (_ : Fin 1) ↦ x i
          by ext i j; simp [Xhat]]
        exact trace_conjTranspose_mul_col_mulVec _ _
      · intro l _ hlk
        simp [show frontalSlice Xhat l = 0 by ext i j; simp [Xhat, hlk]]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    rw [← hquad]
    exact hPSD.nonneg X
  · intro hSlices
    refine ⟨(isStarMHermitian_iff_frontalSlice hunit A).mpr
      fun k ↦ (hSlices k).isHermitian, fun X ↦ ?_⟩
    rw [← tensorInner_mode3Prod_orthogonal hM X (starMProd M A X),
      mode3Prod_starMProd hunit, tensorInner_eq_sum_frontalSlice]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [frontalSlice_faceProd, trace_conjTranspose_mul_col_mulVec]
    exact (hSlices k).dotProduct_mulVec_nonneg (fun i ↦ frontalSlice (mode3Prod X M) k i 0)

/-- Proposition `prop:slices`: for $M \in \mathrm{O}_{n_3}(\mathbb{R})$,
$\mathcal{A} \in \mathrm{PSD}_M^n$ iff $\mathrm{bdiag}(\mathcal{A} \times_3 M)$ is positive
semidefinite. -/
theorem isStarMPSD_iff_posSemidef_bdiag {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (A : Fin n → Fin n → Fin n₃ → ℝ) :
    IsStarMPSD M A ↔ (bdiag (mode3Prod A M)).PosSemidef := by
  rw [isStarMPSD_iff_forall_posSemidef_frontalSlice hM, posSemidef_bdiag_iff]

end TransformSlices

/-! ### 5. Factorization of $f$-Diagonal $\star_M$-PSD Tensors (`lem:diag_PSD`) -/

section FDiagonalPSD

/-- Every real f-diagonal square tensor is $\star_M$-symmetric for any invertible $M$. -/
theorem IsFDiagonal.isStarMHermitian_real {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : IsUnit M)
    {A : Fin n → Fin n → Fin n₃ → ℝ} (hA : IsFDiagonal A) :
    IsStarMHermitian M A := by
  rw [isStarMHermitian_real_iff hM]
  intro i j k
  by_cases hij : i = j
  · subst hij; rfl
  · rw [hA j i k (Fin.val_ne_of_ne (Ne.symm hij)), hA i j k (Fin.val_ne_of_ne hij)]

/-- Mode-3 transformation preserves the f-diagonal property. -/
theorem IsFDiagonal.mode3Prod {𝕜 : Type*} [CommSemiring 𝕜] {n₁ n₂ n₃ p : ℕ}
    {A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜} (hA : IsFDiagonal A)
    (M : Matrix (Fin p) (Fin n₃) 𝕜) :
    IsFDiagonal (mode3Prod A M) := by
  intro i j l hij
  rw [mode3Prod_apply_eq_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [hA i j k hij, mul_zero]

/-- Lemma `lem:diag_PSD`: for $M \in \mathrm{O}_{n_3}(\mathbb{R})$ and an f-diagonal tensor
$\mathcal{A} \in \mathbb{R}_M^{n \times n}$, $\mathcal{A}$ is $\star_M$-PSD iff every diagonal
tube $\mathcal{A}_{i,i,:}$ is a square in $\mathbb{R}_M$. -/
theorem isStarMPSD_iff_forall_isSquare_of_isFDiagonal {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {A : Fin n → Fin n → Fin n₃ → ℝ} (hA : IsFDiagonal A) :
    IsStarMPSD M A ↔
      ∀ i : Fin n, IsSquare (⟨tubeOf A i i⟩ : TubeAlg (orthogonalToGL hM)) := by
  have hunit := isUnit_of_mem_orthogonalGroup hM
  have hMMT : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (A := M)).mp hM
  have hAhat : IsFDiagonal (mode3Prod A M) := hA.mode3Prod M
  constructor
  · intro hPSD i
    rw [isSquare_tubeAlg_iff]
    intro l
    let X : Fin n → Fin 1 → Fin n₃ → ℝ :=
      fun j _ ↦ if j = i then Mᵀ *ᵥ Pi.single l (1 : ℝ) else 0
    have hXhat : ∀ j r,
        mode3Prod X M j 0 r = if j = i then (Pi.single l (1 : ℝ) : Fin n₃ → ℝ) r else 0 := by
      intro j r
      by_cases hji : j = i
      · subst hji
        simp only [mode3Prod_apply, X, ↓reduceIte]
        rw [Matrix.mulVec_mulVec, hMMT, Matrix.one_mulVec]
      · simp only [hji, ite_false, mode3Prod_apply, X, Pi.zero_apply]
        rw [show (fun (_ : Fin n₃) ↦ (0 : ℝ)) = 0 from rfl, Matrix.mulVec_zero, Pi.zero_apply]
    have hterm : ∀ j r,
        mode3Prod X M j 0 r * faceProd (mode3Prod A M) (mode3Prod X M) j 0 r =
          if j = i then if r = l then (M *ᵥ vec (tubeOf A i i)) l else 0 else 0 := by
      intro j r
      by_cases hji : j = i
      · subst hji
        by_cases hrl : r = l
        · subst hrl
          have hl : mode3Prod X M j 0 r = 1 := by rw [hXhat]; simp
          rw [hl, one_mul, faceProd_apply, Finset.sum_eq_single j]
          · rw [hl, mul_one]; simp [mode3Prod_apply, vec_def]
          · intro s _ hsj; rw [hAhat j s r (Fin.val_ne_of_ne hsj.symm), zero_mul]
          · intro hj; exact False.elim (hj (Finset.mem_univ j))
        · have hr0 : mode3Prod X M j 0 r = 0 := by rw [hXhat]; simp [hrl]
          rw [hr0, zero_mul]; simp [hrl]
      · have hj0 : mode3Prod X M j 0 r = 0 := by rw [hXhat, ite_eq_right hji]
        rw [hj0, zero_mul]; simp [hji]
    have hinner : tensorInner X (starMProd M A X) = (M *ᵥ vec (tubeOf A i i)) l := by
      rw [← tensorInner_mode3Prod_orthogonal hM X (starMProd M A X),
        mode3Prod_starMProd hunit, tensorInner_def]
      simp only [star_trivial, Fin.sum_univ_one]
      simp_rw [hterm]
      simp
    rw [coe_orthogonalToGL, ← hinner]
    exact hPSD.nonneg X
  · intro hsq
    refine ⟨hA.isStarMHermitian_real hunit, fun X ↦ ?_⟩
    choose b hb using hsq
    rw [← tensorInner_mode3Prod_orthogonal hM X (starMProd M A X),
      mode3Prod_starMProd hunit, tensorInner_def]
    simp only [star_trivial, Fin.sum_univ_one]
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
    rw [faceProd_apply, Finset.sum_eq_single i]
    · have hai : mode3Prod A M i i k = ((M *ᵥ vec (b i).toTube) k) ^ 2 := by
        let e := tubeAlgEquivIdentity (orthogonalToGL hM)
        have hk := congrArg (fun t ↦ (e t).toTube 0 0 k) (hb i)
        rw [map_mul] at hk
        simpa [e, toTube_mul, tubeStarM_def, mode3Prod_one, hadamardTube_apply,
          mode3Prod_apply, vec_def, sq] using hk
      rw [hai, show mode3Prod X M i 0 k * (((M *ᵥ vec (b i).toTube) k) ^ 2 *
          mode3Prod X M i 0 k) = ((M *ᵥ vec (b i).toTube) k * mode3Prod X M i 0 k) ^ 2 by ring]
      exact sq_nonneg _
    · intro j _ hji; rw [hAhat i j k (Fin.val_ne_of_ne hji.symm), zero_mul]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))

end FDiagonalPSD

/-! ### 6. $\star_M$-Determinant, $\star_M$-Principal Minors, and `prop:M_det_square` -/

section DeterminantAndMinors

/-- For an invertible matrix $M \in \mathrm{GL}_{n_3}(\mathbb{k})$ and slice index $k$,
evaluation at the $k$-th transformed slice gives a ring homomorphism
$\mathbb{k}_M \to \mathbb{k}$. -/
noncomputable def tubeAlgSliceEval {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (k : Fin n₃) : TubeAlg M →+* 𝕜 where
  toFun a := ((M : Matrix (Fin n₃) (Fin n₃) 𝕜) *ᵥ vec a.toTube) k
  map_one' := by
    have hMM : (M : Matrix (Fin n₃) (Fin n₃) 𝕜) * (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (Matrix.isUnits_det_units M)
    simp [toTube_one, vec_tubeId, Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
  map_mul' a b := by
    have hmul : ((M : Matrix (Fin n₃) (Fin n₃) 𝕜) *ᵥ vec (a * b).toTube) k =
        (tubeAlgEquivIdentity M (a * b)).toTube 0 0 k := rfl
    rw [hmul, map_mul]
    simp [toTube_mul, tubeStarM_def, mode3Prod_one, hadamardTube_apply, Matrix.one_mulVec,
      vec_def]
  map_zero' := by simp [toTube_zero, Matrix.mulVec_zero]
  map_add' a b := by simp [toTube_add, vec_add, Matrix.mulVec_add]

theorem tubeAlgSliceEval_def {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (k : Fin n₃) (a : TubeAlg M) :
    tubeAlgSliceEval M k a = ((M : Matrix (Fin n₃) (Fin n₃) 𝕜) *ᵥ vec a.toTube) k := by rfl

@[simp, grind =]
theorem tubeAlgSliceEval_apply {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (k : Fin n₃) (a : TubeAlg M) :
    tubeAlgSliceEval M k a = mode3Prod a.toTube (M : Matrix (Fin n₃) (Fin n₃) 𝕜) 0 0 k := by rfl

/-- The $\star_M$-determinant `\label{eq:M_det}` of a square tensor
$\mathcal{A} \in \mathbb{k}_M^{n \times n}$, defined by the Leibniz expansion in $\mathbb{k}_M$.
-/
noncomputable def starMDet {𝕜 : Type*} [CommRing 𝕜] {n n₃ : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (A : Fin n → Fin n → Fin n₃ → 𝕜) :
    TubeAlg M :=
  ∑ σ : Equiv.Perm (Fin n),
    (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, (⟨tubeOf A i (σ i)⟩ : TubeAlg M)

theorem starMDet_def {𝕜 : Type*} [CommRing 𝕜] {n n₃ : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (A : Fin n → Fin n → Fin n₃ → 𝕜) :
    starMDet M A =
      ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, (⟨tubeOf A i (σ i)⟩ : TubeAlg M) := by rfl

/-- The $\star_M$-determinant equals the matrix determinant over the commutative ring
`TubeAlg M`. -/
theorem starMDet_eq_det {𝕜 : Type*} [CommRing 𝕜] {n n₃ : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (A : Fin n → Fin n → Fin n₃ → 𝕜) :
    starMDet M A = (Matrix.of fun i j ↦ (⟨tubeOf A i j⟩ : TubeAlg M)).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  rfl

/-- Equation `\label{eq:vec_detM}` in the transform domain: transforming $\det_M(\mathcal{A})$
by $M$ yields the determinants of the transformed frontal slices
$\det((\mathcal{A} \times_3 M)_{:,:,k})$. -/
theorem vec_mode3Prod_starMDet_eq_det {𝕜 : Type*} [CommRing 𝕜] {n n₃ : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (A : Fin n → Fin n → Fin n₃ → 𝕜)
    (k : Fin n₃) :
    vec (mode3Prod (starMDet M A).toTube (M : Matrix (Fin n₃) (Fin n₃) 𝕜)) k =
      (frontalSlice (mode3Prod A (M : Matrix (Fin n₃) (Fin n₃) 𝕜)) k).det := by
  change tubeAlgSliceEval M k (starMDet M A) = _
  rw [starMDet_eq_det, RingHom.map_det, RingHom.mapMatrix_apply]
  rfl

/-- Equation `\label{eq:vec_detM}` in spatial coordinates for orthogonal $M$:
$\mathrm{vec}(\det_M(\mathcal{A})) = M^\top [\det(\widehat{\mathcal{A}}_{:,:,k})]_k$. -/
theorem vec_starMDet_eq_transpose_mulVec_det {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (A : Fin n → Fin n → Fin n₃ → ℝ) :
    vec (starMDet (orthogonalToGL hM) A).toTube =
      Mᵀ *ᵥ fun k ↦ (frontalSlice (mode3Prod A M) k).det := by
  have hMTM : Mᵀ * M = 1 := (Matrix.mem_orthogonalGroup_iff' (A := M)).mp hM
  have hvec : (fun k ↦ (frontalSlice (mode3Prod A M) k).det) =
      M *ᵥ vec (starMDet (orthogonalToGL hM) A).toTube :=
    funext fun k ↦ (vec_mode3Prod_starMDet_eq_det (orthogonalToGL hM) A k).symm
  rw [hvec, Matrix.mulVec_mulVec, hMTM, Matrix.one_mulVec]

/-- The $\star_M$-principal minor `\label{eq:principal_minor}` of $\mathcal{A}$ indexed by
$J \subseteq [n]$, ordered strictly increasingly via `J.orderEmbOfFin rfl`. -/
noncomputable def starMPrincipalMinor {𝕜 : Type*} [CommRing 𝕜] {n n₃ : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (A : Fin n → Fin n → Fin n₃ → 𝕜)
    (J : Finset (Fin n)) : TubeAlg M :=
  starMDet M (fun a b ↦ A (J.orderEmbOfFin rfl a) (J.orderEmbOfFin rfl b))

theorem starMPrincipalMinor_def {𝕜 : Type*} [CommRing 𝕜] {n n₃ : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (A : Fin n → Fin n → Fin n₃ → 𝕜)
    (J : Finset (Fin n)) :
    starMPrincipalMinor M A J =
      starMDet M (fun a b ↦ A (J.orderEmbOfFin rfl a) (J.orderEmbOfFin rfl b)) := by rfl

@[simp]
theorem starMPrincipalMinor_empty {𝕜 : Type*} [CommRing 𝕜] {n n₃ : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (A : Fin n → Fin n → Fin n₃ → 𝕜) :
    starMPrincipalMinor M A ∅ = 1 := by
  rw [starMPrincipalMinor_def, starMDet_eq_det]
  exact Matrix.det_eq_one_of_card_eq_zero (by rw [Fintype.card_fin, Finset.card_empty])

/-- Bridge between $\star_M$-principal minors in the transform domain and `Matrix.principalMinor`
of the transformed frontal slices. -/
theorem vec_mode3Prod_starMPrincipalMinor_eq_principalMinor {𝕜 : Type*} [CommRing 𝕜]
    {n n₃ : ℕ} (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜)
    (A : Fin n → Fin n → Fin n₃ → 𝕜) (J : Finset (Fin n)) (k : Fin n₃) :
    vec (mode3Prod (starMPrincipalMinor M A J).toTube (M : Matrix (Fin n₃) (Fin n₃) 𝕜)) k =
      (frontalSlice (mode3Prod A (M : Matrix (Fin n₃) (Fin n₃) 𝕜)) k).principalMinor J := by
  rw [starMPrincipalMinor_def, vec_mode3Prod_starMDet_eq_det]
  have hsub :
      frontalSlice
          (mode3Prod (fun a b ↦ A (J.orderEmbOfFin rfl a) (J.orderEmbOfFin rfl b))
            (M : Matrix (Fin n₃) (Fin n₃) 𝕜)) k =
        ((frontalSlice (mode3Prod A (M : Matrix (Fin n₃) (Fin n₃) 𝕜)) k).submatrix
          (Subtype.val : J → Fin n) Subtype.val).submatrix
          (J.orderIsoOfFin rfl).toEquiv (J.orderIsoOfFin rfl).toEquiv := by
    ext a b; simp [frontalSlice_apply, mode3Prod_apply]
  rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.principalMinor_def]

/-- Proposition `prop:M_det_square`: for $M \in \mathrm{O}_{n_3}(\mathbb{R})$, a
$\star_M$-symmetric tensor $\mathcal{A} \in \mathbb{R}_M^{n \times n}$ is $\star_M$-PSD iff
every $\star_M$-principal minor $\det_M(\mathcal{A}_{J,J})$ is a square in $\mathbb{R}_M$. -/
theorem isStarMPSD_iff_forall_isSquare_starMPrincipalMinor {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {A : Fin n → Fin n → Fin n₃ → ℝ} (hA : IsStarMHermitian M A) :
    IsStarMPSD M A ↔
      ∀ J : Finset (Fin n), IsSquare (starMPrincipalMinor (orthogonalToGL hM) A J) := by
  have hunit := isUnit_of_mem_orthogonalGroup hM
  have hHerm : ∀ k : Fin n₃, (frontalSlice (mode3Prod A M) k).IsHermitian :=
    (isStarMHermitian_iff_frontalSlice hunit A).mp hA
  rw [isStarMPSD_iff_forall_posSemidef_frontalSlice hM]
  simp_rw [fun k ↦ (hHerm k).posSemidef_iff_principalMinor_nonneg]
  rw [forall_comm]
  refine forall_congr' fun J ↦ ?_
  rw [isSquare_tubeAlg_iff (orthogonalToGL hM)]
  refine forall_congr' fun k ↦ ?_
  have hval := vec_mode3Prod_starMPrincipalMinor_eq_principalMinor (orthogonalToGL hM) A J k
  simp only [vec_mode3Prod, coe_orthogonalToGL] at hval
  rw [coe_orthogonalToGL, hval]

end DeterminantAndMinors

/-! ### 7. Eigentubes of $\star_M$-PSD Tensors (`prop:square_eigentubes`) -/

section Eigentubes

/-- Scalar multiplication of a tensor $\mathcal{X} \in \mathbb{k}^{n_1 \times n_2 \times n_3}$
by a tube $\mathbf{c} \in \mathbb{k}^{1 \times 1 \times n_3}$, applying $\mathbf{c} \star_M -$
to each tube of $\mathcal{X}$. -/
noncomputable def tubeSMul {𝕜 : Type*} [CommRing 𝕜] {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜)
    (c : Fin 1 → Fin 1 → Fin n₃ → 𝕜) (X : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    Fin n₁ → Fin n₂ → Fin n₃ → 𝕜 :=
  fun i j ↦ vec (tubeStarM M c (tubeOf X i j))

theorem tubeSMul_def {𝕜 : Type*} [CommRing 𝕜] {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜)
    (c : Fin 1 → Fin 1 → Fin n₃ → 𝕜) (X : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    tubeSMul M c X = fun i j ↦ vec (tubeStarM M c (tubeOf X i j)) := by rfl

@[simp, grind =]
theorem tubeSMul_apply_tube {𝕜 : Type*} [CommRing 𝕜] {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜)
    (c : Fin 1 → Fin 1 → Fin n₃ → 𝕜) (X : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜)
    (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    tubeSMul M c X i j k = tubeStarM M c (tubeOf X i j) 0 0 k := by rfl

theorem tubeSMul_eq_starMProd_right {𝕜 : Type*} [CommRing 𝕜] {n n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜)
    (c : Fin 1 → Fin 1 → Fin n₃ → 𝕜) (X : Fin n → Fin 1 → Fin n₃ → 𝕜) :
    tubeSMul M c X = starMProd M X c := by
  ext i j k
  rw [Subsingleton.elim j 0, tubeSMul_apply_tube, starMProd_apply_tube, Fin.sum_univ_one,
    tubeStarM_comm]
  rfl

theorem mode3Prod_tubeSMul {𝕜 : Type*} [CommRing 𝕜] {n₁ n₂ n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M)
    (c : Fin 1 → Fin 1 → Fin n₃ → 𝕜) (X : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜)
    (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    mode3Prod (tubeSMul M c X) M i j k = mode3Prod c M 0 0 k * mode3Prod X M i j k := by
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  rw [mode3Prod_apply]
  have htube : (fun s ↦ tubeSMul M c X i j s) =
      M⁻¹ *ᵥ vec (hadamardTube (mode3Prod c M) (mode3Prod (tubeOf X i j) M)) :=
    funext fun s ↦ by
      rw [tubeSMul_apply_tube]
      exact congrFun (vec_mode3Prod (hadamardTube (mode3Prod c M) (mode3Prod (tubeOf X i j) M))
        M⁻¹) s
  rw [htube, Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
  rfl

@[simp]
theorem frontalSlice_mode3Prod_tubeSMul {𝕜 : Type*} [CommRing 𝕜] {n₁ n₂ n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M)
    (c : Fin 1 → Fin 1 → Fin n₃ → 𝕜) (X : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (k : Fin n₃) :
    frontalSlice (mode3Prod (tubeSMul M c X) M) k =
      mode3Prod c M 0 0 k • frontalSlice (mode3Prod X M) k := by
  ext i j
  rw [frontalSlice_apply, Matrix.smul_apply, frontalSlice_apply, smul_eq_mul,
    mode3Prod_tubeSMul hM]

/-- Proposition `prop:square_eigentubes`: if $\mathcal{A} \in \mathrm{PSD}_M^n$,
$\mathcal{A} \star_M \mathcal{X} = \boldsymbol{\lambda} \star_M \mathcal{X}$, and every
transformed frontal slice $(\mathcal{X} \times_3 M)_{:,:,k}$ is nonzero, then
$\boldsymbol{\lambda}$ is a square in $\mathbb{R}_M$. -/
theorem isSquare_eigentube_of_isStarMPSD {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {A : Fin n → Fin n → Fin n₃ → ℝ} (hA : IsStarMPSD M A)
    {X : Fin n → Fin 1 → Fin n₃ → ℝ}
    (flam : TubeAlg (orthogonalToGL hM))
    (heig : starMProd M A X = tubeSMul M flam.toTube X)
    (hnonzero : ∀ k : Fin n₃, frontalSlice (mode3Prod X M) k ≠ 0) :
    IsSquare flam := by
  have hunit := isUnit_of_mem_orthogonalGroup hM
  have hSlices := (isStarMPSD_iff_forall_posSemidef_frontalSlice hM A).mp hA
  rw [isSquare_tubeAlg_iff]
  intro k
  let v : Fin n → ℝ := fun i ↦ mode3Prod X M i 0 k
  have hv_ne : v ≠ 0 := fun hv0 ↦ hnonzero k <| by
    ext i j; rw [Subsingleton.elim j 0]; exact congrFun hv0 i
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
  have hv_pos : 0 < star v ⬝ᵥ v := by
    rw [show star v ⬝ᵥ v = ∑ i : Fin n, (v i) ^ 2 by simp [dotProduct, sq]]
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hmulVec : frontalSlice (mode3Prod A M) k *ᵥ v = ((M *ᵥ vec flam.toTube) k) • v := by
    ext i
    have hk := congrArg (fun T ↦ mode3Prod T M i 0 k) heig
    rw [mode3Prod_starMProd hunit, faceProd_apply, mode3Prod_tubeSMul hunit] at hk
    simpa [Matrix.mulVec, dotProduct, v, mode3Prod_apply] using hk
  have hquad : 0 ≤ star v ⬝ᵥ (frontalSlice (mode3Prod A M) k *ᵥ v) :=
    (hSlices k).dotProduct_mulVec_nonneg v
  rw [hmulVec, dotProduct_smul, smul_eq_mul] at hquad
  exact nonneg_of_mul_nonneg_left hquad hv_pos

/-- Counterexample showing that the nonzero-slice hypothesis in `prop:square_eigentubes` is
necessary: with $\mathcal{A} = \mathcal{I}_I \in \mathrm{PSD}_I^2$,
$\mathcal{X}_{:,1,1} = [1, 1]^\top$, $\mathcal{X}_{:,1,2} = [0, 0]^\top$, and
$\boldsymbol{\lambda} = \mathrm{tube}([1, -1]^\top)$, we have
$\mathcal{A} \star_I \mathcal{X} = \boldsymbol{\lambda} \star_I \mathcal{X}$ while
$\boldsymbol{\lambda}$ is not a square in $\mathbb{R}_I$. -/
theorem exists_eigentube_zero_slice_not_isSquare :
    ∃ (A : Fin 2 → Fin 2 → Fin 2 → ℝ) (X : Fin 2 → Fin 1 → Fin 2 → ℝ)
      (flam : TubeAlg (1 : Matrix.GeneralLinearGroup (Fin 2) ℝ)),
      IsStarMPSD (1 : Matrix (Fin 2) (Fin 2) ℝ) A ∧
        starMProd (1 : Matrix (Fin 2) (Fin 2) ℝ) A X =
          tubeSMul (1 : Matrix (Fin 2) (Fin 2) ℝ) flam.toTube X ∧
        (∃ k : Fin 2, frontalSlice (mode3Prod X (1 : Matrix (Fin 2) (Fin 2) ℝ)) k = 0) ∧
        ¬ IsSquare flam := by
  let A : Fin 2 → Fin 2 → Fin 2 → ℝ := faceId 2 2 ℝ
  let X : Fin 2 → Fin 1 → Fin 2 → ℝ := fun _ _ k ↦ if k = 0 then 1 else 0
  let flam : TubeAlg (1 : Matrix.GeneralLinearGroup (Fin 2) ℝ) := ⟨tube ![1, -1]⟩
  refine ⟨A, X, flam, ?_, ?_, ?_, ?_⟩
  · rw [isStarMPSD_iff_forall_posSemidef_frontalSlice (one_mem _)]
    intro k
    rw [show frontalSlice (mode3Prod A (1 : Matrix (Fin 2) (Fin 2) ℝ)) k = 1 by
      simp [A, mode3Prod_one]]
    exact Matrix.PosSemidef.one
  · ext i j k
    rw [Subsingleton.elim j 0]
    have hId : starMId (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 = A := by
      ext r s t; simp [A, starMId_apply, tubeId_def]; split_ifs <;> rfl
    have hlhs := congrArg (fun T ↦ T i 0 k) (starMProd_starMId_left isUnit_one X)
    rw [hId] at hlhs
    have hrhs : tubeSMul (1 : Matrix (Fin 2) (Fin 2) ℝ) flam.toTube X i 0 k =
        (![(1 : ℝ), -1] k) * X i 0 k := by
      simp [tubeSMul_apply_tube, tubeStarM_def, mode3Prod_one, hadamardTube_apply, flam]
    rw [hlhs, hrhs]
    fin_cases k <;> simp [X]
  · exact ⟨1, by ext i j; simp [X, mode3Prod_one]⟩
  · intro hsq
    have hnonneg := (isSquare_tubeAlg_iff 1 flam).mp hsq 1
    simp [flam, Matrix.one_mulVec] at hnonneg
    linarith

end Eigentubes

end Papers.arxiv_2507_12729
