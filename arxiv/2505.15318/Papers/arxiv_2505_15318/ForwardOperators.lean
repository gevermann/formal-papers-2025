module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arghya Sinha, Bhartendu Kumar, Chirayu D.
   Athalye, Kunal N. Chaudhury, "Linear Convergence of Plug-and-Play Algorithms with Kernel
   Denoisers", arXiv:2505.15318 (v1), https://arxiv.org/abs/2505.15318v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15318.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Forward Operator Models, Spectral Norms, and Restricted Nullity Property

Concrete lowpass blur constructions, algebraic properties of inpainting, deblurring, subsampling,
and superresolution forward operators, exact Euclidean operator norms, exact values of
$\|\mathbf{A}\mathbf{e}\|_2^2$ in terms of observation and subsampling rates, closed-form actions
of forward gradient and ADMM reflection steps on the all-ones vector, and the Restricted Nullity
Property with respect to symmetric and kernel denoisers for `arXiv:2505.15318v1`.

## Main declarations

* `Papers.arxiv_2505_15318.uniformBlurMatrix`, `convBlurMatrix`,
  `isBlurMatrix_uniformBlurMatrix`, `isBlurMatrix_convBlurMatrix`: uniform blur
  $\mathbf{A} = \frac{1}{n}\mathbf{e}\mathbf{e}^\top$ and finite abelian group convolution blur
  operators satisfying `IsBlurMatrix`.
* `Papers.arxiv_2505_15318.norm_inpainting_eq_one`, `norm_blur_le_one`, `norm_blur_eq_one`,
  `norm_subsampling_eq_one`, `norm_superresolution_le_one`: spectral norms of linear inverse
  problem forward operators.
* `Papers.arxiv_2505_15318.norm_mulVec_one_sq_of_inpainting`,
  `norm_mulVec_one_sq_of_blur`, `norm_mulVec_one_sq_of_superresolution`: exact expressions for
  $\|\mathbf{A}\mathbf{e}\|_2^2$ and bounds on `inpaintingRate` and `subsamplingRate`.
* `Papers.arxiv_2505_15318.hasRNP_inpainting_of_isSymmetricDenoiser`,
  `hasRNP_inpainting_of_isKernelMatrix`, `hasRNP_blur_of_isSymmetricDenoiser`,
  `hasRNP_blur_of_isKernelMatrix`, `hasRNP_superresolution_of_isSymmetricDenoiser`,
  `hasRNP_superresolution_of_isKernelMatrix`: Restricted Nullity Property for all three forward
  models with symmetric and kernel denoisers.

## Source correspondence

* `manuscript.tex` uniform blur (L372), `assumpA` (L484–489), `rmk:normA` (L494–497),
  `prop:RNP` (L514–521), `rmk:normAe` (L663–666), closed-form forward vectors `eq:Fe`
  (L712, L721–730), Gram nonnegativity (L880).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_15318

open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Concrete Blur Constructions & Forward Model Properties (`assumpA`, `eq:Fe`) -/

section ConcreteBlurs

/-- Uniform blur matrix $A = \frac{1}{n}\mathbf{e}\mathbf{e}^\top$ (`manuscript.tex`, L372). -/
noncomputable def uniformBlurMatrix (ι : Type*) [Fintype ι] : Matrix ι ι ℝ :=
  Matrix.of fun _ _ ↦ (Fintype.card ι : ℝ)⁻¹

theorem uniformBlurMatrix_def (ι : Type*) [Fintype ι] :
    uniformBlurMatrix ι = Matrix.of fun _ _ ↦ (Fintype.card ι : ℝ)⁻¹ := by rfl

@[simp]
theorem uniformBlurMatrix_apply (ι : Type*) [Fintype ι] (i j : ι) :
    uniformBlurMatrix ι i j = (Fintype.card ι : ℝ)⁻¹ := by rfl

theorem uniformBlurMatrix_transpose (ι : Type*) [Fintype ι] :
    (uniformBlurMatrix ι)ᵀ = uniformBlurMatrix ι := by
  ext i j; simp

theorem uniformBlurMatrix_mul_self (ι : Type*) [Fintype ι] :
    uniformBlurMatrix ι * uniformBlurMatrix ι = uniformBlurMatrix ι := by
  ext i j
  have : Nonempty ι := ⟨i⟩
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Matrix.mul_apply]
  simp only [uniformBlurMatrix_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul]

/-- On a nonempty finite index set, `uniformBlurMatrix ι` satisfies `IsBlurMatrix` (`L372`). -/
theorem isBlurMatrix_uniformBlurMatrix (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    IsBlurMatrix (uniformBlurMatrix ι) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [isBlurMatrix_iff, mem_doublyStochastic_iff_sum]
  refine ⟨fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
    simp only [uniformBlurMatrix_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hcard]

/-- Periodic group-convolution blur matrix $(B)_{p,q} = \mathrm{ker}(p - q)$ (`assumpA`). -/
def convBlurMatrix {Ω : Type*} [AddCommGroup Ω] (ker : Ω → ℝ) : Matrix Ω Ω ℝ :=
  Matrix.of fun p q ↦ ker (p - q)

theorem convBlurMatrix_def {Ω : Type*} [AddCommGroup Ω] (ker : Ω → ℝ) :
    convBlurMatrix ker = Matrix.of fun p q ↦ ker (p - q) := by rfl

@[simp]
theorem convBlurMatrix_apply {Ω : Type*} [AddCommGroup Ω] (ker : Ω → ℝ) (p q : Ω) :
    convBlurMatrix ker p q = ker (p - q) := by rfl

/-- Any nonnegative normalized kernel on a finite abelian group defines a blur matrix. -/
theorem isBlurMatrix_convBlurMatrix {Ω : Type*} [AddCommGroup Ω] [Fintype Ω] [DecidableEq Ω]
    {ker : Ω → ℝ} (hnn : ∀ z, 0 ≤ ker z) (hsum : ∑ z, ker z = 1) :
    IsBlurMatrix (convBlurMatrix ker) := by
  rw [isBlurMatrix_iff, mem_doublyStochastic_iff_sum]
  refine ⟨fun p q ↦ hnn (p - q), fun p ↦ ?_, fun q ↦ ?_⟩
  · simpa [convBlurMatrix_apply] using (Equiv.subLeft p).sum_comp ker |>.trans hsum
  · simpa [convBlurMatrix_apply] using (Equiv.subRight q).sum_comp ker |>.trans hsum

end ConcreteBlurs

section BasicModelProperties

variable {m ι : Type*} [DecidableEq ι]

theorem IsInpaintingMatrix.nonempty {A : Matrix ι ι ℝ} (hA : IsInpaintingMatrix A) : Nonempty ι :=
  let ⟨_, i, _⟩ := isInpaintingMatrix_iff.mp hA; ⟨i⟩

theorem IsInpaintingMatrix.diag_zero_or_one {A : Matrix ι ι ℝ} (hA : IsInpaintingMatrix A)
    (i : ι) : A i i = 0 ∨ A i i = 1 := by
  obtain ⟨⟨mask, rfl, hmask⟩, _⟩ := isInpaintingMatrix_iff.mp hA; simpa using hmask i

theorem IsInpaintingMatrix.apply_of_ne {A : Matrix ι ι ℝ} (hA : IsInpaintingMatrix A)
    {i j : ι} (hij : i ≠ j) : A i j = 0 := by
  obtain ⟨⟨mask, rfl, _⟩, _⟩ := isInpaintingMatrix_iff.mp hA; exact diagonal_apply_ne mask hij

theorem IsInpaintingMatrix.eq_diagonal_diag {A : Matrix ι ι ℝ} (hA : IsInpaintingMatrix A) :
    A = diagonal (diag A) := by
  obtain ⟨⟨mask, rfl, _⟩, _⟩ := isInpaintingMatrix_iff.mp hA; simp

theorem IsInpaintingMatrix.transpose_eq {A : Matrix ι ι ℝ} (hA : IsInpaintingMatrix A) : Aᵀ = A :=
  by rw [hA.eq_diagonal_diag, diagonal_transpose]

theorem IsInpaintingMatrix.isSymm {A : Matrix ι ι ℝ} (hA : IsInpaintingMatrix A) : A.IsSymm :=
  hA.transpose_eq

theorem IsInpaintingMatrix.mul_self [Fintype ι] {A : Matrix ι ι ℝ} (hA : IsInpaintingMatrix A) :
    A * A = A := by
  obtain ⟨⟨mask, rfl, hmask⟩, _⟩ := isInpaintingMatrix_iff.mp hA
  rw [diagonal_mul_diagonal]; congr 1; ext i
  rcases hmask i with h0 | h1
  · simp [h0]
  · simp [h1]

theorem IsInpaintingMatrix.transpose_mul_self [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : IsInpaintingMatrix A) : Aᵀ * A = A := by
  rw [hA.transpose_eq, hA.mul_self]

theorem IsInpaintingMatrix.nonneg {A : Matrix ι ι ℝ} (hA : IsInpaintingMatrix A) (i j : ι) :
    0 ≤ A i j := by
  by_cases hij : i = j
  · subst hij; rcases hA.diag_zero_or_one i with h0 | h1 <;> linarith
  · simp [hA.apply_of_ne hij]

theorem IsInpaintingMatrix.diag_le_one {A : Matrix ι ι ℝ} (hA : IsInpaintingMatrix A) (i : ι) :
    A i i ≤ 1 := by
  rcases hA.diag_zero_or_one i with h0 | h1 <;> linarith

theorem IsInpaintingMatrix.mulVec_one_apply [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : IsInpaintingMatrix A) (i : ι) : (A *ᵥ 1) i = A i i := by
  conv_lhs => rw [hA.eq_diagonal_diag]
  simp [mulVec_diagonal]

theorem IsInpaintingMatrix.mulVec_one_ne_zero [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : IsInpaintingMatrix A) : A *ᵥ 1 ≠ 0 := by
  obtain ⟨_, i, hi⟩ := isInpaintingMatrix_iff.mp hA
  intro h0
  have h1 : (A *ᵥ 1) i = 0 := congr_fun h0 i
  rw [hA.mulVec_one_apply, hi] at h1; exact one_ne_zero h1

theorem IsBlurMatrix.nonneg [Fintype ι] {B : Matrix ι ι ℝ} (hB : IsBlurMatrix B) (i j : ι) :
    0 ≤ B i j :=
  nonneg_of_mem_doublyStochastic (isBlurMatrix_iff.mp hB)

theorem IsBlurMatrix.mulVec_one [Fintype ι] {B : Matrix ι ι ℝ} (hB : IsBlurMatrix B) :
    B *ᵥ 1 = 1 :=
  mulVec_one_of_mem_doublyStochastic (isBlurMatrix_iff.mp hB)

theorem IsBlurMatrix.transpose [Fintype ι] {B : Matrix ι ι ℝ} (hB : IsBlurMatrix B) :
    IsBlurMatrix Bᵀ :=
  isBlurMatrix_iff.mpr (transpose_mem_doublyStochastic_iff.mpr (isBlurMatrix_iff.mp hB))

theorem IsBlurMatrix.transpose_mulVec_one [Fintype ι] {B : Matrix ι ι ℝ} (hB : IsBlurMatrix B) :
    Bᵀ *ᵥ 1 = 1 :=
  hB.transpose.mulVec_one

theorem IsBlurMatrix.transpose_mul_self_mulVec_one [Fintype ι] {B : Matrix ι ι ℝ}
    (hB : IsBlurMatrix B) : (Bᵀ * B) *ᵥ 1 = 1 := by
  rw [← mulVec_mulVec, hB.mulVec_one, hB.transpose_mulVec_one]

theorem IsBlurMatrix.transpose_mul_self_nonneg [Fintype ι] {B : Matrix ι ι ℝ}
    (hB : IsBlurMatrix B) (i j : ι) : 0 ≤ (Bᵀ * B) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hB.nonneg k i) (hB.nonneg k j)

theorem IsBlurMatrix.mulVec_one_ne_zero [Fintype ι] [Nonempty ι] {B : Matrix ι ι ℝ}
    (hB : IsBlurMatrix B) : B *ᵥ 1 ≠ 0 := by
  rw [hB.mulVec_one]; obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact fun h0 ↦ one_ne_zero (congr_fun h0 i₀)

theorem IsSubsamplingMatrix.nonempty {S : Matrix m ι ℝ} (hS : IsSubsamplingMatrix S) : Nonempty m :=
  (isSubsamplingMatrix_iff.mp hS).1

theorem IsSubsamplingMatrix.nonempty_right {S : Matrix m ι ℝ} (hS : IsSubsamplingMatrix S) :
    Nonempty ι :=
  let ⟨⟨r₀⟩, emb, _⟩ := isSubsamplingMatrix_iff.mp hS; ⟨emb r₀⟩

theorem IsSubsamplingMatrix.nonneg {S : Matrix m ι ℝ} (hS : IsSubsamplingMatrix S) (r : m)
    (j : ι) : 0 ≤ S r j := by
  obtain ⟨_, emb, hS_eq⟩ := isSubsamplingMatrix_iff.mp hS; rw [hS_eq]; split_ifs <;> norm_num

theorem IsSubsamplingMatrix.mulVec_one [Fintype ι] {S : Matrix m ι ℝ} (hS : IsSubsamplingMatrix S) :
    S *ᵥ 1 = 1 := by
  obtain ⟨_, emb, hS_eq⟩ := isSubsamplingMatrix_iff.mp hS; ext r; simp [mulVec, dotProduct, hS_eq]

theorem IsSubsamplingMatrix.card_le [Fintype m] [Fintype ι] {S : Matrix m ι ℝ}
    (hS : IsSubsamplingMatrix S) : Fintype.card m ≤ Fintype.card ι :=
  let ⟨_, emb, _⟩ := isSubsamplingMatrix_iff.mp hS; Fintype.card_le_of_injective emb emb.injective

theorem IsSubsamplingMatrix.mulVec_one_ne_zero [Fintype ι] {S : Matrix m ι ℝ}
    (hS : IsSubsamplingMatrix S) : S *ᵥ 1 ≠ 0 := by
  obtain ⟨r₀⟩ := hS.nonempty; rw [hS.mulVec_one]; exact fun h0 ↦ one_ne_zero (congr_fun h0 r₀)

theorem IsSuperresolutionMatrix.nonempty [Fintype ι] {A : Matrix m ι ℝ}
    (hA : IsSuperresolutionMatrix A) : Nonempty m :=
  let ⟨_, _, hS, _, _⟩ := isSuperresolutionMatrix_iff.mp hA; hS.nonempty

theorem IsSuperresolutionMatrix.nonempty_right [Fintype ι] {A : Matrix m ι ℝ}
    (hA : IsSuperresolutionMatrix A) : Nonempty ι :=
  let ⟨_, _, hS, _, _⟩ := isSuperresolutionMatrix_iff.mp hA; hS.nonempty_right

theorem IsSuperresolutionMatrix.nonneg [Fintype ι] {A : Matrix m ι ℝ}
    (hA : IsSuperresolutionMatrix A) (r : m) (j : ι) : 0 ≤ A r j := by
  obtain ⟨S, B, hS, hB, rfl⟩ := isSuperresolutionMatrix_iff.mp hA
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hS.nonneg r k) (hB.nonneg k j)

theorem IsSuperresolutionMatrix.mulVec_one [Fintype ι] {A : Matrix m ι ℝ}
    (hA : IsSuperresolutionMatrix A) : A *ᵥ 1 = 1 := by
  obtain ⟨S, B, hS, hB, rfl⟩ := isSuperresolutionMatrix_iff.mp hA
  rw [← mulVec_mulVec, hB.mulVec_one, hS.mulVec_one]

theorem IsSuperresolutionMatrix.card_le [Fintype m] [Fintype ι] {A : Matrix m ι ℝ}
    (hA : IsSuperresolutionMatrix A) : Fintype.card m ≤ Fintype.card ι :=
  let ⟨_, _, hS, _, _⟩ := isSuperresolutionMatrix_iff.mp hA; hS.card_le

/-- All entries of the Gram matrix $A^\top A$ of a superresolution operator are nonnegative
(`manuscript.tex`, L880). -/
theorem IsSuperresolutionMatrix.transpose_mul_self_nonneg [Fintype m] [Fintype ι]
    {A : Matrix m ι ℝ} (hA : IsSuperresolutionMatrix A) (i j : ι) : 0 ≤ (Aᵀ * A) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hA.nonneg r i) (hA.nonneg r j)

theorem IsSuperresolutionMatrix.mulVec_one_ne_zero [Fintype ι] {A : Matrix m ι ℝ}
    (hA : IsSuperresolutionMatrix A) : A *ᵥ 1 ≠ 0 := by
  obtain ⟨r₀⟩ := hA.nonempty; rw [hA.mulVec_one]; exact fun h0 ↦ one_ne_zero (congr_fun h0 r₀)

end BasicModelProperties

section ClosedFormForwardSteps

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem inv_diagonal_eq_of_ne_zero {d : ι → ℝ} (hd : ∀ i, d i ≠ 0) :
    (diagonal d)⁻¹ = diagonal fun i ↦ (d i)⁻¹ := by
  have hdet : IsUnit (diagonal d).det := by
    rw [det_diagonal, isUnit_iff_ne_zero]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i
  have hmul : diagonal d * diagonal (fun i ↦ (d i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hd i)]
    · simp [hij, Matrix.one_apply_ne hij]
  calc
    (diagonal d)⁻¹ = (diagonal d)⁻¹ * (diagonal d * diagonal fun i ↦ (d i)⁻¹) := by
      rw [hmul, Matrix.mul_one]
    _ = ((diagonal d)⁻¹ * diagonal d) * diagonal fun i ↦ (d i)⁻¹ := by rw [Matrix.mul_assoc]
    _ = diagonal fun i ↦ (d i)⁻¹ := by rw [nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- For inpainting, $G = I - \gamma A^\top A$ is diagonal with entries $1 - \gamma A_{ii}$
(`manuscript.tex`, L712). -/
theorem gradStepOp_eq_diagonal_of_inpainting {A : Matrix ι ι ℝ} (hA : IsInpaintingMatrix A)
    (γ : ℝ) : gradStepOp A γ = diagonal fun i ↦ 1 - γ * A i i := by
  rw [gradStepOp_def, hA.transpose_mul_self]; ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Matrix.one_apply_ne hij, hA.apply_of_ne hij]

theorem gradStepOp_mulVec_one_of_inpainting {A : Matrix ι ι ℝ} (hA : IsInpaintingMatrix A)
    (γ : ℝ) (i : ι) : (gradStepOp A γ *ᵥ 1) i = 1 - γ * A i i := by
  rw [gradStepOp_eq_diagonal_of_inpainting hA, mulVec_diagonal]; simp

/-- For deblurring, $G \mathbf{e} = (1 - \gamma)\mathbf{e}$ (`manuscript.tex`, L712). -/
theorem gradStepOp_mulVec_one_of_blur {B : Matrix ι ι ℝ} (hB : IsBlurMatrix B) (γ : ℝ) :
    gradStepOp B γ *ᵥ 1 = (1 - γ) • (1 : ι → ℝ) := by
  rw [gradStepOp_def, sub_mulVec, one_mulVec, smul_mulVec, hB.transpose_mul_self_mulVec_one,
    sub_smul, one_smul]

/-- For inpainting and $1 + \rho \ne 0$, $F$ is diagonal with entries
$1 - \frac{2\rho}{1 + \rho} A_{ii}$ (`eq:Fe`, L726). -/
theorem admmForwardRefl_eq_diagonal_of_inpainting {A : Matrix ι ι ℝ} (hA : IsInpaintingMatrix A)
    {ρ : ℝ} (hρ : 1 + ρ ≠ 0) :
    admmForwardRefl A ρ = diagonal fun i ↦ 1 - 2 * ρ / (1 + ρ) * A i i := by
  rw [admmForwardRefl_def, hA.transpose_mul_self]
  have h1 : (1 : Matrix ι ι ℝ) + ρ • A = diagonal fun i ↦ 1 + ρ * A i i := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Matrix.one_apply_ne hij, hA.apply_of_ne hij]
  have hne : ∀ i, 1 + ρ * A i i ≠ 0 := fun i ↦ by
    rcases hA.diag_zero_or_one i with h0 | h1i
    · simp [h0]
    · simpa [h1i] using hρ
  rw [h1, inv_diagonal_eq_of_ne_zero hne]; ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.smul_apply, diagonal_apply_eq, Matrix.one_apply_eq,
      smul_eq_mul]
    rcases hA.diag_zero_or_one i with h0 | h1i
    · rw [h0]; norm_num
    · rw [h1i]; field_simp [hρ]; ring
  · simp [hij, Matrix.one_apply_ne hij]

/-- Closed-form vector $F \mathbf{e} = \mathbf{e} - \frac{2\rho}{1 + \rho}\mathrm{diag}(A)$ for
inpainting (`eq:Fe`, L726). -/
theorem admmForwardRefl_mulVec_one_of_inpainting {A : Matrix ι ι ℝ} (hA : IsInpaintingMatrix A)
    {ρ : ℝ} (hρ : 1 + ρ ≠ 0) :
    admmForwardRefl A ρ *ᵥ 1 = (1 : ι → ℝ) - (2 * ρ / (1 + ρ)) • diag A := by
  rw [admmForwardRefl_eq_diagonal_of_inpainting hA hρ]; ext i; simp [mulVec_diagonal]

/-- Closed-form vector $F \mathbf{e} = \frac{1 - \rho}{1 + \rho}\mathbf{e}$ for deblurring when
$\rho \ge 0$ (`eq:Fe`, L727). -/
theorem admmForwardRefl_mulVec_one_of_blur {B : Matrix ι ι ℝ} (hB : IsBlurMatrix B)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    admmForwardRefl B ρ *ᵥ 1 = ((1 - ρ) / (1 + ρ)) • (1 : ι → ℝ) := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  let M : Matrix ι ι ℝ := 1 + ρ • (Bᵀ * B)
  have hBB : (Bᵀ * B).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self B
  have hM_unit : IsUnit M.det :=
    (isUnit_iff_isUnit_det M).mp (PosDef.one.add_posSemidef (hBB.smul hρ)).isUnit
  have hM1 : M *ᵥ 1 = (1 + ρ) • (1 : ι → ℝ) := by
    simp [M, add_mulVec, smul_mulVec, hB.transpose_mul_self_mulVec_one, add_smul]
  have hρ1 : (1 + ρ : ℝ) ≠ 0 := by linarith
  have hinv1 : M⁻¹ *ᵥ 1 = (1 + ρ)⁻¹ • (1 : ι → ℝ) := by
    have hstep : (1 + ρ) • (M⁻¹ *ᵥ (1 : ι → ℝ)) = 1 := by
      rw [← mulVec_smul, ← hM1, mulVec_mulVec, nonsing_inv_mul M hM_unit, one_mulVec]
    calc
      M⁻¹ *ᵥ 1 = (1 + ρ)⁻¹ • ((1 + ρ) • (M⁻¹ *ᵥ 1)) := by
        rw [smul_smul, inv_mul_cancel₀ hρ1, one_smul]
      _ = (1 + ρ)⁻¹ • 1 := by rw [hstep]
  rw [admmForwardRefl_def, sub_mulVec, smul_mulVec, one_mulVec]
  change (2 : ℝ) • (M⁻¹ *ᵥ 1) - 1 = ((1 - ρ) / (1 + ρ)) • 1
  rw [hinv1, smul_smul]; ext i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  field_simp [hρ1]; ring

end ClosedFormForwardSteps

/-! ### 2. Exact Spectral Norms of Forward Operators (`rmk:normA`, L494–497) -/

section SpectralNorms

variable {m ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For an inpainting matrix, $\|A\|_2 = \|\mathrm{diag}(A)\|_\infty = 1$ (`rmk:normA`, L496). -/
theorem norm_inpainting_eq_one {A : Matrix ι ι ℝ} (hA : IsInpaintingMatrix A) : ‖A‖ = 1 := by
  conv_lhs => rw [hA.eq_diagonal_diag]
  rw [l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
  · rcases hA.diag_zero_or_one i with h0 | h1
    · simp [diag_apply, h0]
    · simp [diag_apply, h1]
  · obtain ⟨_, i₀, hi₀⟩ := isInpaintingMatrix_iff.mp hA
    exact (by simp [diag_apply, hi₀] : (1 : ℝ) = ‖diag A i₀‖).trans_le (norm_le_pi_norm (diag A) i₀)

theorem norm_inpainting_le_one {A : Matrix ι ι ℝ} (hA : IsInpaintingMatrix A) : ‖A‖ ≤ 1 :=
  (norm_inpainting_eq_one hA).le

/-- Spectral norm bound $\|B\|_2 \le 1$ for any doubly stochastic blur matrix (`rmk:normA`). -/
theorem norm_blur_le_one {B : Matrix ι ι ℝ} (hB : IsBlurMatrix B) : ‖B‖ ≤ 1 := by
  have hB' : B ∈ doublyStochastic ℝ ι := isBlurMatrix_iff.mp hB
  let T := toEuclideanCLM (n := ι) (𝕜 := ℝ) B
  rw [← l2_opNorm_toEuclideanCLM]
  refine T.opNorm_le_bound zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hrow_cs : ∀ i : ι, ‖(T x) i‖ ^ 2 ≤ ∑ j : ι, B i j * ‖x j‖ ^ 2 := fun i ↦ by
    have hsplit : (∑ j : ι, B i j * x.ofLp j) =
        ∑ j : ι, Real.sqrt (B i j) * (Real.sqrt (B i j) * x.ofLp j) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hB.nonneg i j)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j : ι ↦ Real.sqrt (B i j)) (fun j : ι ↦ Real.sqrt (B i j) * x.ofLp j)
    have h1 : ∑ j : ι, Real.sqrt (B i j) ^ 2 = 1 :=
      (Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hB.nonneg i j)).trans
        (sum_row_of_mem_doublyStochastic hB' i)
    have h2 : ∑ j : ι, (Real.sqrt (B i j) * x.ofLp j) ^ 2 = ∑ j : ι, B i j * ‖x j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_pow, Real.sq_sqrt (hB.nonneg i j), Real.norm_eq_abs, sq_abs]
    change ‖(B *ᵥ x.ofLp) i‖ ^ 2 ≤ _
    rw [Real.norm_eq_abs, sq_abs, mulVec, dotProduct, hsplit]
    rw [h1, h2, one_mul] at hcs; exact hcs
  calc
    ∑ i : ι, ‖(T x) i‖ ^ 2 ≤ ∑ i : ι, ∑ j : ι, B i j * ‖x j‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ hrow_cs i
    _ = ∑ j : ι, (∑ i : ι, B i j) * ‖x j‖ ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ j : ι, ‖x j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [sum_col_of_mem_doublyStochastic hB' j, one_mul]

/-- Exact spectral norm $\|B\|_2 = 1$ for a blur matrix on a nonempty domain (`rmk:normA`). -/
theorem norm_blur_eq_one [Nonempty ι] {B : Matrix ι ι ℝ} (hB : IsBlurMatrix B) : ‖B‖ = 1 := by
  refine le_antisymm (norm_blur_le_one hB) ?_
  let T := toEuclideanCLM (n := ι) (𝕜 := ℝ) B
  let e : EuclideanSpace ℝ ι := WithLp.toLp 2 (1 : ι → ℝ)
  have he_pos : 0 < ‖e‖ := by
    have he_sq : ‖e‖ ^ 2 = (Fintype.card ι : ℝ) := by rw [EuclideanSpace.norm_sq_eq]; simp [e]
    have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    by_contra hle
    have h0 : ‖e‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg e)
    nlinarith
  have hTe : T e = e := by simp [T, e, toEuclideanCLM_toLp, hB.mulVec_one]
  rw [← l2_opNorm_toEuclideanCLM]
  exact (mul_le_mul_iff_left₀ he_pos).mp (by simpa [one_mul, hTe] using T.le_opNorm e)

/-- Exact spectral norm $\|S\|_2 = 1$ for a subsampling matrix (`rmk:normA`, L496). -/
theorem norm_subsampling_eq_one [Fintype m] {S : Matrix m ι ℝ} (hS : IsSubsamplingMatrix S) :
    ‖S‖ = 1 := by
  obtain ⟨⟨r₀⟩, emb, hS_eq⟩ := isSubsamplingMatrix_iff.mp hS
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ m :=
    (toEuclideanLin (𝕜 := ℝ) (m := m) (n := ι)).trans LinearMap.toContinuousLinearMap S
  have hT_apply : ∀ (x : EuclideanSpace ℝ ι) (r : m), (T x).ofLp r = x.ofLp (emb r) := fun x r ↦ by
    change (S *ᵥ x.ofLp) r = x.ofLp (emb r); simp [mulVec, dotProduct, hS_eq]
  rw [l2_opNorm_def]; change ‖T‖ = 1
  refine le_antisymm ?_ ?_
  · refine T.opNorm_le_bound zero_le_one fun x ↦ ?_
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsum : (∑ r : m, ‖(T x) r‖ ^ 2) = ∑ j ∈ Finset.univ.map emb, ‖x j‖ ^ 2 := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [hT_apply]
    rw [hsum]
    exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg ‖x j‖
  · classical
    let e₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pi.single (emb r₀) (1 : ℝ))
    have he₀ : ‖e₀‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg e₀) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq]; simp [e₀, Pi.single_apply]
    have hTe₀ : ‖T e₀‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg (T e₀)) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ r : m, ‖(T e₀) r‖ ^ 2 = if r = r₀ then (1 : ℝ) else 0 := fun r ↦ by
        rw [hT_apply]; simp [e₀, Pi.single_apply, emb.injective.eq_iff, eq_comm]
      calc
        ∑ r : m, ‖(T e₀) r‖ ^ 2 = ∑ r : m, (if r = r₀ then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun r _ ↦ hcoord r
        _ = 1 ^ 2 := by simp
    have hbound := T.le_opNorm e₀
    rw [he₀, hTe₀, mul_one] at hbound; exact hbound

theorem norm_subsampling_le_one [Fintype m] {S : Matrix m ι ℝ} (hS : IsSubsamplingMatrix S) :
    ‖S‖ ≤ 1 :=
  (norm_subsampling_eq_one hS).le

/-- Spectral norm bound $\|A\|_2 \le \|S\|_2 \|B\|_2 = 1$ for superresolution (`rmk:normA`). -/
theorem norm_superresolution_le_one [Fintype m] {A : Matrix m ι ℝ}
    (hA : IsSuperresolutionMatrix A) : ‖A‖ ≤ 1 := by
  have : Nonempty ι := hA.nonempty_right
  obtain ⟨S, B, hS, hB, rfl⟩ := isSuperresolutionMatrix_iff.mp hA
  calc
    ‖S * B‖ ≤ ‖S‖ * ‖B‖ := l2_opNorm_mul S B
    _ = 1 * 1 := by rw [norm_subsampling_eq_one hS, norm_blur_eq_one hB]
    _ = 1 := mul_one 1

end SpectralNorms

/-! ### 3. Exact $\|\mathbf{A}\mathbf{e}\|_2^2$ and Sampling Rates (`rmk:normAe`) -/

section NormMulVecOne

private theorem norm_one_sq (α : Type*) [Fintype α] :
    ‖WithLp.toLp 2 (1 : α → ℝ)‖ ^ 2 = (Fintype.card α : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]; simp

variable {m ι : Type*} [Fintype ι] [DecidableEq ι]

theorem observedPixels_nonempty {A : Matrix ι ι ℝ} (hA : IsInpaintingMatrix A) :
    (observedPixels A).Nonempty :=
  let ⟨_, i, hi⟩ := isInpaintingMatrix_iff.mp hA; ⟨i, (mem_observedPixels_iff A i).mpr hi⟩

theorem observedPixels_card_pos {A : Matrix ι ι ℝ} (hA : IsInpaintingMatrix A) :
    0 < (observedPixels A).card :=
  Finset.card_pos.mpr (observedPixels_nonempty hA)

theorem inpaintingRate_pos {A : Matrix ι ι ℝ} (hA : IsInpaintingMatrix A) :
    0 < inpaintingRate A := by
  have : Nonempty ι := hA.nonempty
  rw [inpaintingRate_def]
  exact div_pos (Nat.cast_pos.mpr (observedPixels_card_pos hA))
    (Nat.cast_pos.mpr Fintype.card_pos)

theorem inpaintingRate_le_one {A : Matrix ι ι ℝ} (hA : IsInpaintingMatrix A) :
    inpaintingRate A ≤ 1 := by
  have : Nonempty ι := hA.nonempty
  rw [inpaintingRate_def]
  exact (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr
    (Nat.cast_le.mpr (Finset.card_le_univ _))

theorem norm_mulVec_one_sq_eq_card_observedPixels {A : Matrix ι ι ℝ} (hA : IsInpaintingMatrix A) :
    ‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2 = ((observedPixels A).card : ℝ) := by
  classical
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ i : ι, ‖(WithLp.toLp 2 (A *ᵥ 1)) i‖ ^ 2 =
      if i ∈ observedPixels A then (1 : ℝ) else 0 := fun i ↦ by
    change ‖(A *ᵥ 1) i‖ ^ 2 = _
    rw [hA.mulVec_one_apply]
    by_cases hmem : i ∈ observedPixels A
    · simp [hmem, (mem_observedPixels_iff A i).mp hmem]
    · rcases hA.diag_zero_or_one i with h0 | h1
      · simp [hmem, h0]
      · exact False.elim (hmem ((mem_observedPixels_iff A i).mpr h1))
  calc
    ∑ i : ι, ‖(WithLp.toLp 2 (A *ᵥ 1)) i‖ ^ 2
        = ∑ i : ι, (if i ∈ observedPixels A then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = ((observedPixels A).card : ℝ) := by simp

/-- For inpainting, $\|A \mathbf{e}\|_2^2 = \mu n$ where $\mu = |\Omega| / n$ (`rmk:normAe`). -/
theorem norm_mulVec_one_sq_of_inpainting {A : Matrix ι ι ℝ} (hA : IsInpaintingMatrix A) :
    ‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2 = inpaintingRate A * (Fintype.card ι : ℝ) := by
  have : Nonempty ι := hA.nonempty
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [norm_mulVec_one_sq_eq_card_observedPixels hA, inpaintingRate_def, div_mul_cancel₀ _ hcard]

/-- For deblurring, $\|B \mathbf{e}\|_2^2 = \|\mathbf{e}\|_2^2 = n$ (`rmk:normAe`, L665). -/
theorem norm_mulVec_one_sq_of_blur {B : Matrix ι ι ℝ} (hB : IsBlurMatrix B) :
    ‖WithLp.toLp 2 (B *ᵥ 1)‖ ^ 2 = (Fintype.card ι : ℝ) := by
  rw [hB.mulVec_one, norm_one_sq]

theorem subsamplingRate_pos_of_superresolution [Fintype m] {A : Matrix m ι ℝ}
    (hA : IsSuperresolutionMatrix A) : 0 < subsamplingRate m ι := by
  have : Nonempty m := hA.nonempty
  have : Nonempty ι := hA.nonempty_right
  rw [subsamplingRate_def]
  exact div_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)

theorem subsamplingRate_le_one_of_superresolution [Fintype m] {A : Matrix m ι ℝ}
    (hA : IsSuperresolutionMatrix A) : subsamplingRate m ι ≤ 1 := by
  have : Nonempty ι := hA.nonempty_right
  rw [subsamplingRate_def]
  exact (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr (Nat.cast_le.mpr hA.card_le)

theorem norm_mulVec_one_sq_eq_card_of_superresolution [Fintype m] {A : Matrix m ι ℝ}
    (hA : IsSuperresolutionMatrix A) :
    ‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2 = (Fintype.card m : ℝ) := by
  rw [hA.mulVec_one, norm_one_sq]

/-- For superresolution, $\|A \mathbf{e}\|_2^2 = \mu n$ where $\mu = m / n$ (`rmk:normAe`). -/
theorem norm_mulVec_one_sq_of_superresolution [Fintype m] {A : Matrix m ι ℝ}
    (hA : IsSuperresolutionMatrix A) :
    ‖WithLp.toLp 2 (A *ᵥ 1)‖ ^ 2 = subsamplingRate m ι * (Fintype.card ι : ℝ) := by
  have : Nonempty ι := hA.nonempty_right
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [norm_mulVec_one_sq_eq_card_of_superresolution hA, subsamplingRate_def,
    div_mul_cancel₀ _ hcard]

end NormMulVecOne

/-! ### 4. Restricted Nullity Property (`prop:RNP`, L514–521) -/

section RestrictedNullityProperty

variable {m ι : Type*} [Fintype ι]

/-- General sufficient condition for `HasRNP`: if $\mathrm{fix}(W) \subseteq \mathrm{span}(\{1\})$
and $A \mathbf{e} \ne \mathbf{0}$, then $\mathcal{N}(A) \cap \mathrm{fix}(W) = \{\mathbf{0}\}$
(`prop:RNP`, L520). -/
theorem hasRNP_of_mulVec_one_ne_zero {A : Matrix m ι ℝ} {W : Matrix ι ι ℝ}
    (hfix : ∀ x : ι → ℝ, W *ᵥ x = x → ∃ c : ℝ, x = c • 1) (hAe : A *ᵥ 1 ≠ 0) :
    HasRNP A W := by
  rw [hasRNP_iff]
  intro x hAx hWx
  obtain ⟨c, rfl⟩ := hfix x hWx
  rw [mulVec_smul, smul_eq_zero] at hAx
  rcases hAx with rfl | h0
  · simp
  · exact False.elim (hAe h0)

/-- By Perron–Frobenius, every fixed vector of an irreducible row-stochastic matrix is a scalar
multiple of the all-ones vector $\mathbf{e}$ (`prop:RNP`, L520). -/
theorem exists_eq_smul_one_of_isIrreducible_of_mulVec_one {W : Matrix ι ι ℝ}
    (hW : W.IsIrreducible) (h1 : W *ᵥ 1 = 1) {x : ι → ℝ} (hx : W *ᵥ x = x) :
    ∃ c : ℝ, x = c • 1 :=
  hW.exists_eq_smul_of_mulVec_eq_smul (r := 1) (fun _ ↦ one_pos)
    (by rwa [one_smul]) (by rwa [one_smul])

private noncomputable def mapQuiverPath {α : Type*} {A B : Matrix α α ℝ}
    (h : ∀ i j, 0 < A i j → 0 < B i j) {i j : α}
    (p : @Quiver.Path α A.toQuiver i j) : @Quiver.Path α B.toQuiver i j := by
  induction p with
  | nil => exact @Quiver.Path.nil α B.toQuiver i
  | @cons b c _ e ih => exact @Quiver.Path.cons α B.toQuiver i b c ih ⟨h b c e.down⟩

private theorem length_mapQuiverPath {α : Type*} {A B : Matrix α α ℝ}
    (h : ∀ i j, 0 < A i j → 0 < B i j) {i j : α}
    (p : @Quiver.Path α A.toQuiver i j) :
    (@Quiver.Path.length α B.toQuiver i j (mapQuiverPath h p)) =
      (@Quiver.Path.length α A.toQuiver i j p) := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private theorem kernelDenoiser_isIrreducible_aux [DecidableEq ι] {K : Matrix ι ι ℝ}
    (hK : IsKernelMatrix K) : (kernelDenoiser K).IsIrreducible := by
  have hd_ne : ∀ i, degreeVec K i ≠ 0 := fun i ↦ (degreeVec_pos hK i).ne'
  have hentry : ∀ i j, kernelDenoiser K i j = (degreeVec K i)⁻¹ * K i j := fun i j ↦ by
    rw [kernelDenoiser_def, degreeMatrix_def, inv_diagonal_eq_of_ne_zero hd_ne, diagonal_mul]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [hentry]
    exact mul_nonneg (inv_nonneg.mpr (degreeVec_pos hK i).le) (hK.nonneg i j)
  · obtain ⟨p, hp⟩ := hK.isIrreducible.connected i j
    have hpos : ∀ a b, 0 < K a b → 0 < kernelDenoiser K a b := fun a b hab ↦ by
      rw [hentry]; exact mul_pos (inv_pos.mpr (degreeVec_pos hK a)) hab
    exact ⟨mapQuiverPath hpos p, by rwa [length_mapQuiverPath]⟩

private theorem kernelDenoiser_mulVec_one_aux [DecidableEq ι] {K : Matrix ι ι ℝ}
    (hK : IsKernelMatrix K) : kernelDenoiser K *ᵥ 1 = 1 := by
  have hd_ne : ∀ i, degreeVec K i ≠ 0 := fun i ↦ (degreeVec_pos hK i).ne'
  rw [kernelDenoiser_def, ← mulVec_mulVec, ← degreeVec_def, degreeMatrix_def,
    inv_diagonal_eq_of_ne_zero hd_ne]
  ext i; simp only [mulVec_diagonal, Pi.one_apply]; exact inv_mul_cancel₀ (hd_ne i)

private theorem hasRNP_of_isSymmetricDenoiser_aux {A : Matrix m ι ℝ} {W : Matrix ι ι ℝ}
    (hW : IsSymmetricDenoiser W) (hAe : A *ᵥ 1 ≠ 0) : HasRNP A W := by
  obtain ⟨_, hWirr, hW1⟩ := isSymmetricDenoiser_iff.mp hW
  exact hasRNP_of_mulVec_one_ne_zero
    (fun _ hx ↦ exists_eq_smul_one_of_isIrreducible_of_mulVec_one hWirr hW1 hx) hAe

private theorem hasRNP_of_isKernelMatrix_aux [DecidableEq ι] {A : Matrix m ι ℝ} {K : Matrix ι ι ℝ}
    (hK : IsKernelMatrix K) (hAe : A *ᵥ 1 ≠ 0) : HasRNP A (kernelDenoiser K) :=
  hasRNP_of_mulVec_one_ne_zero
    (fun _ hx ↦ exists_eq_smul_one_of_isIrreducible_of_mulVec_one
      (kernelDenoiser_isIrreducible_aux hK) (kernelDenoiser_mulVec_one_aux hK) hx) hAe

/-- Inpainting satisfies the Restricted Nullity Property with respect to any symmetric denoiser
(`prop:RNP`, L514–521). -/
theorem hasRNP_inpainting_of_isSymmetricDenoiser [DecidableEq ι] {A W : Matrix ι ι ℝ}
    (hA : IsInpaintingMatrix A) (hW : IsSymmetricDenoiser W) : HasRNP A W :=
  hasRNP_of_isSymmetricDenoiser_aux hW hA.mulVec_one_ne_zero

/-- Inpainting satisfies the Restricted Nullity Property with respect to any kernel denoiser
(`prop:RNP`, L514–521). -/
theorem hasRNP_inpainting_of_isKernelMatrix [DecidableEq ι] {A K : Matrix ι ι ℝ}
    (hA : IsInpaintingMatrix A) (hK : IsKernelMatrix K) : HasRNP A (kernelDenoiser K) :=
  hasRNP_of_isKernelMatrix_aux hK hA.mulVec_one_ne_zero

/-- Deblurring on a nonempty domain satisfies the Restricted Nullity Property with respect to any
symmetric denoiser (`prop:RNP`, L514–521). -/
theorem hasRNP_blur_of_isSymmetricDenoiser [Nonempty ι] [DecidableEq ι] {B W : Matrix ι ι ℝ}
    (hB : IsBlurMatrix B) (hW : IsSymmetricDenoiser W) : HasRNP B W :=
  hasRNP_of_isSymmetricDenoiser_aux hW hB.mulVec_one_ne_zero

/-- Deblurring on a nonempty domain satisfies the Restricted Nullity Property with respect to any
kernel denoiser (`prop:RNP`, L514–521). -/
theorem hasRNP_blur_of_isKernelMatrix [Nonempty ι] [DecidableEq ι] {B K : Matrix ι ι ℝ}
    (hB : IsBlurMatrix B) (hK : IsKernelMatrix K) : HasRNP B (kernelDenoiser K) :=
  hasRNP_of_isKernelMatrix_aux hK hB.mulVec_one_ne_zero

/-- Superresolution satisfies the Restricted Nullity Property with respect to any symmetric
denoiser (`prop:RNP`, L514–521). -/
theorem hasRNP_superresolution_of_isSymmetricDenoiser [DecidableEq ι] {A : Matrix m ι ℝ}
    {W : Matrix ι ι ℝ} (hA : IsSuperresolutionMatrix A) (hW : IsSymmetricDenoiser W) :
    HasRNP A W :=
  hasRNP_of_isSymmetricDenoiser_aux hW hA.mulVec_one_ne_zero

/-- Superresolution satisfies the Restricted Nullity Property with respect to any kernel denoiser
(`prop:RNP`, L514–521). -/
theorem hasRNP_superresolution_of_isKernelMatrix [DecidableEq ι] {A : Matrix m ι ℝ}
    {K : Matrix ι ι ℝ} (hA : IsSuperresolutionMatrix A) (hK : IsKernelMatrix K) :
    HasRNP A (kernelDenoiser K) :=
  hasRNP_of_isKernelMatrix_aux hK hA.mulVec_one_ne_zero

end RestrictedNullityProperty

end Papers.arxiv_2505_15318
