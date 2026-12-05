module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Sun, Zhenghe Zhang, "Equivalent
   Conditions for Domination of $\mathrm{M}(2,\mathbb{C})$-sequences", arXiv:2501.15940,
   https://arxiv.org/abs/2501.15940, DOI: https://doi.org/10.3934/dcds.2025128. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15940.SingularDirections
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Smoothness of SVD Data on $\mathrm{M}(2, \mathbb{C}) \setminus \mathscr{D}$ and Erratum 1

This module formalizes the repaired version of Lemma `\label{l:svd_smooth}` of
`main.tex` (`arXiv:2501.15940`, Section 2, L362–418) together with
the counterexamples establishing why the original statement on all of
$\mathrm{M}(2, \mathbb{C}) \setminus \mathscr{D}$ requires both localization of unitary frames
and restriction to $\mathrm{GL}(2, \mathbb{C}) \setminus \mathscr{D}$ for $\sigma_2$, $\Lambda$,
and $U$:

1. **Smooth algebraic building blocks on `Mat2ℂ` (over `ℝ`)**: coordinate extraction,
   entrywise smoothness characterization, conjugate transpose, matrix multiplication,
   $\mathrm{Re}\,\mathrm{tr}(A^* A)$, determinant, $\lvert\det A\rvert^2$, and the singular-value
   discriminant `disc A`.
2. **Global $C^\infty$ regularity on $\mathrm{M}(2, \mathbb{C}) \setminus \mathscr{D}$**:
   `contDiffOn_sigma1_sq`, `contDiffOn_sigma2_sq`, `contDiffOn_sigma1`, `contDiffOn_sProj`,
   `contDiffOn_uProj`, and local smooth affine-chart representations of `sDir` and `uDir`.
3. **Global continuity of `svdDiag` ($\Lambda$) and $C^\infty$ regularity on
   $\mathrm{GL}(2, \mathbb{C}) \setminus \mathscr{D}$**: `continuous_svdDiag`,
   `contDiffOn_sigma2_gl`, and `contDiffOn_svdDiag_gl`.
4. **Local $C^\infty$ unitary frames (repaired `\label{l:svd_smooth}`)**:
   `exists_local_contDiff_svd_V` on $\mathrm{M}(2, \mathbb{C}) \setminus \mathscr{D}$ and
   `exists_local_contDiff_svd_gl` on $\mathrm{GL}(2, \mathbb{C}) \setminus \mathscr{D}$.
5. **Erratum 1 counterexamples at $\mathrm{diag}(1, 0) \in \mathrm{M}(2, \mathbb{C}) \setminus
   \mathscr{D}$**: non-differentiability of `sigma2` and `svdDiag` along
   $t \mapsto \mathrm{diag}(1, t)$, and non-existence of any continuous local SVD $(U, V)$ on a
   neighborhood of $\mathrm{diag}(1, 0)$.

## Main declarations

* `Papers.«arxiv-2501.15940».disc`, `contDiff_disc`, `disc_pos_of_not_isDegenerate`.
* `contDiffOn_sigma1_sq`, `contDiffOn_sigma2_sq`, `contDiffOn_sigma1`, `contDiffOn_sProj`,
  `contDiffOn_uProj`.
* `exists_contDiffAt_sDir_cp1Affine`, `exists_contDiffAt_sDir_cp1Perp_cp1Affine`,
  `exists_contDiffAt_uDir_cp1Affine`, `exists_contDiffAt_uDir_cp1Perp_cp1Affine`.
* `Papers.«arxiv-2501.15940».svdDiag`, `continuous_svdDiag`, `contDiffOn_sigma2_gl`,
  `contDiffOn_svdDiag_gl`.
* `exists_local_contDiff_svd_V`, `exists_local_contDiff_svd_gl`.
* `not_isDegenerate_diag_one_zero`, `not_differentiableAt_sigma2_diag_one_zero`,
  `not_differentiableAt_svdDiag_diag_one_zero`,
  `not_exists_continuous_svd_near_diag_one_zero`.

## Source correspondence

Citing `main.tex` (`arXiv:2501.15940`, Section 2):
* `\label{l:svd_smooth}` (L368–405): repaired globally via `contDiffOn_sigma1_sq`,
  `contDiffOn_sigma2_sq`, `contDiffOn_sigma1`, `contDiffOn_sProj`, `contDiffOn_uProj`,
  `continuous_svdDiag`, `contDiffOn_sigma2_gl`, `contDiffOn_svdDiag_gl`, and locally via
  `exists_local_contDiff_svd_V`, `exists_local_contDiff_svd_gl`.
* Smoothness of $s, u : \mathrm{M}(2, \mathbb{C}) \setminus \mathscr{D} \to \mathbb{CP}^1$
  (L408–416): `exists_contDiffAt_sDir_cp1Affine`, `exists_contDiffAt_sDir_cp1Perp_cp1Affine`,
  `exists_contDiffAt_uDir_cp1Affine`, `exists_contDiffAt_uDir_cp1Perp_cp1Affine`.

-/

public section

noncomputable section

open Matrix Metric Set Filter
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2501_15940

open TauCeti.ComplexProjectiveSpace

/-! ### 1. Smooth matrix algebraic building blocks on `Mat2ℂ` (over `ℝ`) -/

section AlgebraicBuildingBlocks

/-- Entry extraction $A \mapsto A_{ij}$ as a continuous $\mathbb{R}$-linear map. -/
private def mat2EntryCLM (i j : Fin 2) : Mat2ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact Matrix.norm_apply_le_l2_opNorm A i j

/-- Basis-entry insertion $z \mapsto z E_{ij}$ as a continuous $\mathbb{R}$-linear map. -/
private def mat2SingleCLM (i j : Fin 2) : ℂ →L[ℝ] Mat2ℂ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ z • Matrix.single i j (1 : ℂ)
      map_add' := fun x y ↦ add_smul x y _
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply]
        exact smul_assoc r x (Matrix.single i j (1 : ℂ)) }
    ‖Matrix.single i j (1 : ℂ)‖ fun z ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, norm_smul, mul_comm] using
        le_rfl

private theorem mat2_eq_sum_single (M : Mat2ℂ) :
    M = mat2SingleCLM 0 0 (M 0 0) + mat2SingleCLM 0 1 (M 0 1) +
        mat2SingleCLM 1 0 (M 1 0) + mat2SingleCLM 1 1 (M 1 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2SingleCLM]

/-- Continuity of a `Mat2ℂ`-valued map is equivalent to continuity of all four entries. -/
private theorem continuous_mat2_of_entries {X : Type*} [TopologicalSpace X] {f : X → Mat2ℂ}
    (hf : ∀ i j : Fin 2, Continuous fun x ↦ f x i j) : Continuous f := by
  have heq : f = fun x ↦ mat2SingleCLM 0 0 (f x 0 0) + mat2SingleCLM 0 1 (f x 0 1) +
      mat2SingleCLM 1 0 (f x 1 0) + mat2SingleCLM 1 1 (f x 1 1) := by
    funext x; exact mat2_eq_sum_single (f x)
  rw [heq]
  exact (((mat2SingleCLM 0 0).continuous.comp (hf 0 0)).add
    ((mat2SingleCLM 0 1).continuous.comp (hf 0 1))).add
    ((mat2SingleCLM 1 0).continuous.comp (hf 1 0)) |>.add
    ((mat2SingleCLM 1 1).continuous.comp (hf 1 1))

/-- Smoothness (`ContDiffOn ℝ ⊤`) of a `Mat2ℂ`-valued map is equivalent to entrywise smoothness. -/
theorem contDiffOn_mat2_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Mat2ℂ} {s : Set E} :
    ContDiffOn ℝ ⊤ f s ↔ ∀ i j : Fin 2, ContDiffOn ℝ ⊤ (fun x ↦ f x i j) s := by
  constructor
  · intro hf i j
    exact (mat2EntryCLM i j).contDiff.comp_contDiffOn hf
  · intro hf
    have heq : f = fun x ↦ mat2SingleCLM 0 0 (f x 0 0) + mat2SingleCLM 0 1 (f x 0 1) +
        mat2SingleCLM 1 0 (f x 1 0) + mat2SingleCLM 1 1 (f x 1 1) := by
      funext x; exact mat2_eq_sum_single (f x)
    rw [heq]
    exact (((mat2SingleCLM 0 0).contDiff.comp_contDiffOn (hf 0 0)).add
      ((mat2SingleCLM 0 1).contDiff.comp_contDiffOn (hf 0 1))).add
      ((mat2SingleCLM 1 0).contDiff.comp_contDiffOn (hf 1 0)) |>.add
      ((mat2SingleCLM 1 1).contDiff.comp_contDiffOn (hf 1 1))

/-- Global smoothness (`ContDiff ℝ ⊤`) of a `Mat2ℂ`-valued map is equivalent to entrywise
smoothness. -/
private theorem contDiff_mat2_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Mat2ℂ} :
    ContDiff ℝ ⊤ f ↔ ∀ i j : Fin 2, ContDiff ℝ ⊤ (fun x ↦ f x i j) := by
  simp only [← contDiffOn_univ, contDiffOn_mat2_iff]

/-- Smoothness of `‖g x‖ ^ 2` for a smooth `ℂ`-valued map `g` over `ℝ`. -/
private theorem contDiffOn_norm_sq_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ} {s : Set E} (hg : ContDiffOn ℝ ⊤ g s) :
    ContDiffOn ℝ ⊤ (fun x ↦ ‖g x‖ ^ 2) s := by
  have heq : (fun x ↦ ‖g x‖ ^ 2) = fun x ↦ (g x).re ^ 2 + (g x).im ^ 2 := by
    funext x
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [heq]
  have hre : ContDiffOn ℝ ⊤ (fun x ↦ (g x).re) s := Complex.reCLM.contDiff.comp_contDiffOn hg
  have him : ContDiffOn ℝ ⊤ (fun x ↦ (g x).im) s := Complex.imCLM.contDiff.comp_contDiffOn hg
  exact (hre.pow 2).add (him.pow 2)

private theorem contDiff_norm_sq_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ} (hg : ContDiff ℝ ⊤ g) : ContDiff ℝ ⊤ (fun x ↦ ‖g x‖ ^ 2) := by
  rw [← contDiffOn_univ] at hg ⊢
  exact contDiffOn_norm_sq_complex hg

/-- Matrix entry extraction $A \mapsto A_{ij}$ is smooth over $\mathbb{R}$. -/
theorem contDiff_mat2Entry (i j : Fin 2) : ContDiff ℝ ⊤ (fun A : Mat2ℂ ↦ A i j) :=
  (mat2EntryCLM i j).contDiff

/-- Conjugate transpose $A \mapsto A^*$ is smooth over $\mathbb{R}$ on `Mat2ℂ`. -/
theorem contDiff_mat2ConjTranspose : ContDiff ℝ ⊤ (fun A : Mat2ℂ ↦ Aᴴ) := by
  rw [contDiff_mat2_iff]
  intro i j
  change ContDiff ℝ ⊤ (fun A : Mat2ℂ ↦ Complex.conjCLE (A j i))
  exact Complex.conjCLE.contDiff.comp (contDiff_mat2Entry j i)

/-- Matrix multiplication $(A, B) \mapsto A B$ is smooth over $\mathbb{R}$ on `Mat2ℂ × Mat2ℂ`. -/
theorem contDiff_mat2Mul : ContDiff ℝ ⊤ (fun p : Mat2ℂ × Mat2ℂ ↦ p.1 * p.2) :=
  contDiff_fst.mul contDiff_snd

/-- The map $A \mapsto A^* A$ is smooth over $\mathbb{R}$ on `Mat2ℂ`. -/
theorem contDiff_mat2ConjTranspose_mul_self : ContDiff ℝ ⊤ (fun A : Mat2ℂ ↦ Aᴴ * A) :=
  contDiff_mat2ConjTranspose.mul contDiff_id

/-- The map $A \mapsto A A^*$ is smooth over $\mathbb{R}$ on `Mat2ℂ`. -/
theorem contDiff_mat2Mul_conjTranspose_self : ContDiff ℝ ⊤ (fun A : Mat2ℂ ↦ A * Aᴴ) :=
  contDiff_id.mul contDiff_mat2ConjTranspose

/-- The map $A \mapsto \mathrm{Re}\,\mathrm{tr}(A^* A)$ is smooth over $\mathbb{R}$ on `Mat2ℂ`. -/
theorem contDiff_re_trace_conjTranspose_mul_self :
    ContDiff ℝ ⊤ (fun A : Mat2ℂ ↦ ((Aᴴ * A).trace).re) := by
  have heq : (fun A : Mat2ℂ ↦ ((Aᴴ * A).trace).re) =
      fun A : Mat2ℂ ↦ ‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 + ‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2 := by
    funext A; exact re_trace_conjTranspose_mul_self_eq_sum_sq A
  rw [heq]
  exact (((contDiff_norm_sq_complex (contDiff_mat2Entry 0 0)).add
    (contDiff_norm_sq_complex (contDiff_mat2Entry 0 1))).add
    (contDiff_norm_sq_complex (contDiff_mat2Entry 1 0))).add
    (contDiff_norm_sq_complex (contDiff_mat2Entry 1 1))

/-- The determinant $A \mapsto \det A$ is smooth over $\mathbb{R}$ on `Mat2ℂ`. -/
theorem contDiff_mat2Det : ContDiff ℝ ⊤ (fun A : Mat2ℂ ↦ A.det) := by
  have heq : (fun A : Mat2ℂ ↦ A.det) = fun A : Mat2ℂ ↦ A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
    funext A; exact Matrix.det_fin_two A
  rw [heq]
  exact ((contDiff_mat2Entry 0 0).mul (contDiff_mat2Entry 1 1)).sub
    ((contDiff_mat2Entry 0 1).mul (contDiff_mat2Entry 1 0))

/-- Continuity of the determinant $A \mapsto \det A$ on `Mat2ℂ`. -/
theorem continuous_mat2Det : Continuous (fun A : Mat2ℂ ↦ A.det) :=
  contDiff_mat2Det.continuous

/-- The squared determinant modulus $A \mapsto \lvert\det A\rvert^2$ is smooth over $\mathbb{R}$.
-/
theorem contDiff_norm_det_sq : ContDiff ℝ ⊤ (fun A : Mat2ℂ ↦ ‖A.det‖ ^ 2) :=
  contDiff_norm_sq_complex contDiff_mat2Det

/-- Singular-value discriminant $\Delta(A) = (\mathrm{Re}\,\mathrm{tr}(A^* A))^2 -
4\lvert\det A\rvert^2 = (\sigma_1(A)^2 - \sigma_2(A)^2)^2$. -/
def disc (A : Mat2ℂ) : ℝ :=
  ((Aᴴ * A).trace).re ^ 2 - 4 * ‖A.det‖ ^ 2

/-- Unfolding identity for `disc`. -/
theorem disc_def (A : Mat2ℂ) : disc A = ((Aᴴ * A).trace).re ^ 2 - 4 * ‖A.det‖ ^ 2 := by rfl

/-- The discriminant `disc` is smooth over $\mathbb{R}$ on `Mat2ℂ`. -/
theorem contDiff_disc : ContDiff ℝ ⊤ disc := by
  have heq : disc = fun A : Mat2ℂ ↦ ((Aᴴ * A).trace).re ^ 2 - 4 * ‖A.det‖ ^ 2 :=
    funext disc_def
  rw [heq]
  exact (contDiff_re_trace_conjTranspose_mul_self.pow 2).sub
    (contDiff_const.mul contDiff_norm_det_sq)

/-- Off $\mathscr{D}$, $\sigma_1(A)^2 - \sigma_2(A)^2 > 0$. -/
theorem sigma1_sq_sub_sigma2_sq_pos {A : Mat2ℂ} (hA : ¬ IsDegenerate A) :
    0 < sigma1 A ^ 2 - sigma2 A ^ 2 := by
  have hlt := not_isDegenerate_iff.1 hA
  nlinarith [sigma1_nonneg A, sigma2_nonneg A]

/-- Off $\mathscr{D}$, the singular-value discriminant satisfies `0 < disc A`. -/
theorem disc_pos_of_not_isDegenerate {A : Mat2ℂ} (hA : ¬ IsDegenerate A) : 0 < disc A := by
  rw [disc_def, ← sigma1_sq_sub_sigma2_sq_sq A]
  exact sq_pos_of_pos (sigma1_sq_sub_sigma2_sq_pos hA)

end AlgebraicBuildingBlocks

/-! ### 2. Global $C^\infty$ regularity on $\mathrm{M}(2, \mathbb{C}) \setminus \mathscr{D}$ -/

section GlobalSmoothnessOffD

/-- $\sigma_1^2$ is $C^\infty$ (real analytic) on $\mathrm{M}(2, \mathbb{C}) \setminus \mathscr{D}$.
-/
theorem contDiffOn_sigma1_sq :
    ContDiffOn ℝ ⊤ (fun A : Mat2ℂ ↦ sigma1 A ^ 2) {A | ¬ IsDegenerate A} := by
  have heq : (fun A : Mat2ℂ ↦ sigma1 A ^ 2) =
      fun A : Mat2ℂ ↦ (((Aᴴ * A).trace).re + Real.sqrt (disc A)) / 2 := by
    funext A; exact sigma1_sq_eq A
  rw [heq]
  have hsqrt : ContDiffOn ℝ ⊤ (fun A : Mat2ℂ ↦ Real.sqrt (disc A)) {A | ¬ IsDegenerate A} :=
    contDiff_disc.contDiffOn.sqrt fun A hA ↦ (disc_pos_of_not_isDegenerate hA).ne'
  exact (contDiff_re_trace_conjTranspose_mul_self.contDiffOn.add hsqrt).div_const 2

/-- $\sigma_2^2$ is $C^\infty$ (real analytic) on $\mathrm{M}(2, \mathbb{C}) \setminus \mathscr{D}$.
-/
theorem contDiffOn_sigma2_sq :
    ContDiffOn ℝ ⊤ (fun A : Mat2ℂ ↦ sigma2 A ^ 2) {A | ¬ IsDegenerate A} := by
  have heq : (fun A : Mat2ℂ ↦ sigma2 A ^ 2) =
      fun A : Mat2ℂ ↦ (((Aᴴ * A).trace).re - Real.sqrt (disc A)) / 2 := by
    funext A; exact sigma2_sq_eq A
  rw [heq]
  have hsqrt : ContDiffOn ℝ ⊤ (fun A : Mat2ℂ ↦ Real.sqrt (disc A)) {A | ¬ IsDegenerate A} :=
    contDiff_disc.contDiffOn.sqrt fun A hA ↦ (disc_pos_of_not_isDegenerate hA).ne'
  exact (contDiff_re_trace_conjTranspose_mul_self.contDiffOn.sub hsqrt).div_const 2

/-- $\sigma_1$ is $C^\infty$ (real analytic) on $\mathrm{M}(2, \mathbb{C}) \setminus \mathscr{D}$.
-/
theorem contDiffOn_sigma1 : ContDiffOn ℝ ⊤ sigma1 {A | ¬ IsDegenerate A} := by
  have heq : sigma1 = fun A : Mat2ℂ ↦ Real.sqrt (sigma1 A ^ 2) := by
    funext A; exact (Real.sqrt_sq (sigma1_nonneg A)).symm
  rw [heq]
  exact contDiffOn_sigma1_sq.sqrt fun A hA ↦
    (sq_pos_of_pos (sigma1_pos_of_not_isDegenerate hA)).ne'

/-- The orthogonal projection `sProj` onto $s(A)$ is $C^\infty$ on
$\mathrm{M}(2, \mathbb{C}) \setminus \mathscr{D}$. -/
theorem contDiffOn_sProj : ContDiffOn ℝ ⊤ sProj {A | ¬ IsDegenerate A} := by
  have heq : sProj = fun A : Mat2ℂ ↦
      ((sigma1 A ^ 2 - sigma2 A ^ 2 : ℝ) : ℂ)⁻¹ •
        (((sigma1 A ^ 2 : ℝ) : ℂ) • (1 : Mat2ℂ) - Aᴴ * A) := funext sProj_def
  rw [heq]
  have hgap : ContDiffOn ℝ ⊤ (fun A : Mat2ℂ ↦ ((sigma1 A ^ 2 - sigma2 A ^ 2 : ℝ) : ℂ))
      {A | ¬ IsDegenerate A} :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_sigma1_sq.sub contDiffOn_sigma2_sq)
  have hinv : ContDiffOn ℝ ⊤ (fun A : Mat2ℂ ↦ ((sigma1 A ^ 2 - sigma2 A ^ 2 : ℝ) : ℂ)⁻¹)
      {A | ¬ IsDegenerate A} :=
    hgap.inv fun A hA ↦ Complex.ofReal_ne_zero.2 (sigma1_sq_sub_sigma2_sq_pos hA).ne'
  have hnum : ContDiffOn ℝ ⊤ (fun A : Mat2ℂ ↦ (((sigma1 A ^ 2 : ℝ) : ℂ) • (1 : Mat2ℂ) - Aᴴ * A))
      {A | ¬ IsDegenerate A} :=
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_sigma1_sq).smul contDiffOn_const).sub
      contDiff_mat2ConjTranspose_mul_self.contDiffOn
  exact hinv.smul hnum

/-- The orthogonal projection `uProj` onto $u(A)$ is $C^\infty$ on
$\mathrm{M}(2, \mathbb{C}) \setminus \mathscr{D}$. -/
theorem contDiffOn_uProj : ContDiffOn ℝ ⊤ uProj {A | ¬ IsDegenerate A} := by
  have heq : uProj = fun A : Mat2ℂ ↦
      ((sigma1 A ^ 2 - sigma2 A ^ 2 : ℝ) : ℂ)⁻¹ •
        (A * Aᴴ - ((sigma2 A ^ 2 : ℝ) : ℂ) • (1 : Mat2ℂ)) := funext uProj_def
  rw [heq]
  have hgap : ContDiffOn ℝ ⊤ (fun A : Mat2ℂ ↦ ((sigma1 A ^ 2 - sigma2 A ^ 2 : ℝ) : ℂ))
      {A | ¬ IsDegenerate A} :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_sigma1_sq.sub contDiffOn_sigma2_sq)
  have hinv : ContDiffOn ℝ ⊤ (fun A : Mat2ℂ ↦ ((sigma1 A ^ 2 - sigma2 A ^ 2 : ℝ) : ℂ)⁻¹)
      {A | ¬ IsDegenerate A} :=
    hgap.inv fun A hA ↦ Complex.ofReal_ne_zero.2 (sigma1_sq_sub_sigma2_sq_pos hA).ne'
  have hnum : ContDiffOn ℝ ⊤ (fun A : Mat2ℂ ↦ (A * Aᴴ - ((sigma2 A ^ 2 : ℝ) : ℂ) • (1 : Mat2ℂ)))
      {A | ¬ IsDegenerate A} :=
    contDiff_mat2Mul_conjTranspose_self.contDiffOn.sub
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_sigma2_sq).smul contDiffOn_const)
  exact hinv.smul hnum

/-! #### Rank-1 projection entry formulas and smooth affine charts for `sDir`, `uDir` -/

/-- If `P : Mat2ℂ` represents `lineProjection p` and `v` is a unit vector in `lineSubmodule p`,
then `P i j = v i * conj (v j)`. -/
private theorem entry_eq_of_toEuclideanCLM_eq_lineProjection {P : Mat2ℂ} {p : CP1}
    (hP : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) P = lineProjection p)
    {v : EuclideanSpace ℂ (Fin 2)} (hv_norm : ‖v‖ = 1) (hv_mem : v ∈ lineSubmodule p)
    (i j : Fin 2) : P i j = v i * conj (v j) := by
  let vs : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := ⟨v, mem_sphere_zero_iff_norm.2 hv_norm⟩
  have hmk : mk 1 vs = p := (unit_mem_lineSubmodule_iff vs p).1 hv_mem
  have happ := congrArg (fun L : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    (L (EuclideanSpace.single j (1 : ℂ))) i) hP
  rw [Matrix.toEuclideanCLM_apply, ← hmk, lineProjection_mk_apply] at happ
  have hlhs : (P.toEuclideanLin (EuclideanSpace.single j (1 : ℂ))) i = P i j := by
    simp [toEuclideanLin, Matrix.mulVec_single]
  have hrhs : ((inner ℂ (vs : EuclideanSpace ℂ (Fin 2)) (EuclideanSpace.single j (1 : ℂ))) •
      (vs : EuclideanSpace ℂ (Fin 2))) i = v i * conj (v j) := by
    simp only [vs, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply']
    fin_cases j <;> simp [mul_comm]
  rw [hlhs, hrhs] at happ
  exact happ

private theorem trace_eq_one_of_toEuclideanCLM_eq_lineProjection {P : Mat2ℂ} {p : CP1}
    (hP : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) P = lineProjection p) :
    P 0 0 + P 1 1 = 1 := by
  obtain ⟨v, hv_norm, hv_mem⟩ := exists_unitVec_mem_lineSubmodule p
  rw [entry_eq_of_toEuclideanCLM_eq_lineProjection hP hv_norm hv_mem 0 0,
    entry_eq_of_toEuclideanCLM_eq_lineProjection hP hv_norm hv_mem 1 1]
  have h := EuclideanSpace.norm_sq_eq v
  rw [hv_norm, one_pow, Fin.sum_univ_two] at h
  have h0 : v 0 * conj (v 0) = ((‖v 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h1 : v 1 * conj (v 1) = ((‖v 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h0, h1, ← Complex.ofReal_add, ← h, Complex.ofReal_one]

private theorem entry_zero_zero_ne_zero_iff_of_lineProjection {P : Mat2ℂ} {p : CP1}
    (hP : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) P = lineProjection p) :
    P 0 0 ≠ 0 ↔ p ≠ cp1Infty := by
  obtain ⟨v, hv_norm, hv_mem⟩ := exists_unitVec_mem_lineSubmodule p
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv_norm
  have hp_eq : p = ofNeZero v hv0 := ((ne_zero_mem_lineSubmodule_iff hv0 p).1 hv_mem).symm
  rw [entry_eq_of_toEuclideanCLM_eq_lineProjection hP hv_norm hv_mem 0 0,
    mul_ne_zero_iff, map_ne_zero, and_self, hp_eq, cp1Infty_eq_ofNeZero]
  rw [ne_eq, ne_eq, ofNeZero_eq_ofNeZero_iff]
  constructor
  · intro hv_z ⟨c, hc, hcv⟩
    have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) hcv
    simp at h0
    exact hv_z h0.symm
  · intro hne hv_z
    apply hne
    have hv1 : v 1 ≠ 0 := by
      intro h1
      apply hv0
      ext i; fin_cases i <;> simp [hv_z, h1]
    refine ⟨v 1, hv1, ?_⟩
    ext i; fin_cases i <;> simp [hv_z]

private theorem eq_cp1Affine_of_lineProjection {P : Mat2ℂ} {p : CP1}
    (hP : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) P = lineProjection p)
    (h00 : P 0 0 ≠ 0) : p = cp1Affine (P 1 0 / P 0 0) := by
  obtain ⟨v, hv_norm, hv_mem⟩ := exists_unitVec_mem_lineSubmodule p
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv_norm
  have hP00 := entry_eq_of_toEuclideanCLM_eq_lineProjection hP hv_norm hv_mem 0 0
  have hP10 := entry_eq_of_toEuclideanCLM_eq_lineProjection hP hv_norm hv_mem 1 0
  have hv0 : v 0 ≠ 0 := fun h ↦ h00 (by simp [hP00, h])
  have hc0 : conj (v 0) ≠ 0 := (map_ne_zero _).2 hv0
  have hrat : P 1 0 / P 0 0 = v 1 / v 0 := by
    rw [hP10, hP00, mul_div_mul_right _ _ hc0]
  rw [hrat, ← (ne_zero_mem_lineSubmodule_iff hv_ne p).1 hv_mem, cp1Affine_eq_ofNeZero,
    ofNeZero_eq_ofNeZero_iff]
  refine ⟨v 0, hv0, ?_⟩
  ext i
  fin_cases i
  · simp
  · simp [mul_div_cancel₀ _ hv0]

private theorem entry_one_one_ne_zero_iff_of_lineProjection {P : Mat2ℂ} {p : CP1}
    (hP : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) P = lineProjection p) :
    P 1 1 ≠ 0 ↔ p ≠ cp1Zero := by
  obtain ⟨v, hv_norm, hv_mem⟩ := exists_unitVec_mem_lineSubmodule p
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv_norm
  have hp_eq : p = ofNeZero v hv0 := ((ne_zero_mem_lineSubmodule_iff hv0 p).1 hv_mem).symm
  rw [entry_eq_of_toEuclideanCLM_eq_lineProjection hP hv_norm hv_mem 1 1,
    mul_ne_zero_iff, map_ne_zero, and_self, hp_eq, cp1Zero_eq_cp1Affine, cp1Affine_eq_ofNeZero]
  rw [ne_eq, ne_eq, ofNeZero_eq_ofNeZero_iff]
  constructor
  · intro hv1 ⟨c, hc, hcv⟩
    have h1 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 1) hcv
    simp at h1
    exact hv1 h1.symm
  · intro hne hv1
    apply hne
    have hv_z : v 0 ≠ 0 := by
      intro h0
      apply hv0
      ext i; fin_cases i <;> simp [h0, hv1]
    refine ⟨v 0, hv_z, ?_⟩
    ext i; fin_cases i <;> simp [hv1]

private theorem eq_cp1Perp_cp1Affine_of_lineProjection {P : Mat2ℂ} {p : CP1}
    (hP : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) P = lineProjection p)
    (h11 : P 1 1 ≠ 0) : p = cp1Perp (cp1Affine (-conj (P 0 1 / P 1 1))) := by
  obtain ⟨v, hv_norm, hv_mem⟩ := exists_unitVec_mem_lineSubmodule p
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv_norm
  have hP11 := entry_eq_of_toEuclideanCLM_eq_lineProjection hP hv_norm hv_mem 1 1
  have hP01 := entry_eq_of_toEuclideanCLM_eq_lineProjection hP hv_norm hv_mem 0 1
  have hv1 : v 1 ≠ 0 := fun h ↦ h11 (by simp [hP11, h])
  have hc1 : conj (v 1) ≠ 0 := (map_ne_zero _).2 hv1
  have hrat : P 0 1 / P 1 1 = v 0 / v 1 := by
    rw [hP01, hP11, mul_div_mul_right _ _ hc1]
  rw [hrat, ← (ne_zero_mem_lineSubmodule_iff hv_ne p).1 hv_mem, cp1Affine_eq_ofNeZero,
    cp1Perp_ofNeZero, ofNeZero_eq_ofNeZero_iff]
  refine ⟨v 1, hv1, ?_⟩
  ext i
  fin_cases i
  · simp [vecPerp_zero, mul_div_cancel₀ _ hv1]
  · simp [vecPerp_one]

/-- Quotient of two `ℝ`-smooth `ℂ`-valued functions with nonvanishing denominator is `ℝ`-smooth. -/
private theorem contDiffOn_div_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℂ} {s : Set E} (hf : ContDiffOn ℝ ⊤ f s) (hg : ContDiffOn ℝ ⊤ g s)
    (hg0 : ∀ x ∈ s, g x ≠ 0) : ContDiffOn ℝ ⊤ (fun x ↦ f x / g x) s := by
  have hinv_nsq : ContDiffOn ℝ ⊤ (fun x ↦ (‖g x‖ ^ 2)⁻¹) s :=
    (contDiffOn_norm_sq_complex hg).inv fun x hx ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 (hg0 x hx))
  have hinv_c : ContDiffOn ℝ ⊤ (fun x ↦ (((‖g x‖ ^ 2)⁻¹ : ℝ) : ℂ)) s :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hinv_nsq
  have hconj : ContDiffOn ℝ ⊤ (fun x ↦ conj (g x)) s :=
    Complex.conjCLE.contDiff.comp_contDiffOn hg
  have hprod : ContDiffOn ℝ ⊤ (fun x ↦ f x * conj (g x) * (((‖g x‖ ^ 2)⁻¹ : ℝ) : ℂ)) s :=
    (hf.mul hconj).mul hinv_c
  refine hprod.congr fun x hx ↦ ?_
  have hg_ne : g x ≠ 0 := hg0 x hx
  have hnsq : g x * conj (g x) = ((‖g x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnsq_ne : ((‖g x‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (pow_ne_zero 2 (norm_ne_zero_iff.2 hg_ne))
  rw [Complex.ofReal_inv, div_eq_iff hg_ne]
  calc f x = f x * (((‖g x‖ ^ 2 : ℝ) : ℂ) * ((‖g x‖ ^ 2 : ℝ) : ℂ)⁻¹) := by
        rw [mul_inv_cancel₀ hnsq_ne, mul_one]
    _ = f x * (g x * conj (g x)) * ((‖g x‖ ^ 2 : ℝ) : ℂ)⁻¹ := by rw [hnsq]; ring
    _ = f x * conj (g x) * ((‖g x‖ ^ 2 : ℝ) : ℂ)⁻¹ * g x := by ring

/-- Generic local smooth affine chart (`cp1Affine`) extracted from a smooth rank-1 projection
`P` matching `lineProjection ∘ d` on `{A | ¬ IsDegenerate A}`. -/
private theorem exists_contDiffAt_cp1Affine_of_proj {P : Mat2ℂ → Mat2ℂ} {d : Mat2ℂ → CP1}
    (hP_smooth : ContDiffOn ℝ ⊤ P {A | ¬ IsDegenerate A})
    (hP_eq : ∀ {A : Mat2ℂ}, ¬ IsDegenerate A →
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (P A) = lineProjection (d A))
    {A₀ : Mat2ℂ} (hA₀ : ¬ IsDegenerate A₀) (hne : d A₀ ≠ cp1Infty) :
    ∃ (W : Set Mat2ℂ) (g : Mat2ℂ → ℂ), IsOpen W ∧ A₀ ∈ W ∧
      W ⊆ {A | ¬ IsDegenerate A} ∧ ContDiffOn ℝ ⊤ g W ∧ ContDiffAt ℝ ⊤ g A₀ ∧
      ∀ A ∈ W, d A = cp1Affine (g A) := by
  let W : Set Mat2ℂ := {A | ¬ IsDegenerate A} ∩ (fun A ↦ P A 0 0) ⁻¹' {z : ℂ | z ≠ 0}
  have hP00_smooth : ContDiffOn ℝ ⊤ (fun A ↦ P A 0 0) {A | ¬ IsDegenerate A} :=
    (contDiffOn_mat2_iff.1 hP_smooth) 0 0
  have hP10_smooth : ContDiffOn ℝ ⊤ (fun A ↦ P A 1 0) {A | ¬ IsDegenerate A} :=
    (contDiffOn_mat2_iff.1 hP_smooth) 1 0
  have hW_open : IsOpen W :=
    hP00_smooth.continuousOn.isOpen_inter_preimage isOpen_not_isDegenerate isOpen_ne
  have hA₀_W : A₀ ∈ W :=
    ⟨hA₀, (entry_zero_zero_ne_zero_iff_of_lineProjection (hP_eq hA₀)).2 hne⟩
  have hW_sub : W ⊆ {A | ¬ IsDegenerate A} := inter_subset_left
  let g : Mat2ℂ → ℂ := fun A ↦ P A 1 0 / P A 0 0
  have hg_smooth : ContDiffOn ℝ ⊤ g W :=
    contDiffOn_div_complex (hP10_smooth.mono hW_sub) (hP00_smooth.mono hW_sub)
      (fun A (hA : A ∈ W) ↦ hA.2)
  exact ⟨W, g, hW_open, hA₀_W, hW_sub, hg_smooth, hg_smooth.contDiffAt (hW_open.mem_nhds hA₀_W),
    fun A hA ↦ eq_cp1Affine_of_lineProjection (hP_eq hA.1) hA.2⟩

/-- Generic local smooth orthogonal-affine chart (`cp1Perp ∘ cp1Affine`) extracted from a smooth
rank-1 projection `P` matching `lineProjection ∘ d` on `{A | ¬ IsDegenerate A}`. -/
private theorem exists_contDiffAt_cp1Perp_cp1Affine_of_proj {P : Mat2ℂ → Mat2ℂ} {d : Mat2ℂ → CP1}
    (hP_smooth : ContDiffOn ℝ ⊤ P {A | ¬ IsDegenerate A})
    (hP_eq : ∀ {A : Mat2ℂ}, ¬ IsDegenerate A →
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (P A) = lineProjection (d A))
    {A₀ : Mat2ℂ} (hA₀ : ¬ IsDegenerate A₀) (hne : d A₀ ≠ cp1Zero) :
    ∃ (W : Set Mat2ℂ) (g : Mat2ℂ → ℂ), IsOpen W ∧ A₀ ∈ W ∧
      W ⊆ {A | ¬ IsDegenerate A} ∧ ContDiffOn ℝ ⊤ g W ∧ ContDiffAt ℝ ⊤ g A₀ ∧
      ∀ A ∈ W, d A = cp1Perp (cp1Affine (g A)) := by
  let W : Set Mat2ℂ := {A | ¬ IsDegenerate A} ∩ (fun A ↦ P A 1 1) ⁻¹' {z : ℂ | z ≠ 0}
  have hP11_smooth : ContDiffOn ℝ ⊤ (fun A ↦ P A 1 1) {A | ¬ IsDegenerate A} :=
    (contDiffOn_mat2_iff.1 hP_smooth) 1 1
  have hP01_smooth : ContDiffOn ℝ ⊤ (fun A ↦ P A 0 1) {A | ¬ IsDegenerate A} :=
    (contDiffOn_mat2_iff.1 hP_smooth) 0 1
  have hW_open : IsOpen W :=
    hP11_smooth.continuousOn.isOpen_inter_preimage isOpen_not_isDegenerate isOpen_ne
  have hA₀_W : A₀ ∈ W :=
    ⟨hA₀, (entry_one_one_ne_zero_iff_of_lineProjection (hP_eq hA₀)).2 hne⟩
  have hW_sub : W ⊆ {A | ¬ IsDegenerate A} := inter_subset_left
  let g : Mat2ℂ → ℂ := fun A ↦ -conj (P A 0 1 / P A 1 1)
  have hg_smooth : ContDiffOn ℝ ⊤ g W :=
    (Complex.conjCLE.contDiff.comp_contDiffOn
      (contDiffOn_div_complex (hP01_smooth.mono hW_sub) (hP11_smooth.mono hW_sub)
        (fun A (hA : A ∈ W) ↦ hA.2))).neg
  exact ⟨W, g, hW_open, hA₀_W, hW_sub, hg_smooth, hg_smooth.contDiffAt (hW_open.mem_nhds hA₀_W),
    fun A hA ↦ eq_cp1Perp_cp1Affine_of_lineProjection (hP_eq hA.1) hA.2⟩

/-- Local $C^\infty$ affine-chart representation of `sDir` near any $A_0 \notin \mathscr{D}$ with
$s(A_0) \neq \infty$. -/
theorem exists_contDiffAt_sDir_cp1Affine {A₀ : Mat2ℂ} (hA₀ : ¬ IsDegenerate A₀)
    (hne : sDir A₀ ≠ cp1Infty) :
    ∃ (W : Set Mat2ℂ) (g : Mat2ℂ → ℂ), IsOpen W ∧ A₀ ∈ W ∧
      W ⊆ {A | ¬ IsDegenerate A} ∧ ContDiffOn ℝ ⊤ g W ∧ ContDiffAt ℝ ⊤ g A₀ ∧
      ∀ A ∈ W, sDir A = cp1Affine (g A) :=
  exists_contDiffAt_cp1Affine_of_proj contDiffOn_sProj toEuclideanCLM_sProj hA₀ hne

/-- Local $C^\infty$ orthogonal affine-chart representation of `sDir` near any
$A_0 \notin \mathscr{D}$ with $s(A_0) \neq 0$. -/
theorem exists_contDiffAt_sDir_cp1Perp_cp1Affine {A₀ : Mat2ℂ} (hA₀ : ¬ IsDegenerate A₀)
    (hne : sDir A₀ ≠ cp1Zero) :
    ∃ (W : Set Mat2ℂ) (g : Mat2ℂ → ℂ), IsOpen W ∧ A₀ ∈ W ∧
      W ⊆ {A | ¬ IsDegenerate A} ∧ ContDiffOn ℝ ⊤ g W ∧ ContDiffAt ℝ ⊤ g A₀ ∧
      ∀ A ∈ W, sDir A = cp1Perp (cp1Affine (g A)) :=
  exists_contDiffAt_cp1Perp_cp1Affine_of_proj contDiffOn_sProj toEuclideanCLM_sProj hA₀ hne

/-- Local $C^\infty$ affine-chart representation of `uDir` near any $A_0 \notin \mathscr{D}$ with
$u(A_0) \neq \infty$. -/
theorem exists_contDiffAt_uDir_cp1Affine {A₀ : Mat2ℂ} (hA₀ : ¬ IsDegenerate A₀)
    (hne : uDir A₀ ≠ cp1Infty) :
    ∃ (W : Set Mat2ℂ) (g : Mat2ℂ → ℂ), IsOpen W ∧ A₀ ∈ W ∧
      W ⊆ {A | ¬ IsDegenerate A} ∧ ContDiffOn ℝ ⊤ g W ∧ ContDiffAt ℝ ⊤ g A₀ ∧
      ∀ A ∈ W, uDir A = cp1Affine (g A) :=
  exists_contDiffAt_cp1Affine_of_proj contDiffOn_uProj toEuclideanCLM_uProj hA₀ hne

/-- Local $C^\infty$ orthogonal affine-chart representation of `uDir` near any
$A_0 \notin \mathscr{D}$ with $u(A_0) \neq 0$. -/
theorem exists_contDiffAt_uDir_cp1Perp_cp1Affine {A₀ : Mat2ℂ} (hA₀ : ¬ IsDegenerate A₀)
    (hne : uDir A₀ ≠ cp1Zero) :
    ∃ (W : Set Mat2ℂ) (g : Mat2ℂ → ℂ), IsOpen W ∧ A₀ ∈ W ∧
      W ⊆ {A | ¬ IsDegenerate A} ∧ ContDiffOn ℝ ⊤ g W ∧ ContDiffAt ℝ ⊤ g A₀ ∧
      ∀ A ∈ W, uDir A = cp1Perp (cp1Affine (g A)) :=
  exists_contDiffAt_cp1Perp_cp1Affine_of_proj contDiffOn_uProj toEuclideanCLM_uProj hA₀ hne

end GlobalSmoothnessOffD

/-! ### 3. Global continuity of $\Lambda$ and $C^\infty$ on $\mathrm{GL}(2, \mathbb{C}) \setminus
\mathscr{D}$ -/

section SingularValueDiagonal

/-- Diagonal singular-value matrix $\Lambda(A) = \mathrm{diag}(\sigma_1(A), \sigma_2(A))$. -/
def svdDiag (A : Mat2ℂ) : Mat2ℂ :=
  Matrix.diagonal ![(sigma1 A : ℂ), (sigma2 A : ℂ)]

/-- Unfolding identity for `svdDiag`. -/
theorem svdDiag_def (A : Mat2ℂ) :
    svdDiag A = Matrix.diagonal ![(sigma1 A : ℂ), (sigma2 A : ℂ)] := by rfl

/-- `svdDiag` ($\Lambda$) is globally continuous on $\mathrm{M}(2, \mathbb{C})$. -/
@[continuity, fun_prop]
theorem continuous_svdDiag : Continuous svdDiag := by
  refine continuous_mat2_of_entries fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · simpa [svdDiag_def, Function.comp_def] using Complex.continuous_ofReal.comp continuous_sigma1
  · simpa [svdDiag_def] using (continuous_const : Continuous fun _ : Mat2ℂ ↦ (0 : ℂ))
  · simpa [svdDiag_def] using (continuous_const : Continuous fun _ : Mat2ℂ ↦ (0 : ℂ))
  · simpa [svdDiag_def, Function.comp_def] using Complex.continuous_ofReal.comp continuous_sigma2

/-- The invertible non-degenerate locus $\mathrm{GL}(2, \mathbb{C}) \setminus \mathscr{D}$ is
open in $\mathrm{M}(2, \mathbb{C})$. -/
theorem isOpen_gl_not_isDegenerate : IsOpen {A : Mat2ℂ | A.det ≠ 0 ∧ ¬ IsDegenerate A} :=
  (isOpen_ne.preimage continuous_mat2Det).inter isOpen_not_isDegenerate

/-- $\sigma_2$ is $C^\infty$ (real analytic) on
$\mathrm{GL}(2, \mathbb{C}) \setminus \mathscr{D}$. -/
theorem contDiffOn_sigma2_gl :
    ContDiffOn ℝ ⊤ sigma2 {A | A.det ≠ 0 ∧ ¬ IsDegenerate A} := by
  have heq : sigma2 = fun A : Mat2ℂ ↦ Real.sqrt (sigma2 A ^ 2) := by
    funext A; exact (Real.sqrt_sq (sigma2_nonneg A)).symm
  rw [heq]
  have hsub : {A : Mat2ℂ | A.det ≠ 0 ∧ ¬ IsDegenerate A} ⊆ {A : Mat2ℂ | ¬ IsDegenerate A} :=
    fun _ h ↦ h.2
  exact (contDiffOn_sigma2_sq.mono hsub).sqrt fun A hA ↦
    (sq_pos_of_pos (sigma2_pos_iff.2 hA.1)).ne'

/-- $\Lambda = \mathrm{diag}(\sigma_1, \sigma_2)$ is $C^\infty$ (real analytic) on
$\mathrm{GL}(2, \mathbb{C}) \setminus \mathscr{D}$. -/
theorem contDiffOn_svdDiag_gl :
    ContDiffOn ℝ ⊤ svdDiag {A | A.det ≠ 0 ∧ ¬ IsDegenerate A} := by
  have hsub : {A : Mat2ℂ | A.det ≠ 0 ∧ ¬ IsDegenerate A} ⊆ {A : Mat2ℂ | ¬ IsDegenerate A} :=
    fun _ h ↦ h.2
  rw [contDiffOn_mat2_iff]
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [svdDiag_def, Function.comp_def] using
      Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_sigma1.mono hsub)
  · simpa [svdDiag_def] using
      (contDiffOn_const : ContDiffOn ℝ ⊤ (fun _ : Mat2ℂ ↦ (0 : ℂ)) _)
  · simpa [svdDiag_def] using
      (contDiffOn_const : ContDiffOn ℝ ⊤ (fun _ : Mat2ℂ ↦ (0 : ℂ)) _)
  · simpa [svdDiag_def, Function.comp_def] using
      Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_sigma2_gl

end SingularValueDiagonal

/-! ### 4. Local $C^\infty$ unitary frames (repaired `\label{l:svd_smooth}`) -/

section LocalSmoothFrames

/-- For any unit vector $u \in \mathbb{C}^2$, the column matrix `colMat (vecPerp u) u` is unitary.
-/
private theorem colMat_vecPerp_mem_unitaryGroup {u : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1) :
    colMat (vecPerp u) u ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff']
  have hnorm_u : conj (u 0) * u 0 + conj (u 1) * u 1 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u
    rw [hu, one_pow, Fin.sum_univ_two] at h
    have h0 : conj (u 0) * u 0 = ((‖u 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h1 : conj (u 1) * u 1 = ((‖u 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h0, h1, ← Complex.ofReal_add, ← h, Complex.ofReal_one]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j
  · simp [colMat_apply, vecPerp_zero, vecPerp_one]
    linear_combination hnorm_u
  · simp [colMat_apply, vecPerp_zero, vecPerp_one]
    ring
  · simp [colMat_apply, vecPerp_zero, vecPerp_one]
    ring
  · simp only [Fin.isValue, Fin.mk_one, colMat_apply, one_ne_zero, ↓reduceIte, RCLike.star_def,
      Matrix.one_apply_eq]
    exact hnorm_u

/-- Repaired Lemma `\label{l:svd_smooth}` (right singular frame on
$\mathrm{M}(2, \mathbb{C}) \setminus \mathscr{D}$): near every non-degenerate matrix $A_0$, there
exists an open neighborhood $W \subseteq \mathrm{M}(2, \mathbb{C}) \setminus \mathscr{D}$ and a
$C^\infty$ unitary frame $V : W \to \mathrm{U}(2)$ diagonalizing $A^* A$ with
$s(A) = V(A) \cdot \infty$. -/
theorem exists_local_contDiff_svd_V {A₀ : Mat2ℂ} (hA₀ : ¬ IsDegenerate A₀) :
    ∃ (W : Set Mat2ℂ) (V : Mat2ℂ → Mat2ℂ), IsOpen W ∧ A₀ ∈ W ∧
      W ⊆ {A | ¬ IsDegenerate A} ∧ ContDiffOn ℝ ⊤ V W ∧
      ∀ A ∈ W, V A ∈ unitaryGroup (Fin 2) ℂ ∧
        Aᴴ * A = V A * Matrix.diagonal ![(sigma1 A : ℂ) ^ 2, (sigma2 A : ℂ) ^ 2] * (V A)ᴴ ∧
        sDir A = matAct (V A) cp1Infty := by
  have htr : sProj A₀ 0 0 + sProj A₀ 1 1 = 1 :=
    trace_eq_one_of_toEuclideanCLM_eq_lineProjection (toEuclideanCLM_sProj hA₀)
  have hk_ex : ∃ k : Fin 2, sProj A₀ k k ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : sProj A₀ 0 0 = 0 := hall 0
    have h1 : sProj A₀ 1 1 = 0 := hall 1
    rw [h0, h1, add_zero] at htr
    exact zero_ne_one htr
  rcases hk_ex with ⟨k, hk⟩
  let w : Mat2ℂ → EuclideanSpace ℂ (Fin 2) := fun A ↦ WithLp.toLp 2 (fun i ↦ sProj A i k)
  let normSqW : Mat2ℂ → ℝ := fun A ↦ ‖sProj A 0 k‖ ^ 2 + ‖sProj A 1 k‖ ^ 2
  have hnormSqW_eq (A : Mat2ℂ) : normSqW A = ‖w A‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hnormSqW_smooth : ContDiffOn ℝ ⊤ normSqW {A | ¬ IsDegenerate A} :=
    (contDiffOn_norm_sq_complex ((contDiffOn_mat2_iff.1 contDiffOn_sProj) 0 k)).add
      (contDiffOn_norm_sq_complex ((contDiffOn_mat2_iff.1 contDiffOn_sProj) 1 k))
  let W : Set Mat2ℂ := {A | ¬ IsDegenerate A} ∩ normSqW ⁻¹' Ioi 0
  have hW_open : IsOpen W :=
    hnormSqW_smooth.continuousOn.isOpen_inter_preimage isOpen_not_isDegenerate isOpen_Ioi
  have hA₀_W : A₀ ∈ W := by
    refine ⟨hA₀, ?_⟩
    fin_cases k
    · have hpos : 0 < ‖sProj A₀ 0 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (by simpa using hk))
      change 0 < ‖sProj A₀ 0 0‖ ^ 2 + ‖sProj A₀ 1 0‖ ^ 2
      linarith [sq_nonneg ‖sProj A₀ 1 0‖]
    · have hpos : 0 < ‖sProj A₀ 1 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (by simpa using hk))
      change 0 < ‖sProj A₀ 0 1‖ ^ 2 + ‖sProj A₀ 1 1‖ ^ 2
      linarith [sq_nonneg ‖sProj A₀ 0 1‖]
  have hW_sub : W ⊆ {A | ¬ IsDegenerate A} := inter_subset_left
  let invNorm : Mat2ℂ → ℝ := fun A ↦ (Real.sqrt (normSqW A))⁻¹
  let v₂ : Mat2ℂ → EuclideanSpace ℂ (Fin 2) := fun A ↦ ((invNorm A : ℝ) : ℂ) • w A
  let V : Mat2ℂ → Mat2ℂ := fun A ↦ colMat (vecPerp (v₂ A)) (v₂ A)
  have hinvNorm_smooth : ContDiffOn ℝ ⊤ invNorm W := by
    have hsq : ContDiffOn ℝ ⊤ (fun A ↦ Real.sqrt (normSqW A)) W :=
      (hnormSqW_smooth.mono hW_sub).sqrt fun A hA ↦ ne_of_gt hA.2
    exact hsq.inv fun A hA ↦ (Real.sqrt_pos.2 hA.2).ne'
  have hv₂_coord_smooth (i : Fin 2) : ContDiffOn ℝ ⊤ (fun A ↦ v₂ A i) W :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hinvNorm_smooth).mul
      (((contDiffOn_mat2_iff.1 contDiffOn_sProj) i k).mono hW_sub)
  have hV_smooth : ContDiffOn ℝ ⊤ V W := by
    rw [contDiffOn_mat2_iff]
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [V, colMat_apply, vecPerp_zero, Function.comp_def] using
        (Complex.conjCLE.contDiff.comp_contDiffOn (hv₂_coord_smooth 1)).neg
    · simpa [V, colMat_apply] using hv₂_coord_smooth 0
    · simpa [V, colMat_apply, vecPerp_one, Function.comp_def] using
        Complex.conjCLE.contDiff.comp_contDiffOn (hv₂_coord_smooth 0)
    · simpa [V, colMat_apply] using hv₂_coord_smooth 1
  refine ⟨W, V, hW_open, hA₀_W, hW_sub, hV_smooth, fun A hA ↦ ?_⟩
  have hnsq_pos : 0 < normSqW A := hA.2
  have hw_norm : ‖w A‖ = Real.sqrt (normSqW A) := by
    rw [hnormSqW_eq A, Real.sqrt_sq (norm_nonneg _)]
  have hv₂_norm : ‖v₂ A‖ = 1 := by
    have hsqrt_pos : 0 < Real.sqrt (normSqW A) := Real.sqrt_pos.2 hnsq_pos
    simp only [v₂, invNorm, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hsqrt_pos.le), hw_norm]
    exact inv_mul_cancel₀ hsqrt_pos.ne'
  have hV_unit : V A ∈ unitaryGroup (Fin 2) ℂ := colMat_vecPerp_mem_unitaryGroup hv₂_norm
  have hw_mem : w A ∈ lineSubmodule (sDir A) := by
    have hcol : w A = (sProj A).toEuclideanLin (EuclideanSpace.single k (1 : ℂ)) := by
      ext i; simp [w, toEuclideanLin, Matrix.mulVec_single]
    rw [hcol, ← Matrix.toEuclideanCLM_apply, toEuclideanCLM_sProj hA.1, ← range_lineProjection]
    exact ⟨EuclideanSpace.single k 1, rfl⟩
  have hv₂_mem : v₂ A ∈ lineSubmodule (sDir A) := (lineSubmodule (sDir A)).smul_mem _ hw_mem
  have hsProj_eq : sProj A = V A * Matrix.diagonal ![(0 : ℂ), (1 : ℂ)] * (V A)ᴴ := by
    ext i j
    rw [entry_eq_of_toEuclideanCLM_eq_lineProjection (toEuclideanCLM_sProj hA.1) hv₂_norm hv₂_mem]
    simp [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, colMat_apply]
  have hAA_eq : Aᴴ * A =
      V A * Matrix.diagonal ![(sigma1 A : ℂ) ^ 2, (sigma2 A : ℂ) ^ 2] * (V A)ᴴ := by
    have hgap : ((sigma1 A ^ 2 - sigma2 A ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (sigma1_sq_sub_sigma2_sq_pos hA.1).ne'
    have hsProj_mul : ((sigma1 A ^ 2 - sigma2 A ^ 2 : ℝ) : ℂ) • sProj A =
        ((sigma1 A ^ 2 : ℝ) : ℂ) • (1 : Mat2ℂ) - Aᴴ * A := by
      rw [sProj_def, smul_smul, mul_inv_cancel₀ hgap, one_smul]
    have hAA_from_proj : Aᴴ * A =
        ((sigma1 A ^ 2 : ℝ) : ℂ) • (1 : Mat2ℂ) -
          ((sigma1 A ^ 2 - sigma2 A ^ 2 : ℝ) : ℂ) • sProj A :=
      eq_sub_of_add_eq' (add_eq_of_eq_sub hsProj_mul)
    have hVVh : V A * (V A)ᴴ = 1 := mem_unitaryGroup_iff.1 hV_unit
    have hdiag_split : Matrix.diagonal ![(sigma1 A : ℂ) ^ 2, (sigma2 A : ℂ) ^ 2] =
        ((sigma1 A ^ 2 : ℝ) : ℂ) • (1 : Mat2ℂ) -
          ((sigma1 A ^ 2 - sigma2 A ^ 2 : ℝ) : ℂ) • Matrix.diagonal ![(0 : ℂ), (1 : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hAA_from_proj, hsProj_eq, hdiag_split, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVVh, Matrix.mul_smul, Matrix.smul_mul]
  have hsDir_eq : sDir A = matAct (V A) cp1Infty := by
    have hv₂_ne : v₂ A ≠ 0 := fun h ↦ by simp [h] at hv₂_norm
    have hVe1 : (V A).toEuclideanLin (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) = v₂ A := by
      ext i; simp [V, toEuclideanLin, Matrix.mulVec_single, colMat_apply]
    have h1_mem : EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ∈ lineSubmodule cp1Infty := by
      rw [cp1Infty_eq_ofNeZero, lineSubmodule_ofNeZero]
      exact Submodule.mem_span_singleton_self _
    have hmat : matAct (V A) cp1Infty = ofNeZero (v₂ A) hv₂_ne := by
      rw [matAct_eq_ofNeZero (by simp) h1_mem (by rw [hVe1]; exact hv₂_ne)]
      simp only [hVe1]
    rw [hmat]
    exact ((ne_zero_mem_lineSubmodule_iff hv₂_ne (sDir A)).1 hv₂_mem).symm
  exact ⟨hV_unit, hAA_eq, hsDir_eq⟩

/-- Repaired Lemma `\label{l:svd_smooth}` (full local SVD on
$\mathrm{GL}(2, \mathbb{C}) \setminus \mathscr{D}$): near every invertible non-degenerate matrix
$A_0$, there exist an open neighborhood
$W \subseteq \mathrm{GL}(2, \mathbb{C}) \setminus \mathscr{D}$ and $C^\infty$ unitary frames
$U, V : W \to \mathrm{U}(2)$ such that $A = U(A) \Lambda(A) V(A)^*$ for all $A \in W$. -/
theorem exists_local_contDiff_svd_gl {A₀ : Mat2ℂ} (hdet₀ : A₀.det ≠ 0) (hA₀ : ¬ IsDegenerate A₀) :
    ∃ (W : Set Mat2ℂ) (U V : Mat2ℂ → Mat2ℂ), IsOpen W ∧ A₀ ∈ W ∧
      W ⊆ {A | A.det ≠ 0 ∧ ¬ IsDegenerate A} ∧
      ContDiffOn ℝ ⊤ U W ∧ ContDiffOn ℝ ⊤ V W ∧
      ∀ A ∈ W, U A ∈ unitaryGroup (Fin 2) ℂ ∧ V A ∈ unitaryGroup (Fin 2) ℂ ∧
        A = U A * svdDiag A * (V A)ᴴ := by
  obtain ⟨W₁, V, hW₁_open, hA₀_W₁, hW₁_sub, hV_smooth, hV_prop⟩ :=
    exists_local_contDiff_svd_V hA₀
  let W : Set Mat2ℂ := W₁ ∩ {A : Mat2ℂ | A.det ≠ 0}
  have hW_open : IsOpen W := hW₁_open.inter (isOpen_ne.preimage continuous_mat2Det)
  have hA₀_W : A₀ ∈ W := ⟨hA₀_W₁, hdet₀⟩
  have hW_sub_W₁ : W ⊆ W₁ := inter_subset_left
  have hW_sub : W ⊆ {A | A.det ≠ 0 ∧ ¬ IsDegenerate A} := fun A hA ↦ ⟨hA.2, hW₁_sub hA.1⟩
  let Dinv : Mat2ℂ → Mat2ℂ := fun A ↦ Matrix.diagonal ![(sigma1 A : ℂ)⁻¹, (sigma2 A : ℂ)⁻¹]
  let U : Mat2ℂ → Mat2ℂ := fun A ↦ A * V A * Dinv A
  have hDinv_smooth : ContDiffOn ℝ ⊤ Dinv W := by
    rw [contDiffOn_mat2_iff]
    intro i j
    fin_cases i <;> fin_cases j
    · have h1 : ContDiffOn ℝ ⊤ (fun A : Mat2ℂ ↦ (sigma1 A)⁻¹) W :=
        (contDiffOn_sigma1.mono fun A hA ↦ (hW_sub hA).2).inv fun A hA ↦
          (sigma1_pos_of_not_isDegenerate (hW_sub hA).2).ne'
      have h1c : ContDiffOn ℝ ⊤ (fun A : Mat2ℂ ↦ ((sigma1 A : ℂ))⁻¹) W := by
        simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_inv] using
          Complex.ofRealCLM.contDiff.comp_contDiffOn h1
      simpa [Dinv] using h1c
    · simpa [Dinv] using (contDiffOn_const : ContDiffOn ℝ ⊤ (fun _ : Mat2ℂ ↦ (0 : ℂ)) W)
    · simpa [Dinv] using (contDiffOn_const : ContDiffOn ℝ ⊤ (fun _ : Mat2ℂ ↦ (0 : ℂ)) W)
    · have h2 : ContDiffOn ℝ ⊤ (fun A : Mat2ℂ ↦ (sigma2 A)⁻¹) W :=
        (contDiffOn_sigma2_gl.mono hW_sub).inv fun A hA ↦
          (sigma2_pos_iff.2 (hW_sub hA).1).ne'
      have h2c : ContDiffOn ℝ ⊤ (fun A : Mat2ℂ ↦ ((sigma2 A : ℂ))⁻¹) W := by
        simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_inv] using
          Complex.ofRealCLM.contDiff.comp_contDiffOn h2
      simpa [Dinv] using h2c
  have hU_smooth : ContDiffOn ℝ ⊤ U W :=
    (contDiffOn_id.mul (hV_smooth.mono hW_sub_W₁)).mul hDinv_smooth
  refine ⟨W, U, V, hW_open, hA₀_W, hW_sub, hU_smooth, hV_smooth.mono hW_sub_W₁, fun A hA ↦ ?_⟩
  obtain ⟨hV_unit, hAA_eq, _⟩ := hV_prop A hA.1
  have hVhV : (V A)ᴴ * V A = 1 := mem_unitaryGroup_iff'.1 hV_unit
  have hVVh : V A * (V A)ᴴ = 1 := mem_unitaryGroup_iff.1 hV_unit
  have hσ1 : (sigma1 A : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (sigma1_pos_of_not_isDegenerate (hW_sub hA).2).ne'
  have hσ2 : (sigma2 A : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (sigma2_pos_iff.2 (hW_sub hA).1).ne'
  have hDinvH : (Dinv A)ᴴ = Dinv A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Dinv]
  have hDinv_sq : Dinv A * Matrix.diagonal ![(sigma1 A : ℂ) ^ 2, (sigma2 A : ℂ) ^ 2] * Dinv A =
      1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i
    · simp; field_simp [hσ1]
    · simp; field_simp [hσ2]
  have hDinv_diag : Dinv A * svdDiag A = 1 := by
    rw [svdDiag_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i
    · simp [inv_mul_cancel₀ hσ1]
    · simp [inv_mul_cancel₀ hσ2]
  have hU_unit : U A ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff']
    calc (U A)ᴴ * U A
        = (Dinv A)ᴴ * (V A)ᴴ * (Aᴴ * A) * V A * Dinv A := by
            simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Dinv A * (V A)ᴴ *
            (V A * Matrix.diagonal ![(sigma1 A : ℂ) ^ 2, (sigma2 A : ℂ) ^ 2] * (V A)ᴴ) *
            V A * Dinv A := by rw [hDinvH, hAA_eq]
      _ = Dinv A * ((V A)ᴴ * V A) *
            Matrix.diagonal ![(sigma1 A : ℂ) ^ 2, (sigma2 A : ℂ) ^ 2] *
            ((V A)ᴴ * V A) * Dinv A := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVhV, Matrix.mul_one, Matrix.mul_one, hDinv_sq]
  have hsvd : A = U A * svdDiag A * (V A)ᴴ := by
    symm
    calc U A * svdDiag A * (V A)ᴴ
        = A * V A * (Dinv A * svdDiag A) * (V A)ᴴ := by simp only [U, Matrix.mul_assoc]
      _ = A * (V A * (V A)ᴴ) := by rw [hDinv_diag, Matrix.mul_one, Matrix.mul_assoc]
      _ = A := by rw [hVVh, Matrix.mul_one]
  exact ⟨hU_unit, hV_unit, hsvd⟩

end LocalSmoothFrames

/-! ### 5. Erratum 1 counterexamples at $\mathrm{diag}(1, 0)$ -/

section Erratum1Counterexamples

/-- The rank-1 diagonal matrix $\mathrm{diag}(1, 0)$ lies outside the degenerate locus
$\mathscr{D}$ ($\sigma_1 = 1 > 0 = \sigma_2$). -/
theorem not_isDegenerate_diag_one_zero :
    ¬ IsDegenerate (Matrix.diagonal ![(1 : ℂ), (0 : ℂ)]) := by
  have h1 : sigma1 (Matrix.diagonal ![(1 : ℂ), (0 : ℂ)]) = 1 := by
    simpa using sigma1_diagonal_of_ge (d₁ := 1) (d₂ := 0) le_rfl zero_le_one
  have h2 : sigma2 (Matrix.diagonal ![(1 : ℂ), (0 : ℂ)]) = 0 := by
    have := sigma2_diagonal_of_ge (d₁ := 1) (d₂ := 0) le_rfl zero_le_one
    simpa only [Complex.ofReal_one, Complex.ofReal_zero] using this
  rw [isDegenerate_def, h1, h2]
  norm_num

/-- For $\lvert t\rvert \le 1$, $\sigma_1(\mathrm{diag}(1, t)) = 1$. -/
theorem sigma1_diag_one_real {t : ℝ} (ht : |t| ≤ 1) :
    sigma1 (Matrix.diagonal ![(1 : ℂ), (t : ℂ)]) = 1 := by
  rw [sigma1_def, Matrix.l2_opNorm_diagonal, Pi.norm_def]
  have hsup : (Finset.univ : Finset (Fin 2)).sup
      (fun i : Fin 2 ↦ ‖(![(1 : ℂ), (t : ℂ)] : Fin 2 → ℂ) i‖₊) =
      max ‖(1 : ℂ)‖₊ ‖(t : ℂ)‖₊ := by
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
    simp
  rw [hsup, NNReal.coe_max, coe_nnNorm, coe_nnNorm, norm_one, Complex.norm_real, Real.norm_eq_abs,
    max_eq_left ht]

/-- For $\lvert t\rvert \le 1$, $\sigma_2(\mathrm{diag}(1, t)) = \lvert t\rvert$. -/
theorem sigma2_diag_one_real {t : ℝ} (ht : |t| ≤ 1) :
    sigma2 (Matrix.diagonal ![(1 : ℂ), (t : ℂ)]) = |t| := by
  rw [sigma2_def, ← sigma1_def, sigma1_diag_one_real ht, div_one, Matrix.det_diagonal,
    Fin.prod_univ_two]
  simp [Complex.norm_real, Real.norm_eq_abs]

/-- Real absolute value is not differentiable at `0`. -/
private theorem not_differentiableAt_abs_zero' : ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  intro h
  have hd_pos : HasDerivWithinAt (abs : ℝ → ℝ) 1 (Ici 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr (fun x hx ↦ abs_of_nonneg hx) (abs_zero)
  have hd_neg : HasDerivWithinAt (abs : ℝ → ℝ) (-1) (Iic 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).neg.hasDerivWithinAt.congr (fun x hx ↦ abs_of_nonpos hx) (by simp)
  have h1 : deriv (abs : ℝ → ℝ) 0 = 1 :=
    (h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hd_pos.derivWithin (uniqueDiffWithinAt_Ici 0))
  have h2 : deriv (abs : ℝ → ℝ) 0 = -1 :=
    (h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
      (hd_neg.derivWithin (uniqueDiffWithinAt_Iic 0))
  linarith

/-- Erratum 1 counterexample (non-differentiability of $\sigma_2$):
$t \mapsto \sigma_2(\mathrm{diag}(1, t))$ is not differentiable at $t = 0$, although
$\mathrm{diag}(1, 0) \in \mathrm{M}(2, \mathbb{C}) \setminus \mathscr{D}$. -/
theorem not_differentiableAt_sigma2_diag_one_zero :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ sigma2 (Matrix.diagonal ![(1 : ℂ), (t : ℂ)])) 0 := by
  intro h
  have hev : (abs : ℝ → ℝ) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ sigma2 (Matrix.diagonal ![(1 : ℂ), (t : ℂ)])) := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)
      fun t ht ↦ ?_
    exact (sigma2_diag_one_real (abs_le.2 ⟨ht.1.le, ht.2.le⟩)).symm
  exact not_differentiableAt_abs_zero' (h.congr_of_eventuallyEq hev)

/-- Erratum 1 counterexample (non-differentiability of $\Lambda$):
`svdDiag` is not differentiable at $\mathrm{diag}(1, 0) \in \mathrm{M}(2, \mathbb{C}) \setminus
\mathscr{D}$. -/
theorem not_differentiableAt_svdDiag_diag_one_zero :
    ¬ DifferentiableAt ℝ svdDiag (Matrix.diagonal ![(1 : ℂ), (0 : ℂ)]) := by
  intro h
  let γ : ℝ → Mat2ℂ := fun t ↦ Matrix.diagonal ![(1 : ℂ), (t : ℂ)]
  have hγ : DifferentiableAt ℝ γ 0 := by
    have hcd : ContDiff ℝ ⊤ γ := by
      rw [contDiff_mat2_iff]
      intro i j
      fin_cases i <;> fin_cases j
      · simpa [γ] using (contDiff_const : ContDiff ℝ ⊤ fun _ : ℝ ↦ (1 : ℂ))
      · simpa [γ] using (contDiff_const : ContDiff ℝ ⊤ fun _ : ℝ ↦ (0 : ℂ))
      · simpa [γ] using (contDiff_const : ContDiff ℝ ⊤ fun _ : ℝ ↦ (0 : ℂ))
      · change ContDiff ℝ ⊤ (fun t : ℝ ↦ Complex.ofRealCLM t)
        exact Complex.ofRealCLM.contDiff
    exact hcd.differentiable (by simp) 0
  have hγ0 : γ 0 = Matrix.diagonal ![(1 : ℂ), (0 : ℂ)] := by simp [γ]
  have hproj : DifferentiableAt ℝ (fun M : Mat2ℂ ↦ (M 1 1).re) (svdDiag (γ 0)) :=
    (Complex.reCLM.comp (mat2EntryCLM 1 1)).differentiableAt
  have hsvd0 : DifferentiableAt ℝ svdDiag (γ 0) := by rwa [hγ0]
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ (svdDiag (γ t) 1 1).re) 0 :=
    DifferentiableAt.comp (f := svdDiag ∘ γ) (g := fun M : Mat2ℂ ↦ (M 1 1).re) 0
      hproj (hsvd0.comp 0 hγ)
  have heq : (fun t : ℝ ↦ (svdDiag (γ t) 1 1).re) =
      fun t : ℝ ↦ sigma2 (Matrix.diagonal ![(1 : ℂ), (t : ℂ)]) := by
    funext t; simp [svdDiag_def, γ]
  rw [heq] at hcomp
  exact not_differentiableAt_sigma2_diag_one_zero hcomp

/-- Erratum 1 counterexample (obstruction to continuous local SVD frames at rank 1):
there exist no neighborhood $W$ of $\mathrm{diag}(1, 0)$ and maps $U, V$ continuous on $W$ such
that $U(A), V(A) \in \mathrm{U}(2)$ and $A = U(A) \Lambda(A) V(A)^*$ on $W$. -/
theorem not_exists_continuous_svd_near_diag_one_zero :
    ¬ ∃ (W : Set Mat2ℂ) (U V : Mat2ℂ → Mat2ℂ),
      W ∈ 𝓝 (Matrix.diagonal ![(1 : ℂ), (0 : ℂ)]) ∧
      ContinuousOn U W ∧ ContinuousOn V W ∧
      ∀ A ∈ W, U A ∈ unitaryGroup (Fin 2) ℂ ∧ V A ∈ unitaryGroup (Fin 2) ℂ ∧
        A = U A * svdDiag A * (V A)ᴴ := by
  rintro ⟨W, U, V, hW, hU, hV, hsvd⟩
  let γ : ℝ → Mat2ℂ := fun t ↦ Matrix.diagonal ![(1 : ℂ), (t : ℂ)]
  have hγ_cont : Continuous γ := by
    refine continuous_mat2_of_entries fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa [γ] using (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℂ))
    · simpa [γ] using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℂ))
    · simpa [γ] using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℂ))
    · simpa [γ] using Complex.continuous_ofReal
  have hγ0 : γ 0 = Matrix.diagonal ![(1 : ℂ), (0 : ℂ)] := by simp [γ]
  have hU0 : ContinuousAt U (γ 0) := hU.continuousAt (hγ0 ▸ hW)
  have hV0 : ContinuousAt V (γ 0) := hV.continuousAt (hγ0 ▸ hW)
  let g : ℝ → ℂ := fun t ↦ (U (γ t)).det * conj (V (γ t)).det
  have hg0 : ContinuousAt g 0 :=
    ((continuous_mat2Det.continuousAt.comp (hU0.comp hγ_cont.continuousAt)).mul
      (Complex.continuous_conj.continuousAt.comp
        (continuous_mat2Det.continuousAt.comp (hV0.comp hγ_cont.continuousAt))))
  have hpre : γ ⁻¹' W ∈ 𝓝 (0 : ℝ) := hγ_cont.continuousAt.preimage_mem_nhds (hγ0 ▸ hW)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.1 hpre
  let r : ℝ := min δ 1
  have hr_pos : 0 < r := lt_min hδ_pos zero_lt_one
  have hg_eq : ∀ {t : ℝ}, |t| < r → t ≠ 0 → g t * ((|t| : ℝ) : ℂ) = (t : ℂ) := by
    intro t ht _
    have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact lt_of_lt_of_le ht (min_le_left δ 1)
    have ht_le1 : |t| ≤ 1 := (lt_of_lt_of_le ht (min_le_right δ 1)).le
    have hmem : γ t ∈ W := hδ_sub ht_ball
    obtain ⟨_, _, hfac⟩ := hsvd (γ t) hmem
    have hdet := congrArg Matrix.det hfac
    have hlhs : (γ t).det = (t : ℂ) := by
      simp [γ, Matrix.det_diagonal, Fin.prod_univ_two]
    rw [hlhs, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, svdDiag_def,
      Matrix.det_diagonal, Fin.prod_univ_two, sigma1_diag_one_real ht_le1,
      sigma2_diag_one_real ht_le1] at hdet
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.ofReal_one, one_mul, Complex.star_def] at hdet
    calc g t * ((|t| : ℝ) : ℂ)
        = (U (γ t)).det * ((|t| : ℝ) : ℂ) * conj (V (γ t)).det := by dsimp [g]; ring
      _ = (t : ℂ) := hdet.symm
  let a : ℕ → ℝ := fun n ↦ r / ((n + 2 : ℕ) : ℝ)
  let b : ℕ → ℝ := fun n ↦ -(r / ((n + 2 : ℕ) : ℝ))
  have ha_tendsto : Tendsto a atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ r / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat r
    exact h0.comp (tendsto_add_atTop_nat 2)
  have hb_tendsto : Tendsto b atTop (𝓝 0) := by
    have hneg : Tendsto (fun n ↦ -a n) atTop (𝓝 (-0)) := ha_tendsto.neg
    simpa [b, a] using hneg
  have hga : ∀ n : ℕ, g (a n) = 1 := fun n ↦ by
    have hden : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 2)
    have ha_pos : 0 < a n := div_pos hr_pos (by linarith)
    have ha_lt : |a n| < r := by
      rw [abs_of_pos ha_pos]
      exact div_lt_self hr_pos hden
    have heq := hg_eq ha_lt ha_pos.ne'
    rw [abs_of_pos ha_pos] at heq
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.2 ha_pos.ne') (by simpa using heq)
  have hgb : ∀ n : ℕ, g (b n) = -1 := fun n ↦ by
    have hden : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 2)
    have ha_pos : 0 < a n := div_pos hr_pos (by linarith)
    have hb_neg : b n < 0 := neg_lt_zero.2 ha_pos
    have hb_lt : |b n| < r := by
      rw [abs_neg, abs_of_pos ha_pos]
      exact div_lt_self hr_pos hden
    have heq := hg_eq hb_lt hb_neg.ne
    rw [abs_of_neg hb_neg, Complex.ofReal_neg] at heq
    have hne : (b n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb_neg.ne
    apply mul_right_cancel₀ hne
    linear_combination -heq
  have hg0_one : g 0 = 1 :=
    tendsto_nhds_unique (hg0.tendsto.comp ha_tendsto)
      (by
        have hconst : g ∘ a = fun _ ↦ (1 : ℂ) := funext hga
        rw [hconst]
        exact tendsto_const_nhds)
  have hg0_neg_one : g 0 = -1 :=
    tendsto_nhds_unique (hg0.tendsto.comp hb_tendsto)
      (by
        have hconst : g ∘ b = fun _ ↦ (-1 : ℂ) := funext hgb
        rw [hconst]
        exact tendsto_const_nhds)
  rw [hg0_one] at hg0_neg_one
  norm_num at hg0_neg_one

end Erratum1Counterexamples

end Papers.arxiv_2501_15940
