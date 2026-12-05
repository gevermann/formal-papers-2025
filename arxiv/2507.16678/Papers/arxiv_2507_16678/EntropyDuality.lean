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

public import PaperLib.Optimization.GameTheory.RegularizedMatrixGame
public import Papers.arxiv_2507_16678.FractionModel

/-!
# Entropy Potential, Fenchel Duality, and EMDA Mirror-Descent Updates

This module formalizes the entropic mirror-descent potential $\psi$ on the row-stochastic
tissue-fraction constraint set $\Gamma \subset \mathbb{R}^{N \times T}$, its gradient, strong
convexity with respect to the matrix $\ell^1$ norm, Fenchel conjugate $\psi^\star$, row-softmax
inverse map, Kullback–Leibler proximal characterization of the EMDA sub-iterates, boundary-face
zero absorption, and concrete instantiation on the 2D half-disk partition witness under standard
Lean axioms.

## Main declarations

* `matInner`, `matInnerBilin`, `matL1Norm`, `matL1Norm_eq_sum_l1NormVec`, `matInnerCLM`: Frobenius
  matrix inner product, bilinear pairing, $\ell^1$ norm, bridge to `GameTheory.l1NormVec`, and
  continuous linear functional under `Matrix.Norms.Elementwise`.
* `negEntropyReal`, `negEntropyEReal`, `matGradPsi`, `hasFDerivAt_negEntropyReal`,
  `negEntropyReal_bounds`, `negEntropyReal_uniformFrac`, `cornerFrac`, `negEntropyReal_cornerFrac`:
  entropy potential $\psi$, its interior Fréchet derivative $\ln(F) + 1$, and sharp range bounds
  $[-N \ln T, 0]$.
* `sub_one_mul_log_ge_two_mul_sq_div`, `negEntropy_strongConv_grad`,
  `negEntropy_inv_N_mul_sq_le_inner_grad`, `isStronglyConvexWrt_negEntropyReal`,
  `modulus_inv_N_sharp`: strong convexity with sharp modulus $1/N$ with respect to `matL1Norm` both
  in gradient form on `fracSetInterior N T` and globally on `fracSet N T`.
* `negEntropyStar`, `rowSoftmax`, `rowSoftmax_mem_fracSetInterior`, `rowSoftmax_add_row_const`,
  `isGreatest_inner_sub_negEntropy`, `fenchelConjugate_negEntropyEReal`,
  `hasFDerivAt_negEntropyStar`: Fenchel conjugate $\psi^\star$ as row-wise `Finset.logSumExp`,
  shift invariance, and gradient $\nabla\psi^\star$.
* `matLog`, `emdaDualStep`, `emdaExplicitStep`, `emdaDualStep_eq_emdaExplicitStep`,
  `emdaExplicitStep_mem_fracSetInterior`, `emdaExplicitStep_eq_zero_of_eq_zero`, `rowKLDivergence`,
  `emdaExplicitStep_isLeast_klProximal`, `emdaExplicitStep_klProximal_eq_iff`: EMDA duality,
  multiplicative-weight update, boundary zero absorption, and KL proximal optimality.
* `negEntropyReal_halfDisk_bounds`, `hasFDerivAt_negEntropyReal_halfDisk`,
  `negEntropy_strongConv_grad_halfDisk`, `emda_halfDisk_klProximal`: concrete instantiations on
  `volumeFractionMat halfDiskPart halfDiskSubpart`.

## Source correspondence

Formalization of `arxiv_submission.tex` (`arXiv:2507.16678`):
* Section 3.1 (`\eqref{eq:entropy}`, lines 411–433): `negEntropyReal`, `negEntropyEReal`,
  `matGradPsi`, `hasFDerivAt_negEntropyReal`.
* Section 3.1 (`\label{lem:entropy}` part (i), `\eqref{eq:strongconv}`, lines 434–442) and
  Appendix (lines 1044–1068): `sub_one_mul_log_ge_two_mul_sq_div`, `negEntropy_strongConv_grad`,
  `negEntropy_inv_N_mul_sq_le_inner_grad`, `isStronglyConvexWrt_negEntropyReal`,
  `modulus_inv_N_sharp`.
* Section 3.1 (`\label{lem:entropy}` part (ii), `\eqref{eq:entropystar}`, lines 443–449) and
  Appendix (lines 1069–1099): `negEntropyStar`, `isGreatest_inner_sub_negEntropy`,
  `fenchelConjugate_negEntropyEReal`.
* Section 3.1 (`\eqref{eq:EDA}`, `\eqref{eq:itn}`, lines 451–471): `rowSoftmax`,
  `rowSoftmax_mem_fracSetInterior`, `rowSoftmax_add_row_const`, `hasFDerivAt_negEntropyStar`,
  `matLog`, `emdaDualStep`, `emdaExplicitStep`, `emdaDualStep_eq_emdaExplicitStep`,
  `emdaExplicitStep_mem_fracSetInterior`, `emdaExplicitStep_eq_zero_of_eq_zero`,
  `rowKLDivergence`, `emdaExplicitStep_isLeast_klProximal`, `emdaExplicitStep_klProximal_eq_iff`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2507_16678

open Set
open scoped BigOperators

/-! ### 1. Matrix Inner Product, $\ell^1$ Norm, and Entropy Potential -/

section MatrixPairings

section InnerOps
variable {N T : ℕ}

/-- Entrywise Frobenius matrix inner product `⟨A, B⟩ = ∑ n, ∑ j, A n j * B n j`. -/
def matInner (A B : Matrix (Fin N) (Fin T) ℝ) : ℝ := ∑ n, ∑ j, A n j * B n j
lemma matInner_def (A B : Matrix (Fin N) (Fin T) ℝ) :
    matInner A B = ∑ n, ∑ j, A n j * B n j := rfl
@[simp, grind =] lemma matInner_apply (A B : Matrix (Fin N) (Fin T) ℝ) :
    matInner A B = ∑ n, ∑ j, A n j * B n j := rfl

/-- Symmetry of `matInner`. -/
theorem matInner_comm (A B : Matrix (Fin N) (Fin T) ℝ) : matInner A B = matInner B A := by
  simp only [matInner_apply, mul_comm]
/-- Left additivity of `matInner`. -/
theorem matInner_add_left (A₁ A₂ B : Matrix (Fin N) (Fin T) ℝ) :
    matInner (A₁ + A₂) B = matInner A₁ B + matInner A₂ B := by
  simp only [matInner_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
/-- Right additivity of `matInner`. -/
theorem matInner_add_right (A B₁ B₂ : Matrix (Fin N) (Fin T) ℝ) :
    matInner A (B₁ + B₂) = matInner A B₁ + matInner A B₂ := by
  simp only [matInner_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
/-- Left subtraction linearity of `matInner`. -/
theorem matInner_sub_left (A₁ A₂ B : Matrix (Fin N) (Fin T) ℝ) :
    matInner (A₁ - A₂) B = matInner A₁ B - matInner A₂ B := by
  simp only [matInner_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
/-- Right subtraction linearity of `matInner`. -/
theorem matInner_sub_right (A B₁ B₂ : Matrix (Fin N) (Fin T) ℝ) :
    matInner A (B₁ - B₂) = matInner A B₁ - matInner A B₂ := by
  simp only [matInner_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
/-- Left scalar homogeneity of `matInner`. -/
theorem matInner_smul_left (c : ℝ) (A B : Matrix (Fin N) (Fin T) ℝ) :
    matInner (c • A) B = c * matInner A B := by
  simp only [matInner_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
/-- Right scalar homogeneity of `matInner`. -/
theorem matInner_smul_right (c : ℝ) (A B : Matrix (Fin N) (Fin T) ℝ) :
    matInner A (c • B) = c * matInner A B := by
  rw [matInner_comm, matInner_smul_left, matInner_comm]
end InnerOps

/-- Bilinear form `matInnerBilin N T` pairing `Matrix (Fin N) (Fin T) ℝ` with itself via
`matInner`. -/
def matInnerBilin (N T : ℕ) :
    Matrix (Fin N) (Fin T) ℝ →ₗ[ℝ] Matrix (Fin N) (Fin T) ℝ →ₗ[ℝ] ℝ where
  toFun A :=
    { toFun := fun B ↦ matInner A B
      map_add' := fun B₁ B₂ ↦ matInner_add_right A B₁ B₂
      map_smul' := fun c B ↦ matInner_smul_right c A B }
  map_add' A₁ A₂ := by ext B; exact matInner_add_left A₁ A₂ B
  map_smul' c A := by ext B; exact matInner_smul_left c A B

lemma matInnerBilin_def (N T : ℕ) (A B : Matrix (Fin N) (Fin T) ℝ) :
    matInnerBilin N T A B = matInner A B := rfl
@[simp, grind =] lemma matInnerBilin_apply (N T : ℕ) (A B : Matrix (Fin N) (Fin T) ℝ) :
    matInnerBilin N T A B = matInner A B := rfl

variable {N T : ℕ}

/-- Entrywise matrix $\ell^1$ norm `‖A‖₁ = ∑ n, ∑ j, |A n j|`. -/
def matL1Norm (A : Matrix (Fin N) (Fin T) ℝ) : ℝ := ∑ n, ∑ j, |A n j|
lemma matL1Norm_def (A : Matrix (Fin N) (Fin T) ℝ) :
    matL1Norm A = ∑ n, ∑ j, |A n j| := rfl
@[grind =] lemma matL1Norm_apply (A : Matrix (Fin N) (Fin T) ℝ) :
    matL1Norm A = ∑ n, ∑ j, |A n j| := rfl

/-- Bridge between `matL1Norm` and the row-wise sum of `GameTheory.l1NormVec`. -/
theorem matL1Norm_eq_sum_l1NormVec (A : Matrix (Fin N) (Fin T) ℝ) :
    matL1Norm A = ∑ n, GameTheory.l1NormVec (A n) := by
  simp only [matL1Norm_apply, GameTheory.l1NormVec_apply]
/-- Nonnegativity of `matL1Norm`. -/
theorem matL1Norm_nonneg (A : Matrix (Fin N) (Fin T) ℝ) : 0 ≤ matL1Norm A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
/-- Negation invariance of `matL1Norm`. -/
@[simp, grind =] theorem matL1Norm_neg (A : Matrix (Fin N) (Fin T) ℝ) :
    matL1Norm (-A) = matL1Norm A := by simp [matL1Norm_apply]
/-- Absolute homogeneity of `matL1Norm`. -/
theorem matL1Norm_smul (c : ℝ) (A : Matrix (Fin N) (Fin T) ℝ) :
    matL1Norm (c • A) = |c| * matL1Norm A := by
  simp only [matL1Norm_apply, Matrix.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]
/-- Symmetry `matL1Norm (A - B) = matL1Norm (B - A)`. -/
theorem matL1Norm_sub_comm (A B : Matrix (Fin N) (Fin T) ℝ) :
    matL1Norm (A - B) = matL1Norm (B - A) :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _
/-- Definiteness of `matL1Norm`. -/
@[simp, grind =] theorem matL1Norm_eq_zero_iff {A : Matrix (Fin N) (Fin T) ℝ} :
    matL1Norm A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ Matrix.ext fun n j ↦ ?_, by rintro rfl; simp [matL1Norm_apply]⟩
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp
    (matL1Norm_apply A ▸ h) n (Finset.mem_univ n)
  exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ abs_nonneg _)).mp hrow j (Finset.mem_univ j))

section ElementwiseNorm
open scoped Matrix.Norms.Elementwise

/-- Dual-norm Hölder bound `|matInner A B| ≤ matL1Norm A * ‖B‖` under the elementwise sup norm. -/
theorem abs_matInner_le_matL1Norm_mul_norm (A B : Matrix (Fin N) (Fin T) ℝ) :
    |matInner A B| ≤ matL1Norm A * ‖B‖ := by
  calc |matInner A B|
      ≤ ∑ n, |∑ j, A n j * B n j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n, ∑ j, |A n j * B n j| := Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n, ∑ j, |A n j| * ‖B‖ := Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs (B n j) ▸ Matrix.norm_apply_le_norm B)
          (abs_nonneg _)
    _ = matL1Norm A * ‖B‖ := by simp only [matL1Norm_apply, ← Finset.sum_mul]

/-- Continuous linear functional `B ↦ matInner A B` under `Matrix.Norms.Elementwise`. -/
def matInnerCLM (A : Matrix (Fin N) (Fin T) ℝ) :=
  let mk : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (toFun : E → ℝ) (hadd : ∀ x y, toFun (x + y) = toFun x + toFun y)
      (hsmul : ∀ (c : ℝ) (x : E), toFun (c • x) = c * toFun x)
      (C : ℝ) (hbound : ∀ x, |toFun x| ≤ C * ‖x‖), E →L[ℝ] ℝ :=
    fun toFun hadd hsmul C hbound ↦
      LinearMap.mkContinuous { toFun := toFun, map_add' := hadd, map_smul' := hsmul }
        C fun x ↦ by simpa [Real.norm_eq_abs] using hbound x
  mk (E := Matrix (Fin N) (Fin T) ℝ) (fun B ↦ matInner A B)
    (fun B₁ B₂ ↦ by
      change ∑ n, ∑ j, A n j * (B₁ n j + B₂ n j) =
        (∑ n, ∑ j, A n j * B₁ n j) + ∑ n, ∑ j, A n j * B₂ n j
      simp only [mul_add, Finset.sum_add_distrib])
    (fun c B ↦ by
      change ∑ n, ∑ j, A n j * (c * B n j) = c * ∑ n, ∑ j, A n j * B n j
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
    (matL1Norm A) (abs_matInner_le_matL1Norm_mul_norm A)

lemma matInnerCLM_def (A : Matrix (Fin N) (Fin T) ℝ) :
    ⇑(matInnerCLM A) = fun B ↦ matInner A B := rfl
@[simp, grind =] lemma matInnerCLM_apply (A B : Matrix (Fin N) (Fin T) ℝ) :
    matInnerCLM A B = matInner A B := rfl

private def projCLM (n : Fin N) (j : Fin T) :=
  let mk : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (toFun : E → ℝ) (hadd : ∀ x y, toFun (x + y) = toFun x + toFun y)
      (hsmul : ∀ (c : ℝ) (x : E), toFun (c • x) = c * toFun x)
      (C : ℝ) (hbound : ∀ x, |toFun x| ≤ C * ‖x‖), E →L[ℝ] ℝ :=
    fun toFun hadd hsmul C hbound ↦
      LinearMap.mkContinuous { toFun := toFun, map_add' := hadd, map_smul' := hsmul }
        C fun x ↦ by simpa [Real.norm_eq_abs] using hbound x
  mk (E := Matrix (Fin N) (Fin T) ℝ) (fun G ↦ G n j) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) 1
    fun G ↦ by simpa [one_mul, Real.norm_eq_abs] using Matrix.norm_apply_le_norm G

private lemma projCLM_apply (n : Fin N) (j : Fin T) (G : Matrix (Fin N) (Fin T) ℝ) :
    projCLM n j G = G n j := rfl
private lemma hasFDerivAt_projCLM (n : Fin N) (j : Fin T) (F : Matrix (Fin N) (Fin T) ℝ) :
    HasFDerivAt (fun G : Matrix (Fin N) (Fin T) ℝ ↦ G n j) (projCLM n j) F :=
  (projCLM n j).hasFDerivAt
end ElementwiseNorm

end MatrixPairings

section EntropyPotential
variable {N T : ℕ}

/-- Real negative Shannon entropy potential `ψ(F) = ∑ n, ∑ j, F n j * Real.log (F n j)` with the
standard convention `0 * Real.log 0 = 0`. -/
def negEntropyReal (F : Matrix (Fin N) (Fin T) ℝ) : ℝ := ∑ n, ∑ j, F n j * Real.log (F n j)
lemma negEntropyReal_def (F : Matrix (Fin N) (Fin T) ℝ) :
    negEntropyReal F = ∑ n, ∑ j, F n j * Real.log (F n j) := rfl
@[simp, grind =] lemma negEntropyReal_apply (F : Matrix (Fin N) (Fin T) ℝ) :
    negEntropyReal F = ∑ n, ∑ j, F n j * Real.log (F n j) := rfl

/-- Continuity of `negEntropyReal` across `Matrix (Fin N) (Fin T) ℝ`. -/
@[fun_prop] theorem continuous_negEntropyReal : Continuous (negEntropyReal (N := N) (T := T)) :=
  continuous_finsetSum Finset.univ fun n _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    Real.continuous_mul_log.comp ((continuous_apply j).comp (continuous_apply n))

/-- Extended-real negative entropy potential equal to `negEntropyReal F` on `fracSet N T` and
`⊤` outside `fracSet N T`. -/
def negEntropyEReal (N T : ℕ) (F : Matrix (Fin N) (Fin T) ℝ) : EReal := by
  classical
  exact if F ∈ fracSet N T then (negEntropyReal F : EReal) else ⊤
@[simp, grind =] lemma negEntropyEReal_of_mem {F : Matrix (Fin N) (Fin T) ℝ}
    (hF : F ∈ fracSet N T) : negEntropyEReal N T F = (negEntropyReal F : EReal) := by
  classical
  simp [negEntropyEReal, hF]
@[simp, grind =] lemma negEntropyEReal_of_notMem {F : Matrix (Fin N) (Fin T) ℝ}
    (hF : F ∉ fracSet N T) : negEntropyEReal N T F = ⊤ := by
  classical
  simp [negEntropyEReal, hF]
/-- `negEntropyEReal N T` never takes the value `⊥`. -/
theorem negEntropyEReal_ne_bot (F : Matrix (Fin N) (Fin T) ℝ) : negEntropyEReal N T F ≠ ⊥ := by
  by_cases hF : F ∈ fracSet N T <;> simp [hF]
/-- `negEntropyEReal N T F = ⊤` if and only if `F ∉ fracSet N T`. -/
theorem negEntropyEReal_eq_top_iff {F : Matrix (Fin N) (Fin T) ℝ} :
    negEntropyEReal N T F = ⊤ ↔ F ∉ fracSet N T := by
  by_cases hF : F ∈ fracSet N T <;> simp [hF]
/-- Lower semicontinuity of `negEntropyEReal N T` on `Matrix (Fin N) (Fin T) ℝ`. -/
theorem lowerSemicontinuous_negEntropyEReal : LowerSemicontinuous (negEntropyEReal N T) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]; intro a; induction a using EReal.rec with
  | bot =>
    rw [show negEntropyEReal N T ⁻¹' Ioi (⊥ : EReal) = Set.univ from by
      ext F; simp [bot_lt_iff_ne_bot, negEntropyEReal_ne_bot F]]
    exact isOpen_univ
  | coe r =>
    rw [show negEntropyEReal N T ⁻¹' Ioi (r : EReal) =
      (fracSet N T)ᶜ ∪ {F | r < negEntropyReal F} from by
        ext F; by_cases hF : F ∈ fracSet N T <;> simp [hF]]
    exact (isClosed_fracSet N T).isOpen_compl.union
      (isOpen_lt continuous_const continuous_negEntropyReal)
  | top =>
    rw [show negEntropyEReal N T ⁻¹' Ioi (⊤ : EReal) = ∅ from by ext F; simp]
    exact isOpen_empty

/-- Formal entrywise gradient matrix `∇ψ(F)_{nj} = Real.log (F n j) + 1`. -/
def matGradPsi (F : Matrix (Fin N) (Fin T) ℝ) : Matrix (Fin N) (Fin T) ℝ :=
  Matrix.of fun n j ↦ Real.log (F n j) + 1
lemma matGradPsi_def (F : Matrix (Fin N) (Fin T) ℝ) :
    matGradPsi F = Matrix.of fun n j ↦ Real.log (F n j) + 1 := rfl
@[simp, grind =] lemma matGradPsi_apply (F : Matrix (Fin N) (Fin T) ℝ) (n : Fin N) (j : Fin T) :
    matGradPsi F n j = Real.log (F n j) + 1 := rfl

section FDerivEntropy
open scoped Matrix.Norms.Elementwise

/-- At every interior matrix `F ∈ fracSetInterior N T`, `negEntropyReal` has Fréchet derivative
`dG ↦ matInner (matGradPsi F) dG`. -/
theorem hasFDerivAt_negEntropyReal {F : Matrix (Fin N) (Fin T) ℝ}
    (hF : F ∈ fracSetInterior N T) :
    HasFDerivAt negEntropyReal (matInnerCLM (matGradPsi F)) F := by
  have hterm : ∀ n j, HasFDerivAt (fun G : Matrix (Fin N) (Fin T) ℝ ↦ G n j * Real.log (G n j))
      ((Real.log (F n j) + 1) • projCLM n j) F := fun n j ↦
    (Real.hasDerivAt_mul_log (hF.1 n j).ne').comp_hasFDerivAt
      (f := fun G : Matrix (Fin N) (Fin T) ℝ ↦ G n j) F (hasFDerivAt_projCLM n j F)
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun n _ ↦
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm n j
  have hclm : matInnerCLM (matGradPsi F) = ∑ n, ∑ j, (Real.log (F n j) + 1) • projCLM n j := by
    ext dG
    simp [matInnerCLM_apply, matInner_apply, matGradPsi_apply, sum_apply, smul_apply,
      smul_eq_mul, projCLM_apply]
  rw [hclm]; exact hsum

/-- Explicit `fderiv` evaluation for `negEntropyReal` at `F ∈ fracSetInterior N T`. -/
theorem fderiv_negEntropyReal_apply {F : Matrix (Fin N) (Fin T) ℝ}
    (hF : F ∈ fracSetInterior N T) (dG : Matrix (Fin N) (Fin T) ℝ) :
    fderiv ℝ negEntropyReal F dG = matInner (matGradPsi F) dG :=
  (congrArg (fun L ↦ L dG) (hasFDerivAt_negEntropyReal hF).fderiv).trans (matInnerCLM_apply _ _)
end FDerivEntropy

/-- On `fracSet N T`, `negEntropyReal F` is nonpositive. -/
theorem negEntropyReal_nonpos {F : Matrix (Fin N) (Fin T) ℝ} (hF : F ∈ fracSet N T) :
    negEntropyReal F ≤ 0 :=
  Finset.sum_nonpos fun n _ ↦ Finset.sum_nonpos fun j _ ↦
    Real.mul_log_nonpos (hF.1 n j) (fracSet_le_one hF n j)

/-- For `0 < T` and `F ∈ fracSet N T`, `negEntropyReal F` is bounded below by
`-(N * Real.log T)`. -/
theorem negEntropyReal_ge_neg_mul_log (hT : 0 < T) {F : Matrix (Fin N) (Fin T) ℝ}
    (hF : F ∈ fracSet N T) : -((N : ℝ) * Real.log T) ≤ negEntropyReal F := by
  have hne : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩
  have hrow : ∀ n : Fin N, -Real.log T ≤ ∑ j : Fin T, F n j * Real.log (F n j) := fun n ↦ by
    have hle := Finset.sum_mul_sub_sum_mul_log_le_logSumExp
      (mem_fracSet_iff_isSimplexWeightOn.mp hF n) (fun _ : Fin T ↦ (0 : ℝ))
    have hconst : (Finset.univ : Finset (Fin T)).logSumExp (fun _ ↦ (0 : ℝ)) = Real.log T := by
      simpa [Finset.card_fin] using Finset.logSumExp_const hne 0
    simp only [mul_zero, Finset.sum_const_zero, zero_sub] at hle
    linarith [hconst]
  calc -((N : ℝ) * Real.log T) = ∑ _n : Fin N, (-Real.log T) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    _ ≤ negEntropyReal F := Finset.sum_le_sum fun n _ ↦ hrow n

/-- Range bounds `-((N : ℝ) * Real.log T) ≤ negEntropyReal F ≤ 0` for `0 < T` and
`F ∈ fracSet N T`. -/
theorem negEntropyReal_bounds (hT : 0 < T) {F : Matrix (Fin N) (Fin T) ℝ}
    (hF : F ∈ fracSet N T) :
    -((N : ℝ) * Real.log T) ≤ negEntropyReal F ∧ negEntropyReal F ≤ 0 :=
  ⟨negEntropyReal_ge_neg_mul_log hT hF, negEntropyReal_nonpos hF⟩

/-- Attainment of the lower bound at `uniformFrac N T` when `0 < T`. -/
theorem negEntropyReal_uniformFrac (N : ℕ) {T : ℕ} (hT : 0 < T) :
    negEntropyReal (uniformFrac N T) = -((N : ℝ) * Real.log T) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  simp only [negEntropyReal_apply, uniformFrac_apply, Real.log_inv, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  rw [← mul_assoc (T : ℝ), mul_inv_cancel₀ hT_pos.ne', one_mul]; ring

/-- Equality `negEntropyReal F = -((N : ℝ) * Real.log T)` on `fracSet N T` characterizes
`uniformFrac N T`. -/
theorem negEntropyReal_eq_neg_mul_log_iff (hT : 0 < T) {F : Matrix (Fin N) (Fin T) ℝ}
    (hF : F ∈ fracSet N T) : negEntropyReal F = -((N : ℝ) * Real.log T) ↔ F = uniformFrac N T := by
  have hne : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ negEntropyReal_uniformFrac N hT⟩
  have hrow_ge : ∀ n : Fin N, 0 ≤ GameTheory.shiftedNegEntropy (F n) := fun n ↦
    GameTheory.shiftedNegEntropy_nonneg (ProbabilityTheory.isProbDist_iff.mpr ⟨hF.1 n, hF.2 n⟩)
  have hsum_zero : ∑ n : Fin N, GameTheory.shiftedNegEntropy (F n) = 0 := by
    simp only [GameTheory.shiftedNegEntropy_apply, Fintype.card_fin, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [← negEntropyReal_apply F, heq]; ring
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun n _ ↦ hrow_ge n)] at hsum_zero
  ext n j
  have hzero_n := (GameTheory.shiftedNegEntropy_eq_zero_iff
    (ProbabilityTheory.isProbDist_iff.mpr ⟨hF.1 n, hF.2 n⟩)).mp (hsum_zero n (Finset.mem_univ n))
  simpa [Fintype.card_fin, uniformFrac_apply] using congrFun hzero_n j

/-- Pure-tissue corner matrix putting mass `1` on tissue `choice n` in row `n`. -/
def cornerFrac (N T : ℕ) (choice : Fin N → Fin T) : Matrix (Fin N) (Fin T) ℝ :=
  Matrix.of fun n j ↦ if j = choice n then 1 else 0
lemma cornerFrac_def (N T : ℕ) (choice : Fin N → Fin T) :
    cornerFrac N T choice = Matrix.of fun n j ↦ if j = choice n then 1 else 0 := rfl
@[simp, grind =] lemma cornerFrac_apply (N T : ℕ) (choice : Fin N → Fin T) (n : Fin N)
    (j : Fin T) : cornerFrac N T choice n j = if j = choice n then 1 else 0 := rfl
/-- Every pure-tissue corner matrix belongs to `fracSet N T`. -/
theorem cornerFrac_mem_fracSet (N T : ℕ) (choice : Fin N → Fin T) :
    cornerFrac N T choice ∈ fracSet N T :=
  ⟨fun n j ↦ by rw [cornerFrac_apply]; split_ifs <;> norm_num, fun n ↦ by simp [cornerFrac_apply]⟩
/-- Attainment of the upper bound `0` at every corner vertex `cornerFrac N T choice`. -/
theorem negEntropyReal_cornerFrac (N T : ℕ) (choice : Fin N → Fin T) :
    negEntropyReal (cornerFrac N T choice) = 0 := by
  simp only [negEntropyReal_apply, cornerFrac_apply]
  exact Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> simp
end EntropyPotential

/-! ### 2. Strong Convexity of the Entropy Potential (Lemma 1(i)) -/

section StrongConvexity

/-- Elementary logarithmic inequality `2 * (t - 1) ^ 2 / (t + 1) ≤ (t - 1) * Real.log t` for
every `t > 0`. -/
theorem sub_one_mul_log_ge_two_mul_sq_div {t : ℝ} (ht : 0 < t) :
    2 * (t - 1) ^ 2 / (t + 1) ≤ (t - 1) * Real.log t := by
  let g : ℝ → ℝ := fun x ↦ Real.log x - 2 * (x - 1) / (x + 1)
  have hg_cont : ContinuousOn g (Ioi (0 : ℝ)) :=
    (Real.continuousOn_log.mono fun _ hx ↦ (Set.mem_Ioi.mp hx).ne').sub
      ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div
        (continuousOn_id.add continuousOn_const) fun _ hx ↦ by linarith [Set.mem_Ioi.mp hx])
  have hg_deriv : ∀ x ∈ interior (Ioi (0 : ℝ)),
      HasDerivWithinAt g ((x - 1) ^ 2 / (x * (x + 1) ^ 2)) (interior (Ioi (0 : ℝ))) x := by
    intro x hx; rw [interior_Ioi] at hx
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    have hx1_ne : x + 1 ≠ 0 := by linarith
    have hnum : HasDerivAt (fun y : ℝ ↦ 2 * (y - 1)) 2 x := by
      simpa using ((hasDerivAt_id x).sub_const 1).const_mul 2
    have hden : HasDerivAt (fun y : ℝ ↦ y + 1) 1 x := (hasDerivAt_id x).add_const 1
    have hd := (Real.hasDerivAt_log hx_pos.ne').sub (hnum.div hden hx1_ne)
    rw [show x⁻¹ - (2 * (x + 1) - 2 * (x - 1) * 1) / (x + 1) ^ 2 =
        (x - 1) ^ 2 / (x * (x + 1) ^ 2) by field_simp [hx_pos.ne', hx1_ne]; ring] at hd
    exact hd.hasDerivWithinAt
  have hg_mono : MonotoneOn g (Ioi (0 : ℝ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0) hg_cont hg_deriv fun _ hx ↦ by
      rw [interior_Ioi] at hx; positivity [Set.mem_Ioi.mp hx]
  have hg1 : g 1 = 0 := by simp [g]
  have hprod : 0 ≤ (t - 1) * g t := by
    rcases le_or_gt 1 t with h1t | ht1
    · exact mul_nonneg (sub_nonneg.mpr h1t)
        (hg1 ▸ hg_mono (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr ht) h1t)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht1.le)
        (hg1 ▸ hg_mono (Set.mem_Ioi.mpr ht) (Set.mem_Ioi.mpr zero_lt_one) ht1.le)
  have hrew : (t - 1) * g t = (t - 1) * Real.log t - 2 * (t - 1) ^ 2 / (t + 1) := by
    simp only [g]; ring
  linarith

/-- Gradient strong convexity inequality (`\eqref{eq:strongconv}`) on `fracSetInterior N T`:
`‖F - G‖₁² ≤ N * ⟨∇ψ(F) - ∇ψ(G), F - G⟩`. -/
theorem negEntropy_strongConv_grad {N T : ℕ} {F G : Matrix (Fin N) (Fin T) ℝ}
    (hF : F ∈ fracSetInterior N T) (hG : G ∈ fracSetInterior N T) :
    (matL1Norm (F - G)) ^ 2 ≤ (N : ℝ) * matInner (matGradPsi F - matGradPsi G) (F - G) := by
  have hgrad_eq : matInner (matGradPsi F - matGradPsi G) (F - G) =
      ∑ n, ∑ j, (F n j - G n j) * Real.log (F n j / G n j) := by
    rw [matInner_apply]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.sub_apply, matGradPsi_apply]
    rw [show Real.log (F n j) + 1 - (Real.log (G n j) + 1) = Real.log (F n j) - Real.log (G n j)
      by ring, ← Real.log_div (hF.1 n j).ne' (hG.1 n j).ne', mul_comm]
  have hterm_ge : ∀ n j, 2 * (F n j - G n j) ^ 2 / (F n j + G n j) ≤
      (F n j - G n j) * Real.log (F n j / G n j) := fun n j ↦ by
    have hf_pos := hF.1 n j; have hg_pos := hG.1 n j
    have hlog := mul_le_mul_of_nonneg_left
      (sub_one_mul_log_ge_two_mul_sq_div (div_pos hf_pos hg_pos)) hg_pos.le
    have hsum_ne : F n j + G n j ≠ 0 := (add_pos hf_pos hg_pos).ne'
    have hL : G n j * (2 * (F n j / G n j - 1) ^ 2 / (F n j / G n j + 1)) =
        2 * (F n j - G n j) ^ 2 / (F n j + G n j) := by field_simp [hg_pos.ne', hsum_ne]
    have hR : G n j * ((F n j / G n j - 1) * Real.log (F n j / G n j)) =
        (F n j - G n j) * Real.log (F n j / G n j) := by field_simp [hg_pos.ne']
    linarith
  have hrow_cs : ∀ n : Fin N,
      (∑ j, |F n j - G n j|) ^ 2 ≤ ∑ j, 2 * (F n j - G n j) ^ 2 / (F n j + G n j) := fun n ↦ by
    have hden_one : ∑ j : Fin T, (F n j + G n j) / 2 = 1 := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib, hF.2 n, hG.2 n]; norm_num
    have hsed := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun j ↦ |F n j - G n j|)
      fun j _ ↦ div_pos (add_pos (hF.1 n j) (hG.1 n j)) zero_lt_two
    rw [hden_one, div_one] at hsed
    refine hsed.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [sq_abs]; field_simp [(add_pos (hF.1 n j) (hG.1 n j)).ne']
  have houter_cs :
      (matL1Norm (F - G)) ^ 2 ≤ (N : ℝ) * ∑ n : Fin N, (∑ j, |F n j - G n j|) ^ 2 := by
    simpa [matL1Norm_apply, Matrix.sub_apply] using Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin N)) (fun _ ↦ (1 : ℝ)) (fun n ↦ ∑ j, |F n j - G n j|)
  calc (matL1Norm (F - G)) ^ 2
      ≤ (N : ℝ) * ∑ n : Fin N, (∑ j, |F n j - G n j|) ^ 2 := houter_cs
    _ ≤ (N : ℝ) * ∑ n : Fin N, ∑ j, 2 * (F n j - G n j) ^ 2 / (F n j + G n j) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hrow_cs n) (Nat.cast_nonneg N)
    _ ≤ (N : ℝ) * ∑ n : Fin N, ∑ j, (F n j - G n j) * Real.log (F n j / G n j) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun j _ ↦
          hterm_ge n j) (Nat.cast_nonneg N)
    _ = (N : ℝ) * matInner (matGradPsi F - matGradPsi G) (F - G) := by rw [hgrad_eq]

/-- Normalized gradient strong convexity inequality for `0 < N`:
`(N : ℝ)⁻¹ * (matL1Norm (F - G)) ^ 2 ≤ matInner (matGradPsi F - matGradPsi G) (F - G)`. -/
theorem negEntropy_inv_N_mul_sq_le_inner_grad {N T : ℕ} (hN : 0 < N)
    {F G : Matrix (Fin N) (Fin T) ℝ} (hF : F ∈ fracSetInterior N T)
    (hG : G ∈ fracSetInterior N T) :
    (N : ℝ)⁻¹ * (matL1Norm (F - G)) ^ 2 ≤ matInner (matGradPsi F - matGradPsi G) (F - G) := by
  rw [← div_eq_inv_mul, div_le_iff₀ (Nat.cast_pos.mpr hN), mul_comm]
  exact negEntropy_strongConv_grad hF hG

/-- Global `(N : ℝ)⁻¹`-strong convexity of `negEntropyReal` on the full closed set `fracSet N T`
with respect to `matL1Norm` for `0 < N`, derived from
`GameTheory.isStronglyConvexWrt_l1NormVec_shiftedNegEntropy`. -/
theorem isStronglyConvexWrt_negEntropyReal {N T : ℕ} (hN : 0 < N) :
    TauCeti.IsStronglyConvexWrt (fracSet N T) matL1Norm (N : ℝ)⁻¹ negEntropyReal := by
  refine ⟨convex_fracSet N T, fun F hF G hG a b ha hb hab ↦ ?_⟩
  have hsc := GameTheory.isStronglyConvexWrt_l1NormVec_shiftedNegEntropy (A := Fin T)
  have hlog_eq : a * Real.log T + b * Real.log T = Real.log T := by
    rw [← add_mul, hab, one_mul]
  have hrow : ∀ n : Fin N,
      (∑ j, (a • F + b • G) n j * Real.log ((a • F + b • G) n j)) ≤
        a * (∑ j, F n j * Real.log (F n j)) + b * (∑ j, G n j * Real.log (G n j)) -
          a * b * ((1 : ℝ) / 2 * (GameTheory.l1NormVec (F n - G n)) ^ 2) := fun n ↦ by
    have hline := hsc.2 (ProbabilityTheory.isProbDist_iff.mpr ⟨hF.1 n, hF.2 n⟩)
      (ProbabilityTheory.isProbDist_iff.mpr ⟨hG.1 n, hG.2 n⟩) ha hb hab
    simp only [GameTheory.shiftedNegEntropy_apply, Fintype.card_fin] at hline
    have hcomb : a • F n + b • G n = (a • F + b • G) n := rfl
    rw [hcomb] at hline; linarith
  have hsum : negEntropyReal (a • F + b • G) ≤
      a * negEntropyReal F + b * negEntropyReal G -
        a * b * ((1 : ℝ) / 2 * ∑ n : Fin N, (GameTheory.l1NormVec (F n - G n)) ^ 2) :=
    (Finset.sum_le_sum fun n _ ↦ hrow n).trans_eq <| by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        negEntropyReal_apply]
  have hcs : (matL1Norm (F - G)) ^ 2 ≤
      (N : ℝ) * ∑ n : Fin N, (GameTheory.l1NormVec (F n - G n)) ^ 2 := by
    rw [matL1Norm_eq_sum_l1NormVec]
    have hsub : ∀ n : Fin N, (F - G) n = F n - G n := fun _ ↦ rfl
    simp_rw [hsub]
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) (fun _ ↦ (1 : ℝ))
        (fun n ↦ GameTheory.l1NormVec (F n - G n))
  have hinv_le : (N : ℝ)⁻¹ * (matL1Norm (F - G)) ^ 2 ≤
      ∑ n : Fin N, (GameTheory.l1NormVec (F n - G n)) ^ 2 := by
    rw [← div_eq_inv_mul, div_le_iff₀ (Nat.cast_pos.mpr hN), mul_comm]; exact hcs
  have hab_nn : 0 ≤ a * b := mul_nonneg ha hb
  nlinarith

private lemma sum_two_points {T : ℕ} {j0 j1 : Fin T} (hne : j0 ≠ j1) (f : Fin T → ℝ)
    (h0 : ∀ j, j ≠ j0 → j ≠ j1 → f j = 0) : ∑ j : Fin T, f j = f j0 + f j1 := by
  let rest : Finset (Fin T) := (Finset.univ : Finset (Fin T)) \ {j0, j1}
  have hsplit : (Finset.univ : Finset (Fin T)) = insert j0 (insert j1 rest) := by
    ext j; simp [rest]; tauto
  rw [hsplit, Finset.sum_insert (by simp [rest, hne]), Finset.sum_insert (by simp [rest]),
    Finset.sum_eq_zero fun j hj ↦ by
      simp only [rest, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or] at hj
      exact h0 j hj.1 hj.2, add_zero]

private def sharpPairRow (T : ℕ) (α ε sgn : ℝ) (j : Fin T) : ℝ :=
  if j.1 = 0 then (1 - (T - 2 : ℝ) * (α / T)) / 2 + sgn * ε
  else if j.1 = 1 then (1 - (T - 2 : ℝ) * (α / T)) / 2 - sgn * ε
  else α / T

private lemma sharpPairRow_pos {T : ℕ} (hT : 2 ≤ T) {α ε : ℝ} (hα0 : 0 < α)
    (hε0 : 0 < ε) (hε_lt : ε < (1 - (T - 2 : ℝ) * (α / T)) / 2) (sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) (j : Fin T) : 0 < sharpPairRow T α ε sgn j := by
  have hT_pos : (0 : ℝ) < T := by positivity
  simp only [sharpPairRow]; split_ifs
  · rcases hsgn with rfl | rfl <;> linarith
  · rcases hsgn with rfl | rfl <;> linarith
  · exact div_pos hα0 hT_pos

private lemma sum_sharpPairRow {T : ℕ} (hT : 2 ≤ T) (α ε sgn : ℝ) :
    ∑ j : Fin T, sharpPairRow T α ε sgn j = 1 := by
  let j0 : Fin T := ⟨0, by omega⟩; let j1 : Fin T := ⟨1, by omega⟩
  have hj01 : j0 ≠ j1 := fun h ↦ by have hv := congrArg Fin.val h; simp [j0, j1] at hv
  let rest : Finset (Fin T) := (Finset.univ : Finset (Fin T)) \ {j0, j1}
  have hsplit : (Finset.univ : Finset (Fin T)) = insert j0 (insert j1 rest) := by
    ext j; simp [rest]; tauto
  rw [hsplit, Finset.sum_insert (by simp [rest, hj01]), Finset.sum_insert (by simp [rest])]
  have hrest : ∀ j ∈ rest, sharpPairRow T α ε sgn j = α / T := fun j hj ↦ by
    simp only [rest, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and, not_or] at hj
    have hj0' : j.1 ≠ 0 := fun h ↦ hj.1 (Fin.ext h)
    have hj1' : j.1 ≠ 1 := fun h ↦ hj.2 (Fin.ext h)
    simp [sharpPairRow, hj0', hj1']
  have hcard : (rest.card : ℝ) = (T : ℝ) - 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, Finset.card_pair hj01,
      Nat.cast_sub hT, Nat.cast_ofNat]
  rw [show sharpPairRow T α ε sgn j0 = (1 - (T - 2 : ℝ) * (α / T)) / 2 + sgn * ε by
      simp [sharpPairRow, j0],
    show sharpPairRow T α ε sgn j1 = (1 - (T - 2 : ℝ) * (α / T)) / 2 - sgn * ε by
      simp [sharpPairRow, j1],
    Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul, hcard]
  ring

/-- Gradient sharpness: for `0 < N`, `2 ≤ T`, and any `C > (N : ℝ)⁻¹`, there exist distinct
`F, G ∈ fracSetInterior N T` violating `C * ‖F - G‖₁² ≤ ⟨∇ψ(F) - ∇ψ(G), F - G⟩`. -/
theorem exists_strongConv_grad_lt_of_gt {N T : ℕ} (hN : 0 < N) (hT : 2 ≤ T) {C : ℝ}
    (hC : (N : ℝ)⁻¹ < C) :
    ∃ F ∈ fracSetInterior N T, ∃ G ∈ fracSetInterior N T,
      F ≠ G ∧ matInner (matGradPsi F - matGradPsi G) (F - G) < C * (matL1Norm (F - G)) ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hC_pos : 0 < C := (inv_pos.mpr hN_pos).trans hC
  let r : ℝ := ((N : ℝ) * C)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (mul_pos hN_pos hC_pos)
  have hr_lt : r < 1 := (inv_lt_one_iff₀).mpr (Or.inr <| by
    simpa [mul_inv_cancel₀ hN_pos.ne'] using mul_lt_mul_of_pos_left hC hN_pos)
  let α : ℝ := (1 - r) / 4
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα1 : α < 1 / 2 := by dsimp [α]; linarith
  have hT_pos : (0 : ℝ) < T := by positivity
  let δ : ℝ := (T - 2 : ℝ) * (α / T)
  have hδ_lt : δ < α := by
    have h1 : ((T : ℝ) - 2) / T < 1 := by rw [div_lt_one hT_pos]; linarith
    calc δ = (((T : ℝ) - 2) / T) * α := by dsimp [δ]; ring
      _ < 1 * α := mul_lt_mul_of_pos_right h1 hα0
      _ = α := one_mul α
  let a0 : ℝ := (1 - δ) / 2
  have ha0_pos : 0 < a0 := by dsimp [a0]; linarith
  let ε : ℝ := α * a0
  have hε0 : 0 < ε := mul_pos hα0 ha0_pos
  have hε_lt : ε < a0 := by dsimp [ε]; nlinarith
  let F : Matrix (Fin N) (Fin T) ℝ := Matrix.of fun _ j ↦ sharpPairRow T α ε 1 j
  let G : Matrix (Fin N) (Fin T) ℝ := Matrix.of fun _ j ↦ sharpPairRow T α ε (-1) j
  let j0 : Fin T := ⟨0, by omega⟩
  let j1 : Fin T := ⟨1, by omega⟩
  have hj01 : j0 ≠ j1 := fun h ↦ by have hv := congrArg Fin.val h; simp [j0, j1] at hv
  have hF0 : ∀ n, F n j0 = a0 + ε := fun _ ↦ by simp [F, sharpPairRow, j0, a0, δ]
  have hF1 : ∀ n, F n j1 = a0 - ε := fun _ ↦ by simp [F, sharpPairRow, j1, a0, δ]
  have hG0 : ∀ n, G n j0 = a0 - ε := fun _ ↦ by
    simp only [G, Matrix.of_apply, sharpPairRow, j0, ↓reduceIte, neg_mul, a0, δ]; ring
  have hG1 : ∀ n, G n j1 = a0 + ε := fun _ ↦ by simp [G, sharpPairRow, j1, a0, δ]
  have hL1 : matL1Norm (F - G) = 4 * (N : ℝ) * ε := by
    have hrow : ∀ n : Fin N, ∑ j : Fin T, |F n j - G n j| = 4 * ε := fun n ↦ by
      have h0 : ∀ j : Fin T, j ≠ j0 → j ≠ j1 → |F n j - G n j| = 0 := fun j hnj0 hnj1 ↦ by
        have hj0' : j.1 ≠ 0 := fun h ↦ hnj0 (Fin.ext h)
        have hj1' : j.1 ≠ 1 := fun h ↦ hnj1 (Fin.ext h)
        simp [F, G, sharpPairRow, hj0', hj1']
      rw [sum_two_points hj01 _ h0, hF0 n, hF1 n, hG0 n, hG1 n]
      have hv0 : |a0 + ε - (a0 - ε)| = 2 * ε := by
        rw [show a0 + ε - (a0 - ε) = 2 * ε by ring, abs_of_pos (by linarith)]
      have hv1 : |a0 - ε - (a0 + ε)| = 2 * ε := by
        rw [show a0 - ε - (a0 + ε) = -(2 * ε) by ring, abs_neg, abs_of_pos (by linarith)]
      rw [hv0, hv1]; ring
    rw [matL1Norm_apply]
    simp_rw [Matrix.sub_apply, hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hgrad : matInner (matGradPsi F - matGradPsi G) (F - G) =
      4 * (N : ℝ) * ε * Real.log ((1 + α) / (1 - α)) := by
    have hratio : (a0 + ε) / (a0 - ε) = (1 + α) / (1 - α) := by
      have heq_p : a0 + ε = a0 * (1 + α) := by dsimp [ε]; ring
      have heq_m : a0 - ε = a0 * (1 - α) := by dsimp [ε]; ring
      rw [heq_p, heq_m, mul_div_mul_left _ _ ha0_pos.ne']
    have hrow : ∀ n : Fin N,
        ∑ j : Fin T, (matGradPsi F n j - matGradPsi G n j) * (F n j - G n j) =
          4 * ε * Real.log ((1 + α) / (1 - α)) := fun n ↦ by
      have h0 : ∀ j : Fin T, j ≠ j0 → j ≠ j1 →
          (matGradPsi F n j - matGradPsi G n j) * (F n j - G n j) = 0 := fun j hnj0 hnj1 ↦ by
        have hj0' : j.1 ≠ 0 := fun h ↦ hnj0 (Fin.ext h)
        have hj1' : j.1 ≠ 1 := fun h ↦ hnj1 (Fin.ext h)
        simp [F, G, sharpPairRow, hj0', hj1']
      rw [sum_two_points hj01 _ h0]
      simp only [matGradPsi_apply]; rw [hF0 n, hF1 n, hG0 n, hG1 n]
      have hlog0 : Real.log (a0 + ε) + 1 - (Real.log (a0 - ε) + 1) =
          Real.log ((1 + α) / (1 - α)) := by
        rw [show Real.log (a0 + ε) + 1 - (Real.log (a0 - ε) + 1) =
          Real.log ((a0 + ε) / (a0 - ε)) by rw [Real.log_div (by linarith) (by linarith)]; ring,
          hratio]
      have hlog1 : Real.log (a0 - ε) + 1 - (Real.log (a0 + ε) + 1) =
          -Real.log ((1 + α) / (1 - α)) := by
        rw [show Real.log (a0 - ε) + 1 - (Real.log (a0 + ε) + 1) =
          -Real.log ((a0 + ε) / (a0 - ε)) by rw [Real.log_div (by linarith) (by linarith)]; ring,
          hratio]
      rw [hlog0, hlog1]; ring
    rw [matInner_apply]
    simp_rw [Matrix.sub_apply, hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hlog_le : Real.log ((1 + α) / (1 - α)) ≤ 2 * α / (1 - α) := by
    have h1 := Real.log_le_sub_one_of_pos
      (div_pos (show 0 < 1 + α by linarith) (show 0 < 1 - α by linarith))
    have h2 : (1 + α) / (1 - α) - 1 = 2 * α / (1 - α) := by
      field_simp [show (1 - α) ≠ 0 by linarith]; ring
    linarith
  have hprod_gt : r < (1 - δ) * (1 - α) := by
    have h1 : (1 - α) ^ 2 ≤ (1 - δ) * (1 - α) := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hsq : 1 - 2 * α < (1 - α) ^ 2 := by nlinarith [sq_pos_of_pos hα0]
    have hhalf : 1 - 2 * α = (1 + r) / 2 := by dsimp [α]; ring
    linarith
  have hmain : 4 * (N : ℝ) * ε * (2 * α / (1 - α)) < C * (4 * (N : ℝ) * ε) ^ 2 := by
    have h1m_pos : 0 < (1 - δ) * (1 - α) := by nlinarith
    have hmul_gt : 1 < (N : ℝ) * C * ((1 - δ) * (1 - α)) := by
      have hmul : (N : ℝ) * C * r = 1 := mul_inv_cancel₀ (mul_pos hN_pos hC_pos).ne'
      nlinarith [mul_pos hN_pos hC_pos]
    have hdiv_lt : 1 / ((N : ℝ) * ((1 - δ) * (1 - α))) < C := by
      rw [div_lt_iff₀ (mul_pos hN_pos h1m_pos)]; linarith
    have hcoef : 4 * (N : ℝ) * ε * (2 * α / (1 - α)) =
        (1 / ((N : ℝ) * ((1 - δ) * (1 - α)))) * (4 * (N : ℝ) * ε) ^ 2 := by
      have hε_eq : ε = α * ((1 - δ) / 2) := rfl
      field_simp [hN_pos.ne', show (1 - δ) ≠ 0 by linarith, show (1 - α) ≠ 0 by linarith]
      rw [hε_eq]; ring
    rw [hcoef]
    exact mul_lt_mul_of_pos_right hdiv_lt
      (sq_pos_of_pos (mul_pos (mul_pos (by norm_num) hN_pos) hε0))
  refine ⟨F, ⟨fun _ j ↦ sharpPairRow_pos hT hα0 hε0 hε_lt 1 (Or.inl rfl) j,
      fun _ ↦ sum_sharpPairRow hT α ε 1⟩,
    G, ⟨fun _ j ↦ sharpPairRow_pos hT hα0 hε0 hε_lt (-1) (Or.inr rfl) j,
      fun _ ↦ sum_sharpPairRow hT α ε (-1)⟩,
    fun heq ↦ by
      have h0 := congrArg (fun M : Matrix (Fin N) (Fin T) ℝ ↦ M ⟨0, hN⟩ j0) heq
      rw [hF0 ⟨0, hN⟩, hG0 ⟨0, hN⟩] at h0; linarith, ?_⟩
  rw [hgrad, hL1]
  have h4ne : 0 ≤ 4 * (N : ℝ) * ε := by positivity
  linarith [mul_le_mul_of_nonneg_left hlog_le h4ne]

section SharpnessNormed
open scoped Matrix.Norms.Elementwise

/-- No constant strictly larger than `(N : ℝ)⁻¹` can serve as the strong convexity modulus of
`negEntropyReal` on `fracSet N T` wrt `matL1Norm` when `0 < N` and `2 ≤ T`. -/
theorem not_isStronglyConvexWrt_negEntropyReal_of_gt {N T : ℕ} (hN : 0 < N) (hT : 2 ≤ T)
    {C : ℝ} (hC : (N : ℝ)⁻¹ < C) :
    ¬ TauCeti.IsStronglyConvexWrt (fracSet N T) matL1Norm C negEntropyReal := by
  intro hsc
  obtain ⟨F, hF, G, hG, -, hlt⟩ := exists_strongConv_grad_lt_of_gt hN hT hC
  have hdF := hasFDerivAt_negEntropyReal hF; have hdG := hasFDerivAt_negEntropyReal hG
  have hbF := hsc.bregmanDivergence_ge matL1Norm_neg (fracSetInterior_subset_fracSet N T hG)
    (fracSetInterior_subset_fracSet N T hF) hdF.differentiableAt
  have hbG := hsc.bregmanDivergence_ge matL1Norm_neg (fracSetInterior_subset_fracSet N T hF)
    (fracSetInterior_subset_fracSet N T hG) hdG.differentiableAt
  have hsymm := hdF.bregmanDivergence_add_symm hdG
  rw [matL1Norm_sub_comm G F] at hbF
  rw [show (matInnerCLM (matGradPsi F) - matInnerCLM (matGradPsi G)) (F - G) =
      matInner (matGradPsi F - matGradPsi G) (F - G) by
    simp only [sub_apply, matInnerCLM_apply, matInner_sub_left]] at hsymm
  linarith
end SharpnessNormed

/-- **Exact sharpness of the `1 / N` strong convexity modulus**: for `0 < N` and `2 ≤ T`,
`(N : ℝ)⁻¹` is the greatest modulus `C` for which `negEntropyReal` is `C`-strongly convex on
`fracSet N T` with respect to `matL1Norm`. -/
theorem modulus_inv_N_sharp {N T : ℕ} (hN : 0 < N) (hT : 2 ≤ T) :
    IsGreatest {C : ℝ | TauCeti.IsStronglyConvexWrt (fracSet N T) matL1Norm C negEntropyReal}
      (N : ℝ)⁻¹ := by
  refine ⟨isStronglyConvexWrt_negEntropyReal hN, fun _ hC ↦ ?_⟩
  by_contra! hgt
  exact not_isStronglyConvexWrt_negEntropyReal_of_gt hN hT hgt hC

end StrongConvexity

/-! ### 3. Fenchel Conjugate and Row Softmax (Lemma 1(ii)) -/

section FenchelConjugate
variable {N T : ℕ}

/-- Fenchel conjugate `ψ⋆(F) = ∑ n, log (∑ j, exp (F n j))` expressed via row-wise
`Finset.logSumExp`. -/
def negEntropyStar (F : Matrix (Fin N) (Fin T) ℝ) : ℝ :=
  ∑ n, (Finset.univ : Finset (Fin T)).logSumExp (F n)
lemma negEntropyStar_def (F : Matrix (Fin N) (Fin T) ℝ) :
    negEntropyStar F = ∑ n, (Finset.univ : Finset (Fin T)).logSumExp (F n) := rfl
@[simp, grind =] lemma negEntropyStar_apply (F : Matrix (Fin N) (Fin T) ℝ) :
    negEntropyStar F = ∑ n, (Finset.univ : Finset (Fin T)).logSumExp (F n) := rfl

/-- Row-wise softmax operator `softmax_r(F)` applying `Finset.softmax Finset.univ` to each row. -/
def rowSoftmax (F : Matrix (Fin N) (Fin T) ℝ) : Matrix (Fin N) (Fin T) ℝ :=
  Matrix.of fun n j ↦ (Finset.univ : Finset (Fin T)).softmax (F n) j
lemma rowSoftmax_def (F : Matrix (Fin N) (Fin T) ℝ) :
    rowSoftmax F = Matrix.of fun n j ↦ (Finset.univ : Finset (Fin T)).softmax (F n) j := rfl
@[simp, grind =] lemma rowSoftmax_apply (F : Matrix (Fin N) (Fin T) ℝ) (n : Fin N) (j : Fin T) :
    rowSoftmax F n j = (Finset.univ : Finset (Fin T)).softmax (F n) j := rfl

private lemma finset_univ_nonempty (hT : 0 < T) : (Finset.univ : Finset (Fin T)).Nonempty :=
  ⟨⟨0, hT⟩, Finset.mem_univ _⟩

/-- For `0 < T`, `rowSoftmax F` belongs to the relative interior `fracSetInterior N T`. -/
theorem rowSoftmax_mem_fracSetInterior (hT : 0 < T) (F : Matrix (Fin N) (Fin T) ℝ) :
    rowSoftmax F ∈ fracSetInterior N T :=
  ⟨fun n j ↦ Finset.softmax_pos (finset_univ_nonempty hT) (F n) j,
    fun n ↦ by
      simp only [rowSoftmax_apply]
      exact Finset.sum_softmax (finset_univ_nonempty hT) (F n)⟩

/-- For `0 < T`, `rowSoftmax F` belongs to `fracSet N T`. -/
theorem rowSoftmax_mem_fracSet (hT : 0 < T) (F : Matrix (Fin N) (Fin T) ℝ) :
    rowSoftmax F ∈ fracSet N T :=
  fracSetInterior_subset_fracSet N T (rowSoftmax_mem_fracSetInterior hT F)

/-- Adding a row-dependent constant `c n` across each row leaves `rowSoftmax` unchanged. -/
theorem rowSoftmax_add_row_const (F : Matrix (Fin N) (Fin T) ℝ) (c : Fin N → ℝ) :
    rowSoftmax (Matrix.of fun n j ↦ F n j + c n) = rowSoftmax F := by
  ext n j; simp only [rowSoftmax_apply]
  exact congrFun (Finset.softmax_add_const Finset.univ (F n) (c n)) j

/-- Gibbs variational upper bound: for every `G ∈ fracSet N T`,
`matInner G F - negEntropyReal G ≤ negEntropyStar F`. -/
theorem inner_sub_negEntropy_le {F G : Matrix (Fin N) (Fin T) ℝ} (hG : G ∈ fracSet N T) :
    matInner G F - negEntropyReal G ≤ negEntropyStar F := by
  rw [matInner_apply, negEntropyReal_apply, negEntropyStar_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun n _ ↦
    Finset.sum_mul_sub_sum_mul_log_le_logSumExp (mem_fracSet_iff_isSimplexWeightOn.mp hG n) (F n)

/-- Uniqueness of the Gibbs variational maximizer over `fracSet N T` for `0 < T`:
`matInner G F - negEntropyReal G = negEntropyStar F ↔ G = rowSoftmax F`. -/
theorem inner_sub_negEntropy_eq_iff (hT : 0 < T) {F G : Matrix (Fin N) (Fin T) ℝ}
    (hG : G ∈ fracSet N T) :
    matInner G F - negEntropyReal G = negEntropyStar F ↔ G = rowSoftmax F := by
  have hrow_le : ∀ n : Fin N,
      (∑ j : Fin T, G n j * F n j - ∑ j : Fin T, G n j * Real.log (G n j)) ≤
        (Finset.univ : Finset (Fin T)).logSumExp (F n) := fun n ↦
    Finset.sum_mul_sub_sum_mul_log_le_logSumExp (mem_fracSet_iff_isSimplexWeightOn.mp hG n) (F n)
  have hdiff : negEntropyStar F - (matInner G F - negEntropyReal G) =
      ∑ n : Fin N, ((Finset.univ : Finset (Fin T)).logSumExp (F n) -
        (∑ j : Fin T, G n j * F n j - ∑ j : Fin T, G n j * Real.log (G n j))) := by
    simp only [negEntropyStar_apply, matInner_apply, negEntropyReal_apply, Finset.sum_sub_distrib]
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hzero : ∑ n : Fin N, ((Finset.univ : Finset (Fin T)).logSumExp (F n) -
        (∑ j : Fin T, G n j * F n j - ∑ j : Fin T, G n j * Real.log (G n j))) = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun n _ ↦ sub_nonneg.mpr (hrow_le n))] at hzero
    ext n j
    exact (Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff
      (mem_fracSet_iff_isSimplexWeightOn.mp hG n) (F n)).mp
      (by linarith [hzero n (Finset.mem_univ n)]) j (Finset.mem_univ j)
  · rintro rfl
    rw [matInner_apply, negEntropyReal_apply, negEntropyStar_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ (Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff
      (Finset.isSimplexWeightOn_softmax (finset_univ_nonempty hT) (F n)) (F n)).mpr fun _ _ ↦ rfl

/-- Attained supremum characterization (`\eqref{eq:entropystar}`): for `0 < T`,
`negEntropyStar F` is the greatest value of `matInner G F - negEntropyReal G` over `fracSet N T`.
-/
theorem isGreatest_inner_sub_negEntropy (hT : 0 < T) (F : Matrix (Fin N) (Fin T) ℝ) :
    IsGreatest ((fun G ↦ matInner G F - negEntropyReal G) '' fracSet N T) (negEntropyStar F) :=
  ⟨⟨rowSoftmax F, rowSoftmax_mem_fracSet hT F,
    (inner_sub_negEntropy_eq_iff hT (rowSoftmax_mem_fracSet hT F)).mpr rfl⟩,
    fun _ ⟨_, hG, hEq⟩ ↦ hEq ▸ inner_sub_negEntropy_le hG⟩

/-- Unique maximizer existence in `fracSet N T` for `matInner G F - negEntropyReal G`. -/
theorem existsUnique_max_inner_sub_negEntropy (hT : 0 < T) (F : Matrix (Fin N) (Fin T) ℝ) :
    ∃! G ∈ fracSet N T, matInner G F - negEntropyReal G = negEntropyStar F :=
  ⟨rowSoftmax F, ⟨rowSoftmax_mem_fracSet hT F,
    (inner_sub_negEntropy_eq_iff hT (rowSoftmax_mem_fracSet hT F)).mpr rfl⟩,
    fun _ ⟨hG, heq⟩ ↦ (inner_sub_negEntropy_eq_iff hT hG).mp heq⟩

/-- **Fenchel conjugate of `negEntropyEReal N T` (`\eqref{eq:entropystar}`)**: for `0 < T`,
`TauCeti.fenchelConjugate (matInnerBilin N T) (negEntropyEReal N T) F = (negEntropyStar F : EReal)`.
-/
theorem fenchelConjugate_negEntropyEReal (hT : 0 < T) (F : Matrix (Fin N) (Fin T) ℝ) :
    TauCeti.fenchelConjugate (matInnerBilin N T) (negEntropyEReal N T) F =
      (negEntropyStar F : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le (matInnerBilin N T) fun G ↦ ?_) ?_
  · by_cases hG : G ∈ fracSet N T
    · rw [matInnerBilin_apply, negEntropyEReal_of_mem hG, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact inner_sub_negEntropy_le hG
    · rw [negEntropyEReal_of_notMem hG, EReal.sub_top]; exact bot_le
  · have hsm := rowSoftmax_mem_fracSet hT F
    have hsub := TauCeti.sub_le_fenchelConjugate (matInnerBilin N T) (negEntropyEReal N T)
      (rowSoftmax F) F
    rwa [matInnerBilin_apply, negEntropyEReal_of_mem hsm, ← EReal.coe_sub,
      (inner_sub_negEntropy_eq_iff hT hsm).mpr rfl] at hsub

section FDerivConjugate
open scoped Matrix.Norms.Elementwise

/-- For `0 < T`, `negEntropyStar` has Fréchet derivative `dG ↦ matInner (rowSoftmax F) dG` at `F`.
-/
theorem hasFDerivAt_negEntropyStar (hT : 0 < T) (F : Matrix (Fin N) (Fin T) ℝ) :
    HasFDerivAt negEntropyStar (matInnerCLM (rowSoftmax F)) F := by
  have hne := finset_univ_nonempty hT
  have hrow : ∀ n : Fin N,
      HasFDerivAt (fun G : Matrix (Fin N) (Fin T) ℝ ↦
          (Finset.univ : Finset (Fin T)).logSumExp (G n))
        (∑ j : Fin T, rowSoftmax F n j • projCLM n j) F := fun n ↦ by
    have hsum_exp := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (Real.hasDerivAt_exp (F n j)).comp_hasFDerivAt
        (f := fun G : Matrix (Fin N) (Fin T) ℝ ↦ G n j) F (hasFDerivAt_projCLM n j F)
    have hlog := (Real.hasDerivAt_log (Finset.sum_exp_pos hne (F n)).ne').comp_hasFDerivAt F
      hsum_exp
    have hclm_row : (∑ j : Fin T, rowSoftmax F n j • projCLM n j) =
        (∑ j : Fin T, Real.exp (F n j))⁻¹ • (∑ j : Fin T, Real.exp (F n j) • projCLM n j) := by
      ext dG
      simp only [sum_apply, smul_apply, smul_eq_mul, projCLM_apply, rowSoftmax_apply,
        Finset.softmax_apply, div_eq_inv_mul, Finset.mul_sum, mul_assoc]
    rw [show (fun G : Matrix (Fin N) (Fin T) ℝ ↦ (Finset.univ : Finset (Fin T)).logSumExp (G n)) =
      Real.log ∘ fun G ↦ ∑ j : Fin T, Real.exp (G n j) from
        funext fun G ↦ Finset.logSumExp_def Finset.univ (G n), hclm_row]
    exact hlog
  have htot := HasFDerivAt.fun_sum (u := Finset.univ) fun n _ ↦ hrow n
  have hclm : matInnerCLM (rowSoftmax F) =
      ∑ n : Fin N, ∑ j : Fin T, rowSoftmax F n j • projCLM n j := by
    ext dG
    simp [matInnerCLM_apply, matInner_apply, sum_apply, smul_apply, smul_eq_mul, projCLM_apply]
  rw [show (fun G : Matrix (Fin N) (Fin T) ℝ ↦
      ∑ n : Fin N, (Finset.univ : Finset (Fin T)).logSumExp (G n)) = negEntropyStar from
    funext fun G ↦ (negEntropyStar_apply G).symm] at htot
  rw [hclm]; exact htot

/-- Explicit `fderiv` evaluation for `negEntropyStar` when `0 < T`. -/
theorem fderiv_negEntropyStar_apply (hT : 0 < T) (F dG : Matrix (Fin N) (Fin T) ℝ) :
    fderiv ℝ negEntropyStar F dG = matInner (rowSoftmax F) dG :=
  (congrArg (fun L ↦ L dG) (hasFDerivAt_negEntropyStar hT F).fderiv).trans (matInnerCLM_apply _ _)
end FDerivConjugate

end FenchelConjugate

/-! ### 4. EMDA Updates, KL Proximal Optimality, and Boundary Zero Absorption -/

section EMDA
variable {N T : ℕ}

/-- Entrywise logarithm matrix `(matLog F)_{nj} = Real.log (F n j)`. -/
def matLog (F : Matrix (Fin N) (Fin T) ℝ) : Matrix (Fin N) (Fin T) ℝ :=
  Matrix.of fun n j ↦ Real.log (F n j)
lemma matLog_def (F : Matrix (Fin N) (Fin T) ℝ) :
    matLog F = Matrix.of fun n j ↦ Real.log (F n j) := rfl
@[simp, grind =] lemma matLog_apply (F : Matrix (Fin N) (Fin T) ℝ) (n : Fin N) (j : Fin T) :
    matLog F n j = Real.log (F n j) := rfl

/-- Dual-space EMDA step (`\eqref{eq:EDA}`): `∇ψ⋆(∇ψ(F) - t • g)`. -/
def emdaDualStep (F : Matrix (Fin N) (Fin T) ℝ) (t : ℝ) (g : Matrix (Fin N) (Fin T) ℝ) :
    Matrix (Fin N) (Fin T) ℝ := rowSoftmax (matGradPsi F - t • g)
lemma emdaDualStep_def (F : Matrix (Fin N) (Fin T) ℝ) (t : ℝ) (g : Matrix (Fin N) (Fin T) ℝ) :
    emdaDualStep F t g = rowSoftmax (matGradPsi F - t • g) := rfl

/-- Reduction of `emdaDualStep` via row-constant shift invariance of `rowSoftmax`. -/
theorem emdaDualStep_eq_rowSoftmax_matLog (F : Matrix (Fin N) (Fin T) ℝ) (t : ℝ)
    (g : Matrix (Fin N) (Fin T) ℝ) : emdaDualStep F t g = rowSoftmax (matLog F - t • g) := by
  have hshift : matGradPsi F - t • g = Matrix.of fun n j ↦ (matLog F - t • g) n j + 1 := by
    ext n j; simp [matGradPsi_apply, matLog_apply]; ring
  rw [emdaDualStep_def, hshift]
  exact rowSoftmax_add_row_const (matLog F - t • g) (fun _ ↦ 1)

/-- Explicit multiplicative-weights EMDA step (`\eqref{eq:itn}`):
`f'_{nj} = f_{nj} exp(-t g_{nj}) / ∑_{j'} f_{nj'} exp(-t g_{nj'})`. -/
def emdaExplicitStep (F : Matrix (Fin N) (Fin T) ℝ) (t : ℝ) (g : Matrix (Fin N) (Fin T) ℝ) :
    Matrix (Fin N) (Fin T) ℝ :=
  Matrix.of fun n j ↦ (F n j * Real.exp (-t * g n j)) / ∑ j', F n j' * Real.exp (-t * g n j')
lemma emdaExplicitStep_def (F : Matrix (Fin N) (Fin T) ℝ) (t : ℝ)
    (g : Matrix (Fin N) (Fin T) ℝ) :
    emdaExplicitStep F t g = Matrix.of fun n j ↦
      (F n j * Real.exp (-t * g n j)) / ∑ j', F n j' * Real.exp (-t * g n j') := rfl
@[simp, grind =] lemma emdaExplicitStep_apply (F : Matrix (Fin N) (Fin T) ℝ) (t : ℝ)
    (g : Matrix (Fin N) (Fin T) ℝ) (n : Fin N) (j : Fin T) :
    emdaExplicitStep F t g n j =
      (F n j * Real.exp (-t * g n j)) / ∑ j', F n j' * Real.exp (-t * g n j') := rfl

/-- Equivalence of the dual-space EMDA step (`\eqref{eq:EDA}`) and explicit multiplicative step
(`\eqref{eq:itn}`) for every `F ∈ fracSetInterior N T`. -/
theorem emdaDualStep_eq_emdaExplicitStep {F : Matrix (Fin N) (Fin T) ℝ}
    (hF : F ∈ fracSetInterior N T) (t : ℝ) (g : Matrix (Fin N) (Fin T) ℝ) :
    emdaDualStep F t g = emdaExplicitStep F t g := by
  rw [emdaDualStep_eq_rowSoftmax_matLog]; ext n j
  have hexp : ∀ k : Fin T, Real.exp ((matLog F - t • g) n k) = F n k * Real.exp (-t * g n k) := by
    intro k
    rw [Matrix.sub_apply, matLog_apply, Matrix.smul_apply, smul_eq_mul, sub_eq_add_neg,
      Real.exp_add, Real.exp_log (hF.1 n k), neg_mul]
  simp only [rowSoftmax_apply, Finset.softmax_apply, emdaExplicitStep_apply, hexp]

private lemma sum_mul_exp_pos_of_mem_fracSet {F : Matrix (Fin N) (Fin T) ℝ}
    (hF : F ∈ fracSet N T) (t : ℝ) (g : Matrix (Fin N) (Fin T) ℝ) (n : Fin N) :
    0 < ∑ j' : Fin T, F n j' * Real.exp (-t * g n j') := by
  have hex_pos : ∃ j₀ : Fin T, 0 < F n j₀ := by
    by_contra! hle
    have hle0 : ∑ j' : Fin T, F n j' ≤ 0 := Finset.sum_nonpos fun j' _ ↦ hle j'
    linarith [hF.2 n]
  obtain ⟨j₀, hj₀⟩ := hex_pos
  exact Finset.sum_pos' (fun j' _ ↦ mul_nonneg (hF.1 n j') (Real.exp_nonneg _))
    ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (Real.exp_pos _)⟩

/-- The explicit EMDA step preserves the relative interior `fracSetInterior N T`. -/
theorem emdaExplicitStep_mem_fracSetInterior {F : Matrix (Fin N) (Fin T) ℝ}
    (hF : F ∈ fracSetInterior N T) (t : ℝ) (g : Matrix (Fin N) (Fin T) ℝ) :
    emdaExplicitStep F t g ∈ fracSetInterior N T := by
  have hden := fun n ↦ sum_mul_exp_pos_of_mem_fracSet (fracSetInterior_subset_fracSet N T hF) t g n
  exact ⟨fun n j ↦ div_pos (mul_pos (hF.1 n j) (Real.exp_pos _)) (hden n),
    fun n ↦ by simp only [emdaExplicitStep_apply, ← Finset.sum_div]; exact div_self (hden n).ne'⟩

/-- The explicit EMDA step preserves the full feasible set `fracSet N T`. -/
theorem emdaExplicitStep_mem_fracSet {F : Matrix (Fin N) (Fin T) ℝ}
    (hF : F ∈ fracSet N T) (t : ℝ) (g : Matrix (Fin N) (Fin T) ℝ) :
    emdaExplicitStep F t g ∈ fracSet N T := by
  have hden := fun n ↦ sum_mul_exp_pos_of_mem_fracSet hF t g n
  exact ⟨fun n j ↦ div_nonneg (mul_nonneg (hF.1 n j) (Real.exp_nonneg _)) (hden n).le,
    fun n ↦ by simp only [emdaExplicitStep_apply, ← Finset.sum_div]; exact div_self (hden n).ne'⟩

/-- **Boundary-face zero absorption**: any zero entry `F n j = 0` remains zero after an
explicit EMDA update for all `t` and `g`. -/
theorem emdaExplicitStep_eq_zero_of_eq_zero {F : Matrix (Fin N) (Fin T) ℝ} {n : Fin N} {j : Fin T}
    (h0 : F n j = 0) (t : ℝ) (g : Matrix (Fin N) (Fin T) ℝ) :
    emdaExplicitStep F t g n j = 0 := by simp [emdaExplicitStep_apply, h0]

/-- Strictly positive entries of any `F ∈ fracSet N T` remain strictly positive under
`emdaExplicitStep`. -/
theorem emdaExplicitStep_pos_of_pos {F : Matrix (Fin N) (Fin T) ℝ} (hF : F ∈ fracSet N T)
    {n : Fin N} {j : Fin T} (hpos : 0 < F n j) (t : ℝ) (g : Matrix (Fin N) (Fin T) ℝ) :
    0 < emdaExplicitStep F t g n j :=
  div_pos (mul_pos hpos (Real.exp_pos _)) (sum_mul_exp_pos_of_mem_fracSet hF t g n)

/-- Row-summed Kullback–Leibler divergence `∑ n, ∑ j, G n j * Real.log (G n j / F n j)` with the
convention `0 * Real.log 0 = 0`. -/
def rowKLDivergence (G F : Matrix (Fin N) (Fin T) ℝ) : ℝ :=
  ∑ n, ∑ j, G n j * Real.log (G n j / F n j)
lemma rowKLDivergence_def (G F : Matrix (Fin N) (Fin T) ℝ) :
    rowKLDivergence G F = ∑ n, ∑ j, G n j * Real.log (G n j / F n j) := rfl
@[simp, grind =] lemma rowKLDivergence_apply (G F : Matrix (Fin N) (Fin T) ℝ) :
    rowKLDivergence G F = ∑ n, ∑ j, G n j * Real.log (G n j / F n j) := rfl

/-- Bregman decomposition `D_ψ(G, F) = negEntropyReal G - matInner G (matLog F)` when
`F ∈ fracSetInterior N T`. -/
theorem rowKLDivergence_eq_negEntropyReal_sub (G : Matrix (Fin N) (Fin T) ℝ)
    {F : Matrix (Fin N) (Fin T) ℝ} (hF : F ∈ fracSetInterior N T) :
    rowKLDivergence G F = negEntropyReal G - matInner G (matLog F) := by
  rw [rowKLDivergence_apply, negEntropyReal_apply, matInner_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hg0 : G n j = 0
  · simp [hg0]
  · rw [matLog_apply, Real.log_div hg0 (hF.1 n j).ne', mul_sub]

private lemma rowKLDivergence_eq_sum_klFun {G F : Matrix (Fin N) (Fin T) ℝ} (hG : G ∈ fracSet N T)
    (hF : F ∈ fracSetInterior N T) :
    rowKLDivergence G F =
      ∑ n : Fin N, ∑ j : Fin T, F n j * InformationTheory.klFun (G n j / F n j) := by
  rw [rowKLDivergence_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hsum : ∑ j : Fin T, F n j - ∑ j : Fin T, G n j = 0 := by rw [hF.2 n, hG.2 n, sub_self]
  have hterm : ∀ j : Fin T, F n j * InformationTheory.klFun (G n j / F n j) =
      G n j * Real.log (G n j / F n j) + F n j - G n j := fun j ↦ by
    rw [InformationTheory.klFun_apply]
    have hm : F n j * (G n j / F n j) = G n j := mul_div_cancel₀ _ (hF.1 n j).ne'
    calc F n j * (G n j / F n j * Real.log (G n j / F n j) + 1 - G n j / F n j)
        = F n j * (G n j / F n j) * Real.log (G n j / F n j) +
            F n j - F n j * (G n j / F n j) := by ring
      _ = G n j * Real.log (G n j / F n j) + F n j - G n j := by rw [hm]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]; linarith

/-- Nonnegativity of `rowKLDivergence G F` for `G ∈ fracSet N T` and `F ∈ fracSetInterior N T`. -/
theorem rowKLDivergence_nonneg {G F : Matrix (Fin N) (Fin T) ℝ} (hG : G ∈ fracSet N T)
    (hF : F ∈ fracSetInterior N T) : 0 ≤ rowKLDivergence G F := by
  rw [rowKLDivergence_eq_sum_klFun hG hF]
  exact Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hF.1 n j).le (InformationTheory.klFun_nonneg (div_nonneg (hG.1 n j) (hF.1 n j).le))

/-- Zero characterization `rowKLDivergence G F = 0 ↔ G = F` for `G ∈ fracSet N T` and
`F ∈ fracSetInterior N T`. -/
theorem rowKLDivergence_eq_zero_iff {G F : Matrix (Fin N) (Fin T) ℝ} (hG : G ∈ fracSet N T)
    (hF : F ∈ fracSetInterior N T) : rowKLDivergence G F = 0 ↔ G = F := by
  rw [rowKLDivergence_eq_sum_klFun hG hF,
    Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hF.1 n j).le
        (InformationTheory.klFun_nonneg (div_nonneg (hG.1 n j) (hF.1 n j).le))]
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hF.1 _ j).le
      (InformationTheory.klFun_nonneg (div_nonneg (hG.1 _ j) (hF.1 _ j).le)),
    Finset.mem_univ, true_implies]
  refine ⟨fun h ↦ Matrix.ext fun n j ↦ ?_, fun h n j ↦ by
    rw [h]; simp [(hF.1 n j).ne', InformationTheory.klFun_one]⟩
  have hnj := h n j
  rwa [mul_eq_zero, or_iff_right (hF.1 n j).ne',
    InformationTheory.klFun_eq_zero_iff (div_nonneg (hG.1 n j) (hF.1 n j).le),
    div_eq_one_iff_eq (hF.1 n j).ne'] at hnj

private lemma klProximal_obj_eq_neg_dual {F G : Matrix (Fin N) (Fin T) ℝ}
    (hF : F ∈ fracSetInterior N T) (t : ℝ) (g : Matrix (Fin N) (Fin T) ℝ) :
    t * matInner g G + rowKLDivergence G F =
      -(matInner G (matLog F - t • g) - negEntropyReal G) := by
  rw [rowKLDivergence_eq_negEntropyReal_sub G hF, matInner_sub_right, matInner_smul_right,
    matInner_comm G g]; ring

private lemma pos_T_of_pos_N {F : Matrix (Fin N) (Fin T) ℝ} (hN : 0 < N)
    (hF : F ∈ fracSetInterior N T) : 0 < T := by
  by_contra! hT0
  have hT_eq : T = 0 := Nat.eq_zero_of_le_zero hT0
  subst hT_eq
  have h01 := hF.2 ⟨0, hN⟩
  simp at h01

/-- **KL proximal optimality of `emdaExplicitStep`**: for `F ∈ fracSetInterior N T`,
`emdaExplicitStep F t g` minimizes `G ↦ t * matInner g G + rowKLDivergence G F` over `fracSet N T`.
-/
theorem emdaExplicitStep_isLeast_klProximal {F : Matrix (Fin N) (Fin T) ℝ}
    (hF : F ∈ fracSetInterior N T) (t : ℝ) (g : Matrix (Fin N) (Fin T) ℝ) :
    IsLeast ((fun G ↦ t * matInner g G + rowKLDivergence G F) '' fracSet N T)
      (t * matInner g (emdaExplicitStep F t g) + rowKLDivergence (emdaExplicitStep F t g) F) := by
  have hmem := fracSetInterior_subset_fracSet N T (emdaExplicitStep_mem_fracSetInterior hF t g)
  refine ⟨⟨emdaExplicitStep F t g, hmem, rfl⟩, ?_⟩
  rintro _ ⟨G, hG, rfl⟩; dsimp only
  rw [klProximal_obj_eq_neg_dual hF t g, klProximal_obj_eq_neg_dual hF t g, neg_le_neg_iff]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [show G = emdaExplicitStep F t g from by ext n; exact Fin.elim0 n]
  · have hT := pos_T_of_pos_N hN hF
    have hsm := (emdaDualStep_eq_emdaExplicitStep hF t g).symm.trans
      (emdaDualStep_eq_rowSoftmax_matLog F t g)
    rw [(inner_sub_negEntropy_eq_iff hT hmem).mpr hsm]
    exact inner_sub_negEntropy_le hG

/-- **Uniqueness of the KL proximal minimizer**: for `F ∈ fracSetInterior N T` and
`G ∈ fracSet N T`, `G` achieves the optimal KL proximal value if and only if
`G = emdaExplicitStep F t g`. -/
theorem emdaExplicitStep_klProximal_eq_iff {F G : Matrix (Fin N) (Fin T) ℝ}
    (hF : F ∈ fracSetInterior N T) (hG : G ∈ fracSet N T) (t : ℝ)
    (g : Matrix (Fin N) (Fin T) ℝ) :
    t * matInner g G + rowKLDivergence G F =
        t * matInner g (emdaExplicitStep F t g) + rowKLDivergence (emdaExplicitStep F t g) F ↔
      G = emdaExplicitStep F t g := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨fun _ ↦ by ext n; exact Fin.elim0 n, fun h ↦ by rw [h]⟩
  · have hT := pos_T_of_pos_N hN hF
    have hsm := (emdaDualStep_eq_emdaExplicitStep hF t g).symm.trans
      (emdaDualStep_eq_rowSoftmax_matLog F t g)
    have hmem := fracSetInterior_subset_fracSet N T (emdaExplicitStep_mem_fracSetInterior hF t g)
    rw [klProximal_obj_eq_neg_dual hF t g, klProximal_obj_eq_neg_dual hF t g, neg_inj,
      (inner_sub_negEntropy_eq_iff hT hmem).mpr hsm, inner_sub_negEntropy_eq_iff hT hG, hsm]

/-- Unique minimizer statement on `fracSet N T` for the KL proximal subproblem. -/
theorem emdaExplicitStep_unique_klProximal_minimizer {F : Matrix (Fin N) (Fin T) ℝ}
    (hF : F ∈ fracSetInterior N T) (t : ℝ) (g : Matrix (Fin N) (Fin T) ℝ) :
    ∃! G ∈ fracSet N T,
      IsMinOn (fun H ↦ t * matInner g H + rowKLDivergence H F) (fracSet N T) G := by
  have hleast := emdaExplicitStep_isLeast_klProximal hF t g
  have hmem := fracSetInterior_subset_fracSet N T (emdaExplicitStep_mem_fracSetInterior hF t g)
  refine ⟨emdaExplicitStep F t g, ⟨hmem, fun H hH ↦ hleast.2 ⟨H, hH, rfl⟩⟩, fun G ⟨hG, hmin⟩ ↦ ?_⟩
  exact (emdaExplicitStep_klProximal_eq_iff hF hG t g).mp
    (le_antisymm (hmin hmem) (hleast.2 ⟨G, hG, rfl⟩))

end EMDA

/-! ### 5. Concrete Instantiation on the 2D Half-Disk Partition Witness -/

section HalfDiskWitness

/-- Entropy range bounds on the concrete 2D half-disk volume-fraction matrix
`volumeFractionMat halfDiskPart halfDiskSubpart ∈ fracSetInterior 2 3`. -/
theorem negEntropyReal_halfDisk_bounds :
    -(2 * Real.log 3) ≤ negEntropyReal (volumeFractionMat halfDiskPart halfDiskSubpart) ∧
      negEntropyReal (volumeFractionMat halfDiskPart halfDiskSubpart) ≤ 0 := by
  simpa using negEntropyReal_bounds (N := 2) (T := 3) (by decide)
    volumeFractionMat_halfDisk_mem_fracSet

open scoped Matrix.Norms.Elementwise in
/-- Fréchet derivative of `negEntropyReal` at `volumeFractionMat halfDiskPart halfDiskSubpart`. -/
theorem hasFDerivAt_negEntropyReal_halfDisk :
    HasFDerivAt negEntropyReal
      (matInnerCLM (matGradPsi (volumeFractionMat halfDiskPart halfDiskSubpart)))
      (volumeFractionMat halfDiskPart halfDiskSubpart) :=
  hasFDerivAt_negEntropyReal volumeFractionMat_halfDisk_mem_fracSetInterior

/-- Strong convexity gradient bound at `volumeFractionMat halfDiskPart halfDiskSubpart` against
any interior matrix `G ∈ fracSetInterior 2 3`. -/
theorem negEntropy_strongConv_grad_halfDisk {G : Matrix (Fin 2) (Fin 3) ℝ}
    (hG : G ∈ fracSetInterior 2 3) :
    (2 : ℝ)⁻¹ * (matL1Norm (volumeFractionMat halfDiskPart halfDiskSubpart - G)) ^ 2 ≤
      matInner (matGradPsi (volumeFractionMat halfDiskPart halfDiskSubpart) - matGradPsi G)
        (volumeFractionMat halfDiskPart halfDiskSubpart - G) := by
  simpa using negEntropy_inv_N_mul_sq_le_inner_grad (N := 2) (T := 3) (by decide)
    volumeFractionMat_halfDisk_mem_fracSetInterior hG

/-- Concrete EMDA duality, interior preservation, and unique KL proximal optimality starting from
`volumeFractionMat halfDiskPart halfDiskSubpart`. -/
theorem emda_halfDisk_klProximal (t : ℝ) (g : Matrix (Fin 2) (Fin 3) ℝ) :
    emdaDualStep (volumeFractionMat halfDiskPart halfDiskSubpart) t g =
        emdaExplicitStep (volumeFractionMat halfDiskPart halfDiskSubpart) t g ∧
      emdaExplicitStep (volumeFractionMat halfDiskPart halfDiskSubpart) t g ∈
        fracSetInterior 2 3 ∧
      IsLeast
        ((fun G ↦ t * matInner g G +
            rowKLDivergence G (volumeFractionMat halfDiskPart halfDiskSubpart)) '' fracSet 2 3)
        (t * matInner g (emdaExplicitStep (volumeFractionMat halfDiskPart halfDiskSubpart) t g) +
          rowKLDivergence (emdaExplicitStep (volumeFractionMat halfDiskPart halfDiskSubpart) t g)
            (volumeFractionMat halfDiskPart halfDiskSubpart)) :=
  ⟨emdaDualStep_eq_emdaExplicitStep volumeFractionMat_halfDisk_mem_fracSetInterior t g,
    emdaExplicitStep_mem_fracSetInterior volumeFractionMat_halfDisk_mem_fracSetInterior t g,
    emdaExplicitStep_isLeast_klProximal volumeFractionMat_halfDisk_mem_fracSetInterior t g⟩

end HalfDiskWitness

end Papers.arxiv_2507_16678
end
