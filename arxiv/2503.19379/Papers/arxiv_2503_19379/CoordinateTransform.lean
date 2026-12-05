module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenhao Jin, Yinhua Xia, Yan Xu, "Kernel
   compensation method for Maxwell eigenproblem with mimetic finite difference discretization",
   arXiv:2503.19379, https://arxiv.org/abs/2503.19379v1, DOI: https://doi.org/10.1002/num.23171.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19379.ModelProblem
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Coordinate Transformation and Isotropic Plane-Wave Eigenvalues

This module formalizes Section 2.3 and Section 6.1 of Chenhao Jin,
Yinhua Xia, and Yan Xu (`arXiv:2503.19379v1`):

* Lattice coordinate transformation $x = A y$, chain rule `\eqref{coordinate_change}`, equivalence
  between `\eqref{curlcurl}` and `\eqref{curlcurl_y}`, and an explicit counterexample documenting
  the $[0, l]^3$ vs. $[0, 1]^3$ domain typo in `\eqref{curlcurl_y}`.
* Exact isotropic plane-wave eigenvalues `\eqref{exact_eig}` for $\varepsilon \equiv 1$,
  two-dimensionality of the divergence-free polarization space, and the Section 6.1 benchmark
  spectrum for $l = 2\pi$ and $\alpha = (1/2, 0, 0)$ (Tables 2–5).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2503_19379

open MeasureTheory
open scoped InnerProductSpace Matrix

section CalculusHelpers

private lemma partialDerivComplex_mul {f g : Euclid3 → ℂ} {x : Euclid3} (j : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDerivComplex j (fun y ↦ f y * g y) x =
      partialDerivComplex j f x * g x + f x * partialDerivComplex j g x := by
  simp only [partialDerivComplex_apply]
  change fderiv ℝ (f * g) x (EuclideanSpace.single j 1) = _
  rw [fderiv_mul hf hg, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]; ring

private lemma partialDerivComplex_comp_proj_eq {f : ℝ → ℂ} {f' : ℂ} (i : Fin 3) (y : Euclid3)
    (hf : HasDerivAt f f' (y i)) :
    partialDerivComplex i (fun z ↦ f (z i)) y = f' := by
  have hc := hf.hasFDerivAt.comp y (EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ).hasFDerivAt
  rw [partialDerivComplex_apply]
  change (fderiv ℝ (f ∘ (EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ)) y)
    (EuclideanSpace.single i 1) = _
  rw [hc.fderiv, ContinuousLinearMap.comp_apply]; simp

private lemma partialDerivComplex_comp_proj_ne {f : ℝ → ℂ} {i j : Fin 3} (hij : i ≠ j)
    (y : Euclid3) (hf : DifferentiableAt ℝ f (y j)) :
    partialDerivComplex i (fun z ↦ f (z j)) y = 0 := by
  have hc := hf.hasFDerivAt.comp y (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).hasFDerivAt
  rw [partialDerivComplex_apply]
  change (fderiv ℝ (f ∘ (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ)) y)
    (EuclideanSpace.single i 1) = _
  rw [hc.fderiv, ContinuousLinearMap.comp_apply]; simp [hij.symm]

private lemma differentiableAt_proj_of_vec {u : Euclid3 → Vec3C} {x : Euclid3}
    (hu : DifferentiableAt ℝ u x) (j : Fin 3) : DifferentiableAt ℝ (fun y ↦ u y j) x :=
  ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.comp x hu

private lemma contDiff_inv_ofReal_complex {n : ℕ} {ε : Euclid3 → ℝ}
    (hε : ContDiff ℝ n ε) (hε_pos : ∀ x, 0 < ε x) :
    ContDiff ℝ n (fun y ↦ (ε y : ℂ)⁻¹) :=
  (Complex.ofRealCLM.contDiff.comp hε).inv fun x ↦ Complex.ofReal_ne_zero.mpr (hε_pos x).ne'

end CalculusHelpers

section CoordinateChange

/-- Columns of a $3 \times 3$ lattice matrix as vectors in $\mathbb{R}^3$. -/
noncomputable def latticeCols (A : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3) : Euclid3 :=
  WithLp.toLp 2 fun i ↦ A i n

/-- Definitional equality for `latticeCols`. -/
lemma latticeCols_def (A : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3) :
    latticeCols A n = WithLp.toLp 2 fun i ↦ A i n := by unfold latticeCols; rfl

/-- Coordinate evaluation for `latticeCols`. -/
@[simp, grind =] lemma latticeCols_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (n i : Fin 3) :
    latticeCols A n i = A i n := by unfold latticeCols; rfl

/-- Action of a $3 \times 3$ real matrix on $\mathbb{R}^3$. -/
noncomputable def matrixMulEuclid3 (A : Matrix (Fin 3) (Fin 3) ℝ) (y : Euclid3) : Euclid3 :=
  WithLp.toLp 2 (A *ᵥ y.ofLp)

/-- Definitional equality for `matrixMulEuclid3`. -/
lemma matrixMulEuclid3_def (A : Matrix (Fin 3) (Fin 3) ℝ) (y : Euclid3) :
    matrixMulEuclid3 A y = WithLp.toLp 2 (A *ᵥ y.ofLp) := by unfold matrixMulEuclid3; rfl

/-- Coordinate evaluation for `matrixMulEuclid3`. -/
@[simp, grind =] lemma matrixMulEuclid3_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (y : Euclid3)
    (i : Fin 3) : matrixMulEuclid3 A y i = ∑ j : Fin 3, A i j * y j := by
  unfold matrixMulEuclid3; rfl

/-- Scaled cube domain $[0, l]^3 \subseteq \mathbb{R}^3$. -/
def cubeCell (l : ℝ) : Set Euclid3 := {y : Euclid3 | ∀ n : Fin 3, y n ∈ Set.Icc (0 : ℝ) l}

/-- Definitional equality for `cubeCell`. -/
lemma cubeCell_def (l : ℝ) :
    cubeCell l = {y : Euclid3 | ∀ n : Fin 3, y n ∈ Set.Icc (0 : ℝ) l} := by unfold cubeCell; rfl

/-- Membership characterization for `cubeCell`. -/
@[simp, grind =] lemma mem_cubeCell {l : ℝ} {y : Euclid3} :
    y ∈ cubeCell l ↔ ∀ n : Fin 3, y n ∈ Set.Icc (0 : ℝ) l := by unfold cubeCell; rfl

/-- Reference unit cube $[0, 1]^3 \subseteq \mathbb{R}^3$. -/
def unitCube : Set Euclid3 := cubeCell 1

/-- Definitional equality for `unitCube`. -/
lemma unitCube_def : unitCube = cubeCell 1 := by unfold unitCube; rfl

/-- Membership characterization for `unitCube`. -/
@[simp, grind =] lemma mem_unitCube {y : Euclid3} :
    y ∈ unitCube ↔ ∀ n : Fin 3, y n ∈ Set.Icc (0 : ℝ) 1 := by unfold unitCube; simp

private noncomputable def matrixMulCLM (A : Matrix (Fin 3) (Fin 3) ℝ) : Euclid3 →L[ℝ] Euclid3 :=
  LinearMap.toContinuousLinearMap
    { toFun := matrixMulEuclid3 A
      map_add' := fun x y ↦ by ext i; simp [Finset.sum_add_distrib, mul_add]
      map_smul' := fun c x ↦ by ext i; simp [Finset.mul_sum, mul_left_comm] }

private lemma matrixMulCLM_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (y : Euclid3) :
    matrixMulCLM A y = matrixMulEuclid3 A y := rfl

lemma matrixMulEuclid3_single (A : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3) :
    matrixMulEuclid3 A (EuclideanSpace.single n 1) = latticeCols A n := by
  ext i; simp [EuclideanSpace.single]

lemma matrixMulEuclid3_add (A : Matrix (Fin 3) (Fin 3) ℝ) (y z : Euclid3) :
    matrixMulEuclid3 A (y + z) = matrixMulEuclid3 A y + matrixMulEuclid3 A z :=
  (matrixMulCLM A).map_add y z

lemma matrixMulEuclid3_mul_inv {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A) (x : Euclid3) :
    matrixMulEuclid3 A (matrixMulEuclid3 A⁻¹ x) = x := by
  rw [matrixMulEuclid3_def, matrixMulEuclid3_def]; ext i
  change (A *ᵥ (A⁻¹ *ᵥ x.ofLp)) i = x.ofLp i
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.one_mulVec]

lemma matrixMulEuclid3_inv_mul {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A) (y : Euclid3) :
    matrixMulEuclid3 A⁻¹ (matrixMulEuclid3 A y) = y := by
  rw [matrixMulEuclid3_def, matrixMulEuclid3_def]; ext i
  change (A⁻¹ *ᵥ (A *ᵥ y.ofLp)) i = y.ofLp i
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.one_mulVec]

/-- For an invertible matrix `A`, `matrixMulEuclid3 A` maps `[0, 1]^3` onto the primitive cell. -/
theorem mem_primitiveCell_iff_inv_mem_unitCube {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A)
    {x : Euclid3} :
    x ∈ primitiveCell (latticeCols A) ↔ matrixMulEuclid3 A⁻¹ x ∈ unitCube := by
  refine ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩
  · rw [mem_primitiveCell] at hx
    rcases hx with ⟨c, hc, rfl⟩
    rw [show ∑ n : Fin 3, c n • latticeCols A n = matrixMulEuclid3 A (WithLp.toLp 2 c) by
      ext i; simp [Finset.sum_apply, mul_comm], matrixMulEuclid3_inv_mul hA]
    simpa [mem_unitCube] using hc
  · rw [mem_primitiveCell]
    refine ⟨fun n ↦ matrixMulEuclid3 A⁻¹ x n, hy, ?_⟩
    rw [show ∑ n : Fin 3, matrixMulEuclid3 A⁻¹ x n • latticeCols A n =
      matrixMulEuclid3 A (matrixMulEuclid3 A⁻¹ x) by ext i; simp [Finset.sum_apply, mul_comm],
      matrixMulEuclid3_mul_inv hA]

/-- For any lattice matrix `A`, `y ∈ [0, 1]^3` implies `A y` lies in the primitive cell. -/
theorem matrixMulEuclid3_mem_primitiveCell {A : Matrix (Fin 3) (Fin 3) ℝ} {y : Euclid3}
    (hy : y ∈ unitCube) :
    matrixMulEuclid3 A y ∈ primitiveCell (latticeCols A) := by
  rw [mem_primitiveCell]
  refine ⟨fun n ↦ y n, hy, ?_⟩; ext i; simp [Finset.sum_apply, mul_comm]

/-- Transformed partial derivative operator `(∇_B)_i f = ∑_j B_{ji} ∂_j f`. -/
noncomputable def transformedPartialDeriv (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3)
    (f : Euclid3 → ℂ) (y : Euclid3) : ℂ :=
  ∑ j : Fin 3, (Bmat j i : ℂ) * partialDerivComplex j f y

/-- Function-level definitional equality for `transformedPartialDeriv`. -/
lemma transformedPartialDeriv_def (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3)
    (f : Euclid3 → ℂ) :
    transformedPartialDeriv Bmat i f =
      fun y ↦ ∑ j : Fin 3, (Bmat j i : ℂ) * partialDerivComplex j f y := by
  ext1 y; unfold transformedPartialDeriv; rfl

/-- Pointwise evaluation for `transformedPartialDeriv`. -/
@[simp, grind =] lemma transformedPartialDeriv_apply (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3)
    (f : Euclid3 → ℂ) (y : Euclid3) :
    transformedPartialDeriv Bmat i f y =
      ∑ j : Fin 3, (Bmat j i : ℂ) * partialDerivComplex j f y := by
  unfold transformedPartialDeriv; rfl

/-- Transformed gradient operator $\nabla_B \varphi$. -/
noncomputable def transformedGrad (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (φ : Euclid3 → ℂ)
    (y : Euclid3) : Vec3C :=
  WithLp.toLp 2 fun i ↦ transformedPartialDeriv Bmat i φ y

/-- Definitional equality for `transformedGrad`. -/
lemma transformedGrad_def (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (φ : Euclid3 → ℂ) (y : Euclid3) :
    transformedGrad Bmat φ y = WithLp.toLp 2 fun i ↦ transformedPartialDeriv Bmat i φ y := by
  unfold transformedGrad; rfl

/-- Coordinate evaluation for `transformedGrad`. -/
@[simp, grind =] lemma transformedGrad_apply (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (φ : Euclid3 → ℂ)
    (y : Euclid3) (i : Fin 3) :
    transformedGrad Bmat φ y i = transformedPartialDeriv Bmat i φ y := by
  unfold transformedGrad; rfl

/-- Transformed curl operator $\nabla_B \times u$. -/
noncomputable def transformedCurl (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (u : Euclid3 → Vec3C)
    (y : Euclid3) : Vec3C :=
  WithLp.toLp 2 ![
    transformedPartialDeriv Bmat 1 (fun z ↦ u z 2) y -
      transformedPartialDeriv Bmat 2 (fun z ↦ u z 1) y,
    transformedPartialDeriv Bmat 2 (fun z ↦ u z 0) y -
      transformedPartialDeriv Bmat 0 (fun z ↦ u z 2) y,
    transformedPartialDeriv Bmat 0 (fun z ↦ u z 1) y -
      transformedPartialDeriv Bmat 1 (fun z ↦ u z 0) y]

/-- Definitional equality for `transformedCurl`. -/
lemma transformedCurl_def (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (u : Euclid3 → Vec3C) (y : Euclid3) :
    transformedCurl Bmat u y = WithLp.toLp 2 ![
      transformedPartialDeriv Bmat 1 (fun z ↦ u z 2) y -
        transformedPartialDeriv Bmat 2 (fun z ↦ u z 1) y,
      transformedPartialDeriv Bmat 2 (fun z ↦ u z 0) y -
        transformedPartialDeriv Bmat 0 (fun z ↦ u z 2) y,
      transformedPartialDeriv Bmat 0 (fun z ↦ u z 1) y -
        transformedPartialDeriv Bmat 1 (fun z ↦ u z 0) y] := by unfold transformedCurl; rfl

/-- Zeroth coordinate evaluation for `transformedCurl`. -/
@[simp, grind =] lemma transformedCurl_apply_zero (Bmat : Matrix (Fin 3) (Fin 3) ℝ)
    (u : Euclid3 → Vec3C) (y : Euclid3) :
    transformedCurl Bmat u y 0 = transformedPartialDeriv Bmat 1 (fun z ↦ u z 2) y -
      transformedPartialDeriv Bmat 2 (fun z ↦ u z 1) y := by unfold transformedCurl; rfl

/-- First coordinate evaluation for `transformedCurl`. -/
@[simp, grind =] lemma transformedCurl_apply_one (Bmat : Matrix (Fin 3) (Fin 3) ℝ)
    (u : Euclid3 → Vec3C) (y : Euclid3) :
    transformedCurl Bmat u y 1 = transformedPartialDeriv Bmat 2 (fun z ↦ u z 0) y -
      transformedPartialDeriv Bmat 0 (fun z ↦ u z 2) y := by unfold transformedCurl; rfl

/-- Second coordinate evaluation for `transformedCurl`. -/
@[simp, grind =] lemma transformedCurl_apply_two (Bmat : Matrix (Fin 3) (Fin 3) ℝ)
    (u : Euclid3 → Vec3C) (y : Euclid3) :
    transformedCurl Bmat u y 2 = transformedPartialDeriv Bmat 0 (fun z ↦ u z 1) y -
      transformedPartialDeriv Bmat 1 (fun z ↦ u z 0) y := by unfold transformedCurl; rfl

/-- Transformed divergence operator $\nabla_B \cdot u$. -/
noncomputable def transformedDiv (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (u : Euclid3 → Vec3C)
    (y : Euclid3) : ℂ :=
  ∑ i : Fin 3, transformedPartialDeriv Bmat i (fun z ↦ u z i) y

/-- Function-level definitional equality for `transformedDiv`. -/
lemma transformedDiv_def (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (u : Euclid3 → Vec3C) :
    transformedDiv Bmat u =
      fun y ↦ ∑ i : Fin 3, transformedPartialDeriv Bmat i (fun z ↦ u z i) y := by
  ext1 y; unfold transformedDiv; rfl

/-- Pointwise evaluation for `transformedDiv`. -/
@[simp, grind =] lemma transformedDiv_apply (Bmat : Matrix (Fin 3) (Fin 3) ℝ)
    (u : Euclid3 → Vec3C) (y : Euclid3) :
    transformedDiv Bmat u y =
      ∑ i : Fin 3, transformedPartialDeriv Bmat i (fun z ↦ u z i) y := by
  unfold transformedDiv; rfl

/-- Transformed shifted curl operator $\nabla_{B,\alpha} \times u$. -/
noncomputable def transformedShiftedCurl (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (α : Euclid3)
    (u : Euclid3 → Vec3C) (y : Euclid3) : Vec3C :=
  transformedCurl Bmat u y + Complex.I • crossVec3C (realToVec3C α) (u y)

/-- Function-level definitional equality for `transformedShiftedCurl`. -/
lemma transformedShiftedCurl_def (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (α : Euclid3)
    (u : Euclid3 → Vec3C) :
    transformedShiftedCurl Bmat α u =
      fun y ↦ transformedCurl Bmat u y + Complex.I • crossVec3C (realToVec3C α) (u y) := by
  ext1 y; unfold transformedShiftedCurl; rfl

/-- Pointwise evaluation for `transformedShiftedCurl`. -/
@[simp, grind =] lemma transformedShiftedCurl_apply (Bmat : Matrix (Fin 3) (Fin 3) ℝ)
    (α : Euclid3) (u : Euclid3 → Vec3C) (y : Euclid3) :
    transformedShiftedCurl Bmat α u y =
      transformedCurl Bmat u y + Complex.I • crossVec3C (realToVec3C α) (u y) := by
  unfold transformedShiftedCurl; rfl

/-- Transformed shifted divergence operator $\nabla_{B,\alpha} \cdot u$. -/
noncomputable def transformedShiftedDiv (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (α : Euclid3)
    (u : Euclid3 → Vec3C) (y : Euclid3) : ℂ :=
  transformedDiv Bmat u y + Complex.I * ∑ j : Fin 3, (α j : ℂ) * u y j

/-- Function-level definitional equality for `transformedShiftedDiv`. -/
lemma transformedShiftedDiv_def (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (α : Euclid3)
    (u : Euclid3 → Vec3C) :
    transformedShiftedDiv Bmat α u =
      fun y ↦ transformedDiv Bmat u y + Complex.I * ∑ j : Fin 3, (α j : ℂ) * u y j := by
  ext1 y; unfold transformedShiftedDiv; rfl

/-- Pointwise evaluation for `transformedShiftedDiv`. -/
@[simp, grind =] lemma transformedShiftedDiv_apply (Bmat : Matrix (Fin 3) (Fin 3) ℝ)
    (α : Euclid3) (u : Euclid3 → Vec3C) (y : Euclid3) :
    transformedShiftedDiv Bmat α u y =
      transformedDiv Bmat u y + Complex.I * ∑ j : Fin 3, (α j : ℂ) * u y j := by
  unfold transformedShiftedDiv; rfl

private lemma partialDerivComplex_comp_matrixMul (A : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3)
    {f : Euclid3 → ℂ} {y : Euclid3} (hf : DifferentiableAt ℝ f (matrixMulEuclid3 A y)) :
    partialDerivComplex j (f ∘ matrixMulEuclid3 A) y =
      ∑ k : Fin 3, (A k j : ℂ) * partialDerivComplex k f (matrixMulEuclid3 A y) := by
  have hcomp : HasFDerivAt (f ∘ matrixMulEuclid3 A)
      ((fderiv ℝ f (matrixMulEuclid3 A y)).comp (matrixMulCLM A)) y :=
    hf.hasFDerivAt.comp y (matrixMulCLM A).hasFDerivAt
  rw [partialDerivComplex_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    matrixMulCLM_apply, matrixMulEuclid3_single]
  have hbasis : latticeCols A j = ∑ k : Fin 3, A k j • EuclideanSpace.single k (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  rw [hbasis, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [ContinuousLinearMap.map_smul, Complex.real_smul, partialDerivComplex_apply]

/-- Chain rule for transformed partial derivatives under $x = A y$ with $B = A^{-1}$. -/
theorem transformedPartialDeriv_comp {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A)
    (i : Fin 3) {f : Euclid3 → ℂ} {y : Euclid3}
    (hf : DifferentiableAt ℝ f (matrixMulEuclid3 A y)) :
    transformedPartialDeriv A⁻¹ i (f ∘ matrixMulEuclid3 A) y =
      partialDerivComplex i f (matrixMulEuclid3 A y) := by
  classical
  simp only [transformedPartialDeriv_apply]
  have hsum :
      ∑ j : Fin 3, (A⁻¹ j i : ℂ) * partialDerivComplex j (f ∘ matrixMulEuclid3 A) y =
        ∑ j : Fin 3, ∑ k : Fin 3,
          (A⁻¹ j i : ℂ) * ((A k j : ℂ) * partialDerivComplex k f (matrixMulEuclid3 A y)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [partialDerivComplex_comp_matrixMul A j hf, Finset.mul_sum]
  rw [hsum, Finset.sum_comm]
  have hinner (k : Fin 3) :
      ∑ j : Fin 3,
        (A⁻¹ j i : ℂ) * ((A k j : ℂ) * partialDerivComplex k f (matrixMulEuclid3 A y)) =
          (((A * A⁻¹) k i : ℝ) : ℂ) * partialDerivComplex k f (matrixMulEuclid3 A y) := by
    simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hinner, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.one_apply]
  fin_cases i <;> simp [Fin.sum_univ_three]

/-- Chain rule for `transformedGrad`. -/
theorem transformedGrad_comp {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A) {φ : Euclid3 → ℂ}
    {y : Euclid3} (hφ : DifferentiableAt ℝ φ (matrixMulEuclid3 A y)) :
    transformedGrad A⁻¹ (φ ∘ matrixMulEuclid3 A) y =
      classicalGradScalar3C φ (matrixMulEuclid3 A y) := by
  ext i; exact transformedPartialDeriv_comp hA i hφ

/-- Chain rule for `transformedCurl`. -/
theorem transformedCurl_comp {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A) {u : Euclid3 → Vec3C}
    {y : Euclid3} (hu : DifferentiableAt ℝ u (matrixMulEuclid3 A y)) :
    transformedCurl A⁻¹ (u ∘ matrixMulEuclid3 A) y =
      classicalCurlVec3C u (matrixMulEuclid3 A y) := by
  have hp := differentiableAt_proj_of_vec hu
  ext i; fin_cases i
  · exact congrArg₂ (· - ·) (transformedPartialDeriv_comp hA 1 (hp 2))
      (transformedPartialDeriv_comp hA 2 (hp 1))
  · exact congrArg₂ (· - ·) (transformedPartialDeriv_comp hA 2 (hp 0))
      (transformedPartialDeriv_comp hA 0 (hp 2))
  · exact congrArg₂ (· - ·) (transformedPartialDeriv_comp hA 0 (hp 1))
      (transformedPartialDeriv_comp hA 1 (hp 0))

/-- Chain rule for `transformedDiv`. -/
theorem transformedDiv_comp {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A) {u : Euclid3 → Vec3C}
    {y : Euclid3} (hu : DifferentiableAt ℝ u (matrixMulEuclid3 A y)) :
    transformedDiv A⁻¹ (u ∘ matrixMulEuclid3 A) y =
      classicalDivVec3C u (matrixMulEuclid3 A y) := by
  have hp := differentiableAt_proj_of_vec hu
  simp only [transformedDiv_apply, classicalDivVec3C_apply]
  exact Finset.sum_congr rfl fun i _ ↦ transformedPartialDeriv_comp hA i (hp i)

/-- Chain rule for `transformedShiftedCurl`. -/
theorem transformedShiftedCurl_comp {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A) (α : Euclid3)
    {u : Euclid3 → Vec3C} {y : Euclid3} (hu : DifferentiableAt ℝ u (matrixMulEuclid3 A y)) :
    transformedShiftedCurl A⁻¹ α (u ∘ matrixMulEuclid3 A) y =
      shiftedCurl α u (matrixMulEuclid3 A y) := by
  simp only [transformedShiftedCurl_apply, shiftedCurl_apply, Function.comp_apply]
  rw [transformedCurl_comp hA hu]

/-- Chain rule for `transformedShiftedDiv`. -/
theorem transformedShiftedDiv_comp {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A) (α : Euclid3)
    {u : Euclid3 → Vec3C} {y : Euclid3} (hu : DifferentiableAt ℝ u (matrixMulEuclid3 A y)) :
    transformedShiftedDiv A⁻¹ α (u ∘ matrixMulEuclid3 A) y =
      shiftedDiv α u (matrixMulEuclid3 A y) := by
  simp only [transformedShiftedDiv_apply, shiftedDiv_apply, Function.comp_apply]
  rw [transformedDiv_comp hA hu]

/-- Transformed shifted magnetic curl-curl eigenproblem in coordinates $y = A^{-1} x$. -/
def maxwellMagneticTransformed (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (ω : ℂ) (ε : Euclid3 → ℝ)
    (α : Euclid3) (v : Euclid3 → Vec3C) (y : Euclid3) : Prop :=
  transformedShiftedCurl Bmat α
      (fun z ↦ (ε z : ℂ)⁻¹ • transformedShiftedCurl Bmat α v z) y = (ω ^ 2) • v y ∧
    transformedShiftedDiv Bmat α v y = 0

/-- Definitional equality for `maxwellMagneticTransformed`. -/
lemma maxwellMagneticTransformed_def (Bmat : Matrix (Fin 3) (Fin 3) ℝ) (ω : ℂ)
    (ε : Euclid3 → ℝ) (α : Euclid3) (v : Euclid3 → Vec3C) (y : Euclid3) :
    maxwellMagneticTransformed Bmat ω ε α v y =
      (transformedShiftedCurl Bmat α
          (fun z ↦ (ε z : ℂ)⁻¹ • transformedShiftedCurl Bmat α v z) y = (ω ^ 2) • v y ∧
        transformedShiftedDiv Bmat α v y = 0) := by unfold maxwellMagneticTransformed; rfl

/-- Pointwise equivalence for `maxwellMagneticTransformed`. -/
@[simp, grind =] lemma maxwellMagneticTransformed_iff {Bmat : Matrix (Fin 3) (Fin 3) ℝ}
    {ω : ℂ} {ε : Euclid3 → ℝ} {α : Euclid3} {v : Euclid3 → Vec3C} {y : Euclid3} :
    maxwellMagneticTransformed Bmat ω ε α v y ↔
      transformedShiftedCurl Bmat α
          (fun z ↦ (ε z : ℂ)⁻¹ • transformedShiftedCurl Bmat α v z) y = (ω ^ 2) • v y ∧
        transformedShiftedDiv Bmat α v y = 0 := by unfold maxwellMagneticTransformed; rfl

/-- Pointwise equivalence between the shifted magnetic problem and its pullback along $x = A y$.
-/
theorem maxwellMagneticShifted_iff_transformed {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A)
    {ω : ℂ} {ε : Euclid3 → ℝ} (α : Euclid3) {u : Euclid3 → Vec3C}
    (hε_pos : ∀ x, 0 < ε x) (hε : ContDiff ℝ 1 ε) (hu : ContDiff ℝ 2 u) (y : Euclid3) :
    maxwellMagneticShifted ω ε α u (matrixMulEuclid3 A y) ↔
      maxwellMagneticTransformed A⁻¹ ω (ε ∘ matrixMulEuclid3 A) α
        (u ∘ matrixMulEuclid3 A) y := by
  have hw_cd : ContDiff ℝ 1 (fun x ↦ (ε x : ℂ)⁻¹ • shiftedCurl α u x) :=
    (contDiff_inv_ofReal_complex hε hε_pos).smul (contDiff_shiftedCurl_of_le α hu (by norm_num))
  have hfirst : (fun z ↦ ((ε ∘ matrixMulEuclid3 A) z : ℂ)⁻¹ •
        transformedShiftedCurl A⁻¹ α (u ∘ matrixMulEuclid3 A) z) =
      (fun x ↦ (ε x : ℂ)⁻¹ • shiftedCurl α u x) ∘ matrixMulEuclid3 A := by
    ext1 z; dsimp only [Function.comp_apply]
    rw [transformedShiftedCurl_comp hA α
      (hu.differentiable (by norm_num) (matrixMulEuclid3 A z))]
  have hcurl2 :
      transformedShiftedCurl A⁻¹ α (fun z ↦ ((ε ∘ matrixMulEuclid3 A) z : ℂ)⁻¹ •
          transformedShiftedCurl A⁻¹ α (u ∘ matrixMulEuclid3 A) z) y =
        shiftedCurl α (fun x ↦ (ε x : ℂ)⁻¹ • shiftedCurl α u x) (matrixMulEuclid3 A y) := by
    rw [hfirst]
    exact transformedShiftedCurl_comp hA α
      (hw_cd.differentiable (by norm_num) (matrixMulEuclid3 A y))
  have hdiv : transformedShiftedDiv A⁻¹ α (u ∘ matrixMulEuclid3 A) y =
      shiftedDiv α u (matrixMulEuclid3 A y) :=
    transformedShiftedDiv_comp hA α (hu.differentiable (by norm_num) (matrixMulEuclid3 A y))
  rw [maxwellMagneticShifted_iff, maxwellMagneticTransformed_iff, hcurl2, hdiv,
    Function.comp_apply]

/-- Equivalence of the shifted periodic Maxwell system on the primitive cell and `[0, 1]^3`. -/
theorem maxwellMagneticShifted_primitiveCell_iff_unitCube {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsUnit A) {ω : ℂ} {ε : Euclid3 → ℝ} (α : Euclid3) {u : Euclid3 → Vec3C}
    (hε_pos : ∀ x, 0 < ε x) (hε : ContDiff ℝ 1 ε) (hu : ContDiff ℝ 2 u) :
    ((∀ x ∈ primitiveCell (latticeCols A), maxwellMagneticShifted ω ε α u x) ∧
        isLatticePeriodic (latticeCols A) u) ↔
      ((∀ y ∈ unitCube,
          maxwellMagneticTransformed A⁻¹ ω (ε ∘ matrixMulEuclid3 A) α
            (u ∘ matrixMulEuclid3 A) y) ∧
        isLatticePeriodic (fun n ↦ EuclideanSpace.single n 1) (u ∘ matrixMulEuclid3 A)) := by
  refine and_congr ?_ ?_
  · refine ⟨fun h y hy ↦ (maxwellMagneticShifted_iff_transformed hA α hε_pos hε hu y).mp
        (h _ (matrixMulEuclid3_mem_primitiveCell hy)), fun h x hx ↦ ?_⟩
    have h' := (maxwellMagneticShifted_iff_transformed hA α hε_pos hε hu
      (matrixMulEuclid3 A⁻¹ x)).mpr (h _ ((mem_primitiveCell_iff_inv_mem_unitCube hA).mp hx))
    rwa [matrixMulEuclid3_mul_inv hA] at h'
  · rw [isLatticePeriodic_iff_basis, isLatticePeriodic_iff_basis]
    refine ⟨fun h y n ↦ ?_, fun h x n ↦ ?_⟩
    · dsimp only [Function.comp_apply]; rw [matrixMulEuclid3_add, matrixMulEuclid3_single]
      exact h (matrixMulEuclid3 A y) n
    · have h' := h (matrixMulEuclid3 A⁻¹ x) n; dsimp only [Function.comp_apply] at h'
      rwa [matrixMulEuclid3_add, matrixMulEuclid3_single, matrixMulEuclid3_mul_inv hA] at h'

/-- Erratum counterexample for the `[0, l]^3` vs. `[0, 1]^3` domain mismatch: with $l = 1/2$
and $A = I$, there exist $\omega \ne 0$, a smooth $1$-periodic positive permittivity
$\varepsilon$, and a smooth $1$-periodic divergence-free field $v$ satisfying the transformed
system on `[0, 1/2]^3` while failing on `unitCube = [0, 1]^3`. -/
theorem erratum_curlcurl_y_domain_mismatch :
    ∃ (ω : ℂ) (ε : Euclid3 → ℝ) (v : Euclid3 → Vec3C),
      ω ≠ 0 ∧ ContDiff ℝ 1 ε ∧ (∀ y, 0 < ε y) ∧
      (∀ y (n : Fin 3), ε (y + EuclideanSpace.single n 1) = ε y) ∧
      ContDiff ℝ 2 v ∧ (∀ y (n : Fin 3), v (y + EuclideanSpace.single n 1) = v y) ∧
      (∀ y ∈ cubeCell (1 / 2 : ℝ), maxwellMagneticTransformed 1 ω ε 0 v y) ∧
      ¬ (∀ y ∈ unitCube, maxwellMagneticTransformed 1 ω ε 0 v y) := by
  let g : ℝ → ℝ := fun t ↦ Real.smoothTransition (-Real.sin (2 * Real.pi * t) - 1 / 4)
  let ε : Euclid3 → ℝ := fun y ↦ 1 + g (y 1)
  let v : Euclid3 → Vec3C := fun y ↦ WithLp.toLp 2 ![0, 0, (Real.sin (2 * Real.pi * y 0) : ℂ)]
  let ω : ℂ := ((2 * Real.pi : ℝ) : ℂ)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
    Real.smoothTransition.contDiff.comp
      (((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).neg).sub contDiff_const)
  have hε_cd : ContDiff ℝ 1 ε :=
    contDiff_const.add ((hg_cd.of_le (by simp)).comp
      (EuclideanSpace.proj (1 : Fin 3) : Euclid3 →L[ℝ] ℝ).contDiff)
  have hv_cd : ContDiff ℝ 2 v := by
    refine contDiff_piLp' 2 fun j ↦ ?_; fin_cases j
    · exact contDiff_const (c := (0 : ℂ))
    · exact contDiff_const (c := (0 : ℂ))
    · exact Complex.ofRealCLM.contDiff.comp ((Real.contDiff_sin.of_le le_top).comp
        (contDiff_const.mul (EuclideanSpace.proj (0 : Fin 3) : Euclid3 →L[ℝ] ℝ).contDiff))
  have hε_pos : ∀ y, 0 < ε y := fun y ↦ by
    have := Real.smoothTransition.nonneg (-Real.sin (2 * Real.pi * y 1) - 1 / 4)
    dsimp only [ε, g]; linarith
  have hε_per : ∀ y (n : Fin 3), ε (y + EuclideanSpace.single n 1) = ε y := fun y n ↦ by
    dsimp only [ε, g]; fin_cases n <;> simp [EuclideanSpace.single, mul_add, Real.sin_add_two_pi]
  have hv_per : ∀ y (n : Fin 3), v (y + EuclideanSpace.single n 1) = v y := fun y n ↦ by
    ext j; fin_cases j <;> fin_cases n <;>
      simp [v, EuclideanSpace.single, mul_add, Real.sin_add_two_pi]
  have htr_eq (f : Euclid3 → Vec3C) (y : Euclid3) :
      transformedShiftedCurl 1 0 f y = classicalCurlVec3C f y := by
    ext j; fin_cases j <;> simp [Matrix.one_apply, Fin.sum_univ_three]
  have hsin_d (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (Real.sin (2 * Real.pi * s) : ℂ))
      (((2 * Real.pi : ℝ) : ℂ) * (Real.cos (2 * Real.pi * t) : ℂ)) t := by
    have hs := (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul (2 * Real.pi))
    simpa [Function.comp_def, mul_comm] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hs
  have hcos_d (t : ℝ) : HasDerivAt
      (fun s : ℝ ↦ -((2 * Real.pi : ℝ) : ℂ) * (Real.cos (2 * Real.pi * s) : ℂ))
      (((2 * Real.pi : ℝ) : ℂ) ^ 2 * (Real.sin (2 * Real.pi * t) : ℂ)) t := by
    have hc := (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul (2 * Real.pi))
    simpa [Function.comp_def, sq, mul_comm, mul_assoc, mul_left_comm] using
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hc).const_mul (-((2 * Real.pi : ℝ) : ℂ))
  have h0 : (fun z ↦ v z 0) = 0 := rfl
  have h1 : (fun z ↦ v z 1) = 0 := rfl
  have h2v : (fun z ↦ v z 2) = fun z ↦ (Real.sin (2 * Real.pi * z 0) : ℂ) := rfl
  have hdiv_zero (y : Euclid3) : transformedShiftedDiv 1 0 v y = 0 := by
    have h2 : partialDerivComplex 2 (fun z ↦ v z 2) y = 0 :=
      partialDerivComplex_comp_proj_ne (by decide : (2 : Fin 3) ≠ 0) y
        (hsin_d (y 0)).differentiableAt
    simp only [transformedShiftedDiv_apply, transformedDiv_apply, transformedPartialDeriv_apply,
      Matrix.one_apply, Fin.sum_univ_three, h0, h1, h2]; simp [partialDerivComplex_apply]
  have hv_curl (z : Euclid3) : classicalCurlVec3C v z =
      WithLp.toLp 2 ![0, -((2 * Real.pi : ℝ) : ℂ) * (Real.cos (2 * Real.pi * z 0) : ℂ), 0] := by
    ext j; fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, classicalCurlVec3C_apply_zero,
        classicalCurlVec3C_apply_one, classicalCurlVec3C_apply_two, h0, h1, h2v]
    · rw [partialDerivComplex_comp_proj_ne (by decide : (1 : Fin 3) ≠ 0) z
        (hsin_d (z 0)).differentiableAt]; simp [partialDerivComplex_apply]
    · rw [partialDerivComplex_comp_proj_eq 0 z (hsin_d (z 0))]; simp [partialDerivComplex_apply]
    · simp [partialDerivComplex_apply]
  have hcurl_curl_v (y : Euclid3) :
      classicalCurlVec3C (classicalCurlVec3C v) y = (ω ^ 2) • v y := by
    let w : Euclid3 → Vec3C := fun z ↦
      WithLp.toLp 2 ![0, -((2 * Real.pi : ℝ) : ℂ) * (Real.cos (2 * Real.pi * z 0) : ℂ), 0]
    have hw0 : (fun z ↦ w z 0) = 0 := rfl
    have hw1 : (fun z ↦ w z 1) =
        fun z ↦ -((2 * Real.pi : ℝ) : ℂ) * (Real.cos (2 * Real.pi * z 0) : ℂ) := rfl
    have hw2 : (fun z ↦ w z 2) = 0 := rfl
    rw [show classicalCurlVec3C v = w from funext hv_curl]
    ext j; fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, classicalCurlVec3C_apply_zero,
        classicalCurlVec3C_apply_one, classicalCurlVec3C_apply_two, hw0, hw1, hw2]
    · rw [partialDerivComplex_comp_proj_ne (by decide : (2 : Fin 3) ≠ 0) y
        (hcos_d (y 0)).differentiableAt]; simp [partialDerivComplex_apply, v]
    · simp [partialDerivComplex_apply, v]
    · rw [partialDerivComplex_comp_proj_eq 0 y (hcos_d (y 0))]
      simp [partialDerivComplex_apply, ω, v]
  refine ⟨ω, ε, v, by simp [ω, Real.pi_ne_zero], hε_cd, hε_pos, hε_per, hv_cd, hv_per, ?_, ?_⟩
  · intro y hy
    have hy1 := hy 1
    have hsin_nn : 0 ≤ Real.sin (2 * Real.pi * y 1) := Real.sin_nonneg_of_nonneg_of_le_pi
      (by nlinarith [hy1.1, Real.pi_pos]) (by nlinarith [hy1.2, Real.pi_pos])
    have hcont : Continuous fun z : Euclid3 ↦ -Real.sin (2 * Real.pi * z 1) - 1 / 4 :=
      ((Real.continuous_sin.comp (continuous_const.mul
        (EuclideanSpace.proj (1 : Fin 3) : Euclid3 →L[ℝ] ℝ).continuous)).neg).sub
        continuous_const
    have hev_lt : ∀ᶠ z in nhds y, -Real.sin (2 * Real.pi * z 1) - 1 / 4 < 0 :=
      (hcont.tendsto y).eventually (Iio_mem_nhds (by linarith))
    have hev_curl : (fun z ↦ (ε z : ℂ)⁻¹ • transformedShiftedCurl 1 0 v z) =ᶠ[nhds y]
        classicalCurlVec3C v := by
      filter_upwards [hev_lt] with z hz
      have hg0 : g (z 1) = 0 := Real.smoothTransition.zero_of_nonpos hz.le
      rw [htr_eq]; simp [ε, hg0]
    have hfd (k : Fin 3) : fderiv ℝ (fun z ↦ ((ε z : ℂ)⁻¹ • transformedShiftedCurl 1 0 v z) k) y =
        fderiv ℝ (fun z ↦ classicalCurlVec3C v z k) y :=
      Filter.EventuallyEq.fderiv_eq (by
        filter_upwards [hev_curl] with z hz; exact congrArg (fun w : Vec3C ↦ w k) hz)
    refine ⟨?_, hdiv_zero y⟩; rw [htr_eq]
    have hsame : classicalCurlVec3C (fun z ↦ (ε z : ℂ)⁻¹ • transformedShiftedCurl 1 0 v z) y =
        classicalCurlVec3C (classicalCurlVec3C v) y := by
      ext j; fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, classicalCurlVec3C_apply_zero,
          classicalCurlVec3C_apply_one, classicalCurlVec3C_apply_two,
          partialDerivComplex_apply, hfd]
    rw [hsame, hcurl_curl_v y]
  · intro hall
    let y0 : Euclid3 := WithLp.toLp 2 ![1 / 4, 3 / 4, 0]
    have hy0 : y0 ∈ unitCube := by intro n; fin_cases n <;> norm_num [y0]
    have h0 := (hall y0 hy0).1; rw [htr_eq] at h0
    have h02 := congrArg (fun w : Vec3C ↦ w 2) h0
    have heq0 : (fun z ↦ ((ε z : ℂ)⁻¹ • transformedShiftedCurl 1 0 v z) 0) = 0 := by
      ext1 z; rw [htr_eq, hv_curl z]; simp
    have heq1 : (fun z ↦ ((ε z : ℂ)⁻¹ • transformedShiftedCurl 1 0 v z) 1) =
        fun z ↦
          (ε z : ℂ)⁻¹ * (-((2 * Real.pi : ℝ) : ℂ) * (Real.cos (2 * Real.pi * z 0) : ℂ)) := by
      ext1 z; rw [htr_eq, hv_curl z]; simp
    have hε_const0 : partialDerivComplex 0 (fun z ↦ (ε z : ℂ)⁻¹) y0 = 0 := by
      have hpos1 : ∀ t : ℝ, 1 + g t ≠ 0 := fun t ↦ by
        have := Real.smoothTransition.nonneg (-Real.sin (2 * Real.pi * t) - 1 / 4)
        dsimp only [g]; linarith
      have hd1 : DifferentiableAt ℝ (fun t : ℝ ↦ ((1 + g t : ℝ) : ℂ)⁻¹) (y0 1) :=
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add hg_cd)).inv fun t ↦
          Complex.ofReal_ne_zero.mpr (hpos1 t)).differentiable (by simp) (y0 1)
      exact partialDerivComplex_comp_proj_ne (by decide : (0 : Fin 3) ≠ 1) y0 hd1
    have hε_diff : DifferentiableAt ℝ (fun z ↦ (ε z : ℂ)⁻¹) y0 :=
      (contDiff_inv_ofReal_complex hε_cd hε_pos).differentiable (by norm_num) y0
    have hcos_diff : DifferentiableAt ℝ (fun z : Euclid3 ↦
        -((2 * Real.pi : ℝ) : ℂ) * (Real.cos (2 * Real.pi * z 0) : ℂ)) y0 :=
      show DifferentiableAt ℝ ((fun s : ℝ ↦ -((2 * Real.pi : ℝ) : ℂ) *
          (Real.cos (2 * Real.pi * s) : ℂ)) ∘
        (EuclideanSpace.proj (0 : Fin 3) : Euclid3 →L[ℝ] ℝ)) y0 from
        ((hcos_d (y0 0)).hasFDerivAt.comp y0
          (EuclideanSpace.proj (0 : Fin 3) : Euclid3 →L[ℝ] ℝ).hasFDerivAt).differentiableAt
    have hsin0 : Real.sin (2 * Real.pi * y0 0) = 1 := by
      rw [show 2 * Real.pi * y0 0 = Real.pi / 2 by simp [y0]; ring, Real.sin_pi_div_two]
    have hsin1 : Real.sin (2 * Real.pi * y0 1) = -1 := by
      rw [show 2 * Real.pi * y0 1 = Real.pi / 2 + Real.pi by simp [y0]; ring,
        Real.sin_add_pi, Real.sin_pi_div_two]
    have hε_gt : 1 < ε y0 := by
      have hst : 0 < g (y0 1) := Real.smoothTransition.pos_of_pos (by rw [hsin1]; norm_num)
      dsimp only [ε]; linarith
    simp only [classicalCurlVec3C_apply_two, heq0, heq1] at h02
    rw [partialDerivComplex_mul 0 hε_diff hcos_diff, hε_const0,
      partialDerivComplex_comp_proj_eq 0 y0 (hcos_d (y0 0)),
      (by simp [partialDerivComplex_apply] : partialDerivComplex 1 (0 : Euclid3 → ℂ) y0 = 0),
      hsin0] at h02
    have hrhs : ((ω ^ 2) • v y0) 2 = ((2 * Real.pi : ℝ) : ℂ) ^ 2 := by
      change (ω ^ 2) * (Real.sin (2 * Real.pi * y0 0) : ℂ) = _; rw [hsin0]; simp [ω]
    rw [hrhs, zero_mul, zero_add, sub_zero] at h02
    simp only [Complex.ofReal_one, mul_one] at h02
    have hinv1 : (ε y0 : ℂ)⁻¹ = 1 :=
      mul_right_cancel₀ (by simp [Real.pi_ne_zero]) (h02.trans (one_mul _).symm)
    have hε1 : ε y0 = 1 :=
      Complex.ofReal_injective (by rw [← inv_inv (ε y0 : ℂ), hinv1, inv_one]; rfl)
    linarith

end CoordinateChange

section IsotropicEigenvalues

/-- Effective Bloch-shifted plane-wave vector $\alpha + (2\pi/l) k$. -/
noncomputable def effectiveWaveVector (α : Euclid3) (l : ℝ) (k : Fin 3 → ℤ) : Euclid3 :=
  WithLp.toLp 2 fun j ↦ α j + (2 * Real.pi / l) * (k j : ℝ)

/-- Definitional equality for `effectiveWaveVector`. -/
lemma effectiveWaveVector_def (α : Euclid3) (l : ℝ) (k : Fin 3 → ℤ) :
    effectiveWaveVector α l k = WithLp.toLp 2 fun j ↦ α j + (2 * Real.pi / l) * (k j : ℝ) := by
  unfold effectiveWaveVector; rfl

/-- Coordinate evaluation for `effectiveWaveVector`. -/
@[simp, grind =] lemma effectiveWaveVector_apply (α : Euclid3) (l : ℝ) (k : Fin 3 → ℤ)
    (j : Fin 3) : effectiveWaveVector α l k j = α j + (2 * Real.pi / l) * (k j : ℝ) := by
  unfold effectiveWaveVector; rfl

/-- Isotropic plane-wave Bloch mode $C \exp(i \frac{2\pi}{l} k \cdot x)$. -/
noncomputable def planeWaveField (_α : Euclid3) (l : ℝ) (k : Fin 3 → ℤ) (C : Vec3C)
    (x : Euclid3) : Vec3C :=
  Complex.exp (Complex.I * ((2 * Real.pi / l) * ∑ j : Fin 3, (k j : ℝ) * x j : ℂ)) • C

/-- Function-level definitional equality for `planeWaveField`. -/
lemma planeWaveField_def (α : Euclid3) (l : ℝ) (k : Fin 3 → ℤ) (C : Vec3C) :
    planeWaveField α l k C = fun x ↦
      Complex.exp (Complex.I * ((2 * Real.pi / l) * ∑ j : Fin 3, (k j : ℝ) * x j : ℂ)) • C := by
  ext1 x; unfold planeWaveField; rfl

/-- Pointwise evaluation for `planeWaveField`. -/
@[simp, grind =] lemma planeWaveField_apply (α : Euclid3) (l : ℝ) (k : Fin 3 → ℤ) (C : Vec3C)
    (x : Euclid3) :
    planeWaveField α l k C x =
      Complex.exp (Complex.I * ((2 * Real.pi / l) * ∑ j : Fin 3, (k j : ℝ) * x j : ℂ)) • C := by
  unfold planeWaveField; rfl

private lemma planeWavePhase_eq_inner (l : ℝ) (k : Fin 3 → ℤ) (x : Euclid3) :
    (2 * Real.pi / l) * ∑ j : Fin 3, (k j : ℝ) * x j =
      inner ℝ (WithLp.toLp 2 fun j : Fin 3 ↦ (2 * Real.pi / l) * (k j : ℝ)) x := by
  rw [PiLp.inner_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma planeWaveField_eq_blochMod (α : Euclid3) (l : ℝ) (k : Fin 3 → ℤ) (C : Vec3C) :
    planeWaveField α l k C =
      blochMod (WithLp.toLp 2 fun j : Fin 3 ↦ (2 * Real.pi / l) * (k j : ℝ)) (fun _ ↦ C) := by
  ext1 y; simp only [planeWaveField_apply, blochMod_apply]
  have hp : ((2 * Real.pi / l) * ∑ j : Fin 3, (k j : ℝ) * y j : ℂ) =
      (inner ℝ (WithLp.toLp 2 fun j : Fin 3 ↦ (2 * Real.pi / l) * (k j : ℝ)) y : ℂ) := by
    exact_mod_cast planeWavePhase_eq_inner l k y
  rw [hp]

/-- Shifted curl of an isotropic plane-wave mode. -/
theorem planeWaveField_shiftedCurl (α : Euclid3) (l : ℝ) (k : Fin 3 → ℤ) (C : Vec3C)
    (x : Euclid3) :
    shiftedCurl α (planeWaveField α l k C) x =
      Complex.exp (Complex.I * ((2 * Real.pi / l) * ∑ j : Fin 3, (k j : ℝ) * x j : ℂ)) •
        (Complex.I • crossVec3C (realToVec3C (effectiveWaveVector α l k)) C) := by
  let β : Euclid3 := WithLp.toLp 2 fun j ↦ (2 * Real.pi / l) * (k j : ℝ)
  have hcurl := classicalCurlVec3C_blochMod β (differentiableAt_const C (x := x))
  have hzero : classicalCurlVec3C (fun _ : Euclid3 ↦ C) x = 0 := by
    ext j; fin_cases j <;> simp [partialDerivComplex_apply]
  rw [planeWaveField_eq_blochMod, shiftedCurl_apply, hcurl, shiftedCurl_apply, hzero, zero_add]
  ext j; fin_cases j <;>
    simp [β, ← planeWavePhase_eq_inner l k x, effectiveWaveVector_apply] <;> ring

/-- Shifted divergence of an isotropic plane-wave mode. -/
theorem planeWaveField_shiftedDiv (α : Euclid3) (l : ℝ) (k : Fin 3 → ℤ) (C : Vec3C)
    (x : Euclid3) :
    shiftedDiv α (planeWaveField α l k C) x =
      Complex.exp (Complex.I * ((2 * Real.pi / l) * ∑ j : Fin 3, (k j : ℝ) * x j : ℂ)) *
        (Complex.I * ∑ j : Fin 3, (effectiveWaveVector α l k j : ℂ) * C j) := by
  let β : Euclid3 := WithLp.toLp 2 fun j ↦ (2 * Real.pi / l) * (k j : ℝ)
  have hdiv := classicalDivVec3C_blochMod β (differentiableAt_const C (x := x))
  have hzero : classicalDivVec3C (fun _ : Euclid3 ↦ C) x = 0 := by
    simp [classicalDivVec3C_apply, partialDerivComplex_apply]
  have hexp_eq : (inner ℝ β x : ℂ) =
      ((2 * Real.pi / l) * ∑ j : Fin 3, (k j : ℝ) * x j : ℂ) := by
    exact_mod_cast (planeWavePhase_eq_inner l k x).symm
  have h1 : blochMod β (fun _ ↦ C) x =
      Complex.exp (Complex.I * ((2 * Real.pi / l) * ∑ j : Fin 3, (k j : ℝ) * x j : ℂ)) • C := by
    simp only [blochMod_apply, β, hexp_eq]
  have h2 : shiftedDiv β (fun _ ↦ C) x =
      Complex.I * ∑ j : Fin 3, ((2 * Real.pi / l) * (k j : ℝ) : ℂ) * C j := by
    simp only [shiftedDiv_apply, hzero, zero_add, β]; push_cast; rfl
  rw [planeWaveField_eq_blochMod, shiftedDiv_apply, hdiv, hexp_eq, h1, h2]
  simp only [PiLp.smul_apply, smul_eq_mul, effectiveWaveVector_apply, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  simp only [add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]; rw [add_comm]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j _ ↦ by ring) (Finset.sum_congr rfl fun j _ ↦ by ring)

private lemma bac_cab_double_cross (v : Euclid3) (C : Vec3C) :
    -crossVec3C (realToVec3C v) (crossVec3C (realToVec3C v) C) =
      ((‖v‖ ^ 2 : ℝ) : ℂ) • C - (∑ j : Fin 3, (v j : ℂ) * C j) • realToVec3C v := by
  have hnorm : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm]; ext j; fin_cases j <;> simp [Fin.sum_univ_three] <;> ring

/-- Exact isotropic eigenvalue characterization: a nonzero plane-wave mode satisfies the double
shifted-curl eigenvalue equation and shifted divergence-free condition iff
$\omega^2 = \|\alpha + (2\pi/l) k\|^2$ and the polarization is orthogonal to
$\alpha + (2\pi/l) k$. -/
theorem planeWaveField_doubleCurl_and_div_iff (α : Euclid3) (l : ℝ) (k : Fin 3 → ℤ)
    {C : Vec3C} (hC : C ≠ 0) (ω : ℂ) :
    (∀ x, shiftedCurl α (shiftedCurl α (planeWaveField α l k C)) x =
        (ω ^ 2) • planeWaveField α l k C x ∧
      shiftedDiv α (planeWaveField α l k C) x = 0) ↔
      (ω ^ 2 = ((‖effectiveWaveVector α l k‖ ^ 2 : ℝ) : ℂ) ∧
        ∑ j : Fin 3, (effectiveWaveVector α l k j : ℂ) * C j = 0) := by
  let v := effectiveWaveVector α l k
  let C' : Vec3C := Complex.I • crossVec3C (realToVec3C v) C
  have hfirst : shiftedCurl α (planeWaveField α l k C) = planeWaveField α l k C' := by
    ext1 y; rw [planeWaveField_shiftedCurl α l k C y, planeWaveField_apply]
  have hsecond (x : Euclid3) :
      shiftedCurl α (shiftedCurl α (planeWaveField α l k C)) x =
        Complex.exp (Complex.I * ((2 * Real.pi / l) * ∑ j : Fin 3, (k j : ℝ) * x j : ℂ)) •
          (((‖v‖ ^ 2 : ℝ) : ℂ) • C - (∑ j : Fin 3, (v j : ℂ) * C j) • realToVec3C v) := by
    rw [hfirst, planeWaveField_shiftedCurl α l k C' x]; congr 1; dsimp only [C']
    have hlin : crossVec3C (realToVec3C v) (Complex.I • crossVec3C (realToVec3C v) C) =
        Complex.I • crossVec3C (realToVec3C v) (crossVec3C (realToVec3C v) C) := by
      ext j; fin_cases j <;> simp <;> ring
    rw [hlin, smul_smul, Complex.I_mul_I, neg_one_smul, bac_cab_double_cross v C]
  refine ⟨fun h ↦ ?_, fun ⟨hω, hperp⟩ x ↦ ?_⟩
  · rcases h 0 with ⟨hcurl0, hdiv0⟩
    rw [planeWaveField_shiftedDiv] at hdiv0
    have hdot : ∑ j : Fin 3, (v j : ℂ) * C j = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hdiv0).resolve_left
        (Complex.exp_ne_zero _))).resolve_left Complex.I_ne_zero
    rw [hsecond 0, hdot, zero_smul, sub_zero, planeWaveField_apply] at hcurl0
    have hcurl0' : ((‖v‖ ^ 2 : ℝ) : ℂ) • C = (ω ^ 2) • C := by simpa using hcurl0
    have hsub : (ω ^ 2 - ((‖v‖ ^ 2 : ℝ) : ℂ)) • C = 0 := by rw [sub_smul, sub_eq_zero, hcurl0']
    exact ⟨sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hC), hdot⟩
  · refine ⟨?_, ?_⟩
    · rw [hsecond x, hperp, zero_smul, sub_zero, ← hω, planeWaveField_apply, smul_comm]
    · rw [planeWaveField_shiftedDiv, hperp, mul_zero, mul_zero]

/-- Complex linear subspace of transverse plane-wave polarizations orthogonal to `v`. -/
def transversePolarizationSpace (v : Euclid3) : Submodule ℂ Vec3C where
  carrier := {C : Vec3C | ∑ j : Fin 3, (v j : ℂ) * C j = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, mul_add, Finset.sum_add_distrib] at ha hb ⊢
    rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at ha ⊢
    rw [← show c * ∑ j : Fin 3, (v j : ℂ) * a j = ∑ j : Fin 3, (v j : ℂ) * (c * a j) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring, ha, mul_zero]

/-- Definitional equality for `transversePolarizationSpace`. -/
lemma transversePolarizationSpace_def (v : Euclid3) :
    (transversePolarizationSpace v : Set Vec3C) =
      {C : Vec3C | ∑ j : Fin 3, (v j : ℂ) * C j = 0} := by
  unfold transversePolarizationSpace; rfl

/-- Membership characterization for `transversePolarizationSpace`. -/
@[simp, grind =] lemma mem_transversePolarizationSpace {v : Euclid3} {C : Vec3C} :
    C ∈ transversePolarizationSpace v ↔ ∑ j : Fin 3, (v j : ℂ) * C j = 0 := by
  unfold transversePolarizationSpace; rfl

/-- For any nonzero effective wavevector `v`, the complex divergence-free polarization space
has complex dimension `2`. -/
theorem finrank_transverse_planeWave_eq_two {v : Euclid3} (hv : v ≠ 0) :
    Module.finrank ℂ (transversePolarizationSpace v) = 2 := by
  classical
  let φ : Vec3C →ₗ[ℂ] ℂ :=
    { toFun := fun C ↦ ∑ j : Fin 3, (v j : ℂ) * C j
      map_add' := fun a b ↦ by simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  have hker : transversePolarizationSpace v = LinearMap.ker φ := by ext C; simp [φ]
  rcases (by by_contra h; push Not at h; exact hv (by ext j; exact h j) : ∃ j0 : Fin 3, v j0 ≠ 0)
    with ⟨j0, hj0⟩
  have hrange : LinearMap.range φ = ⊤ := eq_top_iff.mpr fun z _ ↦
    ⟨((v j0 : ℂ)⁻¹ * z) • EuclideanSpace.single j0 (1 : ℂ), by
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hj0), one_mul]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin, ← hker] at hrn; omega

/-- Section 6.1 benchmark spectrum for the simple cubic lattice with period $l = 2\pi$ and
Bloch vector $\alpha = (\pi/l, 0, 0) = (1/2, 0, 0)$ (Tables 2–5):
(a) $k \in \{(0,0,0), (-1,0,0)\}$ yield $\omega^2 = 1/4 = 0.25$, each with two transverse
polarizations (explaining the four eigenvalues equal to $0.25$);
(b) $k \in \{(0,\pm 1,0), (0,0,\pm 1)\}$ yield $\omega^2 = 5/4 = 1.25$, each with two transverse
polarizations;
(c) every $k \in \mathbb{Z}^3$ satisfies $\|\alpha + k\|^2 \ge 1/4$, and every
$k \notin \{(0,0,0), (-1,0,0)\}$ satisfies $\|\alpha + k\|^2 \ge 5/4$. -/
theorem exact_isotropic_benchmark_2pi :
    let l : ℝ := 2 * Real.pi
    let α : Euclid3 := WithLp.toLp 2 ![1 / 2, 0, 0]
    (∀ k : Fin 3 → ℤ, (k = ![0, 0, 0] ∨ k = ![-1, 0, 0]) →
      ‖effectiveWaveVector α l k‖ ^ 2 = 1 / 4 ∧
        Module.finrank ℂ (transversePolarizationSpace (effectiveWaveVector α l k)) = 2) ∧
    (∀ k ∈ ({![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]} : Set (Fin 3 → ℤ)),
      ‖effectiveWaveVector α l k‖ ^ 2 = 5 / 4 ∧
        Module.finrank ℂ (transversePolarizationSpace (effectiveWaveVector α l k)) = 2) ∧
    (∀ k : Fin 3 → ℤ,
      1 / 4 ≤ ‖effectiveWaveVector α l k‖ ^ 2 ∧
        (k ≠ ![0, 0, 0] → k ≠ ![-1, 0, 0] → 5 / 4 ≤ ‖effectiveWaveVector α l k‖ ^ 2)) := by
  intro l α
  have h2pi : 2 * Real.pi / l = 1 := div_self (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hnorm_sq (k : Fin 3 → ℤ) :
      ‖effectiveWaveVector α l k‖ ^ 2 =
        (1 / 2 + (k 0 : ℝ)) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [effectiveWaveVector_apply, α, h2pi, Real.norm_eq_abs, sq_abs]
  have hne_zero (k : Fin 3 → ℤ) : effectiveWaveVector α l k ≠ 0 := by
    intro h0
    have h0' := congrArg (fun v : Euclid3 ↦ v 0) h0
    simp only [effectiveWaveVector_apply, α, PiLp.zero_apply, Matrix.cons_val_zero, h2pi,
      one_mul] at h0'
    have hhalf : (1 : ℤ) + 2 * k 0 = 0 := by
      have : ((1 + 2 * k 0 : ℤ) : ℝ) = 0 := by push_cast; linarith
      exact_mod_cast this
    omega
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k ↦ ?_⟩
  · refine ⟨?_, finrank_transverse_planeWave_eq_two (hne_zero k)⟩
    rcases hk with rfl | rfl <;> norm_num [hnorm_sq]
  · refine ⟨?_, finrank_transverse_planeWave_eq_two (hne_zero k)⟩
    rcases hk with rfl | rfl | rfl | rfl <;> norm_num [hnorm_sq]
  · rw [hnorm_sq k]
    have h_k0_ge : 1 / 4 ≤ (1 / 2 + (k 0 : ℝ)) ^ 2 := by
      have hsub : (1 / 2 + (k 0 : ℝ)) ^ 2 - 1 / 4 = (k 0 : ℝ) * ((k 0 : ℝ) + 1) := by ring
      have hprod : 0 ≤ (k 0 : ℝ) * ((k 0 : ℝ) + 1) := by
        rcases le_or_gt (k 0) (-1) with hm | hm
        · have hm' : (k 0 : ℝ) ≤ -1 := by exact_mod_cast hm
          nlinarith
        · have hm' : (0 : ℝ) ≤ (k 0 : ℝ) := by exact_mod_cast (by omega : 0 ≤ k 0)
          nlinarith
      linarith
    refine ⟨by linarith [sq_nonneg (k 1 : ℝ), sq_nonneg (k 2 : ℝ)], fun hne0 hne1 ↦ ?_⟩
    by_cases h0 : k 0 = 0 ∨ k 0 = -1
    · have h12 : k 1 ≠ 0 ∨ k 2 ≠ 0 := by
        by_contra hcon; push Not at hcon
        rcases h0 with h00 | h01
        · exact hne0 (by ext i; fin_cases i <;> simp [h00, hcon.1, hcon.2])
        · exact hne1 (by ext i; fin_cases i <;> simp [h01, hcon.1, hcon.2])
      have hsq12 : 1 ≤ (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2 := by
        rcases h12 with h1 | h2
        · have : (1 : ℝ) ≤ |(k 1 : ℝ)| := by exact_mod_cast (Int.one_le_abs h1)
          nlinarith [sq_abs (k 1 : ℝ), sq_nonneg (k 2 : ℝ)]
        · have : (1 : ℝ) ≤ |(k 2 : ℝ)| := by exact_mod_cast (Int.one_le_abs h2)
          nlinarith [sq_abs (k 2 : ℝ), sq_nonneg (k 1 : ℝ)]
      linarith
    · push Not at h0
      have hge94 : 9 / 4 ≤ (1 / 2 + (k 0 : ℝ)) ^ 2 := by
        rcases (by omega : k 0 ≤ -2 ∨ 1 ≤ k 0) with hm | hm
        · have hm' : (k 0 : ℝ) ≤ -2 := by exact_mod_cast hm
          nlinarith
        · have hm' : (1 : ℝ) ≤ (k 0 : ℝ) := by exact_mod_cast hm
          nlinarith
      linarith [sq_nonneg (k 1 : ℝ), sq_nonneg (k 2 : ℝ)]

end IsotropicEigenvalues

end Papers.arxiv_2503_19379
