/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishi Mishra, Smriti, Ganapathy
   Krishnamurthi, Balaji Srinivasan, Sundararajan Natarajan, "Eig-PIELM: A Mesh-Free Approach
   for Efficient Eigen-Analysis with Physics-Informed Extreme Learning Machines",
   arXiv:2508.15343 (v1), https://arxiv.org/abs/2508.15343, DOI:
   https://doi.org/10.1016/j.cma.2025.118674. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15343.BernsteinBasis
public import Papers.arxiv_2508_15343.GoverningOperators

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Two-Dimensional Rigid-Walled Rectangular Acoustic Cavity for Eig-PIELM

Analytical standing-wave eigenmodes, wavenumbers, eigenfrequencies, rigid-wall Neumann boundary
conditions, `L²((0, L) × (0, H))` orthogonality and squared-norm formulas, rectangular Neumann Green
symmetry, and 1D/2D Bernstein boundary-nullspace projections for Section 4.2 of `arXiv:2508.15343v1`
(*Eig-PIELM: A Mesh-Free Approach for Efficient Eigen-Analysis with Physics-Informed Extreme
Learning Machines*).

## Main declarations

- **Modes & frequencies**: `Papers.arxiv_2508_15343.cavityPressureMode`,
  `Papers.arxiv_2508_15343.cavityPressureMode_zero_zero`,
  `Papers.arxiv_2508_15343.contDiff_cavityPressureMode`,
  `Papers.arxiv_2508_15343.cavityWavenumberSq`, `Papers.arxiv_2508_15343.cavityWavenumber`,
  `Papers.arxiv_2508_15343.cavityEigenfreq`,
  `Papers.arxiv_2508_15343.cavityWavenumberSq_nonneg`,
  `Papers.arxiv_2508_15343.cavityWavenumber_sq`,
  `Papers.arxiv_2508_15343.cavityWavenumberSq_pos_iff`,
  `Papers.arxiv_2508_15343.cavityWavenumber_pos_iff`,
  `Papers.arxiv_2508_15343.cavityEigenfreq_pos_iff`.
- **Calculus, Laplacian, wave PDE & Neumann BCs**:
  `Papers.arxiv_2508_15343.hasFDerivAt_cavityPressureMode`,
  `Papers.arxiv_2508_15343.fderiv_cavityPressureMode`,
  `Papers.arxiv_2508_15343.fderiv_cavityPressureMode_planarBasisX`,
  `Papers.arxiv_2508_15343.fderiv_cavityPressureMode_planarBasisY`,
  `Papers.arxiv_2508_15343.laplacian_cavityPressureMode`,
  `Papers.arxiv_2508_15343.neg_laplacian_cavityPressureMode`,
  `Papers.arxiv_2508_15343.helmholtz_cavityPressureMode`,
  `Papers.arxiv_2508_15343.acousticWavePDE_cavityPressureMode`,
  `Papers.arxiv_2508_15343.IsRectRigidWallNeumannBC`,
  `Papers.arxiv_2508_15343.isRectRigidWallNeumannBC_iff_unsigned`,
  `Papers.arxiv_2508_15343.isRectRigidWallNeumannBC_iff_fderiv`,
  `Papers.arxiv_2508_15343.isRectRigidWallNeumannBC_cavityPressureMode`,
  `Papers.arxiv_2508_15343.rectOutwardNormal`,
  `Papers.arxiv_2508_15343.rectOutwardNormal_ne_zero_of_mem_frontier`,
  `Papers.arxiv_2508_15343.exists_coord_normal_fderiv_eq_zero_of_mem_frontier`,
  `Papers.arxiv_2508_15343.isAcousticNeumannBC_rectOutwardNormal_frontier_cavityPressureMode`,
  `Papers.arxiv_2508_15343.exists_mem_openBox_cavityPressureMode_ne_zero`,
  `Papers.arxiv_2508_15343.isContinuousEigenpair_cavityPressureMode`.
- **`L²` orthogonality & Neumann Green theory**:
  `Papers.arxiv_2508_15343.integral_cos_mul_cos_eq_zero`,
  `Papers.arxiv_2508_15343.integral_cos_sq`, `Papers.arxiv_2508_15343.integral_cos_div`,
  `Papers.arxiv_2508_15343.setIntegral_cavityPressureMode_mul_eq_zero`,
  `Papers.arxiv_2508_15343.setIntegral_sq_cavityPressureMode`,
  `Papers.arxiv_2508_15343.setIntegral_cavityPressureMode_eq_zero`,
  `Papers.arxiv_2508_15343.rectNeumann_green_first`,
  `Papers.arxiv_2508_15343.rectNeumann_laplacian_symm`,
  `Papers.arxiv_2508_15343.rectNeumann_eigenfunction_orthogonal`,
  `Papers.arxiv_2508_15343.rectNeumann_eigenvalue_nonneg`,
  `Papers.arxiv_2508_15343.rectNeumann_fderiv_eq_zero_of_eigenvalue_zero`,
  `Papers.arxiv_2508_15343.rectNeumann_const_of_eigenvalue_zero`.
- **1D & 2D Neumann Bernstein nullspace**:
  `Papers.arxiv_2508_15343.neumann_scaledBernstein_iff`,
  `Papers.arxiv_2508_15343.neumannBernsteinNullMatrix`,
  `Papers.arxiv_2508_15343.injective_neumannBernsteinNullMatrix_mulVec`,
  `Papers.arxiv_2508_15343.neumannBernsteinNullMatrix_endpoints`,
  `Papers.arxiv_2508_15343.exists_neumannBernsteinNullMatrix_mulVec_iff`,
  `Papers.arxiv_2508_15343.posDef_neumannBernsteinReducedGram`,
  `Papers.arxiv_2508_15343.neumannRectBernsteinNullMatrix`,
  `Papers.arxiv_2508_15343.injective_neumannRectBernsteinNullMatrix_mulVec`,
  `Papers.arxiv_2508_15343.isRectRigidWallNeumannBC_neumannRectBernsteinNullMatrix`,
  `Papers.arxiv_2508_15343.neumannRectBernstein_card_thirteen`,
  `Papers.arxiv_2508_15343.posDef_neumannRectBernsteinReducedGram`.

## Source correspondence

From `main.tex` (`arXiv:2508.15343v1`):
- Section 4.2 (lines 1226–1288), `\label{tab:2d_helmhotz}`: doubly indexed rectangular
  modes, wavenumbers, eigenfrequencies, Neumann boundary conditions on `[0, L] × [0, H]`, and
  degree-`(13, 13)` Bernstein collocation on `500 × 3000` sample points.
- `\label{sec:eig-pielm}`: boundary-nullspace
  projection `Tb` and positive-definite reduced Gram matrix `Tbᵀ Φᵀ Φ Tb` (`12 × 12 = 144` reduced
  degrees of freedom at `nx = ny = 13`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_15343

open ContinuousLinearMap Filter Laplacian MeasureTheory Matrix Polynomial Set
open scoped InnerProductSpace Matrix Polynomial Real Topology

private abbrev rectBox (L H : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set (EuclideanSpace ℝ (Fin 2)))

/-! ### 1. Doubly Indexed Analytical Modes, Wavenumbers, and Eigenfrequencies -/
section ModesAndFrequencies

/-- Standing-wave pressure mode `cos(m π x₀ / L) cos(n π x₁ / H)` on `[0, L] × [0, H]`. -/
def cavityPressureMode (L H : ℝ) (m n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.cos ((m : ℝ) * π * x 0 / L) * Real.cos ((n : ℝ) * π * x 1 / H)

/-- Definitional expansion of `Papers.arxiv_2508_15343.cavityPressureMode`. -/
theorem cavityPressureMode_def (L H : ℝ) (m n : ℕ) : cavityPressureMode L H m n =
    fun x ↦ Real.cos ((m : ℝ) * π * x 0 / L) * Real.cos ((n : ℝ) * π * x 1 / H) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2508_15343.cavityPressureMode`. -/
@[simp, grind =] theorem cavityPressureMode_apply (L H : ℝ) (m n : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : cavityPressureMode L H m n x =
      Real.cos ((m : ℝ) * π * x 0 / L) * Real.cos ((n : ℝ) * π * x 1 / H) := by rfl

/-- The `(0, 0)` acoustic cavity pressure mode is identically `1`. -/
@[simp] theorem cavityPressureMode_zero_zero (L H : ℝ) :
    cavityPressureMode L H 0 0 = fun _ ↦ 1 := by ext x; simp

/-- Every analytical pressure mode `Papers.arxiv_2508_15343.cavityPressureMode` is globally
`C^∞`-smooth. -/
theorem contDiff_cavityPressureMode (L H : ℝ) (m n : ℕ) :
    ContDiff ℝ ⊤ (cavityPressureMode L H m n) := by
  rw [cavityPressureMode_def]
  have hc0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hc1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  fun_prop

/-- Squared wavenumber `k_{m, n}^2 = (m π / L)^2 + (n π / H)^2` of mode `(m, n)`. -/
def cavityWavenumberSq (L H : ℝ) (m n : ℕ) : ℝ := ((m : ℝ) * π / L) ^ 2 + ((n : ℝ) * π / H) ^ 2

/-- Definitional expansion of `Papers.arxiv_2508_15343.cavityWavenumberSq`. -/
theorem cavityWavenumberSq_def (L H : ℝ) (m n : ℕ) :
    cavityWavenumberSq L H m n = ((m : ℝ) * π / L) ^ 2 + ((n : ℝ) * π / H) ^ 2 := by rfl

/-- The `(0, 0)` squared cavity wavenumber vanishes. -/
@[simp, grind =] theorem cavityWavenumberSq_zero_zero (L H : ℝ) :
    cavityWavenumberSq L H 0 0 = 0 := by simp [cavityWavenumberSq_def]

/-- Non-negativity of `Papers.arxiv_2508_15343.cavityWavenumberSq`. -/
theorem cavityWavenumberSq_nonneg (L H : ℝ) (m n : ℕ) : 0 ≤ cavityWavenumberSq L H m n := by
  rw [cavityWavenumberSq_def]; positivity

/-- Wavenumber `k_{m, n} = √((m π / L)^2 + (n π / H)^2)` of mode `(m, n)`. -/
def cavityWavenumber (L H : ℝ) (m n : ℕ) : ℝ := Real.sqrt (cavityWavenumberSq L H m n)

/-- Definitional expansion of `Papers.arxiv_2508_15343.cavityWavenumber`. -/
theorem cavityWavenumber_def (L H : ℝ) (m n : ℕ) :
    cavityWavenumber L H m n = Real.sqrt (cavityWavenumberSq L H m n) := by rfl

/-- The `(0, 0)` cavity wavenumber vanishes. -/
@[simp, grind =] theorem cavityWavenumber_zero_zero (L H : ℝ) : cavityWavenumber L H 0 0 = 0 := by
  simp [cavityWavenumber_def]

/-- Non-negativity of `Papers.arxiv_2508_15343.cavityWavenumber`. -/
theorem cavityWavenumber_nonneg (L H : ℝ) (m n : ℕ) : 0 ≤ cavityWavenumber L H m n :=
  Real.sqrt_nonneg _

/-- Squaring `Papers.arxiv_2508_15343.cavityWavenumber` recovers
`Papers.arxiv_2508_15343.cavityWavenumberSq`. -/
@[simp] theorem cavityWavenumber_sq (L H : ℝ) (m n : ℕ) :
    cavityWavenumber L H m n ^ 2 = cavityWavenumberSq L H m n := by
  rw [cavityWavenumber_def, Real.sq_sqrt (cavityWavenumberSq_nonneg L H m n)]

/-- Natural angular eigenfrequency `ω_{m, n} = c k_{m, n}` for sound speed `c`. -/
def cavityEigenfreq (c L H : ℝ) (m n : ℕ) : ℝ := c * cavityWavenumber L H m n

/-- Definitional expansion of `Papers.arxiv_2508_15343.cavityEigenfreq`. -/
theorem cavityEigenfreq_def (c L H : ℝ) (m n : ℕ) :
    cavityEigenfreq c L H m n = c * cavityWavenumber L H m n := by rfl

/-- The `(0, 0)` cavity eigenfrequency vanishes. -/
@[simp, grind =] theorem cavityEigenfreq_zero_zero (c L H : ℝ) :
    cavityEigenfreq c L H 0 0 = 0 := by simp [cavityEigenfreq_def]

/-- The cavity eigenfrequency vanishes when the sound speed `c` is zero. -/
@[simp, grind =] theorem cavityEigenfreq_zero_left (L H : ℝ) (m n : ℕ) :
    cavityEigenfreq 0 L H m n = 0 := by simp [cavityEigenfreq_def]

/-- Non-negativity of `Papers.arxiv_2508_15343.cavityEigenfreq` when `0 ≤ c`. -/
theorem cavityEigenfreq_nonneg {c : ℝ} (hc : 0 ≤ c) (L H : ℝ) (m n : ℕ) :
    0 ≤ cavityEigenfreq c L H m n := mul_nonneg hc (cavityWavenumber_nonneg L H m n)

/-- Dispersion relation `ω_{m, n} / c = k_{m, n}` for nonzero sound speed `c ≠ 0`. -/
theorem cavityEigenfreq_div_speed {c : ℝ} (hc : c ≠ 0) (L H : ℝ) (m n : ℕ) :
    cavityEigenfreq c L H m n / c = cavityWavenumber L H m n := by
  rw [cavityEigenfreq_def, mul_div_cancel_left₀ _ hc]

/-- For `0 < L` and `0 < H`, `0 < cavityWavenumberSq L H m n ↔ (m, n) ≠ (0, 0)`. -/
theorem cavityWavenumberSq_pos_iff {L H : ℝ} (hL : 0 < L) (hH : 0 < H) {m n : ℕ} :
    0 < cavityWavenumberSq L H m n ↔ (m, n) ≠ (0, 0) := by
  refine ⟨by rintro hpos ⟨rfl, rfl⟩; simp at hpos, fun hne ↦ ?_⟩; rw [cavityWavenumberSq_def]
  by_cases hm : m = 0
  · have hn : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ hne (Prod.ext hm hn0)
    have hn_pos : 0 < (n : ℝ) * π / H := by positivity
    linarith [sq_nonneg ((m : ℝ) * π / L), sq_pos_of_pos hn_pos]
  · have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hm_div : 0 < (m : ℝ) * π / L := by positivity
    linarith [sq_pos_of_pos hm_div, sq_nonneg ((n : ℝ) * π / H)]
/-- For `0 < L` and `0 < H`, `0 < cavityWavenumber L H m n ↔ (m, n) ≠ (0, 0)`. -/
theorem cavityWavenumber_pos_iff {L H : ℝ} (hL : 0 < L) (hH : 0 < H) {m n : ℕ} :
    0 < cavityWavenumber L H m n ↔ (m, n) ≠ (0, 0) := by
  rw [cavityWavenumber_def, Real.sqrt_pos, cavityWavenumberSq_pos_iff hL hH]
/-- For `0 < c`, `0 < L`, and `0 < H`, `0 < cavityEigenfreq c L H m n ↔ (m, n) ≠ (0, 0)`. -/
theorem cavityEigenfreq_pos_iff {c L H : ℝ} (hc : 0 < c) (hL : 0 < L) (hH : 0 < H) {m n : ℕ} :
    0 < cavityEigenfreq c L H m n ↔ (m, n) ≠ (0, 0) := by
  rw [cavityEigenfreq_def, mul_pos_iff_of_pos_left hc, cavityWavenumber_pos_iff hL hH]
end ModesAndFrequencies

/-! ### 2. Fréchet Derivative, Euclidean Laplacian, Rigid-Wall Neumann BCs, and Wave Solution -/
section CalculusAndBoundaryConditions
private lemma hasDerivAt_cos_nat_mul_pi_div (a : ℝ) (k : ℕ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos ((k : ℝ) * π * t / a))
      (-((k : ℝ) * π / a) * Real.sin ((k : ℝ) * π * s / a)) s := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * π * t / a) ((k : ℝ) * π / a) s := by
    convert (((hasDerivAt_id' s).const_mul ((k : ℝ) * π)).div_const a) using 1; ring
  convert hlin.cos using 1; ring
private lemma hasDerivAt_neg_sin_nat_mul_pi_div (a : ℝ) (k : ℕ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -((k : ℝ) * π / a) * Real.sin ((k : ℝ) * π * t / a))
      (-((k : ℝ) * π / a) ^ 2 * Real.cos ((k : ℝ) * π * s / a)) s := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * π * t / a) ((k : ℝ) * π / a) s := by
    convert (((hasDerivAt_id' s).const_mul ((k : ℝ) * π)).div_const a) using 1; ring
  convert (hlin.sin.const_mul (-((k : ℝ) * π / a))) using 1; ring
private lemma hasFDerivAt_mul_coord {f g : ℝ → ℝ} {f' g' : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : HasDerivAt f f' (x 0)) (hg : HasDerivAt g g' (x 1)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0) * g (y 1))
      ((f' * g (x 1)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
        (f (x 0) * g') • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x := by
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0)) (f' • π₀) x := by
    convert hf.comp_hasFDerivAt x π₀.hasFDerivAt using 1; ext v; simp [π₀]
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ g (y 1)) (g' • π₁) x := by
    convert hg.comp_hasFDerivAt x π₁.hasFDerivAt using 1; ext v; simp [π₁]
  have hmul := h0.mul h1
  have heq : f (x 0) • (g' • π₁) + g (x 1) • (f' • π₀) =
      (f' * g (x 1)) • π₀ + (f (x 0) * g') • π₁ := by
    ext v
    simp only [add_apply, smul_apply, π₀, π₁, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]
    ring
  rwa [heq] at hmul

/-- Exact `HasFDerivAt` formula for `Papers.arxiv_2508_15343.cavityPressureMode`. -/
theorem hasFDerivAt_cavityPressureMode (L H : ℝ) (m n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (cavityPressureMode L H m n)
      ((-((m : ℝ) * π / L) * Real.sin ((m : ℝ) * π * x 0 / L) *
          Real.cos ((n : ℝ) * π * x 1 / H)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
        (-((n : ℝ) * π / H) * Real.cos ((m : ℝ) * π * x 0 / L) *
          Real.sin ((n : ℝ) * π * x 1 / H)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x := by
  rw [cavityPressureMode_def]
  convert hasFDerivAt_mul_coord (hasDerivAt_cos_nat_mul_pi_div L m (x 0))
    (hasDerivAt_cos_nat_mul_pi_div H n (x 1)) using 3; ring

/-- Exact Fréchet derivative formula for `Papers.arxiv_2508_15343.cavityPressureMode`. -/
theorem fderiv_cavityPressureMode (L H : ℝ) (m n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (cavityPressureMode L H m n) x =
      (-((m : ℝ) * π / L) * Real.sin ((m : ℝ) * π * x 0 / L) *
          Real.cos ((n : ℝ) * π * x 1 / H)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
        (-((n : ℝ) * π / H) * Real.cos ((m : ℝ) * π * x 0 / L) *
          Real.sin ((n : ℝ) * π * x 1 / H)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 :=
  (hasFDerivAt_cavityPressureMode L H m n x).fderiv

/-- Directional derivative of `Papers.arxiv_2508_15343.cavityPressureMode` along
`planarBasisX`. -/
theorem fderiv_cavityPressureMode_planarBasisX (L H : ℝ) (m n : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ (cavityPressureMode L H m n) x planarBasisX =
      -((m : ℝ) * π / L) * Real.sin ((m : ℝ) * π * x 0 / L) *
        Real.cos ((n : ℝ) * π * x 1 / H) := by
  rw [fderiv_cavityPressureMode]; simp [EuclideanSpace.proj, smul_eq_mul]

/-- Directional derivative of `Papers.arxiv_2508_15343.cavityPressureMode` along
`planarBasisY`. -/
theorem fderiv_cavityPressureMode_planarBasisY (L H : ℝ) (m n : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ (cavityPressureMode L H m n) x planarBasisY =
      -((n : ℝ) * π / H) * Real.cos ((m : ℝ) * π * x 0 / L) *
        Real.sin ((n : ℝ) * π * x 1 / H) := by
  rw [fderiv_cavityPressureMode]; simp [EuclideanSpace.proj, smul_eq_mul]

/-- **Exact Euclidean Laplacian:** `Δ P_{m, n}(x) = -k_{m, n}^2 P_{m, n}(x)`. -/
theorem laplacian_cavityPressureMode (L H : ℝ) (m n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (cavityPressureMode L H m n) x =
      -cavityWavenumberSq L H m n * cavityPressureMode L H m n x := by
  let P := cavityPressureMode L H m n
  have hdf2 : DifferentiableAt ℝ (fderiv ℝ P) x :=
    (((contDiff_cavityPressureMode L H m n).of_le le_top :
      ContDiff ℝ 2 P).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [laplacian_planar_eq_add_directional hdf2,
    show (fun y ↦ fderiv ℝ P y planarBasisX) =
      fun y ↦ (-((m : ℝ) * π / L) * Real.sin ((m : ℝ) * π * y 0 / L)) *
        Real.cos ((n : ℝ) * π * y 1 / H) from
      funext fun y ↦ by rw [fderiv_cavityPressureMode_planarBasisX],
    show (fun y ↦ fderiv ℝ P y planarBasisY) =
      fun y ↦ Real.cos ((m : ℝ) * π * y 0 / L) *
        (-((n : ℝ) * π / H) * Real.sin ((n : ℝ) * π * y 1 / H)) from
      funext fun y ↦ by rw [fderiv_cavityPressureMode_planarBasisY]; ring,
    (hasFDerivAt_mul_coord (hasDerivAt_neg_sin_nat_mul_pi_div L m (x 0))
      (hasDerivAt_cos_nat_mul_pi_div H n (x 1))).fderiv,
    (hasFDerivAt_mul_coord (hasDerivAt_cos_nat_mul_pi_div L m (x 0))
      (hasDerivAt_neg_sin_nat_mul_pi_div H n (x 1))).fderiv]
  simp [EuclideanSpace.proj, smul_eq_mul, cavityWavenumberSq_def, cavityPressureMode_apply]; ring

/-- Eigenvalue form `-Δ P_{m, n}(x) = k_{m, n}^2 P_{m, n}(x)`. -/
theorem neg_laplacian_cavityPressureMode (L H : ℝ) (m n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    -Δ (cavityPressureMode L H m n) x =
      cavityWavenumberSq L H m n * cavityPressureMode L H m n x := by
  rw [laplacian_cavityPressureMode]; ring

/-- Homogeneous Helmholtz identity `Δ P_{m, n}(x) + k_{m, n}^2 P_{m, n}(x) = 0`. -/
theorem helmholtz_cavityPressureMode (L H : ℝ) (m n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (cavityPressureMode L H m n) x +
      cavityWavenumber L H m n ^ 2 * cavityPressureMode L H m n x = 0 := by
  rw [laplacian_cavityPressureMode, cavityWavenumber_sq]; ring

/-- **Exact 2D acoustic wave equation satisfaction** for `0 < c`. -/
theorem acousticWavePDE_cavityPressureMode {c : ℝ} (hc : 0 < c) (L H : ℝ) (m n : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    acousticWavePDE c (timeHarmonicPressure (fun y ↦ (cavityPressureMode L H m n y : ℂ))
      (cavityEigenfreq c L H m n)) x t :=
  (acousticWavePDE_timeHarmonicPressure_ofReal_iff hc.ne'
    (cavityEigenfreq_div_speed hc.ne' L H m n).symm).mpr (helmholtz_cavityPressureMode L H m n x) t

/-- Homogeneous rigid-wall acoustic Neumann boundary conditions on all four walls of
`[0, L] × [0, H]` via outward unit normals `±planarBasisX` and `±planarBasisY`. -/
def IsRectRigidWallNeumannBC (L H : ℝ) (P : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ x, x 0 = 0 → IsAcousticNeumannBC P 0 (fun _ ↦ -planarBasisX) x) ∧
    (∀ x, x 0 = L → IsAcousticNeumannBC P 0 (fun _ ↦ planarBasisX) x) ∧
    (∀ x, x 1 = 0 → IsAcousticNeumannBC P 0 (fun _ ↦ -planarBasisY) x) ∧
    (∀ x, x 1 = H → IsAcousticNeumannBC P 0 (fun _ ↦ planarBasisY) x)

/-- Definitional expansion of `Papers.arxiv_2508_15343.IsRectRigidWallNeumannBC`. -/
theorem isRectRigidWallNeumannBC_def (L H : ℝ) (P : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsRectRigidWallNeumannBC L H P =
      ((∀ x, x 0 = 0 → IsAcousticNeumannBC P 0 (fun _ ↦ -planarBasisX) x) ∧
        (∀ x, x 0 = L → IsAcousticNeumannBC P 0 (fun _ ↦ planarBasisX) x) ∧
        (∀ x, x 1 = 0 → IsAcousticNeumannBC P 0 (fun _ ↦ -planarBasisY) x) ∧
        (∀ x, x 1 = H → IsAcousticNeumannBC P 0 (fun _ ↦ planarBasisY) x)) := by rfl

/-- Characterization of `Papers.arxiv_2508_15343.IsRectRigidWallNeumannBC`. -/
@[simp, grind =] theorem isRectRigidWallNeumannBC_iff {L H : ℝ}
    {P : EuclideanSpace ℝ (Fin 2) → ℝ} : IsRectRigidWallNeumannBC L H P ↔
      (∀ x, x 0 = 0 → IsAcousticNeumannBC P 0 (fun _ ↦ -planarBasisX) x) ∧
        (∀ x, x 0 = L → IsAcousticNeumannBC P 0 (fun _ ↦ planarBasisX) x) ∧
        (∀ x, x 1 = 0 → IsAcousticNeumannBC P 0 (fun _ ↦ -planarBasisY) x) ∧
        (∀ x, x 1 = H → IsAcousticNeumannBC P 0 (fun _ ↦ planarBasisY) x) := by rfl

/-- Equivalence of `Papers.arxiv_2508_15343.IsRectRigidWallNeumannBC` with unsigned coordinate
normals. -/
theorem isRectRigidWallNeumannBC_iff_unsigned {L H : ℝ} {P : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsRectRigidWallNeumannBC L H P ↔
      (∀ x, x 0 = 0 → IsAcousticNeumannBC P 0 (fun _ ↦ planarBasisX) x) ∧
        (∀ x, x 0 = L → IsAcousticNeumannBC P 0 (fun _ ↦ planarBasisX) x) ∧
        (∀ x, x 1 = 0 → IsAcousticNeumannBC P 0 (fun _ ↦ planarBasisY) x) ∧
        (∀ x, x 1 = H → IsAcousticNeumannBC P 0 (fun _ ↦ planarBasisY) x) := by
  simp only [isRectRigidWallNeumannBC_iff, isAcousticNeumannBC_iff, map_neg, Pi.zero_apply,
    neg_eq_zero]

/-- Directional-derivative characterization of
`Papers.arxiv_2508_15343.IsRectRigidWallNeumannBC`. -/
theorem isRectRigidWallNeumannBC_iff_fderiv {L H : ℝ} {P : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsRectRigidWallNeumannBC L H P ↔
      (∀ x, (x 0 = 0 ∨ x 0 = L) → fderiv ℝ P x planarBasisX = 0) ∧
        (∀ x, (x 1 = 0 ∨ x 1 = H) → fderiv ℝ P x planarBasisY = 0) := by
  rw [isRectRigidWallNeumannBC_iff_unsigned]
  simp only [isAcousticNeumannBC_iff, Pi.zero_apply, or_imp, forall_and]; tauto

/-- **Rigid-wall Neumann satisfaction for all analytical modes** when `0 < L` and `0 < H`. -/
theorem isRectRigidWallNeumannBC_cavityPressureMode {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    (m n : ℕ) : IsRectRigidWallNeumannBC L H (cavityPressureMode L H m n) := by
  rw [isRectRigidWallNeumannBC_iff_fderiv]; refine ⟨fun x hx ↦ ?_, fun x hy ↦ ?_⟩
  · rw [fderiv_cavityPressureMode_planarBasisX]; rcases hx with hx0 | hxL
    · simp [hx0]
    · rw [hxL, mul_div_cancel_right₀ _ hL.ne', Real.sin_nat_mul_pi]; ring
  · rw [fderiv_cavityPressureMode_planarBasisY]; rcases hy with hy0 | hyH
    · simp [hy0]
    · rw [hyH, mul_div_cancel_right₀ _ hH.ne', Real.sin_nat_mul_pi]; ring

/-- Outward boundary normal vector field on `[0, L] × [0, H]`. -/
def rectOutwardNormal (L H : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (if x 0 = 0 then -planarBasisX else if x 0 = L then planarBasisX else 0) +
    (if x 1 = 0 then -planarBasisY else if x 1 = H then planarBasisY else 0)

/-- Definitional expansion of `Papers.arxiv_2508_15343.rectOutwardNormal`. -/
theorem rectOutwardNormal_def (L H : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rectOutwardNormal L H x =
      (if x 0 = 0 then -planarBasisX else if x 0 = L then planarBasisX else 0) +
        (if x 1 = 0 then -planarBasisY else if x 1 = H then planarBasisY else 0) := by rfl

/-- At every frontier point of `(0, L) × (0, H)`, `rectOutwardNormal L H x` is nonzero. -/
theorem rectOutwardNormal_ne_zero_of_mem_frontier {L H : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set _)) :
    rectOutwardNormal L H x ≠ 0 := by
  obtain ⟨i, hi⟩ := TauCeti.PDE.mem_frontier_openBox_exists_eq ![0, 0] ![L, H] hx
  intro hzero; fin_cases i
  · have hi0 : x 0 = 0 ∨ x 0 = L := hi
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero
    simp only [rectOutwardNormal_def, PiLp.add_apply, PiLp.zero_apply] at h0
    split_ifs at h0 <;> simp_all
  · have hi1 : x 1 = 0 ∨ x 1 = H := hi
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hzero
    simp only [rectOutwardNormal_def, PiLp.add_apply, PiLp.zero_apply] at h1
    split_ifs at h1 <;> simp_all

/-- Active coordinate-wall normal derivative vanishing on `frontier (openBox ![0, 0] ![L, H])`. -/
theorem exists_coord_normal_fderiv_eq_zero_of_mem_frontier {L H : ℝ}
    {P : EuclideanSpace ℝ (Fin 2) → ℝ} (hP : IsRectRigidWallNeumannBC L H P)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set _)) :
    ∃ i : Fin 2, (x i = (![0, 0] : Fin 2 → ℝ) i ∨ x i = (![L, H] : Fin 2 → ℝ) i) ∧
      fderiv ℝ P x (EuclideanSpace.single i 1) = 0 := by
  obtain ⟨hX, hY⟩ := isRectRigidWallNeumannBC_iff_fderiv.mp hP
  obtain ⟨i, hi⟩ := TauCeti.PDE.mem_frontier_openBox_exists_eq ![0, 0] ![L, H] hx
  refine ⟨i, hi, ?_⟩; fin_cases i
  · change fderiv ℝ P x (EuclideanSpace.single 0 1) = 0; rw [← planarBasisX_def]; exact hX x hi
  · change fderiv ℝ P x (EuclideanSpace.single 1 1) = 0; rw [← planarBasisY_def]; exact hY x hi

private lemma fderiv_rectOutwardNormal_eq_zero_of_bc {L H : ℝ}
    {P : EuclideanSpace ℝ (Fin 2) → ℝ} (hP : IsRectRigidWallNeumannBC L H P)
    (x : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ P x (rectOutwardNormal L H x) = 0 := by
  obtain ⟨hX, hY⟩ := isRectRigidWallNeumannBC_iff_fderiv.mp hP
  rw [rectOutwardNormal_def, map_add]
  have h1 : fderiv ℝ P x (if x 0 = 0 then -planarBasisX else if x 0 = L then planarBasisX else 0) =
      0 := by
    split_ifs with hx0 hxL
    · rw [map_neg, hX x (Or.inl hx0), neg_zero]
    · exact hX x (Or.inr hxL)
    · exact map_zero _
  have h2 : fderiv ℝ P x (if x 1 = 0 then -planarBasisY else if x 1 = H then planarBasisY else 0) =
      0 := by
    split_ifs with hy0 hyH
    · rw [map_neg, hY x (Or.inl hy0), neg_zero]
    · exact hY x (Or.inr hyH)
    · exact map_zero _
  rw [h1, h2, add_zero]

/-- Frontier normal nonvanishing and `IsAcousticNeumannBC` satisfaction for `cavityPressureMode`. -/
theorem isAcousticNeumannBC_rectOutwardNormal_frontier_cavityPressureMode {L H : ℝ}
    (hL : 0 < L) (hH : 0 < H) (m n : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set _)) :
    rectOutwardNormal L H x ≠ 0 ∧
      IsAcousticNeumannBC (cavityPressureMode L H m n) 0 (rectOutwardNormal L H) x :=
  ⟨rectOutwardNormal_ne_zero_of_mem_frontier hx, by
    rw [isAcousticNeumannBC_iff, Pi.zero_apply]
    exact fderiv_rectOutwardNormal_eq_zero_of_bc
      (isRectRigidWallNeumannBC_cavityPressureMode hL hH m n) x⟩

private lemma cos_quarter_mode_pos {a : ℝ} (ha : 0 < a) (k : ℕ) :
    0 < Real.cos ((k : ℝ) * π * (a / (4 * ((k : ℝ) + 1))) / a) := by
  have hden : 0 < 4 * ((k : ℝ) + 1) := by positivity
  rw [show (k : ℝ) * π * (a / (4 * ((k : ℝ) + 1))) / a =
    (k : ℝ) * π / (4 * ((k : ℝ) + 1)) by field_simp [ha.ne']]
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · have hnn : 0 ≤ (k : ℝ) * π / (4 * ((k : ℝ) + 1)) := by positivity
    linarith [Real.pi_pos]
  · rw [div_lt_div_iff₀ hden two_pos]; nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) k]

/-- **Interior nontriviality of `Papers.arxiv_2508_15343.cavityPressureMode`** on
`(0, L) × (0, H)`. -/
theorem exists_mem_openBox_cavityPressureMode_ne_zero {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    (m n : ℕ) : ∃ x ∈ (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set _),
      cavityPressureMode L H m n x ≠ 0 := by
  let x₀ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![L / (4 * ((m : ℝ) + 1)), H / (4 * ((n : ℝ) + 1))]
  refine ⟨x₀, ?_, ?_⟩
  · rw [TauCeti.PDE.coe_openBox, Set.mem_ofPred_eq]; intro i; fin_cases i
    · dsimp [x₀]; have := Nat.cast_nonneg (α := ℝ) m
      exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by nlinarith)⟩
    · dsimp [x₀]; have := Nat.cast_nonneg (α := ℝ) n
      exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by nlinarith)⟩
  · rw [cavityPressureMode_apply]
    exact (mul_pos (cos_quarter_mode_pos hL m) (cos_quarter_mode_pos hH n)).ne'
/-- **Continuous Neumann eigenpair packaging on `(0, L) × (0, H)`** (`0 < L`, `0 < H`). -/
theorem isContinuousEigenpair_cavityPressureMode {L H : ℝ} (hL : 0 < L) (hH : 0 < H) (m n : ℕ) :
    IsContinuousEigenpair (fun (u : EuclideanSpace ℝ (Fin 2) → ℝ) x ↦ -Δ u x)
      (fun u x ↦ fderiv ℝ u x (rectOutwardNormal L H x))
      (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set _)
      (frontier (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set _))
      (cavityWavenumberSq L H m n) (cavityPressureMode L H m n) :=
  isContinuousEigenpair_iff.mpr ⟨exists_mem_openBox_cavityPressureMode_ne_zero hL hH m n,
    fun x _ ↦ neg_laplacian_cavityPressureMode L H m n x,
    fun x _ ↦ fderiv_rectOutwardNormal_eq_zero_of_bc
      (isRectRigidWallNeumannBC_cavityPressureMode hL hH m n) x⟩
end CalculusAndBoundaryConditions

/-! ### 3. `L²` Orthogonality, Norm Formulas, and Rectangular Neumann Green Identity -/

section OrthogonalityAndGreen
private lemma integral_cos_nat_mul_cos_nat_pi (m m' : ℕ) :
    ∫ θ in (0 : ℝ)..π, Real.cos ((m : ℝ) * θ) * Real.cos ((m' : ℝ) * θ) =
      if m = m' then (if m = 0 then π else π / 2) else 0 := by
  have hprod : ∀ θ : ℝ, Real.cos ((m : ℝ) * θ) * Real.cos ((m' : ℝ) * θ) =
      Real.cos (((m - m' : ℤ) : ℝ) * θ) / 2 + Real.cos (((m + m' : ℤ) : ℝ) * θ) / 2 := fun θ ↦ by
    push_cast; rw [sub_mul, add_mul]
    linarith [Real.cos_sub ((m : ℝ) * θ) ((m' : ℝ) * θ), Real.cos_add ((m : ℝ) * θ) ((m' : ℝ) * θ)]
  simp only [hprod]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    TauCeti.integral_cos_int_mul, TauCeti.integral_cos_int_mul]
  by_cases hmm : m = m'
  · subst hmm; by_cases hm0 : m = 0
    · subst hm0; simp
    · have hsum_ne : ((m : ℤ) + (m : ℤ)) ≠ 0 := by omega
      simp [hm0, hsum_ne]
  · have hsub_ne : ((m : ℤ) - (m' : ℤ)) ≠ 0 := by omega
    have hsum_ne : ((m : ℤ) + (m' : ℤ)) ≠ 0 := by omega
    simp [hmm, hsub_ne, hsum_ne]
private lemma integral_cos_mul_cos_interval {L : ℝ} (hL : 0 < L) (m m' : ℕ) :
    ∫ t in (0 : ℝ)..L, Real.cos ((m : ℝ) * π * t / L) * Real.cos ((m' : ℝ) * π * t / L) =
      if m = m' then (if m = 0 then L else L / 2) else 0 := by
  let g : ℝ → ℝ := fun θ ↦ Real.cos ((m : ℝ) * θ) * Real.cos ((m' : ℝ) * θ)
  have hrew : (fun t : ℝ ↦ Real.cos ((m : ℝ) * π * t / L) * Real.cos ((m' : ℝ) * π * t / L)) =
      fun t : ℝ ↦ g ((π / L) * t) := by ext t; simp only [g]; congr 2 <;> ring
  rw [hrew, intervalIntegral.integral_comp_mul_left g (div_ne_zero Real.pi_ne_zero hL.ne'),
    mul_zero, div_mul_cancel₀ _ hL.ne', smul_eq_mul, integral_cos_nat_mul_cos_nat_pi]
  by_cases hmm : m = m'
  · subst hmm; by_cases hm0 : m = 0
    · subst hm0; simp
    · simp [hm0]; field_simp
  · simp [hmm]
/-- **1D cosine orthogonality on `[0, L]`** for `0 < L` and `m ≠ m'`. -/
theorem integral_cos_mul_cos_eq_zero {L : ℝ} (hL : 0 < L) {m m' : ℕ} (hne : m ≠ m') :
    ∫ t in (0 : ℝ)..L, Real.cos ((m : ℝ) * π * t / L) * Real.cos ((m' : ℝ) * π * t / L) = 0 := by
  rw [integral_cos_mul_cos_interval hL m m', ite_eq_right hne]
/-- **1D squared cosine integral on `[0, L]`** (`0 < L`). -/
theorem integral_cos_sq {L : ℝ} (hL : 0 < L) (m : ℕ) :
    ∫ t in (0 : ℝ)..L, Real.cos ((m : ℝ) * π * t / L) ^ 2 = if m = 0 then L else L / 2 := by
  simpa [sq] using integral_cos_mul_cos_interval hL m m
/-- Single-mode cosine integral on `[0, L]` (`0 < L`): `L` at `m = 0` and `0` for `m ≠ 0`. -/
theorem integral_cos_div {L : ℝ} (hL : 0 < L) (m : ℕ) :
    ∫ t in (0 : ℝ)..L, Real.cos ((m : ℝ) * π * t / L) = if m = 0 then L else 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simpa [hm] using integral_cos_mul_cos_interval hL m 0
private lemma toLp_pair_eq_smul_add (s t : ℝ) :
    (WithLp.toLp 2 ![s, t] : EuclideanSpace ℝ (Fin 2)) = s • planarBasisX + t • planarBasisY := by
  ext i; fin_cases i <;> simp
private lemma mp_prod_openBox_rect (L H : ℝ) :
    MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow).symm
      ((volume.restrict (Set.Ioo 0 L)).prod (volume.restrict (Set.Ioo 0 H)))
      (volume.restrict (rectBox L H)) := by
  let μX := volume.restrict (Set.Ioo 0 L); let μY := volume.restrict (Set.Ioo 0 H)
  let e1 : EuclideanSpace ℝ (Fin 2) ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have hpre : e1 ⁻¹' (Set.univ.pi fun i : Fin 2 ↦
      Set.Ioo ((![0, 0] : Fin 2 → ℝ) i) ((![L, H] : Fin 2 → ℝ) i)) = rectBox L H := by
    ext x; simp [e1]
  have hpi_eq : (fun i : Fin 2 ↦
      volume.restrict (Set.Ioo ((![0, 0] : Fin 2 → ℝ) i) ((![L, H] : Fin 2 → ℝ) i))) =
      ![μX, μY] := by ext i; fin_cases i <;> rfl
  have hmp1 : MeasurePreserving e1 (volume.restrict (rectBox L H)) (Measure.pi ![μX, μY]) := by
    rw [← hpi_eq, ← Measure.restrict_pi_pi, ← volume_pi, ← hpre]
    exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).restrict_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
  exact ((measurePreserving_finTwoArrow_vec μX μY).comp hmp1).symm
private lemma integrable_prod_openBox_rect {L H : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : Continuous F) :
    Integrable (fun p : ℝ × ℝ ↦ F (WithLp.toLp 2 ![p.1, p.2]))
      ((volume.restrict (Set.Ioo 0 L)).prod (volume.restrict (Set.Ioo 0 H))) := by
  have hc : Continuous (fun p : ℝ × ℝ ↦ (WithLp.toLp 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2))) :=
    by simp_rw [toLp_pair_eq_smul_add]; fun_prop
  rw [Measure.prod_restrict]
  exact ((hF.comp hc).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
private lemma integrableOn_openBox_of_continuous {L H : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : Continuous F) : IntegrableOn F (rectBox L H) volume :=
  ((mp_prod_openBox_rect L H).integrable_comp_emb
    ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
      MeasurableEquiv.finTwoArrow).symm.measurableEmbedding).mp (integrable_prod_openBox_rect hF)
private lemma integral_openBox_eq_prod (L H : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x in rectBox L H, F x = ∫ p : ℝ × ℝ, F (WithLp.toLp 2 ![p.1, p.2])
      ∂((volume.restrict (Set.Ioo 0 L)).prod (volume.restrict (Set.Ioo 0 H))) := by
  let Φ := ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow).symm
  rw [← (mp_prod_openBox_rect L H).integral_comp Φ.measurableEmbedding F]; rfl
private lemma isFiniteMeasure_Ioo_real (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Ioo a b)) :=
  isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
private lemma setIntegral_openBox_eq_iterated {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : Continuous F) :
    ∫ x in rectBox L H, F x = ∫ s in (0 : ℝ)..L, ∫ t in (0 : ℝ)..H, F (WithLp.toLp 2 ![s, t]) := by
  have := isFiniteMeasure_Ioo_real 0 L; have := isFiniteMeasure_Ioo_real 0 H
  rw [integral_openBox_eq_prod L H F, integral_prod _ (integrable_prod_openBox_rect hF)]
  simp_rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hH.le]
  rw [← intervalIntegral.integral_of_le hL.le]
private lemma setIntegral_openBox_eq_iterated_symm {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : Continuous F) :
    ∫ x in rectBox L H, F x = ∫ t in (0 : ℝ)..H, ∫ s in (0 : ℝ)..L, F (WithLp.toLp 2 ![s, t]) := by
  have := isFiniteMeasure_Ioo_real 0 L; have := isFiniteMeasure_Ioo_real 0 H
  rw [integral_openBox_eq_prod L H F, integral_prod_symm _ (integrable_prod_openBox_rect hF)]
  simp_rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]
  rw [← intervalIntegral.integral_of_le hH.le]
private lemma setIntegral_openBox_mul_coord {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    ∫ x in rectBox L H, f (x 0) * g (x 1) =
      (∫ s in (0 : ℝ)..L, f s) * (∫ t in (0 : ℝ)..H, g t) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ f (x 0) * g (x 1)) :=
    (hf.comp (PiLp.continuous_apply 2 _ 0)).mul (hg.comp (PiLp.continuous_apply 2 _ 1))
  rw [setIntegral_openBox_eq_iterated hL hH hcont]
  change ∫ s in (0 : ℝ)..L, ∫ t in (0 : ℝ)..H, f s * g t = _
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

/-- **Pairwise `L²((0, L) × (0, H))` orthogonality of acoustic cavity modes** (`0 < L`, `0 < H`). -/
theorem setIntegral_cavityPressureMode_mul_eq_zero {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    {m₁ n₁ m₂ n₂ : ℕ} (hne : (m₁, n₁) ≠ (m₂, n₂)) :
    ∫ x in (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set _),
      cavityPressureMode L H m₁ n₁ x * cavityPressureMode L H m₂ n₂ x = 0 := by
  let f : ℝ → ℝ := fun s ↦ Real.cos ((m₁ : ℝ) * π * s / L) * Real.cos ((m₂ : ℝ) * π * s / L)
  let g : ℝ → ℝ := fun t ↦ Real.cos ((n₁ : ℝ) * π * t / H) * Real.cos ((n₂ : ℝ) * π * t / H)
  have hrew : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      cavityPressureMode L H m₁ n₁ x * cavityPressureMode L H m₂ n₂ x) =
      fun x ↦ f (x 0) * g (x 1) := by ext x; simp only [cavityPressureMode_apply, f, g]; ring
  rw [hrew, setIntegral_openBox_mul_coord hL hH f g (by fun_prop) (by fun_prop)]
  by_cases hm : m₁ = m₂
  · dsimp [g]; rw [integral_cos_mul_cos_eq_zero hH (fun hn ↦ hne (Prod.ext hm hn)), mul_zero]
  · dsimp [f]; rw [integral_cos_mul_cos_eq_zero hL hm, zero_mul]

/-- **Exact squared `L²((0, L) × (0, H))` norm of
`Papers.arxiv_2508_15343.cavityPressureMode`.** -/
theorem setIntegral_sq_cavityPressureMode {L H : ℝ} (hL : 0 < L) (hH : 0 < H) (m n : ℕ) :
    ∫ x in (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set _), cavityPressureMode L H m n x ^ 2 =
      (if m = 0 then L else L / 2) * (if n = 0 then H else H / 2) := by
  let f : ℝ → ℝ := fun s ↦ Real.cos ((m : ℝ) * π * s / L) ^ 2
  let g : ℝ → ℝ := fun t ↦ Real.cos ((n : ℝ) * π * t / H) ^ 2
  have hrew : (fun x : EuclideanSpace ℝ (Fin 2) ↦ cavityPressureMode L H m n x ^ 2) =
      fun x ↦ f (x 0) * g (x 1) := by ext x; simp only [cavityPressureMode_apply, mul_pow, f, g]
  rw [hrew, setIntegral_openBox_mul_coord hL hH f g (by fun_prop) (by fun_prop)]
  dsimp [f, g]; rw [integral_cos_sq hL m, integral_cos_sq hH n]

/-- **Zero spatial mean of non-constant acoustic modes** (`(m, n) ≠ (0, 0)`). -/
theorem setIntegral_cavityPressureMode_eq_zero {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    {m n : ℕ} (hne : (m, n) ≠ (0, 0)) :
    ∫ x in (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set _), cavityPressureMode L H m n x = 0 := by
  simpa using setIntegral_cavityPressureMode_mul_eq_zero hL hH (m₂ := 0) (n₂ := 0) hne

private lemma contDiff_one_fderiv_apply {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 2 u) (w : EuclideanSpace ℝ (Fin 2)) : ContDiff ℝ 1 (fun x ↦ fderiv ℝ u x w) :=
  (ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp (hu.fderiv_right (m := 1) (by norm_num))
private lemma continuous_fderiv_fderiv_apply {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 2 u) (w : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y w) x w) :=
  ((ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp
    ((contDiff_one_fderiv_apply hu w).fderiv_right (m := 0) (by norm_num))).continuous
private lemma slice_ibp_zero_bdry {u v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (p₀ e : EuclideanSpace ℝ (Fin 2)) (a : ℝ)
    (h0 : fderiv ℝ u (p₀ + (0 : ℝ) • e) e = 0) (ha : fderiv ℝ u (p₀ + a • e) e = 0) :
    ∫ s in (0 : ℝ)..a, -(fderiv ℝ (fun y ↦ fderiv ℝ u y e) (p₀ + s • e) e * v (p₀ + s • e)) =
      ∫ s in (0 : ℝ)..a, fderiv ℝ u (p₀ + s • e) e * fderiv ℝ v (p₀ + s • e) e := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ p₀ + s • e
  have hγ_smooth : ContDiff ℝ 1 γ := by dsimp [γ]; fun_prop
  have hγ_deriv : ∀ s, HasDerivAt γ e s := fun s ↦ by
    simpa [γ] using ((hasDerivAt_id s).smul_const e).const_add p₀
  have hu1 := contDiff_one_fderiv_apply hu e; have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  let f : ℝ → ℝ := fun s ↦ fderiv ℝ u (γ s) e; let g : ℝ → ℝ := fun s ↦ v (γ s)
  have hf_c1 : ContDiff ℝ 1 f := hu1.comp hγ_smooth
  have hg_c1 : ContDiff ℝ 1 g := hv1.comp hγ_smooth
  have hf_d : ∀ s, deriv f s = fderiv ℝ (fun y ↦ fderiv ℝ u y e) (γ s) e := fun s ↦
    ((hu1.differentiable one_ne_zero (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)).deriv
  have hg_d : ∀ s, deriv g s = fderiv ℝ v (γ s) e := fun s ↦
    ((hv1.differentiable one_ne_zero (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)).deriv
  have hftc : ∫ s in (0 : ℝ)..a, (deriv f s * g s + f s * deriv g s) = f a * g a - f 0 * g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ f s * g s)
      (fun s _ ↦ (hf_c1.differentiable one_ne_zero s).hasDerivAt.mul
        (hg_c1.differentiable one_ne_zero s).hasDerivAt)
      ((by fun_prop : Continuous fun s ↦ deriv f s * g s + f s * deriv g s).intervalIntegrable 0 a)
  rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun s ↦ deriv f s * g s).intervalIntegrable 0 a)
      ((by fun_prop : Continuous fun s ↦ f s * deriv g s).intervalIntegrable 0 a)] at hftc
  have hbdry : f a * g a - f 0 * g 0 = 0 := by
    dsimp [f, γ]; rw [ha, h0, zero_mul, zero_mul, sub_self]
  simp_rw [hf_d, hg_d] at hftc; rw [intervalIntegral.integral_neg]
  dsimp [f, g, γ] at hftc hbdry ⊢; linarith
/-- **Rectangular Neumann Green first identity** (`∫ (-Δ u) v = ∫ (∂_x u ∂_x v + ∂_y u ∂_y v)`). -/
theorem rectNeumann_green_first {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    {u v : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hu_bc : IsRectRigidWallNeumannBC L H u) :
    ∫ x in (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set _), (-Δ u x) * v x =
      ∫ x in (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set _),
        (fderiv ℝ u x planarBasisX * fderiv ℝ v x planarBasisX +
          fderiv ℝ u x planarBasisY * fderiv ℝ v x planarBasisY) := by
  obtain ⟨huX_bc, huY_bc⟩ := isRectRigidWallNeumannBC_iff_fderiv.mp hu_bc
  have hduX : Continuous (fun x ↦ -(fderiv ℝ (fun y ↦ fderiv ℝ u y planarBasisX) x planarBasisX *
      v x)) := ((continuous_fderiv_fderiv_apply hu planarBasisX).mul hv.continuous).neg
  have hduY : Continuous (fun x ↦ -(fderiv ℝ (fun y ↦ fderiv ℝ u y planarBasisY) x planarBasisY *
      v x)) := ((continuous_fderiv_fderiv_apply hu planarBasisY).mul hv.continuous).neg
  have hgvX : Continuous (fun x ↦ fderiv ℝ u x planarBasisX * fderiv ℝ v x planarBasisX) :=
    (contDiff_one_fderiv_apply hu planarBasisX).continuous.mul
      (contDiff_one_fderiv_apply hv planarBasisX).continuous
  have hgvY : Continuous (fun x ↦ fderiv ℝ u x planarBasisY * fderiv ℝ v x planarBasisY) :=
    (contDiff_one_fderiv_apply hu planarBasisY).continuous.mul
      (contDiff_one_fderiv_apply hv planarBasisY).continuous
  have hsplit : ∀ x, (-Δ u x) * v x =
      -(fderiv ℝ (fun y ↦ fderiv ℝ u y planarBasisX) x planarBasisX * v x) +
        -(fderiv ℝ (fun y ↦ fderiv ℝ u y planarBasisY) x planarBasisY * v x) := fun x ↦ by
    rw [laplacian_planar_eq_add_directional
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)]; ring
  simp_rw [hsplit]
  rw [integral_add (integrableOn_openBox_of_continuous hduX)
      (integrableOn_openBox_of_continuous hduY),
    integral_add (integrableOn_openBox_of_continuous hgvX)
      (integrableOn_openBox_of_continuous hgvY)]; congr 1
  · rw [setIntegral_openBox_eq_iterated_symm hL hH hduX,
      setIntegral_openBox_eq_iterated_symm hL hH hgvX]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp_rw [fun s : ℝ ↦ (toLp_pair_eq_smul_add s t).trans (add_comm _ _)]
    exact slice_ibp_zero_bdry hu hv (t • planarBasisY) planarBasisX L
      (huX_bc _ (Or.inl (by simp))) (huX_bc _ (Or.inr (by simp)))
  · rw [setIntegral_openBox_eq_iterated hL hH hduY, setIntegral_openBox_eq_iterated hL hH hgvY]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_; simp_rw [toLp_pair_eq_smul_add]
    exact slice_ibp_zero_bdry hu hv (s • planarBasisX) planarBasisY H
      (huY_bc _ (Or.inl (by simp))) (huY_bc _ (Or.inr (by simp)))
/-- **Neumann Laplacian `L²((0, L) × (0, H))` symmetry** under `IsRectRigidWallNeumannBC L H`. -/
theorem rectNeumann_laplacian_symm {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    {u v : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hu_bc : IsRectRigidWallNeumannBC L H u) (hv_bc : IsRectRigidWallNeumannBC L H v) :
    ∫ x in (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set _), (-Δ u x) * v x =
      ∫ x in (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set _), u x * (-Δ v x) := by
  rw [rectNeumann_green_first hL hH hu hv hu_bc,
    show (fun x ↦ u x * (-Δ v x)) = fun x ↦ (-Δ v x) * u x from funext fun x ↦ mul_comm _ _,
    rectNeumann_green_first hL hH hv hu hv_bc]
  exact setIntegral_congr_fun (TauCeti.PDE.openBox ![0, 0] ![L, H]).isOpen.measurableSet
    fun _ _ ↦ by ring
/-- **`L²((0, L) × (0, H))` orthogonality of `C²` Neumann eigenfunctions** with `lam₁ ≠ lam₂`. -/
theorem rectNeumann_eigenfunction_orthogonal {L H lam₁ lam₂ : ℝ} (hL : 0 < L) (hH : 0 < H)
    {u v : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hu_bc : IsRectRigidWallNeumannBC L H u) (hv_bc : IsRectRigidWallNeumannBC L H v)
    (hu_eig : ∀ x ∈ (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set _), -Δ u x = lam₁ * u x)
    (hv_eig : ∀ x ∈ (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set _), -Δ v x = lam₂ * v x)
    (hne : lam₁ ≠ lam₂) :
    ∫ x in (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set _), u x * v x = 0 := by
  have hmeas := (TauCeti.PDE.openBox ![0, 0] ![L, H]).isOpen.measurableSet
  have hsymm := rectNeumann_laplacian_symm hL hH hu hv hu_bc hv_bc
  have h1 : ∫ x in rectBox L H, (-Δ u x) * v x = lam₁ * ∫ x in rectBox L H, u x * v x := by
    rw [setIntegral_congr_fun hmeas (g := fun x ↦ lam₁ * (u x * v x))
      (fun x hx ↦ by dsimp only; rw [hu_eig x hx, mul_assoc]), integral_const_mul]
  have h2 : ∫ x in rectBox L H, u x * (-Δ v x) = lam₂ * ∫ x in rectBox L H, u x * v x := by
    rw [setIntegral_congr_fun hmeas (g := fun x ↦ lam₂ * (u x * v x))
      (fun x hx ↦ by dsimp only; rw [hv_eig x hx]; ring), integral_const_mul]
  rw [h1, h2] at hsymm
  exact (mul_eq_zero.mp (by linear_combination hsymm :
    (lam₁ - lam₂) * ∫ x in rectBox L H, u x * v x = 0)).resolve_left (sub_ne_zero.mpr hne)
private lemma setIntegral_openBox_pos_of_continuous_nonneg {L H : ℝ}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg_cont : Continuous g) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hpos : ∃ x ∈ rectBox L H, g x ≠ 0) : 0 < ∫ x in rectBox L H, g x := by
  obtain ⟨x₀, hx₀, hgx₀⟩ := hpos
  rw [integral_pos_iff_support_of_nonneg hg_nonneg (integrableOn_openBox_of_continuous hg_cont),
    Measure.restrict_apply (measurableSet_support hg_cont.measurable)]
  exact (hg_cont.isOpen_support.inter
    (TauCeti.PDE.openBox ![0, 0] ![L, H]).isOpen).measure_pos volume ⟨x₀, hgx₀, hx₀⟩
/-- **Non-negativity of rectangular Neumann Laplacian eigenvalues** (`0 ≤ lam`). -/
theorem rectNeumann_eigenvalue_nonneg {L H lam : ℝ} (hL : 0 < L) (hH : 0 < H)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u)
    (hu_bc : IsRectRigidWallNeumannBC L H u)
    (hnz : ∃ x ∈ (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set _), u x ≠ 0)
    (heig : ∀ x ∈ (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set _), -Δ u x = lam * u x) :
    0 ≤ lam := by
  have hmeas := (TauCeti.PDE.openBox ![0, 0] ![L, H]).isOpen.measurableSet
  have hgreen := rectNeumann_green_first hL hH hu hu hu_bc
  have heq : ∫ x in rectBox L H, (-Δ u x) * u x = lam * ∫ x in rectBox L H, u x ^ 2 := by
    rw [setIntegral_congr_fun hmeas (g := fun x ↦ lam * u x ^ 2)
      (fun x hx ↦ by dsimp only; rw [heig x hx]; ring), integral_const_mul]
  have hquad : 0 ≤ ∫ x in rectBox L H, (fderiv ℝ u x planarBasisX * fderiv ℝ u x planarBasisX +
      fderiv ℝ u x planarBasisY * fderiv ℝ u x planarBasisY) :=
    integral_nonneg fun _ ↦ add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hu2_pos : 0 < ∫ x in rectBox L H, u x ^ 2 :=
    setIntegral_openBox_pos_of_continuous_nonneg (hu.continuous.pow 2) (fun x ↦ sq_nonneg (u x))
      (let ⟨x₀, hx₀, hux₀⟩ := hnz; ⟨x₀, hx₀, pow_ne_zero 2 hux₀⟩)
  exact nonneg_of_mul_nonneg_left (heq ▸ hgreen ▸ hquad) hu2_pos
/-- **Zero-eigenvalue gradient vanishing on `(0, L) × (0, H)`** for `C²` Neumann modes. -/
theorem rectNeumann_fderiv_eq_zero_of_eigenvalue_zero {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u)
    (hu_bc : IsRectRigidWallNeumannBC L H u)
    (heig : ∀ x ∈ (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set _), -Δ u x = 0) :
    ∀ x ∈ (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set _), fderiv ℝ u x = 0 := by
  have hmeas := (TauCeti.PDE.openBox ![0, 0] ![L, H]).isOpen.measurableSet
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    fderiv ℝ u x planarBasisX * fderiv ℝ u x planarBasisX +
      fderiv ℝ u x planarBasisY * fderiv ℝ u x planarBasisY
  have hg_cont : Continuous g :=
    ((contDiff_one_fderiv_apply hu planarBasisX).continuous.mul
      (contDiff_one_fderiv_apply hu planarBasisX).continuous).add
      ((contDiff_one_fderiv_apply hu planarBasisY).continuous.mul
        (contDiff_one_fderiv_apply hu planarBasisY).continuous)
  have hg_int_zero : ∫ x in rectBox L H, g x = 0 := by
    rw [← rectNeumann_green_first hL hH hu hu hu_bc,
      setIntegral_congr_fun hmeas (g := fun _ ↦ (0 : ℝ))
        (fun x hx ↦ by dsimp only; rw [heig x hx, zero_mul]), integral_zero]
  intro x hx
  have hgx0 : g x = 0 := by
    by_contra hne; linarith [setIntegral_openBox_pos_of_continuous_nonneg hg_cont
      (fun _ ↦ add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) ⟨x, hx, hne⟩]
  have hdX : fderiv ℝ u x planarBasisX = 0 := mul_self_eq_zero.mp (le_antisymm
    (by linarith [mul_self_nonneg (fderiv ℝ u x planarBasisY), hgx0]) (mul_self_nonneg _))
  have hdY : fderiv ℝ u x planarBasisY = 0 := mul_self_eq_zero.mp (le_antisymm
    (by linarith [mul_self_nonneg (fderiv ℝ u x planarBasisX), hgx0]) (mul_self_nonneg _))
  ext w; have hw : w = w 0 • planarBasisX + w 1 • planarBasisY := by ext i; fin_cases i <;> simp
  rw [hw, map_add, map_smul, map_smul, hdX, hdY, smul_zero, smul_zero, add_zero, zero_apply]
/-- **Constancy of zero-eigenvalue Neumann modes on `(0, L) × (0, H)`**, explaining why
`(m, n) = (0, 0)` is the unique zero-frequency constant mode excluded from the cavity spectrum. -/
theorem rectNeumann_const_of_eigenvalue_zero {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u)
    (hu_bc : IsRectRigidWallNeumannBC L H u)
    (heig : ∀ x ∈ (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set _), -Δ u x = 0) :
    ∀ x ∈ (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set _),
      ∀ y ∈ (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set _), u x = u y := by
  have hΩ_open : IsOpen (rectBox L H) := (TauCeti.PDE.openBox ![0, 0] ![L, H]).isOpen
  have hΩ_conv : Convex ℝ (rectBox L H) := fun x hx y hy a b ha hb hab ↦ by
    dsimp only [rectBox] at hx hy ⊢; rw [TauCeti.PDE.coe_openBox, Set.mem_ofPred_eq] at hx hy ⊢
    exact fun i ↦ (convex_Ioo ((![0, 0] : Fin 2 → ℝ) i) ((![L, H] : Fin 2 → ℝ) i))
      (hx i) (hy i) ha hb hab
  have hf0 := rectNeumann_fderiv_eq_zero_of_eigenvalue_zero hL hH hu hu_bc heig
  intro x hx y hy
  exact hΩ_conv.is_const_of_fderivWithin_eq_zero
    (hu.differentiable (by norm_num)).differentiableOn
    (fun z hz ↦ by
      rw [fderivWithin_eq_fderiv (hΩ_open.uniqueDiffWithinAt hz)
        (hu.differentiable (by norm_num) z)]; exact hf0 z hz) hx hy
end OrthogonalityAndGreen

/-! ### 4. 1D and 2D Tensor-Product Bernstein Neumann Boundary-Nullspace Matrices -/
section NeumannBernsteinNullspace
/-- **1D homogeneous Neumann endpoint characterization (`u'(0) = 0 ∧ u'(L) = 0`)** (`2 ≤ n`). -/
theorem neumann_scaledBernstein_iff {L : ℝ} (hL : L ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    (β : Fin (n + 1) → ℝ) :
    (deriv (fun x ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval x) 0 = 0 ∧
      deriv (fun x ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval x) L = 0) ↔
      β ⟨1, by omega⟩ = β ⟨0, by omega⟩ ∧ β ⟨n, by omega⟩ = β ⟨n - 1, by omega⟩ := by
  have hn1 : 1 ≤ n := by omega
  have hscale : (n : ℝ) * L⁻¹ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (inv_ne_zero hL)
  rw [deriv_sum_eval_scaledBernsteinPoly_zero L hn1,
    deriv_sum_eval_scaledBernsteinPoly_right hL hn1]
  simp only [mul_eq_zero, hscale, false_or, sub_eq_zero]
/-- 1D boundary-nullspace basis matrix `Tb ∈ ℝ^{(n+1) × (n-1)}` enforcing `u'(0) = u'(L) = 0`:
column `0` sets rows `0` and `1` to `1`, column `n - 2` sets rows `n - 1` and `n` to `1`, and
intermediate columns `0 < j < n - 2` set row `j + 1` to `1`. -/
def neumannBernsteinNullMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n - 1)) ℝ :=
  Matrix.of fun i j ↦
    if (i.val = 0 ∧ j.val = 0) ∨ i.val = j.val + 1 ∨ (i.val = n ∧ j.val = n - 2) then 1 else 0
/-- Definitional expansion of `Papers.arxiv_2508_15343.neumannBernsteinNullMatrix`. -/
theorem neumannBernsteinNullMatrix_def (n : ℕ) : neumannBernsteinNullMatrix n = Matrix.of fun i j ↦
    if (i.val = 0 ∧ j.val = 0) ∨ i.val = j.val + 1 ∨ (i.val = n ∧ j.val = n - 2) then 1
    else 0 := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2508_15343.neumannBernsteinNullMatrix`. -/
@[simp, grind =] theorem neumannBernsteinNullMatrix_apply (n : ℕ) (i : Fin (n + 1))
    (j : Fin (n - 1)) : neumannBernsteinNullMatrix n i j =
      if (i.val = 0 ∧ j.val = 0) ∨ i.val = j.val + 1 ∨ (i.val = n ∧ j.val = n - 2) then 1
      else 0 := by rfl

private lemma neumannBernsteinNullMatrix_mulVec_eq {n : ℕ} (y : Fin (n - 1) → ℝ)
    (i : Fin (n + 1)) (j : Fin (n - 1))
    (hij : (i.val = 0 ∧ j.val = 0) ∨ i.val = j.val + 1 ∨ (i.val = n ∧ j.val = n - 2))
    (hother : ∀ k : Fin (n - 1), k ≠ j →
      ¬((i.val = 0 ∧ k.val = 0) ∨ i.val = k.val + 1 ∨ (i.val = n ∧ k.val = n - 2))) :
    (neumannBernsteinNullMatrix n *ᵥ y) i = y j := by
  rw [mulVec, dotProduct, Finset.sum_eq_single j]
  · rw [neumannBernsteinNullMatrix_apply, ite_eq_left hij, one_mul]
  · intro k _ hkj; rw [neumannBernsteinNullMatrix_apply, ite_eq_right (hother k hkj), zero_mul]
  · intro habs; exact absurd (Finset.mem_univ _) habs

private lemma neumannBernsteinNullMatrix_mulVec_succ {n : ℕ} (y : Fin (n - 1) → ℝ)
    (j : Fin (n - 1)) :
    (neumannBernsteinNullMatrix n *ᵥ y) ⟨j.val + 1, by have := j.isLt; omega⟩ = y j :=
  neumannBernsteinNullMatrix_mulVec_eq y ⟨j.val + 1, by have := j.isLt; omega⟩ j (by dsimp; omega)
    fun k hk ↦ by have := j.isLt; have := Fin.val_ne_of_ne hk; dsimp; omega

private lemma neumannBernsteinNullMatrix_mulVec_zero_row {n : ℕ} (hn : 2 ≤ n)
    (y : Fin (n - 1) → ℝ) : (neumannBernsteinNullMatrix n *ᵥ y) ⟨0, by omega⟩ = y ⟨0, by omega⟩ :=
  neumannBernsteinNullMatrix_mulVec_eq y ⟨0, by omega⟩ ⟨0, by omega⟩ (by dsimp; omega)
    fun k hk ↦ by have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h); dsimp; omega

private lemma neumannBernsteinNullMatrix_mulVec_last_row {n : ℕ} (hn : 2 ≤ n)
    (y : Fin (n - 1) → ℝ) :
    (neumannBernsteinNullMatrix n *ᵥ y) ⟨n, by omega⟩ = y ⟨n - 2, by omega⟩ :=
  neumannBernsteinNullMatrix_mulVec_eq y ⟨n, by omega⟩ ⟨n - 2, by omega⟩ (by dsimp; omega)
    fun k hk ↦ by have := k.isLt; have hkne : k.val ≠ n - 2 := fun h ↦ hk (Fin.ext h); dsimp; omega

/-- Full column rank (`Function.Injective mulVec`) of
`Papers.arxiv_2508_15343.neumannBernsteinNullMatrix`. -/
theorem injective_neumannBernsteinNullMatrix_mulVec (n : ℕ) :
    Function.Injective (neumannBernsteinNullMatrix n).mulVec := by
  intro y₁ y₂ hy; ext j
  have hrow := congrFun hy ⟨j.val + 1, by have := j.isLt; omega⟩
  rwa [neumannBernsteinNullMatrix_mulVec_succ, neumannBernsteinNullMatrix_mulVec_succ] at hrow

/-- Endpoint derivative vanishing (`u'(0) = 0 ∧ u'(L) = 0`) for `neumannBernsteinNullMatrix`. -/
theorem neumannBernsteinNullMatrix_endpoints {L : ℝ} (hL : L ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    (y : Fin (n - 1) → ℝ) :
    deriv (fun x ↦ ∑ k : Fin (n + 1),
        (neumannBernsteinNullMatrix n *ᵥ y) k * (scaledBernsteinPoly L n k).eval x) 0 = 0 ∧
      deriv (fun x ↦ ∑ k : Fin (n + 1),
        (neumannBernsteinNullMatrix n *ᵥ y) k * (scaledBernsteinPoly L n k).eval x) L = 0 := by
  rw [neumann_scaledBernstein_iff hL hn]
  refine ⟨(neumannBernsteinNullMatrix_mulVec_succ y ⟨0, by omega⟩).trans
      (neumannBernsteinNullMatrix_mulVec_zero_row hn y).symm, ?_⟩
  have hprev := neumannBernsteinNullMatrix_mulVec_succ y ⟨n - 2, by omega⟩
  have hidx : (⟨(n - 2) + 1, by omega⟩ : Fin (n + 1)) = ⟨n - 1, by omega⟩ := by ext; dsimp; omega
  rw [hidx] at hprev; exact (neumannBernsteinNullMatrix_mulVec_last_row hn y).trans hprev.symm

/-- **Exact 1D Neumann nullspace characterization** (`2 ≤ n`, `L ≠ 0`). -/
theorem exists_neumannBernsteinNullMatrix_mulVec_iff {L : ℝ} (hL : L ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    (β : Fin (n + 1) → ℝ) :
    (∃ y : Fin (n - 1) → ℝ, neumannBernsteinNullMatrix n *ᵥ y = β) ↔
      deriv (fun x ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval x) 0 = 0 ∧
        deriv (fun x ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval x) L = 0 := by
  refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ neumannBernsteinNullMatrix_endpoints hL hn y, fun hderiv ↦ ?_⟩
  obtain ⟨h01, hn1⟩ := (neumann_scaledBernstein_iff hL hn β).mp hderiv
  refine ⟨fun j ↦ β ⟨j.val + 1, by have := j.isLt; omega⟩, funext fun i ↦ ?_⟩
  by_cases hi0 : i.val = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, neumannBernsteinNullMatrix_mulVec_zero_row hn]
    exact h01
  · by_cases hin : i.val = n
    · rw [show i = ⟨n, by omega⟩ from Fin.ext hin, neumannBernsteinNullMatrix_mulVec_last_row hn]
      dsimp only
      rw [show (⟨(n - 2) + 1, by omega⟩ : Fin (n + 1)) = ⟨n - 1, by omega⟩ by ext; dsimp; omega]
      exact hn1.symm
    · have hi_lt := i.isLt; let j : Fin (n - 1) := ⟨i.val - 1, by omega⟩
      rw [show i = ⟨j.val + 1, by omega⟩ by ext; dsimp [j]; omega,
        neumannBernsteinNullMatrix_mulVec_succ]

/-- Positive definiteness of the 1D homogeneous-Neumann reduced Bernstein Gram matrix. -/
theorem posDef_neumannBernsteinReducedGram {L : ℝ} (hL : L ≠ 0) {n Nx : ℕ} (hNx : n < Nx)
    {xInt : Fin Nx → ℝ} (hx : Function.Injective xInt) :
    ((neumannBernsteinNullMatrix n)ᵀ * (bernsteinCollocationMatrix L n xInt)ᵀ *
      bernsteinCollocationMatrix L n xInt * neumannBernsteinNullMatrix n).PosDef :=
  posDef_bernsteinReducedGram hL hNx hx (injective_neumannBernsteinNullMatrix_mulVec n)

/-- Kronecker-factored 2D boundary-nullspace matrix `Tb_{2D} = Tb_x ⊗ Tb_y` on `[0, L] × [0, H]`. -/
def neumannRectBernsteinNullMatrix (nx ny : ℕ) :
    Matrix (Fin (nx + 1) × Fin (ny + 1)) (Fin (nx - 1) × Fin (ny - 1)) ℝ :=
  Matrix.of fun p q ↦
    neumannBernsteinNullMatrix nx p.1 q.1 * neumannBernsteinNullMatrix ny p.2 q.2

/-- Definitional expansion of `Papers.arxiv_2508_15343.neumannRectBernsteinNullMatrix`. -/
theorem neumannRectBernsteinNullMatrix_def (nx ny : ℕ) : neumannRectBernsteinNullMatrix nx ny =
    Matrix.of fun p q ↦
      neumannBernsteinNullMatrix nx p.1 q.1 * neumannBernsteinNullMatrix ny p.2 q.2 := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2508_15343.neumannRectBernsteinNullMatrix`. -/
@[simp, grind =] theorem neumannRectBernsteinNullMatrix_apply (nx ny : ℕ)
    (p : Fin (nx + 1) × Fin (ny + 1)) (q : Fin (nx - 1) × Fin (ny - 1)) :
    neumannRectBernsteinNullMatrix nx ny p q =
      neumannBernsteinNullMatrix nx p.1 q.1 * neumannBernsteinNullMatrix ny p.2 q.2 := by rfl

private lemma neumannRectBernsteinNullMatrix_mulVec_factor (nx ny : ℕ)
    (y : Fin (nx - 1) × Fin (ny - 1) → ℝ) (px : Fin (nx + 1)) (py : Fin (ny + 1)) :
    (neumannRectBernsteinNullMatrix nx ny *ᵥ y) (px, py) =
      (neumannBernsteinNullMatrix nx *ᵥ fun qx ↦
        (neumannBernsteinNullMatrix ny *ᵥ fun qy ↦ y (qx, qy)) py) px := by
  simp only [mulVec, dotProduct, neumannRectBernsteinNullMatrix_apply]; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun qx _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Full column rank (`Function.Injective mulVec`) of
`Papers.arxiv_2508_15343.neumannRectBernsteinNullMatrix`. -/
theorem injective_neumannRectBernsteinNullMatrix_mulVec (nx ny : ℕ) :
    Function.Injective (neumannRectBernsteinNullMatrix nx ny).mulVec := by
  intro y₁ y₂ hy; ext ⟨qx, qy⟩
  have hrow := congrFun hy
    (⟨qx.val + 1, by have := qx.isLt; omega⟩, ⟨qy.val + 1, by have := qy.isLt; omega⟩)
  rw [neumannRectBernsteinNullMatrix_mulVec_factor, neumannRectBernsteinNullMatrix_mulVec_factor,
    neumannBernsteinNullMatrix_mulVec_succ, neumannBernsteinNullMatrix_mulVec_succ,
    neumannBernsteinNullMatrix_mulVec_succ, neumannBernsteinNullMatrix_mulVec_succ] at hrow
  exact hrow
private lemma sum_kronecker_factor {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [Fintype α₂]
    [Fintype β₁] [Fintype β₂] (tx : α₁ → α₂ → ℝ) (ty : β₁ → β₂ → ℝ)
    (y : α₂ × β₂ → ℝ) (u : α₁ → ℝ) (v : β₁ → ℝ) :
    (∑ idx : α₁ × β₁,
      (∑ q : α₂ × β₂, tx idx.1 q.1 * ty idx.2 q.2 * y q) * (u idx.1 * v idx.2)) =
      ∑ i : α₁,
        (∑ qx : α₂, tx i qx * ∑ j : β₁, (∑ qy : β₂, ty j qy * y (qx, qy)) * v j) * u i := by
  simp_rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma fderiv_eq_deriv_along {P : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hP : Differentiable ℝ P) (x e : EuclideanSpace ℝ (Fin 2)) (s₀ : ℝ) (g : ℝ → ℝ)
    (hcongr : ∀ s : ℝ, P (x + (s - s₀) • e) = g s) : fderiv ℝ P x e = deriv g s₀ := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + (s - s₀) • e) e s₀ := by
    simpa using (((hasDerivAt_id s₀).sub_const s₀).smul_const e).const_add x
  rw [← funext hcongr]
  exact (HasFDerivAt.comp_hasDerivAt_of_eq s₀ (hP x).hasFDerivAt hline (by simp)).deriv.symm

/-- **Exact four-wall rigid-wall Neumann boundary satisfaction for the 2D Bernstein nullspace**
(`2 ≤ nx`, `2 ≤ ny`, `L ≠ 0`, `H ≠ 0`). -/
theorem isRectRigidWallNeumannBC_neumannRectBernsteinNullMatrix {L H : ℝ} (hL : L ≠ 0)
    (hH : H ≠ 0) {nx ny : ℕ} (hnx : 2 ≤ nx) (hny : 2 ≤ ny)
    (y : Fin (nx - 1) × Fin (ny - 1) → ℝ) :
    IsRectRigidWallNeumannBC L H
      (fun x ↦ ∑ idx : Fin (nx + 1) × Fin (ny + 1),
        (neumannRectBernsteinNullMatrix nx ny *ᵥ y) idx * rectBernsteinBasis L H nx ny idx x) := by
  let P : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ∑ idx : Fin (nx + 1) × Fin (ny + 1),
    (neumannRectBernsteinNullMatrix nx ny *ᵥ y) idx * rectBernsteinBasis L H nx ny idx x
  have hP_diff : Differentiable ℝ P :=
    (ContDiff.sum (s := Finset.univ) fun idx _ ↦
      contDiff_const.mul (contDiff_rectBernsteinBasis L H nx ny idx)).differentiable (by simp)
  let cX : ℝ → Fin (nx - 1) → ℝ := fun t qx ↦ ∑ ky : Fin (ny + 1),
    (neumannBernsteinNullMatrix ny *ᵥ fun qy ↦ y (qx, qy)) ky * (scaledBernsteinPoly H ny ky).eval t
  let cY : ℝ → Fin (ny - 1) → ℝ := fun s qy ↦ ∑ kx : Fin (nx + 1),
    (neumannBernsteinNullMatrix nx *ᵥ fun qx ↦ y (qx, qy)) kx * (scaledBernsteinPoly L nx kx).eval s
  have hPX : ∀ x : EuclideanSpace ℝ (Fin 2), P x = ∑ kx : Fin (nx + 1),
      (neumannBernsteinNullMatrix nx *ᵥ cX (x 1)) kx * (scaledBernsteinPoly L nx kx).eval (x 0) :=
    fun x ↦ by
      simpa only [P, cX, rectBernsteinBasis_def, mulVec, dotProduct,
        neumannRectBernsteinNullMatrix_apply] using
        sum_kronecker_factor (fun i qx ↦ neumannBernsteinNullMatrix nx i qx)
          (fun j qy ↦ neumannBernsteinNullMatrix ny j qy) y
          (fun i ↦ (scaledBernsteinPoly L nx i).eval (x 0))
          (fun j ↦ (scaledBernsteinPoly H ny j).eval (x 1))
  have hPY : ∀ x : EuclideanSpace ℝ (Fin 2), P x = ∑ ky : Fin (ny + 1),
      (neumannBernsteinNullMatrix ny *ᵥ cY (x 0)) ky * (scaledBernsteinPoly H ny ky).eval (x 1) :=
    fun x ↦ by
      have hswap : P x = ∑ idx : Fin (ny + 1) × Fin (nx + 1),
          (∑ q : Fin (ny - 1) × Fin (nx - 1),
            neumannBernsteinNullMatrix ny idx.1 q.1 * neumannBernsteinNullMatrix nx idx.2 q.2 *
              y (q.2, q.1)) *
          ((scaledBernsteinPoly H ny idx.1).eval (x 1) *
            (scaledBernsteinPoly L nx idx.2).eval (x 0)) := by
        dsimp only [P]
        simp_rw [rectBernsteinBasis_def, mulVec, dotProduct, neumannRectBernsteinNullMatrix_apply]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun ky _ ↦ Finset.sum_congr rfl fun kx _ ↦ ?_
        rw [mul_comm ((scaledBernsteinPoly L nx kx).eval (x 0))]; congr 1
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hswap]
      exact sum_kronecker_factor (fun j qy ↦ neumannBernsteinNullMatrix ny j qy)
        (fun i qx ↦ neumannBernsteinNullMatrix nx i qx) (fun q ↦ y (q.2, q.1))
        (fun j ↦ (scaledBernsteinPoly H ny j).eval (x 1))
        (fun i ↦ (scaledBernsteinPoly L nx i).eval (x 0))
  rw [isRectRigidWallNeumannBC_iff_fderiv]; refine ⟨fun x hx ↦ ?_, fun x hy ↦ ?_⟩
  · rw [fderiv_eq_deriv_along hP_diff x planarBasisX (x 0) (fun s ↦ ∑ kx : Fin (nx + 1),
        (neumannBernsteinNullMatrix nx *ᵥ cX (x 1)) kx * (scaledBernsteinPoly L nx kx).eval s)
      (fun s ↦ by rw [hPX]; simp)]
    have hend := neumannBernsteinNullMatrix_endpoints hL hnx (cX (x 1))
    rcases hx with hx0 | hxL <;> [rw [hx0]; rw [hxL]] <;> [exact hend.1; exact hend.2]
  · rw [fderiv_eq_deriv_along hP_diff x planarBasisY (x 1) (fun t ↦ ∑ ky : Fin (ny + 1),
        (neumannBernsteinNullMatrix ny *ᵥ cY (x 0)) ky * (scaledBernsteinPoly H ny ky).eval t)
      (fun t ↦ by rw [hPY]; simp)]
    have hend := neumannBernsteinNullMatrix_endpoints hH hny (cY (x 0))
    rcases hy with hy0 | hyH <;> [rw [hy0]; rw [hyH]] <;> [exact hend.1; exact hend.2]

/-- Reduced Neumann Bernstein dimension `(13 - 1) × (13 - 1) = 144` for degree `(13, 13)`. -/
theorem neumannRectBernstein_card_thirteen : Fintype.card (Fin (13 - 1) × Fin (13 - 1)) = 144 := by
  simp

/-- **Positive definiteness of the 2D Neumann-reduced Bernstein collocation Gram matrix** on an
oversampled Cartesian grid (`L ≠ 0`, `H ≠ 0`, `nx < Mx`, `ny < My`, injective `xGrid` and `yGrid`),
directly covering `nx = ny = 13`, `Mx = 500`, `My = 3000`. -/
theorem posDef_neumannRectBernsteinReducedGram {L H : ℝ} (hL : L ≠ 0) (hH : H ≠ 0)
    {nx ny Mx My : ℕ} (hMx : nx < Mx) (hMy : ny < My) {xGrid : Fin Mx → ℝ} {yGrid : Fin My → ℝ}
    (hx : Function.Injective xGrid) (hy : Function.Injective yGrid) :
    ((neumannRectBernsteinNullMatrix nx ny)ᵀ *
      (rectBernsteinCollocationMatrix L H nx ny xGrid yGrid)ᵀ *
      rectBernsteinCollocationMatrix L H nx ny xGrid yGrid *
      neumannRectBernsteinNullMatrix nx ny).PosDef := by
  let M := rectBernsteinCollocationMatrix L H nx ny xGrid yGrid *
    neumannRectBernsteinNullMatrix nx ny
  have hM_inj : Function.Injective M.mulVec := fun y₁ y₂ h ↦ by
    rw [← mulVec_mulVec, ← mulVec_mulVec] at h
    exact injective_neumannRectBernsteinNullMatrix_mulVec nx ny
      (injective_rectBernsteinCollocationMatrix_mulVec hL hH hMx hMy hx hy h)
  have hpd : (Mᵀ * M).PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
    (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose])
    fun v hv ↦ by
      have hMv : M *ᵥ v ≠ 0 := fun h0 ↦ hv (hM_inj (by rwa [mulVec_zero]))
      obtain ⟨p, hp⟩ := Function.ne_iff.mp hMv
      rw [show star v ⬝ᵥ ((Mᵀ * M) *ᵥ v) = ∑ q, (M *ᵥ v) q * (M *ᵥ v) q by
        rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; rfl]
      exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
        ⟨p, Finset.mem_univ p, mul_self_pos.mpr hp⟩
  simpa only [M, transpose_mul, Matrix.mul_assoc] using hpd
end NeumannBernsteinNullspace

end Papers.arxiv_2508_15343
