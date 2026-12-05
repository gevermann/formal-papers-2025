module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ann Paterson, Jennifer Pestana, Victorita
   Dolean, "An Iterative Block Matrix Inversion (IBMI) Algorithm for Symmetric Positive Definite
   Matrices with Applications to Covariance Matrices", arXiv:2502.06377,
   https://arxiv.org/abs/2502.06377, DOI: https://doi.org/10.1137/25m1732076. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06377.Convergence
public import Papers.arxiv_2502_06377.CovarianceKernels

/-!
# Applications of IBMI to Table 1 Covariance Matrices and Partitionings (`arXiv:2502.06377`, §5)

This module connects the Section 3 two-block convergence theory (`Convergence.lean`) with the
Section 5 Table 1 covariance kernels and 1D/2D grids (`CovarianceKernels.lean`), formalizing the
contiguous and red-black two-block index orderings from Section 5.7 (lines 1202--1205) and
establishing joint intended-domain non-vacuity and guaranteed IBMI convergence from the default
identity initial guess `S₀ = 1` (Section 2.4, line 511; Section 5.6, line 1162) across all five
Table 1 covariance kernels.

## Main declarations

- **Two-block index partitionings** (Section 5.7, lines 1202--1205):
  `contiguousLeft`, `contiguousRight`, `isPartitionTwo_contiguous`,
  `redBlackOdd`, `redBlackEven`, `isPartitionTwo_redBlack`,
  `grid2DLeft`, `grid2DRight`, `isPartitionTwo_grid2D`.
- **Generic strictly positive-definite kernel convergence**:
  `tendsto_twoBlock_covMatrix_of_isStrictlyPosDef`.
- **Table 1 covariance matrix convergence on 1D and 2D grids**:
  `tendsto_twoBlock_expCovMatrix_grid1D`, `tendsto_twoBlock_rbfCovMatrix_grid1D`,
  `tendsto_twoBlock_iquadCovMatrix_grid1D`, `tendsto_twoBlock_matern32CovMatrix_grid1D`,
  `tendsto_twoBlock_matern52CovMatrix_grid1D`, `tendsto_twoBlock_rbfCovMatrix_grid1D_redBlack`,
  `tendsto_twoBlock_matern52CovMatrix_grid1D_redBlack`, `tendsto_twoBlock_expCovMatrix_grid2D`,
  `tendsto_twoBlock_rbfCovMatrix_grid2D`, `tendsto_twoBlock_iquadCovMatrix_grid2D`,
  `tendsto_twoBlock_matern32CovMatrix_grid2D`, `tendsto_twoBlock_matern52CovMatrix_grid2D`.

## Source correspondence

Corresponds to `Revised_IBMI_Paper.tex` (`arXiv:2502.06377`):
- Section 2.4 (line 511) and Section 5.6 (line 1162): identity initial guess `S₀ = 1`.
- Section 5, Table 1 and lines 782--784, 934--939: guaranteed convergence of two-block
  non-overlapping IBMI on dense SPD covariance matrices from the EXP, RBF, IQUAD, Matérn 3/2, and
  Matérn 5/2 kernels on 1D and 2D grids.
- Section 5.7 (`\label{sec:red_black}`, lines 1202--1212): contiguous (`{0, ..., ⌊p/2⌋ - 1}`,
  `{⌊p/2⌋, ..., p - 1}`) and red-black (odd/even) two-block partitionings.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_06377

open Filter Matrix
open scoped Topology

/-! ### 1. Contiguous and red-black two-block index partitions (Section 5.7) -/

section Partitions

/-- First contiguous block `{i : Fin p | i.val < p / 2}`. -/
def contiguousLeft (p : ℕ) : Finset (Fin p) :=
  Finset.univ.filter fun i : Fin p ↦ i.val < p / 2

/-- Second contiguous block `{i : Fin p | p / 2 ≤ i.val}`. -/
def contiguousRight (p : ℕ) : Finset (Fin p) :=
  Finset.univ.filter fun i : Fin p ↦ p / 2 ≤ i.val

/-- Definitional formula for `contiguousLeft`. -/
theorem contiguousLeft_def (p : ℕ) :
    contiguousLeft p = Finset.univ.filter fun i : Fin p ↦ i.val < p / 2 := by rfl

/-- Definitional formula for `contiguousRight`. -/
theorem contiguousRight_def (p : ℕ) :
    contiguousRight p = Finset.univ.filter fun i : Fin p ↦ p / 2 ≤ i.val := by rfl

/-- Membership characterization for `contiguousLeft`. -/
@[simp, grind =] theorem mem_contiguousLeft (p : ℕ) (i : Fin p) :
    i ∈ contiguousLeft p ↔ i.val < p / 2 := by
  simp [contiguousLeft_def]

/-- Membership characterization for `contiguousRight`. -/
@[simp, grind =] theorem mem_contiguousRight (p : ℕ) (i : Fin p) :
    i ∈ contiguousRight p ↔ p / 2 ≤ i.val := by
  simp [contiguousRight_def]

/-- `contiguousLeft p` and `contiguousRight p` form a two-block partition of `Fin p`. -/
theorem isPartitionTwo_contiguous (p : ℕ) :
    IsPartitionTwo (contiguousLeft p) (contiguousRight p) := by
  rw [isPartitionTwo_def]
  refine ⟨Finset.disjoint_left.mpr fun i h1 h2 ↦ ?_, ?_⟩
  · simp only [mem_contiguousLeft, mem_contiguousRight] at h1 h2
    omega
  · ext i
    simp only [Finset.mem_union, mem_contiguousLeft, mem_contiguousRight, Finset.mem_univ, iff_true]
    omega

/-- Red-black even-indexed block `{i : Fin p | i.val % 2 = 0}` (corresponding to 1-based odd
indices). -/
def redBlackEven (p : ℕ) : Finset (Fin p) :=
  Finset.univ.filter fun i : Fin p ↦ i.val % 2 = 0

/-- Red-black odd-indexed block `{i : Fin p | i.val % 2 = 1}` (corresponding to 1-based even
indices). -/
def redBlackOdd (p : ℕ) : Finset (Fin p) :=
  Finset.univ.filter fun i : Fin p ↦ i.val % 2 = 1

/-- Definitional formula for `redBlackEven`. -/
theorem redBlackEven_def (p : ℕ) :
    redBlackEven p = Finset.univ.filter fun i : Fin p ↦ i.val % 2 = 0 := by rfl

/-- Definitional formula for `redBlackOdd`. -/
theorem redBlackOdd_def (p : ℕ) :
    redBlackOdd p = Finset.univ.filter fun i : Fin p ↦ i.val % 2 = 1 := by rfl

/-- Membership characterization for `redBlackEven`. -/
@[simp, grind =] theorem mem_redBlackEven (p : ℕ) (i : Fin p) :
    i ∈ redBlackEven p ↔ i.val % 2 = 0 := by
  simp [redBlackEven_def]

/-- Membership characterization for `redBlackOdd`. -/
@[simp, grind =] theorem mem_redBlackOdd (p : ℕ) (i : Fin p) :
    i ∈ redBlackOdd p ↔ i.val % 2 = 1 := by
  simp [redBlackOdd_def]

/-- `redBlackEven p` and `redBlackOdd p` form a two-block partition of `Fin p`. -/
theorem isPartitionTwo_redBlack (p : ℕ) :
    IsPartitionTwo (redBlackEven p) (redBlackOdd p) := by
  rw [isPartitionTwo_def]
  refine ⟨Finset.disjoint_left.mpr fun i h1 h2 ↦ ?_, ?_⟩
  · simp only [mem_redBlackEven, mem_redBlackOdd] at h1 h2
    omega
  · ext i
    simp only [Finset.mem_union, mem_redBlackEven, mem_redBlackOdd, Finset.mem_univ, iff_true]
    omega

/-- Left half of the `m × m` 2D grid indices `Fin m × Fin m`. -/
def grid2DLeft (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun ij : Fin m × Fin m ↦ ij.1.val < m / 2

/-- Right half of the `m × m` 2D grid indices `Fin m × Fin m`. -/
def grid2DRight (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun ij : Fin m × Fin m ↦ m / 2 ≤ ij.1.val

/-- Definitional formula for `grid2DLeft`. -/
theorem grid2DLeft_def (m : ℕ) :
    grid2DLeft m = Finset.univ.filter fun ij : Fin m × Fin m ↦ ij.1.val < m / 2 := by rfl

/-- Definitional formula for `grid2DRight`. -/
theorem grid2DRight_def (m : ℕ) :
    grid2DRight m = Finset.univ.filter fun ij : Fin m × Fin m ↦ m / 2 ≤ ij.1.val := by rfl

/-- Membership characterization for `grid2DLeft`. -/
@[simp, grind =] theorem mem_grid2DLeft (m : ℕ) (ij : Fin m × Fin m) :
    ij ∈ grid2DLeft m ↔ ij.1.val < m / 2 := by
  simp [grid2DLeft_def]

/-- Membership characterization for `grid2DRight`. -/
@[simp, grind =] theorem mem_grid2DRight (m : ℕ) (ij : Fin m × Fin m) :
    ij ∈ grid2DRight m ↔ m / 2 ≤ ij.1.val := by
  simp [grid2DRight_def]

/-- `grid2DLeft m` and `grid2DRight m` form a two-block partition of `Fin m × Fin m`. -/
theorem isPartitionTwo_grid2D (m : ℕ) :
    IsPartitionTwo (grid2DLeft m) (grid2DRight m) := by
  rw [isPartitionTwo_def]
  refine ⟨Finset.disjoint_left.mpr fun ij h1 h2 ↦ ?_, ?_⟩
  · simp only [mem_grid2DLeft, mem_grid2DRight] at h1 h2
    omega
  · ext ij
    simp only [Finset.mem_union, mem_grid2DLeft, mem_grid2DRight, Finset.mem_univ, iff_true]
    omega

end Partitions

/-! ### 2. End-to-end IBMI convergence on Table 1 covariance matrices -/

section CovarianceApplications

/-- **End-to-end IBMI convergence for strictly positive-definite kernels**: for any strictly
positive-definite kernel `K` on `E`, any injective family of nodes `pts : ι → E`, and any
two-block partition `(I₁, I₂)` of `ι`, starting from the identity initial guess `S₀ = 1` produces
symmetric positive-definite iterates converging to `(covMatrix K pts)⁻¹`, with stopping error
converging to `0` and spectral radius `< 1`. -/
theorem tendsto_twoBlock_covMatrix_of_isStrictlyPosDef {E ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : E → E → ℝ} (hK : Matrix.IsStrictlyPosDef K) {pts : ι → E} (hpts : Function.Injective pts)
    {I₁ I₂ : Finset ι} (hpart : IsPartitionTwo I₁ I₂) :
    let A := covMatrix K pts
    A.PosDef ∧
      spectralRadius ℂ ((twoBlockIterMatrix A I₁ I₂).map Complex.ofRealHom) < 1 ∧
      (∀ r : ℕ, (ibmiState A (twoBlockFamily I₁ I₂) 1 r 1).PosDef) ∧
      Tendsto (fun r : ℕ ↦ ibmiState A (twoBlockFamily I₁ I₂) 1 r 1) atTop (𝓝 A⁻¹) ∧
      Tendsto (fun r : ℕ ↦ ibmiBlockError (ibmiState A (twoBlockFamily I₁ I₂) 1 r 1) A I₂)
        atTop (𝓝 0) := by
  intro A
  have hA : A.PosDef := posDef_covMatrix_of_isStrictlyPosDef hK hpts
  exact ⟨hA, spectralRadius_twoBlockIterMatrix_lt_one hA hpart,
    fun r ↦ posDef_ibmiState hA (twoBlockFamily I₁ I₂) PosDef.one r 1,
    tendsto_twoBlock_ibmiState_one hA hpart 1,
    tendsto_twoBlock_ibmiBlockError hA hpart 1 I₂⟩

/-- Convergence of contiguous two-block IBMI on the 1D exponential covariance matrix. -/
theorem tendsto_twoBlock_expCovMatrix_grid1D (p : ℕ) :
    let A := covMatrix expKernel (grid1D p)
    let blocks := twoBlockFamily (contiguousLeft p) (contiguousRight p)
    A.PosDef ∧ (∀ r : ℕ, (ibmiState A blocks 1 r 1).PosDef) ∧
      Tendsto (fun r : ℕ ↦ ibmiState A blocks 1 r 1) atTop (𝓝 A⁻¹) := by
  have h := tendsto_twoBlock_covMatrix_of_isStrictlyPosDef
    isStrictlyPosDef_expKernel (grid1D_injective p) (isPartitionTwo_contiguous p)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

/-- Convergence of contiguous two-block IBMI on the 1D RBF covariance matrix (`σ ≠ 0`). -/
theorem tendsto_twoBlock_rbfCovMatrix_grid1D {σ : ℝ} (hσ : σ ≠ 0) (p : ℕ) :
    let A := covMatrix (rbfKernel σ) (grid1D p)
    let blocks := twoBlockFamily (contiguousLeft p) (contiguousRight p)
    A.PosDef ∧ (∀ r : ℕ, (ibmiState A blocks 1 r 1).PosDef) ∧
      Tendsto (fun r : ℕ ↦ ibmiState A blocks 1 r 1) atTop (𝓝 A⁻¹) := by
  have h := tendsto_twoBlock_covMatrix_of_isStrictlyPosDef
    (isStrictlyPosDef_rbfKernel hσ) (grid1D_injective p) (isPartitionTwo_contiguous p)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

/-- Convergence of contiguous two-block IBMI on the 1D inverse quadratic covariance matrix. -/
theorem tendsto_twoBlock_iquadCovMatrix_grid1D (p : ℕ) :
    let A := covMatrix iquadKernel (grid1D p)
    let blocks := twoBlockFamily (contiguousLeft p) (contiguousRight p)
    A.PosDef ∧ (∀ r : ℕ, (ibmiState A blocks 1 r 1).PosDef) ∧
      Tendsto (fun r : ℕ ↦ ibmiState A blocks 1 r 1) atTop (𝓝 A⁻¹) := by
  have h := tendsto_twoBlock_covMatrix_of_isStrictlyPosDef
    isStrictlyPosDef_iquadKernel (grid1D_injective p) (isPartitionTwo_contiguous p)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

/-- Convergence of contiguous two-block IBMI on the 1D Matérn `3/2` covariance matrix (`0 < τ`). -/
theorem tendsto_twoBlock_matern32CovMatrix_grid1D {τ : ℝ} (hτ : 0 < τ) (p : ℕ) :
    let A := covMatrix (matern32Kernel τ) (grid1D p)
    let blocks := twoBlockFamily (contiguousLeft p) (contiguousRight p)
    A.PosDef ∧ (∀ r : ℕ, (ibmiState A blocks 1 r 1).PosDef) ∧
      Tendsto (fun r : ℕ ↦ ibmiState A blocks 1 r 1) atTop (𝓝 A⁻¹) := by
  have h := tendsto_twoBlock_covMatrix_of_isStrictlyPosDef
    (isStrictlyPosDef_matern32Kernel hτ) (grid1D_injective p) (isPartitionTwo_contiguous p)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

/-- Convergence of contiguous two-block IBMI on the 1D Matérn `5/2` covariance matrix (`0 < τ`). -/
theorem tendsto_twoBlock_matern52CovMatrix_grid1D {τ : ℝ} (hτ : 0 < τ) (p : ℕ) :
    let A := covMatrix (matern52Kernel τ) (grid1D p)
    let blocks := twoBlockFamily (contiguousLeft p) (contiguousRight p)
    A.PosDef ∧ (∀ r : ℕ, (ibmiState A blocks 1 r 1).PosDef) ∧
      Tendsto (fun r : ℕ ↦ ibmiState A blocks 1 r 1) atTop (𝓝 A⁻¹) := by
  have h := tendsto_twoBlock_covMatrix_of_isStrictlyPosDef
    (isStrictlyPosDef_matern52Kernel hτ) (grid1D_injective p) (isPartitionTwo_contiguous p)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

/-- Convergence of red-black two-block IBMI on the 1D RBF covariance matrix (`σ ≠ 0`). -/
theorem tendsto_twoBlock_rbfCovMatrix_grid1D_redBlack {σ : ℝ} (hσ : σ ≠ 0) (p : ℕ) :
    let A := covMatrix (rbfKernel σ) (grid1D p)
    let blocks := twoBlockFamily (redBlackEven p) (redBlackOdd p)
    A.PosDef ∧ (∀ r : ℕ, (ibmiState A blocks 1 r 1).PosDef) ∧
      Tendsto (fun r : ℕ ↦ ibmiState A blocks 1 r 1) atTop (𝓝 A⁻¹) := by
  have h := tendsto_twoBlock_covMatrix_of_isStrictlyPosDef
    (isStrictlyPosDef_rbfKernel hσ) (grid1D_injective p) (isPartitionTwo_redBlack p)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

/-- Convergence of red-black two-block IBMI on the 1D Matérn `5/2` covariance matrix (`0 < τ`). -/
theorem tendsto_twoBlock_matern52CovMatrix_grid1D_redBlack {τ : ℝ} (hτ : 0 < τ) (p : ℕ) :
    let A := covMatrix (matern52Kernel τ) (grid1D p)
    let blocks := twoBlockFamily (redBlackEven p) (redBlackOdd p)
    A.PosDef ∧ (∀ r : ℕ, (ibmiState A blocks 1 r 1).PosDef) ∧
      Tendsto (fun r : ℕ ↦ ibmiState A blocks 1 r 1) atTop (𝓝 A⁻¹) := by
  have h := tendsto_twoBlock_covMatrix_of_isStrictlyPosDef
    (isStrictlyPosDef_matern52Kernel hτ) (grid1D_injective p) (isPartitionTwo_redBlack p)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

/-- Convergence of two-block IBMI on the 2D exponential covariance matrix (`grid2D m`). -/
theorem tendsto_twoBlock_expCovMatrix_grid2D (m : ℕ) :
    let A := covMatrix expKernel (grid2D m)
    let blocks := twoBlockFamily (grid2DLeft m) (grid2DRight m)
    A.PosDef ∧ (∀ r : ℕ, (ibmiState A blocks 1 r 1).PosDef) ∧
      Tendsto (fun r : ℕ ↦ ibmiState A blocks 1 r 1) atTop (𝓝 A⁻¹) := by
  have h := tendsto_twoBlock_covMatrix_of_isStrictlyPosDef
    isStrictlyPosDef_expKernel (grid2D_injective m) (isPartitionTwo_grid2D m)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

/-- Convergence of two-block IBMI on the 2D RBF covariance matrix (`σ ≠ 0`, `grid2D m`). -/
theorem tendsto_twoBlock_rbfCovMatrix_grid2D {σ : ℝ} (hσ : σ ≠ 0) (m : ℕ) :
    let A := covMatrix (rbfKernel σ) (grid2D m)
    let blocks := twoBlockFamily (grid2DLeft m) (grid2DRight m)
    A.PosDef ∧ (∀ r : ℕ, (ibmiState A blocks 1 r 1).PosDef) ∧
      Tendsto (fun r : ℕ ↦ ibmiState A blocks 1 r 1) atTop (𝓝 A⁻¹) := by
  have h := tendsto_twoBlock_covMatrix_of_isStrictlyPosDef
    (isStrictlyPosDef_rbfKernel hσ) (grid2D_injective m) (isPartitionTwo_grid2D m)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

/-- Convergence of two-block IBMI on the 2D inverse quadratic covariance matrix (`grid2D m`). -/
theorem tendsto_twoBlock_iquadCovMatrix_grid2D (m : ℕ) :
    let A := covMatrix iquadKernel (grid2D m)
    let blocks := twoBlockFamily (grid2DLeft m) (grid2DRight m)
    A.PosDef ∧ (∀ r : ℕ, (ibmiState A blocks 1 r 1).PosDef) ∧
      Tendsto (fun r : ℕ ↦ ibmiState A blocks 1 r 1) atTop (𝓝 A⁻¹) := by
  have h := tendsto_twoBlock_covMatrix_of_isStrictlyPosDef
    isStrictlyPosDef_iquadKernel (grid2D_injective m) (isPartitionTwo_grid2D m)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

/-- Convergence of two-block IBMI on the 2D Matérn `3/2` covariance matrix (`0 < τ`,
`grid2D m`). -/
theorem tendsto_twoBlock_matern32CovMatrix_grid2D {τ : ℝ} (hτ : 0 < τ) (m : ℕ) :
    let A := covMatrix (matern32Kernel τ) (grid2D m)
    let blocks := twoBlockFamily (grid2DLeft m) (grid2DRight m)
    A.PosDef ∧ (∀ r : ℕ, (ibmiState A blocks 1 r 1).PosDef) ∧
      Tendsto (fun r : ℕ ↦ ibmiState A blocks 1 r 1) atTop (𝓝 A⁻¹) := by
  have h := tendsto_twoBlock_covMatrix_of_isStrictlyPosDef
    (isStrictlyPosDef_matern32Kernel hτ) (grid2D_injective m) (isPartitionTwo_grid2D m)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

/-- Convergence of two-block IBMI on the 2D Matérn `5/2` covariance matrix (`0 < τ`,
`grid2D m`). -/
theorem tendsto_twoBlock_matern52CovMatrix_grid2D {τ : ℝ} (hτ : 0 < τ) (m : ℕ) :
    let A := covMatrix (matern52Kernel τ) (grid2D m)
    let blocks := twoBlockFamily (grid2DLeft m) (grid2DRight m)
    A.PosDef ∧ (∀ r : ℕ, (ibmiState A blocks 1 r 1).PosDef) ∧
      Tendsto (fun r : ℕ ↦ ibmiState A blocks 1 r 1) atTop (𝓝 A⁻¹) := by
  have h := tendsto_twoBlock_covMatrix_of_isStrictlyPosDef
    (isStrictlyPosDef_matern52Kernel hτ) (grid2D_injective m) (isPartitionTwo_grid2D m)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

end CovarianceApplications

end Papers.arxiv_2502_06377
