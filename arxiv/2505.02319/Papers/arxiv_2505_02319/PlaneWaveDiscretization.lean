module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael F. Herbst, Bonan Sun, "Efficient
   Krylov Methods for Linear Response in Plane-Wave Electronic Structure Calculations",
   arXiv:2505.02319, https://arxiv.org/abs/2505.02319, DOI: https://doi.org/10.1137/25m1759033.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HadamardProduct
public import PaperLib.LinearAlgebra.Matrix.Spark
public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockSketching
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Plane-Wave Discretization, Smearing Calculus, and Orbital Row-Norm Bounds

Formalizes the periodic lattice and reciprocal-lattice geometry, Fermi–Dirac smearing and
charge-conserving occupation shifts, spherical-to-cubic plane-wave zero-padding and weighted
discrete Fourier transforms, occupied/unoccupied orbital projectors, and sharp real-space orbital
row-norm bounds for Michael F. Herbst and Bonan Sun, *Efficient Krylov methods for linear response
in plane-wave electronic structure calculations* (`arXiv:2505.02319`, DOI: `10.1137/25m1759033`),
under standard Lean axioms.

## Main declarations

- **Bravais & reciprocal lattices**: `IsReciprocalLatticePair`, `IsReciprocalLatticePair.symm`,
  `IsReciprocalLatticePair.transpose_comm`, `IsReciprocalLatticePair.mul_transpose`,
  `IsReciprocalLatticePair.mul_transpose_comm`, `IsReciprocalLatticePair.det_left_ne_zero`,
  `IsReciprocalLatticePair.det_right_ne_zero`, `IsReciprocalLatticePair.isUnit_left`,
  `IsReciprocalLatticePair.isUnit_right`, `isReciprocalLatticePair_diagonal`,
  `exists_isReciprocalLatticePair`, `not_isReciprocalLatticePair_one_one`,
  `exists_not_isReciprocalLatticePair`, `cellVolume`, `IsReciprocalLatticePair.cellVolume_pos`,
  `cellVolume_mul_diagonal`, `recipGridVec`, `IsReciprocalLatticePair.inner_col_recipGridVec`,
  `IsReciprocalLatticePair.recipGridVec_eq_zero_iff`,
  `IsReciprocalLatticePair.two_pi_div_le_norm_recipGridVec`, `norm_recipGridVec_diagonal_e0`,
  `norm_recipGridVec_orthogonal_attained`, `sphericalFourierSet`, `cubicFourierSet`,
  `sphericalFourierSet_subset_cubicFourierSet`.
- **Fermi–Dirac smearing & charge-conserving response**: `fermiDirac`, `fermiDirac_pos`,
  `fermiDirac_lt_two`, `fermiDirac_add_neg`, `strictAnti_fermiDirac`, `hasDerivAt_fermiDirac`,
  `deriv_fermiDirac`, `deriv_fermiDirac_neg`, `smearingOccupation`,
  `strictAnti_smearingOccupation`, `strictAnti_smearingOccupation_fermiDirac`,
  `lt_of_smearingOccupation_lt`, `lt_of_smearingOccupation_threshold`,
  `lt_of_smearingOccupation_fermiDirac_lt`, `lt_of_smearingOccupation_fermiDirac_threshold`,
  `hasDerivAt_smearingOccupation_fermiDirac`, `deriv_smearingOccupation_fermiDirac`,
  `fermiLevelShift`, `occupationShift`, `sum_fermiDirac_fDeriv_neg`,
  `sum_occupationShift_eq_zero`, `sum_occupationShift_fermiDirac_eq_zero`,
  `sum_mul_sub_eq_zero_iff_eq_fermiLevelShift`.
- **Plane-wave transforms & projectors**: `planeWaveZeroPad`, `conjTranspose_planeWaveZeroPad`,
  `isUnitaryCols_planeWaveZeroPad`, `gridWeight`, `gridWeight_pos`, `gridWeight_ne_zero`,
  `planeWaveForward`, `planeWaveForward_eq_transpose`, `planeWaveForward_planeWaveZeroPad`,
  `planeWaveInverse`, `planeWaveInverse_eq_inv`, `isUnitaryCols_conjTranspose_mul`,
  `planeWaveForward_mul_planeWaveInverse`, `conjTranspose_planeWaveInverse_mul_self`,
  `l2_opNorm_planeWaveInverse_le`, `l2_opNorm_planeWaveInverse`, `occupiedProj`, `unoccupiedProj`,
  `isHermitian_occupiedProj`, `isHermitian_unoccupiedProj`, `occupiedProj_add_unoccupiedProj`,
  `occupiedProj_mul_self`, `unoccupiedProj_mul_self`, `occupiedProj_mul_unoccupiedProj`,
  `unoccupiedProj_mul_occupiedProj`, `occupiedProj_mul_self_right`, `unoccupiedProj_mul_occupied`.
- **Orbital & real-part row-norm bounds**: `maxRowEuclideanNorm_le_one_of_isUnitaryCols`,
  `sqrt_div_le_maxRowEuclideanNorm_of_isUnitaryCols`,
  `maxRowEuclideanNorm_planeWaveInverse_mul_bounds`,
  `maxRowEuclideanNorm_planeWaveInverse_mul_pos`,
  `exists_planeWaveInverse_maxRowEuclideanNorm_eq_lower`,
  `exists_planeWaveInverse_maxRowEuclideanNorm_eq_upper`, `realPartMatrix`, `imagPartMatrix`,
  `maxRowEuclideanNorm_realPartMatrix_le`,
  `maxRowEuclideanNorm_realPartMatrix_eq_of_imagPart_eq_zero`,
  `maxRowEuclideanNorm_le_sqrt_sq_add_sq`, `maxRowEuclideanNorm_le_sqrt_two_mul_realPartMatrix`.

## Source correspondence

- `maintext_arxiv.tex` (`arXiv:2505.02319`):
  - Section 2.1 (`sec:DFT`), Section 2.3.1 (`eqn:fourier_bases`), & Section 3.4.3
    (`sec:approx_kernel`), lines 273–282, 597–603, 631–639, 1448–1452: Bravais lattice matrix `A`,
    reciprocal lattice matrix `B` (`Bᵀ * A = 2π I`), unit cell volume `|det A|`, reciprocal grid
    vectors `G = B z`, spherical and cubic plane-wave index sets `G^○ ⊆ G^□`, and the sharp nonzero
    reciprocal-norm lower bound `2π / L ≤ ‖G‖`.
  - Section 2.1 (`eqn:density`), Section 2.2 (`eq:delta_f`, `eq:fprime`), and `\label{lem:cgtol_E}`
    proof (lines 320–335, 454–471, 1077–1082): Fermi–Dirac smearing `f_FD(x) = 2 / (1 + e^x)`,
    strict monotonicity gap deduction `ε_occ < ε_unocc`, and unique charge-conserving Fermi-level
    shift `δε_F`.
  - Section 2.3 (`sec:plane_wave_basis`, `eq:fft_ifft`, `fig:discretisation`, lines 640–728,
    1112–1113, 1241–1245): unitary DFT zero-frequency row/column identities, spherical-to-cubic
    zero-padding `Z`, weighted transforms `F = w Zᴴ W` and `F⁻¹ = w⁻¹ Wᴴ Z`, `F * F⁻¹ = I`,
    real-space orbital orthogonality `(F⁻¹ Φ)ᴴ (F⁻¹ Φ) = (Ng / |Ω|) I`, spectral norm
    `‖F⁻¹‖ = √(Ng / |Ω|)`, and projectors `P = Φ Φᴴ`, `Q = I - P`.
  - Section 3.4.1 (`sec:approx_real`, lines 1362–1374) & Section 3.4.4 (`sec:approx_orbital`,
    Proposition `prop:FinvPhi_bound`, lines 1528–1547): sharp lower and upper bounds
    `√(Nocc / |Ω|) ≤ ‖F⁻¹ Φ‖_{2,∞} ≤ √(Ng / |Ω|)`, attainment witnesses at both endpoints, and
    the `√2` real-part comparison `‖F⁻¹ Φ‖_{2,∞} ≤ √2 ‖Re(F⁻¹ Φ)‖_{2,∞}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_02319

open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Bravais Lattice and Reciprocal Lattice Duality -/

/-- Two `3 × 3` real matrices `A` (real-space Bravais lattice basis columns) and `B`
(reciprocal-lattice basis columns) form a *reciprocal lattice pair* when `Bᵀ * A = (2π) • 1`. -/
def IsReciprocalLatticePair (A B : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  Bᵀ * A = (2 * Real.pi) • 1

theorem isReciprocalLatticePair_def (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    IsReciprocalLatticePair A B ↔ Bᵀ * A = (2 * Real.pi) • 1 := by rfl

@[simp, grind =] theorem isReciprocalLatticePair_iff {A B : Matrix (Fin 3) (Fin 3) ℝ} :
    IsReciprocalLatticePair A B ↔ Bᵀ * A = (2 * Real.pi) • 1 := by rfl

/-- Dual transpose relation `Aᵀ * B = (2π) • 1` for a reciprocal lattice pair. -/
theorem IsReciprocalLatticePair.transpose_comm {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h : IsReciprocalLatticePair A B) : Aᵀ * B = (2 * Real.pi) • 1 := by
  simpa [Matrix.transpose_mul, Matrix.transpose_smul] using
    congr_arg Matrix.transpose (isReciprocalLatticePair_iff.mp h)

/-- Reciprocal lattice duality is symmetric in `A` and `B`. -/
theorem IsReciprocalLatticePair.symm {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h : IsReciprocalLatticePair A B) : IsReciprocalLatticePair B A :=
  isReciprocalLatticePair_iff.mpr h.transpose_comm

/-- Symmetry equivalence for `IsReciprocalLatticePair`. -/
theorem isReciprocalLatticePair_comm {A B : Matrix (Fin 3) (Fin 3) ℝ} :
    IsReciprocalLatticePair A B ↔ IsReciprocalLatticePair B A :=
  ⟨IsReciprocalLatticePair.symm, IsReciprocalLatticePair.symm⟩

/-- Outer-product duality `A * Bᵀ = (2π) • 1` for a reciprocal lattice pair. -/
theorem IsReciprocalLatticePair.mul_transpose {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h : IsReciprocalLatticePair A B) : A * Bᵀ = (2 * Real.pi) • 1 := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hinv : ((2 * Real.pi)⁻¹ • Bᵀ) * A = 1 := by
    rw [Matrix.smul_mul, isReciprocalLatticePair_iff.mp h, smul_smul, inv_mul_cancel₀ h2pi,
      one_smul]
  have hsmul := congr_arg ((2 * Real.pi : ℝ) • ·) (mul_eq_one_comm.mp hinv)
  rw [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ h2pi, one_smul] at hsmul
  exact hsmul

/-- Outer-product duality `B * Aᵀ = (2π) • 1` for a reciprocal lattice pair. -/
theorem IsReciprocalLatticePair.mul_transpose_comm {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h : IsReciprocalLatticePair A B) : B * Aᵀ = (2 * Real.pi) • 1 :=
  h.symm.mul_transpose

/-- In a reciprocal lattice pair, the real-space basis matrix `A` has nonzero determinant. -/
theorem IsReciprocalLatticePair.det_left_ne_zero {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h : IsReciprocalLatticePair A B) : A.det ≠ 0 := fun hdet ↦ by
  have hmul := congr_arg Matrix.det (isReciprocalLatticePair_iff.mp h)
  rw [Matrix.det_mul, hdet, mul_zero, Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
    mul_one] at hmul
  exact pow_ne_zero 3 (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmul.symm

/-- In a reciprocal lattice pair, the reciprocal-space basis matrix `B` has nonzero determinant. -/
theorem IsReciprocalLatticePair.det_right_ne_zero {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h : IsReciprocalLatticePair A B) : B.det ≠ 0 :=
  h.symm.det_left_ne_zero

/-- In a reciprocal lattice pair, `A` is an invertible `3 × 3` real matrix. -/
theorem IsReciprocalLatticePair.isUnit_left {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h : IsReciprocalLatticePair A B) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr h.det_left_ne_zero.isUnit

/-- In a reciprocal lattice pair, `B` is an invertible `3 × 3` real matrix. -/
theorem IsReciprocalLatticePair.isUnit_right {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h : IsReciprocalLatticePair A B) : IsUnit B :=
  h.symm.isUnit_left

/-- Orthogonal lattice matrices `diag(L₁, L₂, L₃)` and `diag(2π / L₁, 2π / L₂, 2π / L₃)` with
nonzero side lengths form a reciprocal lattice pair. -/
theorem isReciprocalLatticePair_diagonal {L₁ L₂ L₃ : ℝ}
    (h₁ : L₁ ≠ 0) (h₂ : L₂ ≠ 0) (h₃ : L₃ ≠ 0) :
    IsReciprocalLatticePair (Matrix.diagonal ![L₁, L₂, L₃])
      (Matrix.diagonal ![2 * Real.pi / L₁, 2 * Real.pi / L₂, 2 * Real.pi / L₃]) := by
  rw [isReciprocalLatticePair_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; fin_cases i <;> simp [h₁, h₂, h₃]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Non-vacuity witness: there exist `3 × 3` real matrices forming a reciprocal lattice pair. -/
theorem exists_isReciprocalLatticePair :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, IsReciprocalLatticePair A B :=
  ⟨Matrix.diagonal ![1, 1, 1],
    Matrix.diagonal ![2 * Real.pi / 1, 2 * Real.pi / 1, 2 * Real.pi / 1],
    isReciprocalLatticePair_diagonal one_ne_zero one_ne_zero one_ne_zero⟩

/-- Non-tautology witness: `(1, 1)` is not a reciprocal lattice pair because `2π ≠ 1`. -/
theorem not_isReciprocalLatticePair_one_one :
    ¬ IsReciprocalLatticePair (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 := by
  rw [isReciprocalLatticePair_iff, Matrix.transpose_one, Matrix.mul_one]
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one] at h00
  linarith [Real.two_le_pi]

/-- Negative witness: there exist `3 × 3` real matrices not forming a reciprocal lattice pair. -/
theorem exists_not_isReciprocalLatticePair :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, ¬ IsReciprocalLatticePair A B :=
  ⟨1, 1, not_isReciprocalLatticePair_one_one⟩

/-- Volume `|det A|` of the simulation cell `Ω = [0, 1) a₁ + [0, 1) a₂ + [0, 1) a₃`. -/
def cellVolume (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := |A.det|
theorem cellVolume_def (A : Matrix (Fin 3) (Fin 3) ℝ) : cellVolume A = |A.det| := by rfl

/-- The simulation cell volume is always nonnegative. -/
theorem cellVolume_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ cellVolume A := abs_nonneg A.det

/-- For any reciprocal lattice pair `(A, B)`, `cellVolume A` is strictly positive. -/
theorem IsReciprocalLatticePair.cellVolume_pos {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h : IsReciprocalLatticePair A B) : 0 < cellVolume A :=
  abs_pos.mpr h.det_left_ne_zero

/-- Supercell volume scaling: scaling the first column of `A` by `ℓ ≥ 0` scales `cellVolume` by
`ℓ`. -/
theorem cellVolume_mul_diagonal (A : Matrix (Fin 3) (Fin 3) ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    cellVolume (A * Matrix.diagonal ![ℓ, 1, 1]) = ℓ * cellVolume A := by
  have hdet : (Matrix.diagonal ![ℓ, 1, 1]).det = ℓ := by
    simp [Matrix.det_diagonal, Fin.prod_univ_three]
  rw [cellVolume_def, cellVolume_def, Matrix.det_mul, hdet, abs_mul, abs_of_nonneg hℓ, mul_comm]

/-- Reciprocal-lattice vector `G = B z ∈ ℝ³` (in Euclidean `L²` geometry) associated with integer
Miller indices `z : Fin 3 → ℤ`. -/
noncomputable def recipGridVec (B : Matrix (Fin 3) (Fin 3) ℝ) (z : Fin 3 → ℤ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (B *ᵥ fun k ↦ (z k : ℝ))

theorem recipGridVec_def (B : Matrix (Fin 3) (Fin 3) ℝ) (z : Fin 3 → ℤ) :
    recipGridVec B z = WithLp.toLp 2 (B *ᵥ fun k ↦ (z k : ℝ)) := by rfl

@[simp, grind =] theorem recipGridVec_apply (B : Matrix (Fin 3) (Fin 3) ℝ) (z : Fin 3 → ℤ)
    (r : Fin 3) : (recipGridVec B z).ofLp r = (B *ᵥ fun k ↦ (z k : ℝ)) r := by rfl

/-- The zero integer index tuple maps to the zero reciprocal-lattice vector. -/
@[simp] theorem recipGridVec_zero (B : Matrix (Fin 3) (Fin 3) ℝ) : recipGridVec B 0 = 0 := by
  ext r
  rw [recipGridVec_apply, show (fun k : Fin 3 ↦ ((0 : Fin 3 → ℤ) k : ℝ)) = 0 by ext; simp,
    Matrix.mulVec_zero]
  rfl

/-- Biorthogonality pairing `⟨a_k, B z⟩ = 2π z_k` between the `k`-th column of `A` and any
reciprocal grid vector `recipGridVec B z`. -/
theorem IsReciprocalLatticePair.inner_col_recipGridVec {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h : IsReciprocalLatticePair A B) (z : Fin 3 → ℤ) (k : Fin 3) :
    inner ℝ (WithLp.toLp 2 (fun r ↦ A r k)) (recipGridVec B z) = 2 * Real.pi * (z k : ℝ) := by
  have hmul : ((Aᵀ * B) *ᵥ fun j ↦ (z j : ℝ)) k = 2 * Real.pi * (z k : ℝ) := by
    rw [h.transpose_comm, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [← Matrix.mulVec_mulVec] at hmul
  rw [PiLp.inner_apply]
  simpa [recipGridVec_def, Matrix.mulVec, dotProduct, mul_comm] using hmul

/-- For a reciprocal lattice pair `(A, B)`, `recipGridVec B z = 0` if and only if `z = 0`. -/
theorem IsReciprocalLatticePair.recipGridVec_eq_zero_iff {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h : IsReciprocalLatticePair A B) (z : Fin 3 → ℤ) :
    recipGridVec B z = 0 ↔ z = 0 := by
  refine ⟨fun hz ↦ funext fun k ↦ ?_, fun hz ↦ hz ▸ recipGridVec_zero B⟩
  have hk := h.inner_col_recipGridVec z k
  rw [hz, inner_zero_right] at hk
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hk.symm).resolve_left h2pi)

/-- Sharp nonzero reciprocal-vector norm lower bound: if `(A, B)` is a reciprocal lattice pair and
every column of `A` has Euclidean norm at most `L > 0`, then `2π / L ≤ ‖recipGridVec B z‖` for all
nonzero integer vectors `z : Fin 3 → ℤ`. -/
theorem IsReciprocalLatticePair.two_pi_div_le_norm_recipGridVec
    {A B : Matrix (Fin 3) (Fin 3) ℝ} (h : IsReciprocalLatticePair A B)
    {L : ℝ} (hL : 0 < L) (hcol : ∀ k : Fin 3, ‖WithLp.toLp 2 (fun r ↦ A r k)‖ ≤ L)
    {z : Fin 3 → ℤ} (hz : z ≠ 0) :
    2 * Real.pi / L ≤ ‖recipGridVec B z‖ := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, z k ≠ 0 := by by_contra! hall; exact hz (funext hall)
  have hzk : (1 : ℝ) ≤ |(z k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
  rw [div_le_iff₀' hL]
  calc
    2 * Real.pi = 2 * Real.pi * 1 := (mul_one _).symm
    _ ≤ 2 * Real.pi * |(z k : ℝ)| := mul_le_mul_of_nonneg_left hzk (by positivity)
    _ = |2 * Real.pi * (z k : ℝ)| := by rw [abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
    _ = |inner ℝ (WithLp.toLp 2 (fun r ↦ A r k)) (recipGridVec B z)| := by
        rw [h.inner_col_recipGridVec]
    _ ≤ ‖WithLp.toLp 2 (fun r ↦ A r k)‖ * ‖recipGridVec B z‖ := abs_real_inner_le_norm _ _
    _ ≤ L * ‖recipGridVec B z‖ := mul_le_mul_of_nonneg_right (hcol k) (norm_nonneg _)

/-- On an orthogonal reciprocal lattice `diag(2π / L, 2π / L₂, 2π / L₃)` with `L > 0`, the Miller
index `z = ![1, 0, 0]` has Euclidean norm exactly `2π / L`. -/
theorem norm_recipGridVec_diagonal_e0 {L : ℝ} (hL : 0 < L) (L₂ L₃ : ℝ) :
    ‖recipGridVec (Matrix.diagonal ![2 * Real.pi / L, 2 * Real.pi / L₂, 2 * Real.pi / L₃])
      ![1, 0, 0]‖ = 2 * Real.pi / L := by
  have hpos : 0 ≤ 2 * Real.pi / L := div_nonneg (by positivity) hL.le
  have hsum : ∑ i : Fin 3,
      ‖(recipGridVec (Matrix.diagonal ![2 * Real.pi / L, 2 * Real.pi / L₂, 2 * Real.pi / L₃])
        ![1, 0, 0]).ofLp i‖ ^ 2 = (2 * Real.pi / L) ^ 2 := by
    simp [Fin.sum_univ_three, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs]
  rw [EuclideanSpace.norm_eq, hsum, Real.sqrt_sq hpos]

/-- Sharpness witness for `IsReciprocalLatticePair.two_pi_div_le_norm_recipGridVec`: on an
orthorhombic lattice `A = diag(L, L₂, L₃)` with `0 < L₂ ≤ L` and `0 < L₃ ≤ L`, all hypotheses hold
and `z = ![1, 0, 0]` attains `‖recipGridVec B z‖ = 2π / L`. -/
theorem norm_recipGridVec_orthogonal_attained {L L₂ L₃ : ℝ}
    (hL : 0 < L) (hL₂ : 0 < L₂) (hL₂_le : L₂ ≤ L) (hL₃ : 0 < L₃) (hL₃_le : L₃ ≤ L) :
    let A := Matrix.diagonal ![L, L₂, L₃]
    let B := Matrix.diagonal ![2 * Real.pi / L, 2 * Real.pi / L₂, 2 * Real.pi / L₃]
    IsReciprocalLatticePair A B ∧
      (∀ k : Fin 3, ‖WithLp.toLp 2 (fun r ↦ A r k)‖ ≤ L) ∧
      (![1, 0, 0] : Fin 3 → ℤ) ≠ 0 ∧
      ‖recipGridVec B ![1, 0, 0]‖ = 2 * Real.pi / L := by
  refine ⟨isReciprocalLatticePair_diagonal hL.ne' hL₂.ne' hL₃.ne', fun k ↦ ?_, ?_,
    norm_recipGridVec_diagonal_e0 hL L₂ L₃⟩
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    fin_cases k <;>
      simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq hL.le, Real.sqrt_sq hL₂.le, Real.sqrt_sq hL₃.le,
        hL₂_le, hL₃_le]
  · intro hz; have h0 := congr_fun hz 0; simp at h0

/-- Spherical Fourier Miller-index cutoff set
`{z ∈ ℤ³ | ‖recipGridVec B z‖₂ ≤ √(2 * Ecut)}` for Kohn–Sham orbitals. -/
def sphericalFourierSet (B : Matrix (Fin 3) (Fin 3) ℝ) (Ecut : ℝ) : Set (Fin 3 → ℤ) :=
  {z | ‖recipGridVec B z‖ ≤ Real.sqrt (2 * Ecut)}

/-- Definitional expansion of `sphericalFourierSet`. -/
theorem sphericalFourierSet_def (B : Matrix (Fin 3) (Fin 3) ℝ) (Ecut : ℝ) :
    sphericalFourierSet B Ecut = {z | ‖recipGridVec B z‖ ≤ Real.sqrt (2 * Ecut)} := by rfl

/-- Membership characterization for `sphericalFourierSet`. -/
@[simp, grind =] theorem mem_sphericalFourierSet_iff {B : Matrix (Fin 3) (Fin 3) ℝ} {Ecut : ℝ}
    {z : Fin 3 → ℤ} :
    z ∈ sphericalFourierSet B Ecut ↔ ‖recipGridVec B z‖ ≤ Real.sqrt (2 * Ecut) := Iff.rfl

/-- Zero Miller index belongs to `sphericalFourierSet B Ecut` for every `B` and `Ecut`. -/
theorem zero_mem_sphericalFourierSet (B : Matrix (Fin 3) (Fin 3) ℝ) (Ecut : ℝ) :
    (0 : Fin 3 → ℤ) ∈ sphericalFourierSet B Ecut := by
  rw [mem_sphericalFourierSet_iff, recipGridVec_zero, norm_zero]
  exact Real.sqrt_nonneg _

/-- Cubic Fourier Miller-index cutoff set
`{z ∈ ℤ³ | ‖(recipGridVec B z).ofLp‖_∞ ≤ 2 * √(2 * Ecut)}` for electron densities and potentials. -/
def cubicFourierSet (B : Matrix (Fin 3) (Fin 3) ℝ) (Ecut : ℝ) : Set (Fin 3 → ℤ) :=
  {z | ‖(recipGridVec B z).ofLp‖ ≤ 2 * Real.sqrt (2 * Ecut)}

/-- Definitional expansion of `cubicFourierSet`. -/
theorem cubicFourierSet_def (B : Matrix (Fin 3) (Fin 3) ℝ) (Ecut : ℝ) :
    cubicFourierSet B Ecut = {z | ‖(recipGridVec B z).ofLp‖ ≤ 2 * Real.sqrt (2 * Ecut)} := by rfl

/-- Coordinatewise `ℓ^∞` membership characterization for `cubicFourierSet`. -/
@[simp, grind =] theorem mem_cubicFourierSet_iff {B : Matrix (Fin 3) (Fin 3) ℝ} {Ecut : ℝ}
    {z : Fin 3 → ℤ} :
    z ∈ cubicFourierSet B Ecut ↔
      ∀ r : Fin 3, |(recipGridVec B z).ofLp r| ≤ 2 * Real.sqrt (2 * Ecut) := by
  rw [cubicFourierSet, Set.mem_ofPred_eq,
    pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))]
  simp only [Real.norm_eq_abs]

/-- Zero Miller index belongs to `cubicFourierSet B Ecut` for every `B` and `Ecut`. -/
theorem zero_mem_cubicFourierSet (B : Matrix (Fin 3) (Fin 3) ℝ) (Ecut : ℝ) :
    (0 : Fin 3 → ℤ) ∈ cubicFourierSet B Ecut := by
  rw [mem_cubicFourierSet_iff]
  intro r
  rw [recipGridVec_zero]
  exact (abs_zero.le).trans (mul_nonneg zero_le_two (Real.sqrt_nonneg _))

/-- Inclusion of the spherical orbital Fourier grid inside the cubic density Fourier grid
(`G^○ ⊆ G^□`), justifying zero-padding from orbital to density Fourier coefficients. -/
theorem sphericalFourierSet_subset_cubicFourierSet (B : Matrix (Fin 3) (Fin 3) ℝ) (Ecut : ℝ) :
    sphericalFourierSet B Ecut ⊆ cubicFourierSet B Ecut := fun z hz ↦ by
  rw [mem_cubicFourierSet_iff]
  intro r
  calc |(recipGridVec B z).ofLp r|
      = ‖(recipGridVec B z).ofLp r‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖recipGridVec B z‖ := PiLp.norm_apply_le (recipGridVec B z) r
    _ ≤ Real.sqrt (2 * Ecut) := mem_sphericalFourierSet_iff.mp hz
    _ ≤ 2 * Real.sqrt (2 * Ecut) := by linarith [Real.sqrt_nonneg (2 * Ecut)]

/-! ### 2. Fermi–Dirac Smearing, HOMO–LUMO Gap, and Charge-Conserving Shifts -/

/-- Spin-paired Fermi–Dirac occupation function `f_FD(x) = 2 / (1 + exp x)` taking values in
`(0, 2)`. -/
noncomputable def fermiDirac (x : ℝ) : ℝ := 2 / (1 + Real.exp x)
theorem fermiDirac_def (x : ℝ) : fermiDirac x = 2 / (1 + Real.exp x) := by rfl

/-- At the Fermi level (`x = 0`), the spin-paired Fermi–Dirac occupation equals `1`. -/
@[simp] theorem fermiDirac_zero : fermiDirac 0 = 1 := by
  rw [fermiDirac_def, Real.exp_zero]; norm_num

/-- `fermiDirac x` is strictly positive for all `x : ℝ`. -/
theorem fermiDirac_pos (x : ℝ) : 0 < fermiDirac x := by
  rw [fermiDirac_def]; have hexp : 0 < Real.exp x := Real.exp_pos x; positivity

/-- `fermiDirac x` is strictly bounded above by `2` for all `x : ℝ`. -/
theorem fermiDirac_lt_two (x : ℝ) : fermiDirac x < 2 := by
  rw [fermiDirac_def, div_lt_iff₀ (by linarith [Real.exp_pos x])]; linarith [Real.exp_pos x]

/-- Particle–hole reflection symmetry `f_FD(x) + f_FD(-x) = 2`. -/
theorem fermiDirac_add_neg (x : ℝ) : fermiDirac x + fermiDirac (-x) = 2 := by
  rw [fermiDirac_def, fermiDirac_def, Real.exp_neg]
  have hexp : 0 < Real.exp x := Real.exp_pos x
  have h1 : 1 + Real.exp x ≠ 0 := by linarith
  have h2 : 1 + (Real.exp x)⁻¹ ≠ 0 := by positivity
  field_simp; ring

/-- The Fermi–Dirac occupation function is strictly decreasing on `ℝ`. -/
theorem strictAnti_fermiDirac : StrictAnti fermiDirac := fun x y hxy ↦ by
  rw [fermiDirac_def, fermiDirac_def]
  exact div_lt_div_of_pos_left two_pos (by linarith [Real.exp_pos x])
    (by linarith [Real.exp_strictMono hxy])

/-- Exact derivative `HasDerivAt` of `fermiDirac` at any `x : ℝ`. -/
theorem hasDerivAt_fermiDirac (x : ℝ) :
    HasDerivAt fermiDirac (-2 * Real.exp x / (1 + Real.exp x) ^ 2) x := by
  have hdenom : 1 + Real.exp x ≠ 0 := by linarith [Real.exp_pos x]
  have hdiv := HasDerivAt.div (hasDerivAt_const x (2 : ℝ))
    ((hasDerivAt_const x (1 : ℝ)).add (Real.hasDerivAt_exp x)) hdenom
  have hfun : (fun y : ℝ ↦ 2 / (1 + Real.exp y)) = fermiDirac :=
    funext fun y ↦ (fermiDirac_def y).symm
  have hval : (0 * (1 + Real.exp x) - 2 * (0 + Real.exp x)) / (1 + Real.exp x) ^ 2 =
      -2 * Real.exp x / (1 + Real.exp x) ^ 2 := by ring
  exact hfun ▸ hval ▸ hdiv

/-- Closed-form derivative `deriv fermiDirac x = -2 exp x / (1 + exp x)^2`. -/
theorem deriv_fermiDirac (x : ℝ) :
    deriv fermiDirac x = -2 * Real.exp x / (1 + Real.exp x) ^ 2 :=
  (hasDerivAt_fermiDirac x).deriv

/-- The derivative of `fermiDirac` is strictly negative everywhere on `ℝ`. -/
theorem deriv_fermiDirac_neg (x : ℝ) : deriv fermiDirac x < 0 := by
  rw [deriv_fermiDirac]
  have hexp : 0 < Real.exp x := Real.exp_pos x
  exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (by linarith))

/-- Finite-temperature smearing occupation `f((ε - ε_F) / T)` associated with smearing profile `f`,
temperature `T`, Fermi level `εF`, and orbital eigenvalue `ε`. -/
noncomputable def smearingOccupation (f : ℝ → ℝ) (T εF ε : ℝ) : ℝ := f ((ε - εF) / T)
theorem smearingOccupation_def (f : ℝ → ℝ) (T εF ε : ℝ) :
    smearingOccupation f T εF ε = f ((ε - εF) / T) := by rfl

/-- Evaluating `smearingOccupation` directly at the Fermi level yields `f 0`. -/
@[simp] theorem smearingOccupation_eq_at_fermiLevel (f : ℝ → ℝ) (T εF : ℝ) :
    smearingOccupation f T εF εF = f 0 := by rw [smearingOccupation_def, sub_self, zero_div]

/-- For any strictly decreasing smearing profile `f` and positive temperature `T > 0`,
`ε ↦ smearingOccupation f T εF ε` is strictly decreasing. -/
theorem strictAnti_smearingOccupation {f : ℝ → ℝ} (hf : StrictAnti f) {T : ℝ} (hT : 0 < T)
    (εF : ℝ) : StrictAnti (smearingOccupation f T εF) := fun _ _ hab ↦
  hf (div_lt_div_of_pos_right (sub_lt_sub_right hab εF) hT)

/-- At positive smearing temperature `T > 0`, Fermi–Dirac orbital occupation is strictly
decreasing in the orbital energy `ε`. -/
theorem strictAnti_smearingOccupation_fermiDirac {T : ℝ} (hT : 0 < T) (εF : ℝ) :
    StrictAnti (smearingOccupation fermiDirac T εF) :=
  strictAnti_smearingOccupation strictAnti_fermiDirac hT εF

/-- Eigenvalue gap deduction from strict occupation separation: if `f` is strictly decreasing,
`T > 0`, and `smearingOccupation f T εF ε_unocc < smearingOccupation f T εF ε_occ`, then
`ε_occ < ε_unocc`. -/
theorem lt_of_smearingOccupation_lt {f : ℝ → ℝ} (hf : StrictAnti f) {T : ℝ} (hT : 0 < T)
    {εF ε_occ ε_unocc : ℝ}
    (hocc : smearingOccupation f T εF ε_unocc < smearingOccupation f T εF ε_occ) :
    ε_occ < ε_unocc :=
  (strictAnti_smearingOccupation hf hT εF).lt_iff_gt.mp hocc

/-- Eigenvalue gap deduction from an occupation cutoff threshold `ε_occ_tol`: if `f` is strictly
decreasing, `T > 0`, `smearingOccupation f T εF ε_unocc ≤ ε_occ_tol`, and
`ε_occ_tol < smearingOccupation f T εF ε_occ`, then `ε_occ < ε_unocc`. -/
theorem lt_of_smearingOccupation_threshold {f : ℝ → ℝ} (hf : StrictAnti f) {T : ℝ} (hT : 0 < T)
    {εF ε_occ ε_unocc ε_occ_tol : ℝ}
    (hunocc : smearingOccupation f T εF ε_unocc ≤ ε_occ_tol)
    (hocc : ε_occ_tol < smearingOccupation f T εF ε_occ) :
    ε_occ < ε_unocc :=
  lt_of_smearingOccupation_lt hf hT (hunocc.trans_lt hocc)

/-- Fermi–Dirac specialization of `lt_of_smearingOccupation_lt`. -/
theorem lt_of_smearingOccupation_fermiDirac_lt {T : ℝ} (hT : 0 < T) {εF ε_occ ε_unocc : ℝ}
    (hocc : smearingOccupation fermiDirac T εF ε_unocc <
      smearingOccupation fermiDirac T εF ε_occ) :
    ε_occ < ε_unocc :=
  lt_of_smearingOccupation_lt strictAnti_fermiDirac hT hocc

/-- Fermi–Dirac specialization of `lt_of_smearingOccupation_threshold`. -/
theorem lt_of_smearingOccupation_fermiDirac_threshold {T : ℝ} (hT : 0 < T)
    {εF ε_occ ε_unocc ε_occ_tol : ℝ}
    (hunocc : smearingOccupation fermiDirac T εF ε_unocc ≤ ε_occ_tol)
    (hocc : ε_occ_tol < smearingOccupation fermiDirac T εF ε_occ) :
    ε_occ < ε_unocc :=
  lt_of_smearingOccupation_threshold strictAnti_fermiDirac hT hunocc hocc

/-- Chain-rule derivative `(1 / T) * f_FD'((ε - ε_F) / T)` of
`smearingOccupation fermiDirac T εF`. -/
theorem hasDerivAt_smearingOccupation_fermiDirac (T εF ε : ℝ) :
    HasDerivAt (smearingOccupation fermiDirac T εF)
      ((1 / T) * deriv fermiDirac ((ε - εF) / T)) ε := by
  have hlin : HasDerivAt (fun x : ℝ ↦ (x - εF) / T) (1 / T) ε :=
    ((hasDerivAt_id ε).sub_const εF).div_const T
  have hcomp := (hasDerivAt_fermiDirac ((ε - εF) / T)).differentiableAt.hasDerivAt.comp ε hlin
  have hfun : (fermiDirac ∘ fun x : ℝ ↦ (x - εF) / T) = smearingOccupation fermiDirac T εF :=
    funext fun x ↦ (smearingOccupation_def fermiDirac T εF x).symm
  rw [hfun, mul_comm] at hcomp
  exact hcomp

/-- Closed-form derivative `(1 / T) * deriv fermiDirac ((ε - ε_F) / T)` of Fermi–Dirac smearing
occupation. -/
theorem deriv_smearingOccupation_fermiDirac (T εF ε : ℝ) :
    deriv (smearingOccupation fermiDirac T εF) ε =
      (1 / T) * deriv fermiDirac ((ε - εF) / T) :=
  (hasDerivAt_smearingOccupation_fermiDirac T εF ε).deriv

/-- First-order Fermi-level shift `δε_F = (∑ n, f'_n δε_n) / (∑ n, f'_n)` determined by charge
conservation across `Nocc` occupied orbitals. -/
noncomputable def fermiLevelShift {Nocc : ℕ} (fDeriv δε : Fin Nocc → ℝ) : ℝ :=
  (∑ n, fDeriv n * δε n) / (∑ n, fDeriv n)
theorem fermiLevelShift_def {Nocc : ℕ} (fDeriv δε : Fin Nocc → ℝ) :
    fermiLevelShift fDeriv δε = (∑ n, fDeriv n * δε n) / (∑ n, fDeriv n) := by rfl

/-- First-order orbital occupation shift `δf_n = f'_n (δε_n - δε_F)`. -/
noncomputable def occupationShift {Nocc : ℕ} (fDeriv δε : Fin Nocc → ℝ) (n : Fin Nocc) : ℝ :=
  fDeriv n * (δε n - fermiLevelShift fDeriv δε)
theorem occupationShift_def {Nocc : ℕ} (fDeriv δε : Fin Nocc → ℝ) (n : Fin Nocc) :
    occupationShift fDeriv δε n = fDeriv n * (δε n - fermiLevelShift fDeriv δε) := by rfl

private lemma sum_fDeriv_neg {Nocc : ℕ} [NeZero Nocc] {fDeriv : Fin Nocc → ℝ}
    (hneg : ∀ n : Fin Nocc, fDeriv n < 0) : ∑ n : Fin Nocc, fDeriv n < 0 :=
  Finset.sum_neg (fun n _ ↦ hneg n) Finset.univ_nonempty

/-- For `[NeZero Nocc]` and `T > 0`, the Fermi–Dirac occupation derivatives
`f'_n = (1 / T) * f_FD'((ε_n - ε_F) / T)` have strictly negative sum. -/
theorem sum_fermiDirac_fDeriv_neg {Nocc : ℕ} [NeZero Nocc] {T : ℝ} (hT : 0 < T)
    (εF : ℝ) (ε : Fin Nocc → ℝ) :
    ∑ n : Fin Nocc, (1 / T) * deriv fermiDirac ((ε n - εF) / T) < 0 :=
  sum_fDeriv_neg fun n ↦ mul_neg_of_pos_of_neg (one_div_pos.mpr hT)
    (deriv_fermiDirac_neg ((ε n - εF) / T))

/-- Charge conservation: whenever `∑ n, fDeriv n ≠ 0`, the first-order occupation shifts sum to
zero (`∑ n, δf_n = 0`). -/
theorem sum_occupationShift_eq_zero {Nocc : ℕ} {fDeriv δε : Fin Nocc → ℝ}
    (hsum : ∑ n : Fin Nocc, fDeriv n ≠ 0) :
    ∑ n : Fin Nocc, occupationShift fDeriv δε n = 0 := by
  simp only [occupationShift_def, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    fermiLevelShift_def]
  rw [mul_div_cancel₀ _ hsum, sub_self]

/-- Unconditional Fermi–Dirac charge conservation for `[NeZero Nocc]` and `T > 0`. -/
theorem sum_occupationShift_fermiDirac_eq_zero {Nocc : ℕ} [NeZero Nocc] {T : ℝ} (hT : 0 < T)
    (εF : ℝ) (ε δε : Fin Nocc → ℝ) :
    ∑ n : Fin Nocc,
      occupationShift (fun k ↦ (1 / T) * deriv fermiDirac ((ε k - εF) / T)) δε n = 0 :=
  sum_occupationShift_eq_zero (sum_fermiDirac_fDeriv_neg hT εF ε).ne

/-- Uniqueness of the charge-conserving Fermi-level shift: when `∑ n, fDeriv n ≠ 0`, a scalar
`δμ : ℝ` satisfies `∑ n, fDeriv n * (δε n - δμ) = 0` if and only if
`δμ = fermiLevelShift fDeriv δε`. -/
theorem sum_mul_sub_eq_zero_iff_eq_fermiLevelShift {Nocc : ℕ} {fDeriv δε : Fin Nocc → ℝ}
    (hsum : ∑ n : Fin Nocc, fDeriv n ≠ 0) (δμ : ℝ) :
    (∑ n : Fin Nocc, fDeriv n * (δε n - δμ) = 0) ↔ δμ = fermiLevelShift fDeriv δε := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, fermiLevelShift_def]
  rw [sub_eq_zero, eq_comm, eq_div_iff hsum, mul_comm]

/-! ### 3. Plane-Wave Zero-Padding, Transforms, and Projectors -/

/-- Complex zero-padding matrix `Z ∈ M_{Ng × Nb}(ℂ)` along `ι : Fin Nb ↪ Fin Ng`. -/
def planeWaveZeroPad {Ng Nb : ℕ} (ι : Fin Nb ↪ Fin Ng) : Matrix (Fin Ng) (Fin Nb) ℂ :=
  (Matrix.colSelectMatrix (Fin Ng) ι).map Complex.ofReal
theorem planeWaveZeroPad_def {Ng Nb : ℕ} (ι : Fin Nb ↪ Fin Ng) :
    planeWaveZeroPad ι = (Matrix.colSelectMatrix (Fin Ng) ι).map Complex.ofReal := by rfl
@[simp, grind =] theorem planeWaveZeroPad_apply {Ng Nb : ℕ} (ι : Fin Nb ↪ Fin Ng) (i : Fin Ng)
    (j : Fin Nb) : planeWaveZeroPad ι i j = if i = ι j then 1 else 0 := by
  rw [planeWaveZeroPad_def, Matrix.map_apply, Matrix.colSelectMatrix_apply]; split_ifs <;> simp

/-- Because `planeWaveZeroPad ι` is real-valued, `(planeWaveZeroPad ι)ᴴ = (planeWaveZeroPad ι)ᵀ`. -/
@[simp] theorem conjTranspose_planeWaveZeroPad {Ng Nb : ℕ} (ι : Fin Nb ↪ Fin Ng) :
    (planeWaveZeroPad ι)ᴴ = (planeWaveZeroPad ι)ᵀ := by
  ext j i
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, planeWaveZeroPad_apply]
  split_ifs <;> simp

/-- The zero-padding matrix `planeWaveZeroPad ι` has orthonormal columns (`Zᴴ * Z = 1`). -/
theorem isUnitaryCols_planeWaveZeroPad {Ng Nb : ℕ} (ι : Fin Nb ↪ Fin Ng) :
    (planeWaveZeroPad ι).IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff, conjTranspose_planeWaveZeroPad]
  ext j₁ j₂
  rcases eq_or_ne j₁ j₂ with rfl | hne
  · simp [Matrix.mul_apply]
  · rw [Matrix.one_apply_ne hne, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases eq_or_ne i (ι j₁) with rfl | hi <;> simp [*, ι.injective.ne hne]

/-- Real-space quadrature / Fourier normalization weight `w = √|Ω| / √Ng`. -/
noncomputable def gridWeight (Ωvol : ℝ) (Ng : ℕ) : ℝ := Real.sqrt Ωvol / Real.sqrt Ng
theorem gridWeight_def (Ωvol : ℝ) (Ng : ℕ) :
    gridWeight Ωvol Ng = Real.sqrt Ωvol / Real.sqrt Ng := by rfl

/-- `gridWeight Ωvol Ng` is always nonnegative. -/
theorem gridWeight_nonneg (Ωvol : ℝ) (Ng : ℕ) : 0 ≤ gridWeight Ωvol Ng :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- For positive cell volume `Ωvol > 0` and nonempty grid `Ng > 0`, `gridWeight Ωvol Ng > 0`. -/
theorem gridWeight_pos {Ωvol : ℝ} {Ng : ℕ} (hΩ : 0 < Ωvol) (hNg : 0 < Ng) :
    0 < gridWeight Ωvol Ng :=
  div_pos (Real.sqrt_pos.mpr hΩ) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNg))

/-- For positive cell volume `Ωvol > 0` and nonempty grid `Ng > 0`, `gridWeight Ωvol Ng ≠ 0`. -/
theorem gridWeight_ne_zero {Ωvol : ℝ} {Ng : ℕ} (hΩ : 0 < Ωvol) (hNg : 0 < Ng) :
    gridWeight Ωvol Ng ≠ 0 := (gridWeight_pos hΩ hNg).ne'

private lemma norm_inv_gridWeight_ofReal (Ωvol : ℝ) (Ng : ℕ) :
    ‖((gridWeight Ωvol Ng)⁻¹ : ℂ)‖ = Real.sqrt ((Ng : ℝ) / Ωvol) := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (gridWeight_nonneg Ωvol Ng), gridWeight_def,
    inv_div, ← Real.sqrt_div (Nat.cast_nonneg Ng)]

/-- Forward weighted plane-wave transform `F = w • (Zᴴ * W) : ℂ^{Ng} → ℂ^{Nb}`. -/
noncomputable def planeWaveForward (Ωvol : ℝ) {Ng Nb : ℕ}
    (W : Matrix (Fin Ng) (Fin Ng) ℂ) (Z : Matrix (Fin Ng) (Fin Nb) ℂ) :
    Matrix (Fin Nb) (Fin Ng) ℂ :=
  (gridWeight Ωvol Ng : ℂ) • (Zᴴ * W)
theorem planeWaveForward_def (Ωvol : ℝ) {Ng Nb : ℕ}
    (W : Matrix (Fin Ng) (Fin Ng) ℂ) (Z : Matrix (Fin Ng) (Fin Nb) ℂ) :
    planeWaveForward Ωvol W Z = (gridWeight Ωvol Ng : ℂ) • (Zᴴ * W) := by rfl
@[simp, grind =] theorem planeWaveForward_apply (Ωvol : ℝ) {Ng Nb : ℕ}
    (W : Matrix (Fin Ng) (Fin Ng) ℂ) (Z : Matrix (Fin Ng) (Fin Nb) ℂ) (i : Fin Nb) (j : Fin Ng) :
    planeWaveForward Ωvol W Z i j = (gridWeight Ωvol Ng : ℂ) * (Zᴴ * W) i j := by rfl

/-- When `Z` is real-valued (`Zᴴ = Zᵀ`), `planeWaveForward Ωvol W Z = w • (Zᵀ * W)`. -/
theorem planeWaveForward_eq_transpose (Ωvol : ℝ) {Ng Nb : ℕ}
    (W : Matrix (Fin Ng) (Fin Ng) ℂ) {Z : Matrix (Fin Ng) (Fin Nb) ℂ} (hZ : Zᴴ = Zᵀ) :
    planeWaveForward Ωvol W Z = (gridWeight Ωvol Ng : ℂ) • (Zᵀ * W) := by
  rw [planeWaveForward_def, hZ]

/-- On `planeWaveZeroPad ι`, `planeWaveForward` coincides with `w • (Zᵀ * W)`. -/
theorem planeWaveForward_planeWaveZeroPad (Ωvol : ℝ) {Ng Nb : ℕ}
    (W : Matrix (Fin Ng) (Fin Ng) ℂ) (ι : Fin Nb ↪ Fin Ng) :
    planeWaveForward Ωvol W (planeWaveZeroPad ι) =
      (gridWeight Ωvol Ng : ℂ) • ((planeWaveZeroPad ι)ᵀ * W) :=
  planeWaveForward_eq_transpose Ωvol W (conjTranspose_planeWaveZeroPad ι)

/-- Inverse weighted plane-wave transform `F⁻¹ = w⁻¹ • (Wᴴ * Z) : ℂ^{Nb} → ℂ^{Ng}`. -/
noncomputable def planeWaveInverse (Ωvol : ℝ) {Ng Nb : ℕ}
    (W : Matrix (Fin Ng) (Fin Ng) ℂ) (Z : Matrix (Fin Ng) (Fin Nb) ℂ) :
    Matrix (Fin Ng) (Fin Nb) ℂ :=
  ((gridWeight Ωvol Ng)⁻¹ : ℂ) • (Wᴴ * Z)
theorem planeWaveInverse_def (Ωvol : ℝ) {Ng Nb : ℕ}
    (W : Matrix (Fin Ng) (Fin Ng) ℂ) (Z : Matrix (Fin Ng) (Fin Nb) ℂ) :
    planeWaveInverse Ωvol W Z = ((gridWeight Ωvol Ng)⁻¹ : ℂ) • (Wᴴ * Z) := by rfl
@[simp, grind =] theorem planeWaveInverse_apply (Ωvol : ℝ) {Ng Nb : ℕ}
    (W : Matrix (Fin Ng) (Fin Ng) ℂ) (Z : Matrix (Fin Ng) (Fin Nb) ℂ) (i : Fin Ng) (j : Fin Nb) :
    planeWaveInverse Ωvol W Z i j = ((gridWeight Ωvol Ng)⁻¹ : ℂ) * (Wᴴ * Z) i j := by rfl

/-- For unitary `W`, `W⁻¹ = Wᴴ`, so `planeWaveInverse Ωvol W Z = w⁻¹ • (W⁻¹ * Z)`. -/
theorem planeWaveInverse_eq_inv (Ωvol : ℝ) {Ng Nb : ℕ}
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    (Z : Matrix (Fin Ng) (Fin Nb) ℂ) :
    planeWaveInverse Ωvol W Z = ((gridWeight Ωvol Ng)⁻¹ : ℂ) • (W⁻¹ * Z) := by
  have hinv : W⁻¹ = Wᴴ := Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.mp hW)
  rw [planeWaveInverse_def, hinv]

/-- Left-multiplying orthonormal-column `Z` by `Wᴴ` for unitary `W` preserves unitary columns. -/
theorem isUnitaryCols_conjTranspose_mul {Ng Nb : ℕ}
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    {Z : Matrix (Fin Ng) (Fin Nb) ℂ} (hZ : Z.IsUnitaryCols) :
    (Wᴴ * Z).IsUnitaryCols := by
  have hWW : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW
  rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc W, hWW, Matrix.one_mul, Matrix.isUnitaryCols_iff.mp hZ]

/-- Left-inverse identity `F * F⁻¹ = 1` on the `Nb`-dimensional spherical Fourier space. -/
theorem planeWaveForward_mul_planeWaveInverse {Ωvol : ℝ} {Ng Nb : ℕ}
    (hΩ : 0 < Ωvol) (hNg : 0 < Ng)
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    {Z : Matrix (Fin Ng) (Fin Nb) ℂ} (hZ : Z.IsUnitaryCols) :
    planeWaveForward Ωvol W Z * planeWaveInverse Ωvol W Z = 1 := by
  have hw : (gridWeight Ωvol Ng : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (gridWeight_ne_zero hΩ hNg)
  have hWW : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW
  rw [planeWaveForward_def, planeWaveInverse_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ hw, one_smul]
  calc
    (Zᴴ * W) * (Wᴴ * Z) = Zᴴ * (W * Wᴴ) * Z := by simp only [Matrix.mul_assoc]
    _ = Zᴴ * Z := by rw [hWW, Matrix.mul_one]
    _ = 1 := Matrix.isUnitaryCols_iff.mp hZ

/-- Real-space orbital Gram identity: if `Ωvol > 0`, `W` is unitary, `Z` has unitary columns, and
`Φ` has orthonormal Fourier columns, then `(F⁻¹ Φ)ᴴ * (F⁻¹ Φ) = (Ng / Ωvol) • 1`. -/
theorem conjTranspose_planeWaveInverse_mul_self {Ωvol : ℝ} (hΩ : 0 < Ωvol) {Ng Nb Nocc : ℕ}
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    {Z : Matrix (Fin Ng) (Fin Nb) ℂ} (hZ : Z.IsUnitaryCols)
    {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ} (hΦ : Φ.IsUnitaryCols) :
    (planeWaveInverse Ωvol W Z * Φ)ᴴ * (planeWaveInverse Ωvol W Z * Φ) =
      (((Ng : ℝ) / Ωvol : ℝ) : ℂ) • 1 := by
  let U : Matrix (Fin Ng) (Fin Nocc) ℂ := (Wᴴ * Z) * Φ
  have hU : U.IsUnitaryCols := (isUnitaryCols_conjTranspose_mul hW hZ).mul hΦ
  have hsq : ((gridWeight Ωvol Ng)⁻¹) ^ 2 = (Ng : ℝ) / Ωvol := by
    rw [gridWeight_def, inv_div, div_pow, Real.sq_sqrt (Nat.cast_nonneg Ng), Real.sq_sqrt hΩ.le]
  have hmul : planeWaveInverse Ωvol W Z * Φ = (((gridWeight Ωvol Ng)⁻¹ : ℝ) : ℂ) • U := by
    rw [planeWaveInverse_def, ← Complex.ofReal_inv, Matrix.smul_mul]
  rw [hmul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.isUnitaryCols_iff.mp hU, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← sq, hsq]

private lemma l2_opNorm_le_one_of_isUnitaryCols {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Q : Matrix m n ℂ} (hQ : Q.IsUnitaryCols) : ‖Q‖ ≤ 1 := by
  have hsq : ‖Q‖ * ‖Q‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.isUnitaryCols_iff.mp hQ]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg Q]

private lemma l2_opNorm_eq_one_of_isUnitaryCols {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty n] {Q : Matrix m n ℂ} (hQ : Q.IsUnitaryCols) : ‖Q‖ = 1 := by
  obtain ⟨j₀⟩ := ‹Nonempty n›
  have h1 : ‖(1 : Matrix n n ℂ)‖ = 1 :=
    le_antisymm Matrix.l2_opNorm_one_le
      (by simpa only [Matrix.one_apply_eq, norm_one] using
        Matrix.norm_apply_le_l2_opNorm (1 : Matrix n n ℂ) j₀ j₀)
  have hsq : ‖Q‖ * ‖Q‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.isUnitaryCols_iff.mp hQ, h1]
  nlinarith [norm_nonneg Q]

/-- Unconditional Euclidean operator-norm bound `‖planeWaveInverse Ωvol W Z‖ ≤ √(Ng / Ωvol)`
(valid even when `Nb = 0`, `Ng = 0`, or `Ωvol = 0`). -/
theorem l2_opNorm_planeWaveInverse_le {Ωvol : ℝ} (hΩ : 0 ≤ Ωvol) {Ng Nb : ℕ}
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    {Z : Matrix (Fin Ng) (Fin Nb) ℂ} (hZ : Z.IsUnitaryCols) :
    ‖planeWaveInverse Ωvol W Z‖ ≤ Real.sqrt ((Ng : ℝ) / Ωvol) := by
  rcases hΩ.eq_or_lt with rfl | hΩ_pos
  · simp [planeWaveInverse_def, gridWeight_def]
  · rw [planeWaveInverse_def, norm_smul, norm_inv_gridWeight_ofReal]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (l2_opNorm_le_one_of_isUnitaryCols (isUnitaryCols_conjTranspose_mul hW hZ))

/-- Exact Euclidean operator norm `‖planeWaveInverse Ωvol W Z‖ = √(Ng / Ωvol)` when `Ωvol > 0`
and `[NeZero Nb]`. -/
theorem l2_opNorm_planeWaveInverse {Ωvol : ℝ} (hΩ : 0 < Ωvol) {Ng Nb : ℕ} [NeZero Nb]
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    {Z : Matrix (Fin Ng) (Fin Nb) ℂ} (hZ : Z.IsUnitaryCols) :
    ‖planeWaveInverse Ωvol W Z‖ = Real.sqrt ((Ng : ℝ) / Ωvol) := by
  have hgram := conjTranspose_planeWaveInverse_mul_self hΩ hW hZ
    (Matrix.isUnitaryCols_one (m := Fin Nb) (𝕜 := ℂ))
  rw [Matrix.mul_one] at hgram
  have h1 : ‖(1 : Matrix (Fin Nb) (Fin Nb) ℂ)‖ = 1 :=
    l2_opNorm_eq_one_of_isUnitaryCols Matrix.isUnitaryCols_one
  have hsq : ‖planeWaveInverse Ωvol W Z‖ ^ 2 = (Ng : ℝ) / Ωvol := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hgram, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg Ng) hΩ.le), h1, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    (hsq.trans (Real.sq_sqrt (div_nonneg (Nat.cast_nonneg Ng) hΩ.le)).symm)

/-- Occupied orbital projector `P = Φ * Φᴴ ∈ M_{Nb × Nb}(ℂ)` in the spherical plane-wave basis. -/
def occupiedProj {Nb Nocc : ℕ} (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ) : Matrix (Fin Nb) (Fin Nb) ℂ :=
  Φ * Φᴴ
theorem occupiedProj_def {Nb Nocc : ℕ} (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ) :
    occupiedProj Φ = Φ * Φᴴ := by rfl
@[simp, grind =] theorem occupiedProj_apply {Nb Nocc : ℕ} (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    (i j : Fin Nb) : occupiedProj Φ i j = (Φ * Φᴴ) i j := by rfl

/-- Unoccupied orbital projector `Q = 1 - P = 1 - Φ * Φᴴ ∈ M_{Nb × Nb}(ℂ)`. -/
def unoccupiedProj {Nb Nocc : ℕ} (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ) : Matrix (Fin Nb) (Fin Nb) ℂ :=
  1 - occupiedProj Φ
theorem unoccupiedProj_def {Nb Nocc : ℕ} (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ) :
    unoccupiedProj Φ = 1 - occupiedProj Φ := by rfl
@[simp, grind =] theorem unoccupiedProj_apply {Nb Nocc : ℕ} (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    (i j : Fin Nb) :
    unoccupiedProj Φ i j = (1 : Matrix (Fin Nb) (Fin Nb) ℂ) i j - occupiedProj Φ i j := by rfl

/-- `occupiedProj Φ` is Hermitian for every `Φ`. -/
theorem isHermitian_occupiedProj {Nb Nocc : ℕ} (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ) :
    (occupiedProj Φ).IsHermitian := by
  rw [Matrix.IsHermitian, occupiedProj_def, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

/-- `unoccupiedProj Φ` is Hermitian for every `Φ`. -/
theorem isHermitian_unoccupiedProj {Nb Nocc : ℕ} (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ) :
    (unoccupiedProj Φ).IsHermitian := by
  rw [unoccupiedProj_def]; exact Matrix.isHermitian_one.sub (isHermitian_occupiedProj Φ)

/-- Partition of unity `P + Q = 1` on the spherical plane-wave space. -/
@[simp] theorem occupiedProj_add_unoccupiedProj {Nb Nocc : ℕ} (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ) :
    occupiedProj Φ + unoccupiedProj Φ = 1 := by rw [unoccupiedProj_def, add_sub_cancel]

/-- When `Φ` has orthonormal columns, `occupiedProj Φ` is idempotent (`P * P = P`). -/
theorem occupiedProj_mul_self {Nb Nocc : ℕ} {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ}
    (hΦ : Φ.IsUnitaryCols) : occupiedProj Φ * occupiedProj Φ = occupiedProj Φ := by
  rw [occupiedProj_def, Matrix.mul_assoc, ← Matrix.mul_assoc Φᴴ, Matrix.isUnitaryCols_iff.mp hΦ,
    Matrix.one_mul]

/-- When `Φ` has orthonormal columns, `P * Q = 0`. -/
theorem occupiedProj_mul_unoccupiedProj {Nb Nocc : ℕ} {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ}
    (hΦ : Φ.IsUnitaryCols) : occupiedProj Φ * unoccupiedProj Φ = 0 := by
  rw [unoccupiedProj_def, mul_sub, Matrix.mul_one, occupiedProj_mul_self hΦ, sub_self]

/-- When `Φ` has orthonormal columns, `Q * P = 0`. -/
theorem unoccupiedProj_mul_occupiedProj {Nb Nocc : ℕ} {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ}
    (hΦ : Φ.IsUnitaryCols) : unoccupiedProj Φ * occupiedProj Φ = 0 := by
  rw [unoccupiedProj_def, sub_mul, Matrix.one_mul, occupiedProj_mul_self hΦ, sub_self]

/-- When `Φ` has orthonormal columns, `unoccupiedProj Φ` is idempotent (`Q * Q = Q`). -/
theorem unoccupiedProj_mul_self {Nb Nocc : ℕ} {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ}
    (hΦ : Φ.IsUnitaryCols) : unoccupiedProj Φ * unoccupiedProj Φ = unoccupiedProj Φ := by
  calc
    unoccupiedProj Φ * unoccupiedProj Φ
      = unoccupiedProj Φ * (1 - occupiedProj Φ) := by rw [unoccupiedProj_def]
    _ = unoccupiedProj Φ - unoccupiedProj Φ * occupiedProj Φ := by rw [mul_sub, Matrix.mul_one]
    _ = unoccupiedProj Φ := by rw [unoccupiedProj_mul_occupiedProj hΦ, sub_zero]

/-- When `Φ` has orthonormal columns, `P * Φ = Φ`. -/
theorem occupiedProj_mul_self_right {Nb Nocc : ℕ} {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ}
    (hΦ : Φ.IsUnitaryCols) : occupiedProj Φ * Φ = Φ := by
  rw [occupiedProj_def, Matrix.mul_assoc, Matrix.isUnitaryCols_iff.mp hΦ, Matrix.mul_one]

/-- When `Φ` has orthonormal columns, `Q` annihilates the occupied orbitals (`Q * Φ = 0`). -/
theorem unoccupiedProj_mul_occupied {Nb Nocc : ℕ} {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ}
    (hΦ : Φ.IsUnitaryCols) : unoccupiedProj Φ * Φ = 0 := by
  rw [unoccupiedProj_def, Matrix.sub_mul, Matrix.one_mul, occupiedProj_mul_self_right hΦ, sub_self]

/-! ### 4. Orbital Row-Norm Bounds, Sharpness Witnesses, and Real-Part Comparison -/

/-- Any matrix `U : Matrix (Fin Ng) (Fin Nocc) ℂ` with orthonormal columns has maximum Euclidean
row norm at most `1`. -/
theorem maxRowEuclideanNorm_le_one_of_isUnitaryCols {Ng Nocc : ℕ}
    {U : Matrix (Fin Ng) (Fin Nocc) ℂ} (hU : U.IsUnitaryCols) :
    U.maxRowEuclideanNorm ≤ 1 :=
  U.maxRowEuclideanNorm_le_l2_opNorm.trans (l2_opNorm_le_one_of_isUnitaryCols hU)

/-- Any matrix `U : Matrix (Fin Ng) (Fin Nocc) ℂ` with orthonormal columns has maximum Euclidean
row norm at least `√(Nocc / Ng)`. -/
theorem sqrt_div_le_maxRowEuclideanNorm_of_isUnitaryCols {Ng Nocc : ℕ}
    {U : Matrix (Fin Ng) (Fin Nocc) ℂ} (hU : U.IsUnitaryCols) :
    Real.sqrt ((Nocc : ℝ) / (Ng : ℝ)) ≤ U.maxRowEuclideanNorm := by
  have hcol (j : Fin Nocc) : ∑ i : Fin Ng, ‖U i j‖ ^ 2 = 1 := by
    have hjj : ((Uᴴ * U) j j).re = 1 := by
      rw [Matrix.isUnitaryCols_iff.mp hU, Matrix.one_apply_eq, Complex.one_re]
    rw [Matrix.mul_apply, Complex.re_sum] at hjj
    rw [← hjj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hfrob : (Nocc : ℝ) ≤ (Ng : ℝ) * U.maxRowEuclideanNorm ^ 2 := by
    calc
      (Nocc : ℝ) = ∑ _j : Fin Nocc, (1 : ℝ) := by simp
      _ = ∑ j : Fin Nocc, ∑ i : Fin Ng, ‖U i j‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ (hcol j).symm
      _ = ∑ i : Fin Ng, ∑ j : Fin Nocc, ‖U i j‖ ^ 2 := Finset.sum_comm
      _ ≤ ∑ _i : Fin Ng, U.maxRowEuclideanNorm ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ U.sum_norm_sq_row_le_maxRowEuclideanNorm_sq i
      _ = (Ng : ℝ) * U.maxRowEuclideanNorm ^ 2 := by simp
  rcases Nat.eq_zero_or_pos Ng with rfl | hNg_pos
  · simp only [CharP.cast_eq_zero, div_zero, Real.sqrt_zero]; exact U.maxRowEuclideanNorm_nonneg
  · have hdiv : (Nocc : ℝ) / (Ng : ℝ) ≤ U.maxRowEuclideanNorm ^ 2 :=
      (div_le_iff₀' (Nat.cast_pos.mpr hNg_pos)).mpr hfrob
    exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq U.maxRowEuclideanNorm_nonneg)

private lemma maxRowEuclideanNorm_smul {m n : Type*} [Fintype m] [Fintype n]
    (c : ℂ) (M : Matrix m n ℂ) :
    (c • M).maxRowEuclideanNorm = ‖c‖ * M.maxRowEuclideanNorm := by
  have hle (a : ℂ) (N : Matrix m n ℂ) :
      (a • N).maxRowEuclideanNorm ≤ ‖a‖ * N.maxRowEuclideanNorm := by
    have hnn := mul_nonneg (norm_nonneg a) N.maxRowEuclideanNorm_nonneg
    rw [Matrix.maxRowEuclideanNorm_le_iff _ hnn]
    intro i
    have hrow : ∑ j : n, ‖(a • N) i j‖ ^ 2 = ‖a‖ ^ 2 * ∑ j : n, ‖N i j‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    rw [hrow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg a)]
    exact mul_le_mul_of_nonneg_left (N.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i)
      (norm_nonneg a)
  refine le_antisymm (hle c M) ?_
  by_cases hc : c = 0
  · subst hc; simp
  · have hinv := hle c⁻¹ (c • M)
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp hinv

/-- Sharp two-sided real-space orbital row-norm bounds: for `Ωvol > 0`, unitary `W`,
orthonormal-column `Z`, and orthonormal-column `Φ`,
`√(Nocc / Ωvol) ≤ ‖planeWaveInverse Ωvol W Z * Φ‖_{2,∞} ≤ √(Ng / Ωvol)`. -/
theorem maxRowEuclideanNorm_planeWaveInverse_mul_bounds {Ωvol : ℝ} (hΩ : 0 < Ωvol)
    {Ng Nb Nocc : ℕ}
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    {Z : Matrix (Fin Ng) (Fin Nb) ℂ} (hZ : Z.IsUnitaryCols)
    {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ} (hΦ : Φ.IsUnitaryCols) :
    Real.sqrt ((Nocc : ℝ) / Ωvol) ≤ (planeWaveInverse Ωvol W Z * Φ).maxRowEuclideanNorm ∧
      (planeWaveInverse Ωvol W Z * Φ).maxRowEuclideanNorm ≤ Real.sqrt ((Ng : ℝ) / Ωvol) := by
  let U : Matrix (Fin Ng) (Fin Nocc) ℂ := (Wᴴ * Z) * Φ
  have hU : U.IsUnitaryCols := (isUnitaryCols_conjTranspose_mul hW hZ).mul hΦ
  rcases Nat.eq_zero_or_pos Ng with rfl | hNg_pos
  · have hNocc0 : Nocc = 0 := Nat.eq_zero_of_le_zero (by simpa using hU.card_le)
    subst hNocc0; simp
  · have hscale : (planeWaveInverse Ωvol W Z * Φ).maxRowEuclideanNorm =
        Real.sqrt ((Ng : ℝ) / Ωvol) * U.maxRowEuclideanNorm := by
      rw [planeWaveInverse_def, Matrix.smul_mul, maxRowEuclideanNorm_smul,
        norm_inv_gridWeight_ofReal]
    rw [hscale]
    refine ⟨?_, mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (maxRowEuclideanNorm_le_one_of_isUnitaryCols hU)⟩
    have hNg_ne : (Ng : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNg_pos.ne'
    have hprod : Real.sqrt ((Nocc : ℝ) / Ωvol) =
        Real.sqrt ((Ng : ℝ) / Ωvol) * Real.sqrt ((Nocc : ℝ) / (Ng : ℝ)) := by
      rw [← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg Ng) hΩ.le)]
      congr 1; field_simp [hNg_ne, hΩ.ne']
    rw [hprod]
    exact mul_le_mul_of_nonneg_left (sqrt_div_le_maxRowEuclideanNorm_of_isUnitaryCols hU)
      (Real.sqrt_nonneg _)

/-- When `Ωvol > 0` and `Nocc > 0`, the real-space occupied orbital matrix has strictly positive
maximum Euclidean row norm. -/
theorem maxRowEuclideanNorm_planeWaveInverse_mul_pos {Ωvol : ℝ} (hΩ : 0 < Ωvol)
    {Ng Nb Nocc : ℕ} (hNocc : 0 < Nocc)
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    {Z : Matrix (Fin Ng) (Fin Nb) ℂ} (hZ : Z.IsUnitaryCols)
    {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ} (hΦ : Φ.IsUnitaryCols) :
    0 < (planeWaveInverse Ωvol W Z * Φ).maxRowEuclideanNorm :=
  (Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hNocc) hΩ)).trans_le
    (maxRowEuclideanNorm_planeWaveInverse_mul_bounds hΩ hW hZ hΦ).1

/-- Lower-bound sharpness: for any `Ωvol > 0` and `1 ≤ Nocc ≤ Nb ≤ Ng`, choosing
`W = Matrix.dftMatrix Ng`, `Z = planeWaveZeroPad ι`, and `Φ = planeWaveZeroPad ι'` (pure plane-wave
orbitals) attains `‖F⁻¹ Φ‖_{2,∞} = √(Nocc / Ωvol)`. -/
theorem exists_planeWaveInverse_maxRowEuclideanNorm_eq_lower
    {Ωvol : ℝ} (hΩ : 0 < Ωvol) {Ng Nb Nocc : ℕ}
    (hNocc : 1 ≤ Nocc) (hNb : Nocc ≤ Nb) (hNg : Nb ≤ Ng) :
    ∃ (ι : Fin Nb ↪ Fin Ng) (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ),
      Matrix.dftMatrix Ng ∈ Matrix.unitaryGroup (Fin Ng) ℂ ∧
      (planeWaveZeroPad ι).IsUnitaryCols ∧
      Φ.IsUnitaryCols ∧
      (planeWaveInverse Ωvol (Matrix.dftMatrix Ng) (planeWaveZeroPad ι) * Φ).maxRowEuclideanNorm =
        Real.sqrt ((Nocc : ℝ) / Ωvol) := by
  have hNg_pos : 0 < Ng := by omega
  have : NeZero Ng := ⟨hNg_pos.ne'⟩
  let ι : Fin Nb ↪ Fin Ng := Fin.castLEEmb hNg
  let ιΦ : Fin Nocc ↪ Fin Nb := Fin.castLEEmb hNb
  let W := Matrix.dftMatrix Ng
  let Z := planeWaveZeroPad ι
  let Φ := planeWaveZeroPad ιΦ
  have hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ := Matrix.dftMatrix_mem_unitaryGroup Ng
  have hZ : Z.IsUnitaryCols := isUnitaryCols_planeWaveZeroPad ι
  have hΦ : Φ.IsUnitaryCols := isUnitaryCols_planeWaveZeroPad ιΦ
  refine ⟨ι, Φ, hW, hZ, hΦ, le_antisymm ?_
    (maxRowEuclideanNorm_planeWaveInverse_mul_bounds hΩ hW hZ hΦ).1⟩
  have hentry (i : Fin Ng) (j : Fin Nocc) :
      ((Wᴴ * Z) * Φ) i j = star (Matrix.dftMatrix Ng (ι (ιΦ j)) i) := by
    rw [Matrix.mul_assoc]
    have hZΦ (r : Fin Ng) : (Z * Φ) r j = if r = ι (ιΦ j) then 1 else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (ιΦ j)]
      · simp [Z, Φ]
      · intro b _ hb; simp [Φ, hb]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [Matrix.mul_apply, Finset.sum_eq_single (ι (ιΦ j))]
    · simp [W, hZΦ]
    · intro r _ hr; simp [hZΦ, hr]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hmod_sq (i : Fin Ng) (j : Fin Nocc) :
      ‖((Wᴴ * Z) * Φ) i j‖ ^ 2 = (Ng : ℝ)⁻¹ := by
    rw [hentry, norm_star, Matrix.dftMatrix_apply, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg Ng),
      show -2 * Real.pi * Complex.I * ((ι (ιΦ j) : Fin Ng) : ℂ) * (i : ℂ) / (Ng : ℂ) =
        ((-2 * Real.pi * ((ι (ιΦ j) : Fin Ng) : ℝ) * (i : ℝ) / (Ng : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, inv_pow, Real.sq_sqrt (Nat.cast_nonneg Ng)]
  have hU_le : ((Wᴴ * Z) * Φ).maxRowEuclideanNorm ≤ Real.sqrt ((Nocc : ℝ) / (Ng : ℝ)) := by
    rw [Matrix.maxRowEuclideanNorm_le_iff _ (Real.sqrt_nonneg _)]
    intro i; apply Real.sqrt_le_sqrt
    simp_rw [hmod_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      div_eq_mul_inv]
    exact le_rfl
  have hNg_ne : (Ng : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNg_pos.ne'
  rw [planeWaveInverse_def, Matrix.smul_mul, maxRowEuclideanNorm_smul, norm_inv_gridWeight_ofReal]
  calc
    Real.sqrt ((Ng : ℝ) / Ωvol) * ((Wᴴ * Z) * Φ).maxRowEuclideanNorm
      ≤ Real.sqrt ((Ng : ℝ) / Ωvol) * Real.sqrt ((Nocc : ℝ) / (Ng : ℝ)) :=
        mul_le_mul_of_nonneg_left hU_le (Real.sqrt_nonneg _)
    _ = Real.sqrt ((Nocc : ℝ) / Ωvol) := by
        rw [← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg Ng) hΩ.le)]
        congr 1; field_simp [hNg_ne, hΩ.ne']

/-- Upper-bound sharpness: for any `Ωvol > 0` with `Ng = 2`, `Nb = 2`, `Nocc = 1`, localizing a
single normalized orbital at grid point `0` attains `‖F⁻¹ Φ‖_{2,∞} = √(2 / Ωvol)`. -/
theorem exists_planeWaveInverse_maxRowEuclideanNorm_eq_upper {Ωvol : ℝ} (hΩ : 0 < Ωvol) :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℂ) (Z : Matrix (Fin 2) (Fin 2) ℂ)
      (Φ : Matrix (Fin 2) (Fin 1) ℂ),
      W ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      Z.IsUnitaryCols ∧
      Φ.IsUnitaryCols ∧
      (planeWaveInverse Ωvol W Z * Φ).maxRowEuclideanNorm = Real.sqrt ((2 : ℝ) / Ωvol) := by
  let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.dftMatrix 2
  let Z : Matrix (Fin 2) (Fin 2) ℂ := 1
  let Z₀ : Matrix (Fin 2) (Fin 1) ℂ := planeWaveZeroPad (Fin.castLEEmb (by decide : 1 ≤ 2))
  let Φ : Matrix (Fin 2) (Fin 1) ℂ := W * Z₀
  have hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ := Matrix.dftMatrix_mem_unitaryGroup 2
  have hZ : Z.IsUnitaryCols := Matrix.isUnitaryCols_one
  have hZ₀ : Z₀.IsUnitaryCols := isUnitaryCols_planeWaveZeroPad _
  have hΦ : Φ.IsUnitaryCols := (Matrix.IsUnitaryCols.of_mem_unitaryGroup hW).mul hZ₀
  refine ⟨W, Z, Φ, hW, hZ, hΦ, le_antisymm
    (by simpa using (maxRowEuclideanNorm_planeWaveInverse_mul_bounds hΩ hW hZ hΦ).2) ?_⟩
  have hprod : (Wᴴ * Z) * Φ = Z₀ := by
    change (Wᴴ * 1) * (W * Z₀) = Z₀
    rw [Matrix.mul_one, ← Matrix.mul_assoc, Matrix.dftMatrix_conjTranspose_mul_self 2,
      Matrix.one_mul]
  have hZ₀_ge : (1 : ℝ) ≤ Z₀.maxRowEuclideanNorm := by
    simpa [Z₀] using Z₀.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm 0
  rw [planeWaveInverse_def, Matrix.smul_mul, hprod, maxRowEuclideanNorm_smul,
    norm_inv_gridWeight_ofReal, Nat.cast_ofNat]
  exact le_mul_of_one_le_right (Real.sqrt_nonneg _) hZ₀_ge

/-- Entrywise real part `Re(M) ∈ M_{m × n}(ℝ)` of a complex matrix `M`. -/
def realPartMatrix {m n : Type*} (M : Matrix m n ℂ) : Matrix m n ℝ := M.map Complex.re
theorem realPartMatrix_def {m n : Type*} (M : Matrix m n ℂ) :
    realPartMatrix M = M.map Complex.re := by rfl
@[simp, grind =] theorem realPartMatrix_apply {m n : Type*} (M : Matrix m n ℂ) (i : m) (j : n) :
    realPartMatrix M i j = (M i j).re := by rfl

/-- Entrywise imaginary part `Im(M) ∈ M_{m × n}(ℝ)` of a complex matrix `M`. -/
def imagPartMatrix {m n : Type*} (M : Matrix m n ℂ) : Matrix m n ℝ := M.map Complex.im
theorem imagPartMatrix_def {m n : Type*} (M : Matrix m n ℂ) :
    imagPartMatrix M = M.map Complex.im := by rfl
@[simp, grind =] theorem imagPartMatrix_apply {m n : Type*} (M : Matrix m n ℂ) (i : m) (j : n) :
    imagPartMatrix M i j = (M i j).im := by rfl

private lemma sum_norm_sq_complex_row {m n : Type*} [Fintype n] (M : Matrix m n ℂ) (i : m) :
    ∑ j : n, ‖M i j‖ ^ 2 =
      (∑ j : n, ‖realPartMatrix M i j‖ ^ 2) + ∑ j : n, ‖imagPartMatrix M i j‖ ^ 2 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, realPartMatrix_apply,
    imagPartMatrix_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq, sq]

/-- Dropping the imaginary part never increases the maximum Euclidean row norm:
`‖Re(M)‖_{2,∞} ≤ ‖M‖_{2,∞}`. -/
theorem maxRowEuclideanNorm_realPartMatrix_le {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) :
    (realPartMatrix M).maxRowEuclideanNorm ≤ M.maxRowEuclideanNorm := by
  rw [Matrix.maxRowEuclideanNorm_le_iff _ M.maxRowEuclideanNorm_nonneg]
  intro i
  refine (Real.sqrt_le_sqrt ?_).trans (M.sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i)
  rw [sum_norm_sq_complex_row]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- When `M` has zero imaginary part (`imagPartMatrix M = 0`), replacing `M` by `realPartMatrix M`
preserves the maximum Euclidean row norm exactly. -/
theorem maxRowEuclideanNorm_realPartMatrix_eq_of_imagPart_eq_zero {m n : Type*}
    [Fintype m] [Fintype n] {M : Matrix m n ℂ} (him : imagPartMatrix M = 0) :
    (realPartMatrix M).maxRowEuclideanNorm = M.maxRowEuclideanNorm := by
  refine le_antisymm (maxRowEuclideanNorm_realPartMatrix_le M) ?_
  rw [Matrix.maxRowEuclideanNorm_le_iff _ (realPartMatrix M).maxRowEuclideanNorm_nonneg]
  intro i
  have him_ij (j : n) : imagPartMatrix M i j = 0 := by rw [him]; rfl
  have him_row : ∑ j : n, ‖imagPartMatrix M i j‖ ^ 2 = 0 := by simp_rw [him_ij]; simp
  have hrow : Real.sqrt (∑ j : n, ‖M i j‖ ^ 2) =
      Real.sqrt (∑ j : n, ‖realPartMatrix M i j‖ ^ 2) := by
    rw [sum_norm_sq_complex_row, him_row, add_zero]
  exact hrow.trans_le ((realPartMatrix M).sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm i)

/-- Pythagorean bound relating the maximum Euclidean row norm of `M` to those of its real and
imaginary parts: `‖M‖_{2,∞} ≤ √(‖Re(M)‖_{2,∞}^2 + ‖Im(M)‖_{2,∞}^2)`. -/
theorem maxRowEuclideanNorm_le_sqrt_sq_add_sq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) :
    M.maxRowEuclideanNorm ≤
      Real.sqrt ((realPartMatrix M).maxRowEuclideanNorm ^ 2 +
        (imagPartMatrix M).maxRowEuclideanNorm ^ 2) := by
  rw [Matrix.maxRowEuclideanNorm_le_iff _ (Real.sqrt_nonneg _)]
  intro i; apply Real.sqrt_le_sqrt
  rw [sum_norm_sq_complex_row]
  exact add_le_add ((realPartMatrix M).sum_norm_sq_row_le_maxRowEuclideanNorm_sq i)
    ((imagPartMatrix M).sum_norm_sq_row_le_maxRowEuclideanNorm_sq i)

/-- When the imaginary part of `M` has maximum Euclidean row norm no larger than that of the real
part, `‖M‖_{2,∞} ≤ √2 * ‖Re(M)‖_{2,∞}`. -/
theorem maxRowEuclideanNorm_le_sqrt_two_mul_realPartMatrix {m n : Type*}
    [Fintype m] [Fintype n] {M : Matrix m n ℂ}
    (hle : (imagPartMatrix M).maxRowEuclideanNorm ≤ (realPartMatrix M).maxRowEuclideanNorm) :
    M.maxRowEuclideanNorm ≤ Real.sqrt 2 * (realPartMatrix M).maxRowEuclideanNorm := by
  have hsq : (imagPartMatrix M).maxRowEuclideanNorm ^ 2 ≤
      (realPartMatrix M).maxRowEuclideanNorm ^ 2 :=
    pow_le_pow_left₀ (imagPartMatrix M).maxRowEuclideanNorm_nonneg hle 2
  calc
    M.maxRowEuclideanNorm
      ≤ Real.sqrt ((realPartMatrix M).maxRowEuclideanNorm ^ 2 +
          (imagPartMatrix M).maxRowEuclideanNorm ^ 2) :=
        maxRowEuclideanNorm_le_sqrt_sq_add_sq M
    _ ≤ Real.sqrt (2 * (realPartMatrix M).maxRowEuclideanNorm ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt 2 * (realPartMatrix M).maxRowEuclideanNorm := by
        rw [Real.sqrt_mul two_pos.le, Real.sqrt_sq (realPartMatrix M).maxRowEuclideanNorm_nonneg]

end Papers.arxiv_2505_02319
