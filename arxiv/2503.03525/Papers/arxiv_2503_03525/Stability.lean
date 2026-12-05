module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Anh Nguyen, Arnold Reusken,
   "Discretization error analysis for a radially symmetric harmonic map heat flow problem",
   arXiv:2503.03525, https://arxiv.org/abs/2503.03525, DOI:
   https://doi.org/10.1093/imanum/draf078. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03525.Resolvent
public import Papers.arxiv_2503_03525.ScaledNorms

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Discrete Stability Estimates for Radially Symmetric Harmonic Map Heat Flow

Formalizes Section 3, the Remark 2.1 inhomogeneous discrete stability
extension, and the Section 4 / Section 6 properties of the critical threshold $c_\alpha$ of
Nam Anh Nguyen and Arnold Reusken (`arXiv:2503.03525`,
`HMHFdiscreteRevision.tex`).

## Main declarations (in `Papers.arxiv_2503_03525`)
* `det_ne_zero_and_inv_isEntrywiseNonneg_iff_exists_pos_mulVec_pos`,
  `det_one_add_smul_ne_zero_and_linfty_opNorm_inv_le_one`,
  `hmhfSpatialMatrix`, `isNonsingularMMatrix_hmhfStepMatrix`,
  `linfty_opNorm_inv_hmhfStepMatrix_le_one`,
  `existsUnique_isDiscreteHMHFStep`, `norm_le_of_isDiscreteHMHFSolution`
* `neg_sq_add_boundary_le_gridDiagPow_mul_radialLinearMatrix_mul_gridDiagPow_one`,
  `neg_sq_le_gridDiagPow_mul_radialLinearMatrix_mul_gridDiagPow_one`,
  `boundary_le_radialLinearMatrix_mulVec_one`,
  `isNonsingularMMatrix_conj_gridDiagPow_radialLinearMatrix`,
  `not_isRowDiagDominant_conj_gridDiagPow_two_half`
* `Papers.arxiv_2503_03525.criticalThreshold`,
  `Papers.arxiv_2503_03525.strictAntiOn_criticalThreshold_Ico`,
  `Papers.arxiv_2503_03525.tendsto_criticalThreshold_nhdsWithin_one`,
  `Papers.arxiv_2503_03525.weightedSpatialMatrix`, `Papers.arxiv_2503_03525.weightedStepMatrix`,
  `Papers.arxiv_2503_03525.inhomogDiscreteHMHFSeq`,
  `Papers.arxiv_2503_03525.norm_gridDiagPow_neg_le_of_isDiscreteHMHFSolution`,
  `Papers.arxiv_2503_03525.norm_gridDiagPow_neg_le_of_sin_eq_sq`,
  `Papers.arxiv_2503_03525.norm_le_max_of_isInhomogeneousDiscreteHMHFSolution`,
  `Papers.arxiv_2503_03525.norm_gridDiagPow_neg_le_max_of_isInhomogeneousDiscreteHMHFSolution`
* `Papers.arxiv_2503_03525.symmSpatialMatrix`, `Papers.arxiv_2503_03525.symmStepMatrix`,
  `Papers.arxiv_2503_03525.l2_opNorm_inv_symmStepMatrix_le_one`,
  `Papers.arxiv_2503_03525.l2_opNorm_inv_symmStepMatrix_of_isDiscreteHMHFSolution`,
  `Papers.arxiv_2503_03525.scaledL2Norm_inv_symmStepMatrix_mulVec_le`

## Source correspondence
`HMHFdiscreteRevision.tex`:
* Section 2 (Remark 2.1): `inhomogDiscreteHMHFSeq`, `boundary_le_radialLinearMatrix_mulVec_one`,
  `norm_of_isInhomogeneousDiscreteHMHFStep_le_max`,
  `norm_le_max_of_isInhomogeneousDiscreteHMHFSolution`,
  `norm_gridDiagPow_neg_le_max_of_isInhomogeneousDiscreteHMHFSolution`.
* Section 3: `\label{lemma1}`
  (`det_ne_zero_and_inv_isEntrywiseNonneg_iff_exists_pos_mulVec_pos`), `\label{lemma2}`
  (`det_one_add_smul_ne_zero_and_linfty_opNorm_inv_le_one`), `\label{lemma3}` (`hmhfSpatialMatrix`,
  `existsUnique_isDiscreteHMHFStep`, `norm_le_of_isDiscreteHMHFSolution`), `\label{lemA}` and
  line 320 (`neg_sq_le_gridDiagPow_mul_radialLinearMatrix_mul_gridDiagPow_one`,
  `isNonsingularMMatrix_conj_gridDiagPow_radialLinearMatrix`,
  `not_isRowDiagDominant_conj_gridDiagPow_two_half`), `\label{inter}` and `\label{lemma4}`
  (`criticalThreshold`, `not_exists_sin_two_mul_div_eq_one_on_Ioc`,
  `weightedStepMatrix_mulVec_eq_of_isDiscreteHMHFStep`, `norm_gridDiagPow_neg_le_of_sin_eq_sq`),
  `\label{lemma5}` / `\label{bound1}` (`symmSpatialMatrix`,
  `symmStepMatrix`, `l2_opNorm_inv_symmStepMatrix_le_one`,
  `scaledL2Norm_inv_symmStepMatrix_mulVec_le`).
* Section 4 (line 493) and Section 6 (line 647): `criticalThreshold_zero`,
  `criticalThreshold_sqrt_two_div_pi`, `strictAntiOn_criticalThreshold_Ico`,
  `tendsto_criticalThreshold_nhdsWithin_one`.

## Formalization Notes
None.
-/

@[expose] public section
open scoped Matrix Topology
namespace Papers.arxiv_2503_03525
/-! ### 1. Paper-Form M-Matrix and Resolvent Criteria -/
/-- Fiedler positive-vector criterion for `A.det ≠ 0 ∧ A⁻¹.IsEntrywiseNonneg` on `Z`-matrices. -/
theorem det_ne_zero_and_inv_isEntrywiseNonneg_iff_exists_pos_mulVec_pos {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hZ : A.IsZMatrix) : (A.det ≠ 0 ∧ A⁻¹.IsEntrywiseNonneg) ↔
      ∃ x : Fin N → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (A *ᵥ x) i :=
  (isNonsingularMMatrix_iff_det_ne_zero_and_inv_isEntrywiseNonneg hZ).symm.trans
    (isNonsingularMMatrix_iff_exists_pos_mulVec_pos hZ)
open scoped Matrix.Norms.Operator in
/-- Nonvanishing determinant and `ℓ_∞` resolvent bound `‖(1 + δ • A)⁻¹‖ ≤ 1` for `δ ≥ 0`. -/
theorem det_one_add_smul_ne_zero_and_linfty_opNorm_inv_le_one {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hZ : A.IsZMatrix) (hdom : A.IsRowDiagDominant)
    (hdiag : ∀ i, 0 ≤ A i i) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((1 : Matrix (Fin N) (Fin N) ℝ) + δ • A).det ≠ 0 ∧
      ‖((1 : Matrix (Fin N) (Fin N) ℝ) + δ • A)⁻¹‖ ≤ 1 :=
  ⟨det_one_add_smul_ne_zero_of_isZMatrix_of_isRowDiagDominant hZ hdom hdiag hδ,
    linfty_opNorm_inv_one_add_smul_le_one_of_isZMatrix_of_isRowDiagDominant hZ hdom hdiag hδ⟩
/-! ### 2. Semi-Implicit Euler Step Matrix and Homogeneous Step Contraction -/
private lemma mulVec_eq_iff_eq_inv_mulVec_of_isUnit {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : IsUnit M) (x y : Fin N → ℝ) : M *ᵥ x = y ↔ x = M⁻¹ *ᵥ y := by
  have hdet := (M.isUnit_iff_isUnit_det).mp hM; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
  · rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
private lemma nonlinDiagMatrix_mul_gridDiagPow_eq_diagonal {N : ℕ} (u : Fin N → ℝ) (p : ℝ) :
    nonlinDiagMatrix u * gridDiagPow N p =
      Matrix.diagonal (fun i ↦ hmhfNonlinFactor (u i) * (gridPoint N i) ^ p) := by
  rw [nonlinDiagMatrix_def, gridDiagPow_def, Matrix.diagonal_mul_diagonal]
private lemma hmhfNonlinFactor_apply_nonneg_of_norm_le {N : ℕ} {u : Fin N → ℝ}
    (hu : ‖u‖ ≤ Real.pi / 2) (i : Fin N) : 0 ≤ hmhfNonlinFactor (u i) :=
  hmhfNonlinFactor_nonneg_of_abs_le_pi_div_two ((Real.norm_eq_abs _ ▸ norm_le_pi_norm u i).trans hu)
/-- The discrete radial spatial matrix `radialLinearMatrix N` is a nonsingular `M`-matrix. -/
theorem isNonsingularMMatrix_radialLinearMatrix (N : ℕ) :
    (radialLinearMatrix N).IsNonsingularMMatrix := by
  have hDC := (isNonsingularMMatrix_iff_posDef_of_isZMatrix_of_isSymm
    (isZMatrix_gridDiagMatrix_mul_radialLinearMatrix N)
    (isSymm_gridDiagMatrix_mul_radialLinearMatrix N)).mpr
    (posDef_gridDiagMatrix_mul_radialLinearMatrix N); rw [gridDiagMatrix_def] at hDC
  exact (isNonsingularMMatrix_diagonal_mul_iff_of_pos (gridPoint_pos N)).mp hDC
/-- Spatial operator matrix `M(u) = C + G(u) * D⁻²` for a semi-implicit Euler time step. -/
noncomputable def hmhfSpatialMatrix (N : ℕ) (u : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  radialLinearMatrix N + nonlinDiagMatrix u * gridDiagPow N (-2)
/-- Definitional unfolding of `hmhfSpatialMatrix`. -/
theorem hmhfSpatialMatrix_def (N : ℕ) (u : Fin N → ℝ) :
    hmhfSpatialMatrix N u = radialLinearMatrix N + nonlinDiagMatrix u * gridDiagPow N (-2) := rfl
/-- Resolvent pencil decomposition `hmhfStepMatrix N dt u = 1 + dt • hmhfSpatialMatrix N u`. -/
theorem hmhfStepMatrix_eq_one_add_smul_hmhfSpatialMatrix (N : ℕ) (dt : ℝ) (u : Fin N → ℝ) :
    hmhfStepMatrix N dt u = 1 + dt • hmhfSpatialMatrix N u :=
  (hmhfStepMatrix_def N dt u).trans (by rw [hmhfSpatialMatrix_def])
/-- `hmhfSpatialMatrix N u` is a `Z`-matrix for every `N : ℕ` and `u : Fin N → ℝ`. -/
theorem isZMatrix_hmhfSpatialMatrix (N : ℕ) (u : Fin N → ℝ) :
    (hmhfSpatialMatrix N u).IsZMatrix := by
  rw [hmhfSpatialMatrix_def, nonlinDiagMatrix_mul_gridDiagPow_eq_diagonal]
  exact (isZMatrix_radialLinearMatrix N).add (Matrix.isZMatrix_diagonal _)
/-- Under `‖u‖ ≤ π / 2`, every diagonal entry of `hmhfSpatialMatrix N u` is strictly positive. -/
theorem hmhfSpatialMatrix_diag_pos {N : ℕ} {u : Fin N → ℝ} (hu : ‖u‖ ≤ Real.pi / 2) (i : Fin N) :
    0 < hmhfSpatialMatrix N u i i := by
  rw [hmhfSpatialMatrix_def, Matrix.add_apply, nonlinDiagMatrix_mul_gridDiagPow_eq_diagonal,
    Matrix.diagonal_apply_eq]
  exact add_pos_of_pos_of_nonneg (radialLinearMatrix_diag_pos N i) (mul_nonneg
    (hmhfNonlinFactor_apply_nonneg_of_norm_le hu i) (Real.rpow_pos_of_pos (gridPoint_pos N i) _).le)
/-- Under `‖u‖ ≤ π / 2`, `hmhfSpatialMatrix N u` is weakly row diagonally dominant. -/
theorem isRowDiagDominant_hmhfSpatialMatrix {N : ℕ} {u : Fin N → ℝ} (hu : ‖u‖ ≤ Real.pi / 2) :
    (hmhfSpatialMatrix N u).IsRowDiagDominant := by
  rw [isRowDiagDominant_iff_mulVec_one_nonneg_of_isZMatrix
    (isZMatrix_hmhfSpatialMatrix N u) (fun i ↦ (hmhfSpatialMatrix_diag_pos hu i).le)]
  have hC1 := (isRowDiagDominant_iff_mulVec_one_nonneg_of_isZMatrix
    (isZMatrix_radialLinearMatrix N) (radialLinearMatrix_diag_nonneg N)).mp
    (isRowDiagDominant_radialLinearMatrix N)
  intro i; rw [hmhfSpatialMatrix_def, Matrix.add_mulVec, Pi.add_apply,
    nonlinDiagMatrix_mul_gridDiagPow_eq_diagonal, Matrix.mulVec_diagonal, Pi.one_apply, mul_one]
  exact add_nonneg (hC1 i) (mul_nonneg (hmhfNonlinFactor_apply_nonneg_of_norm_le hu i)
    (Real.rpow_pos_of_pos (gridPoint_pos N i) (-2)).le)
/-- Under `‖u‖ ≤ π / 2`, `hmhfSpatialMatrix N u` is a nonsingular `M`-matrix. -/
theorem isNonsingularMMatrix_hmhfSpatialMatrix {N : ℕ} {u : Fin N → ℝ} (hu : ‖u‖ ≤ Real.pi / 2) :
    (hmhfSpatialMatrix N u).IsNonsingularMMatrix := by
  refine (isNonsingularMMatrix_radialLinearMatrix N).of_le_of_isZMatrix
    (isZMatrix_hmhfSpatialMatrix N u) fun i j ↦ ?_
  rw [hmhfSpatialMatrix_def, Matrix.add_apply, nonlinDiagMatrix_mul_gridDiagPow_eq_diagonal]
  by_cases hij : i = j
  · subst hij; rw [Matrix.diagonal_apply_eq]
    exact le_add_of_nonneg_right (mul_nonneg (hmhfNonlinFactor_apply_nonneg_of_norm_le hu i)
      (Real.rpow_pos_of_pos (gridPoint_pos N i) (-2)).le)
  · rw [Matrix.diagonal_apply_ne _ hij, add_zero]
/-- For `0 ≤ dt` and `‖u‖ ≤ π / 2`, `hmhfStepMatrix N dt u` is a nonsingular `M`-matrix. -/
theorem isNonsingularMMatrix_hmhfStepMatrix {N : ℕ} {dt : ℝ} {u : Fin N → ℝ} (hdt : 0 ≤ dt)
    (hu : ‖u‖ ≤ Real.pi / 2) : (hmhfStepMatrix N dt u).IsNonsingularMMatrix :=
  hmhfStepMatrix_eq_one_add_smul_hmhfSpatialMatrix N dt u ▸
    isNonsingularMMatrix_one_add_smul_of_isZMatrix_of_isRowDiagDominant
      (isZMatrix_hmhfSpatialMatrix N u) (isRowDiagDominant_hmhfSpatialMatrix hu)
      (fun i ↦ (hmhfSpatialMatrix_diag_pos hu i).le) hdt
/-- For `0 ≤ dt` and `‖u‖ ≤ π / 2`, `hmhfStepMatrix N dt u` is invertible as a matrix unit. -/
theorem isUnit_hmhfStepMatrix {N : ℕ} {dt : ℝ} {u : Fin N → ℝ} (hdt : 0 ≤ dt)
    (hu : ‖u‖ ≤ Real.pi / 2) : IsUnit (hmhfStepMatrix N dt u) :=
  (isNonsingularMMatrix_hmhfStepMatrix hdt hu).isUnit
/-- For `0 ≤ dt` and `‖u‖ ≤ π / 2`, `(hmhfStepMatrix N dt u).det ≠ 0`. -/
theorem det_hmhfStepMatrix_ne_zero {N : ℕ} {dt : ℝ} {u : Fin N → ℝ} (hdt : 0 ≤ dt)
    (hu : ‖u‖ ≤ Real.pi / 2) : (hmhfStepMatrix N dt u).det ≠ 0 :=
  (isNonsingularMMatrix_hmhfStepMatrix hdt hu).det_ne_zero
open scoped Matrix.Norms.Operator in
/-- For `0 ≤ dt` and `‖u‖ ≤ π / 2`, `‖(hmhfStepMatrix N dt u)⁻¹‖ ≤ 1` in the `ℓ_∞` matrix norm. -/
theorem linfty_opNorm_inv_hmhfStepMatrix_le_one {N : ℕ} {dt : ℝ} {u : Fin N → ℝ} (hdt : 0 ≤ dt)
    (hu : ‖u‖ ≤ Real.pi / 2) : ‖(hmhfStepMatrix N dt u)⁻¹‖ ≤ 1 :=
  hmhfStepMatrix_eq_one_add_smul_hmhfSpatialMatrix N dt u ▸
    linfty_opNorm_inv_one_add_smul_le_one_of_isZMatrix_of_isRowDiagDominant
      (isZMatrix_hmhfSpatialMatrix N u) (isRowDiagDominant_hmhfSpatialMatrix hu)
      (fun i ↦ (hmhfSpatialMatrix_diag_pos hu i).le) hdt
/-- For `0 ≤ dt`, `‖u‖ ≤ π / 2`, and `v : Fin N → ℝ`, `‖(hmhfStepMatrix N dt u)⁻¹ *ᵥ v‖ ≤ ‖v‖`. -/
theorem norm_inv_hmhfStepMatrix_mulVec_le {N : ℕ} {dt : ℝ} {u : Fin N → ℝ} (hdt : 0 ≤ dt)
    (hu : ‖u‖ ≤ Real.pi / 2) (v : Fin N → ℝ) : ‖(hmhfStepMatrix N dt u)⁻¹ *ᵥ v‖ ≤ ‖v‖ :=
  hmhfStepMatrix_eq_one_add_smul_hmhfSpatialMatrix N dt u ▸
    norm_inv_one_add_smul_mulVec_le (isZMatrix_hmhfSpatialMatrix N u)
      (isRowDiagDominant_hmhfSpatialMatrix hu) (fun i ↦ (hmhfSpatialMatrix_diag_pos hu i).le) hdt v
/-- Unique solvability of `IsDiscreteHMHFStep N dt uCurr uNext` for `0 < dt`, `‖uCurr‖ ≤ π / 2`. -/
theorem existsUnique_isDiscreteHMHFStep {N : ℕ} {dt : ℝ} {uCurr : Fin N → ℝ} (hdt : 0 < dt)
    (hu : ‖uCurr‖ ≤ Real.pi / 2) : ∃! uNext : Fin N → ℝ, IsDiscreteHMHFStep N dt uCurr uNext := by
  have hunit := isUnit_hmhfStepMatrix hdt.le hu
  refine ⟨(hmhfStepMatrix N dt uCurr)⁻¹ *ᵥ uCurr, ?_, fun uNext hstep ↦ ?_⟩
  · dsimp only
    rw [isDiscreteHMHFStep_iff_hmhfStepMatrix hdt.ne', mulVec_eq_iff_eq_inv_mulVec_of_isUnit hunit]
  · dsimp only at hstep; rwa [isDiscreteHMHFStep_iff_hmhfStepMatrix hdt.ne',
      mulVec_eq_iff_eq_inv_mulVec_of_isUnit hunit] at hstep

/-! ### 3. Discrete Power Subsolution and Non-Dominance of `D^(-α) C D^α` -/

private noncomputable abbrev stencilPhi (a b p t : ℝ) : ℝ := a * t ^ p + b * t ^ (p + 1)
private noncomputable abbrev evenStencil (a b p c2 c0 z : ℝ) : ℝ :=
  stencilPhi a b p (1 + z) + stencilPhi a b p (1 - z) - c0 - c2 * (z * z)
private noncomputable abbrev oddStencil (a b p c1 z : ℝ) : ℝ :=
  stencilPhi a b p (1 + z) - stencilPhi a b p (1 - z) - c1 * z
private lemma hasDerivAt_stencilPhi_shift {a b p z : ℝ} (hz : z ∈ Set.Ico (0 : ℝ) 1) :
    HasDerivAt (fun w ↦ stencilPhi a b p (1 + w))
        (stencilPhi (a * p) (b * (p + 1)) (p - 1) (1 + z)) z ∧
      HasDerivAt (fun w ↦ stencilPhi a b p (1 - w))
        (-stencilPhi (a * p) (b * (p + 1)) (p - 1) (1 - z)) z := by
  have hp : 1 + z ≠ 0 := by linarith [hz.1]
  have hm : 1 - z ≠ 0 := by linarith [hz.2]
  have ha : HasDerivAt (fun w ↦ 1 + w) 1 z := by
    convert (hasDerivAt_const z (1 : ℝ)).add (hasDerivAt_id' z) using 1; ring
  have hs : HasDerivAt (fun w ↦ 1 - w) (-1) z := by
    convert (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id' z) using 1; ring
  refine ⟨?_, ?_⟩
  · convert ((ha.rpow_const (p := p) (Or.inl hp)).const_mul a).fun_add
      ((ha.rpow_const (p := p + 1) (Or.inl hp)).const_mul b) using 1
    simp only [stencilPhi]; rw [show p - 1 + 1 = p + 1 - 1 by ring]; ring
  · convert ((hs.rpow_const (p := p) (Or.inl hm)).const_mul a).fun_add
      ((hs.rpow_const (p := p + 1) (Or.inl hm)).const_mul b) using 1
    simp only [stencilPhi]; rw [show p - 1 + 1 = p + 1 - 1 by ring]; ring
private lemma nonpos_Ico_of_hasDerivAt_nonpos {f f' : ℝ → ℝ}
    (hf : ∀ z ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f (f' z) z) (hf0 : f 0 = 0)
    (hf' : ∀ z ∈ Set.Ico (0 : ℝ) 1, f' z ≤ 0) : ∀ z ∈ Set.Ico (0 : ℝ) 1, f z ≤ 0 := by
  have hanti := antitoneOn_of_deriv_nonpos (convex_Ico 0 1)
    (fun z hz ↦ (hf z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hf z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ by rw [(hf z (interior_subset hz)).deriv]; exact hf' z (interior_subset hz))
  exact fun z hz ↦ (hanti ⟨le_rfl, zero_lt_one⟩ hz hz.1).trans_eq hf0
private lemma evenStencil_nonpos_of_second {a b p c2 c0 : ℝ} (h0 : 2 * (a + b) - c0 = 0)
    (h2 : ∀ z ∈ Set.Ico (0 : ℝ) 1,
      evenStencil (a * p * (p - 1)) (b * (p + 1) * p) (p - 2) 0 (2 * c2) z ≤ 0) :
    ∀ z ∈ Set.Ico (0 : ℝ) 1, evenStencil a b p c2 c0 z ≤ 0 := by
  have hd1 : ∀ z ∈ Set.Ico (0 : ℝ) 1, HasDerivAt (evenStencil a b p c2 c0)
      (oddStencil (a * p) (b * (p + 1)) (p - 1) (2 * c2) z) z := fun z hz ↦ by
    obtain ⟨ha, hs⟩ := hasDerivAt_stencilPhi_shift (a := a) (b := b) (p := p) hz
    have hq : HasDerivAt (fun w ↦ c2 * (w * w)) (2 * c2 * z) z := by
      convert ((hasDerivAt_id' z).mul (hasDerivAt_id' z)).const_mul c2 using 1; ring
    convert ((ha.fun_add hs).sub (hasDerivAt_const z c0)).sub hq using 1; ring
  have hd2 : ∀ z ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt (oddStencil (a * p) (b * (p + 1)) (p - 1) (2 * c2))
        (evenStencil (a * p * (p - 1)) (b * (p + 1) * p) (p - 2) 0 (2 * c2) z) z := fun z hz ↦ by
    obtain ⟨ha, hs⟩ := hasDerivAt_stencilPhi_shift (a := a * p) (b := b * (p + 1)) (p := p - 1) hz
    have hl : HasDerivAt (fun w ↦ 2 * c2 * w) (2 * c2) z := by
      convert (hasDerivAt_id' z).const_mul (2 * c2) using 1; ring
    convert (ha.sub hs).sub hl using 1; simp only [evenStencil, stencilPhi]
    rw [show p - 1 - 1 = p - 2 by ring, show p - 1 + 1 = p by ring]; ring
  exact nonpos_Ico_of_hasDerivAt_nonpos hd1 (by simp [evenStencil, stencilPhi]; linarith)
    (nonpos_Ico_of_hasDerivAt_nonpos hd2 (by simp [oddStencil, stencilPhi]) h2)
private lemma rpow_central_stencil_nonpos {α y : ℝ} (hα : α ∈ Set.Icc 0 1)
    (hy : y ∈ Set.Ico 0 1) :
    (1 + y / 2) * (1 + y) ^ α + (1 - y / 2) * (1 - y) ^ α - 2 - α ^ 2 * y ^ 2 ≤ 0 := by
  have hf4 : ∀ z ∈ Set.Ico (0 : ℝ) 1,
      evenStencil ((1 / 2) * α * (α - 1) * (α - 2) * (α - 2 - 1))
        ((1 / 2) * (α + 1) * α * (α - 2 + 1) * (α - 2)) (α - 2 - 2) 0 (2 * 0) z ≤ 0 := fun z hz ↦ by
    have hp : 0 < 1 + z := by linarith [hz.1]
    have hm : 0 < 1 - z := by linarith [hz.2]
    have hrle := Real.rpow_le_rpow_of_nonpos hm (by linarith [hz.1] : 1 - z ≤ 1 + z)
      (by linarith [hα.2] : α - 4 ≤ 0)
    have heq : evenStencil ((1 / 2) * α * (α - 1) * (α - 2) * (α - 2 - 1))
        ((1 / 2) * (α + 1) * α * (α - 2 + 1) * (α - 2)) (α - 2 - 2) 0 (2 * 0) z =
        (α * (1 - α) * (2 - α) / 2) * (-2 * (1 - α) * ((1 + z) ^ (α - 4) + (1 - z) ^ (α - 4)) +
          (α + 1) * z * ((1 + z) ^ (α - 4) - (1 - z) ^ (α - 4))) := by
      simp only [evenStencil, stencilPhi, show α - 2 - 2 = α - 4 by ring]
      rw [Real.rpow_add_one hp.ne', Real.rpow_add_one hm.ne']; ring
    rw [heq]; exact mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (mul_nonneg (mul_nonneg hα.1 (by linarith [hα.2])) (by linarith [hα.2]))
        zero_le_two) (add_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith [hα.2])
          (add_nonneg (Real.rpow_pos_of_pos hp _).le (Real.rpow_pos_of_pos hm _).le))
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith [hα.1]) hz.1) (by linarith)))
  have hf2 := evenStencil_nonpos_of_second (a := (1 / 2) * α * (α - 1))
    (b := (1 / 2) * (α + 1) * α) (p := α - 2) (c2 := 0) (c0 := 2 * α ^ 2) (by ring) hf4
  have hf0 := evenStencil_nonpos_of_second (a := 1 / 2) (b := 1 / 2) (p := α) (c2 := α ^ 2)
    (c0 := 2) (by ring) hf2 y hy
  have heq : evenStencil (1 / 2) (1 / 2) α (α ^ 2) 2 y =
      (1 + y / 2) * (1 + y) ^ α + (1 - y / 2) * (1 - y) ^ α - 2 - α ^ 2 * y ^ 2 := by
    simp only [evenStencil, stencilPhi]; rw [Real.rpow_add_one (by linarith [hy.1] : 1 + y ≠ 0),
      Real.rpow_add_one (by linarith [hy.2] : 1 - y ≠ 0)]; ring
  rwa [← heq]
private lemma rpow_first_row_bound {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    -(α ^ 2) ≤ 2 - (3 / 2 : ℝ) * (2 : ℝ) ^ α := by
  rcases hα.1.eq_or_lt with rfl | hα_pos
  · norm_num
  · let g := fun y : ℝ ↦ (1 + y / 2) * (1 + y) ^ α + (1 - y / 2) * (1 - y) ^ α - 2 - α ^ 2 * y ^ 2
    have hg_cont : Continuous g := ((((by fun_prop : Continuous fun y : ℝ ↦ 1 + y / 2).mul
      ((by fun_prop : Continuous fun y : ℝ ↦ 1 + y).rpow_const fun _ ↦ Or.inr hα_pos.le)).add
      (((by fun_prop : Continuous fun y : ℝ ↦ 1 - y / 2).mul
        ((by fun_prop : Continuous fun y : ℝ ↦ 1 - y).rpow_const
          fun _ ↦ Or.inr hα_pos.le)))).sub continuous_const).sub (by fun_prop)
    have hcl : (1 : ℝ) ∈ closure (Set.Ico 0 1) := by
      rw [closure_Ico (by norm_num : (0 : ℝ) ≠ 1)]; exact Set.right_mem_Icc.mpr zero_le_one
    have h1 : g 1 ≤ 0 := (isClosed_Iic.preimage hg_cont).closure_subset_iff.mpr
      (fun y hy ↦ rpow_central_stencil_nonpos hα hy) hcl
    have hg1 : g 1 = (3 / 2 : ℝ) * (2 : ℝ) ^ α - 2 - α ^ 2 := by
      dsimp only [g]; rw [sub_self, Real.zero_rpow hα_pos.ne', show (1 : ℝ) + 1 = 2 by norm_num]
      ring
    linarith
/-- Refined discrete power subsolution bound for `D^(2 - α) * C * D^α *ᵥ 1` on `α ∈ [0, 1]`. -/
theorem neg_sq_add_boundary_le_gridDiagPow_mul_radialLinearMatrix_mul_gridDiagPow_one (N : ℕ)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) (i : Fin N) :
    -(α ^ 2) + (if (i : ℕ) + 1 = N then (gridPoint N i) ^ (2 - α) *
        ((1 / meshStep N ^ 2) * (1 + 1 / (2 * ((i : ℕ) + 1 : ℝ)))) else 0) ≤
      ((gridDiagPow N (2 - α) * radialLinearMatrix N * gridDiagPow N α) *ᵥ (1 : Fin N → ℝ)) i := by
  let k : ℝ := (i : ℕ) + 1; let h : ℝ := meshStep N; let xi : ℝ := gridPoint N i
  have hk_pos : 0 < k := by dsimp [k]; positivity
  have hh_pos : 0 < h := meshStep_pos N; have hxi_eq : xi = k * h := rfl
  have hxi_pos : 0 < xi := gridPoint_pos N i
  let β : ℝ := (1 / h ^ 2) * (1 + 1 / (2 * k)); let γ : ℝ := (1 / h ^ 2) * (1 - 1 / (2 * k))
  have hxi_pow : xi ^ (2 - α) * xi ^ α = k ^ 2 * h ^ 2 := by
    rw [← Real.rpow_add hxi_pos, show 2 - α + α = (2 : ℝ) by ring, Real.rpow_two, hxi_eq]; ring
  have hmv : ((gridDiagPow N (2 - α) * radialLinearMatrix N * gridDiagPow N α) *ᵥ
      (1 : Fin N → ℝ)) i = xi ^ (2 - α) * ∑ j : Fin N, radialLinearMatrix N i j *
      (gridPoint N j) ^ α := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, gridDiagPow_mulVec_apply]
    congr 1; change ∑ j : Fin N, radialLinearMatrix N i j * (gridDiagPow N α *ᵥ 1) j = _
    exact Finset.sum_congr rfl fun j _ ↦ by rw [gridDiagPow_mulVec_apply, Pi.one_apply, mul_one]
  have hdec : ∀ j : Fin N, radialLinearMatrix N i j * (gridPoint N j) ^ α =
      (if i = j then (2 / h ^ 2) * (gridPoint N j) ^ α else 0) +
      (if (i : ℕ) + 1 = (j : ℕ) then -β * (gridPoint N j) ^ α else 0) +
      (if (j : ℕ) + 1 = (i : ℕ) then -γ * (gridPoint N j) ^ α else 0) := fun j ↦ by
    rw [radialLinearMatrix_apply]; by_cases hij : i = j
    · subst hij; simp [h]
    · by_cases hsup : (i : ℕ) + 1 = (j : ℕ)
      · simp only [hij, ↓reduceIte, hsup, show ¬ ((j : ℕ) + 1 = (i : ℕ)) by omega, zero_add,
          add_zero]; dsimp [β, h, k]; ring
      · by_cases hsub : (j : ℕ) + 1 = (i : ℕ)
        · simp only [hij, ↓reduceIte, hsup, hsub, zero_add]; dsimp [γ, h, k]; ring
        · simp [hij, hsup, hsub]
  rw [hmv, Finset.sum_congr rfl fun j _ ↦ hdec j, Finset.sum_add_distrib, Finset.sum_add_distrib,
    mul_add (xi ^ (2 - α)), mul_add (xi ^ (2 - α))]
  have hd_val : xi ^ (2 - α) *
      (∑ j : Fin N, if i = j then (2 / h ^ 2) * (gridPoint N j) ^ α else 0) = 2 * k ^ 2 := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [show xi ^ (2 - α) * ((2 / h ^ 2) * xi ^ α) = (2 / h ^ 2) * (xi ^ (2 - α) * xi ^ α) by ring,
      hxi_pow]; field_simp [hh_pos.ne']
  have hsup_val : xi ^ (2 - α) *
      (∑ j : Fin N, if (i : ℕ) + 1 = (j : ℕ) then -β * (gridPoint N j) ^ α else 0) -
      (if (i : ℕ) + 1 = N then xi ^ (2 - α) * β else 0) =
      -k ^ 2 * (1 + 1 / (2 * k)) * (1 + 1 / k) ^ α := by
    by_cases hlast : (i : ℕ) + 1 = N
    · rw [Finset.sum_eq_zero fun j _ ↦ by simp [show (i : ℕ) + 1 ≠ (j : ℕ) by omega],
        mul_zero, zero_sub]; simp only [hlast, ↓reduceIte]
      have hk1h : (k + 1) * h = 1 := by
        rw [show k = (N : ℝ) by dsimp [k]; exact_mod_cast hlast]; exact nat_add_one_mul_meshStep N
      have h1k : 1 + 1 / k = xi⁻¹ := by rw [hxi_eq]; field_simp [hk_pos.ne', hh_pos.ne']; linarith
      rw [h1k, Real.inv_rpow hxi_pos.le, ← Real.rpow_neg hxi_pos.le, show xi ^ (2 - α) =
        xi ^ 2 * xi ^ (-α) by
        rw [← Real.rpow_two, ← Real.rpow_add hxi_pos, show (2 : ℝ) + -α = 2 - α by ring], hxi_eq]
      dsimp [β]; field_simp [hh_pos.ne']
    · have hlt : (i : ℕ) + 1 < N := by omega
      simp only [hlast, ↓reduceIte, sub_zero]; rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hlt⟩]
      · simp only [↓reduceIte]; have hgp : gridPoint N ⟨(i : ℕ) + 1, hlt⟩ = xi * (1 + 1 / k) := by
          rw [gridPoint_def, hxi_eq]; dsimp [k, h]; push_cast; field_simp [hk_pos.ne']
        rw [hgp, Real.mul_rpow hxi_pos.le (by positivity), show xi ^ (2 - α) *
          (-β * (xi ^ α * (1 + 1 / k) ^ α)) = -β * (xi ^ (2 - α) * xi ^ α) * (1 + 1 / k) ^ α by
          ring, hxi_pow]; dsimp [β]; field_simp [hh_pos.ne']
      · intro b _ hb; simp [show (i : ℕ) + 1 ≠ (b : ℕ) from fun heq ↦ hb (Fin.ext heq.symm)]
      · intro habs; exact (habs (Finset.mem_univ _)).elim
  suffices hmain : -(α ^ 2) ≤ 2 * k ^ 2 + (-k ^ 2 * (1 + 1 / (2 * k)) * (1 + 1 / k) ^ α) +
      xi ^ (2 - α) * (∑ j : Fin N, if (j : ℕ) + 1 = (i : ℕ) then -γ * (gridPoint N j) ^ α else 0) by
    rw [hd_val]; change -(α ^ 2) + (if (i : ℕ) + 1 = N then xi ^ (2 - α) * β else 0) ≤ _
    linarith [hsup_val, hmain]
  by_cases hi0 : (i : ℕ) = 0
  · rw [Finset.sum_eq_zero fun j _ ↦ by simp [show (j : ℕ) + 1 ≠ (i : ℕ) by omega], mul_zero,
      add_zero, show k = 1 by simp [k, hi0], show (1 : ℝ) + 1 / 1 = 2 by norm_num]
    convert rpow_first_row_bound hα using 1; ring
  · let prev : Fin N := ⟨(i : ℕ) - 1, by omega⟩
    have hk2 : (2 : ℝ) ≤ k := by dsimp [k]; exact_mod_cast (show 2 ≤ (i : ℕ) + 1 by omega)
    have h1mk : 0 ≤ 1 - 1 / k := by linarith [div_le_one_of_le₀ (by linarith : 1 ≤ k) hk_pos.le]
    have hsub_val : xi ^ (2 - α) *
        (∑ j : Fin N, if (j : ℕ) + 1 = (i : ℕ) then -γ * (gridPoint N j) ^ α else 0) =
        -k ^ 2 * (1 - 1 / (2 * k)) * (1 - 1 / k) ^ α := by
      rw [Finset.sum_eq_single prev]
      · simp only [show (prev : ℕ) + 1 = (i : ℕ) by simp [prev]; omega, ↓reduceIte]
        have hgp : gridPoint N prev = xi * (1 - 1 / k) := by
          rw [gridPoint_def, hxi_eq]; have hr : ((prev : ℕ) + 1 : ℝ) = (i : ℕ) := by
            exact_mod_cast (show (prev : ℕ) + 1 = (i : ℕ) by simp [prev]; omega)
          rw [show ((prev : ℕ) + 1 : ℝ) = k - 1 by dsimp [k]; linarith]
          dsimp [h]; field_simp [hk_pos.ne']
        rw [hgp, Real.mul_rpow hxi_pos.le h1mk, show xi ^ (2 - α) *
          (-γ * (xi ^ α * (1 - 1 / k) ^ α)) = -γ * (xi ^ (2 - α) * xi ^ α) * (1 - 1 / k) ^ α by
          ring, hxi_pow]; dsimp [γ]; field_simp [hh_pos.ne']
      · intro b _ hb
        simp [show (b : ℕ) + 1 ≠ (i : ℕ) from fun h' ↦ hb (Fin.ext (by simp [prev]; omega))]
      · intro habs; exact (habs (Finset.mem_univ _)).elim
    rw [hsub_val]; have hmul := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k)
      (rpow_central_stencil_nonpos (y := 1 / k) hα ⟨by positivity, (div_lt_one hk_pos).mpr
        (by linarith)⟩)
    have hid : k ^ 2 * ((1 + (1 / k) / 2) * (1 + 1 / k) ^ α +
        (1 - (1 / k) / 2) * (1 - 1 / k) ^ α - 2 - α ^ 2 * (1 / k) ^ 2) =
        -(2 * k ^ 2 + (-k ^ 2 * (1 + 1 / (2 * k)) * (1 + 1 / k) ^ α) +
          (-k ^ 2 * (1 - 1 / (2 * k)) * (1 - 1 / k) ^ α)) - α ^ 2 := by
      field_simp [hk_pos.ne']; ring
    linarith
/-- Discrete power subsolution `-(α ^ 2) ≤ (D^(2 - α) * C * D^α *ᵥ 1) i` for `α ∈ [0, 1]`. -/
theorem neg_sq_le_gridDiagPow_mul_radialLinearMatrix_mul_gridDiagPow_one (N : ℕ) {α : ℝ}
    (hα : α ∈ Set.Icc 0 1) (i : Fin N) : -(α ^ 2) ≤
      ((gridDiagPow N (2 - α) * radialLinearMatrix N * gridDiagPow N α) *ᵥ (1 : Fin N → ℝ)) i := by
  have hslack : 0 ≤ (if (i : ℕ) + 1 = N then (gridPoint N i) ^ (2 - α) *
      ((1 / meshStep N ^ 2) * (1 + 1 / (2 * ((i : ℕ) + 1 : ℝ)))) else 0) := by
    split_ifs
    · exact mul_nonneg (Real.rpow_pos_of_pos (gridPoint_pos N i) _).le (by positivity)
    · exact le_rfl
  linarith [neg_sq_add_boundary_le_gridDiagPow_mul_radialLinearMatrix_mul_gridDiagPow_one N hα i]
/-- Vector-order form `-(α ^ 2) • 1 ≤ (D^(2 - α) * C * D^α) *ᵥ 1` on `Fin N` for `α ∈ [0, 1]`. -/
theorem neg_sq_smul_one_le_gridDiagPow_mul_radialLinearMatrix_mul_gridDiagPow_one (N : ℕ) {α : ℝ}
    (hα : α ∈ Set.Icc 0 1) : -(α ^ 2) • (1 : Fin N → ℝ) ≤
      (gridDiagPow N (2 - α) * radialLinearMatrix N * gridDiagPow N α) *ᵥ (1 : Fin N → ℝ) :=
  fun i ↦ by simpa using neg_sq_le_gridDiagPow_mul_radialLinearMatrix_mul_gridDiagPow_one N hα i
/-- Row-sum lower bound for `radialLinearMatrix N *ᵥ 1` retaining the boundary weight at `N`. -/
theorem boundary_le_radialLinearMatrix_mulVec_one (N : ℕ) (i : Fin N) :
    (if (i : ℕ) + 1 = N then (1 / meshStep N ^ 2) * (1 + 1 / (2 * ((i : ℕ) + 1 : ℝ))) else 0) ≤
      (radialLinearMatrix N *ᵥ (1 : Fin N → ℝ)) i := by
  have h0 := neg_sq_add_boundary_le_gridDiagPow_mul_radialLinearMatrix_mul_gridDiagPow_one N
    (α := 0) ⟨le_rfl, zero_le_one⟩ i
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_add,
    sub_zero, gridDiagPow_zero, Matrix.mul_one] at h0
  rw [← Matrix.mulVec_mulVec, gridDiagPow_mulVec_apply] at h0
  refine le_of_mul_le_mul_left (le_trans ?_ h0) (Real.rpow_pos_of_pos (gridPoint_pos N i) 2)
  split_ifs <;> simp
/-- For every `N : ℕ` and `α : ℝ`, `D^(-α) * C * D^α` is a nonsingular `M`-matrix. -/
theorem isNonsingularMMatrix_conj_gridDiagPow_radialLinearMatrix (N : ℕ) (α : ℝ) :
    (gridDiagPow N (-α) * radialLinearMatrix N * gridDiagPow N α).IsNonsingularMMatrix := by
  rw [gridDiagPow_def N (-α), gridDiagPow_def N α]
  exact isNonsingularMMatrix_mul_diagonal_of_pos
    (isNonsingularMMatrix_diagonal_mul_of_pos (isNonsingularMMatrix_radialLinearMatrix N)
      fun i ↦ Real.rpow_pos_of_pos (gridPoint_pos N i) (-α))
    fun i ↦ Real.rpow_pos_of_pos (gridPoint_pos N i) α
/-- Witness that `D^(-α) * C * D^α` fails weak row diagonal dominance at `N = 2`, `α = 1 / 2`. -/
theorem not_isRowDiagDominant_conj_gridDiagPow_two_half :
    ¬ (gridDiagPow 2 (-1 / 2) * radialLinearMatrix 2 * gridDiagPow 2 (1 / 2)).IsRowDiagDominant :=
  fun hdom ↦ by
  let M := gridDiagPow 2 (-1 / 2) * radialLinearMatrix 2 * gridDiagPow 2 (1 / 2)
  have hrow0 : M.offDiagRowSum 0 ≤ ‖M 0 0‖ := hdom 0
  rw [Matrix.offDiagRowSum_def, show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
    Finset.sum_singleton] at hrow0; have hms : meshStep 2 = 1 / 3 := by rw [meshStep_def]; norm_num
  have hgp0 : gridPoint 2 0 = 1 / 3 := by rw [gridPoint_def, hms]; norm_num
  have hgp1 : gridPoint 2 1 = 2 / 3 := by rw [gridPoint_def, hms]; norm_num
  have hM : ∀ i j : Fin 2, M i j = (gridPoint 2 i) ^ (-1 / 2 : ℝ) * radialLinearMatrix 2 i j *
      (gridPoint 2 j) ^ (1 / 2 : ℝ) := fun i j ↦ by
    simp only [M, gridDiagPow_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hM00 : ‖M 0 0‖ = 18 := by
    rw [hM, hgp0, radialLinearMatrix_apply]; simp only [↓reduceIte, hms]
    rw [show (1 / 3 : ℝ) ^ (-1 / 2 : ℝ) * (2 / (1 / 3 : ℝ) ^ 2) * (1 / 3 : ℝ) ^ (1 / 2 : ℝ) =
      18 * ((1 / 3 : ℝ) ^ (-1 / 2 : ℝ) * (1 / 3 : ℝ) ^ (1 / 2 : ℝ)) by ring,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 3)]; norm_num
  have hc01 : radialLinearMatrix 2 0 1 = -(27 / 2 : ℝ) := by
    rw [radialLinearMatrix_apply, hms]; simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte,
      Fin.val_zero, Nat.cast_zero, zero_add]; norm_num
  have hM01 : ‖M 0 1‖ = (27 / 2 : ℝ) * Real.sqrt 2 := by
    rw [hM, hgp0, hgp1, hc01, show (2 / 3 : ℝ) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (1 / 2 : ℝ) *
        (1 / 3 : ℝ) ^ (1 / 2 : ℝ) from (show (2 / 3 : ℝ) = 2 * (1 / 3) by norm_num) ▸
        Real.mul_rpow zero_le_two (by norm_num), show (1 / 3 : ℝ) ^ (-1 / 2 : ℝ) * -(27 / 2 : ℝ) *
        ((2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ (1 / 2 : ℝ)) = -((27 / 2 : ℝ) *
        (2 : ℝ) ^ (1 / 2 : ℝ)) * ((1 / 3 : ℝ) ^ (-1 / 2 : ℝ) * (1 / 3 : ℝ) ^ (1 / 2 : ℝ)) by ring,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 3), show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num,
      Real.rpow_zero, mul_one, ← Real.sqrt_eq_rpow 2, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (mul_nonneg (by norm_num) (by positivity))]
  have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg 2))
    (hM00 ▸ hM01 ▸ hrow0) 2; rw [mul_pow, Real.sq_sqrt zero_le_two] at hsq; norm_num at hsq
/-! ### 4. Critical Threshold `c_α`, Weighted Stability, and Inhomogeneous Bounds -/

private lemma strictAntiOn_hmhfNonlinFactor_Icc :
    StrictAntiOn hmhfNonlinFactor (Set.Icc 0 (Real.pi / 2)) := fun _ hx _ hy hxy ↦ by
  rw [hmhfNonlinFactor_def, hmhfNonlinFactor_def]
  exact Real.strictAntiOn_sinc_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩
    ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)
private lemma continuous_hmhfNonlinFactor : Continuous hmhfNonlinFactor := by
  rw [show hmhfNonlinFactor = fun y ↦ Real.sinc (2 * y) from funext hmhfNonlinFactor_def]
  exact Real.continuous_sinc.comp (by fun_prop)
/-- Unique solvability of `hmhfNonlinFactor c = α ^ 2` for `c ∈ (0, π / 2]` when `α ∈ [0, 1)`. -/
theorem existsUnique_hmhfNonlinFactor_eq_sq {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    ∃! c : ℝ, c ∈ Set.Ioc 0 (Real.pi / 2) ∧ hmhfNonlinFactor c = α ^ 2 := by
  have hpi2 : hmhfNonlinFactor (Real.pi / 2) = 0 := by
    rw [hmhfNonlinFactor_def, mul_div_cancel₀ _ two_ne_zero, Real.sinc_pi]
  have hsq_lt : α ^ 2 < 1 := by nlinarith [hα.1, hα.2]
  obtain ⟨c, hc_icc, hc_eq⟩ := intermediate_value_Icc' Real.pi_div_two_pos.le
    continuous_hmhfNonlinFactor.continuousOn
    (by rw [hpi2, hmhfNonlinFactor_zero]; exact ⟨sq_nonneg α, hsq_lt.le⟩)
  have hc_pos : 0 < c := lt_of_le_of_ne hc_icc.1 fun h0 ↦ by
    rw [← h0, hmhfNonlinFactor_zero] at hc_eq; linarith
  exact ⟨c, ⟨⟨hc_pos, hc_icc.2⟩, hc_eq⟩, fun c' ⟨hc'_ioc, hc'_eq⟩ ↦
    strictAntiOn_hmhfNonlinFactor_Icc.injOn (Set.Ioc_subset_Icc_self hc'_ioc) hc_icc
      (hc'_eq.trans hc_eq.symm)⟩
/-- Threshold `c_α ∈ (0, π / 2]` solving `sin (2 * c_α) / (2 * c_α) = α ^ 2` on `[0, 1)`. -/
noncomputable def criticalThreshold (α : ℝ) : ℝ :=
  sInf {c : ℝ | α ∈ Set.Ico 0 1 ∧ c ∈ Set.Ioc 0 (Real.pi / 2) ∧ hmhfNonlinFactor c = α ^ 2}
/-- Definitional unfolding of `criticalThreshold`. -/
theorem criticalThreshold_def (α : ℝ) : criticalThreshold α =
    sInf {c : ℝ | α ∈ Set.Ico 0 1 ∧ c ∈ Set.Ioc 0 (Real.pi / 2) ∧ hmhfNonlinFactor c = α ^ 2} := rfl
/-- Characterization of `criticalThreshold α` in `(0, π / 2]` for `α ∈ [0, 1)`. -/
theorem eq_criticalThreshold_iff {α c : ℝ} (hα : α ∈ Set.Ico 0 1) :
    c = criticalThreshold α ↔ c ∈ Set.Ioc 0 (Real.pi / 2) ∧ hmhfNonlinFactor c = α ^ 2 := by
  obtain ⟨c₀, hc₀, huniq⟩ := existsUnique_hmhfNonlinFactor_eq_sq hα
  have hset : {x : ℝ | α ∈ Set.Ico 0 1 ∧ x ∈ Set.Ioc 0 (Real.pi / 2) ∧
      hmhfNonlinFactor x = α ^ 2} = {c₀} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hx1, hx2⟩ ↦ huniq x ⟨hx1, hx2⟩, fun h ↦ h ▸ ⟨hα, hc₀.1, hc₀.2⟩⟩
  rw [criticalThreshold_def, hset, csInf_singleton]; exact ⟨fun h ↦ h ▸ hc₀, fun hc ↦ huniq c hc⟩
/-- For `α ∈ [0, 1)`, `criticalThreshold α ∈ (0, π / 2]`. -/
theorem criticalThreshold_mem_Ioc {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    criticalThreshold α ∈ Set.Ioc 0 (Real.pi / 2) := ((eq_criticalThreshold_iff hα).mp rfl).1
/-- Strict positivity `0 < criticalThreshold α` for `α ∈ [0, 1)`. -/
theorem criticalThreshold_pos {α : ℝ} (hα : α ∈ Set.Ico 0 1) : 0 < criticalThreshold α :=
  (criticalThreshold_mem_Ioc hα).1
/-- Upper bound `criticalThreshold α ≤ π / 2` for `α ∈ [0, 1)`. -/
theorem criticalThreshold_le_pi_div_two {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    criticalThreshold α ≤ Real.pi / 2 := (criticalThreshold_mem_Ioc hα).2
/-- Defining nonlinear factor identity `hmhfNonlinFactor (criticalThreshold α) = α ^ 2`. -/
theorem hmhfNonlinFactor_criticalThreshold {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    hmhfNonlinFactor (criticalThreshold α) = α ^ 2 := ((eq_criticalThreshold_iff hα).mp rfl).2
/-- Sine-quotient identity `sin (2 * c_α) / (2 * c_α) = α ^ 2` for `α ∈ [0, 1)`. -/
theorem sin_two_mul_div_criticalThreshold {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    Real.sin (2 * criticalThreshold α) / (2 * criticalThreshold α) = α ^ 2 := by
  rw [← hmhfNonlinFactor_of_ne_zero (criticalThreshold_pos hα).ne',
    hmhfNonlinFactor_criticalThreshold hα]
/-- Non-extension to `α = 1`: no `c ∈ (0, π / 2]` satisfies `sin (2 * c) / (2 * c) = 1 ^ 2`. -/
theorem not_exists_sin_two_mul_div_eq_one_on_Ioc :
    ¬ ∃ c ∈ Set.Ioc 0 (Real.pi / 2), Real.sin (2 * c) / (2 * c) = 1 ^ 2 := by
  rintro ⟨c, hc, hsin⟩
  have hlt : hmhfNonlinFactor c < hmhfNonlinFactor 0 :=
    strictAntiOn_hmhfNonlinFactor_Icc ⟨le_rfl, Real.pi_div_two_pos.le⟩ ⟨hc.1.le, hc.2⟩ hc.1
  rw [hmhfNonlinFactor_of_ne_zero hc.1.ne', hsin, hmhfNonlinFactor_zero] at hlt
  norm_num at hlt
/-- Lower bound `α ^ 2 ≤ hmhfNonlinFactor y` for `α ∈ [0, 1)` and `|y| ≤ criticalThreshold α`. -/
theorem hmhfNonlinFactor_ge_sq_of_abs_le_criticalThreshold {α y : ℝ} (hα : α ∈ Set.Ico 0 1)
    (hy : |y| ≤ criticalThreshold α) : α ^ 2 ≤ hmhfNonlinFactor y := by
  rw [← hmhfNonlinFactor_criticalThreshold hα, hmhfNonlinFactor_def, hmhfNonlinFactor_def]
  have hc_pos := (criticalThreshold_pos hα).le; have hc_le := criticalThreshold_le_pi_div_two hα
  exact Real.sinc_le_sinc_of_abs_le
    (by rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hc_pos]; linarith)
    (by rw [abs_mul, abs_of_pos two_pos, abs_of_nonneg hc_pos]; linarith)
/-- Evaluation `criticalThreshold 0 = π / 2`. -/
@[simp] theorem criticalThreshold_zero : criticalThreshold 0 = Real.pi / 2 := by
  symm; rw [eq_criticalThreshold_iff ⟨le_rfl, zero_lt_one⟩]
  exact ⟨⟨Real.pi_div_two_pos, le_rfl⟩, by
    rw [hmhfNonlinFactor_def, mul_div_cancel₀ _ two_ne_zero, Real.sinc_pi]; norm_num⟩
/-- Evaluation `criticalThreshold √(2 / π) = π / 4`. -/
theorem criticalThreshold_sqrt_two_div_pi :
    criticalThreshold (Real.sqrt (2 / Real.pi)) = Real.pi / 4 := by
  have h2pi_pos : 0 ≤ 2 / Real.pi := div_nonneg zero_le_two Real.pi_pos.le
  have hlt := Real.sinc_pi_sub_two_mul_lt_one (δ := Real.pi / 4)
    (by positivity [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [show Real.pi - 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sinc_pi_div_two] at hlt
  have hmem : Real.sqrt (2 / Real.pi) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_one ▸ Real.sqrt_lt_sqrt h2pi_pos hlt⟩
  symm; rw [eq_criticalThreshold_iff hmem]; exact ⟨⟨by positivity [Real.pi_pos],
    by linarith [Real.pi_pos]⟩, by rw [hmhfNonlinFactor_def,
      show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sinc_pi_div_two, Real.sq_sqrt h2pi_pos]⟩
/-- `criticalThreshold` is strictly decreasing on `[0, 1)`. -/
theorem strictAntiOn_criticalThreshold_Ico : StrictAntiOn criticalThreshold (Set.Ico 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hlt; have hsq : α₁ ^ 2 < α₂ ^ 2 := pow_lt_pow_left₀ hlt hα₁.1 two_ne_zero
  rw [← hmhfNonlinFactor_criticalThreshold hα₁, ← hmhfNonlinFactor_criticalThreshold hα₂] at hsq
  by_contra hle; push Not at hle; linarith [strictAntiOn_hmhfNonlinFactor_Icc.antitoneOn
    (Set.Ioc_subset_Icc_self (criticalThreshold_mem_Ioc hα₁))
    (Set.Ioc_subset_Icc_self (criticalThreshold_mem_Ioc hα₂)) hle]
/-- Left-hand limit `lim_{α → 1⁻} criticalThreshold α = 0`. -/
theorem tendsto_criticalThreshold_nhdsWithin_one :
    Filter.Tendsto criticalThreshold (𝓝[<] 1) (𝓝 0) := by
  have hev : ∀ a < (1 : ℝ), Set.Ioo a 1 ∈ 𝓝[<] (1 : ℝ) := fun a ha ↦
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Set.Ioi a, Ioi_mem_nhds ha, fun _ hx ↦ hx⟩
  rw [tendsto_order]; refine ⟨fun b hb ↦ Filter.mem_of_superset (hev 0 zero_lt_one)
    (fun α hα ↦ hb.trans (criticalThreshold_pos ⟨hα.1.le, hα.2⟩)), fun ε hε ↦ ?_⟩
  let δ := min ε (Real.pi / 2); let s := hmhfNonlinFactor δ
  have hδ_pos : 0 < δ := lt_min hε Real.pi_div_two_pos; have hδ_le_pi : δ ≤ _ := min_le_right _ _
  have hs_nn : 0 ≤ s := hmhfNonlinFactor_nonneg_of_abs_le_pi_div_two
    (by rw [abs_of_pos hδ_pos]; exact hδ_le_pi)
  have hs_lt : s < 1 := by simpa [hmhfNonlinFactor_zero] using
    strictAntiOn_hmhfNonlinFactor_Icc ⟨le_rfl, Real.pi_div_two_pos.le⟩ ⟨hδ_pos.le, hδ_le_pi⟩ hδ_pos
  have ha_lt := max_lt zero_lt_one (Real.sqrt_one ▸ Real.sqrt_lt_sqrt hs_nn hs_lt)
  refine Filter.mem_of_superset (hev _ ha_lt) fun α hα ↦ ?_
  have hα_ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨(le_max_left 0 _).trans hα.1.le, hα.2⟩
  have hs_α2 : s < α ^ 2 := Real.sq_sqrt hs_nn ▸
    pow_lt_pow_left₀ ((le_max_right 0 _).trans_lt hα.1) (Real.sqrt_nonneg s) two_ne_zero
  refine lt_of_lt_of_le (by
    by_contra hge; push Not at hge
    have hle := strictAntiOn_hmhfNonlinFactor_Icc.antitoneOn ⟨hδ_pos.le, hδ_le_pi⟩
      (Set.Ioc_subset_Icc_self (criticalThreshold_mem_Ioc hα_ico)) hge
    rw [hmhfNonlinFactor_criticalThreshold hα_ico] at hle; linarith) (min_le_left _ _)
/-- Power-conjugated spatial operator matrix `M_α(u) = D^(-α) * C * D^α + G(u) * D⁻²`. -/
noncomputable def weightedSpatialMatrix (N : ℕ) (α : ℝ) (u : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  gridDiagPow N (-α) * radialLinearMatrix N * gridDiagPow N α +
    nonlinDiagMatrix u * gridDiagPow N (-2)
/-- Definitional unfolding of `weightedSpatialMatrix`. -/
theorem weightedSpatialMatrix_def (N : ℕ) (α : ℝ) (u : Fin N → ℝ) :
    weightedSpatialMatrix N α u = gridDiagPow N (-α) * radialLinearMatrix N * gridDiagPow N α +
      nonlinDiagMatrix u * gridDiagPow N (-2) := rfl
/-- Power-conjugated step matrix `I + Δt * (D^(-α) * C * D^α + G(u) * D⁻²)`. -/
noncomputable def weightedStepMatrix (N : ℕ) (dt α : ℝ) (u : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  1 + dt • (gridDiagPow N (-α) * radialLinearMatrix N * gridDiagPow N α +
    nonlinDiagMatrix u * gridDiagPow N (-2))
/-- Definitional unfolding of `weightedStepMatrix`. -/
theorem weightedStepMatrix_def (N : ℕ) (dt α : ℝ) (u : Fin N → ℝ) : weightedStepMatrix N dt α u =
    1 + dt • (gridDiagPow N (-α) * radialLinearMatrix N * gridDiagPow N α +
      nonlinDiagMatrix u * gridDiagPow N (-2)) := rfl
private lemma weightedStepMatrix_mul_gridDiagPow_neg (N : ℕ) (dt α : ℝ) (u : Fin N → ℝ) :
    weightedStepMatrix N dt α u * gridDiagPow N (-α) =
      gridDiagPow N (-α) * hmhfStepMatrix N dt u := by
  have hcomm : nonlinDiagMatrix u * gridDiagPow N (-2) * gridDiagPow N (-α) =
      gridDiagPow N (-α) * (nonlinDiagMatrix u * gridDiagPow N (-2)) := by
    rw [nonlinDiagMatrix_mul_gridDiagPow_eq_diagonal, gridDiagPow_def N (-α),
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
  rw [weightedStepMatrix_def, hmhfStepMatrix_def, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc (gridDiagPow N (-α) * radialLinearMatrix N), gridDiagPow_mul_gridDiagPow,
    add_neg_cancel, gridDiagPow_zero, Matrix.mul_one, hcomm]
/-- Weighted step identity for `weightedStepMatrix N dt α uCurr` on `D^(-α) *ᵥ uNext`. -/
theorem weightedStepMatrix_mulVec_eq_of_isDiscreteHMHFStep {N : ℕ} {dt : ℝ} (hdt : dt ≠ 0)
    (α : ℝ) {uCurr uNext : Fin N → ℝ} (hstep : IsDiscreteHMHFStep N dt uCurr uNext) :
    weightedStepMatrix N dt α uCurr *ᵥ (gridDiagPow N (-α) *ᵥ uNext) =
      gridDiagPow N (-α) *ᵥ uCurr := by
  rw [Matrix.mulVec_mulVec, weightedStepMatrix_mul_gridDiagPow_neg, ← Matrix.mulVec_mulVec,
    (isDiscreteHMHFStep_iff_hmhfStepMatrix hdt).mp hstep]
private lemma isZMatrix_weightedSpatialMatrix (N : ℕ) (α : ℝ) (u : Fin N → ℝ) :
    (weightedSpatialMatrix N α u).IsZMatrix := by
  rw [weightedSpatialMatrix_def, nonlinDiagMatrix_mul_gridDiagPow_eq_diagonal]
  exact (isNonsingularMMatrix_conj_gridDiagPow_radialLinearMatrix N α).isZMatrix.add
    (Matrix.isZMatrix_diagonal _)
private lemma weightedSpatialMatrix_diag_nonneg {N : ℕ} {α : ℝ} {u : Fin N → ℝ}
    (hα : α ∈ Set.Ico 0 1) (hu : ‖u‖ ≤ criticalThreshold α) (i : Fin N) :
    0 ≤ weightedSpatialMatrix N α u i i := by
  have hconj : (gridDiagPow N (-α) * radialLinearMatrix N * gridDiagPow N α) i i =
      (gridPoint N i) ^ (-α) * radialLinearMatrix N i i * (gridPoint N i) ^ α := by
    simp only [gridDiagPow_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [weightedSpatialMatrix_def, Matrix.add_apply, hconj,
    nonlinDiagMatrix_mul_gridDiagPow_eq_diagonal, Matrix.diagonal_apply_eq]
  exact add_nonneg (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos (gridPoint_pos N i) _).le
    (radialLinearMatrix_diag_nonneg N i)) (Real.rpow_pos_of_pos (gridPoint_pos N i) _).le)
    (mul_nonneg (hmhfNonlinFactor_apply_nonneg_of_norm_le
      (hu.trans (criticalThreshold_le_pi_div_two hα)) i)
      (Real.rpow_pos_of_pos (gridPoint_pos N i) (-2)).le)
private lemma boundary_le_weightedSpatialMatrix_mulVec_one {N : ℕ} {α : ℝ} {u : Fin N → ℝ}
    (hα : α ∈ Set.Ico 0 1) (hu : ‖u‖ ≤ criticalThreshold α) (i : Fin N) :
    (if (i : ℕ) + 1 = N then
        (gridPoint N i) ^ (-α) * ((1 / meshStep N ^ 2) * (1 + 1 / (2 * ((i : ℕ) + 1 : ℝ))))
      else 0) ≤ (weightedSpatialMatrix N α u *ᵥ (1 : Fin N → ℝ)) i := by
  have hpow : gridDiagPow N (-α) = gridDiagPow N (-2) * gridDiagPow N (2 - α) := by
    rw [gridDiagPow_mul_gridDiagPow, show (-2 : ℝ) + (2 - α) = -α by ring]
  rw [weightedSpatialMatrix_def, Matrix.add_mulVec, Pi.add_apply, hpow,
    Matrix.mul_assoc (gridDiagPow N (-2)), Matrix.mul_assoc (gridDiagPow N (-2)),
    ← Matrix.mulVec_mulVec, gridDiagPow_mulVec_apply, nonlinDiagMatrix_mul_gridDiagPow_eq_diagonal,
    Matrix.mulVec_diagonal, Pi.one_apply, mul_one]
  have hxi_pos := gridPoint_pos N i; have hm2_nn := (Real.rpow_pos_of_pos hxi_pos (-2)).le
  have hmul1 := mul_le_mul_of_nonneg_left
    (neg_sq_add_boundary_le_gridDiagPow_mul_radialLinearMatrix_mul_gridDiagPow_one N
      ⟨hα.1, hα.2.le⟩ i) hm2_nn
  have hmul2 := mul_le_mul_of_nonneg_right (hmhfNonlinFactor_ge_sq_of_abs_le_criticalThreshold hα
    ((Real.norm_eq_abs _ ▸ norm_le_pi_norm u i).trans hu)) hm2_nn
  have hrp : (gridPoint N i) ^ (-2 : ℝ) * (gridPoint N i) ^ (2 - α) = (gridPoint N i) ^ (-α) := by
    rw [← Real.rpow_add hxi_pos, show (-2 : ℝ) + (2 - α) = -α by ring]
  by_cases hlast : (i : ℕ) + 1 = N
  · simp only [hlast, ↓reduceIte] at hmul1 ⊢
    have hrew : (gridPoint N i) ^ (-2 : ℝ) * (-(α ^ 2) + (gridPoint N i) ^ (2 - α) *
        ((1 / meshStep N ^ 2) * (1 + 1 / (2 * ((i : ℕ) + 1 : ℝ))))) =
        -(α ^ 2 * (gridPoint N i) ^ (-2 : ℝ)) + (gridPoint N i) ^ (-α) *
          ((1 / meshStep N ^ 2) * (1 + 1 / (2 * ((i : ℕ) + 1 : ℝ)))) := by rw [← hrp]; ring
    linarith
  · simp only [hlast, ↓reduceIte, add_zero] at hmul1 ⊢; linarith
/-- Weak row diagonal dominance of `weightedSpatialMatrix N α u` for `‖u‖ ≤ criticalThreshold α`. -/
theorem isRowDiagDominant_weightedSpatialMatrix {N : ℕ} {α : ℝ} {u : Fin N → ℝ}
    (hα : α ∈ Set.Ico 0 1) (hu : ‖u‖ ≤ criticalThreshold α) :
    (weightedSpatialMatrix N α u).IsRowDiagDominant := by
  rw [isRowDiagDominant_iff_mulVec_one_nonneg_of_isZMatrix
    (isZMatrix_weightedSpatialMatrix N α u) (weightedSpatialMatrix_diag_nonneg hα hu)]
  intro i; refine le_trans ?_ (boundary_le_weightedSpatialMatrix_mulVec_one hα hu i); split_ifs
  · exact mul_nonneg (Real.rpow_pos_of_pos (gridPoint_pos N i) _).le (by positivity)
  · exact le_rfl
private lemma isNonsingularMMatrix_weightedStepMatrix {N : ℕ} {dt α : ℝ} {u : Fin N → ℝ}
    (hα : α ∈ Set.Ico 0 1) (hdt : 0 ≤ dt) (hu : ‖u‖ ≤ criticalThreshold α) :
    (weightedStepMatrix N dt α u).IsNonsingularMMatrix :=
  isNonsingularMMatrix_one_add_smul_of_isZMatrix_of_isRowDiagDominant
    (isZMatrix_weightedSpatialMatrix N α u) (isRowDiagDominant_weightedSpatialMatrix hα hu)
    (weightedSpatialMatrix_diag_nonneg hα hu) hdt
private lemma gridDiagPow_neg_inv_hmhfStepMatrix_mulVec {N : ℕ} {dt α : ℝ} {u : Fin N → ℝ}
    (hα : α ∈ Set.Ico 0 1) (hdt : 0 ≤ dt) (hu : ‖u‖ ≤ criticalThreshold α) (v : Fin N → ℝ) :
    gridDiagPow N (-α) *ᵥ ((hmhfStepMatrix N dt u)⁻¹ *ᵥ v) =
      (weightedStepMatrix N dt α u)⁻¹ *ᵥ (gridDiagPow N (-α) *ᵥ v) := by
  have hw := (isNonsingularMMatrix_weightedStepMatrix hα hdt hu).isUnit
  have hm := isUnit_hmhfStepMatrix hdt (hu.trans (criticalThreshold_le_pi_div_two hα))
  rw [← mulVec_eq_iff_eq_inv_mulVec_of_isUnit hw, Matrix.mulVec_mulVec,
    weightedStepMatrix_mul_gridDiagPow_neg, ← Matrix.mulVec_mulVec,
    (mulVec_eq_iff_eq_inv_mulVec_of_isUnit hm _ v).mpr rfl]
open scoped Matrix.Norms.Operator in
/-- Contraction `‖(weightedStepMatrix N dt α u)⁻¹‖ ≤ 1` in the `ℓ_∞` matrix operator norm. -/
theorem linfty_opNorm_inv_weightedStepMatrix_le_one {N : ℕ} {dt α : ℝ} {u : Fin N → ℝ}
    (hα : α ∈ Set.Ico 0 1) (hdt : 0 ≤ dt) (hu : ‖u‖ ≤ criticalThreshold α) :
    ‖(weightedStepMatrix N dt α u)⁻¹‖ ≤ 1 :=
  linfty_opNorm_inv_one_add_smul_le_one_of_isZMatrix_of_isRowDiagDominant
    (isZMatrix_weightedSpatialMatrix N α u) (isRowDiagDominant_weightedSpatialMatrix hα hu)
    (weightedSpatialMatrix_diag_nonneg hα hu) hdt

/-! #### Inhomogeneous and Homogeneous Discrete Solution Stability -/

/-- Canonical recursive sequence for the inhomogeneous semi-implicit Euler discretization. -/
noncomputable def inhomogDiscreteHMHFSeq (N : ℕ) (dt b : ℝ) (uInit : Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => uInit
  | n + 1 => (hmhfStepMatrix N dt (inhomogDiscreteHMHFSeq N dt b uInit n))⁻¹ *ᵥ
      (inhomogDiscreteHMHFSeq N dt b uInit n + dt • inhomogBoundaryRhs N b)
/-- Initial-value evaluation of `inhomogDiscreteHMHFSeq` at `n = 0`. -/
@[simp, grind =] theorem inhomogDiscreteHMHFSeq_zero (N : ℕ) (dt b : ℝ) (uInit : Fin N → ℝ) :
    inhomogDiscreteHMHFSeq N dt b uInit 0 = uInit := rfl
/-- Step recursion of `inhomogDiscreteHMHFSeq` at `n + 1`. -/
@[simp, grind =] theorem inhomogDiscreteHMHFSeq_succ (N : ℕ) (dt b : ℝ) (uInit : Fin N → ℝ)
    (n : ℕ) : inhomogDiscreteHMHFSeq N dt b uInit (n + 1) =
      (hmhfStepMatrix N dt (inhomogDiscreteHMHFSeq N dt b uInit n))⁻¹ *ᵥ
        (inhomogDiscreteHMHFSeq N dt b uInit n + dt • inhomogBoundaryRhs N b) := rfl
private lemma inhomogDiscreteHMHFSeq_zero_boundary (N : ℕ) (dt : ℝ) (uInit : Fin N → ℝ) :
    inhomogDiscreteHMHFSeq N dt 0 uInit = discreteHMHFSeq N dt uInit := by
  ext n : 1; induction n with
  | zero => rfl
  | succ n ih => simp [ih]
/-- Linear system characterization of `IsInhomogeneousDiscreteHMHFStep` for `dt ≠ 0`. -/
theorem isInhomogeneousDiscreteHMHFStep_iff_hmhfStepMatrix {N : ℕ} {dt b : ℝ} (hdt : dt ≠ 0)
    {uCurr uNext : Fin N → ℝ} : IsInhomogeneousDiscreteHMHFStep N dt b uCurr uNext ↔
      hmhfStepMatrix N dt uCurr *ᵥ uNext = uCurr + dt • inhomogBoundaryRhs N b := by
  rw [isInhomogeneousDiscreteHMHFStep_def, hmhfStepMatrix_def, Matrix.add_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hdt' := congrArg (dt • ·) h; rw [smul_smul, mul_one_div_cancel hdt, one_smul] at hdt'
    ext i; have hi := congrFun hdt' i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul] at hi ⊢
    linarith
  · ext i; have hi := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul] at hi ⊢
    rw [show uNext i - uCurr i = dt * (-(radialLinearMatrix N *ᵥ uNext) i -
      ((nonlinDiagMatrix uCurr * gridDiagPow N (-2)) *ᵥ uNext) i + inhomogBoundaryRhs N b i) by
      linarith]; field_simp [hdt]
private lemma norm_gridDiagPow_neg_inv_inhomog_le_max {N : ℕ} {dt α b : ℝ} {uCurr : Fin N → ℝ}
    (hα : α ∈ Set.Ico 0 1) (hdt : 0 ≤ dt) (hu : ‖uCurr‖ ≤ criticalThreshold α) :
    ‖gridDiagPow N (-α) *ᵥ
        ((hmhfStepMatrix N dt uCurr)⁻¹ *ᵥ (uCurr + dt • inhomogBoundaryRhs N b))‖ ≤
      max ‖gridDiagPow N (-α) *ᵥ uCurr‖ |b| := by
  set wCurr := gridDiagPow N (-α) *ᵥ uCurr; let K : ℝ := max ‖wCurr‖ |b|
  have hK0 : 0 ≤ K := (norm_nonneg wCurr).trans (le_max_left _ _)
  let W := weightedStepMatrix N dt α uCurr
  have hWM := isNonsingularMMatrix_weightedStepMatrix hα hdt hu
  rw [gridDiagPow_neg_inv_hmhfStepMatrix_mulVec hα hdt hu, Matrix.mulVec_add, Matrix.mulVec_smul]
  set rhs := wCurr + dt • (gridDiagPow N (-α) *ᵥ inhomogBoundaryRhs N b); set wNext := W⁻¹ *ᵥ rhs
  have hWw : W *ᵥ wNext = rhs := (mulVec_eq_iff_eq_inv_mulVec_of_isUnit hWM.isUnit wNext _).mpr rfl
  have hrhs_abs : ∀ i : Fin N, |rhs i| ≤ (W *ᵥ (K • (1 : Fin N → ℝ))) i := fun i ↦ by
    have hM1 := mul_le_mul_of_nonneg_left
      (boundary_le_weightedSpatialMatrix_mulVec_one hα hu i) hK0
    have hwK : |wCurr i| ≤ K :=
      (Real.norm_eq_abs _ ▸ norm_le_pi_norm wCurr i).trans (le_max_left _ _)
    have hfor : |(gridDiagPow N (-α) *ᵥ inhomogBoundaryRhs N b) i| ≤
        K * (weightedSpatialMatrix N α uCurr *ᵥ (1 : Fin N → ℝ)) i := by
      rw [gridDiagPow_mulVec_apply, inhomogBoundaryRhs_def]; dsimp only
      by_cases hlast : (i : ℕ) + 1 = N
      · simp only [hlast, ↓reduceIte] at hM1 ⊢
        have hp : 0 ≤ (gridPoint N i) ^ (-α) *
            ((1 / meshStep N ^ 2) * (1 + 1 / (2 * ((i : ℕ) + 1 : ℝ)))) :=
          mul_nonneg (Real.rpow_pos_of_pos (gridPoint_pos N i) _).le (by positivity)
        rw [← mul_assoc, abs_mul, abs_of_nonneg hp]
        linarith [mul_le_mul_of_nonneg_left (le_max_right ‖wCurr‖ |b|) hp]
      · simp only [hlast, ↓reduceIte, mul_zero, abs_zero] at hM1 ⊢; exact hM1
    have hWK : (W *ᵥ (K • (1 : Fin N → ℝ))) i =
        K + dt * (K * (weightedSpatialMatrix N α uCurr *ᵥ (1 : Fin N → ℝ)) i) := by
      change ((1 + dt • weightedSpatialMatrix N α uCurr) *ᵥ (K • (1 : Fin N → ℝ))) i = _
      simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul,
        Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]; ring
    rw [hWK]; dsimp only [rhs, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_nonneg hdt]
    exact add_le_add hwK (mul_le_mul_of_nonneg_left hfor hdt)
  have hup : ∀ i, wNext i ≤ K := fun i ↦ by
    simpa using hWM.le_of_mulVec_le (x := wNext) (y := K • 1)
      (fun j ↦ hWw ▸ (le_abs_self _).trans (hrhs_abs j)) i
  have hlo : ∀ i, -wNext i ≤ K := fun i ↦ by
    simpa using hWM.le_of_mulVec_le (x := -wNext) (y := K • 1) (fun j ↦ by
      rw [Matrix.mulVec_neg, Pi.neg_apply, hWw]; exact (neg_le_abs _).trans (hrhs_abs j)) i
  rw [pi_norm_le_iff_of_nonneg hK0]
  exact fun i ↦ (Real.norm_eq_abs _).trans_le (abs_le.mpr ⟨by linarith [hlo i], hup i⟩)
private lemma norm_inv_hmhfStepMatrix_inhomog_le_max {N : ℕ} {dt b : ℝ} {uCurr : Fin N → ℝ}
    (hdt : 0 ≤ dt) (hu : ‖uCurr‖ ≤ Real.pi / 2) :
    ‖(hmhfStepMatrix N dt uCurr)⁻¹ *ᵥ (uCurr + dt • inhomogBoundaryRhs N b)‖ ≤ max ‖uCurr‖ |b| := by
  simpa using norm_gridDiagPow_neg_inv_inhomog_le_max (N := N) (dt := dt) (α := 0) (b := b)
    ⟨le_rfl, zero_lt_one⟩ hdt (by rwa [criticalThreshold_zero])
/-- Single-step `ℓ_∞` bound `‖uNext‖ ≤ max ‖uCurr‖ |b|` for `IsInhomogeneousDiscreteHMHFStep`. -/
theorem norm_of_isInhomogeneousDiscreteHMHFStep_le_max {N : ℕ} {dt b : ℝ} {uCurr uNext : Fin N → ℝ}
    (hdt : 0 < dt) (hu : ‖uCurr‖ ≤ Real.pi / 2)
    (hstep : IsInhomogeneousDiscreteHMHFStep N dt b uCurr uNext) : ‖uNext‖ ≤ max ‖uCurr‖ |b| := by
  rw [(mulVec_eq_iff_eq_inv_mulVec_of_isUnit (isUnit_hmhfStepMatrix hdt.le hu) _ _).mp
    ((isInhomogeneousDiscreteHMHFStep_iff_hmhfStepMatrix hdt.ne').mp hstep)]
  exact norm_inv_hmhfStepMatrix_inhomog_le_max hdt.le hu
/-- Single-step `ℓ_∞` contraction `‖uNext‖ ≤ ‖uCurr‖` for `IsDiscreteHMHFStep`. -/
theorem norm_of_isDiscreteHMHFStep_le {N : ℕ} {dt : ℝ} {uCurr uNext : Fin N → ℝ} (hdt : 0 < dt)
    (hu : ‖uCurr‖ ≤ Real.pi / 2) (hstep : IsDiscreteHMHFStep N dt uCurr uNext) :
    ‖uNext‖ ≤ ‖uCurr‖ := by
  simpa using norm_of_isInhomogeneousDiscreteHMHFStep_le_max (b := 0) hdt hu (by simpa using hstep)
/-- Uniform `ℓ_∞` bound `‖inhomogDiscreteHMHFSeq N dt b uInit n‖ ≤ max ‖uInit‖ |b|`. -/
theorem norm_inhomogDiscreteHMHFSeq_le_max {N : ℕ} {dt b : ℝ} {uInit : Fin N → ℝ} (hdt : 0 ≤ dt)
    (hu : max ‖uInit‖ |b| ≤ Real.pi / 2) (n : ℕ) :
    ‖inhomogDiscreteHMHFSeq N dt b uInit n‖ ≤ max ‖uInit‖ |b| := by
  induction n with
  | zero => rw [inhomogDiscreteHMHFSeq_zero]; exact le_max_left _ _
  | succ n ih => rw [inhomogDiscreteHMHFSeq_succ]; exact (norm_inv_hmhfStepMatrix_inhomog_le_max
      hdt (ih.trans hu) (b := b)).trans (max_le ih (le_max_right _ _))
/-- Uniform `ℓ_∞` stability `‖discreteHMHFSeq N dt uInit n‖ ≤ ‖uInit‖` under `‖uInit‖ ≤ π / 2`. -/
theorem norm_discreteHMHFSeq_le {N : ℕ} {dt : ℝ} {uInit : Fin N → ℝ} (hdt : 0 ≤ dt)
    (hu : ‖uInit‖ ≤ Real.pi / 2) (n : ℕ) : ‖discreteHMHFSeq N dt uInit n‖ ≤ ‖uInit‖ := by
  simpa [inhomogDiscreteHMHFSeq_zero_boundary] using
    norm_inhomogDiscreteHMHFSeq_le_max (b := 0) hdt (by simpa using hu) n
private lemma norm_gridDiagPow_neg_inhomogDiscreteHMHFSeq_le_max {N : ℕ} {dt α b : ℝ}
    {uInit : Fin N → ℝ} (hα : α ∈ Set.Ico 0 1) (hdt : 0 ≤ dt)
    (hu : max ‖uInit‖ |b| ≤ criticalThreshold α) (n : ℕ) :
    ‖gridDiagPow N (-α) *ᵥ inhomogDiscreteHMHFSeq N dt b uInit n‖ ≤
      max ‖gridDiagPow N (-α) *ᵥ uInit‖ |b| := by
  have hu_pi := hu.trans (criticalThreshold_le_pi_div_two hα); induction n with
  | zero => rw [inhomogDiscreteHMHFSeq_zero]; exact le_max_left _ _
  | succ k ih =>
    rw [inhomogDiscreteHMHFSeq_succ]; exact (norm_gridDiagPow_neg_inv_inhomog_le_max hα hdt
      ((norm_inhomogDiscreteHMHFSeq_le_max hdt hu_pi k).trans hu) (b := b)).trans
      (max_le ih (le_max_right _ _))
/-- Weighted `ℓ_∞` stability `‖D^(-α) *ᵥ discreteHMHFSeq N dt uInit n‖ ≤ ‖D^(-α) *ᵥ uInit‖`. -/
theorem norm_gridDiagPow_neg_discreteHMHFSeq_le {N : ℕ} {dt α : ℝ} {uInit : Fin N → ℝ}
    (hα : α ∈ Set.Ico 0 1) (hdt : 0 ≤ dt) (hu : ‖uInit‖ ≤ criticalThreshold α) (n : ℕ) :
    ‖gridDiagPow N (-α) *ᵥ discreteHMHFSeq N dt uInit n‖ ≤ ‖gridDiagPow N (-α) *ᵥ uInit‖ := by
  simpa [inhomogDiscreteHMHFSeq_zero_boundary] using
    norm_gridDiagPow_neg_inhomogDiscreteHMHFSeq_le_max (N := N) (b := 0) hα hdt
      (by simpa using hu) n
/-- Existence of inhomogeneous discrete HMHF solutions via `inhomogDiscreteHMHFSeq`. -/
theorem isInhomogeneousDiscreteHMHFSolution_inhomogDiscreteHMHFSeq {N M : ℕ} {T b : ℝ} {u₀ : ℝ → ℝ}
    (hT : 0 < T) (hM : 0 < M) (hu₀ : max ‖gridRestrict N u₀‖ |b| ≤ Real.pi / 2) :
    IsInhomogeneousDiscreteHMHFSolution N M T b u₀
      (inhomogDiscreteHMHFSeq N (timeStep T M) b (gridRestrict N u₀)) := by
  have hdt := timeStep_pos hT hM; refine (isInhomogeneousDiscreteHMHFSolution_def _ _ _ _ _ _).mpr
    ⟨inhomogDiscreteHMHFSeq_zero _ _ _ _, fun n _ ↦ ?_⟩
  rw [isInhomogeneousDiscreteHMHFStep_iff_hmhfStepMatrix hdt.ne', inhomogDiscreteHMHFSeq_succ,
    mulVec_eq_iff_eq_inv_mulVec_of_isUnit (isUnit_hmhfStepMatrix hdt.le
      ((norm_inhomogDiscreteHMHFSeq_le_max hdt.le hu₀ n).trans hu₀))]
/-- Uniqueness of inhomogeneous discrete HMHF solutions up to step `M`. -/
theorem eq_inhomogDiscreteHMHFSeq_of_isInhomogeneousDiscreteHMHFSolution {N M : ℕ} {T b : ℝ}
    {u₀ : ℝ → ℝ} {uSeq : ℕ → Fin N → ℝ} (hT : 0 < T) (hM : 0 < M)
    (hu₀ : max ‖gridRestrict N u₀‖ |b| ≤ Real.pi / 2)
    (hsol : IsInhomogeneousDiscreteHMHFSolution N M T b u₀ uSeq) {n : ℕ} (hn : n ≤ M) :
    uSeq n = inhomogDiscreteHMHFSeq N (timeStep T M) b (gridRestrict N u₀) n := by
  rcases (isInhomogeneousDiscreteHMHFSolution_def N M T b u₀ uSeq).mp hsol with ⟨h0, hsteps⟩
  have hdt := timeStep_pos hT hM; induction n with
  | zero => rw [h0, inhomogDiscreteHMHFSeq_zero]
  | succ n ih =>
    have hlt := Nat.lt_of_succ_le hn; have hstep := ih hlt.le ▸ hsteps n hlt
    rw [isInhomogeneousDiscreteHMHFStep_iff_hmhfStepMatrix hdt.ne',
      mulVec_eq_iff_eq_inv_mulVec_of_isUnit (isUnit_hmhfStepMatrix hdt.le
        ((norm_inhomogDiscreteHMHFSeq_le_max hdt.le hu₀ n).trans hu₀))] at hstep
    rw [inhomogDiscreteHMHFSeq_succ, hstep]
/-- Maximum-norm stability `‖uSeq n‖ ≤ max ‖uSeq 0‖ |b|` for inhomogeneous discrete solutions. -/
theorem norm_le_max_of_isInhomogeneousDiscreteHMHFSolution {N M : ℕ} {T b : ℝ} {u₀ : ℝ → ℝ}
    {uSeq : ℕ → Fin N → ℝ} (hT : 0 < T) (hM : 0 < M)
    (hu₀ : max ‖gridRestrict N u₀‖ |b| ≤ Real.pi / 2)
    (hsol : IsInhomogeneousDiscreteHMHFSolution N M T b u₀ uSeq) {n : ℕ} (hn : n ≤ M) :
    ‖uSeq n‖ ≤ max ‖uSeq 0‖ |b| := by
  rw [eq_inhomogDiscreteHMHFSeq_of_isInhomogeneousDiscreteHMHFSolution hT hM hu₀ hsol hn,
    ((isInhomogeneousDiscreteHMHFSolution_def N M T b u₀ uSeq).mp hsol).1]
  exact norm_inhomogDiscreteHMHFSeq_le_max (timeStep_pos hT hM).le hu₀ n
/-- Weighted `ℓ_∞` stability `‖D^(-α) *ᵥ uSeq n‖ ≤ max ‖D^(-α) *ᵥ uSeq 0‖ |b|` for `n ≤ M`. -/
theorem norm_gridDiagPow_neg_le_max_of_isInhomogeneousDiscreteHMHFSolution {N M : ℕ} {T α b : ℝ}
    {u₀ : ℝ → ℝ} {uSeq : ℕ → Fin N → ℝ} (hT : 0 < T) (hM : 0 < M) (hα : α ∈ Set.Ico 0 1)
    (hu₀ : max ‖gridRestrict N u₀‖ |b| ≤ criticalThreshold α)
    (hsol : IsInhomogeneousDiscreteHMHFSolution N M T b u₀ uSeq) {n : ℕ} (hn : n ≤ M) :
    ‖gridDiagPow N (-α) *ᵥ uSeq n‖ ≤ max ‖gridDiagPow N (-α) *ᵥ uSeq 0‖ |b| := by
  rw [eq_inhomogDiscreteHMHFSeq_of_isInhomogeneousDiscreteHMHFSolution hT hM
    (hu₀.trans (criticalThreshold_le_pi_div_two hα)) hsol hn,
    ((isInhomogeneousDiscreteHMHFSolution_def N M T b u₀ uSeq).mp hsol).1]
  exact norm_gridDiagPow_neg_inhomogDiscreteHMHFSeq_le_max hα (timeStep_pos hT hM).le hu₀ n
/-- Existence of homogeneous discrete HMHF solutions via `discreteHMHFSeq`. -/
theorem isDiscreteHMHFSolution_discreteHMHFSeq {N M : ℕ} {T : ℝ} {u₀ : ℝ → ℝ} (hT : 0 < T)
    (hM : 0 < M) (hu₀ : ‖gridRestrict N u₀‖ ≤ Real.pi / 2) :
    IsDiscreteHMHFSolution N M T u₀ (discreteHMHFSeq N (timeStep T M) (gridRestrict N u₀)) := by
  simpa [inhomogDiscreteHMHFSeq_zero_boundary] using
    isInhomogeneousDiscreteHMHFSolution_inhomogDiscreteHMHFSeq (b := 0) hT hM (by simpa using hu₀)
/-- Uniqueness of homogeneous discrete HMHF solutions up to step `M`. -/
theorem eq_discreteHMHFSeq_of_isDiscreteHMHFSolution {N M : ℕ} {T : ℝ} {u₀ : ℝ → ℝ}
    {uSeq : ℕ → Fin N → ℝ} (hT : 0 < T) (hM : 0 < M) (hu₀ : ‖gridRestrict N u₀‖ ≤ Real.pi / 2)
    (hsol : IsDiscreteHMHFSolution N M T u₀ uSeq) {n : ℕ} (hn : n ≤ M) :
    uSeq n = discreteHMHFSeq N (timeStep T M) (gridRestrict N u₀) n := by
  simpa [inhomogDiscreteHMHFSeq_zero_boundary] using
    eq_inhomogDiscreteHMHFSeq_of_isInhomogeneousDiscreteHMHFSolution (b := 0) hT hM
      (by simpa using hu₀) (by simpa using hsol) hn
/-- Maximum-norm stability `‖uSeq n‖ ≤ ‖uSeq 0‖` for homogeneous discrete HMHF solutions. -/
theorem norm_le_of_isDiscreteHMHFSolution {N M : ℕ} {T : ℝ} {u₀ : ℝ → ℝ} {uSeq : ℕ → Fin N → ℝ}
    (hT : 0 < T) (hM : 0 < M) (hu₀ : ‖gridRestrict N u₀‖ ≤ Real.pi / 2)
    (hsol : IsDiscreteHMHFSolution N M T u₀ uSeq) {n : ℕ} (hn : n ≤ M) : ‖uSeq n‖ ≤ ‖uSeq 0‖ := by
  simpa using norm_le_max_of_isInhomogeneousDiscreteHMHFSolution (b := 0) hT hM
    (by simpa using hu₀) (by simpa using hsol) hn
/-- Weighted `ℓ_∞` stability `‖D^(-α) *ᵥ uSeq n‖ ≤ ‖D^(-α) *ᵥ uSeq 0‖` for `n ≤ M`. -/
theorem norm_gridDiagPow_neg_le_of_isDiscreteHMHFSolution {N M : ℕ} {T α : ℝ} {u₀ : ℝ → ℝ}
    {uSeq : ℕ → Fin N → ℝ} (hT : 0 < T) (hM : 0 < M) (hα : α ∈ Set.Ico 0 1)
    (hu₀ : ‖gridRestrict N u₀‖ ≤ criticalThreshold α)
    (hsol : IsDiscreteHMHFSolution N M T u₀ uSeq) {n : ℕ} (hn : n ≤ M) :
    ‖gridDiagPow N (-α) *ᵥ uSeq n‖ ≤ ‖gridDiagPow N (-α) *ᵥ uSeq 0‖ := by
  simpa using norm_gridDiagPow_neg_le_max_of_isInhomogeneousDiscreteHMHFSolution (b := 0) hT hM hα
    (by simpa using hu₀) (by simpa using hsol) hn
/-- Paper-signature weighted `ℓ_∞` stability given `sin (2 * cα) / (2 * cα) = α ^ 2`. -/
theorem norm_gridDiagPow_neg_le_of_sin_eq_sq {N M : ℕ} {T α cα : ℝ} {u₀ : ℝ → ℝ}
    {uSeq : ℕ → Fin N → ℝ} (hT : 0 < T) (hM : 0 < M) (hα : α ∈ Set.Ico 0 1)
    (hcα : cα ∈ Set.Ioc 0 (Real.pi / 2)) (hsin : Real.sin (2 * cα) / (2 * cα) = α ^ 2)
    (hu₀ : ‖gridRestrict N u₀‖ ≤ cα) (hsol : IsDiscreteHMHFSolution N M T u₀ uSeq) {n : ℕ}
    (hn : n ≤ M) : ‖gridDiagPow N (-α) *ᵥ uSeq n‖ ≤ ‖gridDiagPow N (-α) *ᵥ uSeq 0‖ :=
  norm_gridDiagPow_neg_le_of_isDiscreteHMHFSolution hT hM hα
    ((eq_criticalThreshold_iff hα).mpr ⟨hcα, by rw [hmhfNonlinFactor_of_ne_zero hcα.1.ne', hsin]⟩ ▸
      hu₀) hsol hn

/-! ### 5. Symmetrized Euclidean Stability -/

/-- Symmetrized spatial operator matrix `D^(1 / 2) * C * D^(-1 / 2) + G(u) * D⁻²`. -/
noncomputable def symmSpatialMatrix (N : ℕ) (u : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  gridDiagPow N (1 / 2) * radialLinearMatrix N * gridDiagPow N (-1 / 2) +
    nonlinDiagMatrix u * gridDiagPow N (-2)
/-- Definitional unfolding of `symmSpatialMatrix`. -/
theorem symmSpatialMatrix_def (N : ℕ) (u : Fin N → ℝ) :
    symmSpatialMatrix N u = gridDiagPow N (1 / 2) * radialLinearMatrix N * gridDiagPow N (-1 / 2) +
      nonlinDiagMatrix u * gridDiagPow N (-2) := rfl
/-- Symmetrized step matrix `I + Δt * (D^(1 / 2) * C * D^(-1 / 2) + G(u) * D⁻²)`. -/
noncomputable def symmStepMatrix (N : ℕ) (dt : ℝ) (u : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  1 + dt • symmSpatialMatrix N u
/-- Definitional unfolding of `symmStepMatrix`. -/
theorem symmStepMatrix_def (N : ℕ) (dt : ℝ) (u : Fin N → ℝ) :
    symmStepMatrix N dt u = 1 + dt • symmSpatialMatrix N u := rfl
private lemma isSymm_symmSpatialMatrix (N : ℕ) (u : Fin N → ℝ) :
    (symmSpatialMatrix N u).IsSymm := by
  have hhalf : gridDiagPow N (1 / 2) = gridDiagPow N (-1 / 2) * gridDiagMatrix N := by
    rw [← gridDiagPow_one, gridDiagPow_mul_gridDiagPow, show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring]
  have h1 : (gridDiagPow N (1 / 2) * radialLinearMatrix N * gridDiagPow N (-1 / 2)).IsSymm := by
    rw [hhalf, Matrix.mul_assoc (gridDiagPow N (-1 / 2)), Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_mul, (isSymm_gridDiagPow N (-1 / 2)).eq,
      (isSymm_gridDiagMatrix_mul_radialLinearMatrix N).eq]; simp only [Matrix.mul_assoc]
  rw [symmSpatialMatrix_def]; exact h1.add (by
    rw [nonlinDiagMatrix_mul_gridDiagPow_eq_diagonal, Matrix.IsSymm, Matrix.diagonal_transpose])
/-- Symmetry of `symmStepMatrix N dt u` for all `N : ℕ`, `dt : ℝ`, and `u : Fin N → ℝ`. -/
theorem isSymm_symmStepMatrix (N : ℕ) (dt : ℝ) (u : Fin N → ℝ) : (symmStepMatrix N dt u).IsSymm :=
  symmStepMatrix_def N dt u ▸ Matrix.isSymm_one.add ((isSymm_symmSpatialMatrix N u).smul dt)
/-- Under `‖u‖ ≤ π / 2`, `symmSpatialMatrix N u` is symmetric positive definite. -/
theorem posDef_symmSpatialMatrix {N : ℕ} {u : Fin N → ℝ} (hu : ‖u‖ ≤ Real.pi / 2) :
    (symmSpatialMatrix N u).PosDef := by
  have hconj : symmSpatialMatrix N u =
      gridDiagPow N (1 / 2) * hmhfSpatialMatrix N u * gridDiagPow N (-1 / 2) := by
    rw [symmSpatialMatrix_def, hmhfSpatialMatrix_def, Matrix.mul_add, Matrix.add_mul]
    congr 1; rw [nonlinDiagMatrix_mul_gridDiagPow_eq_diagonal, gridDiagPow_def N (1 / 2),
      gridDiagPow_def N (-1 / 2), Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; rw [show (gridPoint N i) ^ (1 / 2 : ℝ) *
        (hmhfNonlinFactor (u i) * (gridPoint N i) ^ (-2 : ℝ)) * (gridPoint N i) ^ (-1 / 2 : ℝ) =
      hmhfNonlinFactor (u i) * (gridPoint N i) ^ (-2 : ℝ) *
        ((gridPoint N i) ^ (1 / 2 : ℝ) * (gridPoint N i) ^ (-1 / 2 : ℝ)) by ring,
      ← Real.rpow_add (gridPoint_pos N i), show (1 / 2 : ℝ) + (-1 / 2) = 0 by ring,
      Real.rpow_zero, mul_one]
  refine posDef_of_isNonsingularMMatrix_of_isSymm ?_ (isSymm_symmSpatialMatrix N u)
  rw [hconj, gridDiagPow_def N (1 / 2), gridDiagPow_def N (-1 / 2)]
  exact isNonsingularMMatrix_mul_diagonal_of_pos
    (isNonsingularMMatrix_diagonal_mul_of_pos (isNonsingularMMatrix_hmhfSpatialMatrix hu)
      fun i ↦ Real.rpow_pos_of_pos (gridPoint_pos N i) _)
    fun i ↦ Real.rpow_pos_of_pos (gridPoint_pos N i) _
/-- For `0 ≤ dt` and `‖u‖ ≤ π / 2`, `symmStepMatrix N dt u` is symmetric positive definite. -/
theorem posDef_symmStepMatrix {N : ℕ} {dt : ℝ} {u : Fin N → ℝ} (hdt : 0 ≤ dt)
    (hu : ‖u‖ ≤ Real.pi / 2) : (symmStepMatrix N dt u).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmStepMatrix N dt u), fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hxx := lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i))
  have hSx : 0 < x ⬝ᵥ (symmSpatialMatrix N u *ᵥ x) := by
    simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp (posDef_symmSpatialMatrix hu)).2 hx
  rw [star_trivial, symmStepMatrix_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  exact add_pos_of_pos_of_nonneg hxx (mul_nonneg hdt hSx.le)
/-- For `0 ≤ dt` and `‖u‖ ≤ π / 2`, `symmStepMatrix N dt u` is invertible as a matrix unit. -/
theorem isUnit_symmStepMatrix {N : ℕ} {dt : ℝ} {u : Fin N → ℝ} (hdt : 0 ≤ dt)
    (hu : ‖u‖ ≤ Real.pi / 2) : IsUnit (symmStepMatrix N dt u) :=
  (symmStepMatrix N dt u).isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr (posDef_symmStepMatrix hdt hu).det_pos.ne')
open scoped Matrix.Norms.L2Operator RealInnerProductSpace in
/-- Spectral norm contraction `‖(symmStepMatrix N dt u)⁻¹‖ ≤ 1` for `0 ≤ dt` and `‖u‖ ≤ π / 2`. -/
theorem l2_opNorm_inv_symmStepMatrix_le_one {N : ℕ} {dt : ℝ} {u : Fin N → ℝ} (hdt : 0 ≤ dt)
    (hu : ‖u‖ ≤ Real.pi / 2) : ‖(symmStepMatrix N dt u)⁻¹‖ ≤ 1 := by
  let B := symmStepMatrix N dt u
  have hdet := (B.isUnit_iff_isUnit_det).mp (isUnit_symmStepMatrix hdt hu)
  rw [Matrix.cstar_norm_def]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  set x : EuclideanSpace ℝ (Fin N) := Matrix.toEuclideanCLM (𝕜 := ℝ) B⁻¹ y
  have hBx : Matrix.toEuclideanCLM (𝕜 := ℝ) B x = y := by
    calc Matrix.toEuclideanCLM (𝕜 := ℝ) B (Matrix.toEuclideanCLM (𝕜 := ℝ) B⁻¹ y)
        = Matrix.toEuclideanCLM (𝕜 := ℝ) (B * B⁻¹) y := by rw [map_mul]; rfl
      _ = y := by rw [Matrix.mul_nonsing_inv B hdet, map_one]; rfl
  have hSx_nn : 0 ≤ x.ofLp ⬝ᵥ (symmSpatialMatrix N u *ᵥ x.ofLp) := by
    by_cases hx0 : x.ofLp = 0
    · simp [hx0]
    · simpa using ((Matrix.posDef_iff_dotProduct_mulVec.mp (posDef_symmSpatialMatrix hu)).2 hx0).le
  have hquad : ‖x‖ ^ 2 ≤ ⟪x, y⟫ := by
    rw [← hBx, Matrix.inner_toEuclideanCLM, EuclideanSpace.real_norm_sq_eq, dotProduct,
      Finset.sum_congr rfl fun i _ ↦ sq (x.ofLp i)]
    change x.ofLp ⬝ᵥ x.ofLp ≤ x.ofLp ⬝ᵥ ((1 + dt • symmSpatialMatrix N u) *ᵥ x.ofLp)
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]; linarith [mul_nonneg hdt hSx_nn]
  have hcs : ‖x‖ ^ 2 ≤ ‖x‖ * ‖y‖ := hquad.trans (real_inner_le_norm x y)
  rw [one_mul]; rcases (norm_nonneg x).eq_or_lt with hx0 | _
  · rw [← hx0]; exact norm_nonneg y
  · nlinarith
open scoped Matrix.Norms.L2Operator in
/-- Spectral contraction `‖(symmStepMatrix N (timeStep T M) (uSeq n))⁻¹‖ ≤ 1` along `uSeq`. -/
theorem l2_opNorm_inv_symmStepMatrix_of_isDiscreteHMHFSolution {N M : ℕ} {T : ℝ} {u₀ : ℝ → ℝ}
    {uSeq : ℕ → Fin N → ℝ} (hT : 0 < T) (hM : 0 < M) (hu₀ : ‖gridRestrict N u₀‖ ≤ Real.pi / 2)
    (hsol : IsDiscreteHMHFSolution N M T u₀ uSeq) {n : ℕ} (hn : n ≤ M) :
    ‖(symmStepMatrix N (timeStep T M) (uSeq n))⁻¹‖ ≤ 1 :=
  l2_opNorm_inv_symmStepMatrix_le_one (timeStep_pos hT hM).le
    ((norm_le_of_isDiscreteHMHFSolution hT hM hu₀ hsol hn).trans
      (((isDiscreteHMHFSolution_def N M T u₀ uSeq).mp hsol).1 ▸ hu₀))
/-- Contraction `scaledL2Norm ((symmStepMatrix N dt u)⁻¹ *ᵥ v) ≤ scaledL2Norm v`. -/
theorem scaledL2Norm_inv_symmStepMatrix_mulVec_le {N : ℕ} {dt : ℝ} {u : Fin N → ℝ} (hdt : 0 ≤ dt)
    (hu : ‖u‖ ≤ Real.pi / 2) (v : Fin N → ℝ) :
    scaledL2Norm ((symmStepMatrix N dt u)⁻¹ *ᵥ v) ≤ scaledL2Norm v := by
  open scoped Matrix.Norms.L2Operator in
  exact (scaledL2Norm_mulVec_le _ v).trans ((mul_le_mul_of_nonneg_right
    (l2_opNorm_inv_symmStepMatrix_le_one hdt hu) (scaledL2Norm_nonneg v)).trans_eq (one_mul _))
end Papers.arxiv_2503_03525
