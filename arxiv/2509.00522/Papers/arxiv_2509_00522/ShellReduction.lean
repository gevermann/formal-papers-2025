module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuliano Guarino, Yannis Voet, Pablo
   Antolin, Annalisa Buffa, "Stabilization techniques for immersogeometric analysis of plate and
   shell problems in explicit dynamics", arXiv:2509.00522 (v1),
   https://arxiv.org/abs/2509.00522v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2509_00522.ShellKinematics

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Volume-to-Surface Metric, Neumann Series, and Plane-Stress Elasticity Reduction

Formalizes Appendix B.1 and Appendix B.3 (`Internal forces`)
of Guarino–Voet–Antolin–Buffa (`arXiv:2509.00522v1`):

1. Quadratic expansion of `det(∇G)` in `ξ₃`, identity `det([a₁, a₂, a₃])² = det(I) = a`,
   volume metric determinant `g = (det ∇G)²`, and `(Aᵀ A)⁻¹ = block(a^{αβ}, 1)`.
2. Neumann series expansion `(∇G)⁻¹ = A⁻¹ ∑_{k≥0} (-ξ₃ X A⁻¹)^k` for `|ξ₃| ‖X A⁻¹‖ < 1`,
   with quantitative `O(ξ₃²)` and `O(|ξ₃|)` remainder bounds for `(∇G)⁻¹` and `g^{ij} - a^{ij}`.
3. Leading-order 3D elasticity tensor `A^{ijkl}`, major/minor symmetries, zero/coupling identities
   `\eqref{eq: comp_A}`, plane-stress elimination `σ_{33} = 0` (`\eqref{eq: eps_33}`), and exact
   contraction reduction to the 2D shell elasticity tensor `E^{αβγδ}` plus transverse shear.

## Source correspondence

* Appendix B.1 (`Article.tex:1096-1117`, `\eqref{eq: det}`)
* Appendix B.3 (`Article.tex:1145-1216`, `\eqref{eq: comp_A}`, `\eqref{eq: eps_33}`)

## Formalization Notes

None in the sections in this module (the Case-1 Lamé erratum at `Article.tex:1191-1194` is
formalized alongside the 2D shell elasticity constants in `ShellVariational.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00522

open Matrix ParametricSurface WithLp
open scoped InnerProductSpace Matrix RealInnerProductSpace Topology

/-! ### 1. Volume metric determinant and block metric inverse (Appendix B.1) -/

section VolumeMetric

private lemma sum_mul_eq_inner (x y : EuclideanSpace ℝ (Fin 3)) :
    ∑ k : Fin 3, x k * y k = ⟪x, y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mul_comm]

/-- Embed a `2 × 2` matrix `M` and scalar `(2,2)` entry `c` into a block-diagonal `3 × 3`
matrix `diag(M, c)`. -/
def surfToVolBlock (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![M 0 0, M 0 1, 0], ![M 1 0, M 1 1, 0], ![0, 0, c]]

theorem surfToVolBlock_def (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) :
    surfToVolBlock M c = Matrix.of ![![M 0 0, M 0 1, 0], ![M 1 0, M 1 1, 0], ![0, 0, c]] := by
  rfl

@[simp, grind =]
theorem surfToVolBlock_fin2 (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (α β : Fin 2) :
    surfToVolBlock M c ⟨α.1, Nat.lt_succ_of_lt α.2⟩ ⟨β.1, Nat.lt_succ_of_lt β.2⟩ = M α β := by
  fin_cases α <;> fin_cases β <;> simp [surfToVolBlock_def]

@[simp, grind =]
theorem surfToVolBlock_two_two (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) :
    surfToVolBlock M c 2 2 = c := by simp [surfToVolBlock_def]

@[simp, grind =]
theorem surfToVolBlock_fin2_two (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (α : Fin 2) :
    surfToVolBlock M c ⟨α.1, Nat.lt_succ_of_lt α.2⟩ 2 = 0 := by
  fin_cases α <;> simp [surfToVolBlock_def]

@[simp, grind =]
theorem surfToVolBlock_two_fin2 (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (β : Fin 2) :
    surfToVolBlock M c 2 ⟨β.1, Nat.lt_succ_of_lt β.2⟩ = 0 := by
  fin_cases β <;> simp [surfToVolBlock_def]

theorem surfToVolBlock_isSymm {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) (c : ℝ) :
    (surfToVolBlock M c).IsSymm := by
  ext i j
  have h01 : M 0 1 = M 1 0 := by
    have h := congrFun (congrFun hM 1) 0
    simpa [Matrix.transpose_apply] using h
  fin_cases i <;> fin_cases j <;> simp [surfToVolBlock_def, h01]

/-- Quadratic expansion in `ξ₃` of `det(∇G)` (`Article.tex:1098-1100`). -/
theorem det_volumeJacobian_eq_quadratic
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    let p := surfCoordCLM ξ
    let a1 := paramTangent F p 0
    let a2 := paramTangent F p 1
    let a3 := unitNormal F p
    let a31 := unitNormalDeriv F p 0
    let a32 := unitNormalDeriv F p 1
    (volumeJacobian F ξ).det =
      (colsMatrix ![a1, a2, a3]).det +
        ξ 2 * ((colsMatrix ![a31, a2, a3]).det + (colsMatrix ![a1, a32, a3]).det) +
        (ξ 2) ^ 2 * (colsMatrix ![a31, a32, a3]).det := by
  intro p a1 a2 a3 a31 a32
  simp only [volumeJacobian_def, colsMatrix_def, Matrix.det_fin_three, Matrix.of_apply,
    volumeCovariantBasis_zero, volumeCovariantBasis_one, volumeCovariantBasis_two,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  dsimp only [a1, a2, a3, a31, a32]
  ring

/-- Error bound on `|det(∇G) - det(A)|` in terms of `|ξ₃|` (`Article.tex:1100, 1115`). -/
theorem abs_det_volumeJacobian_sub_surfaceFrame_le
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    let p := surfCoordCLM ξ
    let a1 := paramTangent F p 0
    let a2 := paramTangent F p 1
    let a3 := unitNormal F p
    let a31 := unitNormalDeriv F p 0
    let a32 := unitNormalDeriv F p 1
    |(volumeJacobian F ξ).det - (surfaceFrameMatrix F p).det| ≤
      |ξ 2| * |(colsMatrix ![a31, a2, a3]).det + (colsMatrix ![a1, a32, a3]).det| +
        (ξ 2) ^ 2 * |(colsMatrix ![a31, a32, a3]).det| := by
  intro p a1 a2 a3 a31 a32
  have hq := det_volumeJacobian_eq_quadratic F ξ
  have hA : (colsMatrix ![a1, a2, a3]).det = (surfaceFrameMatrix F p).det := by
    rw [surfaceFrameMatrix_def]
  have hsub : (volumeJacobian F ξ).det - (surfaceFrameMatrix F p).det =
      ξ 2 * ((colsMatrix ![a31, a2, a3]).det + (colsMatrix ![a1, a32, a3]).det) +
        (ξ 2) ^ 2 * (colsMatrix ![a31, a32, a3]).det := by
    rw [hq, ← hA]; ring
  rw [hsub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ξ 2))]

/-- Matrix product `Aᵀ A = diag(I, ‖a₃‖²)` (`\eqref{eq: det}`). -/
theorem surfaceFrameMatrix_transpose_mul
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    (surfaceFrameMatrix F p)ᵀ * surfaceFrameMatrix F p =
      surfToVolBlock (firstFundForm F p) ⟪unitNormal F p, unitNormal F p⟫_ℝ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, surfaceFrameMatrix_def, colsMatrix_apply]
  rw [sum_mul_eq_inner
    (![paramTangent F p 0, paramTangent F p 1, unitNormal F p] i)
    (![paramTangent F p 0, paramTangent F p 1, unitNormal F p] j)]
  fin_cases i <;> fin_cases j <;>
    simp [surfToVolBlock_def, firstFundForm_apply, inner_paramTangent_unitNormal,
      inner_unitNormal_paramTangent]

/-- Determinant of the surface frame squared equals `a = det(firstFundForm F p)`
(`\eqref{eq: det}`, `Article.tex:1103-1112`). -/
theorem det_surfaceFrame_sq_eq_det_firstFundForm
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    (surfaceFrameMatrix F p).det ^ 2 = (firstFundForm F p).det := by
  have hdetA : (surfaceFrameMatrix F p).det ^ 2 =
      ((surfaceFrameMatrix F p)ᵀ * surfaceFrameMatrix F p).det := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  by_cases hnc : normalCross F p = 0
  · have hdet0 : (firstFundForm F p).det = 0 := by
      rw [firstFundForm_det_eq_norm_sq_normalCross, hnc, norm_zero, sq, mul_zero]
    have hun0 : unitNormal F p = 0 := unitNormal_of_normalCross_eq_zero hnc
    have hA0 : (surfaceFrameMatrix F p).det = 0 := by
      simp [surfaceFrameMatrix_def, colsMatrix_def, Matrix.det_fin_three, hun0]
    rw [hA0, hdet0, zero_pow two_ne_zero]
  · have hun1 : inner ℝ (unitNormal F p) (unitNormal F p) = 1 :=
      inner_self_unitNormal_of_ne_zero hnc
    rw [hdetA, surfaceFrameMatrix_transpose_mul, Matrix.det_fin_three, Matrix.det_fin_two]
    simp only [surfToVolBlock_def, Matrix.of_apply, hun1, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring

/-- At a regular point (`normalCross F p ≠ 0`), `surfaceFrameMatrix F p` is invertible. -/
theorem isUnit_surfaceFrame_of_normalCross_ne_zero
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : normalCross F p ≠ 0) :
    IsUnit (surfaceFrameMatrix F p) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  have hsq : (surfaceFrameMatrix F p).det ^ 2 = 0 := by rw [h0, zero_pow two_ne_zero]
  rw [det_surfaceFrame_sq_eq_det_firstFundForm] at hsq
  exact ((firstFundForm_det_pos_iff F p).mpr hnc).ne' hsq

/-- Inverse of `Aᵀ A` at a regular point (`Article.tex:1177`): `(Aᵀ A)⁻¹ = diag(a^{αβ}, 1)`. -/
theorem inv_surfaceFrame_transpose_mul
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : normalCross F p ≠ 0) :
    ((surfaceFrameMatrix F p)ᵀ * surfaceFrameMatrix F p)⁻¹ =
      surfToVolBlock (invFirstFundForm F p) 1 := by
  have hun1 : inner ℝ (unitNormal F p) (unitNormal F p) = 1 :=
    inner_self_unitNormal_of_ne_zero hnc
  have hmul : firstFundForm F p * invFirstFundForm F p = 1 :=
    firstFundForm_mul_invFirstFundForm hnc
  have h00 := congrFun (congrFun hmul 0) 0
  have h01 := congrFun (congrFun hmul 0) 1
  have h10 := congrFun (congrFun hmul 1) 0
  have h11 := congrFun (congrFun hmul 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne,
    Fin.isValue, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true] at h00 h01 h10 h11
  refine Matrix.inv_eq_right_inv ?_
  rw [surfaceFrameMatrix_transpose_mul, hun1]
  ext i j
  match i, j with
  | 0, 0 => simpa [surfToVolBlock_def, Matrix.mul_apply, Fin.sum_univ_three] using h00
  | 0, 1 => simpa [surfToVolBlock_def, Matrix.mul_apply, Fin.sum_univ_three] using h01
  | 0, 2 => simp [surfToVolBlock_def, Matrix.mul_apply, Fin.sum_univ_three]
  | 1, 0 => simpa [surfToVolBlock_def, Matrix.mul_apply, Fin.sum_univ_three] using h10
  | 1, 1 => simpa [surfToVolBlock_def, Matrix.mul_apply, Fin.sum_univ_three] using h11
  | 1, 2 => simp [surfToVolBlock_def, Matrix.mul_apply, Fin.sum_univ_three]
  | 2, 0 => simp [surfToVolBlock_def, Matrix.mul_apply, Fin.sum_univ_three]
  | 2, 1 => simp [surfToVolBlock_def, Matrix.mul_apply, Fin.sum_univ_three]
  | 2, 2 => simp [surfToVolBlock_def, Matrix.mul_apply, Fin.sum_univ_three]

/-- Volume metric determinant `g = det(∇Gᵀ ∇G)` (`Article.tex:1097`). -/
def volumeMetricDet (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((volumeJacobian F ξ)ᵀ * volumeJacobian F ξ).det

theorem volumeMetricDet_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    volumeMetricDet F ξ = ((volumeJacobian F ξ)ᵀ * volumeJacobian F ξ).det := by rfl

/-- Exact identity `g = (det ∇G)^2` (`Article.tex:1097, 1115`). -/
theorem volumeMetricDet_eq_det_sq (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    volumeMetricDet F ξ = (volumeJacobian F ξ).det ^ 2 := by
  rw [volumeMetricDet_def, Matrix.det_mul, Matrix.det_transpose, sq]

end VolumeMetric

/-! ### 2. Neumann series expansion for `(∇G)⁻¹` and `(∇Gᵀ ∇G)⁻¹` (Appendix B.3) -/

section NeumannSeries

open scoped Matrix.Norms.L2Operator

private lemma one_sub_mul_tsum_pow {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : ‖M‖ < 1) :
    (1 - M) * (∑' k : ℕ, M ^ k) = 1 := by
  have hs : Summable (fun k : ℕ ↦ M ^ k) := summable_geometric_of_norm_lt_one hM
  have hmul : M * (∑' k : ℕ, M ^ k) = ∑' k : ℕ, M ^ (k + 1) := by
    rw [← hs.tsum_mul_left M]
    refine tsum_congr fun k ↦ ?_
    rw [pow_succ']
  have hsplit : (∑' k : ℕ, M ^ k) = 1 + ∑' k : ℕ, M ^ (k + 1) := by
    simpa [pow_zero] using hs.tsum_eq_zero_add
  rw [sub_mul, one_mul, hmul]
  nth_rw 1 [hsplit]
  rw [add_sub_cancel_right]

private lemma tsum_pow_mul_one_sub {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : ‖M‖ < 1) :
    (∑' k : ℕ, M ^ k) * (1 - M) = 1 := by
  have hs : Summable (fun k : ℕ ↦ M ^ k) := summable_geometric_of_norm_lt_one hM
  have hmul : (∑' k : ℕ, M ^ k) * M = ∑' k : ℕ, M ^ (k + 1) := by
    rw [← hs.tsum_mul_right M]
    refine tsum_congr fun k ↦ ?_
    rw [pow_succ]
  have hsplit : (∑' k : ℕ, M ^ k) = 1 + ∑' k : ℕ, M ^ (k + 1) := by
    simpa [pow_zero] using hs.tsum_eq_zero_add
  rw [mul_sub, mul_one, hmul]
  nth_rw 1 [hsplit]
  rw [add_sub_cancel_right]

private lemma isUnit_one_sub_of_norm_lt_one {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : ‖M‖ < 1) :
    IsUnit (1 - M) :=
  ⟨⟨1 - M, ∑' k : ℕ, M ^ k, one_sub_mul_tsum_pow hM, tsum_pow_mul_one_sub hM⟩, rfl⟩

private lemma inv_one_sub_eq_tsum {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : ‖M‖ < 1) :
    (1 - M)⁻¹ = ∑' k : ℕ, M ^ k :=
  Matrix.inv_eq_right_inv (one_sub_mul_tsum_pow hM)

private lemma norm_inv_one_sub_le {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : ‖M‖ < 1) :
    ‖(1 - M)⁻¹‖ ≤ (1 - ‖M‖)⁻¹ := by
  have hone : ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ = 1 := by simp
  calc
    ‖(1 - M)⁻¹‖ = ‖∑' k : ℕ, M ^ k‖ := by rw [inv_one_sub_eq_tsum hM]
    _ ≤ ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ - 1 + (1 - ‖M‖)⁻¹ :=
          tsum_geometric_le_of_norm_lt_one M hM
    _ = (1 - ‖M‖)⁻¹ := by rw [hone]; ring

private lemma inv_one_sub_eq_partial_sum {M : Matrix (Fin 3) (Fin 3) ℝ} (n : ℕ) (hM : ‖M‖ < 1) :
    (1 - M)⁻¹ = (∑ i ∈ Finset.range n, M ^ i) + M ^ n * (1 - M)⁻¹ := by
  have hs : Summable (fun k : ℕ ↦ M ^ k) := summable_geometric_of_norm_lt_one hM
  have hsum : (1 - M)⁻¹ = (∑ i ∈ Finset.range n, M ^ i) + ∑' k : ℕ, M ^ (k + n) := by
    rw [inv_one_sub_eq_tsum hM, ← hs.sum_add_tsum_nat_add n]
  have htail : (∑' k : ℕ, M ^ (k + n)) = M ^ n * (1 - M)⁻¹ := by
    calc
      (∑' k : ℕ, M ^ (k + n)) = ∑' k : ℕ, M ^ n * M ^ k :=
        tsum_congr fun k ↦ by rw [add_comm k n, pow_add]
      _ = M ^ n * ∑' k : ℕ, M ^ k := hs.tsum_mul_left (M ^ n)
      _ = M ^ n * (1 - M)⁻¹ := by rw [inv_one_sub_eq_tsum hM]
  nth_rw 1 [hsum]
  rw [htail]

private lemma perturbation_eq_one_sub_mul
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) (ξ : EuclideanSpace ℝ (Fin 3))
    (hnc : normalCross F (surfCoordCLM ξ) ≠ 0) :
    let p := surfCoordCLM ξ
    let A := surfaceFrameMatrix F p
    let X := normalDerivMatrix F p
    let M := -(ξ 2 • (X * A⁻¹))
    volumeJacobian F ξ = (1 - M) * A := by
  intro p A X M
  have hA : IsUnit A := isUnit_surfaceFrame_of_normalCross_ne_zero hnc
  have hmulA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  calc
    volumeJacobian F ξ = A + ξ 2 • X := volumeJacobian_eq_add_smul F ξ
    _ = 1 * A + ξ 2 • (X * (A⁻¹ * A)) := by rw [Matrix.one_mul, hmulA, Matrix.mul_one]
    _ = (1 + ξ 2 • (X * A⁻¹)) * A := by
          rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = (1 - M) * A := by simp only [M, sub_neg_eq_add]

/-- Invertibility of `∇G` when `|ξ₃| ‖X A⁻¹‖ < 1` (`Article.tex:1171`). -/
theorem isUnit_volumeJacobian_of_norm_lt
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {ξ : EuclideanSpace ℝ (Fin 3)}
    (hnc : normalCross F (surfCoordCLM ξ) ≠ 0)
    (hnorm : |ξ 2| * ‖normalDerivMatrix F (surfCoordCLM ξ) *
      (surfaceFrameMatrix F (surfCoordCLM ξ))⁻¹‖ < 1) :
    IsUnit (volumeJacobian F ξ) := by
  let p := surfCoordCLM ξ
  let M := -(ξ 2 • (normalDerivMatrix F p * (surfaceFrameMatrix F p)⁻¹))
  have hM : ‖M‖ < 1 := by simpa [M, norm_neg, norm_smul, Real.norm_eq_abs] using hnorm
  rw [perturbation_eq_one_sub_mul F ξ hnc]
  exact (isUnit_one_sub_of_norm_lt_one hM).mul (isUnit_surfaceFrame_of_normalCross_ne_zero hnc)

/-- **Neumann series expansion (`Article.tex:1171-1173`):**
`(∇G)⁻¹ = A⁻¹ ∑_{k=0}^∞ (-ξ₃ X A⁻¹)^k` when `normalCross ≠ 0` and `|ξ₃| ‖X A⁻¹‖ < 1`. -/
theorem volumeJacobian_inv_eq_tsum
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {ξ : EuclideanSpace ℝ (Fin 3)}
    (hnc : normalCross F (surfCoordCLM ξ) ≠ 0)
    (hnorm : |ξ 2| * ‖normalDerivMatrix F (surfCoordCLM ξ) *
      (surfaceFrameMatrix F (surfCoordCLM ξ))⁻¹‖ < 1) :
    let p := surfCoordCLM ξ
    let A := surfaceFrameMatrix F p
    let X := normalDerivMatrix F p
    (volumeJacobian F ξ)⁻¹ = A⁻¹ * ∑' k : ℕ, (-(ξ 2 • (X * A⁻¹))) ^ k := by
  intro p A X
  let M := -(ξ 2 • (X * A⁻¹))
  have hM : ‖M‖ < 1 := by simpa [M, norm_neg, norm_smul, Real.norm_eq_abs] using hnorm
  rw [perturbation_eq_one_sub_mul F ξ hnc, Matrix.mul_inv_rev, inv_one_sub_eq_tsum hM]

/-- Quantitative second-order remainder bound for the Neumann series (`Article.tex:1173`):
`‖(∇G)⁻¹ - (A⁻¹ - ξ₃ A⁻¹ X A⁻¹)‖ ≤ ‖A⁻¹‖ * (|ξ₃| ‖X A⁻¹‖)^2 * (1 - |ξ₃| ‖X A⁻¹‖)⁻¹`. -/
theorem volumeJacobian_inv_sub_firstOrder_norm_le
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {ξ : EuclideanSpace ℝ (Fin 3)}
    (hnc : normalCross F (surfCoordCLM ξ) ≠ 0)
    (hnorm : |ξ 2| * ‖normalDerivMatrix F (surfCoordCLM ξ) *
      (surfaceFrameMatrix F (surfCoordCLM ξ))⁻¹‖ < 1) :
    let p := surfCoordCLM ξ
    let A := surfaceFrameMatrix F p
    let X := normalDerivMatrix F p
    let r := |ξ 2| * ‖X * A⁻¹‖
    ‖(volumeJacobian F ξ)⁻¹ - (A⁻¹ - ξ 2 • (A⁻¹ * X * A⁻¹))‖ ≤
      ‖A⁻¹‖ * r ^ 2 * (1 - r)⁻¹ := by
  intro p A X r
  let M := -(ξ 2 • (X * A⁻¹))
  have hMnorm : ‖M‖ = r := by simp [M, r, norm_neg, norm_smul, Real.norm_eq_abs]
  have hM : ‖M‖ < 1 := hMnorm ▸ hnorm
  have hinv : (volumeJacobian F ξ)⁻¹ = A⁻¹ * (1 - M)⁻¹ := by
    rw [perturbation_eq_one_sub_mul F ξ hnc, Matrix.mul_inv_rev]
  have hpart := inv_one_sub_eq_partial_sum 2 hM
  have hM1 : A⁻¹ * (1 + M) = A⁻¹ - ξ 2 • (A⁻¹ * X * A⁻¹) := by
    rw [Matrix.mul_add, Matrix.mul_one]
    simp only [M, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_assoc, sub_eq_add_neg]
  have hdiff : (volumeJacobian F ξ)⁻¹ - (A⁻¹ - ξ 2 • (A⁻¹ * X * A⁻¹)) =
      A⁻¹ * (M ^ 2 * (1 - M)⁻¹) := by
    calc
      (volumeJacobian F ξ)⁻¹ - (A⁻¹ - ξ 2 • (A⁻¹ * X * A⁻¹))
        = A⁻¹ * ((∑ i ∈ Finset.range 2, M ^ i) + M ^ 2 * (1 - M)⁻¹) -
            (A⁻¹ - ξ 2 • (A⁻¹ * X * A⁻¹)) := by rw [hinv]; nth_rw 1 [hpart]
      _ = A⁻¹ * (1 + M) + A⁻¹ * (M ^ 2 * (1 - M)⁻¹) - (A⁻¹ - ξ 2 • (A⁻¹ * X * A⁻¹)) := by
            rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, Matrix.mul_add]
      _ = A⁻¹ * (M ^ 2 * (1 - M)⁻¹) := by rw [hM1, add_sub_cancel_left]
  rw [hdiff]
  calc
    ‖A⁻¹ * (M ^ 2 * (1 - M)⁻¹)‖ ≤ ‖A⁻¹‖ * ‖M ^ 2 * (1 - M)⁻¹‖ := norm_mul_le _ _
    _ ≤ ‖A⁻¹‖ * (‖M ^ 2‖ * ‖(1 - M)⁻¹‖) := by gcongr; exact norm_mul_le _ _
    _ ≤ ‖A⁻¹‖ * (‖M‖ ^ 2 * (1 - ‖M‖)⁻¹) := by
          gcongr
          · exact norm_pow_le' M (by norm_num)
          · exact norm_inv_one_sub_le hM
    _ = ‖A⁻¹‖ * r ^ 2 * (1 - r)⁻¹ := by rw [hMnorm, mul_assoc]

/-- Quantitative first-order remainder bound `‖(∇G)⁻¹ - A⁻¹‖ = O(|ξ₃|)` (`Article.tex:1175`). -/
theorem volumeJacobian_inv_sub_inv_norm_le
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {ξ : EuclideanSpace ℝ (Fin 3)}
    (hnc : normalCross F (surfCoordCLM ξ) ≠ 0)
    (hnorm : |ξ 2| * ‖normalDerivMatrix F (surfCoordCLM ξ) *
      (surfaceFrameMatrix F (surfCoordCLM ξ))⁻¹‖ < 1) :
    let p := surfCoordCLM ξ
    let A := surfaceFrameMatrix F p
    let X := normalDerivMatrix F p
    let r := |ξ 2| * ‖X * A⁻¹‖
    ‖(volumeJacobian F ξ)⁻¹ - A⁻¹‖ ≤ ‖A⁻¹‖ * r * (1 - r)⁻¹ := by
  intro p A X r
  let M := -(ξ 2 • (X * A⁻¹))
  have hMnorm : ‖M‖ = r := by simp [M, r, norm_neg, norm_smul, Real.norm_eq_abs]
  have hM : ‖M‖ < 1 := hMnorm ▸ hnorm
  have hinv : (volumeJacobian F ξ)⁻¹ = A⁻¹ * (1 - M)⁻¹ := by
    rw [perturbation_eq_one_sub_mul F ξ hnc, Matrix.mul_inv_rev]
  have hpart := inv_one_sub_eq_partial_sum 1 hM
  have hdiff : (volumeJacobian F ξ)⁻¹ - A⁻¹ = A⁻¹ * (M * (1 - M)⁻¹) := by
    calc
      (volumeJacobian F ξ)⁻¹ - A⁻¹
        = A⁻¹ * ((∑ i ∈ Finset.range 1, M ^ i) + M ^ 1 * (1 - M)⁻¹) - A⁻¹ := by
            rw [hinv]; nth_rw 1 [hpart]
      _ = A⁻¹ + A⁻¹ * (M * (1 - M)⁻¹) - A⁻¹ := by
            rw [Finset.sum_range_one, pow_zero, pow_one, Matrix.mul_add, Matrix.mul_one]
      _ = A⁻¹ * (M * (1 - M)⁻¹) := add_sub_cancel_left _ _
  rw [hdiff]
  calc
    ‖A⁻¹ * (M * (1 - M)⁻¹)‖ ≤ ‖A⁻¹‖ * ‖M * (1 - M)⁻¹‖ := norm_mul_le _ _
    _ ≤ ‖A⁻¹‖ * (‖M‖ * ‖(1 - M)⁻¹‖) := by gcongr; exact norm_mul_le _ _
    _ ≤ ‖A⁻¹‖ * (‖M‖ * (1 - ‖M‖)⁻¹) := by gcongr; exact norm_inv_one_sub_le hM
    _ = ‖A⁻¹‖ * r * (1 - r)⁻¹ := by rw [hMnorm]; ring

private lemma inv_transpose_mul_self_of_isUnit {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : IsUnit B) :
    (Bᵀ * B)⁻¹ = B⁻¹ * (B⁻¹)ᵀ := by
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hmul1 : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hdet
  have hmul2 : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hdet
  have hmulT : (B⁻¹)ᵀ * Bᵀ = 1 := by
    rw [← Matrix.transpose_mul, hmul1, Matrix.transpose_one]
  refine Matrix.inv_eq_left_inv ?_
  calc
    (B⁻¹ * (B⁻¹)ᵀ) * (Bᵀ * B) = B⁻¹ * (((B⁻¹)ᵀ * Bᵀ) * B) := by
        simp only [Matrix.mul_assoc]
    _ = B⁻¹ * (1 * B) := by rw [hmulT]
    _ = 1 := by rw [Matrix.one_mul, hmul2]

private lemma norm_transpose_real (B : Matrix (Fin 3) (Fin 3) ℝ) : ‖Bᵀ‖ = ‖B‖ := by
  simpa using Matrix.l2_opNorm_conjTranspose (𝕜 := ℝ) B

/-- Metric tensor approximation `(∇Gᵀ ∇G)⁻¹ = (Aᵀ A)⁻¹ + O(|ξ₃|)` (`Article.tex:1177`). -/
theorem volumeContravariantMetric_sub_inv_norm_le
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {ξ : EuclideanSpace ℝ (Fin 3)}
    (hnc : normalCross F (surfCoordCLM ξ) ≠ 0)
    (hnorm : |ξ 2| * ‖normalDerivMatrix F (surfCoordCLM ξ) *
      (surfaceFrameMatrix F (surfCoordCLM ξ))⁻¹‖ < 1) :
    let p := surfCoordCLM ξ
    let A := surfaceFrameMatrix F p
    let X := normalDerivMatrix F p
    let r := |ξ 2| * ‖X * A⁻¹‖
    let e := ‖A⁻¹‖ * r * (1 - r)⁻¹
    ‖volumeContravariantMetric F ξ - (Aᵀ * A)⁻¹‖ ≤ (2 * ‖A⁻¹‖ + e) * e := by
  intro p A X r e
  have hG : IsUnit (volumeJacobian F ξ) := isUnit_volumeJacobian_of_norm_lt hnc hnorm
  have hA : IsUnit A := isUnit_surfaceFrame_of_normalCross_ne_zero hnc
  have hGinv : volumeContravariantMetric F ξ =
      (volumeJacobian F ξ)⁻¹ * ((volumeJacobian F ξ)⁻¹)ᵀ := by
    rw [volumeContravariantMetric_def]
    exact inv_transpose_mul_self_of_isUnit hG
  have hAinv : (Aᵀ * A)⁻¹ = A⁻¹ * (A⁻¹)ᵀ := inv_transpose_mul_self_of_isUnit hA
  have hsub_eq : (volumeJacobian F ξ)⁻¹ * ((volumeJacobian F ξ)⁻¹)ᵀ - A⁻¹ * (A⁻¹)ᵀ =
      ((volumeJacobian F ξ)⁻¹ - A⁻¹) * ((volumeJacobian F ξ)⁻¹)ᵀ +
        A⁻¹ * ((volumeJacobian F ξ)⁻¹ - A⁻¹)ᵀ := by
    rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have he : ‖(volumeJacobian F ξ)⁻¹ - A⁻¹‖ ≤ e :=
    volumeJacobian_inv_sub_inv_norm_le hnc hnorm
  have heT : ‖((volumeJacobian F ξ)⁻¹ - A⁻¹)ᵀ‖ ≤ e := by
    rw [norm_transpose_real]; exact he
  have hGn : ‖((volumeJacobian F ξ)⁻¹)ᵀ‖ ≤ ‖A⁻¹‖ + e := by
    rw [norm_transpose_real]
    calc
      ‖(volumeJacobian F ξ)⁻¹‖ = ‖A⁻¹ + ((volumeJacobian F ξ)⁻¹ - A⁻¹)‖ := by
          rw [add_sub_cancel]
      _ ≤ ‖A⁻¹‖ + ‖(volumeJacobian F ξ)⁻¹ - A⁻¹‖ := norm_add_le _ _
      _ ≤ ‖A⁻¹‖ + e := by gcongr
  rw [hGinv, hAinv, hsub_eq]
  calc
    ‖((volumeJacobian F ξ)⁻¹ - A⁻¹) * ((volumeJacobian F ξ)⁻¹)ᵀ +
        A⁻¹ * ((volumeJacobian F ξ)⁻¹ - A⁻¹)ᵀ‖
      ≤ ‖((volumeJacobian F ξ)⁻¹ - A⁻¹) * ((volumeJacobian F ξ)⁻¹)ᵀ‖ +
          ‖A⁻¹ * ((volumeJacobian F ξ)⁻¹ - A⁻¹)ᵀ‖ := norm_add_le _ _
    _ ≤ ‖(volumeJacobian F ξ)⁻¹ - A⁻¹‖ * ‖((volumeJacobian F ξ)⁻¹)ᵀ‖ +
          ‖A⁻¹‖ * ‖((volumeJacobian F ξ)⁻¹ - A⁻¹)ᵀ‖ := by
          gcongr <;> exact norm_mul_le _ _
    _ ≤ e * (‖A⁻¹‖ + e) + ‖A⁻¹‖ * e := by
          have he_nonneg : 0 ≤ e := (norm_nonneg _).trans he
          gcongr
    _ = (2 * ‖A⁻¹‖ + e) * e := by ring

end NeumannSeries

/-! ### 3. Elasticity tensor contraction and plane-stress elimination (Appendix B.3) -/

section ElasticityReduction

open Elasticity

/-- Linear elastic isotropic 3D elasticity tensor
`C^{ijkl} = λ g^{ij} g^{kl} + μ (g^{ik} g^{jl} + g^{il} g^{jk})` (`Article.tex:225, 1152`). -/
def elasticityTensor3D (lambda mu : ℝ) (gInv : Matrix (Fin 3) (Fin 3) ℝ) :
    FourthOrderTensor (Fin 3) :=
  fun i j k l ↦ lambda * gInv i j * gInv k l + mu * (gInv i k * gInv j l + gInv i l * gInv j k)

theorem elasticityTensor3D_def (lambda mu : ℝ) (gInv : Matrix (Fin 3) (Fin 3) ℝ) :
    elasticityTensor3D lambda mu gInv = fun i j k l ↦
      lambda * gInv i j * gInv k l + mu * (gInv i k * gInv j l + gInv i l * gInv j k) := by rfl

@[simp, grind =]
theorem elasticityTensor3D_apply (lambda mu : ℝ) (gInv : Matrix (Fin 3) (Fin 3) ℝ)
    (i j k l : Fin 3) :
    elasticityTensor3D lambda mu gInv i j k l =
      lambda * gInv i j * gInv k l + mu * (gInv i k * gInv j l + gInv i l * gInv j k) := by rfl

/-- Leading-order approximate elasticity tensor `A^{ijkl}` built from `a^{ij}`
(`Article.tex:1181`). -/
def approxElasticityTensor (lambda mu : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) : FourthOrderTensor (Fin 3) :=
  elasticityTensor3D lambda mu (surfToVolBlock (invFirstFundForm F p) 1)

theorem approxElasticityTensor_def (lambda mu : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    approxElasticityTensor lambda mu F p =
      elasticityTensor3D lambda mu (surfToVolBlock (invFirstFundForm F p) 1) := by rfl

/-- 2D shell elasticity tensor
`E^{αβγδ} = (2λμ / (λ + 2μ)) a^{αβ} a^{γδ} + μ (a^{αγ} a^{βδ} + a^{αδ} a^{βγ})`
(`Article.tex:316, 1210`). -/
def shellElasticityTensor (lambda mu : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) : FourthOrderTensor (Fin 2) :=
  let aInv := invFirstFundForm F p
  fun α β γ δ ↦
    (2 * lambda * mu / (lambda + 2 * mu)) * aInv α β * aInv γ δ +
      mu * (aInv α γ * aInv β δ + aInv α δ * aInv β γ)

theorem shellElasticityTensor_def (lambda mu : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    shellElasticityTensor lambda mu F p =
      let aInv := invFirstFundForm F p
      fun α β γ δ ↦
        (2 * lambda * mu / (lambda + 2 * mu)) * aInv α β * aInv γ δ +
          mu * (aInv α γ * aInv β δ + aInv α δ * aInv β γ) := by rfl

@[simp, grind =]
theorem shellElasticityTensor_apply (lambda mu : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) (α β γ δ : Fin 2) :
    shellElasticityTensor lambda mu F p α β γ δ =
      (2 * lambda * mu / (lambda + 2 * mu)) *
          invFirstFundForm F p α β * invFirstFundForm F p γ δ +
        mu * (invFirstFundForm F p α γ * invFirstFundForm F p β δ +
          invFirstFundForm F p α δ * invFirstFundForm F p β γ) := by rfl

theorem hasMinorSymm_elasticityTensor3D (lambda mu : ℝ) {gInv : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : gInv.IsSymm) : HasMinorSymm (elasticityTensor3D lambda mu gInv) := by
  rw [hasMinorSymm_iff]
  intro i j k l
  simp only [elasticityTensor3D_apply]
  have hij : gInv j i = gInv i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hg i) j
  have hkl : gInv l k = gInv k l := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hg k) l
  exact ⟨by rw [hij]; ring, by rw [hkl]; ring⟩

theorem hasMajorSymm_elasticityTensor3D (lambda mu : ℝ) {gInv : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : gInv.IsSymm) : HasMajorSymm (elasticityTensor3D lambda mu gInv) := by
  rw [hasMajorSymm_iff]
  intro i j k l
  simp only [elasticityTensor3D_apply]
  have hki : gInv k i = gInv i k := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hg i) k
  have hlj : gInv l j = gInv j l := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hg j) l
  have hli : gInv l i = gInv i l := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hg i) l
  have hkj : gInv k j = gInv j k := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hg j) k
  rw [hki, hlj, hli, hkj]; ring

theorem hasMinorSymm_approxElasticityTensor (lambda mu : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    HasMinorSymm (approxElasticityTensor lambda mu F p) :=
  hasMinorSymm_elasticityTensor3D lambda mu
    (surfToVolBlock_isSymm (invFirstFundForm_isSymm F p) 1)

theorem hasMajorSymm_approxElasticityTensor (lambda mu : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    HasMajorSymm (approxElasticityTensor lambda mu F p) :=
  hasMajorSymm_elasticityTensor3D lambda mu
    (surfToVolBlock_isSymm (invFirstFundForm_isSymm F p) 1)

theorem hasMinorSymm_shellElasticityTensor (lambda mu : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    HasMinorSymm (shellElasticityTensor lambda mu F p) := by
  rw [hasMinorSymm_iff]
  intro α β γ δ
  simp only [shellElasticityTensor_apply, invFirstFundForm_symm F p β α,
    invFirstFundForm_symm F p δ γ]
  exact ⟨by ring, by ring⟩

theorem hasMajorSymm_shellElasticityTensor (lambda mu : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    HasMajorSymm (shellElasticityTensor lambda mu F p) := by
  rw [hasMajorSymm_iff]
  intro α β γ δ
  simp only [shellElasticityTensor_apply]
  rw [invFirstFundForm_symm F p γ α, invFirstFundForm_symm F p δ β,
    invFirstFundForm_symm F p δ α, invFirstFundForm_symm F p γ β]
  ring

/-- Identities `\eqref{eq: comp_A}` (`Article.tex:1184-1190`) for `approxElasticityTensor`. -/
theorem approxElasticityTensor_comp_identities (lambda mu : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    let A := approxElasticityTensor lambda mu F p
    (∀ α β : Fin 2, A 2 2 ⟨α.1, Nat.lt_succ_of_lt α.2⟩ ⟨β.1, Nat.lt_succ_of_lt β.2⟩ =
      lambda * invFirstFundForm F p α β) ∧
    (∀ α β : Fin 2, A 2 ⟨α.1, Nat.lt_succ_of_lt α.2⟩ ⟨β.1, Nat.lt_succ_of_lt β.2⟩ 2 =
      mu * invFirstFundForm F p α β) ∧
    A 2 2 2 2 = lambda + 2 * mu ∧
    (∀ α β γ : Fin 2, A ⟨α.1, Nat.lt_succ_of_lt α.2⟩ ⟨β.1, Nat.lt_succ_of_lt β.2⟩
      ⟨γ.1, Nat.lt_succ_of_lt γ.2⟩ 2 = 0) ∧
    (∀ α : Fin 2, A ⟨α.1, Nat.lt_succ_of_lt α.2⟩ 2 2 2 = 0) :=
  ⟨fun _ _ ↦ by simp [approxElasticityTensor_def],
   fun _ _ ↦ by simp [approxElasticityTensor_def],
   by simp [approxElasticityTensor_def]; ring,
   fun _ _ _ ↦ by simp [approxElasticityTensor_def],
   fun _ ↦ by simp [approxElasticityTensor_def]⟩

/-- Plane-stress thickness strain `ε_{33} = -(λ/(λ+2μ)) a^{γδ} ε_{γδ}` (`\eqref{eq: eps_33}`). -/
def planeStressThicknessStrain (lambda mu : ℝ) (aInv eps : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  -(lambda / (lambda + 2 * mu)) * ∑ γ : Fin 2, ∑ δ : Fin 2, aInv γ δ * eps γ δ

theorem planeStressThicknessStrain_def (lambda mu : ℝ) (aInv eps : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStressThicknessStrain lambda mu aInv eps =
      -(lambda / (lambda + 2 * mu)) * ∑ γ : Fin 2, ∑ δ : Fin 2, aInv γ δ * eps γ δ := by rfl

/-- Leading `2 × 2` in-plane submatrix of a `3 × 3` matrix. -/
def inPlaneStrainMat (eps : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦ eps ⟨α.1, Nat.lt_succ_of_lt α.2⟩ ⟨β.1, Nat.lt_succ_of_lt β.2⟩

theorem inPlaneStrainMat_def (eps : Matrix (Fin 3) (Fin 3) ℝ) :
    inPlaneStrainMat eps =
      Matrix.of fun α β ↦ eps ⟨α.1, Nat.lt_succ_of_lt α.2⟩ ⟨β.1, Nat.lt_succ_of_lt β.2⟩ := by rfl

@[simp, grind =]
theorem inPlaneStrainMat_apply (eps : Matrix (Fin 3) (Fin 3) ℝ) (α β : Fin 2) :
    inPlaneStrainMat eps α β = eps ⟨α.1, Nat.lt_succ_of_lt α.2⟩ ⟨β.1, Nat.lt_succ_of_lt β.2⟩ := by
  simp [inPlaneStrainMat_def]

private lemma fin3_mk0 (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := rfl

private lemma fin3_mk1 (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := rfl

/-- Plane stress condition `σ_{33} = A^{33kl} ε_{kl} = 0` (`\eqref{eq: eps_33}`). -/
theorem sigma33_eq_zero_of_planeStressThicknessStrain {lambda mu : ℝ}
    (hdenom : lambda + 2 * mu ≠ 0) (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) {eps : Matrix (Fin 3) (Fin 3) ℝ}
    (heps33 : eps 2 2 = planeStressThicknessStrain lambda mu (invFirstFundForm F p)
      (inPlaneStrainMat eps)) :
    ∑ k : Fin 3, ∑ l : Fin 3, approxElasticityTensor lambda mu F p 2 2 k l * eps k l = 0 := by
  let s : ℝ :=
    ∑ γ : Fin 2, ∑ δ : Fin 2, invFirstFundForm F p γ δ * inPlaneStrainMat eps γ δ
  have h33 : eps 2 2 = -(lambda / (lambda + 2 * mu)) * s := by
    simpa [s, planeStressThicknessStrain_def] using heps33
  have h_lin : lambda * s + (lambda + 2 * mu) * eps 2 2 = 0 := by
    rw [h33]
    field_simp [hdenom]
    ring
  dsimp only [s] at h_lin
  simp only [inPlaneStrainMat_apply, Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one,
    fin3_mk0, fin3_mk1] at h_lin
  simp only [Fin.sum_univ_three, approxElasticityTensor_def, elasticityTensor3D_apply,
    surfToVolBlock_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  linear_combination h_lin

/-- **Plane-stress contraction identity (`Article.tex:1202-1207`):**
For symmetric `3 × 3` strain tensors satisfying the plane-stress relation `\eqref{eq: eps_33}`,
`A^{ijkl} εV_{ij} εU_{kl} = E^{αβγδ} εV_{αβ} εU_{γδ} + γV_α (μ a^{αβ}) γU_β` with
`γ_α = 2 ε_{3α}`. -/
theorem approxElasticity_quadContract_planeStress {lambda mu : ℝ}
    (hdenom : lambda + 2 * mu ≠ 0) (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) {epsV epsU : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymV : epsV.IsSymm) (hsymU : epsU.IsSymm)
    (hepsV33 : epsV 2 2 = planeStressThicknessStrain lambda mu (invFirstFundForm F p)
      (inPlaneStrainMat epsV))
    (hepsU33 : epsU 2 2 = planeStressThicknessStrain lambda mu (invFirstFundForm F p)
      (inPlaneStrainMat epsU)) :
    quadContract (approxElasticityTensor lambda mu F p) (outerProd epsV epsU) =
      quadContract (shellElasticityTensor lambda mu F p)
          (outerProd (inPlaneStrainMat epsV) (inPlaneStrainMat epsU)) +
        ∑ α : Fin 2, ∑ β : Fin 2,
          (2 * epsV 2 ⟨α.1, Nat.lt_succ_of_lt α.2⟩) *
            (mu * invFirstFundForm F p α β) *
            (2 * epsU 2 ⟨β.1, Nat.lt_succ_of_lt β.2⟩) := by
  have hV02 : epsV 0 2 = epsV 2 0 := congrFun (congrFun hsymV 2) 0
  have hV12 : epsV 1 2 = epsV 2 1 := congrFun (congrFun hsymV 2) 1
  have hU02 : epsU 0 2 = epsU 2 0 := congrFun (congrFun hsymU 2) 0
  have hU12 : epsU 1 2 = epsU 2 1 := congrFun (congrFun hsymU 2) 1
  have ha01 : invFirstFundForm F p 1 0 = invFirstFundForm F p 0 1 :=
    invFirstFundForm_symm F p 1 0
  let sV : ℝ :=
    ∑ γ : Fin 2, ∑ δ : Fin 2, invFirstFundForm F p γ δ * inPlaneStrainMat epsV γ δ
  let sU : ℝ :=
    ∑ γ : Fin 2, ∑ δ : Fin 2, invFirstFundForm F p γ δ * inPlaneStrainMat epsU γ δ
  have hV33 : epsV 2 2 = -(lambda / (lambda + 2 * mu)) * sV := by
    simpa [sV, planeStressThicknessStrain_def] using hepsV33
  have hU33 : epsU 2 2 = -(lambda / (lambda + 2 * mu)) * sU := by
    simpa [sU, planeStressThicknessStrain_def] using hepsU33
  have h_scalar :
      lambda * sV * sU + lambda * sV * epsU 2 2 + lambda * epsV 2 2 * sU +
          (lambda + 2 * mu) * epsV 2 2 * epsU 2 2 =
        (2 * lambda * mu / (lambda + 2 * mu)) * sV * sU := by
    rw [hV33, hU33]
    field_simp [hdenom]
    ring
  dsimp only [sV, sU] at h_scalar
  simp only [inPlaneStrainMat_apply, Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one,
    fin3_mk0, fin3_mk1, ha01] at h_scalar
  simp only [quadContract_def, outerProd_apply, approxElasticityTensor_def,
    elasticityTensor3D_apply, shellElasticityTensor_apply, surfToVolBlock_def,
    inPlaneStrainMat_apply, Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue, Fin.val_zero,
    Fin.val_one, fin3_mk0, fin3_mk1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hV02, hV12, hU02, hU12, ha01]
  linear_combination h_scalar

end ElasticityReduction

end Papers.arxiv_2509_00522
