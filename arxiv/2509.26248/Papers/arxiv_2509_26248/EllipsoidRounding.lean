module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katzper Michno, "On Boolean PCSPs with
   Polynomial Threshold Polymorphisms", arXiv:2509.26248, https://arxiv.org/abs/2509.26248.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Convex.Ellipsoid
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Precision Perturbation Bounds for Central-Cut Ellipsoids

This module proves self-contained finite-precision rounding bounds for Khachiyan's central-cut
ellipsoid update (`Matrix.centralCutShape`, `Matrix.centralCutCenter`), built directly on
`CslibFrontier.Foundations.Analysis.Convex.Ellipsoid` and Mathlib's `Matrix.PosDef`:

* **Elementary Löwner order inequalities** (`posSemidef_inv_sub_inv`,
  `det_le_det_of_posSemidef_sub`): proved via Cauchy–Schwarz for `PosDef` matrices and
  `Matrix.volume_ellipsoid`, without spectral decomposition.
* **Ball-in-ellipsoid lower bound** (`posSemidef_sub_sq_smul_one_of_ball_subset`): if
  `B(z, r) ⊆ E(A, c)`, the parallelogram identity for `A⁻¹` yields `r² • I ⪯ A`.
* **Gershgorin diagonal bump and trace bounds** (`posSemidef_diag_bump_add`,
  `posSemidef_diag_bump_sub`, `abs_entry_le_trace`, `trace_centralCutShape_le`,
  `abs_centralCutDir_le_sqrt_trace`).
* **Perturbed central-cut step** (`perturbed_centralCut_step`): if `(A_next, c_next)` approximates
  `((1 + δ) • A', c')` entrywise up to `2^{-p}` with a diagonal bump `(4 n / 2^p) • I`, then
  `A_next` is positive definite, `E(A', c') ⊆ E(A_next, c_next)`, `det A_next` shrinks by
  `exp (-1 / (2 (n + 1)))`, and `trace A_next ≤ 4 * trace A + 1`.

## Main results

* `posSemidef_inv_sub_inv`: Löwner antitonicity of matrix inverse on positive definite matrices.
* `det_le_det_of_posSemidef_sub`: Löwner monotonicity of determinant on positive definite matrices.
* `posSemidef_sub_sq_smul_one_of_ball_subset`: `B(z, r) ⊆ E(A, c) → (A - r² • 1).PosSemidef`.
* `perturbed_centralCut_step`: full containment, volume shrinkage, and trace growth for one
  finite-precision central-cut step.
-/

public section

namespace Papers.arxiv_2509_26248

open Finset Matrix MeasureTheory
open scoped BigOperators

section MatrixLowner

variable {ι : Type*}

/-- Symmetric matrix identity: a `PosSemidef` real matrix satisfies `Mᵀ = M`. -/
theorem posSemidef_transpose_eq {M : Matrix ι ι ℝ} (hM : M.PosSemidef) : Mᵀ = M :=
  hM.isHermitian.isSymm.eq

/-- If `A.PosDef` and `(B - A).PosSemidef`, then `B.PosDef`. -/
theorem posDef_of_posDef_of_posSemidef_sub {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hBA : (B - A).PosSemidef) : B.PosDef := by
  have hB_eq : B = A + (B - A) := (add_sub_cancel A B).symm
  rw [hB_eq]
  exact hA.add_posSemidef hBA

section FintypeLowner

variable [Fintype ι]

/-- Real symmetric dot-product commutativity for `PosSemidef` matrices. -/
theorem posSemidef_dotProduct_mulVec_comm {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (u v : ι → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) :=
  hM.isHermitian.isSymm.dotProduct_mulVec_comm

/-- Quadratic form convexity for a positive semidefinite real matrix:
`q (s • u + t • v) ≤ s * q u + t * q v` when `s, t ≥ 0` and `s + t = 1`. -/
theorem posSemidef_quadForm_combo_le {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (u v : ι → ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (s • u + t • v) ⬝ᵥ (M *ᵥ (s • u + t • v)) ≤
      s * (u ⬝ᵥ (M *ᵥ u)) + t * (v ⬝ᵥ (M *ᵥ v)) := by
  have hnn : 0 ≤ (u - v) ⬝ᵥ (M *ᵥ (u - v)) := by
    simpa using hM.dotProduct_mulVec_nonneg (u - v)
  have hsym : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := posSemidef_dotProduct_mulVec_comm hM u v
  have key : s * (u ⬝ᵥ (M *ᵥ u)) + t * (v ⬝ᵥ (M *ᵥ v)) -
      (s • u + t • v) ⬝ᵥ (M *ᵥ (s • u + t • v)) = s * t * ((u - v) ⬝ᵥ (M *ᵥ (u - v))) := by
    simp only [mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_sub, add_dotProduct,
      sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym,
      show t = 1 - s by linarith only [hst]]
    ring
  linarith only [key, mul_nonneg (mul_nonneg hs ht) hnn]

/-- Quadratic-form comparison: if `(B - A).PosSemidef`, then `x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ B *ᵥ x`. -/
theorem dotProduct_mulVec_le_of_posSemidef_sub {A B : Matrix ι ι ℝ} (hBA : (B - A).PosSemidef)
    (x : ι → ℝ) : x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) := by
  have hnn : 0 ≤ x ⬝ᵥ ((B - A) *ᵥ x) := by simpa using hBA.dotProduct_mulVec_nonneg x
  simp only [sub_mulVec, dotProduct_sub] at hnn
  linarith

end FintypeLowner

variable [Fintype ι] [DecidableEq ι]

/-- **Löwner antitonicity of matrix inverse**: if `A.PosDef`, `B.PosDef`, and `(B - A).PosSemidef`,
then `(A⁻¹ - B⁻¹).PosSemidef`. Proved directly via Cauchy–Schwarz for `A`. -/
theorem posSemidef_inv_sub_inv {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hBA : (B - A).PosSemidef) : (A⁻¹ - B⁻¹).PosSemidef := by
  have hHerm : (A⁻¹ - B⁻¹).IsHermitian := hA.inv.isHermitian.sub hB.inv.isHermitian
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun x ↦ ?_⟩
  simp only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg]
  by_cases hx : x = 0
  · subst hx; simp
  have hy_pos : 0 < x ⬝ᵥ (B⁻¹ *ᵥ x) := by simpa using hB.inv.dotProduct_mulVec_pos hx
  set u := A⁻¹ *ᵥ x
  set y := B⁻¹ *ᵥ x
  have hAu : A *ᵥ u = x := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
  have hBy : B *ᵥ y = x := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det B).mp hB.isUnit), one_mulVec]
  have huAv : u ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ (B⁻¹ *ᵥ x) := by
    rw [posSemidef_dotProduct_mulVec_comm hA.posSemidef u y, hAu, dotProduct_comm]
  have huAu : u ⬝ᵥ (A *ᵥ u) = x ⬝ᵥ (A⁻¹ *ᵥ x) := by
    rw [hAu, dotProduct_comm]
  have hyAy : y ⬝ᵥ (A *ᵥ y) ≤ x ⬝ᵥ (B⁻¹ *ᵥ x) := by
    calc y ⬝ᵥ (A *ᵥ y) ≤ y ⬝ᵥ (B *ᵥ y) := dotProduct_mulVec_le_of_posSemidef_sub hBA y
      _ = x ⬝ᵥ (B⁻¹ *ᵥ x) := by rw [hBy, dotProduct_comm]
  have hcs : (u ⬝ᵥ (A *ᵥ y)) ^ 2 ≤ (u ⬝ᵥ (A *ᵥ u)) * (y ⬝ᵥ (A *ᵥ y)) := by
    simpa only [star_trivial, ← sq] using hA.star_dotProduct_mulVec_mul_le u y
  rw [huAv, huAu] at hcs
  have hsq : (x ⬝ᵥ (B⁻¹ *ᵥ x)) ^ 2 ≤ (x ⬝ᵥ (A⁻¹ *ᵥ x)) * (x ⬝ᵥ (B⁻¹ *ᵥ x)) :=
    hcs.trans (mul_le_mul_of_nonneg_left hyAy
      (by simpa using hA.inv.posSemidef.dotProduct_mulVec_nonneg x))
  nlinarith

/-- **Löwner monotonicity of determinant**: if `A.PosDef`, `B.PosDef`, and `(B - A).PosSemidef`,
then `A.det ≤ B.det`. Proved in five lines from `posSemidef_inv_sub_inv` and `volume_ellipsoid`. -/
theorem det_le_det_of_posSemidef_sub {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hBA : (B - A).PosSemidef) : A.det ≤ B.det := by
  have hinv := posSemidef_inv_sub_inv hA hB hBA
  have hsub : ellipsoid A 0 ⊆ ellipsoid B 0 := fun x hx ↦ by
    rw [mem_ellipsoid, sub_zero] at hx ⊢
    exact (dotProduct_mulVec_le_of_posSemidef_sub hinv x).trans hx
  have hvol : volume (ellipsoid A 0) ≤ volume (ellipsoid B 0) :=
    MeasureTheory.measure_mono hsub
  rw [volume_ellipsoid hA, volume_ellipsoid hB] at hvol
  have hsqrt : √A.det ≤ √B.det :=
    (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).1 <|
      (ENNReal.mul_le_mul_iff_left volume_ellipsoid_one_zero_pos.ne'
        volume_ellipsoid_one_zero_lt_top.ne).1 hvol
  nlinarith [Real.sq_sqrt hA.det_pos.le, Real.sq_sqrt hB.det_pos.le,
    Real.sqrt_nonneg A.det, Real.sqrt_nonneg B.det]

/-- **Ball-in-ellipsoid lower bound**: if the closed ball `{x | (x - z) ⬝ᵥ (x - z) ≤ r²}` of
radius `r > 0` lies inside `ellipsoid A c`, then `(A - r² • 1).PosSemidef`. -/
theorem posSemidef_sub_sq_smul_one_of_ball_subset {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {r : ℝ} (hr : 0 < r) {z c : ι → ℝ}
    (hsub : {x | (x - z) ⬝ᵥ (x - z) ≤ r ^ 2} ⊆ ellipsoid A c) :
    (A - (r ^ 2) • (1 : Matrix ι ι ℝ)).PosSemidef := by
  -- First prove `(r⁻² • 1 - A⁻¹).PosSemidef` via the parallelogram identity for `A⁻¹`.
  have hinv_le : ((r ^ 2)⁻¹ • (1 : Matrix ι ι ℝ) - A⁻¹).PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    have hHerm : ((r ^ 2)⁻¹ • (1 : Matrix ι ι ℝ) - A⁻¹).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
        hA.inv.isHermitian.eq]
      simp
    refine ⟨hHerm, fun u ↦ ?_⟩
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg]
    by_cases hu : u = 0
    · subst hu; simp
    have huu : 0 < u ⬝ᵥ u := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
      calc (0 : ℝ) < u i * u i := mul_self_pos.2 hi
        _ ≤ ∑ j : ι, u j * u j :=
            Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (u j)) (Finset.mem_univ i)
    set s : ℝ := r / √(u ⬝ᵥ u)
    have hs_pos : 0 < s := div_pos hr (Real.sqrt_pos.2 huu)
    set w : ι → ℝ := s • u
    have hww : w ⬝ᵥ w = r ^ 2 := by
      simp only [w, smul_dotProduct, dotProduct_smul, smul_eq_mul, s]
      rw [← mul_assoc, ← sq, div_pow, Real.sq_sqrt huu.le, div_mul_cancel₀ _ huu.ne']
    have hplus : z + w ∈ ellipsoid A c := hsub (by
      change (z + w - z) ⬝ᵥ (z + w - z) ≤ r ^ 2
      rw [add_sub_cancel_left, hww])
    have hminus : z - w ∈ ellipsoid A c := hsub (by
      change (z - w - z) ⬝ᵥ (z - w - z) ≤ r ^ 2
      rw [sub_sub_cancel_left, neg_dotProduct, dotProduct_neg, neg_neg, hww])
    rw [mem_ellipsoid] at hplus hminus
    have hsym := posSemidef_dotProduct_mulVec_comm hA.inv.posSemidef (z - c) w
    have hpar : (z + w - c) ⬝ᵥ (A⁻¹ *ᵥ (z + w - c)) + (z - w - c) ⬝ᵥ (A⁻¹ *ᵥ (z - w - c)) =
        2 * ((z - c) ⬝ᵥ (A⁻¹ *ᵥ (z - c))) + 2 * (w ⬝ᵥ (A⁻¹ *ᵥ w)) := by
      rw [show z + w - c = (z - c) + w by abel, show z - w - c = (z - c) - w by abel]
      simp only [mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct,
        sub_dotProduct, hsym]
      ring
    have hzc_nn : 0 ≤ (z - c) ⬝ᵥ (A⁻¹ *ᵥ (z - c)) := by
      simpa using hA.inv.posSemidef.dotProduct_mulVec_nonneg (z - c)
    have hw_le : w ⬝ᵥ (A⁻¹ *ᵥ w) ≤ 1 := by linarith only [hplus, hminus, hpar, hzc_nn]
    have hw_eq : w ⬝ᵥ (A⁻¹ *ᵥ w) = r ^ 2 / (u ⬝ᵥ u) * (u ⬝ᵥ (A⁻¹ *ᵥ u)) := by
      simp only [w, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, s]
      rw [← mul_assoc, ← sq, div_pow, Real.sq_sqrt huu.le]
    rw [hw_eq] at hw_le
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h := (div_le_iff₀ huu).1 (by
      calc r ^ 2 * (u ⬝ᵥ (A⁻¹ *ᵥ u)) / (u ⬝ᵥ u) = r ^ 2 / (u ⬝ᵥ u) * (u ⬝ᵥ (A⁻¹ *ᵥ u)) := by ring
        _ ≤ 1 := hw_le)
    linarith
  have h1_pd : ((r ^ 2)⁻¹ • (1 : Matrix ι ι ℝ)).PosDef := PosDef.one.smul (by positivity)
  have hback := posSemidef_inv_sub_inv hA.inv h1_pd hinv_le
  have hinv_inv : (A⁻¹)⁻¹ = A := nonsing_inv_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA.isUnit)
  have h1_inv : (((r ^ 2)⁻¹ • (1 : Matrix ι ι ℝ)))⁻¹ = (r ^ 2) • (1 : Matrix ι ι ℝ) := by
    refine inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, Matrix.one_mul, mul_inv_cancel₀ (by positivity), one_smul]
  rwa [hinv_inv, h1_inv] at hback

/-- **Perturbed ellipsoid containment**: if `A'.PosDef`, `A_next` satisfies
`(1 + δ) • A' ⪯ A_next` and `ρ • 1 ⪯ A_next`, and `‖c_next - c'‖₂² ≤ δ² ρ / (4 (1 + δ) (2 + δ))`,
then `A_next.PosDef` and `ellipsoid A' c' ⊆ ellipsoid A_next c_next`. -/
theorem ellipsoid_subset_of_posSemidef_and_center_err {A' A_next : Matrix ι ι ℝ}
    (hA' : A'.PosDef) {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    (hge_A' : (A_next - (1 + δ) • A').PosSemidef)
    (hge_ρ : (A_next - ρ • (1 : Matrix ι ι ℝ)).PosSemidef)
    {c' c_next : ι → ℝ}
    (hc_err : (c_next - c') ⬝ᵥ (c_next - c') ≤ δ ^ 2 / (4 * (1 + δ) * (2 + δ)) * ρ) :
    A_next.PosDef ∧ ellipsoid A' c' ⊆ ellipsoid A_next c_next := by
  have hA_next : A_next.PosDef := posDef_of_posDef_of_posSemidef_sub (hA'.smul (by linarith)) hge_A'
  refine ⟨hA_next, fun x hx ↦ ?_⟩
  rw [mem_ellipsoid] at hx ⊢
  have hinv_A' : (((1 + δ) • A')⁻¹ - A_next⁻¹).PosSemidef :=
    posSemidef_inv_sub_inv (hA'.smul (by linarith)) hA_next hge_A'
  have hinv_ρ : ((ρ • (1 : Matrix ι ι ℝ))⁻¹ - A_next⁻¹).PosSemidef :=
    posSemidef_inv_sub_inv (PosDef.one.smul hρ) hA_next hge_ρ
  have hsmul_inv_A' : ((1 + δ) • A')⁻¹ = (1 + δ)⁻¹ • A'⁻¹ := by
    refine inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, inv_mul_cancel₀ (by linarith), one_smul,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det A').mp hA'.isUnit)]
  have hsmul_inv_ρ : (ρ • (1 : Matrix ι ι ℝ))⁻¹ = ρ⁻¹ • (1 : Matrix ι ι ℝ) := by
    refine inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hρ.ne', one_smul, Matrix.one_mul]
  set t : ℝ := δ / (2 + δ)
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have h1mt : 0 < 1 - t := sub_pos.2 ht1
  set u := x - c'
  set d := c_next - c'
  have hsplit : x - c_next = (1 - t) • ((1 - t)⁻¹ • u) + t • ((-t⁻¹) • d) := by
    rw [smul_smul, mul_inv_cancel₀ h1mt.ne', one_smul, smul_smul, mul_neg,
      mul_inv_cancel₀ ht0.ne', neg_one_smul, ← sub_eq_add_neg]
    simp only [u, d]; abel
  rw [hsplit]
  have hconv := posSemidef_quadForm_combo_le hA_next.inv.posSemidef
    ((1 - t)⁻¹ • u) ((-t⁻¹) • d) h1mt.le ht0.le (by ring)
  have hterm1 : (1 - t) * (((1 - t)⁻¹ • u) ⬝ᵥ (A_next⁻¹ *ᵥ ((1 - t)⁻¹ • u))) ≤
      (2 + δ) / (2 * (1 + δ)) := by
    have hq : u ⬝ᵥ (A_next⁻¹ *ᵥ u) ≤ (1 + δ)⁻¹ := by
      have h1 := dotProduct_mulVec_le_of_posSemidef_sub hinv_A' u
      rw [hsmul_inv_A', smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
      exact h1.trans (by
        calc (1 + δ)⁻¹ * (u ⬝ᵥ (A'⁻¹ *ᵥ u)) ≤ (1 + δ)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hx (by positivity)
          _ = (1 + δ)⁻¹ := mul_one _)
    have hrew : (1 - t) * (((1 - t)⁻¹ • u) ⬝ᵥ (A_next⁻¹ *ᵥ ((1 - t)⁻¹ • u))) =
        (1 - t)⁻¹ * (u ⬝ᵥ (A_next⁻¹ *ᵥ u)) := by
      simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      field_simp [h1mt.ne']
    rw [hrew]
    calc (1 - t)⁻¹ * (u ⬝ᵥ (A_next⁻¹ *ᵥ u))
        ≤ (1 - t)⁻¹ * (1 + δ)⁻¹ := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = (2 + δ) / (2 * (1 + δ)) := by
          dsimp only [t]
          field_simp [(by linarith : (2 : ℝ) + δ ≠ 0), (by linarith : 1 + δ ≠ 0)]
          ring
  have hterm2 : t * (((-t⁻¹) • d) ⬝ᵥ (A_next⁻¹ *ᵥ ((-t⁻¹) • d))) ≤
      δ / (4 * (1 + δ)) := by
    have hq : d ⬝ᵥ (A_next⁻¹ *ᵥ d) ≤ ρ⁻¹ * (d ⬝ᵥ d) := by
      have h1 := dotProduct_mulVec_le_of_posSemidef_sub hinv_ρ d
      simpa [hsmul_inv_ρ, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] using h1
    have hrew : t * (((-t⁻¹) • d) ⬝ᵥ (A_next⁻¹ *ᵥ ((-t⁻¹) • d))) =
        t⁻¹ * (d ⬝ᵥ (A_next⁻¹ *ᵥ d)) := by
      simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      field_simp [ht0.ne']
    rw [hrew]
    calc t⁻¹ * (d ⬝ᵥ (A_next⁻¹ *ᵥ d))
        ≤ t⁻¹ * (ρ⁻¹ * (d ⬝ᵥ d)) := mul_le_mul_of_nonneg_left hq (by positivity)
      _ ≤ t⁻¹ * (ρ⁻¹ * (δ ^ 2 / (4 * (1 + δ) * (2 + δ)) * ρ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hc_err (by positivity)) (by positivity)
      _ = δ / (4 * (1 + δ)) := by
          dsimp only [t]
          field_simp [hδ.ne', hρ.ne', (by linarith : (2 : ℝ) + δ ≠ 0), (by linarith : 1 + δ ≠ 0)]
  have hsum_le : (2 + δ) / (2 * (1 + δ)) + δ / (4 * (1 + δ)) ≤ 1 := by
    rw [show (2 + δ) / (2 * (1 + δ)) + δ / (4 * (1 + δ)) =
      (4 + 3 * δ) / (4 * (1 + δ)) by
      field_simp [(by linarith : (1 : ℝ) + δ ≠ 0)]; ring]
    rw [div_le_one (by positivity)]
    linarith
  linarith only [hconv, hterm1, hterm2, hsum_le]

end MatrixLowner

/-! ### Gershgorin Diagonal Bump, Entry-Trace Bounds, and Perturbed Central-Cut Step -/

section GershgorinAndTrace

variable {n : ℕ}

/-- **Gershgorin diagonal bump**: if `R` is a real symmetric `n × n` matrix with `|R i j| ≤ η`,
then both `(n * η) • 1 + R` and `(n * η) • 1 - R` are positive semidefinite. -/
theorem posSemidef_diag_bump_add {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsSymm)
    {η : ℝ} (hη : 0 ≤ η) (hbound : ∀ i j, |R i j| ≤ η) :
    (((n : ℝ) * η) • (1 : Matrix (Fin n) (Fin n) ℝ) + R).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  have hHerm : (((n : ℝ) * η) • (1 : Matrix (Fin n) (Fin n) ℝ) + R).IsHermitian := by
    ext i j
    simp [conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      eq_comm, hR.apply]
  refine ⟨hHerm, fun v ↦ ?_⟩
  simp only [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  have habs : |v ⬝ᵥ (R *ᵥ v)| ≤ (n : ℝ) * η * (v ⬝ᵥ v) := by
    have hcs_sum : (∑ i : Fin n, |v i|) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, |v i| ^ 2 := by
      have h0 : (0 : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, (|v i| - |v j|) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hexp : ∑ i : Fin n, ∑ j : Fin n, (|v i| - |v j|) ^ 2 =
          2 * ((n : ℝ) * ∑ i : Fin n, |v i| ^ 2 - (∑ i : Fin n, |v i|) ^ 2) := by
        have h1 : ∀ i j : Fin n, (|v i| - |v j|) ^ 2 =
            |v i| ^ 2 - 2 * (|v i| * |v j|) + |v j| ^ 2 := fun _ _ ↦ by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
          ← sq]
        ring
      linarith
    calc |v ⬝ᵥ (R *ᵥ v)|
        = |∑ i : Fin n, ∑ j : Fin n, v i * (R i j * v j)| := by
          simp only [dotProduct, mulVec, Finset.mul_sum]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |v i * (R i j * v j)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, η * (|v i| * |v j|) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul]
          calc |v i| * (|R i j| * |v j|) ≤ |v i| * (η * |v j|) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hbound i j) (abs_nonneg _))
                  (abs_nonneg _)
            _ = η * (|v i| * |v j|) := by ring
      _ = η * (∑ i : Fin n, |v i|) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ η * ((n : ℝ) * ∑ i : Fin n, |v i| ^ 2) := mul_le_mul_of_nonneg_left hcs_sum hη
      _ = (n : ℝ) * η * (v ⬝ᵥ v) := by
          simp_rw [sq_abs]
          simp only [dotProduct, sq]; ring
  linarith [(abs_le.1 habs).1]

/-- Symmetric companion to `posSemidef_diag_bump_add`: `(n * η) • 1 - R` is PSD. -/
theorem posSemidef_diag_bump_sub {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsSymm)
    {η : ℝ} (hη : 0 ≤ η) (hbound : ∀ i j, |R i j| ≤ η) :
    (((n : ℝ) * η) • (1 : Matrix (Fin n) (Fin n) ℝ) - R).PosSemidef := by
  rw [sub_eq_add_neg]
  exact posSemidef_diag_bump_add (by simp [Matrix.IsSymm, hR.eq]) hη (fun i j ↦ by
    simpa using hbound i j)

/-- Every diagonal entry of a `PosDef` matrix is positive and bounded by its trace. -/
theorem diag_le_trace_of_posDef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (i : Fin n) :
    0 < A i i ∧ A i i ≤ A.trace := by
  have hdiag_pos : ∀ k : Fin n, 0 < A k k := fun k ↦ by
    have he : (Pi.single k (1 : ℝ) : Fin n → ℝ) ≠ 0 := by
      intro h; have := congrFun h k; simp at this
    simpa [dotProduct, mulVec, Pi.single_apply] using hA.dotProduct_mulVec_pos he
  refine ⟨hdiag_pos i, ?_⟩
  rw [Matrix.trace]
  exact Finset.single_le_sum (fun k _ ↦ (hdiag_pos k).le) (Finset.mem_univ i)

/-- Every entry of a `PosDef` matrix has absolute value at most `A.trace`. -/
theorem abs_entry_le_trace_of_posDef {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (i j : Fin n) : |A i j| ≤ A.trace := by
  have hcs := hA.star_dotProduct_mulVec_mul_le (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
  have hsq : A i j ^ 2 ≤ A i i * A j j := by
    simpa [dotProduct, mulVec, Pi.single_apply, sq] using hcs
  have hi := diag_le_trace_of_posDef hA i
  have hj := diag_le_trace_of_posDef hA j
  have htr_nn : 0 ≤ A.trace := hi.1.le.trans hi.2
  have hsq_le : A i j ^ 2 ≤ A.trace ^ 2 :=
    hsq.trans (by nlinarith only [hi.1, hi.2, hj.1, hj.2])
  exact abs_le_of_sq_le_sq hsq_le htr_nn

/-- Each coordinate of `centralCutDir A a` is bounded in magnitude by `√(A.trace)`. -/
theorem abs_centralCutDir_le_sqrt_trace {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {a : Fin n → ℝ} (ha : a ≠ 0) (j : Fin n) :
    |centralCutDir A a j| ≤ √A.trace := by
  have hq : 0 < a ⬝ᵥ (A *ᵥ a) := by simpa using hA.dotProduct_mulVec_pos ha
  have hcs := hA.star_dotProduct_mulVec_mul_le (Pi.single j (1 : ℝ)) a
  have hAa : (A *ᵥ a) j ^ 2 ≤ A j j * (a ⬝ᵥ (A *ᵥ a)) := by
    simpa [dotProduct, mulVec, Pi.single_apply, sq] using hcs
  have hj := diag_le_trace_of_posDef hA j
  have htr_nn : 0 ≤ A.trace := hj.1.le.trans hj.2
  have hdir_sq : centralCutDir A a j ^ 2 ≤ A.trace := by
    simp only [centralCutDir, Pi.smul_apply, smul_eq_mul]
    rw [mul_pow, inv_pow, Real.sq_sqrt hq.le, inv_mul_le_iff₀ hq]
    calc (A *ᵥ a) j ^ 2 ≤ A j j * (a ⬝ᵥ (A *ᵥ a)) := hAa
      _ ≤ A.trace * (a ⬝ᵥ (A *ᵥ a)) := mul_le_mul_of_nonneg_right hj.2 hq.le
      _ = (a ⬝ᵥ (A *ᵥ a)) * A.trace := mul_comm _ _
  exact abs_le_of_sq_le_sq (by rwa [Real.sq_sqrt htr_nn]) (Real.sqrt_nonneg _)

/-- The trace of `centralCutShape A a` is at most `2 * A.trace`. -/
theorem trace_centralCutShape_le {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {a : Fin n → ℝ} (ha : a ≠ 0) :
    (centralCutShape A a).trace ≤ 2 * A.trace := by
  have hn_pos : 0 < n := by
    by_contra h0; push Not at h0
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero h0
    subst hn0; exact ha (Subsingleton.elim _ _)
  have htr_nn : 0 ≤ A.trace := (diag_le_trace_of_posDef hA ⟨0, hn_pos⟩).1.le.trans
    (diag_le_trace_of_posDef hA ⟨0, hn_pos⟩).2
  by_cases hn1 : n = 1
  · have h1 : Fintype.card (Fin n) = 1 := by simp [hn1]
    rw [centralCutShape_of_card_eq_one hA ha h1, Matrix.trace_smul, smul_eq_mul]
    linarith
  · have hn2 : 2 ≤ Fintype.card (Fin n) := by simp; omega
    rw [centralCutShape_of_two_le_card A a hn2, Matrix.trace_smul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    have hbb_nn : 0 ≤ (vecMulVec (centralCutDir A a) (centralCutDir A a)).trace := by
      rw [Matrix.trace]
      exact Finset.sum_nonneg fun i _ ↦ by simp [vecMulVec_apply, mul_self_nonneg]
    have hcoef_le : (Fintype.card (Fin n) : ℝ) ^ 2 / ((Fintype.card (Fin n) : ℝ) ^ 2 - 1) ≤ 2 := by
      have hn2R : (2 : ℝ) ≤ (Fintype.card (Fin n) : ℝ) := by exact_mod_cast hn2
      have hden : 0 < (Fintype.card (Fin n) : ℝ) ^ 2 - 1 := by nlinarith
      rw [div_le_iff₀ hden]; nlinarith
    have hcoef_nn : 0 ≤ (Fintype.card (Fin n) : ℝ) ^ 2 / ((Fintype.card (Fin n) : ℝ) ^ 2 - 1) := by
      have hn2R : (2 : ℝ) ≤ (Fintype.card (Fin n) : ℝ) := by exact_mod_cast hn2
      exact div_nonneg (sq_nonneg _) (by nlinarith)
    have hsub_le : A.trace - 2 / ((Fintype.card (Fin n) : ℝ) + 1) *
        (vecMulVec (centralCutDir A a) (centralCutDir A a)).trace ≤ A.trace := by
      have hpos : 0 ≤ 2 / ((Fintype.card (Fin n) : ℝ) + 1) *
          (vecMulVec (centralCutDir A a) (centralCutDir A a)).trace :=
        mul_nonneg (by positivity) hbb_nn
      linarith
    calc _ ≤ (Fintype.card (Fin n) : ℝ) ^ 2 / ((Fintype.card (Fin n) : ℝ) ^ 2 - 1) * A.trace :=
          mul_le_mul_of_nonneg_left hsub_le hcoef_nn
      _ ≤ 2 * A.trace := mul_le_mul_of_nonneg_right hcoef_le htr_nn

/-- Determinant shrinkage of the exact central cut:
`(centralCutShape A a).det < Real.exp (-1 / (n + 1)) * A.det`. -/
theorem det_centralCutShape_lt {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {a : Fin n → ℝ} (ha : a ≠ 0) :
    (centralCutShape A a).det < Real.exp (-1 / ((n : ℝ) + 1)) * A.det := by
  have hvol := volume_ellipsoid_centralCut_lt hA ha 0
  rw [volume_ellipsoid (hA.centralCutShape ha), volume_ellipsoid hA, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hvol
  have hsqrt : √(centralCutShape A a).det <
      Real.exp (-1 / (2 * ((n : ℝ) + 1))) * √A.det := by
    have hlt := (ENNReal.mul_lt_mul_iff_left volume_ellipsoid_one_zero_pos.ne'
      volume_ellipsoid_one_zero_lt_top.ne).1 hvol
    simpa [Fintype.card_fin] using
      (ENNReal.ofReal_lt_ofReal_iff (mul_pos (Real.exp_pos _) (Real.sqrt_pos.2 hA.det_pos))).1 hlt
  have hsq := pow_lt_pow_left₀ hsqrt (Real.sqrt_nonneg _) two_ne_zero
  rw [Real.sq_sqrt (hA.centralCutShape ha).det_pos.le, mul_pow, Real.sq_sqrt hA.det_pos.le,
    ← Real.exp_nat_mul] at hsq
  convert hsq using 2
  congr 1
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast; field_simp [hn1]

/-- **Master finite-precision central-cut step**:
Suppose `A.PosDef`, `B(z, r) ⊆ P ⊆ E(A, c)`, `a ≠ 0` separates `c` from `P`
(`∀ x ∈ P, a ⬝ᵥ x ≤ a ⬝ᵥ c`), and `A_next` (symmetric), `c_next` satisfy with
`δ = 1 / (4 n (n + 1))` and grid step `η > 0`:
1. Entrywise matrix rounding plus diagonal bump `4 n η`:
   `∀ i j, |A_next i j - ((1 + δ) • centralCutShape A a + (4 * n * η) • 1) i j| ≤ η`,
2. Coordinatewise center rounding: `∀ j, |c_next j - centralCutCenter A c a j| ≤ 2 * η`,
3. Precision bounds: `η ≤ δ * r ^ 2 / (5 * n)` and `η ≤ δ ^ 2 / (4 * (1 + δ) * (2 + δ))`.

Then:
- `A_next.PosDef` and `P ⊆ E(A_next, c_next)`,
- `A_next.det < Real.exp (-1 / (2 * (n + 1))) * A.det`,
- `A_next.trace ≤ 4 * A.trace + 1`,
- `∀ j, |c_next j - c j| ≤ √A.trace + 1`. -/
theorem perturbed_centralCut_step {A A_next : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hAnext_symm : A_next.IsSymm)
    {c c_next z : Fin n → ℝ} {a : Fin n → ℝ} (ha : a ≠ 0)
    {P : Set (Fin n → ℝ)} {r η : ℝ} (hr : 0 < r) (hη : 0 < η)
    (hball : {x | (x - z) ⬝ᵥ (x - z) ≤ r ^ 2} ⊆ P)
    (hP_sub : P ⊆ ellipsoid A c)
    (hsep : ∀ x ∈ P, a ⬝ᵥ x ≤ a ⬝ᵥ c)
    (hmat : ∀ i j,
      |A_next i j - ((1 + 1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) • centralCutShape A a +
        (4 * (n : ℝ) * η) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j| ≤ η)
    (hcen : ∀ j, |c_next j - centralCutCenter A c a j| ≤ 2 * η)
    (hη_r : 5 * (n : ℝ) * η ≤ 1 / (4 * (n : ℝ) * ((n : ℝ) + 1)) * r ^ 2)
    (hη_c : 4 * η ≤ (1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) ^ 2 /
      (4 * (1 + 1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) *
        (2 + 1 / (4 * (n : ℝ) * ((n : ℝ) + 1)))))
    (hη_tr : 5 * (n : ℝ) ^ 2 * η ≤ 1) :
    A_next.PosDef ∧ P ⊆ ellipsoid A_next c_next ∧
      A_next.det < Real.exp (-1 / (2 * ((n : ℝ) + 1))) * A.det ∧
      A_next.trace ≤ 4 * A.trace + 1 ∧
      ∀ j, |c_next j - c j| ≤ √A.trace + 1 := by
  have hn_pos : 0 < n := by
    by_contra h0; push Not at h0
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero h0
    subst hn0; exact ha (Subsingleton.elim _ _)
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  set δ : ℝ := 1 / (4 * (n : ℝ) * ((n : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 8 := by
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set A' := centralCutShape A a
  set c' := centralCutCenter A c a
  have hA' : A'.PosDef := hA.centralCutShape ha
  have hP_sub' : P ⊆ ellipsoid A' c' := fun x hx ↦
    ellipsoid_inter_halfspace_subset hA ha c ⟨hP_sub hx, hsep x hx⟩
  -- Matrix error `R = A_next - ((1 + δ) • A' + (4 n η) • 1)` is symmetric with `|R i j| ≤ η`.
  set R : Matrix (Fin n) (Fin n) ℝ :=
    A_next - ((1 + δ) • A' + (4 * (n : ℝ) * η) • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hR_symm : R.IsSymm := by
    rw [Matrix.IsSymm]
    simp only [R, transpose_sub, transpose_add, transpose_smul, transpose_one,
      hAnext_symm.eq, hA'.isHermitian.isSymm.eq]
  have hR_add := posSemidef_diag_bump_add hR_symm hη.le hmat
  have hR_sub := posSemidef_diag_bump_sub hR_symm hη.le hmat
  -- Lower Löwner bounds on `A_next`: `A_next ⪰ (1 + δ) • A' + (3 n η) • 1` (hence `⪰ (1 + δ) • A'`
  -- and `⪰ (3 n η) • 1`).
  have hAnext_decomp : A_next - (1 + δ) • A' =
      (3 * (n : ℝ) * η) • (1 : Matrix (Fin n) (Fin n) ℝ) +
      (((n : ℝ) * η) • (1 : Matrix (Fin n) (Fin n) ℝ) + R) := by
    ext i j
    simp only [R, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hge_A' : (A_next - (1 + δ) • A').PosSemidef := by
    rw [hAnext_decomp]
    exact (PosSemidef.one.smul (by positivity)).add hR_add
  have hge_ρ : (A_next - ((n : ℝ) * η) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    have hrew : A_next - ((n : ℝ) * η) • (1 : Matrix (Fin n) (Fin n) ℝ) =
        (1 + δ) • A' + (2 * (n : ℝ) * η) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (((n : ℝ) * η) • (1 : Matrix (Fin n) (Fin n) ℝ) + R) := by
      ext i j
      simp only [R, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hrew]
    exact ((hA'.posSemidef.smul (by positivity)).add
      (PosSemidef.one.smul (by positivity))).add hR_add
  have hc_err : (c_next - c') ⬝ᵥ (c_next - c') ≤
      δ ^ 2 / (4 * (1 + δ) * (2 + δ)) * ((n : ℝ) * η) := by
    have hdot : (c_next - c') ⬝ᵥ (c_next - c') ≤ (n : ℝ) * (4 * η ^ 2) := by
      calc (c_next - c') ⬝ᵥ (c_next - c')
          = ∑ j : Fin n, (c_next j - c' j) ^ 2 := by simp [dotProduct, sq]
        _ ≤ ∑ _j : Fin n, (2 * η) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcen j) 2
        _ = (n : ℝ) * (4 * η ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    calc (c_next - c') ⬝ᵥ (c_next - c')
        ≤ (n : ℝ) * (4 * η ^ 2) := hdot
      _ = (4 * η) * ((n : ℝ) * η) := by ring
      _ ≤ δ ^ 2 / (4 * (1 + δ) * (2 + δ)) * ((n : ℝ) * η) :=
          mul_le_mul_of_nonneg_right hη_c (by positivity)
  obtain ⟨hAnext_pd, hell_sub⟩ := ellipsoid_subset_of_posSemidef_and_center_err hA' hδ
    (by positivity) hge_A' hge_ρ hc_err
  -- Upper Löwner bound for determinant shrinkage: since `B(z, r) ⊆ E(A', c')`, we have
  -- `r² • 1 ⪯ A'`, so `A_next ⪯ (1 + δ) • A' + (5 n η) • 1 ⪯ (1 + 2 δ) • A'`.
  have hA'_ge_r2 : (A' - (r ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    posSemidef_sub_sq_smul_one_of_ball_subset hA' hr (hball.trans hP_sub')
  have hAnext_le : ((1 + 2 * δ) • A' - A_next).PosSemidef := by
    have h1 : ((1 + 2 * δ) • A' - A_next) =
        δ • (A' - (r ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) +
        (δ * r ^ 2 - 5 * (n : ℝ) * η) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (((n : ℝ) * η) • (1 : Matrix (Fin n) (Fin n) ℝ) - R) := by
      ext i j
      simp only [R, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [h1]
    exact ((hA'_ge_r2.smul hδ.le).add (PosSemidef.one.smul (by linarith))).add hR_sub
  have hdet_le : A_next.det ≤ (1 + 2 * δ) ^ n * A'.det := by
    have h := det_le_det_of_posSemidef_sub hAnext_pd (hA'.smul (by positivity)) hAnext_le
    simpa [Matrix.det_smul, Fintype.card_fin] using h
  have hexp_fac : (1 + 2 * δ) ^ n ≤ Real.exp (1 / (2 * ((n : ℝ) + 1))) := by
    have h1 : 1 + 2 * δ ≤ Real.exp (2 * δ) := by linarith [Real.add_one_le_exp (2 * δ)]
    calc (1 + 2 * δ) ^ n ≤ Real.exp (2 * δ) ^ n := pow_le_pow_left₀ (by positivity) h1 n
      _ = Real.exp ((n : ℝ) * (2 * δ)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (1 / (2 * ((n : ℝ) + 1))) := by
          congr 1; dsimp only [δ]
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hn0, hn1]; ring
  have hdet_lt : A_next.det < Real.exp (-1 / (2 * ((n : ℝ) + 1))) * A.det := by
    have hA'_lt := det_centralCutShape_lt hA ha
    calc A_next.det ≤ (1 + 2 * δ) ^ n * A'.det := hdet_le
      _ ≤ Real.exp (1 / (2 * ((n : ℝ) + 1))) * A'.det :=
          mul_le_mul_of_nonneg_right hexp_fac hA'.det_pos.le
      _ < Real.exp (1 / (2 * ((n : ℝ) + 1))) * (Real.exp (-1 / ((n : ℝ) + 1)) * A.det) :=
          mul_lt_mul_of_pos_left hA'_lt (Real.exp_pos _)
      _ = Real.exp (-1 / (2 * ((n : ℝ) + 1))) * A.det := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hn1]; ring
  -- Trace upper bound: `A_next i i ≤ (1 + δ) A' i i + 5 n η`, so `trace A_next ≤ 4 trace A + 1`.
  have htr_le : A_next.trace ≤ 4 * A.trace + 1 := by
    have htr_A' := trace_centralCutShape_le hA ha
    have htr_nn : 0 ≤ A.trace := (diag_le_trace_of_posDef hA ⟨0, hn_pos⟩).1.le.trans
      (diag_le_trace_of_posDef hA ⟨0, hn_pos⟩).2
    have hdiag_le : ∀ i : Fin n, A_next i i ≤ (1 + δ) * A' i i + 5 * (n : ℝ) * η := fun i ↦ by
      have hi := (abs_le.1 (hmat i i)).2
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one] at hi
      nlinarith
    calc A_next.trace = ∑ i : Fin n, A_next i i := rfl
      _ ≤ ∑ i : Fin n, ((1 + δ) * A' i i + 5 * (n : ℝ) * η) :=
          Finset.sum_le_sum fun i _ ↦ hdiag_le i
      _ = (1 + δ) * A'.trace + 5 * (n : ℝ) ^ 2 * η := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          simp only [Matrix.trace, Matrix.diag_apply]; ring
      _ ≤ 2 * (2 * A.trace) + 1 := by
          have hA'_tr_nn : 0 ≤ A'.trace := (diag_le_trace_of_posDef hA' ⟨0, hn_pos⟩).1.le.trans
            (diag_le_trace_of_posDef hA' ⟨0, hn_pos⟩).2
          nlinarith
      _ = 4 * A.trace + 1 := by ring
  -- Center shift bound: `|c_next j - c j| ≤ |c_next j - c' j| + |c' j - c j| ≤ 2 η + √(A.trace)`.
  have hcen_shift : ∀ j : Fin n, |c_next j - c j| ≤ √A.trace + 1 := fun j ↦ by
    have h1 := hcen j
    have h2 : |c' j - c j| ≤ √A.trace := by
      have hrew : c' j - c j = -(((n : ℝ) + 1)⁻¹ * centralCutDir A a j) := by
        simp [c', centralCutCenter, Fintype.card_fin]
      rw [hrew, abs_neg, abs_mul, abs_of_pos (by positivity)]
      calc ((n : ℝ) + 1)⁻¹ * |centralCutDir A a j|
          ≤ 1 * √A.trace := mul_le_mul (inv_le_one_of_one_le₀ (by linarith))
            (abs_centralCutDir_le_sqrt_trace hA ha j) (abs_nonneg _) (by norm_num)
        _ = √A.trace := one_mul _
    have htri : |c_next j - c j| ≤ |c_next j - c' j| + |c' j - c j| := by
      simpa [sub_add_sub_cancel] using abs_add_le (c_next j - c' j) (c' j - c j)
    have h2η : 2 * η ≤ 1 := by nlinarith
    linarith
  exact ⟨hAnext_pd, hP_sub'.trans hell_sub, hdet_lt, htr_le, hcen_shift⟩

end GershgorinAndTrace

end Papers.arxiv_2509_26248
