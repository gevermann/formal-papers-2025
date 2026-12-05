module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dakang Cen, Wenlong Zhang, Junbin Zhong, "A randomized progressive iterative regularization method
for data fitting problems", arXiv:2506.03526 (2025), https://arxiv.org/abs/2506.03526. Original
paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2506_03526.SurfaceExpectation

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Convergence in Expectation for Regularized RPIA Surface Fitting (Section 4.2)

This module completes the formalization of Theorem 4.2 of Cen, Zhang, and Zhong, *A randomized
progressive iterative regularization method for data fitting problems* (`arXiv:2506.03526`),
building on the Kronecker expectation formula in `SurfaceExpectation`:

1. **Convergence in expectation (`tendsto_expectation_regRpiaSurfaceIter`,
   `tendsto_expectation_regRpiaFittingSurface`,
   `tendsto_expectation_regRpiaFittingSurface_collocation`)**:
   under full column rank of `Ahat` and `Bhat`, the expected control-point matrix converges to the
   unique least-squares solution `PStar = (Ahatᵀ * Ahat)⁻¹ * (Ahatᵀ * Qhat * Bhat) *
   (Bhatᵀ * Bhat)⁻¹`, and for any blending bases and coordinate-wise data in `ℝ^d`, the expected
   fitting surface converges pointwise to `fittingSurface basis₁ basis₂ PStar x y`.
2. **Normal equations and unique minimizer (`isLeastSquares_surface_iff_normal`,
   `isUniqueMin_leastSquaresSurface`)**:
   equivalence between minimizing `‖Ahat * P * Bhatᵀ - Qhat‖ ^ 2` and solving the matrix normal
   equations `(Ahatᵀ * Ahat) * PStar * (Bhatᵀ * Bhat) = Ahatᵀ * Qhat * Bhat`.
3. **Intended-domain witness (`exists_nontrivial_surfaceConvergence_witness`)**.

## Main declarations

- `Papers.arxiv_2506_03526.tendsto_expectation_regRpiaSurfaceIter`
- `Papers.arxiv_2506_03526.tendsto_expectation_regRpiaFittingSurface`
- `Papers.arxiv_2506_03526.isLeastSquares_surface_iff_normal`
- `Papers.arxiv_2506_03526.isUniqueMin_leastSquaresSurface`
- `Papers.arxiv_2506_03526.tendsto_expectation_regRpiaFittingSurface_collocation`
- `Papers.arxiv_2506_03526.exists_nontrivial_surfaceConvergence_witness`

## Source correspondence

- `2025_data_fitting_01.tex`, Section 4.2 (lines 349–433).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_03526

open Filter MeasureTheory Topology
open scoped Kronecker Matrix Matrix.Norms.Frobenius

/-! ### 1. Surface convergence in expectation and normal-equation uniqueness -/

section SurfaceConvergence

/-- Control-point grid convergence in expectation: if both `Ahat` and `Bhat` have full column rank
(`Function.Injective Ahat.mulVec`, `Function.Injective Bhat.mulVec`) on nonempty control-point
index types `α₁`, `α₂`, then the expected control-point matrix produced by `regRpiaSurfaceIter`
converges as `k → ∞` to `PStar = (Ahatᵀ * Ahat)⁻¹ * (Ahatᵀ * Qhat * Bhat) * (Bhatᵀ * Bhat)⁻¹`. -/
theorem tendsto_expectation_regRpiaSurfaceIter {m₁ m₂ ι₁ ι₂ α₁ α₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype ι₁] [Fintype ι₂] [Fintype α₁] [Fintype α₂]
    [DecidableEq α₁] [DecidableEq α₂] [Nonempty α₁] [Nonempty α₂]
    [MeasurableSpace ι₁] [DiscreteMeasurableSpace ι₁]
    [MeasurableSpace ι₂] [DiscreteMeasurableSpace ι₂]
    (Ahat : Matrix m₁ α₁ ℝ) (Bhat : Matrix m₂ α₂ ℝ) (Qhat : Matrix m₁ m₂ ℝ)
    (PU : BlockPartition ι₁ α₁) (PV : BlockPartition ι₂ α₂)
    (hAhat : Function.Injective Ahat.mulVec) (hBhat : Function.Injective Bhat.mulVec)
    (P₀ : Matrix α₁ α₂ ℝ) :
    let hAhat_ne := ne_zero_of_injective_mulVec hAhat
    let hBhat_ne := ne_zero_of_injective_mulVec hBhat
    let PStar := (Ahatᵀ * Ahat)⁻¹ * (Ahatᵀ * Qhat * Bhat) * (Bhatᵀ * Bhat)⁻¹
    Tendsto
      (fun k : ℕ ↦ Matrix.of fun (a : α₁) (b : α₂) ↦
        ∫ ω, regRpiaSurfaceIter Ahat Bhat Qhat PU.block PV.block P₀ k ω a b
          ∂(rpiaSurfaceMeasure Ahat Bhat PU PV hAhat_ne hBhat_ne))
      atTop (nhds PStar) := by
  intro hAhat_ne hBhat_ne PStar
  let K : Matrix (α₂ × α₁) (α₂ × α₁) ℝ :=
    1 - (‖Bhat‖ ^ 2 * ‖Ahat‖ ^ 2)⁻¹ • ((Bhatᵀ * Bhat) ⊗ₖ (Ahatᵀ * Ahat))
  have hpow : Tendsto (fun k : ℕ ↦ K ^ k) atTop (nhds 0) :=
    tendsto_one_sub_inv_frobSq_smul_kronecker_pow Ahat Bhat hAhat hBhat
  refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
  have hform : ∀ k : ℕ,
      (Matrix.of fun (a' : α₁) (b' : α₂) ↦
        ∫ ω, regRpiaSurfaceIter Ahat Bhat Qhat PU.block PV.block P₀ k ω a' b'
          ∂(rpiaSurfaceMeasure Ahat Bhat PU PV hAhat_ne hBhat_ne)) a b =
      PStar a b + (K ^ k *ᵥ (P₀ - PStar).vec) (b, a) := by
    intro k
    have hvec := expectation_regRpiaSurfaceIter_vec_eq Ahat Bhat Qhat PU PV hAhat hBhat
      hAhat_ne hBhat_ne P₀ k
    exact congr_fun hvec (b, a)
  change Tendsto (fun k : ℕ ↦
    (Matrix.of fun (a' : α₁) (b' : α₂) ↦
      ∫ ω, regRpiaSurfaceIter Ahat Bhat Qhat PU.block PV.block P₀ k ω a' b'
        ∂(rpiaSurfaceMeasure Ahat Bhat PU PV hAhat_ne hBhat_ne)) a b) atTop (nhds (PStar a b))
  simp_rw [hform]
  have hmul : Tendsto (fun k : ℕ ↦ (K ^ k *ᵥ (P₀ - PStar).vec) (b, a)) atTop (nhds 0) := by
    simp only [Matrix.mulVec, dotProduct]
    have hsum : Tendsto
        (fun k : ℕ ↦ ∑ ji : α₂ × α₁, (K ^ k) (b, a) ji * (P₀ - PStar).vec ji)
        atTop (nhds (∑ _ji : α₂ × α₁, (0 : ℝ))) := by
      refine tendsto_sum_finset Finset.univ fun ji _ ↦ ?_
      have hba : Tendsto (fun k : ℕ ↦ (K ^ k) (b, a) ji) atTop (nhds 0) :=
        (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hpow) (b, a))) ji
      simpa using hba.mul tendsto_const_nhds
    simpa using hsum
  simpa using tendsto_const_nhds.add hmul

/-- Blending surface convergence in expectation: for any blending bases `{μ_i}`, `{ν_j}`,
vector-valued data in `Fin d → ℝ`, and evaluation point `(x, y)`, the expected fitting surface
generated by `regRpiaSurfaceIter` converges pointwise to the least-squares fitting surface. -/
theorem tendsto_expectation_regRpiaFittingSurface {m₁ m₂ ι₁ ι₂ α₁ α₂ : Type*} {d : ℕ}
    [Fintype m₁] [Fintype m₂] [Fintype ι₁] [Fintype ι₂] [Fintype α₁] [Fintype α₂]
    [DecidableEq α₁] [DecidableEq α₂] [Nonempty α₁] [Nonempty α₂]
    [MeasurableSpace ι₁] [DiscreteMeasurableSpace ι₁]
    [MeasurableSpace ι₂] [DiscreteMeasurableSpace ι₂]
    (basis₁ : α₁ → ℝ → ℝ) (basis₂ : α₂ → ℝ → ℝ)
    (Ahat : Matrix m₁ α₁ ℝ) (Bhat : Matrix m₂ α₂ ℝ) (Qhat : Fin d → Matrix m₁ m₂ ℝ)
    (PU : BlockPartition ι₁ α₁) (PV : BlockPartition ι₂ α₂)
    (hAhat : Function.Injective Ahat.mulVec) (hBhat : Function.Injective Bhat.mulVec)
    (P₀ : Fin d → Matrix α₁ α₂ ℝ) (x y : ℝ) :
    let hAhat_ne := ne_zero_of_injective_mulVec hAhat
    let hBhat_ne := ne_zero_of_injective_mulVec hBhat
    let PStar : α₁ → α₂ → Fin d → ℝ := fun a b c ↦
      ((Ahatᵀ * Ahat)⁻¹ * (Ahatᵀ * Qhat c * Bhat) * (Bhatᵀ * Bhat)⁻¹) a b
    Tendsto
      (fun k : ℕ ↦ fun c : Fin d ↦
        ∫ ω, fittingSurface basis₁ basis₂
          (fun a b c' ↦
            regRpiaSurfaceIter Ahat Bhat (Qhat c') PU.block PV.block (P₀ c') k ω a b) x y c
          ∂(rpiaSurfaceMeasure Ahat Bhat PU PV hAhat_ne hBhat_ne))
      atTop (nhds (fittingSurface basis₁ basis₂ PStar x y)) := by
  intro hAhat_ne hBhat_ne PStar
  refine tendsto_pi_nhds.mpr fun c ↦ ?_
  have hcoord : ∀ k : ℕ,
      (∫ ω, fittingSurface basis₁ basis₂
          (fun a b c' ↦
            regRpiaSurfaceIter Ahat Bhat (Qhat c') PU.block PV.block (P₀ c') k ω a b) x y c
          ∂(rpiaSurfaceMeasure Ahat Bhat PU PV hAhat_ne hBhat_ne)) =
        ∑ a : α₁, ∑ b : α₂, (basis₁ a x * basis₂ b y) *
          ∫ ω, regRpiaSurfaceIter Ahat Bhat (Qhat c) PU.block PV.block (P₀ c) k ω a b
            ∂(rpiaSurfaceMeasure Ahat Bhat PU PV hAhat_ne hBhat_ne) := by
    intro k
    simp_rw [fittingSurface_apply]
    rw [integral_finsetSum _ fun a _ ↦ ?_]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finsetSum _ fun b _ ↦ ?_]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hpull := integral_const_mul (basis₁ a x * basis₂ b y)
          (fun ω ↦ regRpiaSurfaceIter Ahat Bhat (Qhat c) PU.block PV.block (P₀ c) k ω a b)
          (μ := rpiaSurfaceMeasure Ahat Bhat PU PV hAhat_ne hBhat_ne)
        simpa [mul_assoc] using hpull
      · have hint := integrable_regRpiaSurfaceIter_entry Ahat Bhat (Qhat c) PU PV hAhat_ne
          hBhat_ne (P₀ c) k a b
        simpa [mul_assoc] using hint.const_mul (basis₁ a x * basis₂ b y)
    · refine integrable_finsetSum _ fun b _ ↦ ?_
      have hint := integrable_regRpiaSurfaceIter_entry Ahat Bhat (Qhat c) PU PV hAhat_ne
        hBhat_ne (P₀ c) k a b
      simpa [mul_assoc] using hint.const_mul (basis₁ a x * basis₂ b y)
  simp_rw [hcoord]
  have hlim := tendsto_expectation_regRpiaSurfaceIter Ahat Bhat (Qhat c) PU PV hAhat hBhat (P₀ c)
  have htarget : fittingSurface basis₁ basis₂ PStar x y c =
      ∑ a : α₁, ∑ b : α₂, (basis₁ a x * basis₂ b y) * PStar a b c := by
    rw [fittingSurface_apply]
  rw [htarget]
  refine tendsto_sum_finset Finset.univ fun a _ ↦ ?_
  refine tendsto_sum_finset Finset.univ fun b _ ↦ ?_
  have hab : Tendsto (fun k : ℕ ↦
      ∫ ω, regRpiaSurfaceIter Ahat Bhat (Qhat c) PU.block PV.block (P₀ c) k ω a b
        ∂(rpiaSurfaceMeasure Ahat Bhat PU PV hAhat_ne hBhat_ne))
      atTop (nhds (PStar a b c)) :=
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hlim) a)) b
  exact tendsto_const_nhds.mul hab

/-- Normal equations characterization of tensor surface least-squares solutions: `PStar` minimizes
`‖Ahat * P * Bhatᵀ - Qhat‖ ^ 2` if and only if
`(Ahatᵀ * Ahat) * PStar * (Bhatᵀ * Bhat) = Ahatᵀ * Qhat * Bhat`. -/
theorem isLeastSquares_surface_iff_normal {m₁ m₂ α₁ α₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype α₁] [Fintype α₂]
    (Ahat : Matrix m₁ α₁ ℝ) (Bhat : Matrix m₂ α₂ ℝ) (Qhat : Matrix m₁ m₂ ℝ)
    (PStar : Matrix α₁ α₂ ℝ) :
    (∀ P : Matrix α₁ α₂ ℝ, ‖Ahat * PStar * Bhatᵀ - Qhat‖ ^ 2 ≤ ‖Ahat * P * Bhatᵀ - Qhat‖ ^ 2) ↔
      (Ahatᵀ * Ahat) * PStar * (Bhatᵀ * Bhat) = Ahatᵀ * Qhat * Bhat := by
  classical
  let M : Matrix (m₂ × m₁) (α₂ × α₁) ℝ := Bhat ⊗ₖ Ahat
  have hnorm : ∀ X : Matrix α₁ α₂ ℝ,
      ‖Ahat * X * Bhatᵀ - Qhat‖ ^ 2 = ∑ r : m₂ × m₁, ((M *ᵥ X.vec - Qhat.vec) r) ^ 2 := by
    intro X
    rw [frobenius_norm_sq_eq_sum, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [M, Matrix.kronecker_mulVec_vec, Pi.sub_apply, Matrix.sub_apply]
    rfl
  have hvec_iff :
      (∀ P : Matrix α₁ α₂ ℝ, ‖Ahat * PStar * Bhatᵀ - Qhat‖ ^ 2 ≤ ‖Ahat * P * Bhatᵀ - Qhat‖ ^ 2) ↔
        (∀ v : α₂ × α₁ → ℝ,
          ∑ r : m₂ × m₁, ((M *ᵥ PStar.vec - Qhat.vec) r) ^ 2 ≤
            ∑ r : m₂ × m₁, ((M *ᵥ v - Qhat.vec) r) ^ 2) := by
    constructor
    · intro h v
      let P : Matrix α₁ α₂ ℝ := (Matrix.vecLinearEquiv ℝ α₁ α₂).symm v
      have hv : P.vec = v := by
        rw [← Matrix.coe_vecLinearEquiv (R := ℝ) (m := α₁) (n := α₂)]
        exact (Matrix.vecLinearEquiv ℝ α₁ α₂).apply_symm_apply v
      rw [← hv, ← hnorm PStar, ← hnorm P]
      exact h P
    · intro h P
      rw [hnorm PStar, hnorm P]
      exact h P.vec
  rw [hvec_iff, isLeastSquares_curve_iff_normal M Qhat.vec PStar.vec]
  have hMTM : Mᵀ * M = (Bhatᵀ * Bhat) ⊗ₖ (Ahatᵀ * Ahat) := by
    simp [M, Matrix.transpose_kronecker, ← Matrix.mul_kronecker_mul]
  have hBT : (Bhatᵀ * Bhat)ᵀ = Bhatᵀ * Bhat := by simp [Matrix.transpose_mul]
  rw [hMTM, Matrix.kronecker_mulVec_vec, Matrix.transpose_kronecker, Matrix.kronecker_mulVec_vec,
    Matrix.transpose_transpose, hBT, Matrix.vec_inj]

/-- Under full column rank (`Function.Injective Ahat.mulVec` and `Function.Injective Bhat.mulVec`),
`PStar = (Ahatᵀ * Ahat)⁻¹ * (Ahatᵀ * Qhat * Bhat) * (Bhatᵀ * Bhat)⁻¹` is the unique global
minimizer of `‖Ahat * P * Bhatᵀ - Qhat‖ ^ 2`. -/
theorem isUniqueMin_leastSquaresSurface {m₁ m₂ α₁ α₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype α₁] [Fintype α₂] [DecidableEq α₁] [DecidableEq α₂]
    (Ahat : Matrix m₁ α₁ ℝ) (Bhat : Matrix m₂ α₂ ℝ)
    (hAhat : Function.Injective Ahat.mulVec) (hBhat : Function.Injective Bhat.mulVec)
    (Qhat : Matrix m₁ m₂ ℝ) (P : Matrix α₁ α₂ ℝ) :
    let PStar := (Ahatᵀ * Ahat)⁻¹ * (Ahatᵀ * Qhat * Bhat) * (Bhatᵀ * Bhat)⁻¹
    (‖Ahat * P * Bhatᵀ - Qhat‖ ^ 2 ≤ ‖Ahat * PStar * Bhatᵀ - Qhat‖ ^ 2) ↔ P = PStar := by
  classical
  intro PStar
  have hPDA : (Ahatᵀ * Ahat).PosDef := posDef_transpose_mul_self_of_injective Ahat hAhat
  have hPDB : (Bhatᵀ * Bhat).PosDef := posDef_transpose_mul_self_of_injective Bhat hBhat
  have hdetA : IsUnit (Ahatᵀ * Ahat).det := (Matrix.isUnit_iff_isUnit_det _).mp hPDA.isUnit
  have hdetB : IsUnit (Bhatᵀ * Bhat).det := (Matrix.isUnit_iff_isUnit_det _).mp hPDB.isUnit
  have hPStar_norm : (Ahatᵀ * Ahat) * PStar * (Bhatᵀ * Bhat) = Ahatᵀ * Qhat * Bhat := by
    dsimp only [PStar]
    calc (Ahatᵀ * Ahat) * ((Ahatᵀ * Ahat)⁻¹ * (Ahatᵀ * Qhat * Bhat) * (Bhatᵀ * Bhat)⁻¹) *
          (Bhatᵀ * Bhat)
        = ((Ahatᵀ * Ahat) * (Ahatᵀ * Ahat)⁻¹) * (Ahatᵀ * Qhat * Bhat) *
            ((Bhatᵀ * Bhat)⁻¹ * (Bhatᵀ * Bhat)) := by simp only [Matrix.mul_assoc]
      _ = Ahatᵀ * Qhat * Bhat := by
          rw [Matrix.mul_nonsing_inv _ hdetA, Matrix.nonsing_inv_mul _ hdetB, Matrix.one_mul,
            Matrix.mul_one]
  have hPStar_min : ∀ Y : Matrix α₁ α₂ ℝ,
      ‖Ahat * PStar * Bhatᵀ - Qhat‖ ^ 2 ≤ ‖Ahat * Y * Bhatᵀ - Qhat‖ ^ 2 :=
    (isLeastSquares_surface_iff_normal Ahat Bhat Qhat PStar).mpr hPStar_norm
  refine ⟨fun hle ↦ ?_, fun hEq ↦ hEq ▸ le_rfl⟩
  have hP_min : ∀ Y : Matrix α₁ α₂ ℝ,
      ‖Ahat * P * Bhatᵀ - Qhat‖ ^ 2 ≤ ‖Ahat * Y * Bhatᵀ - Qhat‖ ^ 2 :=
    fun Y ↦ hle.trans (hPStar_min Y)
  have hP_norm : (Ahatᵀ * Ahat) * P * (Bhatᵀ * Bhat) = Ahatᵀ * Qhat * Bhat :=
    (isLeastSquares_surface_iff_normal Ahat Bhat Qhat P).mp hP_min
  have heq_norm : (Ahatᵀ * Ahat) * P * (Bhatᵀ * Bhat) =
      (Ahatᵀ * Ahat) * PStar * (Bhatᵀ * Bhat) := hP_norm.trans hPStar_norm.symm
  have hcancel : ∀ X : Matrix α₁ α₂ ℝ,
      (Ahatᵀ * Ahat)⁻¹ * ((Ahatᵀ * Ahat) * X * (Bhatᵀ * Bhat)) * (Bhatᵀ * Bhat)⁻¹ = X := by
    intro X
    calc (Ahatᵀ * Ahat)⁻¹ * ((Ahatᵀ * Ahat) * X * (Bhatᵀ * Bhat)) * (Bhatᵀ * Bhat)⁻¹
        = ((Ahatᵀ * Ahat)⁻¹ * (Ahatᵀ * Ahat)) * X * ((Bhatᵀ * Bhat) * (Bhatᵀ * Bhat)⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = X := by
            rw [Matrix.nonsing_inv_mul _ hdetA, Matrix.mul_nonsing_inv _ hdetB, Matrix.one_mul,
              Matrix.mul_one]
  calc P = (Ahatᵀ * Ahat)⁻¹ * ((Ahatᵀ * Ahat) * P * (Bhatᵀ * Bhat)) * (Bhatᵀ * Bhat)⁻¹ :=
        (hcancel P).symm
    _ = (Ahatᵀ * Ahat)⁻¹ * ((Ahatᵀ * Ahat) * PStar * (Bhatᵀ * Bhat)) * (Bhatᵀ * Bhat)⁻¹ := by
        rw [heq_norm]
    _ = PStar := hcancel PStar

/-- Collocation-matrix specialization for regularized surface fitting: for blending bases `μ`, `ν`,
collocation grids `x`, `y`, regularizers `Lu`, `Lv`, and damping `0 ≤ lam`, if
`Ahat = augSurfaceLeft (collocationMatrix μ x) lam Lu` and
`Bhat = augSurfaceRight (collocationMatrix ν y) lam Lv` have full column rank, then the expected
fitting surface generated by `regRpiaSurfaceIter` converges pointwise to
`fittingSurface μ ν PStar u v`, where `PStar` is the unique Tikhonov surface solution. -/
theorem tendsto_expectation_regRpiaFittingSurface_collocation
    {κ₁ κ₂ k₁ k₂ ι₁ ι₂ α₁ α₂ : Type*} {d : ℕ}
    [Fintype κ₁] [Fintype κ₂] [Fintype k₁] [Fintype k₂] [Fintype ι₁] [Fintype ι₂]
    [Fintype α₁] [Fintype α₂] [DecidableEq α₁] [DecidableEq α₂] [Nonempty α₁] [Nonempty α₂]
    [MeasurableSpace ι₁] [DiscreteMeasurableSpace ι₁]
    [MeasurableSpace ι₂] [DiscreteMeasurableSpace ι₂]
    (μ : α₁ → ℝ → ℝ) (ν : α₂ → ℝ → ℝ) (x : κ₁ → ℝ) (y : κ₂ → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (Lu : Matrix k₁ α₁ ℝ) (Lv : Matrix k₂ α₂ ℝ) (Q : Fin d → Matrix κ₁ κ₂ ℝ)
    (PU : BlockPartition ι₁ α₁) (PV : BlockPartition ι₂ α₂)
    (hAhat : Function.Injective (augSurfaceLeft (collocationMatrix μ x) lam Lu).mulVec)
    (hBhat : Function.Injective (augSurfaceRight (collocationMatrix ν y) lam Lv).mulVec)
    (P₀ : Fin d → Matrix α₁ α₂ ℝ) (u v : ℝ) :
    let A := collocationMatrix μ x
    let B := collocationMatrix ν y
    let Ahat := augSurfaceLeft A lam Lu
    let Bhat := augSurfaceRight B lam Lv
    let Qhat : Fin d → Matrix (κ₁ ⊕ k₁) (κ₂ ⊕ k₂) ℝ :=
      fun c ↦ augSurfaceTarget (k₁ := k₁) (k₂ := k₂) (Q c)
    let PStar : α₁ → α₂ → Fin d → ℝ := fun a b c ↦
      ((Aᵀ * A + lam • (Luᵀ * Lu))⁻¹ * (Aᵀ * Q c * B) * (Bᵀ * B + lam • (Lvᵀ * Lv))⁻¹) a b
    Tendsto
      (fun step : ℕ ↦ fun c : Fin d ↦
        ∫ ω, fittingSurface μ ν
          (fun a b c' ↦
            regRpiaSurfaceIter Ahat Bhat (Qhat c') PU.block PV.block (P₀ c') step ω a b) u v c
          ∂(rpiaSurfaceMeasure Ahat Bhat PU PV
              (ne_zero_of_injective_mulVec hAhat) (ne_zero_of_injective_mulVec hBhat)))
      atTop (nhds (fittingSurface μ ν PStar u v)) := by
  intro A B Ahat Bhat Qhat PStar
  have hGA : Ahatᵀ * Ahat = Aᵀ * A + lam • (Luᵀ * Lu) := by
    dsimp only [Ahat]
    rw [augSurfaceLeft_def]
    exact transpose_augCurveMatrix_mul_self A hlam Lu
  have hGB : Bhatᵀ * Bhat = Bᵀ * B + lam • (Lvᵀ * Lv) := by
    dsimp only [Bhat]
    rw [augSurfaceRight_def]
    exact transpose_augCurveMatrix_mul_self B hlam Lv
  have hAQB : ∀ c : Fin d, Ahatᵀ * Qhat c * Bhat = Aᵀ * Q c * B :=
    fun c ↦ transpose_augSurfaceLeft_mul_target_mul_augSurfaceRight A B lam Lu Lv (Q c)
  have hPEq : PStar = fun a b c ↦
      ((Ahatᵀ * Ahat)⁻¹ * (Ahatᵀ * Qhat c * Bhat) * (Bhatᵀ * Bhat)⁻¹) a b := by
    ext a b c
    simp [PStar, hGA, hGB, hAQB c]
  rw [hPEq]
  exact tendsto_expectation_regRpiaFittingSurface μ ν Ahat Bhat Qhat PU PV hAhat hBhat P₀ u v

end SurfaceConvergence

/-! ### 2. Intended-domain nontrivial witness -/

section Witness

/-- Concrete intended-domain witness for surface convergence in expectation (`3 × 3` data grid,
`2 × 2` control-point grid, Dirichlet difference regularizers `Lu = Lv = dirichletDiff2 2 1`,
damping `lam = 1`, and nontrivial two-block partitions `PU`, `PV`). -/
theorem exists_nontrivial_surfaceConvergence_witness :
    ∃ (A B : Matrix (Fin 3) (Fin 2) ℝ) (Lu Lv : Matrix (Fin 2) (Fin 2) ℝ)
      (PU PV : BlockPartition (Fin 2) (Fin 2)) (Q : Matrix (Fin 3) (Fin 3) ℝ)
      (P₀ : Matrix (Fin 2) (Fin 2) ℝ),
      let Ahat := augSurfaceLeft A 1 Lu
      let Bhat := augSurfaceRight B 1 Lv
      let Qhat := augSurfaceTarget (k₁ := Fin 2) (k₂ := Fin 2) Q
      ∃ (hAhat : Function.Injective Ahat.mulVec) (hBhat : Function.Injective Bhat.mulVec),
        Tendsto
          (fun k : ℕ ↦ Matrix.of fun (a : Fin 2) (b : Fin 2) ↦
            ∫ ω, regRpiaSurfaceIter Ahat Bhat Qhat PU.block PV.block P₀ k ω a b
              ∂(rpiaSurfaceMeasure Ahat Bhat PU PV
                  (ne_zero_of_injective_mulVec hAhat) (ne_zero_of_injective_mulVec hBhat)))
          atTop
          (nhds ((Ahatᵀ * Ahat)⁻¹ * (Ahatᵀ * Qhat * Bhat) * (Bhatᵀ * Bhat)⁻¹)) := by
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![1, 1]]
  let B : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![1, 2]]
  let Lu : Matrix (Fin 2) (Fin 2) ℝ := dirichletDiff2 2 1
  let Lv : Matrix (Fin 2) (Fin 2) ℝ := dirichletDiff2 2 1
  let P2 : BlockPartition (Fin 2) (Fin 2) :=
    { block := fun i ↦ if i = 0 then {0} else {1}
      pairwiseDisjoint := by
        intro i _ j _ hij
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · simp [Function.onFun]
        · simp [Function.onFun]
        · exact (hij rfl).elim
      cover := fun a ↦ by
        fin_cases a
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩ }
  let Q : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1, 2, 3], ![4, 5, 6], ![7, 8, 9]]
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := 0
  have hinjA : Function.Injective (augSurfaceLeft A 1 Lu).mulVec := by
    intro x y hxy
    have h0 := congr_fun hxy (Sum.inl 0)
    have h1 := congr_fun hxy (Sum.inl 1)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, augSurfaceLeft_inl, A,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero,
      zero_add] at h0 h1
    ext k
    fin_cases k
    · exact h0
    · exact h1
  have hinjB : Function.Injective (augSurfaceRight B 1 Lv).mulVec := by
    intro x y hxy
    have h0 := congr_fun hxy (Sum.inl 0)
    have h1 := congr_fun hxy (Sum.inl 1)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, augSurfaceRight_inl, B,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero,
      zero_add] at h0 h1
    ext k
    fin_cases k
    · exact h0
    · exact h1
  exact ⟨A, B, Lu, Lv, P2, P2, Q, P₀, hinjA, hinjB,
    tendsto_expectation_regRpiaSurfaceIter (augSurfaceLeft A 1 Lu) (augSurfaceRight B 1 Lv)
      (augSurfaceTarget (k₁ := Fin 2) (k₂ := Fin 2) Q) P2 P2 hinjA hinjB P₀⟩

end Witness

end Papers.arxiv_2506_03526
