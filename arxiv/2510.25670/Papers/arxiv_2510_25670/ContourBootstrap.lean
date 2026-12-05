module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phuc Tran, Nisheeth K. Vishnoi, Van H. Vu,
   "Spectral Perturbation Bounds for Low-Rank Approximation with Applications to Privacy",
   arXiv:2510.25670 (v1), https://arxiv.org/abs/2510.25670. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2510_25670.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Winding.Number.Basic
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Rectangular Cauchy–Dunford Functional Calculus and Contour Bootstrapping

This module formalizes the contour-integral perturbation framework and the contour bootstrapping
method for `arXiv:2510.25670v1`:

1. **Scalar rectangular Cauchy integral formula (`scalar_rect_cauchy_eq_zero`,
   `scalar_rect_cauchy_eq_apply`)**: vanishing of the rectangular boundary integral of
   `f(z) (z - λ)⁻¹` when `λ ∉ [a, b]`, and evaluation to `f(λ)` when `λ ∈ (a, b)`.
2. **Hermitian matrix resolvent expansion and operator-norm bounds
   (`isUnit_sub_toComplexMatrix`, `matResolvent_toComplexMatrix_eq_sum`,
   `l2_opNorm_subspace_resolvent_le`, `l2_opNorm_matResolvent_toComplexMatrix_le`,
   `outerMatrix_mul_mul_outerMatrix`, `l2_opNorm_crossBlock_resolvent_le`,
   `l2_opNorm_symmCrossBlock_resolvent_le`)**: spectral expansion of `(zI - A)⁻¹` and Euclidean
   spectral-norm bounds for full, subspace-restricted, and off-diagonal cross-block resolvents.
3. **Cauchy–Dunford rectangular representation and arc-length bound
   (`rectLineIntegral_resolvent_eq_sum`, `contourRepres_sub`,
   `l2_opNorm_contourRepres_le_contourF`, `l2_opNorm_spectralFunc_sub_le_contourF`)**: rectangular
   contour representation of truncated spectral functionals `f_p(A)` and perturbation differences.
4. **Resolvent identity, Dyson–Neumann series, and contour bootstrapping
   (`matResolvent_add_sub_matResolvent`, `contourFs_succ_le_pow_mul_contourF1`,
   `contourF_le_tsum_contourFs`, `contourF_le_contourF1_add_mul`, `contour_bootstrapping_lemma`,
   `contourF1_le_mul_contourF1_one`)**: recursive resolvent expansion and the `F(f) ≤ 2 F₁(f)`
   bootstrapping bound for arbitrary entire functions under `4 ‖E‖ ≤ δ`.
5. **End-to-end rectangular spectral perturbation and reflection symmetry
   (`filter_eigval_add_mem_Ioo_eq`, `l2_opNorm_spectralSubsum_f_sub_le_two_mul_contourF1`,
   `l2_opNorm_spectralSubsum_sub_le_two_mul_contourF1_id`, `contourF1_comp_neg`,
   `contourF1_id_neg`)**: eigenvalue isolation, end-to-end `2 F₁` perturbation bounds, and
   `z ↦ -z` contour reflection symmetry.

All results are proved under standard Lean axioms.
-/

public section

open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2510_25670

section ScalarRectCauchy

private lemma dslope_decomp {f : ℂ → ℂ} {c ζ : ℂ} (hζ : ζ ≠ c) :
    f ζ * (ζ - c)⁻¹ = dslope f c ζ + f c * (ζ - c)⁻¹ := by
  have hne : ζ - c ≠ 0 := sub_ne_zero.mpr hζ
  have hsub : (ζ - c) * dslope f c ζ = f ζ - f c := by
    simpa [smul_eq_mul] using sub_smul_dslope f c ζ
  calc f ζ * (ζ - c)⁻¹
      = (f ζ - f c + f c) * (ζ - c)⁻¹ := by ring
    _ = ((ζ - c) * dslope f c ζ + f c) * (ζ - c)⁻¹ := by rw [hsub]
    _ = dslope f c ζ * ((ζ - c) * (ζ - c)⁻¹) + f c * (ζ - c)⁻¹ := by ring
    _ = dslope f c ζ + f c * (ζ - c)⁻¹ := by rw [mul_inv_cancel₀ hne, mul_one]

/-- When `lam ∉ Set.Icc a b` (`a < b`), the rectangular Cauchy integral of `f(z) (z - lam)⁻¹`
around `[a, b] × [-T, T]` vanishes for any entire function `f`. -/
theorem scalar_rect_cauchy_eq_zero {f : ℂ → ℂ} {a b T lam : ℝ} (hab : a < b)
    (hf : Differentiable ℂ f) (hlam : lam ∉ Set.Icc a b) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ((∫ x : ℝ in a..b,
          f ((x : ℂ) - (T : ℂ) * Complex.I) *
            (((x : ℂ) - (T : ℂ) * Complex.I) - (lam : ℂ))⁻¹) -
        (∫ x : ℝ in a..b,
          f ((x : ℂ) + (T : ℂ) * Complex.I) *
            (((x : ℂ) + (T : ℂ) * Complex.I) - (lam : ℂ))⁻¹) +
        Complex.I *
          (∫ y : ℝ in (-T)..T,
            f ((b : ℂ) + (y : ℂ) * Complex.I) *
              (((b : ℂ) + (y : ℂ) * Complex.I) - (lam : ℂ))⁻¹) -
        Complex.I *
          (∫ y : ℝ in (-T)..T,
            f ((a : ℂ) + (y : ℂ) * Complex.I) *
              (((a : ℂ) + (y : ℂ) * Complex.I) - (lam : ℂ))⁻¹)) = 0 := by
  let z₀ : ℂ := (a : ℂ) - (T : ℂ) * Complex.I
  let w₀ : ℂ := (b : ℂ) + (T : ℂ) * Complex.I
  let g : ℂ → ℂ := fun ζ ↦ f ζ * (ζ - (lam : ℂ))⁻¹
  have hg : DifferentiableOn ℂ g (Set.uIcc z₀.re w₀.re ×ℂ Set.uIcc z₀.im w₀.im) := by
    intro ζ hζ
    have hre : ζ.re ∈ Set.Icc a b := by
      simpa [z₀, w₀, Set.uIcc_of_le hab.le] using hζ.1
    have hne : ζ - (lam : ℂ) ≠ 0 := by
      refine sub_ne_zero.mpr fun heq ↦ hlam ?_
      have hre_eq : ζ.re = lam := by simpa using congrArg Complex.re heq
      rwa [← hre_eq]
    exact ((hf ζ).mul ((differentiableAt_id.sub (differentiableAt_const _)).inv hne))
      |>.differentiableWithinAt
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z₀ w₀ hg
  have hrect' :
      (∫ x : ℝ in a..b, g ((x : ℂ) - (T : ℂ) * Complex.I)) -
        (∫ x : ℝ in a..b, g ((x : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in (-T)..T, g ((b : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (-T)..T, g ((a : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    simpa [z₀, w₀, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using hrect
  rw [hrect', mul_zero]

/-- **Scalar rectangular Cauchy integral formula.** When `lam ∈ Set.Ioo a b` and `0 < T`, the
normalized rectangular boundary integral of `f(z) (z - lam)⁻¹` around `[a, b] × [-T, T]` evaluates
to `f(lam)` for any entire function `f`. -/
theorem scalar_rect_cauchy_eq_apply {f : ℂ → ℂ} {a b T lam : ℝ} (hT : 0 < T)
    (hf : Differentiable ℂ f) (hlam : lam ∈ Set.Ioo a b) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ((∫ x : ℝ in a..b,
          f ((x : ℂ) - (T : ℂ) * Complex.I) *
            (((x : ℂ) - (T : ℂ) * Complex.I) - (lam : ℂ))⁻¹) -
        (∫ x : ℝ in a..b,
          f ((x : ℂ) + (T : ℂ) * Complex.I) *
            (((x : ℂ) + (T : ℂ) * Complex.I) - (lam : ℂ))⁻¹) +
        Complex.I *
          (∫ y : ℝ in (-T)..T,
            f ((b : ℂ) + (y : ℂ) * Complex.I) *
              (((b : ℂ) + (y : ℂ) * Complex.I) - (lam : ℂ))⁻¹) -
        Complex.I *
          (∫ y : ℝ in (-T)..T,
            f ((a : ℂ) + (y : ℂ) * Complex.I) *
              (((a : ℂ) + (y : ℂ) * Complex.I) - (lam : ℂ))⁻¹)) = f (lam : ℂ) := by
  have hab : a < b := hlam.1.trans hlam.2
  let z₀ : ℂ := (a : ℂ) - (T : ℂ) * Complex.I
  let w₀ : ℂ := (b : ℂ) + (T : ℂ) * Complex.I
  let γ : ℝ → ℂ := Complex.rectBoundary z₀ w₀
  have hmem_int : (lam : ℂ) ∈ Set.Ioo z₀.re w₀.re ×ℂ Set.Ioo z₀.im w₀.im :=
    ⟨by simpa [z₀, w₀] using hlam, by simp [z₀, w₀, hT]⟩
  have hnot_fr : (lam : ℂ) ∉ frontier (Complex.Rectangle z₀ w₀) := by
    have hint := hmem_int
    rw [← Complex.interior_rectangle (by simp [z₀, w₀, hab.le])
      (by simp [z₀, w₀]; linarith)] at hint
    exact Set.disjoint_left.mp disjoint_interior_frontier hint
  let g₁ : ℂ → ℂ := fun ζ ↦ f ζ * (ζ - (lam : ℂ))⁻¹
  let g₂ : ℂ → ℂ := dslope f (lam : ℂ)
  have hg₂_diff : DifferentiableOn ℂ g₂ Set.univ :=
    (Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn
  have hg₂_cont : ContinuousOn g₂ (frontier (Complex.Rectangle z₀ w₀)) :=
    hg₂_diff.continuousOn.mono (Set.subset_univ _)
  have hg₁_cont : ContinuousOn g₁ (frontier (Complex.Rectangle z₀ w₀)) :=
    hf.continuous.continuousOn.mul ((continuousOn_id.sub continuousOn_const).inv₀
      fun ζ hζ ↦ sub_ne_zero.mpr (ne_of_mem_of_not_mem hζ hnot_fr))
  have hpw := Complex.isPiecewiseC1On_rectBoundary z₀ w₀
  have havoid : ∀ t ∈ Set.uIcc (0 : ℝ) 4, γ t ≠ (lam : ℂ) :=
    fun t _ ↦ ne_of_mem_of_not_mem (Complex.rectBoundary_mem_frontier t) hnot_fr
  have hint_g₂ : IntervalIntegrable (fun t ↦ deriv γ t * g₂ (γ t)) MeasureTheory.volume 0 4 :=
    hpw.intervalIntegrable_deriv.mul_continuousOn
      (hg₂_diff.continuousOn.comp hpw.continuousOn (Set.mapsTo_univ _ _))
  have hint_inv :
      IntervalIntegrable (fun t ↦ (γ t - (lam : ℂ))⁻¹ * deriv γ t) MeasureTheory.volume 0 4 :=
    TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hpw.continuousOn havoid
      hpw.intervalIntegrable_deriv
  have hg₂_zero : ∫ t in (0 : ℝ)..4, deriv γ t * g₂ (γ t) = 0 := by
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g₂ z₀ w₀
      (hg₂_diff.mono (Set.subset_univ _))
    simpa [γ, smul_eq_mul] using (Complex.integral_rectBoundary hg₂_cont).trans h0
  have hwind :
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ t in (0 : ℝ)..4, (γ t - (lam : ℂ))⁻¹ * deriv γ t = 1 := by
    rw [← TauCeti.Contour.windingNumber_eq_integral_of_avoidance hpw.continuousOn havoid hint_inv]
    exact TauCeti.Contour.windingNumber_rectBoundary_eq_one hmem_int
  have hrect_g₁ :
      (∫ x : ℝ in a..b, g₁ ((x : ℂ) - (T : ℂ) * Complex.I)) -
        (∫ x : ℝ in a..b, g₁ ((x : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in (-T)..T, g₁ ((b : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (-T)..T, g₁ ((a : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ t in (0 : ℝ)..4, deriv γ t * g₁ (γ t) := by
    simpa [γ, z₀, w₀, smul_eq_mul, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using
      (Complex.integral_rectBoundary hg₁_cont).symm
  have hsplit :
      ∫ t in (0 : ℝ)..4, deriv γ t * g₁ (γ t) =
        (∫ t in (0 : ℝ)..4, deriv γ t * g₂ (γ t)) +
          f (lam : ℂ) * ∫ t in (0 : ℝ)..4, (γ t - (lam : ℂ))⁻¹ * deriv γ t := by
    have hcongr : Set.EqOn (fun t ↦ deriv γ t * g₁ (γ t))
        (fun t ↦ deriv γ t * g₂ (γ t) + f (lam : ℂ) * ((γ t - (lam : ℂ))⁻¹ * deriv γ t))
        (Set.uIcc 0 4) := fun t ht ↦ by
      simp only [g₁, g₂, dslope_decomp (havoid t ht)]
      ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_add hint_g₂ (hint_inv.const_mul _),
      intervalIntegral.integral_const_mul]
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * _ = f (lam : ℂ)
  rw [hrect_g₁, hsplit, hg₂_zero, zero_add, ← mul_assoc, mul_comm _ (f (lam : ℂ)), mul_assoc,
    hwind, mul_one]

end ScalarRectCauchy

section ResolventSpectral

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

private lemma mul_resolvent_sum_eq_one {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    {u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))} (hu : IsOrderedEigenbasis hA u)
    {z : ℂ} (hz : ∀ i : Fin n, z ≠ (eigval hA i : ℂ)) :
    (z • (1 : Matrix (Fin n) (Fin n) ℂ) - toComplexMatrix A) *
      (∑ j : Fin n, (z - (eigval hA j : ℂ))⁻¹ • toComplexMatrix (outerMatrix (u j) (u j))) =
      1 := by
  let w := toComplexBasis u
  have hA_eq : toComplexMatrix A = ∑ i : Fin n, (eigval hA i : ℂ) • outerMatrix (w i) (w i) := by
    have hdec := spectral_decomp_of_isOrderedEigenbasis (isOrderedEigenbasis_toComplexMatrix hA hu)
    simpa [w, eigval_toComplexMatrix hA] using hdec
  have h1_eq : (1 : Matrix (Fin n) (Fin n) ℂ) = ∑ i : Fin n, outerMatrix (w i) (w i) :=
    one_eq_sum_outerMatrix w
  have hsub :
      z • (1 : Matrix (Fin n) (Fin n) ℂ) - toComplexMatrix A =
        ∑ i : Fin n, (z - (eigval hA i : ℂ)) • outerMatrix (w i) (w i) := by
    rw [h1_eq, hA_eq, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm
  have hrhs :
      (∑ j : Fin n, (z - (eigval hA j : ℂ))⁻¹ • toComplexMatrix (outerMatrix (u j) (u j))) =
        ∑ j : Fin n, (z - (eigval hA j : ℂ))⁻¹ • outerMatrix (w j) (w j) := by
    simp [w]
  rw [hsub, hrhs, Finset.sum_mul]
  trans ∑ i : Fin n, outerMatrix (w i) (w i)
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    have hterm : ∀ j : Fin n,
        ((z - (eigval hA i : ℂ)) • outerMatrix (w i) (w i)) *
          ((z - (eigval hA j : ℂ))⁻¹ • outerMatrix (w j) (w j)) =
        if i = j then outerMatrix (w i) (w i) else 0 := fun j ↦ by
      rw [Matrix.smul_mul, Matrix.mul_smul, outerMatrix_mul_outerMatrix,
        orthonormal_iff_ite.mp w.orthonormal i j]
      split_ifs with hij
      · subst hij
        rw [one_smul, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr (hz i)), one_smul]
      · simp
    simp_rw [hterm]
    simp
  · exact h1_eq.symm

/-- When `z` avoids every eigenvalue of a Hermitian matrix `A`, `z • 1 - toComplexMatrix A` is
invertible. -/
theorem isUnit_sub_toComplexMatrix {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    {z : ℂ} (hz : ∀ i : Fin n, z ≠ (eigval hA i : ℂ)) :
    IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - toComplexMatrix A) := by
  have hmul := mul_resolvent_sum_eq_one hA (isOrderedEigenbasis_orderedEigenbasis hA) hz
  refine (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_exists_inv.mpr
    ⟨(∑ j : Fin n, (z - (eigval hA j : ℂ))⁻¹ •
      toComplexMatrix (outerMatrix (orderedEigenbasis hA j) (orderedEigenbasis hA j))).det, ?_⟩)
  rw [← Matrix.det_mul, hmul, Matrix.det_one]

/-- **Spectral expansion of the Hermitian matrix resolvent.** -/
theorem matResolvent_toComplexMatrix_eq_sum {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) {u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))}
    (hu : IsOrderedEigenbasis hA u) {z : ℂ} (hz : ∀ i : Fin n, z ≠ (eigval hA i : ℂ)) :
    matResolvent (toComplexMatrix A) z =
      ∑ i : Fin n, (z - (eigval hA i : ℂ))⁻¹ • toComplexMatrix (outerMatrix (u i) (u i)) := by
  rw [matResolvent_def]
  exact Matrix.inv_eq_right_inv (mul_resolvent_sum_eq_one hA hu hz)

private lemma l2_opNorm_sum_smul_outerMatrix_le
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) (P : Finset (Fin n))
    (c : Fin n → ℂ) {M : ℝ} (hM : 0 ≤ M) (hc : ∀ i ∈ P, ‖c i‖ ≤ M) :
    ‖∑ i ∈ P, c i • toComplexMatrix (outerMatrix (u i) (u i))‖ ≤ M := by
  classical
  let w := toComplexBasis u
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦ ?_
  rw [Matrix.toEuclideanCLM_apply]
  have hx_eq :
      (∑ i ∈ P, c i • toComplexMatrix (outerMatrix (u i) (u i))).toEuclideanLin x =
        ∑ i ∈ P, (c i * ⟪w i, x⟫_ℂ) • w i := by
    simp only [toComplexMatrix_outerMatrix, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, toEuclideanLin_outerMatrix, smul_smul, w, toComplexBasis_apply]
  rw [hx_eq]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg x))).mp ?_
  have hpyth : ‖∑ i ∈ P, (c i * ⟪w i, x⟫_ℂ) • w i‖ ^ 2 =
      ∑ i ∈ P, ‖c i * ⟪w i, x⟫_ℂ‖ ^ 2 := by
    rw [← w.sum_sq_norm_inner_right (∑ i ∈ P, (c i * ⟪w i, x⟫_ℂ) • w i)]
    have hinner : ∀ k : Fin n,
        ⟪w k, ∑ i ∈ P, (c i * ⟪w i, x⟫_ℂ) • w i⟫_ℂ =
          if k ∈ P then c k * ⟪w k, x⟫_ℂ else 0 := fun k ↦ by
      rw [inner_sum]
      have hk : ∀ i : Fin n, ⟪w k, (c i * ⟪w i, x⟫_ℂ) • w i⟫_ℂ =
          if k = i then c i * ⟪w i, x⟫_ℂ else 0 := fun i ↦ by
        rw [inner_smul_right, orthonormal_iff_ite.mp w.orthonormal k i]
        split_ifs <;> simp
      simp_rw [hk]
      simp
    have hnorm : ∀ k : Fin n,
        ‖(if k ∈ P then c k * ⟪w k, x⟫_ℂ else 0 : ℂ)‖ ^ 2 =
          if k ∈ P then ‖c k * ⟪w k, x⟫_ℂ‖ ^ 2 else 0 := fun k ↦ by
      split_ifs <;> simp
    simp_rw [hinner, hnorm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hpyth, mul_pow]
  calc ∑ i ∈ P, ‖c i * ⟪w i, x⟫_ℂ‖ ^ 2
      = ∑ i ∈ P, ‖c i‖ ^ 2 * ‖⟪w i, x⟫_ℂ‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, mul_pow]
    _ ≤ ∑ i ∈ P, M ^ 2 * ‖⟪w i, x⟫_ℂ‖ ^ 2 :=
          Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (hc i hi) 2) (sq_nonneg _)
    _ ≤ ∑ i : Fin n, M ^ 2 * ‖⟪w i, x⟫_ℂ‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun i ↦ mul_nonneg (sq_nonneg M) (sq_nonneg _)
    _ = M ^ 2 * ∑ i : Fin n, ‖⟪w i, x⟫_ℂ‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = M ^ 2 * ‖x‖ ^ 2 := by rw [w.sum_sq_norm_inner_right x]

/-- **Subspace-restricted resolvent norm bound.** Over any index subset `P` at spectral distance
at least `d > 0` from `z`, the partial resolvent sum has spectral norm at most `d⁻¹`. -/
theorem l2_opNorm_subspace_resolvent_le {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) (P : Finset (Fin n))
    {z : ℂ} {d : ℝ} (hd : 0 < d) (hdist : ∀ i ∈ P, d ≤ ‖z - (eigval hA i : ℂ)‖) :
    ‖∑ i ∈ P, (z - (eigval hA i : ℂ))⁻¹ • toComplexMatrix (outerMatrix (u i) (u i))‖ ≤ d⁻¹ := by
  refine l2_opNorm_sum_smul_outerMatrix_le u P (fun i ↦ (z - (eigval hA i : ℂ))⁻¹)
    (inv_nonneg.mpr hd.le) fun i hi ↦ ?_
  rw [norm_inv]
  exact inv_anti₀ hd (hdist i hi)

/-- **Hermitian matrix resolvent norm bound.** When `z` has distance at least `δ > 0` from all
eigenvalues of `A`, `‖matResolvent (toComplexMatrix A) z‖ ≤ δ⁻¹`. -/
theorem l2_opNorm_matResolvent_toComplexMatrix_le {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ i : Fin n, δ ≤ ‖z - (eigval hA i : ℂ)‖) :
    ‖matResolvent (toComplexMatrix A) z‖ ≤ δ⁻¹ := by
  have hz : ∀ i : Fin n, z ≠ (eigval hA i : ℂ) := fun i heq ↦ by
    have h0 := hdist i
    rw [heq, sub_self, norm_zero] at h0
    linarith
  rw [matResolvent_toComplexMatrix_eq_sum hA (isOrderedEigenbasis_orderedEigenbasis hA) hz]
  exact l2_opNorm_subspace_resolvent_le hA (orderedEigenbasis hA) Finset.univ hδ
    fun i _ ↦ hdist i

/-- Rank-one sandwich identity `(u uᴴ) E (v vᴴ) = ⟪u, E v⟫ • (u vᴴ)`. -/
theorem outerMatrix_mul_mul_outerMatrix (E : Matrix (Fin n) (Fin n) 𝕜)
    (u v : EuclideanSpace 𝕜 (Fin n)) :
    outerMatrix u u * E * outerMatrix v v = ⟪u, E.toEuclideanLin v⟫_𝕜 • outerMatrix u v := by
  refine Matrix.toEuclideanLin.injective ?_
  ext x : 1
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    map_smul, LinearMap.smul_apply]
  change (outerMatrix u u).toEuclideanLin (E.toEuclideanLin ((outerMatrix v v).toEuclideanLin x)) =
    ⟪u, E.toEuclideanLin v⟫_𝕜 • (outerMatrix u v).toEuclideanLin x
  rw [toEuclideanLin_outerMatrix v v x, LinearMap.map_smul,
    toEuclideanLin_outerMatrix u u _, toEuclideanLin_outerMatrix u v x,
    inner_smul_right, smul_smul, mul_comm]

/-- **Cross-block resolvent norm bound.** For any index subsets `P, Q` at distances `≥ d₁, d₂ > 0`
from `z`, the `(P, Q)` off-diagonal resolvent block has spectral norm `≤ ‖z‖ * ‖E‖ / (d₁ * d₂)`. -/
theorem l2_opNorm_crossBlock_resolvent_le {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (E : Matrix (Fin n) (Fin n) 𝕜)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) (P Q : Finset (Fin n))
    {z : ℂ} {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hP : ∀ i ∈ P, d₁ ≤ ‖z - (eigval hA i : ℂ)‖)
    (hQ : ∀ j ∈ Q, d₂ ≤ ‖z - (eigval hA j : ℂ)‖) :
    ‖∑ i ∈ P, ∑ j ∈ Q,
        (z / ((z - (eigval hA i : ℂ)) * (z - (eigval hA j : ℂ)))) •
          toComplexMatrix (outerMatrix (u i) (u i) * E * outerMatrix (u j) (u j))‖ ≤
      ‖z‖ * ‖E‖ / (d₁ * d₂) := by
  let R₁ := ∑ i ∈ P, (z - (eigval hA i : ℂ))⁻¹ • toComplexMatrix (outerMatrix (u i) (u i))
  let R₂ := ∑ j ∈ Q, (z - (eigval hA j : ℂ))⁻¹ • toComplexMatrix (outerMatrix (u j) (u j))
  have hfac :
      (∑ i ∈ P, ∑ j ∈ Q,
          (z / ((z - (eigval hA i : ℂ)) * (z - (eigval hA j : ℂ)))) •
            toComplexMatrix (outerMatrix (u i) (u i) * E * outerMatrix (u j) (u j))) =
        z • (R₁ * toComplexMatrix E * R₂) := by
    dsimp only [R₁, R₂]
    rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.smul_sum]
    simp_rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [toComplexMatrix_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      div_eq_mul_inv, mul_inv]
    congr 1
    ring
  rw [hfac, norm_smul]
  have h1 := l2_opNorm_subspace_resolvent_le hA u P hd₁ hP
  have h2 := l2_opNorm_subspace_resolvent_le hA u Q hd₂ hQ
  calc ‖z‖ * ‖R₁ * toComplexMatrix E * R₂‖
      ≤ ‖z‖ * (‖R₁‖ * ‖toComplexMatrix E‖ * ‖R₂‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
        exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg R₂))
    _ = ‖z‖ * (‖R₁‖ * ‖E‖ * ‖R₂‖) := by rw [l2_opNorm_toComplexMatrix]
    _ ≤ ‖z‖ * (d₁⁻¹ * ‖E‖ * d₂⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
        exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg E)) h2
          (norm_nonneg R₂) (mul_nonneg (inv_nonneg.mpr hd₁.le) (norm_nonneg E))
    _ = ‖z‖ * ‖E‖ / (d₁ * d₂) := by rw [div_eq_mul_inv, mul_inv]; ring

/-- **Symmetric cross-block resolvent norm bound** over `(P ×ˢ Q) ∪ (Q ×ˢ P)` for disjoint `P, Q`.
-/
theorem l2_opNorm_symmCrossBlock_resolvent_le {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (E : Matrix (Fin n) (Fin n) 𝕜)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) {P Q : Finset (Fin n)}
    (hdisj : Disjoint P Q) {z : ℂ} {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hP : ∀ i ∈ P, d₁ ≤ ‖z - (eigval hA i : ℂ)‖)
    (hQ : ∀ j ∈ Q, d₂ ≤ ‖z - (eigval hA j : ℂ)‖) :
    ‖∑ p ∈ P ×ˢ Q ∪ Q ×ˢ P,
        (z / ((z - (eigval hA p.1 : ℂ)) * (z - (eigval hA p.2 : ℂ)))) •
          toComplexMatrix
            (outerMatrix (u p.1) (u p.1) * E * outerMatrix (u p.2) (u p.2))‖ ≤
      2 * ‖z‖ * ‖E‖ / (d₁ * d₂) := by
  classical
  have hd_prod : Disjoint (P ×ˢ Q) (Q ×ˢ P) := Finset.disjoint_product.mpr (Or.inl hdisj)
  rw [Finset.sum_union hd_prod, Finset.sum_product, Finset.sum_product]
  have hPQ := l2_opNorm_crossBlock_resolvent_le hA E u P Q hd₁ hd₂ hP hQ
  have hQP := l2_opNorm_crossBlock_resolvent_le hA E u Q P hd₂ hd₁ hQ hP
  calc ‖(∑ i ∈ P, ∑ j ∈ Q, _) + ∑ i ∈ Q, ∑ j ∈ P, _‖
      ≤ ‖∑ i ∈ P, ∑ j ∈ Q, _‖ + ‖∑ i ∈ Q, ∑ j ∈ P, _‖ := norm_add_le _ _
    _ ≤ ‖z‖ * ‖E‖ / (d₁ * d₂) + ‖z‖ * ‖E‖ / (d₂ * d₁) := add_le_add hPQ hQP
    _ = 2 * ‖z‖ * ‖E‖ / (d₁ * d₂) := by ring

end ResolventSpectral

section CauchyDunfordRect

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

private lemma continuousOn_sum {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} {S : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_sum {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hrest : ∀ j ∈ s, IntervalIntegrable (f j) MeasureTheory.volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_sum s hrest), ih hrest]

private lemma intervalIntegral_smul_const_mat (h : ℝ → ℂ) (P : Matrix (Fin n) (Fin n) ℂ)
    (a b : ℝ) : (∫ t : ℝ in a..b, h t • P) = (∫ t : ℝ in a..b, h t) • P := by
  rcases le_total a b with hab | hba
  · rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      integral_smul_const]
  · rw [intervalIntegral.integral_symm b a,
      intervalIntegral.integral_symm b a (f := h),
      intervalIntegral.integral_of_le hba, intervalIntegral.integral_of_le hba,
      integral_smul_const, neg_smul]

private lemma avoid_rectFrontierSet_of_ne_endpoints {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) {a b T : ℝ} (hT : 0 < T)
    (havoid : ∀ i : Fin n, eigval hA i ≠ a ∧ eigval hA i ≠ b) :
    ∀ z ∈ rectFrontierSet a b T, ∀ i : Fin n, z ≠ (eigval hA i : ℂ) := by
  intro z hz i heq
  rw [rectFrontierSet_def] at hz
  rcases hz with ((⟨t, _, rfl⟩ | ⟨x, _, rfl⟩) | ⟨t, _, rfl⟩) | ⟨x, _, rfl⟩
  · have hre := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at hre
    exact (havoid i).1 hre.symm
  · have him := congrArg Complex.im heq
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at him
    linarith
  · have hre := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at hre
    exact (havoid i).2 hre.symm
  · have him := congrArg Complex.im heq
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_sub] at him
    linarith

private lemma continuousOn_matResolvent_toComplexMatrix {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) {S : Set ℂ} (havoid : ∀ z ∈ S, ∀ i : Fin n, z ≠ (eigval hA i : ℂ)) :
    ContinuousOn (matResolvent (toComplexMatrix A)) S := by
  let u := orderedEigenbasis hA
  have heq : Set.EqOn (matResolvent (toComplexMatrix A))
      (fun z ↦ ∑ i : Fin n,
        (z - (eigval hA i : ℂ))⁻¹ • toComplexMatrix (outerMatrix (u i) (u i))) S :=
    fun z hz ↦ matResolvent_toComplexMatrix_eq_sum hA (isOrderedEigenbasis_orderedEigenbasis hA)
      (havoid z hz)
  refine ContinuousOn.congr ?_ heq
  refine continuousOn_sum Finset.univ fun i _ ↦ ?_
  exact ((continuousOn_id.sub continuousOn_const).inv₀
    fun z hz ↦ sub_ne_zero.mpr (havoid z hz i)).smul continuousOn_const

/-- **Cauchy–Dunford rectangular representation.** For a Hermitian matrix `A` whose eigenvalues
avoid `{a, b}` (`a < b`, `0 < T`) and an entire function `f`, the normalized rectangular contour
integral of `f(z) (zI - A)⁻¹` equals the spectral functional sum over `eigval hA i ∈ (a, b)`. -/
theorem rectLineIntegral_resolvent_eq_sum {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    {u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))} (hu : IsOrderedEigenbasis hA u)
    {a b T : ℝ} (hab : a < b) (hT : 0 < T) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (havoid : ∀ i : Fin n, eigval hA i ≠ a ∧ eigval hA i ≠ b) :
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) •
      rectLineIntegral (fun z ↦ f z • matResolvent (toComplexMatrix A) z) a b T =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ eigval hA i ∈ Set.Ioo a b),
        f (eigval hA i) • toComplexMatrix (outerMatrix (u i) (u i)) := by
  have hav_fr := avoid_rectFrontierSet_of_ne_endpoints hA hT havoid
  let P : Fin n → Matrix (Fin n) (Fin n) ℂ :=
    fun i ↦ toComplexMatrix (outerMatrix (u i) (u i))
  let g : Fin n → ℂ → ℂ := fun i z ↦ f z * (z - (eigval hA i : ℂ))⁻¹
  have hg_cont : ∀ i : Fin n, ContinuousOn (g i) (rectFrontierSet a b T) := fun i ↦
    hf.continuous.continuousOn.mul ((continuousOn_id.sub continuousOn_const).inv₀
      fun z hz ↦ sub_ne_zero.mpr (hav_fr z hz i))
  have hseg_eq : ∀ {c d : ℝ} {γs : ℝ → ℂ}, Continuous γs →
      (∀ t ∈ Set.uIcc c d, γs t ∈ rectFrontierSet a b T) →
      (∫ t : ℝ in c..d, f (γs t) • matResolvent (toComplexMatrix A) (γs t)) =
        ∑ i : Fin n, (∫ t : ℝ in c..d, g i (γs t)) • P i := by
    intro c d γs hγc hγm
    have hcongr : Set.EqOn
        (fun t ↦ f (γs t) • matResolvent (toComplexMatrix A) (γs t))
        (fun t ↦ ∑ i : Fin n, g i (γs t) • P i) (Set.uIcc c d) := fun t ht ↦ by
      dsimp only
      rw [matResolvent_toComplexMatrix_eq_sum hA hu (hav_fr (γs t) (hγm t ht)), Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [g, P, smul_smul]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral_sum (f := fun i t ↦ g i (γs t) • P i) Finset.univ fun i _ ↦
        (((hg_cont i).comp hγc.continuousOn hγm).smul
          (continuousOn_const (c := P i))).intervalIntegrable]
    exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral_smul_const_mat _ _ _ _
  have hT_le : -T ≤ T := by linarith
  have hb_eq := hseg_eq (by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) - (T : ℂ) * Complex.I)
    fun x hx ↦ mem_rectFrontierSet_bottom (by rwa [Set.uIcc_of_le hab.le] at hx)
  have ht_eq := hseg_eq (by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) + (T : ℂ) * Complex.I)
    fun x hx ↦ mem_rectFrontierSet_top (by rwa [Set.uIcc_of_le hab.le] at hx)
  have hr_eq := hseg_eq (by fun_prop : Continuous fun y : ℝ ↦ (b : ℂ) + (y : ℂ) * Complex.I)
    fun y hy ↦ mem_rectFrontierSet_right (by rwa [Set.uIcc_of_le hT_le] at hy)
  have hl_eq := hseg_eq (by fun_prop : Continuous fun y : ℝ ↦ (a : ℂ) + (y : ℂ) * Complex.I)
    fun y hy ↦ mem_rectFrontierSet_left (by rwa [Set.uIcc_of_le hT_le] at hy)
  rw [rectLineIntegral_def, hb_eq, ht_eq, hr_eq, hl_eq]
  simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, smul_smul,
    ← sub_smul, ← add_smul, mul_sub, mul_add]
  have hterm : ∀ i : Fin n,
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((∫ x : ℝ in a..b, g i ((x : ℂ) - (T : ℂ) * Complex.I)) -
          (∫ x : ℝ in a..b, g i ((x : ℂ) + (T : ℂ) * Complex.I)) +
          Complex.I * (∫ y : ℝ in (-T)..T, g i ((b : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y : ℝ in (-T)..T, g i ((a : ℂ) + (y : ℂ) * Complex.I)))) • P i =
      if eigval hA i ∈ Set.Ioo a b then f (eigval hA i) • P i else 0 := fun i ↦ by
    split_ifs with hmem
    · rw [scalar_rect_cauchy_eq_apply hT hf hmem]
    · have hnotIcc : eigval hA i ∉ Set.Icc a b := fun hIcc ↦
        hmem ⟨lt_of_le_of_ne hIcc.1 (havoid i).1.symm, lt_of_le_of_ne hIcc.2 (havoid i).2⟩
      rw [scalar_rect_cauchy_eq_zero hab hf hnotIcc, zero_smul]
  have hfactor : ∀ i : Fin n,
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (∫ x : ℝ in a..b, g i ((x : ℂ) - (T : ℂ) * Complex.I)) -
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (∫ x : ℝ in a..b, g i ((x : ℂ) + (T : ℂ) * Complex.I)) +
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (Complex.I * ∫ y : ℝ in (-T)..T, g i ((b : ℂ) + (y : ℂ) * Complex.I)) -
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (Complex.I * ∫ y : ℝ in (-T)..T, g i ((a : ℂ) + (y : ℂ) * Complex.I))) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((∫ x : ℝ in a..b, g i ((x : ℂ) - (T : ℂ) * Complex.I)) -
          (∫ x : ℝ in a..b, g i ((x : ℂ) + (T : ℂ) * Complex.I)) +
          Complex.I * (∫ y : ℝ in (-T)..T, g i ((b : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y : ℝ in (-T)..T, g i ((a : ℂ) + (y : ℂ) * Complex.I))) :=
    fun _ ↦ by ring
  simp_rw [hfactor, hterm]
  rw [← Finset.sum_filter]

/-- **Rectangular contour subtraction identity** for two Hermitian matrices `A, B` avoiding
`{a, b}`. -/
theorem contourRepres_sub {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {u v : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))}
    (hu : IsOrderedEigenbasis hA u) (hv : IsOrderedEigenbasis hB v)
    {a b T : ℝ} (hab : a < b) (hT : 0 < T) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (havoidA : ∀ i : Fin n, eigval hA i ≠ a ∧ eigval hA i ≠ b)
    (havoidB : ∀ i : Fin n, eigval hB i ≠ a ∧ eigval hB i ≠ b) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ eigval hB i ∈ Set.Ioo a b),
        f (eigval hB i) • toComplexMatrix (outerMatrix (v i) (v i))) -
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ eigval hA i ∈ Set.Ioo a b),
        f (eigval hA i) • toComplexMatrix (outerMatrix (u i) (u i))) =
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) •
        rectLineIntegral
          (fun z ↦ f z • (matResolvent (toComplexMatrix B) z -
            matResolvent (toComplexMatrix A) z)) a b T := by
  have hcA : ContinuousOn (fun z ↦ f z • matResolvent (toComplexMatrix A) z)
      (rectFrontierSet a b T) :=
    hf.continuous.continuousOn.smul
      (continuousOn_matResolvent_toComplexMatrix hA
        (avoid_rectFrontierSet_of_ne_endpoints hA hT havoidA))
  have hcB : ContinuousOn (fun z ↦ f z • matResolvent (toComplexMatrix B) z)
      (rectFrontierSet a b T) :=
    hf.continuous.continuousOn.smul
      (continuousOn_matResolvent_toComplexMatrix hB
        (avoid_rectFrontierSet_of_ne_endpoints hB hT havoidB))
  have hsub_seg : ∀ {c d : ℝ} {γs : ℝ → ℂ}, Continuous γs →
      (∀ t ∈ Set.uIcc c d, γs t ∈ rectFrontierSet a b T) →
      (∫ t : ℝ in c..d,
          f (γs t) • (matResolvent (toComplexMatrix B) (γs t) -
            matResolvent (toComplexMatrix A) (γs t))) =
        (∫ t : ℝ in c..d, f (γs t) • matResolvent (toComplexMatrix B) (γs t)) -
          (∫ t : ℝ in c..d, f (γs t) • matResolvent (toComplexMatrix A) (γs t)) := by
    intro c d γs hγc hγm
    simp_rw [smul_sub]
    exact intervalIntegral.integral_sub
      ((hcB.comp hγc.continuousOn hγm).intervalIntegrable)
      ((hcA.comp hγc.continuousOn hγm).intervalIntegrable)
  have hT_le : -T ≤ T := by linarith
  rw [← rectLineIntegral_resolvent_eq_sum hB hv hab hT hf havoidB,
    ← rectLineIntegral_resolvent_eq_sum hA hu hab hT hf havoidA,
    rectLineIntegral_def, rectLineIntegral_def, rectLineIntegral_def]
  rw [hsub_seg (by fun_prop)
      (fun x hx ↦ mem_rectFrontierSet_bottom (by rwa [Set.uIcc_of_le hab.le] at hx)),
    hsub_seg (by fun_prop)
      (fun x hx ↦ mem_rectFrontierSet_top (by rwa [Set.uIcc_of_le hab.le] at hx)),
    hsub_seg (by fun_prop)
      (fun y hy ↦ mem_rectFrontierSet_right (by rwa [Set.uIcc_of_le hT_le] at hy)),
    hsub_seg (by fun_prop)
      (fun y hy ↦ mem_rectFrontierSet_left (by rwa [Set.uIcc_of_le hT_le] at hy))]
  simp only [smul_sub, smul_add]
  abel

private lemma l2_opNorm_rectLineIntegral_le_rectArcIntegral
    (g : ℂ → Matrix (Fin n) (Fin n) ℂ) {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T) :
    ‖((2 * (Real.pi : ℂ) * Complex.I)⁻¹) • rectLineIntegral g a b T‖ ≤
      (1 / (2 * Real.pi)) * rectArcIntegral (fun z ↦ ‖g z‖) a b T := by
  have hT_le : -T ≤ T := neg_le_self hT
  have hcoeff : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = 1 / (2 * Real.pi) := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, one_div]
  rw [norm_smul, hcoeff]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [rectLineIntegral_def, rectArcIntegral_def]
  have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
    (f := fun x : ℝ ↦ g ((x : ℂ) - (T : ℂ) * Complex.I)) hab
  have h2 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
    (f := fun x : ℝ ↦ g ((x : ℂ) + (T : ℂ) * Complex.I)) hab
  have h3 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
    (f := fun y : ℝ ↦ g ((b : ℂ) + (y : ℂ) * Complex.I)) hT_le
  have h4 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
    (f := fun y : ℝ ↦ g ((a : ℂ) + (y : ℂ) * Complex.I)) hT_le
  calc ‖(∫ x in a..b, g ((x : ℂ) - (T : ℂ) * Complex.I)) -
          (∫ x in a..b, g ((x : ℂ) + (T : ℂ) * Complex.I)) +
          Complex.I • (∫ y in (-T)..T, g ((b : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I • (∫ y in (-T)..T, g ((a : ℂ) + (y : ℂ) * Complex.I))‖
      ≤ ‖∫ x in a..b, g ((x : ℂ) - (T : ℂ) * Complex.I)‖ +
          ‖∫ x in a..b, g ((x : ℂ) + (T : ℂ) * Complex.I)‖ +
          ‖Complex.I • ∫ y in (-T)..T, g ((b : ℂ) + (y : ℂ) * Complex.I)‖ +
          ‖Complex.I • ∫ y in (-T)..T, g ((a : ℂ) + (y : ℂ) * Complex.I)‖ := by
        have ha1 := norm_sub_le
          ((∫ x in a..b, g ((x : ℂ) - (T : ℂ) * Complex.I)) -
            (∫ x in a..b, g ((x : ℂ) + (T : ℂ) * Complex.I)) +
            Complex.I • ∫ y in (-T)..T, g ((b : ℂ) + (y : ℂ) * Complex.I))
          (Complex.I • ∫ y in (-T)..T, g ((a : ℂ) + (y : ℂ) * Complex.I))
        have ha2 := norm_add_le
          ((∫ x in a..b, g ((x : ℂ) - (T : ℂ) * Complex.I)) -
            (∫ x in a..b, g ((x : ℂ) + (T : ℂ) * Complex.I)))
          (Complex.I • ∫ y in (-T)..T, g ((b : ℂ) + (y : ℂ) * Complex.I))
        have ha3 := norm_sub_le
          (∫ x in a..b, g ((x : ℂ) - (T : ℂ) * Complex.I))
          (∫ x in a..b, g ((x : ℂ) + (T : ℂ) * Complex.I))
        linarith only [ha1, ha2, ha3]
    _ = ‖∫ x in a..b, g ((x : ℂ) - (T : ℂ) * Complex.I)‖ +
          ‖∫ x in a..b, g ((x : ℂ) + (T : ℂ) * Complex.I)‖ +
          ‖∫ y in (-T)..T, g ((b : ℂ) + (y : ℂ) * Complex.I)‖ +
          ‖∫ y in (-T)..T, g ((a : ℂ) + (y : ℂ) * Complex.I)‖ := by
        simp [norm_smul]
    _ ≤ (∫ y in (-T)..T, ‖g ((a : ℂ) + (y : ℂ) * Complex.I)‖) +
          (∫ x in a..b, ‖g ((x : ℂ) + (T : ℂ) * Complex.I)‖) +
          (∫ y in (-T)..T, ‖g ((b : ℂ) + (y : ℂ) * Complex.I)‖) +
          (∫ x in a..b, ‖g ((x : ℂ) - (T : ℂ) * Complex.I)‖) := by
        linarith only [h1, h2, h3, h4]

/-- **Arc-length operator-norm bound** bounding the rectangular Cauchy–Dunford perturbation
integral by `contourF`. -/
theorem l2_opNorm_contourRepres_le_contourF (A E : Matrix (Fin n) (Fin n) 𝕜) (f : ℂ → ℂ)
    {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T) :
    ‖((2 * (Real.pi : ℂ) * Complex.I)⁻¹) •
        rectLineIntegral
          (fun z ↦ f z • (matResolvent (toComplexMatrix (A + E)) z -
            matResolvent (toComplexMatrix A) z)) a b T‖ ≤
      contourF (toComplexMatrix A) (toComplexMatrix E) f a b T := by
  rw [contourF_def, ← toComplexMatrix_add]
  exact l2_opNorm_rectLineIntegral_le_rectArcIntegral _ hab hT

/-- Perturbation bound `‖f_S(A + E) - f_S(A)‖ ≤ F(f)` for enclosed spectral functional subsums. -/
theorem l2_opNorm_spectralFunc_sub_le_contourF {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (hE : E.IsHermitian)
    {u v : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))}
    (hu : IsOrderedEigenbasis hA u) (hv : IsOrderedEigenbasis (hA.add hE) v)
    {a b T : ℝ} (hab : a < b) (hT : 0 < T) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (havoidA : ∀ i : Fin n, eigval hA i ≠ a ∧ eigval hA i ≠ b)
    (havoidAE : ∀ i : Fin n, eigval (hA.add hE) i ≠ a ∧ eigval (hA.add hE) i ≠ b) :
    ‖(∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ eigval (hA.add hE) i ∈ Set.Ioo a b),
          f (eigval (hA.add hE) i) • toComplexMatrix (outerMatrix (v i) (v i))) -
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ eigval hA i ∈ Set.Ioo a b),
          f (eigval hA i) • toComplexMatrix (outerMatrix (u i) (u i)))‖ ≤
      contourF (toComplexMatrix A) (toComplexMatrix E) f a b T := by
  rw [contourRepres_sub hA (hA.add hE) hu hv hab hT hf havoidA havoidAE]
  exact l2_opNorm_contourRepres_le_contourF A E f hab.le hT.le

end CauchyDunfordRect

section ContourBootstrapping

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- **Second resolvent identity** `(zI - (M + N))⁻¹ - (zI - M)⁻¹ = (zI - M)⁻¹ N (zI - (M + N))⁻¹`.
-/
theorem matResolvent_add_sub_matResolvent {M N : Matrix (Fin n) (Fin n) ℂ} {z : ℂ}
    (hM : IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - M))
    (hMN : IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - (M + N))) :
    matResolvent (M + N) z - matResolvent M z =
      matResolvent M z * N * matResolvent (M + N) z := by
  rw [matResolvent_def, matResolvent_def]
  let X := z • (1 : Matrix (Fin n) (Fin n) ℂ) - M
  let Y := z • (1 : Matrix (Fin n) (Fin n) ℂ) - (M + N)
  have hX : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hM
  have hY : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det Y).mp hMN
  have hN : N = X - Y := by simp [X, Y, sub_eq_add_neg, add_assoc]
  calc Y⁻¹ - X⁻¹
      = 1 * Y⁻¹ - X⁻¹ * 1 := by simp
    _ = (X⁻¹ * X) * Y⁻¹ - X⁻¹ * (Y * Y⁻¹) := by
        rw [Matrix.nonsing_inv_mul X hX, Matrix.mul_nonsing_inv Y hY]
    _ = X⁻¹ * (X - Y) * Y⁻¹ := by
        rw [Matrix.mul_sub X⁻¹ X Y, Matrix.sub_mul (X⁻¹ * X) (X⁻¹ * Y) Y⁻¹,
          Matrix.mul_assoc X⁻¹ Y Y⁻¹]
    _ = X⁻¹ * N * Y⁻¹ := by rw [← hN]

private lemma rectArcIntegral_mono {φ ψ : ℂ → ℝ} {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    (hφ : ContinuousOn φ (rectFrontierSet a b T))
    (hψ : ContinuousOn ψ (rectFrontierSet a b T))
    (hle : ∀ z ∈ rectFrontierSet a b T, φ z ≤ ψ z) :
    rectArcIntegral φ a b T ≤ rectArcIntegral ψ a b T := by
  have hT_le : -T ≤ T := neg_le_self hT
  have hseg : ∀ {c d : ℝ} {γs : ℝ → ℂ}, c ≤ d → Continuous γs →
      (∀ t ∈ Set.Icc c d, γs t ∈ rectFrontierSet a b T) →
      (∫ t : ℝ in c..d, φ (γs t)) ≤ ∫ t : ℝ in c..d, ψ (γs t) := by
    intro c d γs hcd hγc hγm
    have hγu : ∀ t ∈ Set.uIcc c d, γs t ∈ rectFrontierSet a b T := by
      intro t ht; rw [Set.uIcc_of_le hcd] at ht; exact hγm t ht
    exact intervalIntegral.integral_mono_on hcd
      ((hφ.comp hγc.continuousOn hγu).intervalIntegrable)
      ((hψ.comp hγc.continuousOn hγu).intervalIntegrable)
      fun t ht ↦ hle (γs t) (hγm t ht)
  rw [rectArcIntegral_def, rectArcIntegral_def]
  have h1 := hseg hT_le (by fun_prop) fun t ht ↦ mem_rectFrontierSet_left ht
  have h2 := hseg hab (by fun_prop) fun x hx ↦ mem_rectFrontierSet_top hx
  have h3 := hseg hT_le (by fun_prop) fun t ht ↦ mem_rectFrontierSet_right ht
  have h4 := hseg hab (by fun_prop) fun x hx ↦ mem_rectFrontierSet_bottom hx
  linarith only [h1, h2, h3, h4]

private lemma rectArcIntegral_add {φ ψ : ℂ → ℝ} {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    (hφ : ContinuousOn φ (rectFrontierSet a b T))
    (hψ : ContinuousOn ψ (rectFrontierSet a b T)) :
    rectArcIntegral (fun z ↦ φ z + ψ z) a b T =
      rectArcIntegral φ a b T + rectArcIntegral ψ a b T := by
  have hT_le : -T ≤ T := neg_le_self hT
  have hseg : ∀ {c d : ℝ} {γs : ℝ → ℂ}, c ≤ d → Continuous γs →
      (∀ t ∈ Set.Icc c d, γs t ∈ rectFrontierSet a b T) →
      (∫ t : ℝ in c..d, φ (γs t) + ψ (γs t)) =
        (∫ t : ℝ in c..d, φ (γs t)) + ∫ t : ℝ in c..d, ψ (γs t) := by
    intro c d γs hcd hγc hγm
    have hγu : ∀ t ∈ Set.uIcc c d, γs t ∈ rectFrontierSet a b T := by
      intro t ht; rw [Set.uIcc_of_le hcd] at ht; exact hγm t ht
    exact intervalIntegral.integral_add
      ((hφ.comp hγc.continuousOn hγu).intervalIntegrable)
      ((hψ.comp hγc.continuousOn hγu).intervalIntegrable)
  rw [rectArcIntegral_def, rectArcIntegral_def, rectArcIntegral_def,
    hseg hT_le (by fun_prop) (fun t ht ↦ mem_rectFrontierSet_left ht),
    hseg hab (by fun_prop) (fun x hx ↦ mem_rectFrontierSet_top hx),
    hseg hT_le (by fun_prop) (fun t ht ↦ mem_rectFrontierSet_right ht),
    hseg hab (by fun_prop) (fun x hx ↦ mem_rectFrontierSet_bottom hx)]
  ring

private lemma rectArcIntegral_const_mul (C : ℝ) (φ : ℂ → ℝ) (a b T : ℝ) :
    rectArcIntegral (fun z ↦ C * φ z) a b T = C * rectArcIntegral φ a b T := by
  simp only [rectArcIntegral_def, intervalIntegral.integral_const_mul]
  ring

/-- **Recursive contour bootstrapping inequality.** Whenever `‖(zI - A)⁻¹ E‖ ≤ C` along the
rectangular contour `rectFrontierSet a b T`, `F(f) ≤ F₁(f) + C * F(f)`. -/
theorem contourF_le_contourF1_add_mul {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (hE : E.IsHermitian) {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    {f : ℂ → ℂ} (hf : ContinuousOn f (rectFrontierSet a b T))
    (havoidA : ∀ z ∈ rectFrontierSet a b T, ∀ i : Fin n, z ≠ (eigval hA i : ℂ))
    (havoidAE : ∀ z ∈ rectFrontierSet a b T, ∀ i : Fin n, z ≠ (eigval (hA.add hE) i : ℂ))
    {C : ℝ}
    (hbound : ∀ z ∈ rectFrontierSet a b T,
      ‖matResolvent (toComplexMatrix A) z * toComplexMatrix E‖ ≤ C) :
    contourF (toComplexMatrix A) (toComplexMatrix E) f a b T ≤
      contourF1 (toComplexMatrix A) (toComplexMatrix E) f a b T +
        C * contourF (toComplexMatrix A) (toComplexMatrix E) f a b T := by
  let AC := toComplexMatrix A
  let EC := toComplexMatrix E
  let φ₀ : ℂ → ℝ := fun z ↦ ‖f z • (matResolvent (AC + EC) z - matResolvent AC z)‖
  let φ₁ : ℂ → ℝ := fun z ↦ ‖f z • (matResolvent AC z * EC * matResolvent AC z)‖
  have hcRA : ContinuousOn (matResolvent AC) (rectFrontierSet a b T) :=
    continuousOn_matResolvent_toComplexMatrix hA havoidA
  have hcRAE : ContinuousOn (matResolvent (AC + EC)) (rectFrontierSet a b T) := by
    rw [show AC + EC = toComplexMatrix (A + E) from (toComplexMatrix_add A E).symm]
    exact continuousOn_matResolvent_toComplexMatrix (hA.add hE) havoidAE
  have hφ₀ : ContinuousOn φ₀ (rectFrontierSet a b T) := (hf.smul (hcRAE.sub hcRA)).norm
  have hφ₁ : ContinuousOn φ₁ (rectFrontierSet a b T) :=
    (hf.smul ((hcRA.mul continuousOn_const).mul hcRA)).norm
  have hcCφ₀ : ContinuousOn (fun z ↦ C * φ₀ z) (rectFrontierSet a b T) :=
    continuousOn_const.mul hφ₀
  have hpt : ∀ z ∈ rectFrontierSet a b T, φ₀ z ≤ φ₁ z + C * φ₀ z := by
    intro z hz
    have huA : IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - AC) :=
      isUnit_sub_toComplexMatrix hA (havoidA z hz)
    have huAE : IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - (AC + EC)) := by
      rw [show AC + EC = toComplexMatrix (A + E) from (toComplexMatrix_add A E).symm]
      exact isUnit_sub_toComplexMatrix (hA.add hE) (havoidAE z hz)
    have hres := matResolvent_add_sub_matResolvent huA huAE
    have hexp :
        f z • (matResolvent (AC + EC) z - matResolvent AC z) =
          f z • (matResolvent AC z * EC * matResolvent AC z) +
            (matResolvent AC z * EC) *
              (f z • (matResolvent (AC + EC) z - matResolvent AC z)) := by
      have hRB : matResolvent (AC + EC) z =
          matResolvent AC z + (matResolvent (AC + EC) z - matResolvent AC z) := by abel
      conv_lhs => rw [hres, hRB]
      rw [Matrix.mul_add, smul_add, Matrix.mul_smul]
    have h1 : φ₀ z ≤ φ₁ z + ‖matResolvent AC z * EC‖ * φ₀ z :=
      (congrArg norm hexp).le.trans ((norm_add_le _ _).trans
        (by have hm := norm_mul_le (matResolvent AC z * EC)
              (f z • (matResolvent (AC + EC) z - matResolvent AC z)); linarith only [hm]))
    have h2 : ‖matResolvent AC z * EC‖ * φ₀ z ≤ C * φ₀ z :=
      mul_le_mul_of_nonneg_right (hbound z hz) (norm_nonneg _)
    linarith only [h1, h2]
  have harc := rectArcIntegral_mono (ψ := fun z ↦ φ₁ z + C * φ₀ z) hab hT hφ₀
    (hφ₁.add hcCφ₀) hpt
  rw [rectArcIntegral_add hab hT hφ₁ hcCφ₀, rectArcIntegral_const_mul] at harc
  rw [contourF_def, contourF1_def]
  calc (1 / (2 * Real.pi)) * rectArcIntegral φ₀ a b T
      ≤ (1 / (2 * Real.pi)) *
          (rectArcIntegral φ₁ a b T + C * rectArcIntegral φ₀ a b T) :=
        mul_le_mul_of_nonneg_left harc (by positivity)
    _ = (1 / (2 * Real.pi)) * rectArcIntegral φ₁ a b T +
          C * ((1 / (2 * Real.pi)) * rectArcIntegral φ₀ a b T) := by ring

/-- Geometric bound `F_{s+1}(f) ≤ C^s F₁(f)` on Dyson–Neumann contour terms when
`‖E (zI - A)⁻¹‖ ≤ C` along `rectFrontierSet a b T`. -/
theorem contourFs_succ_le_pow_mul_contourF1 {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    {f : ℂ → ℂ} (hf : ContinuousOn f (rectFrontierSet a b T))
    (havoidA : ∀ z ∈ rectFrontierSet a b T, ∀ i : Fin n, z ≠ (eigval hA i : ℂ))
    {C : ℝ}
    (hbound : ∀ z ∈ rectFrontierSet a b T,
      ‖toComplexMatrix E * matResolvent (toComplexMatrix A) z‖ ≤ C)
    (s : ℕ) :
    contourFs (toComplexMatrix A) (toComplexMatrix E) f (s + 1) a b T ≤
      C ^ s * contourF1 (toComplexMatrix A) (toComplexMatrix E) f a b T := by
  let AC := toComplexMatrix A
  let EC := toComplexMatrix E
  have hcRA : ContinuousOn (matResolvent AC) (rectFrontierSet a b T) :=
    continuousOn_matResolvent_toComplexMatrix hA havoidA
  let φs : ℂ → ℝ := fun z ↦ ‖f z • (matResolvent AC z * (EC * matResolvent AC z) ^ (s + 1))‖
  let φ₁ : ℂ → ℝ := fun z ↦ ‖f z • (matResolvent AC z * EC * matResolvent AC z)‖
  have hφs : ContinuousOn φs (rectFrontierSet a b T) :=
    (hf.smul (hcRA.mul ((continuousOn_const.mul hcRA).pow (s + 1)))).norm
  have hφ₁ : ContinuousOn φ₁ (rectFrontierSet a b T) :=
    (hf.smul ((hcRA.mul continuousOn_const).mul hcRA)).norm
  have hpt : ∀ z ∈ rectFrontierSet a b T, φs z ≤ C ^ s * φ₁ z := fun z hz ↦ by
    rcases s with _ | s
    · simp [φs, φ₁, Matrix.mul_assoc]
    · have hpow :
          f z • (matResolvent AC z * (EC * matResolvent AC z) ^ (s + 1 + 1)) =
            (f z • (matResolvent AC z * EC * matResolvent AC z)) *
              (EC * matResolvent AC z) ^ (s + 1) := by
        rw [pow_succ', ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.smul_mul]
      calc φs z
          = ‖(f z • (matResolvent AC z * EC * matResolvent AC z)) *
              (EC * matResolvent AC z) ^ (s + 1)‖ := congrArg norm hpow
        _ ≤ φ₁ z * ‖(EC * matResolvent AC z) ^ (s + 1)‖ := norm_mul_le _ _
        _ ≤ φ₁ z * ‖EC * matResolvent AC z‖ ^ (s + 1) :=
            mul_le_mul_of_nonneg_left (norm_pow_le' _ (Nat.succ_pos s)) (norm_nonneg _)
        _ ≤ φ₁ z * C ^ (s + 1) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hbound z hz) (s + 1)) (norm_nonneg _)
        _ = C ^ (s + 1) * φ₁ z := mul_comm _ _
  have harc := rectArcIntegral_mono (ψ := fun z ↦ C ^ s * φ₁ z) hab hT hφs
    (continuousOn_const.mul hφ₁) hpt
  rw [rectArcIntegral_const_mul] at harc
  rw [contourFs_def, contourF1_def]
  calc (1 / (2 * Real.pi)) * rectArcIntegral φs a b T
      ≤ (1 / (2 * Real.pi)) * (C ^ s * rectArcIntegral φ₁ a b T) :=
        mul_le_mul_of_nonneg_left harc (by positivity)
    _ = C ^ s * ((1 / (2 * Real.pi)) * rectArcIntegral φ₁ a b T) := by ring

/-- Dyson–Neumann series domination `F(f) ≤ ∑'_{s=0}^∞ F_{s+1}(f)` when both `‖(zI - A)⁻¹ E‖ ≤ C`
and `‖E (zI - A)⁻¹‖ ≤ C` with `0 ≤ C < 1` along `rectFrontierSet a b T`. -/
theorem contourF_le_tsum_contourFs {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (hE : E.IsHermitian) {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    {f : ℂ → ℂ} (hf : ContinuousOn f (rectFrontierSet a b T))
    (havoidA : ∀ z ∈ rectFrontierSet a b T, ∀ i : Fin n, z ≠ (eigval hA i : ℂ))
    (havoidAE : ∀ z ∈ rectFrontierSet a b T, ∀ i : Fin n, z ≠ (eigval (hA.add hE) i : ℂ))
    {C : ℝ} (hC0 : 0 ≤ C) (hC1 : C < 1)
    (hboundL : ∀ z ∈ rectFrontierSet a b T,
      ‖matResolvent (toComplexMatrix A) z * toComplexMatrix E‖ ≤ C)
    (hboundR : ∀ z ∈ rectFrontierSet a b T,
      ‖toComplexMatrix E * matResolvent (toComplexMatrix A) z‖ ≤ C) :
    Summable (fun s : ℕ ↦ contourFs (toComplexMatrix A) (toComplexMatrix E) f (s + 1) a b T) ∧
      contourF (toComplexMatrix A) (toComplexMatrix E) f a b T ≤
        ∑' s : ℕ, contourFs (toComplexMatrix A) (toComplexMatrix E) f (s + 1) a b T := by
  let AC := toComplexMatrix A
  let EC := toComplexMatrix E
  have hcRA : ContinuousOn (matResolvent AC) (rectFrontierSet a b T) :=
    continuousOn_matResolvent_toComplexMatrix hA havoidA
  have hFs_nonneg : ∀ s : ℕ, 0 ≤ contourFs AC EC f (s + 1) a b T := fun s ↦ by
    rw [contourFs_def]
    refine mul_nonneg (by positivity) ?_
    have h0 : rectArcIntegral (fun _ ↦ (0 : ℝ)) a b T = 0 := by simp [rectArcIntegral_def]
    rw [← h0]
    exact rectArcIntegral_mono hab hT continuousOn_const
      ((hf.smul (hcRA.mul ((continuousOn_const.mul hcRA).pow (s + 1)))).norm)
      fun _ _ ↦ norm_nonneg _
  have hsumm : Summable (fun s : ℕ ↦ contourFs AC EC f (s + 1) a b T) :=
    Summable.of_nonneg_of_le hFs_nonneg
      (fun s ↦ contourFs_succ_le_pow_mul_contourF1 hA hab hT hf havoidA hboundR s)
      ((summable_geometric_of_lt_one hC0 hC1).mul_right _)
  refine ⟨hsumm, ?_⟩
  have hcRAE : ContinuousOn (matResolvent (AC + EC)) (rectFrontierSet a b T) := by
    rw [show AC + EC = toComplexMatrix (A + E) from (toComplexMatrix_add A E).symm]
    exact continuousOn_matResolvent_toComplexMatrix (hA.add hE) havoidAE
  let φ₀ : ℂ → ℝ := fun z ↦ ‖f z • (matResolvent (AC + EC) z - matResolvent AC z)‖
  have hφ₀ : ContinuousOn φ₀ (rectFrontierSet a b T) := (hf.smul (hcRAE.sub hcRA)).norm
  have hpow_comm : ∀ (R N : Matrix (Fin n) (Fin n) ℂ) (m : ℕ),
      (R * N) ^ m * (R * N * R) = R * (N * R) ^ (m + 1) := by
    intro R N m
    induction m with
    | zero => simp [Matrix.mul_assoc]
    | succ k ihk =>
      calc (R * N) ^ (k + 1) * (R * N * R)
          = ((R * N) ^ k * (R * N)) * (R * N * R) := by rw [pow_succ]
        _ = ((R * N) ^ k * (R * N * R)) * (N * R) := by simp only [Matrix.mul_assoc]
        _ = (R * (N * R) ^ (k + 1)) * (N * R) := by rw [ihk]
        _ = R * ((N * R) ^ (k + 1) * (N * R)) := by rw [Matrix.mul_assoc]
        _ = R * (N * R) ^ (k + 1 + 1) := by rw [← pow_succ]
  have htele : ∀ m : ℕ, ∀ z ∈ rectFrontierSet a b T,
      matResolvent (AC + EC) z - matResolvent AC z =
        (∑ k ∈ Finset.range m, matResolvent AC z * (EC * matResolvent AC z) ^ (k + 1)) +
          (matResolvent AC z * EC) ^ m * (matResolvent (AC + EC) z - matResolvent AC z) := by
    intro m
    induction m with
    | zero => intro z _; simp
    | succ m ih =>
      intro z hz
      have huA : IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - AC) :=
        isUnit_sub_toComplexMatrix hA (havoidA z hz)
      have huAE : IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - (AC + EC)) := by
        rw [show AC + EC = toComplexMatrix (A + E) from (toComplexMatrix_add A E).symm]
        exact isUnit_sub_toComplexMatrix (hA.add hE) (havoidAE z hz)
      have hres := matResolvent_add_sub_matResolvent huA huAE
      have hRB : matResolvent (AC + EC) z =
          matResolvent AC z + (matResolvent (AC + EC) z - matResolvent AC z) := by abel
      conv_lhs => rw [ih z hz]
      rw [Finset.sum_range_succ, add_assoc]
      congr 1
      have hstep :
          (matResolvent AC z * EC) ^ m * (matResolvent (AC + EC) z - matResolvent AC z) =
            (matResolvent AC z * EC) ^ m *
              (matResolvent AC z * EC * matResolvent AC z +
                (matResolvent AC z * EC) *
                  (matResolvent (AC + EC) z - matResolvent AC z)) := by
        conv_lhs => rw [hres, hRB]
        rw [Matrix.mul_add]
      rw [hstep, Matrix.mul_add, hpow_comm, ← Matrix.mul_assoc, ← pow_succ]
  have hfin : ∀ m : ℕ,
      contourF AC EC f a b T ≤
        (∑ k ∈ Finset.range m, contourFs AC EC f (k + 1) a b T) +
          C ^ m * contourF AC EC f a b T := by
    intro m
    rcases m with _ | m
    · simp
    · let ψs : ℂ → ℝ := fun z ↦
        ∑ k ∈ Finset.range (m + 1),
          ‖f z • (matResolvent AC z * (EC * matResolvent AC z) ^ (k + 1))‖
      have hψs : ContinuousOn ψs (rectFrontierSet a b T) :=
        continuousOn_sum _ fun k _ ↦
          (hf.smul (hcRA.mul ((continuousOn_const.mul hcRA).pow (k + 1)))).norm
      have hcC : ContinuousOn (fun z ↦ C ^ (m + 1) * φ₀ z) (rectFrontierSet a b T) :=
        continuousOn_const.mul hφ₀
      have hpt : ∀ z ∈ rectFrontierSet a b T, φ₀ z ≤ ψs z + C ^ (m + 1) * φ₀ z := fun z hz ↦ by
        have ht := congrArg (fun M ↦ f z • M) (htele (m + 1) z hz)
        rw [smul_add, Finset.smul_sum, ← Matrix.mul_smul] at ht
        calc φ₀ z
            = ‖(∑ k ∈ Finset.range (m + 1),
                  f z • (matResolvent AC z * (EC * matResolvent AC z) ^ (k + 1))) +
                (matResolvent AC z * EC) ^ (m + 1) *
                  (f z • (matResolvent (AC + EC) z - matResolvent AC z))‖ :=
              congrArg norm ht
          _ ≤ ψs z + ‖(matResolvent AC z * EC) ^ (m + 1) *
                (f z • (matResolvent (AC + EC) z - matResolvent AC z))‖ :=
              (norm_add_le _ _).trans (add_le_add_left (norm_sum_le _ _) _)
          _ ≤ ψs z + ‖(matResolvent AC z * EC) ^ (m + 1)‖ * φ₀ z := by
              have hm := norm_mul_le ((matResolvent AC z * EC) ^ (m + 1))
                (f z • (matResolvent (AC + EC) z - matResolvent AC z))
              linarith only [hm]
          _ ≤ ψs z + C ^ (m + 1) * φ₀ z := by
              have hp : ‖(matResolvent AC z * EC) ^ (m + 1)‖ ≤ C ^ (m + 1) :=
                (norm_pow_le' _ (Nat.succ_pos m)).trans
                  (pow_le_pow_left₀ (norm_nonneg _) (hboundL z hz) (m + 1))
              have hm := mul_le_mul_of_nonneg_right hp (norm_nonneg
                (f z • (matResolvent (AC + EC) z - matResolvent AC z)))
              linarith only [hm]
      have harc := rectArcIntegral_mono (ψ := fun z ↦ ψs z + C ^ (m + 1) * φ₀ z) hab hT hφ₀
        (hψs.add hcC) hpt
      have hsum_arc : ∀ r : ℕ,
          rectArcIntegral
            (fun z ↦ ∑ k ∈ Finset.range r,
              ‖f z • (matResolvent AC z * (EC * matResolvent AC z) ^ (k + 1))‖) a b T =
          ∑ k ∈ Finset.range r,
            rectArcIntegral
              (fun z ↦ ‖f z • (matResolvent AC z * (EC * matResolvent AC z) ^ (k + 1))‖) a b T := by
        intro r
        induction r with
        | zero => simp [rectArcIntegral_def]
        | succ r ihr =>
          let θ : ℕ → ℂ → ℝ := fun k z ↦
            ‖f z • (matResolvent AC z * (EC * matResolvent AC z) ^ (k + 1))‖
          have hθ : ∀ k : ℕ, ContinuousOn (θ k) (rectFrontierSet a b T) := fun k ↦
            (hf.smul (hcRA.mul ((continuousOn_const.mul hcRA).pow (k + 1)))).norm
          simp_rw [Finset.sum_range_succ]
          rw [rectArcIntegral_add (φ := fun z ↦ ∑ k ∈ Finset.range r, θ k z) (ψ := θ r)
            hab hT (continuousOn_sum _ fun k _ ↦ hθ k) (hθ r), ihr]
      rw [rectArcIntegral_add hab hT hψs hcC, hsum_arc, rectArcIntegral_const_mul] at harc
      conv_lhs => rw [contourF_def]
      calc (1 / (2 * Real.pi)) * rectArcIntegral φ₀ a b T
          ≤ (1 / (2 * Real.pi)) *
              ((∑ k ∈ Finset.range (m + 1),
                  rectArcIntegral
                    (fun z ↦ ‖f z • (matResolvent AC z * (EC * matResolvent AC z) ^ (k + 1))‖)
                    a b T) + C ^ (m + 1) * rectArcIntegral φ₀ a b T) :=
            mul_le_mul_of_nonneg_left harc (by positivity)
        _ = (∑ k ∈ Finset.range (m + 1), contourFs AC EC f (k + 1) a b T) +
              C ^ (m + 1) * contourF AC EC f a b T := by
            simp only [contourFs_def, contourF_def, mul_add, Finset.mul_sum]
            ring
  have hzero : Filter.Tendsto (fun m : ℕ ↦ C ^ m * contourF AC EC f a b T) Filter.atTop
      (nhds 0) := by
    have h0 := Filter.Tendsto.mul_const (contourF AC EC f a b T)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hC0 hC1)
    rwa [zero_mul] at h0
  have htend := hsumm.hasSum.tendsto_sum_nat.add hzero
  rw [add_zero] at htend
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hfin)

/-- **Contour bootstrapping bound** (`F(f) ≤ 2 F₁(f)`). Under `4 ‖E‖ ≤ δ` and eigenvalue-to-contour
distance at least `δ / 2`, the perturbation functional `contourF` is at most `2 * contourF1` for
any function `f` continuous on `rectFrontierSet a b T`. -/
theorem contour_bootstrapping_lemma {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (hE : E.IsHermitian) {a b T δ : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    {f : ℂ → ℂ} (hf : ContinuousOn f (rectFrontierSet a b T))
    (hδ : 0 < δ) (hE_le : 4 * ‖E‖ ≤ δ)
    (hdist : ∀ z ∈ rectFrontierSet a b T, ∀ i : Fin n, δ / 2 ≤ ‖z - (eigval hA i : ℂ)‖) :
    contourF (toComplexMatrix A) (toComplexMatrix E) f a b T ≤
      2 * contourF1 (toComplexMatrix A) (toComplexMatrix E) f a b T := by
  have havoidA : ∀ z ∈ rectFrontierSet a b T, ∀ i : Fin n, z ≠ (eigval hA i : ℂ) := by
    intro z hz i heq
    have h0 := hdist z hz i
    rw [heq, sub_self, norm_zero] at h0
    linarith only [hδ, h0]
  have havoidAE : ∀ z ∈ rectFrontierSet a b T, ∀ i : Fin n, z ≠ (eigval (hA.add hE) i : ℂ) := by
    intro z hz i heq
    have hw : |eigval (hA.add hE) i - eigval hA i| ≤ ‖E‖ := by
      simpa using abs_eigval_sub_le (hA.add hE) hA i
    have hd := hdist z hz i
    rw [heq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hd
    linarith only [hδ, hE_le, hw, hd]
  have hbound : ∀ z ∈ rectFrontierSet a b T,
      ‖matResolvent (toComplexMatrix A) z * toComplexMatrix E‖ ≤ 1 / 2 := by
    intro z hz
    have hres := l2_opNorm_matResolvent_toComplexMatrix_le hA (by positivity : 0 < δ / 2)
      (hdist z hz)
    have hδne : δ ≠ 0 := ne_of_gt hδ
    calc ‖matResolvent (toComplexMatrix A) z * toComplexMatrix E‖
        ≤ ‖matResolvent (toComplexMatrix A) z‖ * ‖toComplexMatrix E‖ := norm_mul_le _ _
      _ = ‖matResolvent (toComplexMatrix A) z‖ * ‖E‖ := by rw [l2_opNorm_toComplexMatrix]
      _ ≤ (δ / 2)⁻¹ * (δ / 4) :=
          mul_le_mul hres (by linarith only [hE_le]) (norm_nonneg E) (by positivity)
      _ = 1 / 2 := by field_simp [hδne]; ring
  have hrec := contourF_le_contourF1_add_mul hA hE hab hT hf havoidA havoidAE hbound
  linarith only [hrec]

/-- Uniform-supremum reduction `F₁(f) ≤ M * F₁(1)` whenever `‖f(z)‖ ≤ M` on `rectFrontierSet`. -/
theorem contourF1_le_mul_contourF1_one {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) {a b T M : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    {f : ℂ → ℂ} (hf : ContinuousOn f (rectFrontierSet a b T))
    (havoidA : ∀ z ∈ rectFrontierSet a b T, ∀ i : Fin n, z ≠ (eigval hA i : ℂ))
    (hM_le : ∀ z ∈ rectFrontierSet a b T, ‖f z‖ ≤ M) :
    contourF1 (toComplexMatrix A) (toComplexMatrix E) f a b T ≤
      M * contourF1 (toComplexMatrix A) (toComplexMatrix E) (fun _ ↦ 1) a b T := by
  let AC := toComplexMatrix A
  let EC := toComplexMatrix E
  have hcRA : ContinuousOn (matResolvent AC) (rectFrontierSet a b T) :=
    continuousOn_matResolvent_toComplexMatrix hA havoidA
  let φf : ℂ → ℝ := fun z ↦ ‖f z • (matResolvent AC z * EC * matResolvent AC z)‖
  let φ1 : ℂ → ℝ := fun z ↦ ‖(1 : ℂ) • (matResolvent AC z * EC * matResolvent AC z)‖
  have hφf : ContinuousOn φf (rectFrontierSet a b T) :=
    (hf.smul ((hcRA.mul continuousOn_const).mul hcRA)).norm
  have hφ1 : ContinuousOn φ1 (rectFrontierSet a b T) := by
    have hc := ((hcRA.mul (continuousOn_const (c := EC))).mul hcRA).norm
    exact hc.congr fun z _ ↦ by simp [φ1]
  have harc := rectArcIntegral_mono (ψ := fun z ↦ M * φ1 z) hab hT hφf
    (continuousOn_const.mul hφ1) fun z hz ↦ by
      simp only [φf, φ1, norm_smul, norm_one, one_mul]
      exact mul_le_mul_of_nonneg_right (hM_le z hz) (norm_nonneg _)
  rw [rectArcIntegral_const_mul] at harc
  rw [contourF1_def, contourF1_def]
  calc (1 / (2 * Real.pi)) * rectArcIntegral φf a b T
      ≤ (1 / (2 * Real.pi)) * (M * rectArcIntegral φ1 a b T) :=
        mul_le_mul_of_nonneg_left harc (by positivity)
    _ = M * ((1 / (2 * Real.pi)) * rectArcIntegral φ1 a b T) := by ring

end ContourBootstrapping

section MasterPerturbationAndSymmetry

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- **Weyl interval-isolation invariance.** If every eigenvalue of `A` lies at distance at least
`δ / 2 > 0` from `{a, b}` and `4 ‖E‖ ≤ δ`, then `A + E` has the exact same index set of
eigenvalues inside `(a, b)` as `A`. -/
theorem filter_eigval_add_mem_Ioo_eq {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (hE : E.IsHermitian) {a b δ : ℝ} (hδ : 0 < δ) (hE_le : 4 * ‖E‖ ≤ δ)
    (hgap : ∀ i : Fin n, δ / 2 ≤ |a - eigval hA i| ∧ δ / 2 ≤ |b - eigval hA i|) :
    Finset.univ.filter (fun i : Fin n ↦ eigval (hA.add hE) i ∈ Set.Ioo a b) =
      Finset.univ.filter (fun i : Fin n ↦ eigval hA i ∈ Set.Ioo a b) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ioo]
  have hw : |eigval (hA.add hE) i - eigval hA i| ≤ ‖E‖ := by
    simpa using abs_eigval_sub_le (hA.add hE) hA i
  have hw_lt : |eigval (hA.add hE) i - eigval hA i| < δ / 2 := by linarith only [hδ, hE_le, hw]
  have h1 := (abs_lt.mp hw_lt).1
  have h2 := (abs_lt.mp hw_lt).2
  obtain ⟨hga, hgb⟩ := hgap i
  constructor
  · rintro ⟨ha, hb⟩
    constructor
    · by_contra hle
      push Not at hle
      rw [abs_of_nonneg (by linarith only [hle])] at hga
      linarith only [ha, h1, h2, hga]
    · by_contra hge
      push Not at hge
      rw [abs_of_nonpos (by linarith only [hge])] at hgb
      linarith only [hb, h1, h2, hgb]
  · rintro ⟨ha, hb⟩
    rw [abs_of_nonpos (by linarith only [ha])] at hga
    rw [abs_of_nonneg (by linarith only [hb])] at hgb
    exact ⟨by linarith only [h1, h2, hga], by linarith only [h1, h2, hgb]⟩

private lemma dist_rectFrontierSet_ge_of_gap {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) {a b δ T : ℝ} (hδ : 0 < δ) (hT : δ / 2 ≤ T)
    (hgap : ∀ i : Fin n, δ / 2 ≤ |a - eigval hA i| ∧ δ / 2 ≤ |b - eigval hA i|) :
    ∀ z ∈ rectFrontierSet a b T, ∀ i : Fin n, δ / 2 ≤ ‖z - (eigval hA i : ℂ)‖ := by
  intro z hz i
  have hT0 : 0 ≤ T := by linarith only [hδ, hT]
  rw [rectFrontierSet_def] at hz
  rcases hz with ((⟨t, _, rfl⟩ | ⟨x, _, rfl⟩) | ⟨t, _, rfl⟩) | ⟨x, _, rfl⟩
  · refine (hgap i).1.trans ?_
    simpa using Complex.abs_re_le_norm ((a : ℂ) + (t : ℂ) * Complex.I - (eigval hA i : ℂ))
  · refine hT.trans ?_
    simpa [abs_of_nonneg hT0] using
      Complex.abs_im_le_norm ((x : ℂ) + (T : ℂ) * Complex.I - (eigval hA i : ℂ))
  · refine (hgap i).2.trans ?_
    simpa using Complex.abs_re_le_norm ((b : ℂ) + (t : ℂ) * Complex.I - (eigval hA i : ℂ))
  · refine hT.trans ?_
    simpa [abs_of_nonneg hT0] using
      Complex.abs_im_le_norm ((x : ℂ) - (T : ℂ) * Complex.I - (eigval hA i : ℂ))

/-- **End-to-end rectangular spectral perturbation theorem** for an arbitrary entire function `f`.
-/
theorem l2_opNorm_spectralSubsum_f_sub_le_two_mul_contourF1
    {A E : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (hE : E.IsHermitian)
    {u v : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))}
    (hu : IsOrderedEigenbasis hA u) (hv : IsOrderedEigenbasis (hA.add hE) v)
    {a b δ T : ℝ} (hab : a < b) (hδ : 0 < δ) (hT : δ / 2 ≤ T) (hE_le : 4 * ‖E‖ ≤ δ)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hgap : ∀ i : Fin n, δ / 2 ≤ |a - eigval hA i| ∧ δ / 2 ≤ |b - eigval hA i|) :
    let S := Finset.univ.filter (fun i : Fin n ↦ eigval hA i ∈ Set.Ioo a b)
    ‖(∑ i ∈ S, f (eigval (hA.add hE) i) • toComplexMatrix (outerMatrix (v i) (v i))) -
        (∑ i ∈ S, f (eigval hA i) • toComplexMatrix (outerMatrix (u i) (u i)))‖ ≤
      2 * contourF1 (toComplexMatrix A) (toComplexMatrix E) f a b T := by
  intro S
  have hT_pos : 0 < T := by linarith only [hδ, hT]
  have havoidA : ∀ i : Fin n, eigval hA i ≠ a ∧ eigval hA i ≠ b := fun i ↦ by
    obtain ⟨hga, hgb⟩ := hgap i
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · rw [heq, sub_self, abs_zero] at hga; linarith only [hδ, hga]
    · rw [heq, sub_self, abs_zero] at hgb; linarith only [hδ, hgb]
  have havoidAE : ∀ i : Fin n, eigval (hA.add hE) i ≠ a ∧ eigval (hA.add hE) i ≠ b := fun i ↦ by
    have hw : |eigval (hA.add hE) i - eigval hA i| ≤ ‖E‖ := by
      simpa using abs_eigval_sub_le (hA.add hE) hA i
    obtain ⟨hga, hgb⟩ := hgap i
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · rw [← heq] at hga; linarith only [hδ, hE_le, hw, hga]
    · rw [← heq] at hgb; linarith only [hδ, hE_le, hw, hgb]
  have hS_eq := filter_eigval_add_mem_Ioo_eq hA hE hδ hE_le hgap
  calc ‖(∑ i ∈ S, f (eigval (hA.add hE) i) • toComplexMatrix (outerMatrix (v i) (v i))) -
          (∑ i ∈ S, f (eigval hA i) • toComplexMatrix (outerMatrix (u i) (u i)))‖
      = ‖(∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ eigval (hA.add hE) i ∈ Set.Ioo a b),
            f (eigval (hA.add hE) i) • toComplexMatrix (outerMatrix (v i) (v i))) -
          (∑ i ∈ S, f (eigval hA i) • toComplexMatrix (outerMatrix (u i) (u i)))‖ := by
        rw [hS_eq]
    _ ≤ contourF (toComplexMatrix A) (toComplexMatrix E) f a b T :=
        l2_opNorm_spectralFunc_sub_le_contourF hA hE hu hv hab hT_pos hf havoidA havoidAE
    _ ≤ 2 * contourF1 (toComplexMatrix A) (toComplexMatrix E) f a b T :=
        contour_bootstrapping_lemma hA hE hab.le hT_pos.le hf.continuous.continuousOn hδ hE_le
          (dist_rectFrontierSet_ge_of_gap hA hδ hT hgap)

/-- **End-to-end rectangular spectral-subsum perturbation bound** (`f = id` specialization). -/
theorem l2_opNorm_spectralSubsum_sub_le_two_mul_contourF1_id
    {A E : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (hE : E.IsHermitian)
    {u v : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))}
    (hu : IsOrderedEigenbasis hA u) (hv : IsOrderedEigenbasis (hA.add hE) v)
    {a b δ T : ℝ} (hab : a < b) (hδ : 0 < δ) (hT : δ / 2 ≤ T) (hE_le : 4 * ‖E‖ ≤ δ)
    (hgap : ∀ i : Fin n, δ / 2 ≤ |a - eigval hA i| ∧ δ / 2 ≤ |b - eigval hA i|) :
    let S := Finset.univ.filter (fun i : Fin n ↦ eigval hA i ∈ Set.Ioo a b)
    ‖spectralSubsum (hA.add hE) v S - spectralSubsum hA u S‖ ≤
      2 * contourF1 (toComplexMatrix A) (toComplexMatrix E) id a b T := by
  intro S
  have hid := l2_opNorm_spectralSubsum_f_sub_le_two_mul_contourF1 hA hE hu hv hab hδ hT hE_le
    differentiable_id hgap
  dsimp only at hid
  refine (le_of_eq ?_).trans hid
  rw [← l2_opNorm_toComplexMatrix, toComplexMatrix_sub, spectralSubsum_def, spectralSubsum_def,
    toComplexMatrix_sum, toComplexMatrix_sum]
  simp only [toComplexMatrix_smul_ofReal, id_eq]
  rfl

private lemma inv_neg_matrix (X : Matrix (Fin n) (Fin n) ℂ) : (-X)⁻¹ = -(X⁻¹) := by
  by_cases hX : IsUnit X.det
  · refine Matrix.inv_eq_right_inv ?_
    rw [neg_mul_neg, Matrix.mul_nonsing_inv X hX]
  · have hnegX : ¬ IsUnit ((-X).det) := by
      intro h
      apply hX
      rw [Matrix.det_neg, Fintype.card_fin] at h
      exact (IsUnit.mul_iff.mp h).2
    rw [Matrix.nonsing_inv_apply_not_isUnit X hX,
      Matrix.nonsing_inv_apply_not_isUnit (-X) hnegX, neg_zero]

private lemma matResolvent_neg (M : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    matResolvent (-M) (-z) = -matResolvent M z := by
  rw [matResolvent_def, matResolvent_def]
  have hsub : (-z) • (1 : Matrix (Fin n) (Fin n) ℂ) - -M =
      -(z • (1 : Matrix (Fin n) (Fin n) ℂ) - M) := by
    rw [neg_smul]
    abel
  rw [hsub, inv_neg_matrix]

private lemma rectArcIntegral_comp_neg (φ : ℂ → ℝ) (a b T : ℝ) :
    rectArcIntegral (fun z ↦ φ (-z)) a b T = rectArcIntegral φ (-b) (-a) T := by
  rw [rectArcIntegral_def, rectArcIntegral_def]
  have hv (c : ℝ) :
      (∫ t : ℝ in (-T)..T, φ (-((c : ℂ) + (t : ℂ) * Complex.I))) =
        ∫ t : ℝ in (-T)..T, φ ((-c : ℝ) + (t : ℂ) * Complex.I) := by
    have hneg := intervalIntegral.integral_comp_neg (a := -T) (b := T)
      (f := fun t : ℝ ↦ φ ((-c : ℝ) + (t : ℂ) * Complex.I))
    simp only [neg_neg] at hneg
    rw [← hneg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    congr 1; push_cast; ring
  have hhT :
      (∫ x : ℝ in a..b, φ (-((x : ℂ) + (T : ℂ) * Complex.I))) =
        ∫ x : ℝ in (-b)..(-a), φ ((x : ℂ) - (T : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_comp_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    congr 1; push_cast; ring
  have hhB :
      (∫ x : ℝ in a..b, φ (-((x : ℂ) - (T : ℂ) * Complex.I))) =
        ∫ x : ℝ in (-b)..(-a), φ ((x : ℂ) + (T : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_comp_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    congr 1; push_cast; ring
  rw [hv a, hv b, hhT, hhB]
  ring

/-- General `z ↦ -z` reflection symmetry of `contourF1`. -/
theorem contourF1_comp_neg (A E : Matrix (Fin n) (Fin n) 𝕜) (f : ℂ → ℂ) (a b T : ℝ) :
    contourF1 (toComplexMatrix A) (toComplexMatrix E) (fun z ↦ f (-z)) a b T =
      contourF1 (toComplexMatrix (-A)) (toComplexMatrix (-E)) f (-b) (-a) T := by
  rw [contourF1_def, contourF1_def, toComplexMatrix_neg, toComplexMatrix_neg]
  congr 1
  rw [← rectArcIntegral_comp_neg]
  congr 1
  ext z
  rw [matResolvent_neg, neg_mul_neg, mul_neg, smul_neg, norm_neg]

/-- **Reflection symmetry of `contourF1` at `f = id`** under `(A, E, a, b) ↦ (-A, -E, -b, -a)`. -/
theorem contourF1_id_neg (A E : Matrix (Fin n) (Fin n) 𝕜) (a b T : ℝ) :
    contourF1 (toComplexMatrix A) (toComplexMatrix E) id a b T =
      contourF1 (toComplexMatrix (-A)) (toComplexMatrix (-E)) id (-b) (-a) T := by
  rw [← contourF1_comp_neg A E id a b T, contourF1_def, contourF1_def]
  congr 2
  ext z
  simp [neg_smul, norm_neg]

end MasterPerturbationAndSymmetry

end Papers.arxiv_2510_25670
