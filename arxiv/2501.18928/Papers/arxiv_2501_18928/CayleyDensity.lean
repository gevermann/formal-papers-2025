module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex B. Grilo, Ramis Movassagh, "Quantum
   function secret sharing", arXiv:2501.18928, https://arxiv.org/abs/2501.18928. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18928.CayleyHaar
public import Papers.arxiv_2501_18928.Defs
public import Papers.arxiv_2501_18928.LagrangeExtrapolation

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Exact Radon–Nikodym Density of the Cayley Gate Law (`arXiv:2501.18928`)

Building on Toyama's pullback formula (`CayleyHaar.lean`), this module derives the exact smooth
Radon–Nikodym density of `cayleyGateLaw G θ` with respect to `haarUnitary ι` and proves uniform
linear and quadratic Taylor bounds around `θ = 1`:

* `cayleyDensity`: `θ^(N²) / (det(((θ² + 1)/2) • 1 + ((θ² - 1)/4) • (x + x†)).re)^N`.
* `cayleyGateLaw_eq_withDensity`:
  `cayleyGateLaw G θ = haarUnitary.withDensity (cayleyDensity θ (G⁻¹ * ·))`.
* `integral_cayleyDensity`: normalization `∫ x, cayleyDensity θ (G⁻¹ * x) ∂haarUnitary = 1`.
* `abs_cayleyDensity_sub_one_le`: uniform `O(|δ|)` Lipschitz bound for `|δ| ≤ 1/2`.
* `cayleyDensity_first_order`: exact first-order expansion
  `cayleyDensity (1 - δ) x = 1 + (N / 2) * δ * Re Tr(x + x†) + O(δ²)`.
-/

public section

open scoped NNReal ENNReal BigOperators Matrix ComplexConjugate
open MeasureTheory

namespace Papers.arxiv_2501_18928

section CayleyDensity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Smooth Radon–Nikodym density of `cayleyGateLaw 1 θ` with respect to `haarUnitary ι`:
`cayleyDensity θ x = θ^(N²) / (det(((θ² + 1)/2) • 1 + ((θ² - 1)/4) • (x + x†)).re)^N`. -/
noncomputable def cayleyDensity (θ : ℝ) (x : Matrix.unitaryGroup ι ℂ) : ℝ :=
  θ ^ (Fintype.card ι ^ 2) /
    ((((θ ^ 2 + 1) / 2 : ℂ) • (1 : Matrix ι ι ℂ) +
      ((θ ^ 2 - 1) / 4 : ℂ) • ((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ))).det.re) ^
        Fintype.card ι

private theorem isHermitian_add_star (x : Matrix.unitaryGroup ι ℂ) :
    ((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, star_add, star_star, add_comm]

/-- Every eigenvalue of `x + x†` for a unitary matrix `x` lies in `[-2, 2]`. -/
private theorem abs_eigenvalues_add_star_le_two (x : Matrix.unitaryGroup ι ℂ) (j : ι) :
    |(isHermitian_add_star x).eigenvalues j| ≤ 2 := by
  let hh := isHermitian_add_star x
  let v : EuclideanSpace ℂ ι := hh.eigenvectorBasis j
  have hv_norm : ‖v‖ = 1 := hh.eigenvectorBasis.orthonormal.1 j
  have hmul : ((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ)) *ᵥ v.ofLp =
      (hh.eigenvalues j : ℂ) • v.ofLp :=
    hh.mulVec_eigenvectorBasis j
  let w₁ : EuclideanSpace ℂ ι := WithLp.toLp 2 ((x : Matrix ι ι ℂ) *ᵥ v.ofLp)
  let w₂ : EuclideanSpace ℂ ι := WithLp.toLp 2 (star (x : Matrix ι ι ℂ) *ᵥ v.ofLp)
  have hsum_vec : (hh.eigenvalues j : ℂ) • v = w₁ + w₂ := by
    ext i
    have hi := congrFun hmul i
    simp only [Matrix.add_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    simpa [w₁, w₂] using hi.symm
  have hnorm_unit : ∀ U : Matrix.unitaryGroup ι ℂ,
      ‖WithLp.toLp 2 ((U : Matrix ι ι ℂ) *ᵥ v.ofLp)‖ = 1 := by
    intro U
    have hU : star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 :=
      Matrix.UnitaryGroup.star_mul_self U
    have hsq : ‖WithLp.toLp 2 ((U : Matrix ι ι ℂ) *ᵥ v.ofLp)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← Complex.ofReal_inj, Complex.ofReal_pow, Complex.ofReal_pow]
      change (RCLike.ofReal (K := ℂ) ‖WithLp.toLp 2 ((U : Matrix ι ι ℂ) *ᵥ v.ofLp)‖) ^ 2 =
        (RCLike.ofReal (K := ℂ) ‖v‖) ^ 2
      rw [← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      simp only [EuclideanSpace.inner_eq_star_dotProduct]
      rw [dotProduct_comm, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        ← Matrix.star_eq_conjTranspose, hU, Matrix.vecMul_one, dotProduct_comm]
    rw [hv_norm, one_pow] at hsq
    nlinarith [norm_nonneg (WithLp.toLp 2 ((U : Matrix ι ι ℂ) *ᵥ v.ofLp))]
  have hw₁ : ‖w₁‖ = 1 := hnorm_unit x
  have hw₂ : ‖w₂‖ = 1 := by
    have hxinv : ((x⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) = star (x : Matrix ι ι ℂ) := rfl
    simpa [w₂, hxinv] using hnorm_unit x⁻¹
  have hnorm_le : ‖(hh.eigenvalues j : ℂ)‖ ≤ 2 := by
    calc ‖(hh.eigenvalues j : ℂ)‖ = ‖(hh.eigenvalues j : ℂ) • v‖ := by
          rw [norm_smul, hv_norm, mul_one]
      _ = ‖w₁ + w₂‖ := by rw [hsum_vec]
      _ ≤ ‖w₁‖ + ‖w₂‖ := norm_add_le w₁ w₂
      _ = 2 := by rw [hw₁, hw₂]; norm_num
  simpa [Complex.norm_real] using hnorm_le

/-- Eigenvalue factorization of the denominator determinant in `cayleyDensity`. -/
private theorem det_cayleyDensity_denom_eq_prod (θ : ℝ) (x : Matrix.unitaryGroup ι ℂ) :
    (((θ ^ 2 + 1) / 2 : ℂ) • (1 : Matrix ι ι ℂ) +
      ((θ ^ 2 - 1) / 4 : ℂ) • ((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ))).det.re =
      ∏ j : ι, (θ ^ 2 * ((2 + (isHermitian_add_star x).eigenvalues j) / 4) +
        (1 - (2 + (isHermitian_add_star x).eigenvalues j) / 4)) := by
  let hh := isHermitian_add_star x
  let U := (hh.eigenvectorUnitary : Matrix ι ι ℂ)
  let D : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal ∘ hh.eigenvalues)
  have hspec : (x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ) = U * D * star U := by
    simpa [U, D, Matrix.star_eq_conjTranspose] using hh.spectral_theorem
  have hUstar : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hh.eigenvectorUnitary.2
  let a : ℂ := ((θ ^ 2 + 1) / 2 : ℝ)
  let b : ℂ := ((θ ^ 2 - 1) / 4 : ℝ)
  have hmat : a • (1 : Matrix ι ι ℂ) + b • ((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ)) =
      U * Matrix.diagonal (fun j : ι ↦ a + b * (hh.eigenvalues j : ℂ)) * star U := by
    have hdiag : Matrix.diagonal (fun j : ι ↦ a + b * (hh.eigenvalues j : ℂ)) =
        a • (1 : Matrix ι ι ℂ) + b • D := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [D]
      · simp [D, hij]
    rw [hdiag, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUstar,
      Matrix.mul_smul, Matrix.smul_mul, ← hspec]
  have hdet_eq : (a • (1 : Matrix ι ι ℂ) + b • ((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ))).det =
      ∏ j : ι, (a + b * (hh.eigenvalues j : ℂ)) := by
    rw [hmat, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUstar,
      Matrix.det_one, one_mul, Matrix.det_diagonal]
  have hab : (((θ ^ 2 + 1) / 2 : ℂ) • (1 : Matrix ι ι ℂ) +
      ((θ ^ 2 - 1) / 4 : ℂ) • ((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ))) =
      a • (1 : Matrix ι ι ℂ) + b • ((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ)) := by
    simp [a, b]
  rw [hab, hdet_eq]
  have hprod : (∏ j : ι, (a + b * (hh.eigenvalues j : ℂ))) =
      ((∏ j : ι, (θ ^ 2 * ((2 + hh.eigenvalues j) / 4) +
        (1 - (2 + hh.eigenvalues j) / 4)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [a, b]
    push_cast
    ring
  rw [hprod, Complex.ofReal_re]

/-- Algebraic ratio identity connecting Toyama's density under scaling `h ↦ θ⁻¹ • h` to
`cayleyDensity θ (cayley h)`. -/
private theorem cayleyDensity_cayleySub_eq {θ : ℝ} (hθ : 0 < θ) (h : hermitianSubmodule ι) :
    cayleyDensity θ (cayleySub h) =
      (θ ^ (Fintype.card ι ^ 2))⁻¹ *
        ((1 + h.val ^ 2).det.re / (1 + (θ⁻¹ • h).val ^ 2).det.re) ^ Fintype.card ι := by
  let x : Matrix.unitaryGroup ι ℂ := cayleySub h
  have hherm : h.val.IsHermitian := mem_hermitianSubmodule.mp h.2
  have hstar_h : star h.val = h.val := by rw [Matrix.star_eq_conjTranspose, hherm.eq]
  have hstar_u : star (1 - Complex.I • h.val) = 1 + Complex.I • h.val := by
    rw [star_sub, star_one, star_smul, Complex.star_def, Complex.conj_I, hstar_h,
      neg_smul, sub_neg_eq_add]
  have h1plus_det : IsUnit (1 + Complex.I • h.val).det := by
    rw [← hstar_u, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]
    exact hherm.isUnit_det_one_sub_I_smul.map (starRingEnd ℂ)
  have hstar_uinv : star (1 - Complex.I • h.val)⁻¹ = (1 + Complex.I • h.val)⁻¹ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv,
      ← Matrix.star_eq_conjTranspose, hstar_u]
  have h1add : 1 + (x : Matrix ι ι ℂ) = (2 : ℂ) • (1 - Complex.I • h.val)⁻¹ := by
    simpa [x] using one_add_cayley hherm
  have h1add_star : 1 + star (x : Matrix ι ι ℂ) = (2 : ℂ) • (1 + Complex.I • h.val)⁻¹ := by
    have hstar := congrArg star h1add
    rw [star_add, star_one, star_smul, hstar_uinv] at hstar
    have h2 : star (2 : ℂ) = (2 : ℂ) := by simp
    rwa [h2] at hstar
  have h1sub : 1 - (x : Matrix ι ι ℂ) = (-2 * Complex.I) • (h.val * (1 - Complex.I • h.val)⁻¹) := by
    have h2 : (1 : Matrix ι ι ℂ) - Matrix.cayley h.val =
        ((1 - Complex.I • h.val) - (1 + Complex.I • h.val)) * (1 - Complex.I • h.val)⁻¹ := by
      rw [sub_mul, Matrix.mul_nonsing_inv _ hherm.isUnit_det_one_sub_I_smul, Matrix.cayley_def]
    have h3 : (1 - Complex.I • h.val) - (1 + Complex.I • h.val) = (-2 * Complex.I) • h.val := by
      ext i j; simp; ring
    rw [show (x : Matrix ι ι ℂ) = Matrix.cayley h.val by simp [x], h2, h3, Matrix.smul_mul]
  have h1sub_star : 1 - star (x : Matrix ι ι ℂ) =
      (2 * Complex.I) • ((1 + Complex.I • h.val)⁻¹ * h.val) := by
    have hstar := congrArg star h1sub
    rw [star_sub, star_one, star_smul, star_mul h.val, hstar_uinv, hstar_h] at hstar
    have hc : star (-2 * Complex.I : ℂ) = 2 * Complex.I := by simp
    rwa [hc] at hstar
  have hcomm_inv : (1 - Complex.I • h.val) * (1 + Complex.I • h.val) = 1 + h.val ^ 2 := by
    rw [sub_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.I_mul_I, neg_one_smul, sq]
    ext i j; simp; ring
  have hprod_add : (1 + (x : Matrix ι ι ℂ)) * (1 + star (x : Matrix ι ι ℂ)) =
      (2 : ℂ) • (1 : Matrix ι ι ℂ) + ((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ)) := by
    have hxstar : (x : Matrix ι ι ℂ) * star (x : Matrix ι ι ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp x.2
    rw [add_mul, mul_add, mul_add, one_mul, mul_one, hxstar]
    ext i j; simp; ring
  have hprod_sub : (1 - (x : Matrix ι ι ℂ)) * (1 - star (x : Matrix ι ι ℂ)) =
      (2 : ℂ) • (1 : Matrix ι ι ℂ) - ((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ)) := by
    have hxstar : (x : Matrix ι ι ℂ) * star (x : Matrix ι ι ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp x.2
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, hxstar]
    ext i j; simp; ring
  have hcomm_mp : Commute (1 - Complex.I • h.val) (1 + Complex.I • h.val) := by
    simp only [Commute, SemiconjBy, sub_mul, add_mul, mul_sub, mul_add, one_mul, mul_one,
      Matrix.smul_mul, Matrix.mul_smul]
    ext i j; simp; ring
  have hinv_comm : (1 - Complex.I • h.val)⁻¹ * (1 + Complex.I • h.val)⁻¹ =
      (1 + Complex.I • h.val)⁻¹ * (1 - Complex.I • h.val)⁻¹ := by
    rw [← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev, hcomm_mp.eq]
  have h4_eq : (1 + (x : Matrix ι ι ℂ)) * (1 + star (x : Matrix ι ι ℂ)) * (1 + h.val ^ 2) =
      (4 : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [h1add, h1add_star, ← hcomm_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have h4 : (2 : ℂ) * 2 = 4 := by norm_num
    rw [h4, Matrix.smul_mul]
    congr 1
    calc (1 - Complex.I • h.val)⁻¹ * (1 + Complex.I • h.val)⁻¹ *
            ((1 - Complex.I • h.val) * (1 + Complex.I • h.val))
        = (1 + Complex.I • h.val)⁻¹ * ((1 - Complex.I • h.val)⁻¹ * (1 - Complex.I • h.val)) *
            (1 + Complex.I • h.val) := by rw [hinv_comm]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.nonsing_inv_mul _ hherm.isUnit_det_one_sub_I_smul, Matrix.mul_one,
            Matrix.nonsing_inv_mul _ h1plus_det]
  have h4h2_eq : (1 - (x : Matrix ι ι ℂ)) * (1 - star (x : Matrix ι ι ℂ)) * (1 + h.val ^ 2) =
      (4 : ℂ) • h.val ^ 2 := by
    have hcomm_h_minus : Commute h.val (1 - Complex.I • h.val) := by
      rw [Commute, SemiconjBy, mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hcomm_h_plus : Commute h.val (1 + Complex.I • h.val) := by
      rw [Commute, SemiconjBy, mul_add, add_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hcomm_h_inv : h.val * (1 - Complex.I • h.val)⁻¹ = (1 - Complex.I • h.val)⁻¹ * h.val := by
      calc h.val * (1 - Complex.I • h.val)⁻¹
          = (1 - Complex.I • h.val)⁻¹ * ((1 - Complex.I • h.val) * h.val) *
              (1 - Complex.I • h.val)⁻¹ := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hherm.isUnit_det_one_sub_I_smul,
              Matrix.one_mul]
        _ = (1 - Complex.I • h.val)⁻¹ * (h.val * (1 - Complex.I • h.val)) *
              (1 - Complex.I • h.val)⁻¹ := by rw [hcomm_h_minus.eq]
        _ = (1 - Complex.I • h.val)⁻¹ * h.val := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc,
              Matrix.mul_nonsing_inv _ hherm.isUnit_det_one_sub_I_smul, Matrix.mul_one]
    have hcomm_h_invp : h.val * (1 + Complex.I • h.val)⁻¹ = (1 + Complex.I • h.val)⁻¹ * h.val := by
      calc h.val * (1 + Complex.I • h.val)⁻¹
          = (1 + Complex.I • h.val)⁻¹ * ((1 + Complex.I • h.val) * h.val) *
              (1 + Complex.I • h.val)⁻¹ := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1plus_det, Matrix.one_mul]
        _ = (1 + Complex.I • h.val)⁻¹ * (h.val * (1 + Complex.I • h.val)) *
              (1 + Complex.I • h.val)⁻¹ := by rw [hcomm_h_plus.eq]
        _ = (1 + Complex.I • h.val)⁻¹ * h.val := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc,
              Matrix.mul_nonsing_inv _ h1plus_det, Matrix.mul_one]
    rw [h1sub, h1sub_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul]
    have h4 : (-2 * Complex.I) * (2 * Complex.I) = (4 : ℂ) := by
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -4 * hI
    rw [h4]
    congr 1
    have hswap : (1 + Complex.I • h.val)⁻¹ * (1 - Complex.I • h.val)⁻¹ * h.val =
        h.val * ((1 + Complex.I • h.val)⁻¹ * (1 - Complex.I • h.val)⁻¹) := by
      rw [Matrix.mul_assoc, ← hcomm_h_inv, ← Matrix.mul_assoc, ← hcomm_h_invp, Matrix.mul_assoc]
    calc h.val * (1 - Complex.I • h.val)⁻¹ * ((1 + Complex.I • h.val)⁻¹ * h.val) * (1 + h.val ^ 2)
        = h.val * (((1 - Complex.I • h.val)⁻¹ * (1 + Complex.I • h.val)⁻¹) * h.val) *
            ((1 - Complex.I • h.val) * (1 + Complex.I • h.val)) := by
          rw [← hcomm_inv]; simp only [Matrix.mul_assoc]
      _ = h.val * (h.val * ((1 + Complex.I • h.val)⁻¹ * (1 - Complex.I • h.val)⁻¹)) *
            ((1 - Complex.I • h.val) * (1 + Complex.I • h.val)) := by
          rw [hinv_comm, hswap]
      _ = (h.val * h.val) *
            ((1 + Complex.I • h.val)⁻¹ * ((1 - Complex.I • h.val)⁻¹ * (1 - Complex.I • h.val)) *
              (1 + Complex.I • h.val)) := by simp only [Matrix.mul_assoc]
      _ = h.val ^ 2 := by
          rw [sq, Matrix.nonsing_inv_mul _ hherm.isUnit_det_one_sub_I_smul, Matrix.mul_one,
            Matrix.nonsing_inv_mul _ h1plus_det, Matrix.mul_one]
  have hcomb : (((θ ^ 2 + 1) / 2 : ℂ) • (1 : Matrix ι ι ℂ) +
      ((θ ^ 2 - 1) / 4 : ℂ) • ((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ))) * (1 + h.val ^ 2) =
      (θ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ) + h.val ^ 2 := by
    have hlhs : (((θ ^ 2 + 1) / 2 : ℂ) • (1 : Matrix ι ι ℂ) +
        ((θ ^ 2 - 1) / 4 : ℂ) • ((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ))) =
        ((θ ^ 2 / 4 : ℂ) • ((1 + (x : Matrix ι ι ℂ)) * (1 + star (x : Matrix ι ι ℂ)))) +
        ((1 / 4 : ℂ) • ((1 - (x : Matrix ι ι ℂ)) * (1 - star (x : Matrix ι ι ℂ)))) := by
      rw [hprod_add, hprod_sub]
      ext i j; simp; ring
    rw [hlhs, add_mul, Matrix.smul_mul, Matrix.smul_mul, h4_eq, h4h2_eq, smul_smul, smul_smul]
    have hc1 : (θ ^ 2 / 4 : ℂ) * 4 = θ ^ 2 := by ring
    have hc2 : (1 / 4 : ℂ) * 4 = 1 := by ring
    rw [hc1, hc2, one_smul]
  have hdet_comb := congrArg Matrix.det hcomb
  rw [Matrix.det_mul] at hdet_comb
  have hscale : (θ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ) + h.val ^ 2 =
      (θ ^ 2 : ℂ) • (1 + (θ⁻¹ • h).val ^ 2) := by
    have hsmul_c : (θ⁻¹ • h).val = ((θ⁻¹ : ℂ) • h.val) := by
      ext i j; simp [Complex.real_smul]
    have hval_smul : (θ⁻¹ • h).val ^ 2 = ((θ⁻¹ : ℂ) ^ 2) • h.val ^ 2 := by
      rw [hsmul_c, sq, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, ← sq]
    rw [hval_smul, smul_add, smul_smul]
    have hinv_mul : (θ : ℂ) ^ 2 * ((θ⁻¹ : ℂ) ^ 2) = 1 := by
      have hθc : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ.ne'
      field_simp
    rw [hinv_mul, one_smul]
  rw [hscale, Matrix.det_smul] at hdet_comb
  have hre_comb := congrArg Complex.re hdet_comb
  have hre_den : (1 + h.val ^ 2).det.im = 0 := by
    have hdet_eq : (1 + h.val ^ 2).det = ((‖(1 - Complex.I • h.val).det‖ ^ 2 : ℝ) : ℂ) := by
      have h2 := congrArg Matrix.det hcomm_inv
      rw [Matrix.det_mul, ← hstar_u, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
        Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow] at h2
      exact h2.symm
    rw [hdet_eq, Complex.ofReal_im]
  have hre_prod : ((((θ ^ 2 + 1) / 2 : ℂ) • (1 : Matrix ι ι ℂ) +
      ((θ ^ 2 - 1) / 4 : ℂ) • ((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ))).det *
        (1 + h.val ^ 2).det).re =
      ((((θ ^ 2 + 1) / 2 : ℂ) • (1 : Matrix ι ι ℂ) +
      ((θ ^ 2 - 1) / 4 : ℂ) • ((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ))).det.re) *
        (1 + h.val ^ 2).det.re := by
    rw [Complex.mul_re, hre_den, mul_zero, sub_zero]
  have hre_rhs : (((θ ^ 2 : ℂ) ^ Fintype.card ι) * (1 + (θ⁻¹ • h).val ^ 2).det).re =
      (θ ^ 2) ^ Fintype.card ι * (1 + (θ⁻¹ • h).val ^ 2).det.re := by
    have hpow : ((θ ^ 2 : ℂ) ^ Fintype.card ι) = (((θ ^ 2) ^ Fintype.card ι : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hpow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre_prod, hre_rhs] at hre_comb
  have hpos1 : (0 : ℝ) < (1 + h.val ^ 2).det.re :=
    lt_of_lt_of_le zero_lt_one (one_le_det_one_add_sq h)
  have hpos2 : (0 : ℝ) < (1 + (θ⁻¹ • h).val ^ 2).det.re :=
    lt_of_lt_of_le zero_lt_one (one_le_det_one_add_sq (θ⁻¹ • h))
  have hden_eq : ((((θ ^ 2 + 1) / 2 : ℂ) • (1 : Matrix ι ι ℂ) +
      ((θ ^ 2 - 1) / 4 : ℂ) • ((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ))).det.re) =
      (θ ^ 2) ^ Fintype.card ι * (1 + (θ⁻¹ • h).val ^ 2).det.re / (1 + h.val ^ 2).det.re := by
    rw [eq_div_iff hpos1.ne']
    exact hre_comb
  rw [cayleyDensity, hden_eq]
  have hpow_card : ((θ ^ 2) ^ Fintype.card ι) ^ Fintype.card ι = θ ^ (2 * Fintype.card ι ^ 2) := by
    rw [← pow_mul, ← pow_mul, sq]
  rw [div_pow, mul_pow, hpow_card]
  have hθ_ne : θ ≠ 0 := hθ.ne'
  have hN2 : θ ^ (2 * Fintype.card ι ^ 2) =
      θ ^ (Fintype.card ι ^ 2) * θ ^ (Fintype.card ι ^ 2) := by
    rw [← pow_add, two_mul]
  rw [hN2, div_pow]
  field_simp

/-- Continuity of `cayleyDensity θ` on `Matrix.unitaryGroup ι ℂ` for `θ > 0`. -/
theorem continuous_cayleyDensity {θ : ℝ} (hθ : 0 < θ) :
    Continuous (cayleyDensity (ι := ι) θ) := by
  have hdet : Continuous (fun x : Matrix.unitaryGroup ι ℂ ↦
      (((θ ^ 2 + 1) / 2 : ℂ) • (1 : Matrix ι ι ℂ) +
        ((θ ^ 2 - 1) / 4 : ℂ) • ((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ))).det.re) :=
    Complex.continuous_re.comp
      ((continuous_const.add
        ((continuous_subtype_val.add continuous_subtype_val.star).const_smul
          ((θ ^ 2 - 1) / 4 : ℂ))).matrix_det)
  have hne : ∀ x : Matrix.unitaryGroup ι ℂ,
      ((((θ ^ 2 + 1) / 2 : ℂ) • (1 : Matrix ι ι ℂ) +
        ((θ ^ 2 - 1) / 4 : ℂ) • ((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ))).det.re) ^
        Fintype.card ι ≠ 0 := by
    intro x
    rw [det_cayleyDensity_denom_eq_prod]
    refine pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
    have hj := abs_le.mp (abs_eigenvalues_add_star_le_two x j)
    have hc0 : 0 ≤ (2 + (isHermitian_add_star x).eigenvalues j) / 4 := by linarith
    have hc1 : (2 + (isHermitian_add_star x).eigenvalues j) / 4 ≤ 1 := by linarith
    have hθ2 : 0 < θ ^ 2 := sq_pos_of_pos hθ
    by_cases hcz : (2 + (isHermitian_add_star x).eigenvalues j) / 4 = 0
    · rw [hcz]; norm_num
    · have hcpos : 0 < (2 + (isHermitian_add_star x).eigenvalues j) / 4 :=
        lt_of_le_of_ne hc0 (Ne.symm hcz)
      nlinarith
  exact continuous_const.div (hdet.pow _) hne

/-- Strict positivity of `cayleyDensity θ x` for `θ > 0`. -/
theorem cayleyDensity_pos {θ : ℝ} (hθ : 0 < θ) (x : Matrix.unitaryGroup ι ℂ) :
    0 < cayleyDensity θ x := by
  rw [cayleyDensity, det_cayleyDensity_denom_eq_prod]
  refine div_pos (pow_pos hθ _) (pow_pos (Finset.prod_pos fun j _ ↦ ?_) _)
  have hj := abs_le.mp (abs_eigenvalues_add_star_le_two x j)
  have hc0 : 0 ≤ (2 + (isHermitian_add_star x).eigenvalues j) / 4 := by linarith
  have hc1 : (2 + (isHermitian_add_star x).eigenvalues j) / 4 ≤ 1 := by linarith
  have hθ2 : 0 < θ ^ 2 := sq_pos_of_pos hθ
  by_cases hcz : (2 + (isHermitian_add_star x).eigenvalues j) / 4 = 0
  · rw [hcz]; norm_num
  · have hcpos : 0 < (2 + (isHermitian_add_star x).eigenvalues j) / 4 :=
      lt_of_le_of_ne hc0 (Ne.symm hcz)
    nlinarith

/-- Nonnegativity of `cayleyDensity θ x` for `θ > 0`. -/
theorem cayleyDensity_nonneg {θ : ℝ} (hθ : 0 < θ) (x : Matrix.unitaryGroup ι ℂ) :
    0 ≤ cayleyDensity θ x :=
  (cayleyDensity_pos hθ x).le

/-- Uniform separation
`cayleyDensity (1 - δ) x - cayleyDensity (1 - δ) (-x) ≥ 1 - (1 / (1 + δ₀ / 2))^(N²)`
on the Frobenius ball `∑ i j, ‖(x - 1) i j‖² < 1 / 4` for all `δ ∈ [δ₀, 1 / 2]`. -/
theorem cayleyDensity_sub_neg_ge_of_frob_lt
    (x : Matrix.unitaryGroup ι ℂ)
    (hx : ∑ i : ι, ∑ j : ι, ‖((x : Matrix ι ι ℂ) - 1) i j‖ ^ 2 < 1 / 4)
    {δ₀ δ : ℝ} (hδ₀ : 0 < δ₀) (hδ_lo : δ₀ ≤ δ) (hδ_hi : δ ≤ 1 / 2) :
    1 - (1 / (1 + δ₀ / 2)) ^ (Fintype.card ι ^ 2) ≤
      cayleyDensity (1 - δ) x -
        cayleyDensity (1 - δ)
          ⟨-(x : Matrix ι ι ℂ), by
            rw [Matrix.mem_unitaryGroup_iff, star_neg, neg_mul, mul_neg, neg_neg]
            exact Matrix.mem_unitaryGroup_iff.mp x.2⟩ := by
  let N := Fintype.card ι
  let θ : ℝ := 1 - δ
  have hθ_lo : 1 / 2 ≤ θ := by dsimp [θ]; linarith
  have hθ_hi : θ ≤ 1 - δ₀ := by dsimp [θ]; linarith
  have hθ_pos : 0 < θ := by linarith
  have hθ_le1 : θ ≤ 1 := by linarith
  -- Bound the operator-style Rayleigh quotient of `x - 1` on any unit vector `v`.
  have hrayleigh : ∀ v : EuclideanSpace ℂ ι, ‖v‖ = 1 →
      |((inner ℂ v (WithLp.toLp 2 (((x : Matrix ι ι ℂ) - 1) *ᵥ v.ofLp))).re)| ≤ 1 / 2 := by
    intro v hv
    have hnorm_v2 : ∑ j : ι, ‖v.ofLp j‖ ^ 2 = 1 := by
      have hsq : ‖v‖ ^ 2 = ∑ j : ι, ‖v.ofLp j‖ ^ 2 := by
        simp [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      rw [← hsq, hv, one_pow]
    have hcs_row : ∀ i : ι, ‖(((x : Matrix ι ι ℂ) - 1) *ᵥ v.ofLp) i‖ ^ 2 ≤
        ∑ j : ι, ‖((x : Matrix ι ι ℂ) - 1) i j‖ ^ 2 := by
      intro i
      rw [Matrix.mulVec, dotProduct]
      have h1 : ‖∑ j : ι, ((x : Matrix ι ι ℂ) - 1) i j * v.ofLp j‖ ≤
          ∑ j : ι, ‖((x : Matrix ι ι ℂ) - 1) i j‖ * ‖v.ofLp j‖ := by
        calc ‖∑ j : ι, ((x : Matrix ι ι ℂ) - 1) i j * v.ofLp j‖
            ≤ ∑ j : ι, ‖((x : Matrix ι ι ℂ) - 1) i j * v.ofLp j‖ := norm_sum_le _ _
          _ = ∑ j : ι, ‖((x : Matrix ι ι ℂ) - 1) i j‖ * ‖v.ofLp j‖ := by simp
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j : ι ↦ ‖((x : Matrix ι ι ℂ) - 1) i j‖) (fun j : ι ↦ ‖v.ofLp j‖)
      rw [hnorm_v2, mul_one] at h2
      have hsq1 : ‖∑ j : ι, ((x : Matrix ι ι ℂ) - 1) i j * v.ofLp j‖ ^ 2 ≤
          (∑ j : ι, ‖((x : Matrix ι ι ℂ) - 1) i j‖ * ‖v.ofLp j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      exact hsq1.trans h2
    have hmv_sq : ‖WithLp.toLp 2 (((x : Matrix ι ι ℂ) - 1) *ᵥ v.ofLp)‖ ^ 2 < 1 / 4 := by
      have hsq : ‖WithLp.toLp 2 (((x : Matrix ι ι ℂ) - 1) *ᵥ v.ofLp)‖ ^ 2 =
          ∑ i : ι, ‖(((x : Matrix ι ι ℂ) - 1) *ᵥ v.ofLp) i‖ ^ 2 := by
        simp [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      rw [hsq]
      exact lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦ hcs_row i) hx
    have hmv_le : ‖WithLp.toLp 2 (((x : Matrix ι ι ℂ) - 1) *ᵥ v.ofLp)‖ ≤ 1 / 2 := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (((x : Matrix ι ι ℂ) - 1) *ᵥ v.ofLp))]
    calc |((inner ℂ v (WithLp.toLp 2 (((x : Matrix ι ι ℂ) - 1) *ᵥ v.ofLp))).re)|
        ≤ ‖inner ℂ v (WithLp.toLp 2 (((x : Matrix ι ι ℂ) - 1) *ᵥ v.ofLp))‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ‖v‖ * ‖WithLp.toLp 2 (((x : Matrix ι ι ℂ) - 1) *ᵥ v.ofLp)‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (1 / 2) := by rw [hv]; exact mul_le_mul_of_nonneg_left hmv_le zero_le_one
      _ = 1 / 2 := one_mul _
  -- Lower bound `cayleyDensity θ x ≥ 1`.
  have hge1 : 1 ≤ cayleyDensity θ x := by
    rw [cayleyDensity, det_cayleyDensity_denom_eq_prod]
    have hfac_le : ∀ j : ι,
        θ ^ 2 * ((2 + (isHermitian_add_star x).eigenvalues j) / 4) +
          (1 - (2 + (isHermitian_add_star x).eigenvalues j) / 4) ≤ θ := by
      intro j
      let hh := isHermitian_add_star x
      let v : EuclideanSpace ℂ ι := hh.eigenvectorBasis j
      have hv : ‖v‖ = 1 := hh.eigenvectorBasis.orthonormal.1 j
      have hlam_eq : hh.eigenvalues j =
          2 + 2 * (inner ℂ v (WithLp.toLp 2 (((x : Matrix ι ι ℂ) - 1) *ᵥ v.ofLp))).re := by
        have hmul := hh.mulVec_eigenvectorBasis j
        have hinn : inner ℂ v (WithLp.toLp 2 (((x : Matrix ι ι ℂ) +
          star (x : Matrix ι ι ℂ)) *ᵥ v.ofLp)) =
            (hh.eigenvalues j : ℂ) := by
          have hvec : WithLp.toLp 2 (((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ)) *ᵥ v.ofLp) =
              (hh.eigenvalues j : ℂ) • v := by
            ext i; exact congrFun hmul i
          rw [hvec, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
          simp
        have hre := congrArg Complex.re hinn
        simp only [Complex.ofReal_re] at hre
        rw [← hre]
        have hsplit : WithLp.toLp 2 (((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ)) *ᵥ v.ofLp) =
            (2 : ℂ) • v + WithLp.toLp 2 (((x : Matrix ι ι ℂ) - 1) *ᵥ v.ofLp) +
              WithLp.toLp 2 ((star (x : Matrix ι ι ℂ) - 1) *ᵥ v.ofLp) := by
          ext i
          simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
          ring
        rw [hsplit, inner_add_right, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
          hv]
        have hadj : (inner ℂ v (WithLp.toLp 2 ((star (x : Matrix ι ι ℂ) - 1) *ᵥ v.ofLp))).re =
            (inner ℂ v (WithLp.toLp 2 (((x : Matrix ι ι ℂ) - 1) *ᵥ v.ofLp))).re := by
          have hconj : inner ℂ v (WithLp.toLp 2 ((star (x : Matrix ι ι ℂ) - 1) *ᵥ v.ofLp)) =
              starRingEnd ℂ (inner ℂ v (WithLp.toLp 2 (((x : Matrix ι ι ℂ) - 1) *ᵥ v.ofLp))) := by
            rw [← inner_conj_symm]
            simp only [EuclideanSpace.inner_eq_star_dotProduct]
            rw [Matrix.star_mulVec]
            have hstar_sub : (star (x : Matrix ι ι ℂ) - 1)ᴴ = (x : Matrix ι ι ℂ) - 1 := by
              rw [← Matrix.star_eq_conjTranspose, star_sub, star_star, star_one]
            rw [hstar_sub, dotProduct_comm v.ofLp, ← Matrix.dotProduct_mulVec, dotProduct_comm]
          rw [hconj, Complex.conj_re]
        simp [hadj]
        ring
      have hlam_ge : 1 ≤ hh.eigenvalues j := by
        have hr := (abs_le.mp (hrayleigh v hv)).1
        linarith
      have hc_ge : 3 / 4 ≤ (2 + (isHermitian_add_star x).eigenvalues j) / 4 := by
        change 1 ≤ (isHermitian_add_star x).eigenvalues j at hlam_ge; linarith
      have h1 : 0 ≤ (1 - θ ^ 2) * ((2 + (isHermitian_add_star x).eigenvalues j) / 4 - 3 / 4) :=
        mul_nonneg (by nlinarith) (by linarith)
      have h2 : 0 ≤ (1 - θ) * (3 * θ - 1) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hfac_pos : ∀ j : ι,
        0 < θ ^ 2 * ((2 + (isHermitian_add_star x).eigenvalues j) / 4) +
          (1 - (2 + (isHermitian_add_star x).eigenvalues j) / 4) := fun j ↦ by
      have hj := abs_le.mp (abs_eigenvalues_add_star_le_two x j)
      have hc0 : 0 ≤ (2 + (isHermitian_add_star x).eigenvalues j) / 4 := by linarith
      have hc1 : (2 + (isHermitian_add_star x).eigenvalues j) / 4 ≤ 1 := by linarith
      have hθ2 : 0 < θ ^ 2 := sq_pos_of_pos hθ_pos
      by_cases hcz : (2 + (isHermitian_add_star x).eigenvalues j) / 4 = 0
      · rw [hcz]; norm_num
      · have hcpos := lt_of_le_of_ne hc0 (Ne.symm hcz)
        nlinarith
    have hprod_le : (∏ j : ι, (θ ^ 2 * ((2 + (isHermitian_add_star x).eigenvalues j) / 4) +
          (1 - (2 + (isHermitian_add_star x).eigenvalues j) / 4))) ^ N ≤ θ ^ (N ^ 2) := by
      have h1 : ∏ j : ι, (θ ^ 2 * ((2 + (isHermitian_add_star x).eigenvalues j) / 4) +
            (1 - (2 + (isHermitian_add_star x).eigenvalues j) / 4)) ≤ θ ^ N := by
        calc ∏ j : ι, _ ≤ ∏ _j : ι, θ :=
              Finset.prod_le_prod₀ (fun j _ ↦ (hfac_pos j).le) (fun j _ ↦ hfac_le j)
          _ = θ ^ N := by simp [N]
      calc _ ≤ (θ ^ N) ^ N := pow_le_pow_left₀ (Finset.prod_nonneg fun j _ ↦ (hfac_pos j).le) h1 N
        _ = θ ^ (N ^ 2) := by rw [← pow_mul, sq]
    have hden_pos : 0 < (∏ j : ι, (θ ^ 2 * ((2 + (isHermitian_add_star x).eigenvalues j) / 4) +
          (1 - (2 + (isHermitian_add_star x).eigenvalues j) / 4))) ^ N :=
      pow_pos (Finset.prod_pos fun j _ ↦ hfac_pos j) N
    exact (one_le_div hden_pos).mpr hprod_le
  -- Upper bound `cayleyDensity θ (-x) ≤ (1 / (1 + δ₀ / 2))^(N²)`.
  let nx : Matrix.unitaryGroup ι ℂ :=
    ⟨-(x : Matrix ι ι ℂ), by
      rw [Matrix.mem_unitaryGroup_iff, star_neg, neg_mul, mul_neg, neg_neg]
      exact Matrix.mem_unitaryGroup_iff.mp x.2⟩
  have hle_neg : cayleyDensity θ nx ≤ (1 / (1 + δ₀ / 2)) ^ (N ^ 2) := by
    rw [cayleyDensity, det_cayleyDensity_denom_eq_prod]
    have hfac_ge : ∀ j : ι,
        θ * (1 + δ₀ / 2) ≤
          θ ^ 2 * ((2 + (isHermitian_add_star nx).eigenvalues j) / 4) +
            (1 - (2 + (isHermitian_add_star nx).eigenvalues j) / 4) := by
      intro j
      let hh := isHermitian_add_star nx
      let v : EuclideanSpace ℂ ι := hh.eigenvectorBasis j
      have hv : ‖v‖ = 1 := hh.eigenvectorBasis.orthonormal.1 j
      have hlam_eq : hh.eigenvalues j =
          -2 - 2 * (inner ℂ v (WithLp.toLp 2 (((x : Matrix ι ι ℂ) - 1) *ᵥ v.ofLp))).re := by
        have hmul := hh.mulVec_eigenvectorBasis j
        have hinn : inner ℂ v (WithLp.toLp 2 (((nx : Matrix ι ι ℂ) +
          star (nx : Matrix ι ι ℂ)) *ᵥ v.ofLp)) =
            (hh.eigenvalues j : ℂ) := by
          have hvec : WithLp.toLp 2 (((nx : Matrix ι ι ℂ) + star (nx : Matrix ι ι ℂ)) *ᵥ v.ofLp) =
              (hh.eigenvalues j : ℂ) • v := by
            ext i; exact congrFun hmul i
          rw [hvec, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
          simp
        have hre := congrArg Complex.re hinn
        simp only [Complex.ofReal_re] at hre
        rw [← hre]
        have hsplit : WithLp.toLp 2 (((nx : Matrix ι ι ℂ) + star (nx : Matrix ι ι ℂ)) *ᵥ v.ofLp) =
            (-2 : ℂ) • v - WithLp.toLp 2 (((x : Matrix ι ι ℂ) - 1) *ᵥ v.ofLp) -
              WithLp.toLp 2 ((star (x : Matrix ι ι ℂ) - 1) *ᵥ v.ofLp) := by
          ext i
          simp only [nx, star_neg, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec,
            Pi.neg_apply, Pi.add_apply]
          ring
        rw [hsplit, inner_sub_right, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
          hv]
        have hadj : (inner ℂ v (WithLp.toLp 2 ((star (x : Matrix ι ι ℂ) - 1) *ᵥ v.ofLp))).re =
            (inner ℂ v (WithLp.toLp 2 (((x : Matrix ι ι ℂ) - 1) *ᵥ v.ofLp))).re := by
          have hconj : inner ℂ v (WithLp.toLp 2 ((star (x : Matrix ι ι ℂ) - 1) *ᵥ v.ofLp)) =
              starRingEnd ℂ (inner ℂ v (WithLp.toLp 2 (((x : Matrix ι ι ℂ) - 1) *ᵥ v.ofLp))) := by
            rw [← inner_conj_symm]
            simp only [EuclideanSpace.inner_eq_star_dotProduct]
            rw [Matrix.star_mulVec]
            have hstar_sub : (star (x : Matrix ι ι ℂ) - 1)ᴴ = (x : Matrix ι ι ℂ) - 1 := by
              rw [← Matrix.star_eq_conjTranspose, star_sub, star_star, star_one]
            rw [hstar_sub, dotProduct_comm v.ofLp, ← Matrix.dotProduct_mulVec, dotProduct_comm]
          rw [hconj, Complex.conj_re]
        simp [hadj]
        ring
      have hlam_le : hh.eigenvalues j ≤ -1 := by
        have hr := (abs_le.mp (hrayleigh v hv)).1
        linarith
      have hc_le : (2 + (isHermitian_add_star nx).eigenvalues j) / 4 ≤ 1 / 4 := by
        change (isHermitian_add_star nx).eigenvalues j ≤ -1 at hlam_le; linarith
      have h1 : 0 ≤ (1 - θ ^ 2) * (1 / 4 - (2 + (isHermitian_add_star nx).eigenvalues j) / 4) :=
        mul_nonneg (by nlinarith) (by linarith)
      have h2 : θ * δ₀ / 2 ≤ (1 - θ) * (3 - θ) / 4 := by nlinarith
      linarith
    have hprod_ge : (θ * (1 + δ₀ / 2)) ^ (N ^ 2) ≤
        (∏ j : ι, (θ ^ 2 * ((2 + (isHermitian_add_star nx).eigenvalues j) / 4) +
          (1 - (2 + (isHermitian_add_star nx).eigenvalues j) / 4))) ^ N := by
      have h1 : (θ * (1 + δ₀ / 2)) ^ N ≤
          ∏ j : ι, (θ ^ 2 * ((2 + (isHermitian_add_star nx).eigenvalues j) / 4) +
            (1 - (2 + (isHermitian_add_star nx).eigenvalues j) / 4)) := by
        calc (θ * (1 + δ₀ / 2)) ^ N = ∏ _j : ι, (θ * (1 + δ₀ / 2)) := by simp [N]
          _ ≤ ∏ j : ι, _ :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun j _ ↦ hfac_ge j)
      calc (θ * (1 + δ₀ / 2)) ^ (N ^ 2) = ((θ * (1 + δ₀ / 2)) ^ N) ^ N := by rw [← pow_mul, sq]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 N
    have hpos_lb : 0 < (θ * (1 + δ₀ / 2)) ^ (N ^ 2) := by positivity
    calc θ ^ (N ^ 2) / (∏ j : ι, _) ^ N
        ≤ θ ^ (N ^ 2) / (θ * (1 + δ₀ / 2)) ^ (N ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hpos_lb hprod_ge
      _ = (1 / (1 + δ₀ / 2)) ^ (N ^ 2) := by
          rw [mul_pow, ← div_div, div_self (pow_pos hθ_pos _).ne', one_div, one_div, inv_pow]
  linarith

open scoped Matrix.Norms.L2Operator in
/-- **Exact Radon–Nikodym density of `cayleyGateLaw G θ` (`arXiv:2501.18928`, Section 4.1.1)**:
for any target gate `G ∈ U(ι)` and `θ > 0`, `cayleyGateLaw G θ` is absolutely continuous with
respect to `haarUnitary ι` with smooth density `x ↦ cayleyDensity θ (G⁻¹ * x)`. -/
theorem cayleyGateLaw_eq_withDensity (G : Matrix.unitaryGroup ι ℂ) {θ : ℝ} (hθ : 0 < θ) :
    cayleyGateLaw G θ =
      (haarUnitary ι).withDensity (fun x ↦ ENNReal.ofReal (cayleyDensity θ (G⁻¹ * x))) := by
  let _ := Matrix.l2OpNormedAlgebraReal (n := ι) (𝕜 := ℂ)
  have h1 : cayleyGateLaw (1 : Matrix.unitaryGroup ι ℂ) θ =
      (haarUnitary ι).withDensity (fun x ↦ ENNReal.ofReal (cayleyDensity θ x)) := by
    let b := Module.finBasis ℝ (hermitianSubmodule ι)
    let μH : Measure (hermitianSubmodule ι) := b.addHaar
    obtain ⟨c, hc0, hctop, hsmul⟩ := toyama_measure_eq_smul_haarUnitary (μH := μH) (ι := ι)
    have hhaar : haarUnitary ι = c⁻¹ • ((μH.withDensity toyamaDensity).map cayleySub) := by
      rw [hsmul, smul_smul, ENNReal.inv_mul_cancel hc0 hctop, one_smul]
    have hmeas_cay : Measurable (cayleySub (ι := ι)) := continuous_cayleySub.measurable
    have hmeas_path : Measurable (fun H : Matrix.unitaryGroup ι ℂ ↦ cayleyGatePath 1 H θ) :=
      measurable_cayleyGatePath 1 θ
    have hmeas_cd : Measurable (fun x : Matrix.unitaryGroup ι ℂ ↦
        ENNReal.ofReal (cayleyDensity θ x)) :=
      (ENNReal.continuous_ofReal.comp (continuous_cayleyDensity hθ)).measurable
    have hmeas_td : Measurable (toyamaDensity (ι := ι)) := continuous_toyamaDensity.measurable
    have hcomp_path : (fun H ↦ cayleyGatePath 1 H θ) ∘ cayleySub =
        cayleySub ∘ (fun h : hermitianSubmodule ι ↦ θ • h) := by
      funext h
      apply Subtype.ext
      have hherm : h.val.IsHermitian := mem_hermitianSubmodule.mp h.2
      have hunit : IsUnit (1 + (cayleySub h : Matrix ι ι ℂ)).det := by
        rw [coe_cayleySub]; exact isUnit_det_one_add_cayley hherm
      simp only [Function.comp_apply, cayleyGatePath_eq, one_mul,
        cayleyPullback_of_isUnit θ (cayleySub h) hunit, coe_cayleySub, invCayley_cayley hherm]
      congr 1
    have hmap_smul_c : (c⁻¹ • (μH.withDensity toyamaDensity).map cayleySub).map
        (fun H ↦ cayleyGatePath 1 H θ) =
        c⁻¹ • ((μH.withDensity toyamaDensity).map cayleySub).map
          (fun H ↦ cayleyGatePath 1 H θ) := by
      rw [Measure.map_smul]
      exact hmeas_path.aemeasurable
    ext E hE
    rw [cayleyGateLaw_eq_map, hhaar, hmap_smul_c, Measure.map_map hmeas_path hmeas_cay,
      hcomp_path, ← Measure.map_map hmeas_cay (continuous_const_smul θ).measurable]
    have hscale_meas : (μH.withDensity toyamaDensity).map (fun h : hermitianSubmodule ι ↦ θ • h) =
        (μH.withDensity toyamaDensity).withDensity
          (fun h ↦ ENNReal.ofReal (cayleyDensity θ (cayleySub h))) := by
      ext S hS
      rw [Measure.map_apply (continuous_const_smul θ).measurable hS,
        withDensity_apply _ ((continuous_const_smul θ).measurable hS),
        withDensity_apply _ hS]
      have hmap_smul := Measure.map_addHaar_smul μH hθ.ne'
      rw [finrank_hermitianSubmodule, abs_of_pos (inv_pos.mpr (pow_pos hθ _))] at hmap_smul
      have hmeas_td_inv : Measurable (fun h' : hermitianSubmodule ι ↦ toyamaDensity (θ⁻¹ • h')) :=
        hmeas_td.comp (continuous_const_smul θ⁻¹).measurable
      have hmeas_cd_cay : Measurable (fun h : hermitianSubmodule ι ↦
          ENNReal.ofReal (cayleyDensity θ (cayleySub h))) :=
        hmeas_cd.comp hmeas_cay
      have hchange : ∫⁻ h in (θ • ·) ⁻¹' S, toyamaDensity h ∂μH =
          ∫⁻ h' in S, toyamaDensity (θ⁻¹ • h') ∂(μH.map (θ • ·)) := by
        rw [setLIntegral_map hS hmeas_td_inv (continuous_const_smul θ).measurable]
        refine setLIntegral_congr_fun ((continuous_const_smul θ).measurable hS) fun h _ ↦ ?_
        simp [inv_smul_smul₀ hθ.ne']
      rw [hchange, hmap_smul, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
      rw [← lintegral_const_mul _ hmeas_td_inv]
      rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hmeas_td hmeas_cd_cay hS]
      refine setLIntegral_congr_fun hS fun h _ ↦ ?_
      simp only [Pi.mul_apply]
      rw [cayleyDensity_cayleySub_eq hθ h, toyamaDensity_eq, toyamaDensity_eq]
      have hpos1 : (0 : ℝ) < (1 + h.val ^ 2).det.re :=
        lt_of_lt_of_le zero_lt_one (one_le_det_one_add_sq h)
      have hpos2 : (0 : ℝ) < (1 + (θ⁻¹ • h).val ^ 2).det.re :=
        lt_of_lt_of_le zero_lt_one (one_le_det_one_add_sq (θ⁻¹ • h))
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [div_pow]
      field_simp
    rw [hscale_meas, smul_apply, Measure.map_apply hmeas_cay hE,
      withDensity_apply _ (hmeas_cay hE), withDensity_apply _ hE]
    have hsmul_wd : ∫⁻ x in E, ENNReal.ofReal (cayleyDensity θ x)
        ∂(c⁻¹ • (μH.withDensity toyamaDensity).map cayleySub) =
        c⁻¹ • ∫⁻ x in E, ENNReal.ofReal (cayleyDensity θ x)
          ∂((μH.withDensity toyamaDensity).map cayleySub) := by
      rw [Measure.restrict_smul, lintegral_smul_measure]
    rw [hsmul_wd, setLIntegral_map hE hmeas_cd hmeas_cay]
  have hpathG : (fun H : Matrix.unitaryGroup ι ℂ ↦ cayleyGatePath G H θ) =
      (fun x ↦ G * x) ∘ (fun H ↦ cayleyGatePath 1 H θ) := by
    funext H; simp [cayleyGatePath_eq]
  rw [cayleyGateLaw_eq_map, hpathG, ← Measure.map_map (continuous_const_mul G).measurable
    (measurable_cayleyGatePath 1 θ), ← cayleyGateLaw_eq_map, h1]
  ext E hE
  have hmeas_G : Measurable (fun x : Matrix.unitaryGroup ι ℂ ↦ G * x) :=
    (continuous_const_mul G).measurable
  have hmeas_Ginv : Measurable (fun x : Matrix.unitaryGroup ι ℂ ↦ G⁻¹ * x) :=
    (continuous_const_mul G⁻¹).measurable
  have hmeas_cd : Measurable (fun x : Matrix.unitaryGroup ι ℂ ↦
      ENNReal.ofReal (cayleyDensity θ x)) :=
    (ENNReal.continuous_ofReal.comp (continuous_cayleyDensity hθ)).measurable
  have hmeas_cdG : Measurable (fun x : Matrix.unitaryGroup ι ℂ ↦
      ENNReal.ofReal (cayleyDensity θ (G⁻¹ * x))) := hmeas_cd.comp hmeas_Ginv
  rw [Measure.map_apply hmeas_G hE, withDensity_apply _ (hmeas_G hE), withDensity_apply _ hE]
  have hleft := Measure.IsMulLeftInvariant.map_mul_left_eq_self (μ := haarUnitary ι) G
  conv_rhs => rw [← hleft]
  rw [setLIntegral_map hE hmeas_cdG hmeas_G]
  refine setLIntegral_congr_fun (hmeas_G hE) fun x _ ↦ by simp

/-- The Haar integral of `cayleyDensity θ (G⁻¹ * x)` is `1` for every `θ > 0` and `G ∈ U(ι)`. -/
theorem integral_cayleyDensity (G : Matrix.unitaryGroup ι ℂ) {θ : ℝ} (hθ : 0 < θ) :
    ∫ x, cayleyDensity θ (G⁻¹ * x) ∂(haarUnitary ι) = 1 := by
  have huniv : (cayleyGateLaw G θ) Set.univ = 1 := measure_univ
  rw [cayleyGateLaw_eq_withDensity G hθ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at huniv
  have hcont : Continuous (fun x : Matrix.unitaryGroup ι ℂ ↦ cayleyDensity θ (G⁻¹ * x)) :=
    (continuous_cayleyDensity hθ).comp (continuous_const_mul G⁻¹)
  have hint : Integrable (fun x : Matrix.unitaryGroup ι ℂ ↦ cayleyDensity θ (G⁻¹ * x))
      (haarUnitary ι) := hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun x ↦ cayleyDensity_nonneg hθ _)
  rw [huniv] at hofReal
  exact (ENNReal.ofReal_eq_one).mp hofReal

/-- Elementary product perturbation bound: if `|u i| ≤ r` for all `i ∈ s`, then
`|∏ i ∈ s, (1 + u i) - 1| ≤ (1 + r)^|s| - 1`. -/
private theorem abs_prod_one_add_sub_one_le {α : Type*} (s : Finset α) (u : α → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hu : ∀ i ∈ s, |u i| ≤ r) :
    |∏ i ∈ s, (1 + u i) - 1| ≤ (1 + r) ^ s.card - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hsplit : (1 + u a) * ∏ i ∈ s, (1 + u i) - 1 =
        (1 + u a) * (∏ i ∈ s, (1 + u i) - 1) + u a := by ring
    rw [hsplit]
    have hua : |u a| ≤ r := hu a (Finset.mem_insert_self a s)
    have h1a : |1 + u a| ≤ 1 + r := by
      calc |1 + u a| ≤ |1| + |u a| := abs_add_le _ _
        _ ≤ 1 + r := by simpa using hua
    have hs := ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    calc |(1 + u a) * (∏ i ∈ s, (1 + u i) - 1) + u a|
        ≤ |(1 + u a) * (∏ i ∈ s, (1 + u i) - 1)| + |u a| := abs_add_le _ _
      _ = |1 + u a| * |∏ i ∈ s, (1 + u i) - 1| + |u a| := by rw [abs_mul]
      _ ≤ (1 + r) * ((1 + r) ^ s.card - 1) + r := by gcongr
      _ = (1 + r) ^ (s.card + 1) - 1 := by ring

/-- Elementary second-order product Taylor bound: if `|u i| ≤ r` for all `i ∈ s`, then
`|∏ i ∈ s, (1 + u i) - (1 + ∑ i ∈ s, u i)| ≤ (1 + r)^|s| - 1 - |s| * r`. -/
private theorem abs_prod_one_add_sub_linear_le {α : Type*} (s : Finset α) (u : α → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hu : ∀ i ∈ s, |u i| ≤ r) :
    |∏ i ∈ s, (1 + u i) - (1 + ∑ i ∈ s, u i)| ≤ (1 + r) ^ s.card - 1 - (s.card : ℝ) * r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hsplit : (1 + u a) * ∏ i ∈ s, (1 + u i) - (1 + (u a + ∑ i ∈ s, u i)) =
        (1 + u a) * (∏ i ∈ s, (1 + u i) - (1 + ∑ i ∈ s, u i)) + u a * (∑ i ∈ s, u i) := by ring
    rw [hsplit]
    have hua : |u a| ≤ r := hu a (Finset.mem_insert_self a s)
    have h1a : |1 + u a| ≤ 1 + r := by
      calc |1 + u a| ≤ |1| + |u a| := abs_add_le _ _
        _ ≤ 1 + r := by simpa using hua
    have hsum : |∑ i ∈ s, u i| ≤ (s.card : ℝ) * r := by
      calc |∑ i ∈ s, u i| ≤ ∑ i ∈ s, |u i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ s, r := Finset.sum_le_sum fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
        _ = (s.card : ℝ) * r := by simp
    have hs := ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    calc |(1 + u a) * (∏ i ∈ s, (1 + u i) - (1 + ∑ i ∈ s, u i)) + u a * ∑ i ∈ s, u i|
        ≤ |(1 + u a) * (∏ i ∈ s, (1 + u i) - (1 + ∑ i ∈ s, u i))| + |u a * ∑ i ∈ s, u i| :=
          abs_add_le _ _
      _ = |1 + u a| * |∏ i ∈ s, (1 + u i) - (1 + ∑ i ∈ s, u i)| + |u a| * |∑ i ∈ s, u i| := by
          rw [abs_mul, abs_mul]
      _ ≤ (1 + r) * ((1 + r) ^ s.card - 1 - (s.card : ℝ) * r) + r * ((s.card : ℝ) * r) := by
          gcongr
      _ = (1 + r) ^ (s.card + 1) - 1 - ((s.card + 1 : ℕ) : ℝ) * r := by
          push_cast; ring

private theorem pow_one_add_sub_one_le (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ k - 1 ≤ (k : ℝ) * (1 + r) ^ k * r := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (1 + r) ^ (k + 1) - 1 = (1 + r) * ((1 + r) ^ k - 1) + r := by ring
    rw [h1]
    have hle1 : 1 ≤ (1 + r) ^ (k + 1) := one_le_pow₀ (by linarith)
    have h2 : (1 + r) * ((1 + r) ^ k - 1) ≤ (1 + r) * ((k : ℝ) * (1 + r) ^ k * r) := by gcongr
    have h3 : r ≤ (1 + r) ^ (k + 1) * r := by simpa using mul_le_mul_of_nonneg_right hle1 hr
    calc (1 + r) * ((1 + r) ^ k - 1) + r
        ≤ (1 + r) * ((k : ℝ) * (1 + r) ^ k * r) + (1 + r) ^ (k + 1) * r := add_le_add h2 h3
      _ = ((k + 1 : ℕ) : ℝ) * (1 + r) ^ (k + 1) * r := by push_cast; ring

private theorem pow_one_add_sub_linear_le (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ k - 1 - (k : ℝ) * r ≤ (k : ℝ) ^ 2 * (1 + r) ^ k * r ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (1 + r) ^ (k + 1) - 1 - ((k + 1 : ℕ) : ℝ) * r =
        (1 + r) * ((1 + r) ^ k - 1 - (k : ℝ) * r) + (k : ℝ) * r ^ 2 := by
      push_cast; ring
    rw [h1]
    have hle1 : 1 ≤ (1 + r) ^ (k + 1) := one_le_pow₀ (by linarith)
    have h2 : (1 + r) * ((1 + r) ^ k - 1 - (k : ℝ) * r) ≤
        (1 + r) * ((k : ℝ) ^ 2 * (1 + r) ^ k * r ^ 2) := by gcongr
    have h3 : (k : ℝ) * r ^ 2 ≤ (k : ℝ) * (1 + r) ^ (k + 1) * r ^ 2 := by
      have hk : (k : ℝ) * 1 ≤ (k : ℝ) * (1 + r) ^ (k + 1) := by gcongr
      simpa using mul_le_mul_of_nonneg_right hk (sq_nonneg r)
    have hk2 : (k : ℝ) ^ 2 + (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
    calc (1 + r) * ((1 + r) ^ k - 1 - (k : ℝ) * r) + (k : ℝ) * r ^ 2
        ≤ (1 + r) * ((k : ℝ) ^ 2 * (1 + r) ^ k * r ^ 2) +
            (k : ℝ) * (1 + r) ^ (k + 1) * r ^ 2 := add_le_add h2 h3
      _ = ((k : ℝ) ^ 2 + (k : ℝ)) * (1 + r) ^ (k + 1) * r ^ 2 := by ring
      _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * (1 + r) ^ (k + 1) * r ^ 2 := by gcongr

/-- Uniform pointwise linear Lipschitz bound on `cayleyDensity (1 - δ) x` for `|δ| ≤ 1/2`. -/
theorem abs_cayleyDensity_sub_one_le (x : Matrix.unitaryGroup ι ℂ) {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    |cayleyDensity (1 - δ) x - 1| ≤
      (4 * (12 : ℝ) ^ (Fintype.card ι ^ 2) * (Fintype.card ι ^ 2 : ℝ)) * |δ| := by
  let N := Fintype.card ι
  let hh := isHermitian_add_star x
  let c : ι → ℝ := fun j ↦ (2 + hh.eigenvalues j) / 4
  have hc : ∀ j, 0 ≤ c j ∧ c j ≤ 1 := fun j ↦ by
    have hj := abs_le.mp (abs_eigenvalues_add_star_le_two x j)
    constructor <;> dsimp [c] <;> linarith
  have hθ_ge : (1 / 2 : ℝ) ≤ 1 - δ := by linarith [(abs_le.mp hδ).2]
  let Den : ℝ := (∏ j : ι, ((1 - δ) ^ 2 * c j + (1 - c j))) ^ N
  have hDen_eq : cayleyDensity (1 - δ) x = (1 - δ) ^ (N ^ 2) / Den := by
    rw [cayleyDensity, det_cayleyDensity_denom_eq_prod]
  have hDen_lb : ((1 / 4 : ℝ) ^ (N ^ 2)) ≤ Den := by
    have hfac : ∀ j : ι, (1 / 4 : ℝ) ≤ (1 - δ) ^ 2 * c j + (1 - c j) := fun j ↦ by
      have hsq : (1 / 4 : ℝ) ≤ (1 - δ) ^ 2 := by nlinarith
      nlinarith [(hc j).1, (hc j).2]
    have hprod : (1 / 4 : ℝ) ^ N ≤ ∏ j : ι, ((1 - δ) ^ 2 * c j + (1 - c j)) := by
      calc (1 / 4 : ℝ) ^ N = ∏ _j : ι, (1 / 4 : ℝ) := by simp [N]
        _ ≤ ∏ j : ι, ((1 - δ) ^ 2 * c j + (1 - c j)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j _ ↦ hfac j
    calc (1 / 4 : ℝ) ^ (N ^ 2) = ((1 / 4 : ℝ) ^ N) ^ N := by rw [← pow_mul, sq]
      _ ≤ Den := pow_le_pow_left₀ (by positivity) hprod N
  have hDen_pos : 0 < Den := lt_of_lt_of_le (by positivity) hDen_lb
  have hNum_bound : |(1 - δ) ^ (N ^ 2) - 1| ≤
      (N ^ 2 : ℝ) * (3 : ℝ) ^ (N ^ 2) * |δ| := by
    have hprod : (1 - δ) ^ (N ^ 2) = ∏ _k : Fin (N ^ 2), (1 + (-δ)) := by
      simp [sub_eq_add_neg]
    rw [hprod]
    have h1 := abs_prod_one_add_sub_one_le Finset.univ (fun _ : Fin (N ^ 2) ↦ -δ) (abs_nonneg δ)
      (fun _ _ ↦ by simp)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := pow_one_add_sub_one_le (N ^ 2) (abs_nonneg δ)
    have h3 : (1 + |δ|) ^ (N ^ 2) ≤ (3 : ℝ) ^ (N ^ 2) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    refine h1.trans (h2.trans ?_)
    have hcast : ((N ^ 2 : ℕ) : ℝ) = (N ^ 2 : ℝ) := by push_cast; rfl
    rw [hcast]
    gcongr
  have hDen_bound : |Den - 1| ≤ (N ^ 2 : ℝ) * (3 : ℝ) ^ (N ^ 2) * (3 * |δ|) := by
    let u : ι × ι → ℝ := fun p ↦ -(2 * δ - δ ^ 2) * c p.1
    have hDen_prod : Den = ∏ p : ι × ι, (1 + u p) := by
      simp only [Den, u, Fintype.prod_prod_type, Finset.prod_const, Finset.card_univ]
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ ↦ by ring
    rw [hDen_prod]
    have hu_le : ∀ p ∈ (Finset.univ : Finset (ι × ι)), |u p| ≤ 3 * |δ| := fun p _ ↦ by
      have h2 : |2 * δ - δ ^ 2| ≤ 3 * |δ| := by
        have hsq : |δ ^ 2| = |δ| * |δ| := by rw [sq, abs_mul]
        calc |2 * δ - δ ^ 2| ≤ |2 * δ| + |δ ^ 2| := abs_sub _ _
          _ = 2 * |δ| + |δ| * |δ| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hsq]
          _ ≤ 3 * |δ| := by nlinarith [abs_nonneg δ]
      calc |u p| = |-(2 * δ - δ ^ 2)| * |c p.1| := by rw [abs_mul]
        _ = |2 * δ - δ ^ 2| * c p.1 := by rw [abs_neg, abs_of_nonneg (hc p.1).1]
        _ ≤ (3 * |δ|) * 1 := mul_le_mul h2 (hc p.1).2 (hc p.1).1 (by positivity)
        _ = 3 * |δ| := mul_one _
    have h1 := abs_prod_one_add_sub_one_le Finset.univ u (by positivity) hu_le
    simp only [Finset.card_univ, Fintype.card_prod, ← sq] at h1
    have h2 := pow_one_add_sub_one_le (N ^ 2) (r := 3 * |δ|) (by positivity)
    have h3 : (1 + 3 * |δ|) ^ (N ^ 2) ≤ (3 : ℝ) ^ (N ^ 2) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    refine h1.trans (h2.trans ?_)
    have hcast : ((N ^ 2 : ℕ) : ℝ) = (N ^ 2 : ℝ) := by push_cast; rfl
    rw [hcast]
    gcongr
  rw [hDen_eq]
  have hdiff : (1 - δ) ^ (N ^ 2) / Den - 1 = ((1 - δ) ^ (N ^ 2) - 1 - (Den - 1)) / Den := by
    field_simp; ring
  rw [hdiff, abs_div, abs_of_pos hDen_pos, div_eq_mul_inv]
  have hinv_den : Den⁻¹ ≤ (4 : ℝ) ^ (N ^ 2) := by
    rw [inv_le_iff_one_le_mul₀ hDen_pos]
    calc (1 : ℝ) = (4 : ℝ) ^ (N ^ 2) * (1 / 4 : ℝ) ^ (N ^ 2) := by
          rw [← mul_pow]; norm_num
      _ ≤ (4 : ℝ) ^ (N ^ 2) * Den := by gcongr
  have hnum_tot : |(1 - δ) ^ (N ^ 2) - 1 - (Den - 1)| ≤
      4 * (3 : ℝ) ^ (N ^ 2) * (N ^ 2 : ℝ) * |δ| := by
    calc |(1 - δ) ^ (N ^ 2) - 1 - (Den - 1)|
        ≤ |(1 - δ) ^ (N ^ 2) - 1| + |Den - 1| := abs_sub _ _
      _ ≤ (N ^ 2 : ℝ) * (3 : ℝ) ^ (N ^ 2) * |δ| +
            (N ^ 2 : ℝ) * (3 : ℝ) ^ (N ^ 2) * (3 * |δ|) := add_le_add hNum_bound hDen_bound
      _ = 4 * (3 : ℝ) ^ (N ^ 2) * (N ^ 2 : ℝ) * |δ| := by ring
  have h12 : (4 : ℝ) ^ (N ^ 2) * (3 : ℝ) ^ (N ^ 2) = (12 : ℝ) ^ (N ^ 2) := by
    rw [← mul_pow]; norm_num
  calc |(1 - δ) ^ (N ^ 2) - 1 - (Den - 1)| * Den⁻¹
      ≤ (4 * (3 : ℝ) ^ (N ^ 2) * (N ^ 2 : ℝ) * |δ|) * (4 : ℝ) ^ (N ^ 2) :=
        mul_le_mul hnum_tot hinv_den (inv_nonneg.mpr hDen_pos.le) (by positivity)
    _ = 4 * ((4 : ℝ) ^ (N ^ 2) * (3 : ℝ) ^ (N ^ 2)) * (N ^ 2 : ℝ) * |δ| := by ring
    _ = 4 * (12 : ℝ) ^ (N ^ 2) * (N ^ 2 : ℝ) * |δ| := by rw [h12]

/-- Exact first-order Taylor expansion of `cayleyDensity (1 - δ) x` around `δ = 0`:
`cayleyDensity (1 - δ) x = 1 + (N / 2) * δ * Re Tr(x + x†) + O(δ²)`, uniform in `x ∈ U(ι)`. -/
theorem cayleyDensity_first_order (x : Matrix.unitaryGroup ι ℂ) {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    |cayleyDensity (1 - δ) x -
      (1 + ((Fintype.card ι : ℝ) / 2) * δ *
        (((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ)).trace.re))| ≤
      ((4 : ℝ) ^ (Fintype.card ι ^ 2) *
        (13 * (Fintype.card ι ^ 4 : ℝ) * (3 : ℝ) ^ (Fintype.card ι ^ 2) *
          (1 + (Fintype.card ι ^ 2 : ℝ)) + 3 * (Fintype.card ι ^ 4 : ℝ) +
          (Fintype.card ι ^ 2 : ℝ))) * δ ^ 2 := by
  let N := Fintype.card ι
  let hh := isHermitian_add_star x
  let c : ι → ℝ := fun j ↦ (2 + hh.eigenvalues j) / 4
  have hc : ∀ j, 0 ≤ c j ∧ c j ≤ 1 := fun j ↦ by
    have hj := abs_le.mp (abs_eigenvalues_add_star_le_two x j)
    constructor <;> dsimp [c] <;> linarith
  have hθ_ge : (1 / 2 : ℝ) ≤ 1 - δ := by linarith [(abs_le.mp hδ).2]
  let Den : ℝ := (∏ j : ι, ((1 - δ) ^ 2 * c j + (1 - c j))) ^ N
  have hDen_eq : cayleyDensity (1 - δ) x = (1 - δ) ^ (N ^ 2) / Den := by
    rw [cayleyDensity, det_cayleyDensity_denom_eq_prod]
  have hDen_lb : ((1 / 4 : ℝ) ^ (N ^ 2)) ≤ Den := by
    have hfac : ∀ j : ι, (1 / 4 : ℝ) ≤ (1 - δ) ^ 2 * c j + (1 - c j) := fun j ↦ by
      have hsq : (1 / 4 : ℝ) ≤ (1 - δ) ^ 2 := by nlinarith
      nlinarith [(hc j).1, (hc j).2]
    have hprod : (1 / 4 : ℝ) ^ N ≤ ∏ j : ι, ((1 - δ) ^ 2 * c j + (1 - c j)) := by
      calc (1 / 4 : ℝ) ^ N = ∏ _j : ι, (1 / 4 : ℝ) := by simp [N]
        _ ≤ ∏ j : ι, ((1 - δ) ^ 2 * c j + (1 - c j)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j _ ↦ hfac j
    calc (1 / 4 : ℝ) ^ (N ^ 2) = ((1 / 4 : ℝ) ^ N) ^ N := by rw [← pow_mul, sq]
      _ ≤ Den := pow_le_pow_left₀ (by positivity) hprod N
  have hDen_pos : 0 < Den := lt_of_lt_of_le (by positivity) hDen_lb
  have hinv_den : Den⁻¹ ≤ (4 : ℝ) ^ (N ^ 2) := by
    rw [inv_le_iff_one_le_mul₀ hDen_pos]
    calc (1 : ℝ) = (4 : ℝ) ^ (N ^ 2) * (1 / 4 : ℝ) ^ (N ^ 2) := by
          rw [← mul_pow]; norm_num
      _ ≤ (4 : ℝ) ^ (N ^ 2) * Den := by gcongr
  have htr_eq : (((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ)).trace.re) =
      ∑ j : ι, hh.eigenvalues j := by
    have hspec : (x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ) =
        (hh.eigenvectorUnitary : Matrix ι ι ℂ) *
          Matrix.diagonal (RCLike.ofReal ∘ hh.eigenvalues) *
          star (hh.eigenvectorUnitary : Matrix ι ι ℂ) := by
      simpa [Matrix.star_eq_conjTranspose] using hh.spectral_theorem
    have hstarU : star (hh.eigenvectorUnitary : Matrix ι ι ℂ) *
        (hh.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
      Matrix.UnitaryGroup.star_mul_self hh.eigenvectorUnitary
    conv_lhs => rw [hspec]
    rw [Matrix.trace_mul_cycle, hstarU, Matrix.one_mul, Matrix.trace_diagonal]
    simp [Complex.re_sum]
  have hsum_c : ∑ j : ι, c j = (N : ℝ) / 2 +
      (((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ)).trace.re) / 4 := by
    rw [htr_eq]
    simp only [c, add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.sum_div]
    ring
  have hsum_c_le : ∑ j : ι, c j ≤ (N : ℝ) := by
    calc ∑ j : ι, c j ≤ ∑ _j : ι, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ (hc j).2
      _ = (N : ℝ) := by simp [N]
  have hsum_c_nonneg : 0 ≤ ∑ j : ι, c j := Finset.sum_nonneg fun j _ ↦ (hc j).1
  let L : ℝ := ((N : ℝ) / 2) * δ * (((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ)).trace.re)
  have hL_abs : |L| ≤ (N ^ 2 : ℝ) * |δ| := by
    have htr_abs : |(((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ)).trace.re)| ≤ 2 * (N : ℝ) := by
      rw [htr_eq]
      calc |∑ j : ι, hh.eigenvalues j|
          ≤ ∑ j : ι, |hh.eigenvalues j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : ι, (2 : ℝ) := Finset.sum_le_sum fun j _ ↦ abs_eigenvalues_add_star_le_two x j
        _ = 2 * (N : ℝ) := by simp [N, mul_comm]
    calc |L| = |((N : ℝ) / 2) * δ| * |(((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ)).trace.re)| :=
          abs_mul _ _
      _ = ((N : ℝ) / 2) * |δ| * |(((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ)).trace.re)| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ ((N : ℝ) / 2) * |δ| * (2 * (N : ℝ)) := by gcongr
      _ = (N ^ 2 : ℝ) * |δ| := by ring
  let EN : ℝ := (1 - δ) ^ (N ^ 2) - (1 - (N ^ 2 : ℝ) * δ)
  have hEN : |EN| ≤ (N ^ 4 : ℝ) * (3 : ℝ) ^ (N ^ 2) * δ ^ 2 := by
    have hprod : (1 - δ) ^ (N ^ 2) = ∏ _k : Fin (N ^ 2), (1 + (-δ)) := by
      simp [sub_eq_add_neg]
    have hsum : ∑ _k : Fin (N ^ 2), (-δ) = -((N ^ 2 : ℝ) * δ) := by simp
    have hEN_eq : EN = (∏ _k : Fin (N ^ 2), (1 + (-δ))) - (1 + ∑ _k : Fin (N ^ 2), (-δ)) := by
      rw [← hprod, hsum]; dsimp [EN]; ring
    rw [hEN_eq]
    have h1 := abs_prod_one_add_sub_linear_le Finset.univ (fun _ : Fin (N ^ 2) ↦ -δ) (abs_nonneg δ)
      (fun _ _ ↦ by simp)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := pow_one_add_sub_linear_le (N ^ 2) (abs_nonneg δ)
    have h3 : (1 + |δ|) ^ (N ^ 2) ≤ (3 : ℝ) ^ (N ^ 2) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    refine h1.trans (h2.trans ?_)
    have hcast : ((N ^ 2 : ℕ) : ℝ) ^ 2 = (N ^ 4 : ℝ) := by push_cast; ring
    rw [hcast, sq_abs]
    gcongr
  let ED : ℝ := Den - (1 - (N ^ 2 : ℝ) * δ - L)
  have hED : |ED| ≤ (9 * (N ^ 4 : ℝ) * (3 : ℝ) ^ (N ^ 2) + (N ^ 2 : ℝ)) * δ ^ 2 := by
    let u : ι × ι → ℝ := fun p ↦ -(2 * δ - δ ^ 2) * c p.1
    have hDen_prod : Den = ∏ p : ι × ι, (1 + u p) := by
      simp only [Den, u, Fintype.prod_prod_type, Finset.prod_const, Finset.card_univ]
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ ↦ by ring
    have hu_le : ∀ p ∈ (Finset.univ : Finset (ι × ι)), |u p| ≤ 3 * |δ| := fun p _ ↦ by
      have h2 : |2 * δ - δ ^ 2| ≤ 3 * |δ| := by
        have hsq : |δ ^ 2| = |δ| * |δ| := by rw [sq, abs_mul]
        calc |2 * δ - δ ^ 2| ≤ |2 * δ| + |δ ^ 2| := abs_sub _ _
          _ = 2 * |δ| + |δ| * |δ| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hsq]
          _ ≤ 3 * |δ| := by nlinarith [abs_nonneg δ]
      calc |u p| = |-(2 * δ - δ ^ 2)| * |c p.1| := by rw [abs_mul]
        _ = |2 * δ - δ ^ 2| * c p.1 := by rw [abs_neg, abs_of_nonneg (hc p.1).1]
        _ ≤ (3 * |δ|) * 1 := mul_le_mul h2 (hc p.1).2 (hc p.1).1 (by positivity)
        _ = 3 * |δ| := mul_one _
    have hsum_u : ∑ p : ι × ι, u p = -((N ^ 2 : ℝ) * δ) - L + δ ^ 2 * (N : ℝ) * ∑ j : ι, c j := by
      simp only [u, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, hsum_c]
      dsimp [L]
      ring
    have hED_split : ED = (∏ p : ι × ι, (1 + u p) - (1 + ∑ p : ι × ι, u p)) +
        δ ^ 2 * (N : ℝ) * ∑ j : ι, c j := by
      rw [← hDen_prod, hsum_u]; dsimp [ED]; ring
    rw [hED_split]
    have h1 := abs_prod_one_add_sub_linear_le Finset.univ u (by positivity) hu_le
    simp only [Finset.card_univ, Fintype.card_prod, ← sq] at h1
    have h2 := pow_one_add_sub_linear_le (N ^ 2) (r := 3 * |δ|) (by positivity)
    have h3 : (1 + 3 * |δ|) ^ (N ^ 2) ≤ (3 : ℝ) ^ (N ^ 2) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hterm1 : |∏ p : ι × ι, (1 + u p) - (1 + ∑ p : ι × ι, u p)| ≤
        9 * (N ^ 4 : ℝ) * (3 : ℝ) ^ (N ^ 2) * δ ^ 2 := by
      refine h1.trans (h2.trans ?_)
      have hcast : ((N ^ 2 : ℕ) : ℝ) ^ 2 = (N ^ 4 : ℝ) := by push_cast; ring
      rw [hcast]
      have hsq3 : (3 * |δ|) ^ 2 = 9 * δ ^ 2 := by rw [mul_pow, sq_abs]; ring
      rw [hsq3]
      calc (N ^ 4 : ℝ) * (1 + 3 * |δ|) ^ (N ^ 2) * (9 * δ ^ 2)
          ≤ (N ^ 4 : ℝ) * (3 : ℝ) ^ (N ^ 2) * (9 * δ ^ 2) := by gcongr
        _ = 9 * (N ^ 4 : ℝ) * (3 : ℝ) ^ (N ^ 2) * δ ^ 2 := by ring
    have hterm2 : |δ ^ 2 * (N : ℝ) * ∑ j : ι, c j| ≤ (N ^ 2 : ℝ) * δ ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      calc δ ^ 2 * (N : ℝ) * ∑ j : ι, c j
          ≤ δ ^ 2 * (N : ℝ) * (N : ℝ) := by gcongr
        _ = (N ^ 2 : ℝ) * δ ^ 2 := by ring
    calc |∏ p : ι × ι, (1 + u p) - (1 + ∑ p : ι × ι, u p) + δ ^ 2 * (N : ℝ) * ∑ j : ι, c j|
        ≤ |∏ p : ι × ι, (1 + u p) - (1 + ∑ p : ι × ι, u p)| + |δ ^ 2 * (N : ℝ) * ∑ j : ι, c j| :=
          abs_add_le _ _
      _ ≤ 9 * (N ^ 4 : ℝ) * (3 : ℝ) ^ (N ^ 2) * δ ^ 2 + (N ^ 2 : ℝ) * δ ^ 2 :=
          add_le_add hterm1 hterm2
      _ = (9 * (N ^ 4 : ℝ) * (3 : ℝ) ^ (N ^ 2) + (N ^ 2 : ℝ)) * δ ^ 2 := by ring
  rw [hDen_eq]
  have hnum_id : (1 - δ) ^ (N ^ 2) / Den - (1 + L) =
      (EN - ED * (1 + L) + ((N ^ 2 : ℝ) * δ + L) * L) / Den := by
    have h1 : (1 - δ) ^ (N ^ 2) = 1 - (N ^ 2 : ℝ) * δ + EN := by dsimp [EN]; ring
    have h2 : Den = 1 - (N ^ 2 : ℝ) * δ - L + ED := by dsimp [ED]; ring
    field_simp
    rw [h1, h2]
    ring
  rw [hnum_id, abs_div, abs_of_pos hDen_pos, div_eq_mul_inv]
  have h1L : |1 + L| ≤ 1 + (N ^ 2 : ℝ) := by
    calc |1 + L| ≤ |1| + |L| := abs_add_le _ _
      _ ≤ 1 + (N ^ 2 : ℝ) * |δ| := by simpa using hL_abs
      _ ≤ 1 + (N ^ 2 : ℝ) := by nlinarith [hδ]
  have hquad : |((N ^ 2 : ℝ) * δ + L) * L| ≤ 2 * (N ^ 4 : ℝ) * δ ^ 2 := by
    rw [abs_mul]
    have hA : |(N ^ 2 : ℝ) * δ + L| ≤ 2 * (N ^ 2 : ℝ) * |δ| := by
      calc |(N ^ 2 : ℝ) * δ + L| ≤ |(N ^ 2 : ℝ) * δ| + |L| := abs_add_le _ _
        _ = (N ^ 2 : ℝ) * |δ| + |L| := by rw [abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ (N ^ 2 : ℝ) * |δ| + (N ^ 2 : ℝ) * |δ| := by gcongr
        _ = 2 * (N ^ 2 : ℝ) * |δ| := by ring
    calc |(N ^ 2 : ℝ) * δ + L| * |L|
        ≤ (2 * (N ^ 2 : ℝ) * |δ|) * ((N ^ 2 : ℝ) * |δ|) :=
          mul_le_mul hA hL_abs (abs_nonneg _) (by positivity)
      _ = 2 * (N ^ 4 : ℝ) * |δ| ^ 2 := by ring
      _ = 2 * (N ^ 4 : ℝ) * δ ^ 2 := by rw [sq_abs]
  have hnum_le : |EN - ED * (1 + L) + ((N ^ 2 : ℝ) * δ + L) * L| ≤
      (13 * (N ^ 4 : ℝ) * (3 : ℝ) ^ (N ^ 2) * (1 + (N ^ 2 : ℝ)) +
        3 * (N ^ 4 : ℝ) + (N ^ 2 : ℝ)) * δ ^ 2 := by
    have hEDL : |ED * (1 + L)| ≤
        (9 * (N ^ 4 : ℝ) * (3 : ℝ) ^ (N ^ 2) + (N ^ 2 : ℝ)) * (1 + (N ^ 2 : ℝ)) * δ ^ 2 := by
      rw [abs_mul]
      calc |ED| * |1 + L|
          ≤ ((9 * (N ^ 4 : ℝ) * (3 : ℝ) ^ (N ^ 2) + (N ^ 2 : ℝ)) * δ ^ 2) * (1 + (N ^ 2 : ℝ)) :=
            mul_le_mul hED h1L (abs_nonneg _) (by positivity)
        _ = (9 * (N ^ 4 : ℝ) * (3 : ℝ) ^ (N ^ 2) + (N ^ 2 : ℝ)) * (1 + (N ^ 2 : ℝ)) * δ ^ 2 := by
            ring
    have htri : |EN - ED * (1 + L) + ((N ^ 2 : ℝ) * δ + L) * L| ≤
        |EN| + |ED * (1 + L)| + |((N ^ 2 : ℝ) * δ + L) * L| := by
      calc |EN - ED * (1 + L) + ((N ^ 2 : ℝ) * δ + L) * L|
          ≤ |EN - ED * (1 + L)| + |((N ^ 2 : ℝ) * δ + L) * L| := abs_add_le _ _
        _ ≤ |EN| + |ED * (1 + L)| + |((N ^ 2 : ℝ) * δ + L) * L| := by gcongr; exact abs_sub _ _
    have h1N2 : (1 : ℝ) ≤ 1 + (N ^ 2 : ℝ) := by linarith [sq_nonneg (N : ℝ)]
    have hEN' : |EN| ≤ (N ^ 4 : ℝ) * (3 : ℝ) ^ (N ^ 2) * (1 + (N ^ 2 : ℝ)) * δ ^ 2 := by
      calc |EN| ≤ (N ^ 4 : ℝ) * (3 : ℝ) ^ (N ^ 2) * δ ^ 2 := hEN
        _ = (N ^ 4 : ℝ) * (3 : ℝ) ^ (N ^ 2) * 1 * δ ^ 2 := by ring
        _ ≤ (N ^ 4 : ℝ) * (3 : ℝ) ^ (N ^ 2) * (1 + (N ^ 2 : ℝ)) * δ ^ 2 := by gcongr
    have hnonneg : (0 : ℝ) ≤ 3 * (N ^ 4 : ℝ) * (3 : ℝ) ^ (N ^ 2) * (1 + (N ^ 2 : ℝ)) * δ ^ 2 := by
      positivity
    have hsum_le : |EN| + |ED * (1 + L)| + |((N ^ 2 : ℝ) * δ + L) * L| ≤
        (N ^ 4 : ℝ) * (3 : ℝ) ^ (N ^ 2) * (1 + (N ^ 2 : ℝ)) * δ ^ 2 +
        (9 * (N ^ 4 : ℝ) * (3 : ℝ) ^ (N ^ 2) + (N ^ 2 : ℝ)) * (1 + (N ^ 2 : ℝ)) * δ ^ 2 +
        2 * (N ^ 4 : ℝ) * δ ^ 2 := add_le_add (add_le_add hEN' hEDL) hquad
    refine htri.trans (hsum_le.trans ?_)
    linarith
  calc |EN - ED * (1 + L) + ((N ^ 2 : ℝ) * δ + L) * L| * Den⁻¹
      ≤ ((13 * (N ^ 4 : ℝ) * (3 : ℝ) ^ (N ^ 2) * (1 + (N ^ 2 : ℝ)) +
          3 * (N ^ 4 : ℝ) + (N ^ 2 : ℝ)) * δ ^ 2) * (4 : ℝ) ^ (N ^ 2) :=
        mul_le_mul hnum_le hinv_den (inv_nonneg.mpr hDen_pos.le) (by positivity)
    _ = (4 : ℝ) ^ (N ^ 2) * (13 * (N ^ 4 : ℝ) * (3 : ℝ) ^ (N ^ 2) * (1 + (N ^ 2 : ℝ)) +
          3 * (N ^ 4 : ℝ) + (N ^ 2 : ℝ)) * δ ^ 2 := by ring

end CayleyDensity

end Papers.arxiv_2501_18928
