module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nian Shao, "A structural bound for cluster
   robustness of randomized small-block Lanczos", arXiv:2507.10144 (v2),
   https://arxiv.org/abs/2507.10144. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix

import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Wishart.Congruence

/-!
# Gaussian Matrix Tails and Orthogonal Block Splitting

This module formalizes Gaussian matrix tail bounds and orthogonal eigenbasis block-splitting
lemmas under standard Lean axioms, supporting the cluster-robustness analysis of randomized
small-block Lanczos (`arXiv_new.tex`, `arXiv:2507.10144v2`,
Sections 2.3 and 3.1):

1. **Absolute continuity with respect to Lebesgue `volume`**:
   `stdGaussianMatrix m n ≪ volume` and its `d`-fold product law
   `Measure.pi fun _ : Fin d ↦ stdGaussianMatrix b b ≪ volume`, transferring Lebesgue-almost
   everywhere generic nonsingularity statements to standard Gaussian matrix ensembles.
2. **Upper spectral norm tail**:
   for `b : ℕ` and `0 < δ`,
   `(stdGaussianMatrix b b).real {G | 2 * √b + √(2 * log (2 / δ)) < ‖G‖} ≤ δ`
   via `measureReal_opNorm_mul_mul_stdGaussianMatrix_gt_le`.
3. **Inverse spectral norm tail**:
   for `1 ≤ b` and `(G * Gᵀ).PosDef`, `IsUnit G` and
   `‖G⁻¹‖ = (√(wishartMinEigenvalue (gramSym G)))⁻¹`; combined with the `p = 0` Householder
   smallest-eigenvalue marginal formula (`lintegral_minEigenvalue_nonsingularWishartMeasure_eq`) and
   Gamma log-convexity (`√2 * Γ((b + 1) / 2) / Γ(b / 2) ≤ √b`), this yields
   `(stdGaussianMatrix b b).real {G | ¬ IsUnit G ∨ √b / δ < ‖G⁻¹‖} ≤ δ` for all `1 ≤ b`, `0 < δ`.
4. **Orthogonal eigenbasis block splitting and union-bound tail**:
   for `m * b = n` and orthogonal `U` (`Uᵀ * U = 1`), `blockSlice U hmb Ω i` slices `Uᵀ * Ω`
   into `m` i.i.d. `stdGaussianMatrix b b` blocks, which are almost surely all invertible, and a
   union bound yields the repaired `c_Ω^2` tail bound with failure probability `≤ 3 * δ ≤ 4 * δ`.
5. **Non-vacuity witnesses**:
   explicit `b = 1` tail checks and a non-diagonal `n = 4, b = 2, m = 2` block-partition witness.

## Main declarations

* `stdGaussianMatrix_absolutelyContinuous_volume`, `ae_of_volume_ae_stdGaussianMatrix`,
  `pi_stdGaussianMatrix_absolutelyContinuous_volume`,
  `ae_of_volume_ae_pi_stdGaussianMatrix`.
* `measureReal_l2OpNorm_gt_stdGaussianMatrix_le`.
* `l2OpNorm_inv_eq_inv_sqrt_wishartMinEigenvalue`,
  `measureReal_not_isUnit_or_l2OpNorm_inv_gt_stdGaussianMatrix_le`.
* `blockSlice`, `blockSlice_def`, `measurePreserving_blockSlice_stdGaussianMatrix`,
  `measurePreserving_blockSlice_eval_stdGaussianMatrix`, `ae_isUnit_stdGaussianMatrix`,
  `ae_isUnit_blockSlice_stdGaussianMatrix`, `blockConditionFactor`, `blockConditionFactor_def`,
  `blockConditionFactor_eq_sup'`, `measureReal_blockSlice_union_tail_le`,
  `measureReal_not_isUnit_or_blockConditionFactor_sq_gt_le`,
  `measureReal_blockConditionFactor_sq_gt_le`.
* `gaussianMatrixTails_witness_finOne`, `gaussianMatrixTails_witness_blockSlice`.

## Source correspondence

* `arXiv_new.tex` (`arXiv:2507.10144v2`):
  * Section 2.3 (`\label{prop:nonsingular}`, lines 360–390):
    `ae_of_volume_ae_pi_stdGaussianMatrix`.
  * Section 3.1 (`\label{thm:sb}`, lines 738–795):
    `measureReal_l2OpNorm_gt_stdGaussianMatrix_le`,
    `measureReal_not_isUnit_or_l2OpNorm_inv_gt_stdGaussianMatrix_le`,
    `blockSlice`, `measurePreserving_blockSlice_stdGaussianMatrix`,
    `ae_isUnit_blockSlice_stdGaussianMatrix`, `blockConditionFactor`,
    `measureReal_blockSlice_union_tail_le`,
    `measureReal_not_isUnit_or_blockConditionFactor_sq_gt_le`,
    `measureReal_blockConditionFactor_sq_gt_le`.

## Formalization Notes

* In `arXiv_new.tex` (`\label{thm:sb}`, Section 3.1):
  1. Line 790 states `2\sqrt{b} + \sqrt{2\log(\delta/2)}` instead of
     `2\sqrt{b} + \sqrt{2\log(2/\delta)}` for the upper spectral-norm tail.
  2. Line 783 omits the fourth power on `(2\sqrt{b} + \sqrt{2\log(2(m-d)/\delta)})^4` in the
     upper bound on `c_\Omega^2`.
  Both statements are formalized here with the repaired expressions (`2 / \delta` inside the
  logarithm and the fourth power on the spectral-norm factor, under `1 \le d < m`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_10144

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder NNReal
open TauCeti.Probability

/-! ### 1. Absolute continuity of `stdGaussianMatrix` with respect to Lebesgue `volume` -/

section AbsoluteContinuity

private lemma measurePreserving_ofPairFn_volume (m n : ℕ) :
    MeasurePreserving (fun x : Fin m × Fin n → ℝ ↦ Matrix.of fun i j ↦ x (i, j))
      (volume : Measure (Fin m × Fin n → ℝ))
      (volume : Measure (Matrix (Fin m) (Fin n) ℝ)) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin m × Fin n ↦ ℝ)
        (Equiv.sigmaEquivProd (Fin m) (Fin n))).symm
      (volume : Measure (Fin m × Fin n → ℝ))
      (Measure.pi fun _ : (Σ _ : Fin m, Fin n) ↦ (volume : Measure ℝ)) := by
    rw [MeasureTheory.volume_pi]
    exact (measurePreserving_piCongrLeft
      (fun _ : Fin m × Fin n ↦ (volume : Measure ℝ))
      (Equiv.sigmaEquivProd (Fin m) (Fin n))).symm
      (MeasurableEquiv.piCongrLeft (fun _ : Fin m × Fin n ↦ ℝ)
        (Equiv.sigmaEquivProd (Fin m) (Fin n)))
  have h2 := TauCeti.measurePreserving_piCurry
    (fun (_ : Fin m) (_ : Fin n) ↦ (volume : Measure ℝ))
  have h3 := Matrix.volume_preserving_ofMeasurableEquiv (Fin m) (Fin n) ℝ
  have hcomp := h3.comp (h2.comp h1)
  refine hcomp.congr (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  ext i j
  simp only [Function.comp_apply, Matrix.ofMeasurableEquiv_apply, Matrix.of_apply,
    MeasurableEquiv.piCurry_apply, Sigma.curry]
  exact Equiv.piCongrLeft_symm_apply (fun _ : Fin m × Fin n ↦ ℝ)
    (Equiv.sigmaEquivProd (Fin m) (Fin n)) x ⟨i, j⟩

/-- The standard real Gaussian `m × n` matrix law is absolutely continuous with respect to
entrywise Lebesgue `volume`. -/
theorem stdGaussianMatrix_absolutelyContinuous_volume (m n : ℕ) :
    stdGaussianMatrix m n ≪ (volume : Measure (Matrix (Fin m) (Fin n) ℝ)) := by
  let f : (Fin m × Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ := fun x ↦ Matrix.of fun i j ↦ x (i, j)
  have hf_meas : Measurable f := by
    change Measurable fun x : Fin m × Fin n → ℝ ↦ Matrix.of fun i j ↦ x (i, j)
    fun_prop
  have hac_pi : Measure.pi (fun _ : Fin m × Fin n ↦ gaussianReal 0 1) ≪
      (volume : Measure (Fin m × Fin n → ℝ)) := by
    rw [MeasureTheory.volume_pi]
    exact Measure.AbsolutelyContinuous.pi fun _ ↦ gaussianReal_absolutelyContinuous 0 one_ne_zero
  have hmap := hac_pi.map hf_meas
  rw [(measurePreserving_of_pi_stdGaussianMatrix m n).map_eq,
    (measurePreserving_ofPairFn_volume m n).map_eq] at hmap
  exact hmap

/-- Any property that holds Lebesgue-almost everywhere on `Matrix (Fin m) (Fin n) ℝ` holds
almost surely under `stdGaussianMatrix m n`. -/
theorem ae_of_volume_ae_stdGaussianMatrix {m n : ℕ} {P : Matrix (Fin m) (Fin n) ℝ → Prop}
    (hP : ∀ᵐ G : Matrix (Fin m) (Fin n) ℝ ∂volume, P G) :
    ∀ᵐ G ∂(stdGaussianMatrix m n), P G :=
  (stdGaussianMatrix_absolutelyContinuous_volume m n).ae_le hP

/-- The product law of `d` independent `b × b` standard Gaussian matrices is absolutely continuous
with respect to Lebesgue `volume` on `Fin d → Matrix (Fin b) (Fin b) ℝ`. -/
theorem pi_stdGaussianMatrix_absolutelyContinuous_volume (d b : ℕ) :
    (Measure.pi fun _ : Fin d ↦ stdGaussianMatrix b b) ≪
      (volume : Measure (Fin d → Matrix (Fin b) (Fin b) ℝ)) := by
  rw [MeasureTheory.volume_pi]
  exact Measure.AbsolutelyContinuous.pi fun _ ↦ stdGaussianMatrix_absolutelyContinuous_volume b b

/-- Any property that holds Lebesgue-almost everywhere on `Fin d → Matrix (Fin b) (Fin b) ℝ`
holds almost surely under `Measure.pi fun _ : Fin d ↦ stdGaussianMatrix b b`. -/
theorem ae_of_volume_ae_pi_stdGaussianMatrix {d b : ℕ}
    {P : (Fin d → Matrix (Fin b) (Fin b) ℝ) → Prop}
    (hP : ∀ᵐ Ω : Fin d → Matrix (Fin b) (Fin b) ℝ ∂volume, P Ω) :
    ∀ᵐ Ω ∂(Measure.pi fun _ : Fin d ↦ stdGaussianMatrix b b), P Ω :=
  (pi_stdGaussianMatrix_absolutelyContinuous_volume d b).ae_le hP

end AbsoluteContinuity

/-! ### 2. Upper spectral norm tail for standard Gaussian matrices -/

section UpperSpectralTail

private lemma measurable_l2OpNorm (m n : ℕ) :
    Measurable (fun M : Matrix (Fin m) (Fin n) ℝ ↦ ‖M‖) := by
  let L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  have hcont : Continuous fun M : Matrix (Fin m) (Fin n) ℝ ↦ ‖L M‖ :=
    continuous_norm.comp (LinearMap.continuous_of_finiteDimensional L)
  have heq : (fun M : Matrix (Fin m) (Fin n) ℝ ↦ ‖M‖) = fun M ↦ ‖L M‖ :=
    funext fun M ↦ Matrix.l2_opNorm_def M
  rw [heq]
  exact hcont.measurable

private lemma measurable_det (b : ℕ) :
    Measurable (fun G : Matrix (Fin b) (Fin b) ℝ ↦ G.det) := by
  have heq : (fun G : Matrix (Fin b) (Fin b) ℝ ↦ G.det) =
      fun G ↦ ∑ σ : Equiv.Perm (Fin b), Equiv.Perm.sign σ • ∏ i : Fin b, G (σ i) i :=
    funext fun G ↦ Matrix.det_apply G
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
  exact (Finset.measurable_prod Finset.univ fun i _ ↦
    Matrix.measurable_apply (i := σ i) (j := i)).const_smul (Equiv.Perm.sign σ)

private lemma l2OpNorm_one_of_pos {b : ℕ} (hb : 1 ≤ b) :
    ‖(1 : Matrix (Fin b) (Fin b) ℝ)‖ = 1 := by
  have hne : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  simp [Pi.norm_def, Finset.sup_const Finset.univ_nonempty]

/-- **Upper spectral norm tail for square standard Gaussian matrices**: for all `b : ℕ` and
`0 < δ`, `(stdGaussianMatrix b b).real {G | 2 * √b + √(2 * log (2 / δ)) < ‖G‖} ≤ δ`. -/
theorem measureReal_l2OpNorm_gt_stdGaussianMatrix_le (b : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (stdGaussianMatrix b b).real
        {G : Matrix (Fin b) (Fin b) ℝ |
          2 * Real.sqrt b + Real.sqrt (2 * Real.log (2 / δ)) < ‖G‖} ≤ δ := by
  by_cases h2 : 2 ≤ δ
  · exact measureReal_le_one.trans (by linarith)
  · have hδ2 : δ < 2 := lt_of_not_ge h2
    have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ).mpr hδ2)
    set u : ℝ := Real.sqrt (2 * Real.log (2 / δ))
    have hu : 0 ≤ u := Real.sqrt_nonneg _
    by_cases hb0 : b = 0
    · subst hb0
      have hempty : {G : Matrix (Fin 0) (Fin 0) ℝ |
          2 * Real.sqrt ((0 : ℕ) : ℝ) + u < ‖G‖} = ∅ := by
        ext G
        have hG0 : ‖G‖ = 0 := by
          rw [Matrix.l2_opNorm_def]
          have hz : (Matrix.toEuclideanLin (m := Fin 0) (n := Fin 0) (𝕜 := ℝ)).trans
              LinearMap.toContinuousLinearMap G = 0 := by
            ext v i
            exact Fin.elim0 i
          rw [hz, norm_zero]
        simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_add, mem_ofPred_eq,
          mem_empty_iff_false, iff_false, not_lt, hG0]
        exact hu
      rw [hempty, measureReal_empty]
      exact hδ.le
    · have hb : 1 ≤ b := Nat.pos_of_ne_zero hb0
      have h1_norm : ‖(1 : Matrix (Fin b) (Fin b) ℝ).toEuclideanLin.toContinuousLinearMap‖ = 1 := by
        change ‖(1 : Matrix (Fin b) (Fin b) ℝ)‖ = 1
        exact l2OpNorm_one_of_pos hb
      have h1_tr : ((1 : Matrix (Fin b) (Fin b) ℝ)ᵀ * 1).trace = (b : ℝ) := by
        simp [Matrix.trace]
      have htail := measureReal_opNorm_mul_mul_stdGaussianMatrix_gt_le
        (1 : Matrix (Fin b) (Fin b) ℝ) (1 : Matrix (Fin b) (Fin b) ℝ) hu
      have hset : {G : Matrix (Fin b) (Fin b) ℝ | 2 * Real.sqrt b + u < ‖G‖} =
          {G : Matrix (Fin b) (Fin b) ℝ |
            ‖(1 : Matrix (Fin b) (Fin b) ℝ).toEuclideanLin.toContinuousLinearMap‖ *
                Real.sqrt ((1 : Matrix (Fin b) (Fin b) ℝ)ᵀ * 1).trace +
              Real.sqrt ((1 : Matrix (Fin b) (Fin b) ℝ)ᵀ * 1).trace *
                ‖(1 : Matrix (Fin b) (Fin b) ℝ).toEuclideanLin.toContinuousLinearMap‖ +
              u * ‖(1 : Matrix (Fin b) (Fin b) ℝ).toEuclideanLin.toContinuousLinearMap‖ *
                ‖(1 : Matrix (Fin b) (Fin b) ℝ).toEuclideanLin.toContinuousLinearMap‖ <
              ‖((1 : Matrix (Fin b) (Fin b) ℝ) * G * 1).toEuclideanLin.toContinuousLinearMap‖} := by
        ext G
        simp only [mem_ofPred_eq]
        rw [h1_norm, h1_tr, Matrix.one_mul, Matrix.mul_one]
        change 2 * Real.sqrt b + u < ‖G‖ ↔ 1 * Real.sqrt b + Real.sqrt b * 1 + u * 1 * 1 < ‖G‖
        ring_nf
      have hexp_eq : Real.exp (-u ^ 2 / 2) = δ / 2 := by
        have hsq : u ^ 2 = 2 * Real.log (2 / δ) := Real.sq_sqrt (by positivity)
        rw [hsq, show -(2 * Real.log (2 / δ)) / 2 = -Real.log (2 / δ) by ring,
          ← Real.log_inv (2 / δ), inv_div, Real.exp_log (by positivity)]
      rw [hset]
      exact htail.trans (by rw [hexp_eq]; linarith)

end UpperSpectralTail

/-! ### 3. Inverse spectral norm tail via `p = 0` Householder Wishart marginal -/

section InverseSpectralTail

/-- If `1 ≤ b` and `G * Gᵀ` is positive definite, then `G` is invertible (`IsUnit G`) and
`‖G⁻¹‖ = (√(wishartMinEigenvalue (gramSym G)))⁻¹`. -/
theorem l2OpNorm_inv_eq_inv_sqrt_wishartMinEigenvalue {b : ℕ} (hb : 1 ≤ b)
    {G : Matrix (Fin b) (Fin b) ℝ} (hG : (G * Gᵀ).PosDef) :
    IsUnit G ∧ ‖G⁻¹‖ = (Real.sqrt (wishartMinEigenvalue (gramSym G)))⁻¹ := by
  have hdet_pos : 0 < (G * Gᵀ).det := hG.det_pos
  have hdet_sq : (G * Gᵀ).det = G.det * G.det := by
    rw [Matrix.det_mul, Matrix.det_transpose]
  have hG_det_ne : G.det ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hdet_sq
    linarith
  have hG_unit : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).mpr (isUnit_iff_ne_zero.mpr hG_det_ne)
  refine ⟨hG_unit, ?_⟩
  let S : Matrix (Fin b) (Fin b) ℝ := CFC.sqrt (G * Gᵀ)⁻¹
  have hG_sym : (gramSym G : Matrix (Fin b) (Fin b) ℝ).PosDef := by
    simpa only [coe_gramSym] using hG
  have hS_cfc : ‖S.toEuclideanLin.toContinuousLinearMap‖ =
      (Real.sqrt (wishartMinEigenvalue (gramSym G)))⁻¹ := by
    simpa only [coe_gramSym] using l2_opNorm_cfcSqrt_inv_eq hb (W := gramSym G) hG_sym
  have hS_symm : Sᵀ = S := by
    have hH : S.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (G * Gᵀ)⁻¹)).isHermitian
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hH.eq
  have hSS : Sᴴ * S = (G * Gᵀ)⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hS_symm]
    exact CFC.sqrt_mul_sqrt_self (G * Gᵀ)⁻¹ hG.inv.posSemidef.nonneg
  have hGGinv : (G⁻¹)ᴴ * G⁻¹ = (G * Gᵀ)⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv]
    refine (Matrix.inv_eq_right_inv ?_).symm
    have hGu : IsUnit G.det := isUnit_iff_ne_zero.mpr hG_det_ne
    have hGTu : IsUnit (Gᵀ).det := by rwa [Matrix.det_transpose]
    calc (G * Gᵀ) * ((Gᵀ)⁻¹ * G⁻¹)
        = G * (Gᵀ * (Gᵀ)⁻¹) * G⁻¹ := by simp only [Matrix.mul_assoc]
      _ = G * 1 * G⁻¹ := by rw [Matrix.mul_nonsing_inv _ hGTu]
      _ = G * G⁻¹ := by rw [Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv _ hGu
  have hnorm_sq : ‖G⁻¹‖ * ‖G⁻¹‖ = ‖S‖ * ‖S‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self G⁻¹, hGGinv, ← hSS,
      Matrix.l2_opNorm_conjTranspose_mul_self S]
  have hnorm_eq : ‖G⁻¹‖ = ‖S‖ := by
    nlinarith [norm_nonneg G⁻¹, norm_nonneg S]
  rw [hnorm_eq, Matrix.l2_opNorm_def]
  exact hS_cfc

private lemma gamma_add_half_le_sqrt_mul {a : ℝ} (ha : 0 < a) :
    Real.Gamma (a + 1 / 2) ≤ Real.sqrt a * Real.Gamma a := by
  have hconv := Real.convexOn_log_Gamma.2 (Set.mem_Ioi.mpr ha)
    (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < a + 1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  rw [show (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (a + 1) = a + 1 / 2 by simp only [smul_eq_mul]; ring]
    at hconv
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  rw [show (1 / 2 : ℝ) * Real.log (Real.Gamma a) + (1 / 2 : ℝ) * Real.log (Real.Gamma (a + 1)) =
      Real.log (Real.sqrt a * Real.Gamma a) by
    rw [Real.Gamma_add_one ha.ne', Real.log_mul ha.ne' hGa.ne',
      Real.log_mul (Real.sqrt_pos.mpr ha).ne' hGa.ne', Real.log_sqrt ha.le]
    ring] at hconv
  have hexp := Real.exp_le_exp.mpr hconv
  rwa [Real.exp_log (Real.Gamma_pos_of_pos (by linarith)),
    Real.exp_log (mul_pos (Real.sqrt_pos.mpr ha) hGa)] at hexp

private lemma det_sub_smul_div_det_le_one {m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)}
    (hB : (B : Matrix (Fin m) (Fin m) ℝ).PosDef)
    (hBlam : ((B : Matrix (Fin m) (Fin m) ℝ) - lam • 1).PosDef) :
    ((B : Matrix (Fin m) (Fin m) ℝ) - lam • 1).det /
      (B : Matrix (Fin m) (Fin m) ℝ).det ≤ 1 := by
  let hH := selfAdjoint.isHermitian_coe B
  let U : Matrix (Fin m) (Fin m) ℝ := (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  let β : Fin m → ℝ := hH.eigenvalues
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
  have hspec : (B : Matrix (Fin m) (Fin m) ℝ) = U * Matrix.diagonal β * Uᴴ := by
    simpa [U, β, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hBsub : (B : Matrix (Fin m) (Fin m) ℝ) - lam • 1 =
      U * Matrix.diagonal (fun i ↦ β i - lam) * Uᴴ := by
    have h1 : lam • (1 : Matrix (Fin m) (Fin m) ℝ) =
        U * Matrix.diagonal (fun _ ↦ lam) * Uᴴ := by
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    rw [hspec, h1, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  have hβ_gt : ∀ i, lam < β i := fun i ↦ by
    let v : Fin m → ℝ := ⇑(hH.eigenvectorBasis i)
    have hv1 : dotProduct v v = 1 := by
      rw [show dotProduct v v = ∑ j, (hH.eigenvectorBasis i j) ^ 2 by simp [dotProduct, sq, v],
        ← EuclideanSpace.real_norm_sq_eq, hH.eigenvectorBasis.orthonormal.1 i, one_pow]
    have hv0 : v ≠ 0 := fun h0 ↦ by rw [h0, dotProduct_zero] at hv1; norm_num at hv1
    have hpos := hBlam.dotProduct_mulVec_pos hv0
    have hBv : dotProduct v ((B : Matrix (Fin m) (Fin m) ℝ) *ᵥ v) = β i := by
      simpa [β, v] using (hH.eigenvalues_eq i).symm
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hBv, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, hv1, smul_eq_mul, mul_one] at hpos
    linarith
  have hdetU : U.det * Uᴴ.det = 1 := by rw [← Matrix.det_mul, hUU, Matrix.det_one]
  have hdet_B : (B : Matrix (Fin m) (Fin m) ℝ).det = ∏ i, β i := by
    rw [hspec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    linear_combination (∏ i, β i) * hdetU
  have hdet_sub : ((B : Matrix (Fin m) (Fin m) ℝ) - lam • 1).det = ∏ i, (β i - lam) := by
    rw [hBsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    linear_combination (∏ i, (β i - lam)) * hdetU
  refine (div_le_one hB.det_pos).mpr ?_
  rw [hdet_sub, hdet_B]
  exact Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr (hβ_gt i).le)
    fun i _ ↦ by linarith

private lemma measure_minEigenvalue_lt_nonsingularWishartMeasure_p0_le (m : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    nonsingularWishartMeasure ((m + 1 : ℕ) : ℝ) (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
        {W | wishartMinEigenvalue W < ε} ≤
      ENNReal.ofReal (Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ε) := by
  have hcast : ((m + 1 : ℕ) : ℝ) = ((m : ℝ) + 1 + (0 : ℕ)) := by push_cast; ring
  have hμ_eq : nonsingularWishartMeasure (((m : ℝ) + 1 + (0 : ℕ)))
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {W | wishartMinEigenvalue W < ε} =
      ∫⁻ W : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ),
        (Set.Iio ε).indicator (fun _ ↦ (1 : ℝ≥0∞)) (wishartMinEigenvalue W)
        ∂nonsingularWishartMeasure ((m + 1 + (0 : ℕ) : ℝ)) 1 := by
    change nonsingularWishartMeasure _ 1 (wishartMinEigenvalue ⁻¹' Set.Iio ε) = _
    rw [← lintegral_indicator_one (measurableSet_Iio.preimage (measurable_wishartMinEigenvalue _))]
    exact lintegral_congr fun W ↦ by by_cases h : wishartMinEigenvalue W < ε <;> simp [h]
  conv_lhs => rw [hcast, hμ_eq]
  rw [lintegral_minEigenvalue_nonsingularWishartMeasure_eq (p := 0)
      (measurable_const.indicator measurableSet_Iio)]
  have hn2 : (m : ℝ) - 1 < ((m + 1 + (0 : ℕ) : ℝ) + 1) := by linarith
  have hprob : IsProbabilityMeasure
      (nonsingularWishartMeasure ((m + 1 + (0 : ℕ) : ℝ) + 1) (1 : Matrix (Fin m) (Fin m) ℝ)) :=
    isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one hn2
  have hinner_le : ∀ lam ∈ Set.Ioi (0 : ℝ),
      ∫⁻ B in {B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
          ((B : Matrix (Fin m) (Fin m) ℝ) - lam • 1).PosDef},
        ENNReal.ofReal (((B : Matrix (Fin m) (Fin m) ℝ) - lam • 1).det /
          (B : Matrix (Fin m) (Fin m) ℝ).det)
        ∂(nonsingularWishartMeasure ((m + 1 + (0 : ℕ) : ℝ) + 1) 1) ≤ 1 := by
    intro lam (hlam : 0 < lam)
    have hms : MeasurableSet {B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        ((B : Matrix (Fin m) (Fin m) ℝ) - lam • 1).PosDef} :=
      ((TauCeti.isOpen_posDefMatrix m).preimage
        (continuous_id.sub (continuous_const : Continuous fun _ ↦
          lam • (⟨1, Matrix.isHermitian_one⟩ :
            selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ))))).measurableSet
    calc _ ≤ ∫⁻ _B in {B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
            ((B : Matrix (Fin m) (Fin m) ℝ) - lam • 1).PosDef}, (1 : ℝ≥0∞)
            ∂(nonsingularWishartMeasure ((m + 1 + (0 : ℕ) : ℝ) + 1) 1) := by
          refine setLIntegral_mono_ae' hms ?_
          filter_upwards [ae_posDef_nonsingularWishartMeasure _ _] with B hB hBlam
          exact (ENNReal.ofReal_le_ofReal (det_sub_smul_div_det_le_one hlam hB hBlam)).trans_eq
            ENNReal.ofReal_one
      _ ≤ 1 := by rw [setLIntegral_const, one_mul]; exact prob_le_one
  have hlam_bound : ∫⁻ lam in Set.Ioi (0 : ℝ),
        (Set.Iio ε).indicator (fun _ ↦ (1 : ℝ≥0∞)) lam *
          ENNReal.ofReal (lam ^ ((((0 : ℕ) : ℝ) - 1) / 2) * Real.exp (-lam / 2)) *
          ∫⁻ B in {B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
              ((B : Matrix (Fin m) (Fin m) ℝ) - lam • 1).PosDef},
            ENNReal.ofReal (((B : Matrix (Fin m) (Fin m) ℝ) - lam • 1).det /
              (B : Matrix (Fin m) (Fin m) ℝ).det)
            ∂(nonsingularWishartMeasure ((m + 1 + (0 : ℕ) : ℝ) + 1) 1) ≤
      ENNReal.ofReal (2 * Real.sqrt ε) := by
    calc _ ≤ ∫⁻ lam in Set.Ioi (0 : ℝ),
            (Set.Iio ε).indicator (fun lam ↦ ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1))) lam := by
          refine setLIntegral_mono' measurableSet_Ioi fun lam (hlam : 0 < lam) ↦ ?_
          by_cases hlt : lam < ε
          · simp only [Set.indicator_of_mem (Set.mem_Iio.mpr hlt), one_mul]
            calc _ ≤ ENNReal.ofReal (lam ^ ((((0 : ℕ) : ℝ) - 1) / 2) *
                    Real.exp (-lam / 2)) * 1 := by
                  gcongr; exact hinner_le lam hlam
              _ ≤ ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1)) := by
                  rw [mul_one, show (((0 : ℕ) : ℝ) - 1) / 2 = (1 / 2 : ℝ) - 1 by norm_num]
                  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right
                    (Real.rpow_nonneg hlam.le _) (Real.exp_le_one_iff.mpr (by linarith)))
          · simp [Set.indicator_of_notMem (fun h ↦ hlt (Set.mem_Iio.mp h))]
      _ = ∫⁻ lam in Set.Ioo (0 : ℝ) ε, ENNReal.ofReal (lam ^ ((1 / 2 : ℝ) - 1)) := by
          rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
            show Set.Iio ε ∩ Set.Ioi (0 : ℝ) = Set.Ioo 0 ε by ext x; simp [and_comm]]
      _ = ENNReal.ofReal (2 * Real.sqrt ε) := by
          rw [setLIntegral_congr Ioo_ae_eq_Ioc]
          have hint : IntegrableOn (fun x : ℝ ↦ x ^ ((1 / 2 : ℝ) - 1)) (Set.Ioc 0 ε) volume :=
            (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < (1 / 2 : ℝ) - 1)).1
          have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 ε)] fun x : ℝ ↦ x ^ ((1 / 2 : ℝ) - 1) :=
            (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ Real.rpow_nonneg hx.1.le _
          rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
            ← intervalIntegral.integral_of_le hε.le,
            integral_rpow (Or.inl (by norm_num)),
            Real.zero_rpow (by norm_num : (1 / 2 : ℝ) - 1 + 1 ≠ 0), sub_zero,
            show (1 / 2 : ℝ) - 1 + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
          congr 1; ring
  have hGamma_ratio : (2 : ℝ) ^ ((((0 : ℕ) : ℝ) - 1) / 2) *
        Real.Gamma (((m + 1 + (0 : ℕ) : ℝ) + 1) / 2) /
        (Real.Gamma ((m + 1 : ℝ) / 2) * Real.Gamma (((0 : ℕ) : ℝ) + 1)) * (2 * Real.sqrt ε) ≤
      Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ε := by
    have ha : (0 : ℝ) < (m + 1 : ℝ) / 2 := by positivity
    have hGa : 0 < Real.Gamma ((m + 1 : ℝ) / 2) := Real.Gamma_pos_of_pos ha
    have hG_half := gamma_add_half_le_sqrt_mul ha
    have hpow2 : (2 : ℝ) ^ ((((0 : ℕ) : ℝ) - 1) / 2) * 2 = Real.sqrt 2 := by
      rw [show (((0 : ℕ) : ℝ) - 1) / 2 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg two_pos.le,
        ← Real.sqrt_eq_rpow, inv_mul_eq_div, div_eq_iff (Real.sqrt_pos.mpr two_pos).ne',
        Real.mul_self_sqrt two_pos.le]
    have hG1 : Real.Gamma (((0 : ℕ) : ℝ) + 1) = 1 := by simp
    have hG_arg : ((m + 1 + (0 : ℕ) : ℝ) + 1) / 2 = (m + 1 : ℝ) / 2 + 1 / 2 := by ring
    rw [hG1, mul_one, hG_arg]
    have hcoeff : (2 : ℝ) ^ ((((0 : ℕ) : ℝ) - 1) / 2) *
          Real.Gamma ((m + 1 : ℝ) / 2 + 1 / 2) / Real.Gamma ((m + 1 : ℝ) / 2) * 2 ≤
        Real.sqrt ((m + 1 : ℕ) : ℝ) := by
      calc (2 : ℝ) ^ ((((0 : ℕ) : ℝ) - 1) / 2) *
              Real.Gamma ((m + 1 : ℝ) / 2 + 1 / 2) / Real.Gamma ((m + 1 : ℝ) / 2) * 2
          = ((2 : ℝ) ^ ((((0 : ℕ) : ℝ) - 1) / 2) * 2) *
              (Real.Gamma ((m + 1 : ℝ) / 2 + 1 / 2) / Real.Gamma ((m + 1 : ℝ) / 2)) := by ring
        _ ≤ Real.sqrt 2 * (Real.sqrt ((m + 1 : ℝ) / 2) * Real.Gamma ((m + 1 : ℝ) / 2) /
              Real.Gamma ((m + 1 : ℝ) / 2)) := by
            rw [hpow2]
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hG_half hGa.le) (Real.sqrt_nonneg 2)
        _ = Real.sqrt 2 * Real.sqrt ((m + 1 : ℝ) / 2) := by
            rw [mul_div_cancel_right₀ _ hGa.ne']
        _ = Real.sqrt ((m + 1 : ℕ) : ℝ) := by
            rw [← Real.sqrt_mul two_pos.le]; push_cast; ring_nf
    calc (2 : ℝ) ^ ((((0 : ℕ) : ℝ) - 1) / 2) * Real.Gamma ((m + 1 : ℝ) / 2 + 1 / 2) /
            Real.Gamma ((m + 1 : ℝ) / 2) * (2 * Real.sqrt ε)
        = ((2 : ℝ) ^ ((((0 : ℕ) : ℝ) - 1) / 2) * Real.Gamma ((m + 1 : ℝ) / 2 + 1 / 2) /
            Real.Gamma ((m + 1 : ℝ) / 2) * 2) * Real.sqrt ε := by ring
      _ ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ε :=
          mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg ε)
  calc _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((((0 : ℕ) : ℝ) - 1) / 2) *
            Real.Gamma (((m + 1 + (0 : ℕ) : ℝ) + 1) / 2) /
            (Real.Gamma ((m + 1 : ℝ) / 2) * Real.Gamma (((0 : ℕ) : ℝ) + 1))) *
          ENNReal.ofReal (2 * Real.sqrt ε) := by gcongr
    _ = ENNReal.ofReal ((2 : ℝ) ^ ((((0 : ℕ) : ℝ) - 1) / 2) *
          Real.Gamma (((m + 1 + (0 : ℕ) : ℝ) + 1) / 2) /
          (Real.Gamma ((m + 1 : ℝ) / 2) * Real.Gamma (((0 : ℕ) : ℝ) + 1)) *
          (2 * Real.sqrt ε)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ε) :=
        ENNReal.ofReal_le_ofReal hGamma_ratio

/-- **Inverse spectral norm tail for square standard Gaussian matrices**: for all `1 ≤ b` and
`0 < δ`, `(stdGaussianMatrix b b).real {G | ¬ IsUnit G ∨ √b / δ < ‖G⁻¹‖} ≤ δ`. -/
theorem measureReal_not_isUnit_or_l2OpNorm_inv_gt_stdGaussianMatrix_le {b : ℕ} (hb : 1 ≤ b)
    {δ : ℝ} (hδ : 0 < δ) :
    (stdGaussianMatrix b b).real
        {G : Matrix (Fin b) (Fin b) ℝ | ¬ IsUnit G ∨ Real.sqrt b / δ < ‖G⁻¹‖} ≤ δ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hb
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  set ε : ℝ := δ ^ 2 / ((m + 1 : ℕ) : ℝ)
  have hε : 0 < ε := div_pos (sq_pos_of_pos hδ) hm_pos
  let B_pd : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := {G | ¬ (G * Gᵀ).PosDef}
  let B_eig : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :=
    gramSym ⁻¹' {W | wishartMinEigenvalue W < ε}
  have hsub : {G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ |
        ¬ IsUnit G ∨ Real.sqrt ((m + 1 : ℕ) : ℝ) / δ < ‖G⁻¹‖} ⊆ B_pd ∪ B_eig := by
    intro G hG
    by_cases hpd : (G * Gᵀ).PosDef
    · right
      obtain ⟨hunit, hnorm⟩ := l2OpNorm_inv_eq_inv_sqrt_wishartMinEigenvalue hb hpd
      have hgt : Real.sqrt ((m + 1 : ℕ) : ℝ) / δ <
          (Real.sqrt (wishartMinEigenvalue (gramSym G)))⁻¹ := by
        rcases hG with hnot | hgt
        · exact absurd hunit hnot
        · rwa [← hnorm]
      have hmin_pos : 0 < wishartMinEigenvalue (gramSym G) :=
        wishartMinEigenvalue_pos (by simpa only [coe_gramSym] using hpd)
      have hsqrt_pos : 0 < Real.sqrt (wishartMinEigenvalue (gramSym G)) :=
        Real.sqrt_pos.mpr hmin_pos
      have hdiv_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) / δ :=
        div_pos (Real.sqrt_pos.mpr hm_pos) hδ
      have hinv : Real.sqrt (wishartMinEigenvalue (gramSym G)) <
          (Real.sqrt ((m + 1 : ℕ) : ℝ) / δ)⁻¹ :=
        (lt_inv_comm₀ hdiv_pos hsqrt_pos).mp hgt
      have hsq : wishartMinEigenvalue (gramSym G) <
          ((Real.sqrt ((m + 1 : ℕ) : ℝ) / δ)⁻¹) ^ 2 := by
        have hpow := pow_lt_pow_left₀ hinv hsqrt_pos.le two_ne_zero
        rwa [Real.sq_sqrt hmin_pos.le] at hpow
      have heq : ((Real.sqrt ((m + 1 : ℕ) : ℝ) / δ)⁻¹) ^ 2 = ε := by
        rw [inv_div, div_pow, Real.sq_sqrt hm_pos.le]
      rwa [mem_preimage, mem_ofPred_eq, ← heq]
    · exact Or.inl hpd
  have hpd_zero : (stdGaussianMatrix (m + 1) (m + 1)).real B_pd = 0 := by
    have h0 : stdGaussianMatrix (m + 1) (m + 1) B_pd = 0 :=
      ae_iff.mp (ae_posDef_mul_transpose_stdGaussianMatrix (k := m + 1) (n := m + 1) le_rfl)
    rw [Measure.real, h0, ENNReal.toReal_zero]
  have heig_le : (stdGaussianMatrix (m + 1) (m + 1)).real B_eig ≤ δ := by
    have hms : MeasurableSet
        {W : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) |
          wishartMinEigenvalue W < ε} :=
      measurableSet_lt (measurable_wishartMinEigenvalue (m + 1)) measurable_const
    have hmap := map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure
      (k := m + 1) (n := m + 1) le_rfl
    have hmeas_eq : (stdGaussianMatrix (m + 1) (m + 1)).real B_eig =
        (nonsingularWishartMeasure ((m + 1 : ℕ) : ℝ)
          (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)).real {W | wishartMinEigenvalue W < ε} := by
      simp only [B_eig, Measure.real, ← Measure.map_apply (measurable_gramSym (m + 1) (m + 1)) hms,
        hmap]
    rw [hmeas_eq, Measure.real]
    have hbound := measure_minEigenvalue_lt_nonsingularWishartMeasure_p0_le m hε
    have htoR : (nonsingularWishartMeasure ((m + 1 : ℕ) : ℝ)
          (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
          {W | wishartMinEigenvalue W < ε}).toReal ≤
        Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ε :=
      ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)
        ENNReal.ofReal_ne_top).mpr hbound).trans_eq (ENNReal.toReal_ofReal (by positivity))
    refine htoR.trans_eq ?_
    rw [show ε = δ ^ 2 / ((m + 1 : ℕ) : ℝ) from rfl, Real.sqrt_div (sq_nonneg δ),
      Real.sqrt_sq hδ.le, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hm_pos).ne']
  calc (stdGaussianMatrix (m + 1) (m + 1)).real _
      ≤ (stdGaussianMatrix (m + 1) (m + 1)).real (B_pd ∪ B_eig) := measureReal_mono hsub
    _ ≤ (stdGaussianMatrix (m + 1) (m + 1)).real B_pd +
          (stdGaussianMatrix (m + 1) (m + 1)).real B_eig := measureReal_union_le _ _
    _ ≤ 0 + δ := add_le_add hpd_zero.le heig_le
    _ = δ := zero_add δ

end InverseSpectralTail

/-! ### 4. Orthogonal eigenbasis block splitting and union-bound tail -/

section BlockSplitting

/-- The `i`-th `b × b` row block of `Uᵀ * Ω` (with rows indexed via
`finProdFinEquiv.trans (finCongr hmb)`), where `U` is `n × n` and `m * b = n`. -/
def blockSlice {m b n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (hmb : m * b = n)
    (Ω : Matrix (Fin n) (Fin b) ℝ) (i : Fin m) : Matrix (Fin b) (Fin b) ℝ :=
  Matrix.of fun r c ↦ (Uᵀ * Ω) ((finProdFinEquiv.trans (finCongr hmb)) (i, r)) c

/-- Definitional unfolding of `blockSlice`. -/
theorem blockSlice_def {m b n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (hmb : m * b = n)
    (Ω : Matrix (Fin n) (Fin b) ℝ) (i : Fin m) :
    blockSlice U hmb Ω i =
      Matrix.of fun r c ↦ (Uᵀ * Ω) ((finProdFinEquiv.trans (finCongr hmb)) (i, r)) c := by rfl

/-- Entry evaluation of `blockSlice`. -/
@[simp, grind =]
theorem blockSlice_apply {m b n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (hmb : m * b = n)
    (Ω : Matrix (Fin n) (Fin b) ℝ) (i : Fin m) (r c : Fin b) :
    blockSlice U hmb Ω i r c =
      (Uᵀ * Ω) ((finProdFinEquiv.trans (finCongr hmb)) (i, r)) c := by rfl

/-- `blockSlice U hmb` is measurable. -/
@[fun_prop]
theorem measurable_blockSlice {m b n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (hmb : m * b = n) :
    Measurable (blockSlice U hmb) := by
  refine measurable_pi_iff.mpr fun i ↦ Measurable.of_eval_matrix _ fun r c ↦ ?_
  simp only [blockSlice_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_const.mul (Matrix.measurable_apply (i := k) (j := c))

/-- **Orthogonal eigenbasis block splitting of `stdGaussianMatrix n b`**: if `m * b = n` and
`Uᵀ * U = 1`, then `blockSlice U hmb` pushes `stdGaussianMatrix n b` forward to the product law of
`m` independent `stdGaussianMatrix b b` blocks. -/
theorem measurePreserving_blockSlice_stdGaussianMatrix {m b n : ℕ} (hmb : m * b = n)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) :
    MeasurePreserving (blockSlice U hmb) (stdGaussianMatrix n b)
      (Measure.pi fun _ : Fin m ↦ stdGaussianMatrix b b) := by
  let e : Fin m × Fin b ≃ Fin n := finProdFinEquiv.trans (finCongr hmb)
  let φ : (Σ _ : Fin m, Fin b × Fin b) ≃ Fin n × Fin b :=
    (Equiv.sigmaEquivProd (Fin m) (Fin b × Fin b)).trans
      ((Equiv.prodAssoc (Fin m) (Fin b) (Fin b)).symm.trans (e.prodCongr (Equiv.refl (Fin b))))
  have h1 := measurePreserving_transpose_mul_stdGaussianMatrix (n := b) hU
  have h2 := measurePreserving_entry_stdGaussianMatrix n b
  have h3 := (measurePreserving_piCongrLeft (fun _ : Fin n × Fin b ↦ gaussianReal 0 1) φ).symm
    (MeasurableEquiv.piCongrLeft _ φ)
  have h4 := TauCeti.measurePreserving_piCurry
    (fun (_ : Fin m) (_ : Fin b × Fin b) ↦ gaussianReal 0 1)
  have h5 := MeasureTheory.measurePreserving_pi
    (fun _ : Fin m ↦ Measure.pi fun _ : Fin b × Fin b ↦ gaussianReal 0 1)
    (fun _ : Fin m ↦ stdGaussianMatrix b b)
    (fun _ ↦ measurePreserving_of_pi_stdGaussianMatrix b b)
  have hcomp := h5.comp (h4.comp (h3.comp (h2.comp h1)))
  refine hcomp.congr (measurable_blockSlice U hmb) (ae_of_all _ fun Ω ↦ ?_)
  funext i
  ext r c
  simp only [Function.comp_apply, blockSlice_apply, Matrix.of_apply,
    MeasurableEquiv.piCurry_apply, Sigma.curry]
  change _ = (Uᵀ * Ω) (e (i, r)) c
  rw [show (MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin b ↦ ℝ) φ).symm
      (fun p : Fin n × Fin b ↦ (Uᵀ * Ω) p.1 p.2) ⟨i, (r, c)⟩ =
      (Uᵀ * Ω) (φ ⟨i, (r, c)⟩).1 (φ ⟨i, (r, c)⟩).2 from
    Equiv.piCongrLeft_symm_apply (fun _ : Fin n × Fin b ↦ ℝ) φ _ _]
  rfl

/-- Each individual block `blockSlice U hmb Ω k` has law `stdGaussianMatrix b b` whenever
`m * b = n` and `Uᵀ * U = 1`. -/
theorem measurePreserving_blockSlice_eval_stdGaussianMatrix {m b n : ℕ} (hmb : m * b = n)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) (k : Fin m) :
    MeasurePreserving (fun Ω ↦ blockSlice U hmb Ω k) (stdGaussianMatrix n b)
      (stdGaussianMatrix b b) :=
  (measurePreserving_eval (fun _ : Fin m ↦ stdGaussianMatrix b b) k).comp
    (measurePreserving_blockSlice_stdGaussianMatrix hmb hU)

/-- A square standard Gaussian matrix is almost surely invertible (`IsUnit`). -/
theorem ae_isUnit_stdGaussianMatrix (b : ℕ) :
    ∀ᵐ G ∂(stdGaussianMatrix b b), IsUnit G := by
  filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix (k := b) (n := b) le_rfl] with G hG
  have hdet_sq : (G * Gᵀ).det = G.det * G.det := by
    rw [Matrix.det_mul, Matrix.det_transpose]
  have hG_det_ne : G.det ≠ 0 := fun h0 ↦ by
    have hpos := hG.det_pos
    rw [h0, mul_zero] at hdet_sq
    linarith
  exact (Matrix.isUnit_iff_isUnit_det G).mpr (isUnit_iff_ne_zero.mpr hG_det_ne)

/-- Under `stdGaussianMatrix n b`, all `m` blocks `blockSlice U hmb Ω i` are almost surely
invertible (`IsUnit`). -/
theorem ae_isUnit_blockSlice_stdGaussianMatrix {m b n : ℕ} (hmb : m * b = n)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) :
    ∀ᵐ Ω ∂(stdGaussianMatrix n b), ∀ i : Fin m, IsUnit (blockSlice U hmb Ω i) :=
  ae_all_iff.mpr fun i ↦
    (measurePreserving_blockSlice_eval_stdGaussianMatrix hmb hU i).quasiMeasurePreserving.ae
      (ae_isUnit_stdGaussianMatrix b)

/-- The random block-conditioning factor `c_Ω`:
`√(d * n - b * d²) · max_{i < d} ‖Ω_i⁻¹‖ · max_{d ≤ j < m} ‖Ω_j‖ · max_{d ≤ j < m} (‖Ω_j‖ ‖Ω_j⁻¹‖)`,
where `Ω_i = blockSlice U hmb Ω i`. -/
def blockConditionFactor {m b n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (hmb : m * b = n)
    (d : ℕ) (Ω : Matrix (Fin n) (Fin b) ℝ) : ℝ :=
  Real.sqrt ((d : ℝ) * n - b * d ^ 2) *
    (((Finset.univ.filter fun i : Fin m ↦ i.1 < d).sup fun i ↦
        ‖(blockSlice U hmb Ω i)⁻¹‖₊ : ℝ≥0) : ℝ) *
    (((Finset.univ.filter fun j : Fin m ↦ d ≤ j.1).sup fun j ↦
        ‖blockSlice U hmb Ω j‖₊ : ℝ≥0) : ℝ) *
    (((Finset.univ.filter fun j : Fin m ↦ d ≤ j.1).sup fun j ↦
        ‖blockSlice U hmb Ω j‖₊ * ‖(blockSlice U hmb Ω j)⁻¹‖₊ : ℝ≥0) : ℝ)

/-- Definitional unfolding of `blockConditionFactor`. -/
theorem blockConditionFactor_def {m b n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (hmb : m * b = n)
    (d : ℕ) (Ω : Matrix (Fin n) (Fin b) ℝ) :
    blockConditionFactor U hmb d Ω =
      Real.sqrt ((d : ℝ) * n - b * d ^ 2) *
        (((Finset.univ.filter fun i : Fin m ↦ i.1 < d).sup fun i ↦
            ‖(blockSlice U hmb Ω i)⁻¹‖₊ : ℝ≥0) : ℝ) *
        (((Finset.univ.filter fun j : Fin m ↦ d ≤ j.1).sup fun j ↦
            ‖blockSlice U hmb Ω j‖₊ : ℝ≥0) : ℝ) *
        (((Finset.univ.filter fun j : Fin m ↦ d ≤ j.1).sup fun j ↦
            ‖blockSlice U hmb Ω j‖₊ * ‖(blockSlice U hmb Ω j)⁻¹‖₊ : ℝ≥0) : ℝ) := by rfl

/-- `blockConditionFactor` is always nonnegative. -/
theorem blockConditionFactor_nonneg {m b n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (hmb : m * b = n)
    (d : ℕ) (Ω : Matrix (Fin n) (Fin b) ℝ) :
    0 ≤ blockConditionFactor U hmb d Ω := by
  rw [blockConditionFactor_def]
  positivity

private lemma coe_finset_sup_nnnorm_eq_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ≥0) :
    ((s.sup f : ℝ≥0) : ℝ) = s.sup' hs (fun i ↦ (f i : ℝ)) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup s hs f
    rw [hmax]
    exact Finset.le_sup' (fun i ↦ (f i : ℝ)) hi
  · refine Finset.sup'_le hs _ fun i hi ↦ ?_
    exact NNReal.coe_le_coe.mpr (Finset.le_sup hi)

/-- For `1 ≤ d < m`, `blockConditionFactor` agrees with the `Finset.sup'` expression in `ℝ`. -/
theorem blockConditionFactor_eq_sup' {m b n d : ℕ} (hd : 1 ≤ d) (hdm : d < m)
    (U : Matrix (Fin n) (Fin n) ℝ) (hmb : m * b = n) (Ω : Matrix (Fin n) (Fin b) ℝ) :
    blockConditionFactor U hmb d Ω =
      Real.sqrt ((d : ℝ) * n - b * d ^ 2) *
        ((Finset.univ.filter fun i : Fin m ↦ i.1 < d).sup'
          ⟨⟨0, Nat.lt_trans (Nat.pos_of_ne_zero (by omega)) hdm⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
          fun i ↦ ‖(blockSlice U hmb Ω i)⁻¹‖) *
        ((Finset.univ.filter fun j : Fin m ↦ d ≤ j.1).sup'
          ⟨⟨d, hdm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
          fun j ↦ ‖blockSlice U hmb Ω j‖) *
        ((Finset.univ.filter fun j : Fin m ↦ d ≤ j.1).sup'
          ⟨⟨d, hdm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
          fun j ↦ ‖blockSlice U hmb Ω j‖ * ‖(blockSlice U hmb Ω j)⁻¹‖) := by
  have hhead : (Finset.univ.filter fun i : Fin m ↦ i.1 < d).Nonempty :=
    ⟨⟨0, Nat.lt_trans (Nat.pos_of_ne_zero (by omega)) hdm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
  have htail : (Finset.univ.filter fun j : Fin m ↦ d ≤ j.1).Nonempty :=
    ⟨⟨d, hdm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  rw [blockConditionFactor_def,
    coe_finset_sup_nnnorm_eq_sup' _ hhead,
    coe_finset_sup_nnnorm_eq_sup' _ htail,
    coe_finset_sup_nnnorm_eq_sup' _ htail]
  rfl

private lemma measurable_finset_sup_nnreal {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (f : ι → α → ℝ≥0) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x ↦ (s.sup (fun i ↦ f i x) : ℝ≥0)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [measurable_const]
  | @insert a s _ ih =>
    simp_rw [Finset.sup_insert]
    exact (hf a).sup ih

/-- `blockConditionFactor U hmb d` is measurable. -/
@[fun_prop]
theorem measurable_blockConditionFactor {m b n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hmb : m * b = n) (d : ℕ) :
    Measurable (blockConditionFactor U hmb d) := by
  have hslice_norm (i : Fin m) :
      Measurable (fun Ω : Matrix (Fin n) (Fin b) ℝ ↦ ‖blockSlice U hmb Ω i‖₊) := by
    have heq : (fun Ω : Matrix (Fin n) (Fin b) ℝ ↦ ‖blockSlice U hmb Ω i‖₊) =
        fun Ω ↦ Real.toNNReal ‖blockSlice U hmb Ω i‖ :=
      funext fun Ω ↦ NNReal.eq (Real.coe_toNNReal _ (norm_nonneg _)).symm
    rw [heq]
    exact continuous_real_toNNReal.measurable.comp
      ((measurable_l2OpNorm b b).comp ((measurable_pi_apply i).comp (measurable_blockSlice U hmb)))
  have hslice_inv_norm (i : Fin m) :
      Measurable (fun Ω : Matrix (Fin n) (Fin b) ℝ ↦ ‖(blockSlice U hmb Ω i)⁻¹‖₊) := by
    have heq : (fun Ω : Matrix (Fin n) (Fin b) ℝ ↦ ‖(blockSlice U hmb Ω i)⁻¹‖₊) =
        fun Ω ↦ Real.toNNReal ‖(blockSlice U hmb Ω i)⁻¹‖ :=
      funext fun Ω ↦ NNReal.eq (Real.coe_toNNReal _ (norm_nonneg _)).symm
    rw [heq]
    exact continuous_real_toNNReal.measurable.comp
      (((measurable_l2OpNorm b b).comp TauCeti.measurable_matrix_inv).comp
        ((measurable_pi_apply i).comp (measurable_blockSlice U hmb)))
  have h1 : Measurable fun Ω ↦
      (((Finset.univ.filter fun i : Fin m ↦ i.1 < d).sup fun i ↦
          ‖(blockSlice U hmb Ω i)⁻¹‖₊ : ℝ≥0) : ℝ) :=
    (measurable_finset_sup_nnreal _ _ hslice_inv_norm).coe_nnreal_real
  have h2 : Measurable fun Ω ↦
      (((Finset.univ.filter fun j : Fin m ↦ d ≤ j.1).sup fun j ↦
          ‖blockSlice U hmb Ω j‖₊ : ℝ≥0) : ℝ) :=
    (measurable_finset_sup_nnreal _ _ hslice_norm).coe_nnreal_real
  have h3 : Measurable fun Ω ↦
      (((Finset.univ.filter fun j : Fin m ↦ d ≤ j.1).sup fun j ↦
          ‖blockSlice U hmb Ω j‖₊ * ‖(blockSlice U hmb Ω j)⁻¹‖₊ : ℝ≥0) : ℝ) :=
    (measurable_finset_sup_nnreal _ _ fun j ↦
      (hslice_norm j).mul (hslice_inv_norm j)).coe_nnreal_real
  have heq : blockConditionFactor U hmb d = fun Ω ↦
      Real.sqrt ((d : ℝ) * n - b * d ^ 2) *
        (((Finset.univ.filter fun i : Fin m ↦ i.1 < d).sup fun i ↦
            ‖(blockSlice U hmb Ω i)⁻¹‖₊ : ℝ≥0) : ℝ) *
        (((Finset.univ.filter fun j : Fin m ↦ d ≤ j.1).sup fun j ↦
            ‖blockSlice U hmb Ω j‖₊ : ℝ≥0) : ℝ) *
        (((Finset.univ.filter fun j : Fin m ↦ d ≤ j.1).sup fun j ↦
            ‖blockSlice U hmb Ω j‖₊ * ‖(blockSlice U hmb Ω j)⁻¹‖₊ : ℝ≥0) : ℝ) :=
    funext fun Ω ↦ blockConditionFactor_def U hmb d Ω
  rw [heq]
  exact ((measurable_const.mul h1).mul h2).mul h3

private lemma card_filter_lt_fin (m d : ℕ) (hdm : d ≤ m) :
    (Finset.univ.filter fun i : Fin m ↦ i.1 < d).card = d := by
  have himg : (Finset.univ.filter fun i : Fin m ↦ i.1 < d) =
      Finset.univ.image (Fin.castLE hdm) := by
    ext ⟨k, hk⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff,
      Fin.val_castLE]
    exact ⟨fun h ↦ ⟨⟨k, h⟩, rfl⟩, fun ⟨⟨a, ha⟩, hka⟩ ↦ hka ▸ ha⟩
  rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hdm), Finset.card_fin]

private lemma card_filter_le_fin (m d : ℕ) (hdm : d ≤ m) :
    (Finset.univ.filter fun j : Fin m ↦ d ≤ j.1).card = m - d := by
  let f : Fin (m - d) → Fin m := fun k ↦ ⟨d + k.1, by omega⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    ext
    have hval := congrArg Fin.val hab
    dsimp [f] at hval
    omega
  have himg : (Finset.univ.filter fun j : Fin m ↦ d ≤ j.1) = Finset.univ.image f := by
    ext ⟨k, hk⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
    constructor
    · intro hdk
      refine ⟨⟨k - d, by omega⟩, ?_⟩
      dsimp [f]
      omega
    · rintro ⟨a, ha⟩
      dsimp [f] at ha
      omega
  rw [himg, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

private lemma measurableSet_not_isUnit (b : ℕ) :
    MeasurableSet {G : Matrix (Fin b) (Fin b) ℝ | ¬ IsUnit G} := by
  have heq : {G : Matrix (Fin b) (Fin b) ℝ | ¬ IsUnit G} =
      {G : Matrix (Fin b) (Fin b) ℝ | G.det = 0} := by
    ext G
    simp [Matrix.isUnit_iff_isUnit_det]
  rw [heq]
  exact (measurable_det b) (measurableSet_singleton 0)

private lemma measurableSet_not_isUnit_or_l2OpNorm_inv_gt (b : ℕ) (c : ℝ) :
    MeasurableSet {G : Matrix (Fin b) (Fin b) ℝ | ¬ IsUnit G ∨ c < ‖G⁻¹‖} :=
  (measurableSet_not_isUnit b).union (measurableSet_lt measurable_const
    ((measurable_l2OpNorm b b).comp TauCeti.measurable_matrix_inv))

private lemma measurableSet_l2OpNorm_gt (b : ℕ) (c : ℝ) :
    MeasurableSet {G : Matrix (Fin b) (Fin b) ℝ | c < ‖G‖} :=
  measurableSet_lt measurable_const (measurable_l2OpNorm b b)

private lemma measureReal_blockSlice_union_bound {m b n : ℕ} (hmb : m * b = n)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) (S : Finset (Fin m))
    {E : Set (Matrix (Fin b) (Fin b) ℝ)} (hE : MeasurableSet E) {r : ℝ}
    (hEr : (stdGaussianMatrix b b).real E ≤ r) :
    (stdGaussianMatrix n b).real (⋃ k ∈ S, (fun Ω ↦ blockSlice U hmb Ω k) ⁻¹' E) ≤
      (S.card : ℝ) * r := by
  calc (stdGaussianMatrix n b).real (⋃ k ∈ S, (fun Ω ↦ blockSlice U hmb Ω k) ⁻¹' E)
      ≤ ∑ k ∈ S, (stdGaussianMatrix n b).real ((fun Ω ↦ blockSlice U hmb Ω k) ⁻¹' E) :=
        measureReal_biUnion_finset_le S _
    _ = ∑ _k ∈ S, (stdGaussianMatrix b b).real E := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hmp := measurePreserving_blockSlice_eval_stdGaussianMatrix hmb hU k
        rw [Measure.real, Measure.real, hmp.measure_preimage hE.nullMeasurableSet]
    _ ≤ ∑ _k ∈ S, r := Finset.sum_le_sum fun _ _ ↦ hEr
    _ = (S.card : ℝ) * r := by simp [nsmul_eq_mul]

/-- **Union-bound tail for the three blockwise maxima**: for `1 ≤ b`, `1 ≤ d < m`, `m * b = n`,
orthogonal `U` (`Uᵀ * U = 1`), and `0 < δ`, with probability at least `1 - 3 * δ` (hence
`≥ 1 - 4 * δ`), all `m` blocks `Ω_i = blockSlice U hmb Ω i` are invertible and
- `max_{i < d} ‖Ω_i⁻¹‖ ≤ d * √b / δ`,
- `max_{d ≤ j < m} ‖Ω_j‖ ≤ 2 * √b + √(2 * log (2 * (m - d) / δ))`, and
- `max_{d ≤ j < m} ‖Ω_j⁻¹‖ ≤ (m - d) * √b / δ`. -/
theorem measureReal_blockSlice_union_tail_le {m b n d : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hdm : d < m) (hmb : m * b = n) {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    (stdGaussianMatrix n b).real
        {Ω : Matrix (Fin n) (Fin b) ℝ |
          ¬ (∀ i : Fin m, IsUnit (blockSlice U hmb Ω i)) ∨
          (d : ℝ) * Real.sqrt b / δ <
            (Finset.univ.filter fun i : Fin m ↦ i.1 < d).sup'
              ⟨⟨0, Nat.lt_trans (Nat.pos_of_ne_zero (by omega)) hdm⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
              (fun i ↦ ‖(blockSlice U hmb Ω i)⁻¹‖) ∨
          2 * Real.sqrt b + Real.sqrt (2 * Real.log (2 * ((m : ℝ) - d) / δ)) <
            (Finset.univ.filter fun j : Fin m ↦ d ≤ j.1).sup'
              ⟨⟨d, hdm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
              (fun j ↦ ‖blockSlice U hmb Ω j‖) ∨
          ((m : ℝ) - d) * Real.sqrt b / δ <
            (Finset.univ.filter fun j : Fin m ↦ d ≤ j.1).sup'
              ⟨⟨d, hdm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
              (fun j ↦ ‖(blockSlice U hmb Ω j)⁻¹‖)} ≤ 3 * δ := by
  let headIdx : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.1 < d
  let tailIdx : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ d ≤ j.1
  have hhead_ne : headIdx.Nonempty :=
    ⟨⟨0, Nat.lt_trans (Nat.pos_of_ne_zero (by omega)) hdm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
  have htail_ne : tailIdx.Nonempty := ⟨⟨d, hdm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hmd_pos : (0 : ℝ) < (m : ℝ) - d := by
    have hdmR : (d : ℝ) < m := by exact_mod_cast hdm
    linarith
  let E1 : Set (Matrix (Fin b) (Fin b) ℝ) :=
    {G | ¬ IsUnit G ∨ Real.sqrt b / (δ / d) < ‖G⁻¹‖}
  let E2 : Set (Matrix (Fin b) (Fin b) ℝ) :=
    {G | 2 * Real.sqrt b + Real.sqrt (2 * Real.log (2 / (δ / ((m : ℝ) - d)))) < ‖G‖}
  let E3 : Set (Matrix (Fin b) (Fin b) ℝ) :=
    {G | ¬ IsUnit G ∨ Real.sqrt b / (δ / ((m : ℝ) - d)) < ‖G⁻¹‖}
  let U1 : Set (Matrix (Fin n) (Fin b) ℝ) := ⋃ i ∈ headIdx, (fun Ω ↦ blockSlice U hmb Ω i) ⁻¹' E1
  let U2 : Set (Matrix (Fin n) (Fin b) ℝ) := ⋃ j ∈ tailIdx, (fun Ω ↦ blockSlice U hmb Ω j) ⁻¹' E2
  let U3 : Set (Matrix (Fin n) (Fin b) ℝ) := ⋃ j ∈ tailIdx, (fun Ω ↦ blockSlice U hmb Ω j) ⁻¹' E3
  have hdiv1 : Real.sqrt b / (δ / d) = (d : ℝ) * Real.sqrt b / δ := by
    field_simp [hδ.ne', hd_pos.ne']
  have hdiv2 : 2 / (δ / ((m : ℝ) - d)) = 2 * ((m : ℝ) - d) / δ := by
    field_simp [hδ.ne', hmd_pos.ne']
  have hdiv3 : Real.sqrt b / (δ / ((m : ℝ) - d)) = ((m : ℝ) - d) * Real.sqrt b / δ := by
    field_simp [hδ.ne', hmd_pos.ne']
  have hsub : {Ω : Matrix (Fin n) (Fin b) ℝ |
        ¬ (∀ i : Fin m, IsUnit (blockSlice U hmb Ω i)) ∨
        (d : ℝ) * Real.sqrt b / δ <
          headIdx.sup' hhead_ne (fun i ↦ ‖(blockSlice U hmb Ω i)⁻¹‖) ∨
        2 * Real.sqrt b + Real.sqrt (2 * Real.log (2 * ((m : ℝ) - d) / δ)) <
          tailIdx.sup' htail_ne (fun j ↦ ‖blockSlice U hmb Ω j‖) ∨
        ((m : ℝ) - d) * Real.sqrt b / δ <
          tailIdx.sup' htail_ne (fun j ↦ ‖(blockSlice U hmb Ω j)⁻¹‖)} ⊆ U1 ∪ U2 ∪ U3 := by
    intro Ω hΩ
    rcases hΩ with hnot | h1 | h2 | h3
    · obtain ⟨k, hk⟩ := not_forall.mp hnot
      by_cases hkd : k.1 < d
      · exact Or.inl (Or.inl (mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkd⟩)
          (Or.inl hk)))
      · exact Or.inr (mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hkd⟩)
          (Or.inl hk))
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' hhead_ne
        (fun i ↦ ‖(blockSlice U hmb Ω i)⁻¹‖)
      rw [hmax, ← hdiv1] at h1
      exact Or.inl (Or.inl (mem_biUnion hi (Or.inr h1)))
    · obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup' htail_ne
        (fun j ↦ ‖blockSlice U hmb Ω j‖)
      rw [hmax, ← hdiv2] at h2
      exact Or.inl (Or.inr (mem_biUnion hj h2))
    · obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup' htail_ne
        (fun j ↦ ‖(blockSlice U hmb Ω j)⁻¹‖)
      rw [hmax, ← hdiv3] at h3
      exact Or.inr (mem_biUnion hj (Or.inr h3))
  have hU1_le : (stdGaussianMatrix n b).real U1 ≤ δ := by
    have hcard : (headIdx.card : ℝ) = d := by exact_mod_cast card_filter_lt_fin m d hdm.le
    calc (stdGaussianMatrix n b).real U1
        ≤ (headIdx.card : ℝ) * (δ / d) :=
          measureReal_blockSlice_union_bound hmb hU headIdx
            (measurableSet_not_isUnit_or_l2OpNorm_inv_gt b _)
            (measureReal_not_isUnit_or_l2OpNorm_inv_gt_stdGaussianMatrix_le hb
              (div_pos hδ hd_pos))
      _ = δ := by rw [hcard]; field_simp [hd_pos.ne']
  have hU2_le : (stdGaussianMatrix n b).real U2 ≤ δ := by
    have hcard : (tailIdx.card : ℝ) = (m : ℝ) - d := by
      have hsub_nat := card_filter_le_fin m d hdm.le
      rw [hsub_nat, Nat.cast_sub hdm.le]
    calc (stdGaussianMatrix n b).real U2
        ≤ (tailIdx.card : ℝ) * (δ / ((m : ℝ) - d)) :=
          measureReal_blockSlice_union_bound hmb hU tailIdx (measurableSet_l2OpNorm_gt b _)
            (measureReal_l2OpNorm_gt_stdGaussianMatrix_le b (div_pos hδ hmd_pos))
      _ = δ := by rw [hcard]; field_simp [hmd_pos.ne']
  have hU3_le : (stdGaussianMatrix n b).real U3 ≤ δ := by
    have hcard : (tailIdx.card : ℝ) = (m : ℝ) - d := by
      have hsub_nat := card_filter_le_fin m d hdm.le
      rw [hsub_nat, Nat.cast_sub hdm.le]
    calc (stdGaussianMatrix n b).real U3
        ≤ (tailIdx.card : ℝ) * (δ / ((m : ℝ) - d)) :=
          measureReal_blockSlice_union_bound hmb hU tailIdx
            (measurableSet_not_isUnit_or_l2OpNorm_inv_gt b _)
            (measureReal_not_isUnit_or_l2OpNorm_inv_gt_stdGaussianMatrix_le hb
              (div_pos hδ hmd_pos))
      _ = δ := by rw [hcard]; field_simp [hmd_pos.ne']
  calc (stdGaussianMatrix n b).real _
      ≤ (stdGaussianMatrix n b).real (U1 ∪ U2 ∪ U3) := measureReal_mono hsub
    _ ≤ (stdGaussianMatrix n b).real (U1 ∪ U2) + (stdGaussianMatrix n b).real U3 :=
        measureReal_union_le _ _
    _ ≤ (stdGaussianMatrix n b).real U1 + (stdGaussianMatrix n b).real U2 +
          (stdGaussianMatrix n b).real U3 := by
        linarith [measureReal_union_le (μ := stdGaussianMatrix n b) U1 U2]
    _ ≤ δ + δ + δ := by linarith
    _ = 3 * δ := by ring

/-- **Repaired probabilistic tail bound on `c_Ω^2` with block invertibility**: for `1 ≤ b`,
`1 ≤ d < m`, `m * b = n`, orthogonal `U` (`Uᵀ * U = 1`), and `0 < δ`, all `m` blocks are
invertible and `c_Ω^2 ≤ (d * n - b * d²)^3 / δ^4 * (2 * √b + √(2 * log (2 * (m - d) / δ)))^4`
holds except on a bad event of probability at most `3 * δ` (hence at most `4 * δ`). -/
theorem measureReal_not_isUnit_or_blockConditionFactor_sq_gt_le {m b n d : ℕ} (hb : 1 ≤ b)
    (hd : 1 ≤ d) (hdm : d < m) (hmb : m * b = n) {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    (stdGaussianMatrix n b).real
        {Ω : Matrix (Fin n) (Fin b) ℝ |
          ¬ (∀ i : Fin m, IsUnit (blockSlice U hmb Ω i)) ∨
          ((d : ℝ) * n - b * d ^ 2) ^ 3 / δ ^ 4 *
            (2 * Real.sqrt b + Real.sqrt (2 * Real.log (2 * ((m : ℝ) - d) / δ))) ^ 4 <
              blockConditionFactor U hmb d Ω ^ 2} ≤ 3 * δ := by
  let headIdx : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.1 < d
  let tailIdx : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ d ≤ j.1
  have hhead_ne : headIdx.Nonempty :=
    ⟨⟨0, Nat.lt_trans (Nat.pos_of_ne_zero (by omega)) hdm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
  have htail_ne : tailIdx.Nonempty := ⟨⟨d, hdm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  let M : ℝ := 2 * Real.sqrt b + Real.sqrt (2 * Real.log (2 * ((m : ℝ) - d) / δ))
  have hM_nn : 0 ≤ M := by positivity
  have hmd_nn : 0 ≤ (m : ℝ) - d := by
    have hdmR : (d : ℝ) < m := by exact_mod_cast hdm
    linarith
  have hdn_eq : (d : ℝ) * n - b * d ^ 2 = (d : ℝ) * ((m : ℝ) - d) * b := by
    have hn : (n : ℝ) = m * b := by exact_mod_cast hmb.symm
    rw [hn]
    ring
  have hdn_nn : 0 ≤ (d : ℝ) * n - b * d ^ 2 := by rw [hdn_eq]; positivity
  have hsub : {Ω : Matrix (Fin n) (Fin b) ℝ |
        ¬ (∀ i : Fin m, IsUnit (blockSlice U hmb Ω i)) ∨
        ((d : ℝ) * n - b * d ^ 2) ^ 3 / δ ^ 4 * M ^ 4 < blockConditionFactor U hmb d Ω ^ 2} ⊆
      {Ω : Matrix (Fin n) (Fin b) ℝ |
        ¬ (∀ i : Fin m, IsUnit (blockSlice U hmb Ω i)) ∨
        (d : ℝ) * Real.sqrt b / δ <
          headIdx.sup' hhead_ne (fun i ↦ ‖(blockSlice U hmb Ω i)⁻¹‖) ∨
        M < tailIdx.sup' htail_ne (fun j ↦ ‖blockSlice U hmb Ω j‖) ∨
        ((m : ℝ) - d) * Real.sqrt b / δ <
          tailIdx.sup' htail_ne (fun j ↦ ‖(blockSlice U hmb Ω j)⁻¹‖)} := by
    intro Ω hΩ
    by_contra hnot
    simp only [mem_ofPred_eq, not_or, not_not, not_lt] at hnot
    rcases hnot with ⟨hunit, h1, h2, h3⟩
    rcases hΩ with hnot_u | hgt
    · exact hnot_u hunit
    · have hprod_le : tailIdx.sup' htail_ne
          (fun j ↦ ‖blockSlice U hmb Ω j‖ * ‖(blockSlice U hmb Ω j)⁻¹‖) ≤
          M * (((m : ℝ) - d) * Real.sqrt b / δ) := by
        refine Finset.sup'_le htail_ne _ fun j hj ↦ ?_
        have hj_norm : ‖blockSlice U hmb Ω j‖ ≤ M :=
          (Finset.le_sup' (fun j ↦ ‖blockSlice U hmb Ω j‖) hj).trans h2
        have hj_inv : ‖(blockSlice U hmb Ω j)⁻¹‖ ≤ ((m : ℝ) - d) * Real.sqrt b / δ :=
          (Finset.le_sup' (fun j ↦ ‖(blockSlice U hmb Ω j)⁻¹‖) hj).trans h3
        exact mul_le_mul hj_norm hj_inv (norm_nonneg _) hM_nn
      have hsup1_nn : 0 ≤ headIdx.sup' hhead_ne (fun i ↦ ‖(blockSlice U hmb Ω i)⁻¹‖) :=
        (norm_nonneg _).trans
          (Finset.le_sup' (fun i ↦ ‖(blockSlice U hmb Ω i)⁻¹‖) hhead_ne.choose_spec)
      have hsup2_nn : 0 ≤ tailIdx.sup' htail_ne (fun j ↦ ‖blockSlice U hmb Ω j‖) :=
        (norm_nonneg _).trans (Finset.le_sup' (fun j ↦ ‖blockSlice U hmb Ω j‖) htail_ne.choose_spec)
      have hsup3_nn : 0 ≤ tailIdx.sup' htail_ne
          (fun j ↦ ‖blockSlice U hmb Ω j‖ * ‖(blockSlice U hmb Ω j)⁻¹‖) :=
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans
          (Finset.le_sup' (fun j ↦ ‖blockSlice U hmb Ω j‖ * ‖(blockSlice U hmb Ω j)⁻¹‖)
            htail_ne.choose_spec)
      have hc_le : blockConditionFactor U hmb d Ω ≤
          Real.sqrt ((d : ℝ) * n - b * d ^ 2) * ((d : ℝ) * Real.sqrt b / δ) * M *
            (M * (((m : ℝ) - d) * Real.sqrt b / δ)) := by
        rw [blockConditionFactor_eq_sup' hd hdm U hmb Ω]
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)) h2
          hsup2_nn (by positivity)) hprod_le hsup3_nn (by positivity)
      have hc_sq : blockConditionFactor U hmb d Ω ^ 2 ≤
          ((d : ℝ) * n - b * d ^ 2) ^ 3 / δ ^ 4 * M ^ 4 := by
        have hsq := pow_le_pow_left₀ (blockConditionFactor_nonneg U hmb d Ω) hc_le 2
        refine hsq.trans_eq ?_
        have hsq_dn : (Real.sqrt ((d : ℝ) * n - b * d ^ 2)) ^ 2 = (d : ℝ) * n - b * d ^ 2 :=
          Real.sq_sqrt hdn_nn
        have hsq_b : (Real.sqrt (b : ℝ)) ^ 2 = b := Real.sq_sqrt (Nat.cast_nonneg b)
        calc (Real.sqrt ((d : ℝ) * n - b * d ^ 2) * ((d : ℝ) * Real.sqrt b / δ) * M *
              (M * (((m : ℝ) - d) * Real.sqrt b / δ))) ^ 2
            = (Real.sqrt ((d : ℝ) * n - b * d ^ 2)) ^ 2 *
                ((d : ℝ) * ((m : ℝ) - d) * (Real.sqrt b) ^ 2) ^ 2 / δ ^ 4 * M ^ 4 := by ring
          _ = ((d : ℝ) * n - b * d ^ 2) * ((d : ℝ) * ((m : ℝ) - d) * b) ^ 2 / δ ^ 4 * M ^ 4 := by
              rw [hsq_dn, hsq_b]
          _ = ((d : ℝ) * n - b * d ^ 2) ^ 3 / δ ^ 4 * M ^ 4 := by
              rw [← hdn_eq]; ring
      linarith
  exact (measureReal_mono hsub).trans (measureReal_blockSlice_union_tail_le hb hd hdm hmb hU hδ)

/-- **Repaired probabilistic tail bound on `c_Ω^2` (`4 * δ` form)**: for `1 ≤ b`, `1 ≤ d < m`,
`m * b = n`, orthogonal `U` (`Uᵀ * U = 1`), and `0 < δ`,
`ℙ(c_Ω^2 > (d * n - b * d²)^3 / δ^4 * (2 * √b + √(2 * log (2 * (m - d) / δ)))^4) ≤ 4 * δ`. -/
theorem measureReal_blockConditionFactor_sq_gt_le {m b n d : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hdm : d < m) (hmb : m * b = n) {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    (stdGaussianMatrix n b).real
        {Ω : Matrix (Fin n) (Fin b) ℝ |
          ((d : ℝ) * n - b * d ^ 2) ^ 3 / δ ^ 4 *
            (2 * Real.sqrt b + Real.sqrt (2 * Real.log (2 * ((m : ℝ) - d) / δ))) ^ 4 <
              blockConditionFactor U hmb d Ω ^ 2} ≤ 4 * δ := by
  have hsub : {Ω : Matrix (Fin n) (Fin b) ℝ |
        ((d : ℝ) * n - b * d ^ 2) ^ 3 / δ ^ 4 *
          (2 * Real.sqrt b + Real.sqrt (2 * Real.log (2 * ((m : ℝ) - d) / δ))) ^ 4 <
            blockConditionFactor U hmb d Ω ^ 2} ⊆
      {Ω : Matrix (Fin n) (Fin b) ℝ |
        ¬ (∀ i : Fin m, IsUnit (blockSlice U hmb Ω i)) ∨
        ((d : ℝ) * n - b * d ^ 2) ^ 3 / δ ^ 4 *
          (2 * Real.sqrt b + Real.sqrt (2 * Real.log (2 * ((m : ℝ) - d) / δ))) ^ 4 <
            blockConditionFactor U hmb d Ω ^ 2} :=
    fun _ h ↦ Or.inr h
  exact (measureReal_mono hsub).trans
    ((measureReal_not_isUnit_or_blockConditionFactor_sq_gt_le hb hd hdm hmb hU hδ).trans
      (by linarith))

end BlockSplitting

/-! ### 5. Non-vacuity witnesses -/

section Witnesses

/-- **One-dimensional tail non-vacuity witness (`b = 1`, `δ = 1 / 4`)**: under
`stdGaussianMatrix 1 1`, both the upper tail at `2 + √(2 * log 8)` and the inverse tail at `4` have
probability at most `1 / 4`, and the good event is inhabited by `1 : Matrix (Fin 1) (Fin 1) ℝ`
with measure at least `1 / 2`. -/
theorem gaussianMatrixTails_witness_finOne :
    (stdGaussianMatrix 1 1).real
        {G : Matrix (Fin 1) (Fin 1) ℝ | 2 + Real.sqrt (2 * Real.log 8) < ‖G‖} ≤ 1 / 4 ∧
      (stdGaussianMatrix 1 1).real
        {G : Matrix (Fin 1) (Fin 1) ℝ | ¬ IsUnit G ∨ 4 < ‖G⁻¹‖} ≤ 1 / 4 ∧
      IsUnit (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 ∧
      ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹‖ = 1 := by
  have hup : (stdGaussianMatrix 1 1).real
      {G : Matrix (Fin 1) (Fin 1) ℝ | 2 + Real.sqrt (2 * Real.log 8) < ‖G‖} ≤ 1 / 4 := by
    have h := measureReal_l2OpNorm_gt_stdGaussianMatrix_le 1 (δ := 1 / 4) (by norm_num)
    rw [show (2 : ℝ) / (1 / 4 : ℝ) = 8 by norm_num, Nat.cast_one, Real.sqrt_one, mul_one] at h
    exact h
  have hinv : (stdGaussianMatrix 1 1).real
      {G : Matrix (Fin 1) (Fin 1) ℝ | ¬ IsUnit G ∨ 4 < ‖G⁻¹‖} ≤ 1 / 4 := by
    simpa [show Real.sqrt (1 : ℝ) / (1 / 4 : ℝ) = 4 by norm_num] using
      measureReal_not_isUnit_or_l2OpNorm_inv_gt_stdGaussianMatrix_le (b := 1) le_rfl
        (δ := 1 / 4) (by norm_num)
  have h1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := l2OpNorm_one_of_pos le_rfl
  exact ⟨hup, hinv, isUnit_one, h1, by simp [h1]⟩

/-- **Non-diagonal orthogonal block-partition witness (`n = 4, b = 2, m = 2, d = 1`)**: using the
non-diagonal orthogonal `4 × 4` block-Hadamard matrix `U`, `blockSlice U hmb` maps
`stdGaussianMatrix 4 2` to two i.i.d. `stdGaussianMatrix 2 2` blocks that are a.s. invertible,
with the `δ = 1 / 5` `c_Ω^2` tail bound `≤ 3 / 5 ≤ 4 / 5` and explicit good-event witness `Ω₀`. -/
theorem gaussianMatrixTails_witness_blockSlice :
    ∃ U : Matrix (Fin 4) (Fin 4) ℝ,
      Uᵀ * U = 1 ∧
      U 0 1 ≠ 0 ∧
      MeasurePreserving (blockSlice U (show 2 * 2 = 4 by rfl))
        (stdGaussianMatrix 4 2) (Measure.pi fun _ : Fin 2 ↦ stdGaussianMatrix 2 2) ∧
      (∀ᵐ Ω ∂(stdGaussianMatrix 4 2),
        ∀ i : Fin 2, IsUnit (blockSlice U (show 2 * 2 = 4 by rfl) Ω i)) ∧
      ((stdGaussianMatrix 4 2).real
        {Ω : Matrix (Fin 4) (Fin 2) ℝ |
          ¬ (∀ i : Fin 2, IsUnit (blockSlice U (show 2 * 2 = 4 by rfl) Ω i)) ∨
          (8 : ℝ) * 5 ^ 4 * (2 * Real.sqrt 2 + Real.sqrt (2 * Real.log 10)) ^ 4 <
            blockConditionFactor U (show 2 * 2 = 4 by rfl) 1 Ω ^ 2} ≤ 3 / 5) ∧
      ∃ Ω₀ : Matrix (Fin 4) (Fin 2) ℝ,
        (∀ i : Fin 2, IsUnit (blockSlice U (show 2 * 2 = 4 by rfl) Ω₀ i)) ∧
        blockConditionFactor U (show 2 * 2 = 4 by rfl) 1 Ω₀ ^ 2 = 2 := by
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs2 : s * s = 1 / 2 := by
    simp only [s]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  let U : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
    if i.1 < 2 ∧ j.1 < 2 then
      (if i.1 = 1 ∧ j.1 = 1 then -s else s)
    else if 2 ≤ i.1 ∧ 2 ≤ j.1 then
      (if i.1 = 3 ∧ j.1 = 3 then -s else s)
    else 0
  have hU : Uᵀ * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_four, hs2] <;> norm_num
  have hU01 : U 0 1 ≠ 0 := by
    simp [U, s]
  have hmp := measurePreserving_blockSlice_stdGaussianMatrix (show 2 * 2 = 4 by rfl) hU
  have hae := ae_isUnit_blockSlice_stdGaussianMatrix (show 2 * 2 = 4 by rfl) hU
  have htail : (stdGaussianMatrix 4 2).real
      {Ω : Matrix (Fin 4) (Fin 2) ℝ |
        ¬ (∀ i : Fin 2, IsUnit (blockSlice U (show 2 * 2 = 4 by rfl) Ω i)) ∨
        (8 : ℝ) * 5 ^ 4 * (2 * Real.sqrt 2 + Real.sqrt (2 * Real.log 10)) ^ 4 <
          blockConditionFactor U (show 2 * 2 = 4 by rfl) 1 Ω ^ 2} ≤ 3 / 5 := by
    have h := measureReal_not_isUnit_or_blockConditionFactor_sq_gt_le
      (m := 2) (b := 2) (n := 4) (d := 1) (by decide) (by decide) (by decide) rfl hU
      (δ := 1 / 5) (by norm_num)
    simp only [Nat.cast_one, Nat.cast_ofNat] at h
    rw [show ((1 : ℝ) * 4 - 2 * 1 ^ 2) ^ 3 / (1 / 5 : ℝ) ^ 4 = 8 * 5 ^ 4 by norm_num,
      show 2 * ((2 : ℝ) - 1) / (1 / 5 : ℝ) = 10 by norm_num,
      show (3 : ℝ) * (1 / 5 : ℝ) = 3 / 5 by norm_num] at h
    exact h
  let Istack : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i.1 % 2 = j.1 then 1 else 0
  let Ω₀ : Matrix (Fin 4) (Fin 2) ℝ := U * Istack
  have hUTΩ₀ : Uᵀ * Ω₀ = Istack := by
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hslice_one : ∀ i : Fin 2, blockSlice U (show 2 * 2 = 4 by rfl) Ω₀ i = 1 := fun i ↦ by
    ext r c
    rw [blockSlice_apply, hUTΩ₀]
    fin_cases i <;> fin_cases r <;> fin_cases c <;>
      simp [Istack, finProdFinEquiv]
  have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖₊ = 1 := by
    ext; exact l2OpNorm_one_of_pos (by decide)
  have hc_sq : blockConditionFactor U (show 2 * 2 = 4 by rfl) 1 Ω₀ ^ 2 = 2 := by
    rw [blockConditionFactor_def]
    simp_rw [hslice_one, inv_one, h1, mul_one]
    have hhead_ne : (Finset.univ.filter fun i : Fin 2 ↦ i.1 < 1).Nonempty :=
      ⟨0, by simp⟩
    have htail_ne : (Finset.univ.filter fun j : Fin 2 ↦ 1 ≤ j.1).Nonempty :=
      ⟨1, by simp⟩
    simp only [Finset.sup_const hhead_ne, Finset.sup_const htail_ne, NNReal.coe_one, mul_one]
    norm_num
  exact ⟨U, hU, hU01, hmp, hae, htail, Ω₀, fun i ↦ by rw [hslice_one i]; exact isUnit_one, hc_sq⟩

end Witnesses

end Papers.arxiv_2507_10144
