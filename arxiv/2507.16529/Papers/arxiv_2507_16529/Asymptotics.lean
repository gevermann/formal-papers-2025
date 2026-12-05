module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valentinian Lungu, Joni Shaska, Ioannis Kontoyiannis, and Urbashi Mitra, "Bayesian causal
discovery: Posterior concentration and optimal detection", arXiv:2507.16529,
https://arxiv.org/abs/2507.16529. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_16529/README.md. -/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2507_16529.Posterior

import PaperLib.Probability.Concentration.BoundedLil
import PaperLib.Probability.Concentration.SubGammaLil
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# GLS Least-Squares Projection, Neumann Bounds, and Posterior Block Asymptotics

Formalization of the classical least-squares orthogonal projection identity, Neumann-series
`L^2` operator norm inverse bounds, population second-moment limits, and almost-sure law of the
iterated logarithm asymptotics for the Bayesian SEM posterior blocks from Section 4 and
Appendix B of Lungu, Shaska, Kontoyiannis, and Mitra (`arXiv:2507.16529v1`).

## Main declarations

- **Neumann-series operator norm bounds**: `isUnit_one_sub_of_opNorm_lt_one`,
  `opNorm_inv_one_sub_le`, `opNorm_inv_one_sub_sub_one_le`.
- **Least-squares projection**: `integral_sub_inner_sq_eq`, `integral_sub_inner_sq_ge`,
  `integral_sub_inner_sq_minimizer`, `isLeast_integral_sub_inner_sq`,
  `integral_sub_inner_sq_eq_min_iff`.
- **Population second moments and limiting blocks**: `popParentGram`, `popCrossCov`,
  `limitSigmaBlock`, `limitMuBlock`, `limitTBlock`, `limitWeights`, `limitSemMatrix`,
  `posDef_popParentGram`, `integral_coord_mul_eq_semCov`,
  `integral_parentVec_outer_eq_popParentGram`, `integral_coord_mul_parentVec_eq_popCrossCov`,
  `limitTBlock_eq_sub_min_residual`, `isLeast_and_unique_limitMuBlock`.
- **Posterior block asymptotics & self-consistency**:
  `exists_norm_nsmul_semPosteriorSigmaBlock_sub_le_ae`, `tendsto_nsmul_semPosteriorSigmaBlock_ae`,
  `exists_norm_semPosteriorMuBlock_sub_le_ae`, `tendsto_semPosteriorMuBlock_ae`,
  `exists_abs_semPosteriorTBlock_sub_le_ae`, `limitMuBlock_eq_true_weights`,
  `limitSemMatrix_self_eq`, `limitTBlock_self_eq`, `limitTBlock_sub_self_eq`.

## Source correspondence

- Section 4:
  `exists_norm_nsmul_semPosteriorSigmaBlock_sub_le_ae`, `tendsto_nsmul_semPosteriorSigmaBlock_ae`,
  `exists_abs_semPosteriorTBlock_sub_le_ae`, `exists_norm_semPosteriorMuBlock_sub_le_ae`,
  `tendsto_semPosteriorMuBlock_ae`, `isLeast_and_unique_limitMuBlock`,
  `limitMuBlock_eq_true_weights`.
- Appendix B: `integral_sub_inner_sq_eq`,
  `isLeast_integral_sub_inner_sq`, `integral_sub_inner_sq_eq_min_iff`,
  `isUnit_one_sub_of_opNorm_lt_one`, `opNorm_inv_one_sub_le`,
  `opNorm_inv_one_sub_sub_one_le`.

## Formalization Notes

- In Section 4, both displays for `T_\infty^{(j)}(S)`
  omit the `\sigma^{-2}` scaling factor: the first display writes `\sigma^2` in front of the
  quadratic form instead of `\sigma^{-2}`, and the second display omits `\sigma^{-2}` in front
  of the minimum residual variance. The derivations in Appendix B and
  Appendix C correctly divide by `\sigma^2`. `limitTBlock` uses
  `(σ ^ 2)⁻¹` so both expressions agree with the derivations.
-/

public section

namespace Papers.arxiv_2507_16529

noncomputable section

open Digraph Filter MeasureTheory ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped BigOperators CausalDAG Matrix Matrix.Norms.L2Operator RealInnerProductSpace Topology

/-! ### 1. Neumann-Series Operator Norm Bounds -/

section NeumannBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma l2_opNorm_toEuclideanLin_le (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ := by
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M
  rw [Matrix.l2_opNorm_def]
  exact T.le_opNorm x

private lemma l2_opNorm_one_le : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  simp

/-- If `‖Q‖ < 1` in the `L^2` operator norm, then `1 - Q` is invertible. -/
theorem isUnit_one_sub_of_opNorm_lt_one {Q : Matrix ι ι ℝ} (hQ : ‖Q‖ < 1) : IsUnit (1 - Q) := by
  have hinj : Function.Injective (1 - Q).mulVecLin := by
    intro v₁ v₂ hv
    have hv0 : (1 - Q).mulVec (v₁ - v₂) = 0 := by
      change (1 - Q).mulVecLin (v₁ - v₂) = 0; rw [map_sub, hv, sub_self]
    let v : ι → ℝ := v₁ - v₂
    have hv_eq : v = Q.mulVec v := sub_eq_zero.mp (by simpa [v, Matrix.sub_mulVec] using hv0)
    let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
    have hx_eq : x = Q.toEuclideanLin x := by
      ext i
      have hmul : (Q.toEuclideanLin x).ofLp = Q.mulVec x.ofLp := by
        simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) Q x
      change v i = (Q.toEuclideanLin x).ofLp i; rw [hmul]; exact congrFun hv_eq i
    have hnorm : ‖x‖ ≤ ‖Q‖ * ‖x‖ := by
      calc ‖x‖ = ‖Q.toEuclideanLin x‖ := congrArg norm hx_eq
        _ ≤ ‖Q‖ * ‖x‖ := l2_opNorm_toEuclideanLin_le Q x
    have hx0 : x = 0 := by
      by_contra hne
      have hstrict : ‖Q‖ * ‖x‖ < 1 * ‖x‖ := mul_lt_mul_of_pos_right hQ (norm_pos_iff.mpr hne)
      linarith
    exact sub_eq_zero.mp (congrArg WithLp.ofLp hx0)
  have hsurj : Function.Surjective (1 - Q).mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinj
  choose col hcol using fun j : ι ↦ hsurj (Pi.single j 1)
  let B : Matrix ι ι ℝ := Matrix.of fun i j ↦ col j i
  have hmul : (1 - Q) * B = 1 := by
    ext i j
    have hij := congrFun (hcol j) i
    simp only [B, Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Matrix.one_apply, Pi.single_apply, eq_comm] at hij ⊢
    exact hij
  have hdet : (1 - Q).det * B.det = 1 := by rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.of_mul_eq_one _ hdet)

/-- Neumann-series operator norm bound `‖(1 - Q)⁻¹‖ ≤ (1 - ‖Q‖)⁻¹` whenever `‖Q‖ < 1`. -/
theorem opNorm_inv_one_sub_le {Q : Matrix ι ι ℝ} (hQ : ‖Q‖ < 1) :
    ‖(1 - Q)⁻¹‖ ≤ (1 - ‖Q‖)⁻¹ := by
  have hunit : IsUnit (1 - Q).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_opNorm_lt_one hQ)
  have hdecomp : (1 - Q)⁻¹ = 1 + Q * (1 - Q)⁻¹ := by
    have hsub : (1 - Q)⁻¹ - Q * (1 - Q)⁻¹ = 1 := by
      simpa [sub_mul] using Matrix.mul_nonsing_inv _ hunit
    exact eq_add_of_sub_eq hsub
  have htri : ‖(1 - Q)⁻¹‖ ≤ 1 + ‖Q‖ * ‖(1 - Q)⁻¹‖ := by
    calc ‖(1 - Q)⁻¹‖ = ‖1 + Q * (1 - Q)⁻¹‖ := congrArg norm hdecomp
      _ ≤ ‖(1 : Matrix ι ι ℝ)‖ + ‖Q * (1 - Q)⁻¹‖ := norm_add_le _ _
      _ ≤ 1 + ‖Q‖ * ‖(1 - Q)⁻¹‖ := add_le_add l2_opNorm_one_le (norm_mul_le _ _)
  have hpos : 0 < 1 - ‖Q‖ := sub_pos.mpr hQ
  have hmul_le : ‖(1 - Q)⁻¹‖ * (1 - ‖Q‖) ≤ 1 := by nlinarith
  calc ‖(1 - Q)⁻¹‖ = (‖(1 - Q)⁻¹‖ * (1 - ‖Q‖)) * (1 - ‖Q‖)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
    _ ≤ 1 * (1 - ‖Q‖)⁻¹ := mul_le_mul_of_nonneg_right hmul_le (inv_nonneg.mpr hpos.le)
    _ = (1 - ‖Q‖)⁻¹ := one_mul _

/-- Neumann-series perturbation bound `‖(1 - Q)⁻¹ - 1‖ ≤ ‖Q‖ / (1 - ‖Q‖)` whenever `‖Q‖ < 1`. -/
theorem opNorm_inv_one_sub_sub_one_le {Q : Matrix ι ι ℝ} (hQ : ‖Q‖ < 1) :
    ‖(1 - Q)⁻¹ - 1‖ ≤ ‖Q‖ / (1 - ‖Q‖) := by
  have hunit : IsUnit (1 - Q).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_opNorm_lt_one hQ)
  have hdiff : (1 - Q)⁻¹ - 1 = Q * (1 - Q)⁻¹ := by
    have hsub : (1 - Q)⁻¹ - Q * (1 - Q)⁻¹ = 1 := by
      simpa [sub_mul] using Matrix.mul_nonsing_inv _ hunit
    rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add]; exact hsub
  calc ‖(1 - Q)⁻¹ - 1‖ = ‖Q * (1 - Q)⁻¹‖ := congrArg norm hdiff
    _ ≤ ‖Q‖ * ‖(1 - Q)⁻¹‖ := norm_mul_le _ _
    _ ≤ ‖Q‖ * (1 - ‖Q‖)⁻¹ := mul_le_mul_of_nonneg_left (opNorm_inv_one_sub_le hQ) (norm_nonneg Q)
    _ = ‖Q‖ / (1 - ‖Q‖) := div_eq_mul_inv _ _

private lemma l2_opNorm_le_card_mul_of_abs_le {M : Matrix ι ι ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ a b, |M a b| ≤ C) : ‖M‖ ≤ (Fintype.card ι : ℝ) * C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hlin : ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M) x =
      M.toEuclideanLin x := rfl
  rw [hlin]
  have hsq : ‖M.toEuclideanLin x‖ ^ 2 ≤ ((Fintype.card ι : ℝ) * C * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrow : ∀ a : ι, ‖(M.toEuclideanLin x) a‖ ^ 2 ≤
        (Fintype.card ι : ℝ) * C ^ 2 * ‖x‖ ^ 2 := fun a ↦ by
      have hmul : ((M.toEuclideanLin x).ofLp) a = ∑ b : ι, M a b * x b := by
        have hof : (M.toEuclideanLin x).ofLp = M.mulVec x.ofLp := by
          simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) M x
        exact congrFun hof a
      rw [Real.norm_eq_abs, sq_abs]
      change ((M.toEuclideanLin x).ofLp a) ^ 2 ≤ _
      rw [hmul]
      calc (∑ b : ι, M a b * x b) ^ 2
          ≤ (∑ b : ι, (M a b) ^ 2) * (∑ b : ι, (x b) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ ≤ ((Fintype.card ι : ℝ) * C ^ 2) * ‖x‖ ^ 2 := by
            have h1 : ∑ b : ι, (M a b) ^ 2 ≤ (Fintype.card ι : ℝ) * C ^ 2 := by
              calc ∑ b : ι, (M a b) ^ 2 ≤ ∑ _b : ι, C ^ 2 :=
                    Finset.sum_le_sum fun b _ ↦
                      sq_le_sq.mpr (by rw [abs_of_nonneg hC]; exact hM a b)
                _ = (Fintype.card ι : ℝ) * C ^ 2 := by simp
            have h2 : ∑ b : ι, (x b) ^ 2 = ‖x‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
            rw [h2]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = (Fintype.card ι : ℝ) * C ^ 2 * ‖x‖ ^ 2 := by ring
    calc ∑ a : ι, ‖(M.toEuclideanLin x) a‖ ^ 2
        ≤ ∑ _a : ι, (Fintype.card ι : ℝ) * C ^ 2 * ‖x‖ ^ 2 := Finset.sum_le_sum fun a _ ↦ hrow a
      _ = ((Fintype.card ι : ℝ) * C * ‖x‖) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  nlinarith [norm_nonneg (M.toEuclideanLin x), norm_nonneg x,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) hC) (norm_nonneg x)]

private lemma euclidean_norm_le_card_mul_of_abs_le {κ : Type*} [Fintype κ]
    {v : EuclideanSpace ℝ κ} {C : ℝ} (hC : 0 ≤ C) (hv : ∀ a, |v a| ≤ C) :
    ‖v‖ ≤ (Fintype.card κ : ℝ) * C := by
  have hcard : (Fintype.card κ : ℝ) ≤ (Fintype.card κ : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (Fintype.card κ)
  have hsq : ‖v‖ ^ 2 ≤ ((Fintype.card κ : ℝ) * C) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ a : κ, ‖v a‖ ^ 2 ≤ ∑ _a : κ, C ^ 2 :=
          Finset.sum_le_sum fun a _ ↦ by
            rw [Real.norm_eq_abs, sq_abs]; exact sq_le_sq.mpr (by rw [abs_of_nonneg hC]; exact hv a)
      _ = (Fintype.card κ : ℝ) * C ^ 2 := by simp
      _ ≤ (Fintype.card κ : ℝ) ^ 2 * C ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg C)
      _ = ((Fintype.card κ : ℝ) * C) ^ 2 := by ring
  nlinarith [norm_nonneg v, mul_nonneg (Nat.cast_nonneg (Fintype.card κ)) hC]

end NeumannBounds

/-! ### 2. Classical Least-Squares Projection Formula -/

section LeastSquaresProjection

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [IsProbabilityMeasure P] in
private lemma memLp_inner_const_left {κ : Type*} [Fintype κ] {Z : Ω → EuclideanSpace ℝ κ}
    (hZ : MemLp Z 2 P) (u : EuclideanSpace ℝ κ) : MemLp (fun ω ↦ ⟪u, Z ω⟫) 2 P :=
  (innerSL ℝ u).comp_memLp' hZ

omit [IsProbabilityMeasure P] in
/-- **Classical least-squares orthogonal projection identity**: for any square-integrable scalar
`Y` and square-integrable vector `Z` with positive definite second-moment matrix `SigmaZ`, the
mean-squared prediction error `𝔼[(Y - ⟪β, Z⟫)^2]` decomposes orthogonally around the population
GLS/OLS projection `β^* = SigmaZ⁻¹ c`. -/
theorem integral_sub_inner_sq_eq {Z : Ω → EuclideanSpace ℝ ι} (hZ : MemLp Z 2 P)
    {SigmaZ : Matrix ι ι ℝ}
    (hSigma_eq : ∀ u v : EuclideanSpace ℝ ι,
      ⟪u, SigmaZ.toEuclideanLin v⟫ = ∫ ω, ⟪u, Z ω⟫ * ⟪v, Z ω⟫ ∂P)
    (hSigma : SigmaZ.PosDef) {Y : Ω → ℝ} (hY : MemLp Y 2 P) (β : EuclideanSpace ℝ ι) :
    let c : EuclideanSpace ℝ ι := WithLp.toLp 2 fun k ↦ ∫ ω, Y ω * Z ω k ∂P
    let β_star : EuclideanSpace ℝ ι := SigmaZ⁻¹.toEuclideanLin c
    ∫ ω, (Y ω - ⟪β, Z ω⟫) ^ 2 ∂P =
      (∫ ω, Y ω ^ 2 ∂P) - ⟪c, SigmaZ⁻¹.toEuclideanLin c⟫ +
        ⟪β - β_star, SigmaZ.toEuclideanLin (β - β_star)⟫ := by
  intro c β_star
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) P := hY.integrable_sq
  have hβZ : MemLp (fun ω ↦ ⟪β, Z ω⟫) 2 P := memLp_inner_const_left hZ β
  have hYZ : Integrable (fun ω ↦ Y ω * ⟪β, Z ω⟫) P := hY.integrable_mul hβZ
  have hZZ : Integrable (fun ω ↦ ⟪β, Z ω⟫ ^ 2) P := hβZ.integrable_sq
  have hexp : ∫ ω, (Y ω - ⟪β, Z ω⟫) ^ 2 ∂P =
      (∫ ω, Y ω ^ 2 ∂P) - 2 * ∫ ω, Y ω * ⟪β, Z ω⟫ ∂P + ∫ ω, ⟪β, Z ω⟫ ^ 2 ∂P := by
    have hfun : (fun ω ↦ (Y ω - ⟪β, Z ω⟫) ^ 2) =
        fun ω ↦ Y ω ^ 2 - 2 * (Y ω * ⟪β, Z ω⟫) + ⟪β, Z ω⟫ ^ 2 := by ext ω; ring
    rw [hfun, integral_add (f := fun ω ↦ Y ω ^ 2 - 2 * (Y ω * ⟪β, Z ω⟫))
        (g := fun ω ↦ ⟪β, Z ω⟫ ^ 2) (hY2.sub (hYZ.const_mul 2)) hZZ,
      integral_sub (f := fun ω ↦ Y ω ^ 2) (g := fun ω ↦ 2 * (Y ω * ⟪β, Z ω⟫))
        hY2 (hYZ.const_mul 2), integral_const_mul]
  have hcross : ∫ ω, Y ω * ⟪β, Z ω⟫ ∂P = ⟪β, c⟫ := by
    have hcoord_mem : ∀ k : ι, MemLp (fun ω ↦ Z ω k) 2 P := fun k ↦
      (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hZ
    have hsum_fn : (fun ω ↦ Y ω * ⟪β, Z ω⟫) = fun ω ↦ ∑ k : ι, β k * (Y ω * Z ω k) := by
      ext ω; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_fn, integral_finsetSum (f := fun k ω ↦ β k * (Y ω * Z ω k)) Finset.univ fun k _ ↦
      (hY.integrable_mul (hcoord_mem k)).const_mul _]
    simp only [integral_const_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, c]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hquad : ∫ ω, ⟪β, Z ω⟫ ^ 2 ∂P = ⟪β, SigmaZ.toEuclideanLin β⟫ := by
    have hsq_fn : (fun ω ↦ ⟪β, Z ω⟫ ^ 2) = fun ω ↦ ⟪β, Z ω⟫ * ⟪β, Z ω⟫ := by ext ω; ring
    rw [hsq_fn, ← hSigma_eq β β]
  have hmul_inv : SigmaZ * SigmaZ⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSigma.det_pos.ne')
  have hSigmaβstar : SigmaZ.toEuclideanLin β_star = c := by
    dsimp only [β_star]
    change ((Matrix.toLpLin 2 2 SigmaZ).comp (Matrix.toLpLin 2 2 SigmaZ⁻¹)) c = c
    rw [← Matrix.toLpLin_mul_same, hmul_inv, Matrix.toLpLin_one, LinearMap.id_apply]
  have hsymm : ∀ u v : EuclideanSpace ℝ ι,
      ⟪u, SigmaZ.toEuclideanLin v⟫ = ⟪v, SigmaZ.toEuclideanLin u⟫ := fun u v ↦ by
    rw [hSigma_eq u v, hSigma_eq v u]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
  have hbilin : ⟪β - β_star, SigmaZ.toEuclideanLin (β - β_star)⟫ =
      ⟪β, SigmaZ.toEuclideanLin β⟫ - 2 * ⟪β, c⟫ + ⟪c, SigmaZ⁻¹.toEuclideanLin c⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hSigmaβstar,
      hsymm β_star β, hSigmaβstar, real_inner_comm β_star c]
    dsimp only [β_star]; ring
  rw [hexp, hcross, hquad, hbilin]; ring

omit [IsProbabilityMeasure P] in
/-- The mean-squared prediction error is bounded below by
`𝔼[Y^2] - ⟪c, SigmaZ⁻¹ c⟫` for every weight vector `β`. -/
theorem integral_sub_inner_sq_ge {Z : Ω → EuclideanSpace ℝ ι} (hZ : MemLp Z 2 P)
    {SigmaZ : Matrix ι ι ℝ}
    (hSigma_eq : ∀ u v : EuclideanSpace ℝ ι,
      ⟪u, SigmaZ.toEuclideanLin v⟫ = ∫ ω, ⟪u, Z ω⟫ * ⟪v, Z ω⟫ ∂P)
    (hSigma : SigmaZ.PosDef) {Y : Ω → ℝ} (hY : MemLp Y 2 P) (β : EuclideanSpace ℝ ι) :
    let c : EuclideanSpace ℝ ι := WithLp.toLp 2 fun k ↦ ∫ ω, Y ω * Z ω k ∂P
    (∫ ω, Y ω ^ 2 ∂P) - ⟪c, SigmaZ⁻¹.toEuclideanLin c⟫ ≤ ∫ ω, (Y ω - ⟪β, Z ω⟫) ^ 2 ∂P := by
  intro c
  rw [integral_sub_inner_sq_eq hZ hSigma_eq hSigma hY β]
  have hnonneg : 0 ≤ ⟪β - SigmaZ⁻¹.toEuclideanLin c,
      SigmaZ.toEuclideanLin (β - SigmaZ⁻¹.toEuclideanLin c)⟫ := by
    have hmul : (SigmaZ.toEuclideanLin (β - SigmaZ⁻¹.toEuclideanLin c)).ofLp =
        SigmaZ.mulVec (β - SigmaZ⁻¹.toEuclideanLin c).ofLp := by
      simpa only [Matrix.toLin'_apply] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2) SigmaZ (β - SigmaZ⁻¹.toEuclideanLin c)
    rw [PiLp.inner_apply, hmul]
    simpa [dotProduct, mul_comm] using
      hSigma.posSemidef.dotProduct_mulVec_nonneg (β - SigmaZ⁻¹.toEuclideanLin c).ofLp
  linarith

omit [IsProbabilityMeasure P] in
/-- The population regression vector `β^* = SigmaZ⁻¹ c` achieves the minimum mean-squared error
`𝔼[Y^2] - ⟪c, SigmaZ⁻¹ c⟫`. -/
theorem integral_sub_inner_sq_minimizer {Z : Ω → EuclideanSpace ℝ ι} (hZ : MemLp Z 2 P)
    {SigmaZ : Matrix ι ι ℝ}
    (hSigma_eq : ∀ u v : EuclideanSpace ℝ ι,
      ⟪u, SigmaZ.toEuclideanLin v⟫ = ∫ ω, ⟪u, Z ω⟫ * ⟪v, Z ω⟫ ∂P)
    (hSigma : SigmaZ.PosDef) {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    let c : EuclideanSpace ℝ ι := WithLp.toLp 2 fun k ↦ ∫ ω, Y ω * Z ω k ∂P
    let β_star : EuclideanSpace ℝ ι := SigmaZ⁻¹.toEuclideanLin c
    ∫ ω, (Y ω - ⟪β_star, Z ω⟫) ^ 2 ∂P = (∫ ω, Y ω ^ 2 ∂P) - ⟪c, SigmaZ⁻¹.toEuclideanLin c⟫ := by
  intro c β_star
  rw [integral_sub_inner_sq_eq hZ hSigma_eq hSigma hY β_star]
  have hzero : β_star - SigmaZ⁻¹.toEuclideanLin c = 0 := sub_self _
  rw [hzero, map_zero, inner_zero_left, add_zero]

omit [IsProbabilityMeasure P] in
/-- `𝔼[Y^2] - ⟪c, SigmaZ⁻¹ c⟫` is the least value of `β ↦ 𝔼[(Y - ⟪β, Z⟫)^2]`. -/
theorem isLeast_integral_sub_inner_sq {Z : Ω → EuclideanSpace ℝ ι} (hZ : MemLp Z 2 P)
    {SigmaZ : Matrix ι ι ℝ}
    (hSigma_eq : ∀ u v : EuclideanSpace ℝ ι,
      ⟪u, SigmaZ.toEuclideanLin v⟫ = ∫ ω, ⟪u, Z ω⟫ * ⟪v, Z ω⟫ ∂P)
    (hSigma : SigmaZ.PosDef) {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    let c : EuclideanSpace ℝ ι := WithLp.toLp 2 fun k ↦ ∫ ω, Y ω * Z ω k ∂P
    IsLeast (Set.range fun β : EuclideanSpace ℝ ι ↦ ∫ ω, (Y ω - ⟪β, Z ω⟫) ^ 2 ∂P)
      ((∫ ω, Y ω ^ 2 ∂P) - ⟪c, SigmaZ⁻¹.toEuclideanLin c⟫) := by
  intro c
  refine ⟨⟨SigmaZ⁻¹.toEuclideanLin c, integral_sub_inner_sq_minimizer hZ hSigma_eq hSigma hY⟩, ?_⟩
  rintro _ ⟨β, rfl⟩
  exact integral_sub_inner_sq_ge hZ hSigma_eq hSigma hY β

omit [IsProbabilityMeasure P] in
/-- Uniqueness of the population least-squares minimizer:
`𝔼[(Y - ⟪β, Z⟫)^2]` attains its minimum `𝔼[Y^2] - ⟪c, SigmaZ⁻¹ c⟫` if and only if
`β = SigmaZ⁻¹ c`. -/
theorem integral_sub_inner_sq_eq_min_iff {Z : Ω → EuclideanSpace ℝ ι} (hZ : MemLp Z 2 P)
    {SigmaZ : Matrix ι ι ℝ}
    (hSigma_eq : ∀ u v : EuclideanSpace ℝ ι,
      ⟪u, SigmaZ.toEuclideanLin v⟫ = ∫ ω, ⟪u, Z ω⟫ * ⟪v, Z ω⟫ ∂P)
    (hSigma : SigmaZ.PosDef) {Y : Ω → ℝ} (hY : MemLp Y 2 P) (β : EuclideanSpace ℝ ι) :
    let c : EuclideanSpace ℝ ι := WithLp.toLp 2 fun k ↦ ∫ ω, Y ω * Z ω k ∂P
    ∫ ω, (Y ω - ⟪β, Z ω⟫) ^ 2 ∂P = (∫ ω, Y ω ^ 2 ∂P) - ⟪c, SigmaZ⁻¹.toEuclideanLin c⟫ ↔
      β = SigmaZ⁻¹.toEuclideanLin c := by
  intro c
  constructor
  · intro heq
    rw [integral_sub_inner_sq_eq hZ hSigma_eq hSigma hY β] at heq
    have hq0 : ⟪β - SigmaZ⁻¹.toEuclideanLin c,
        SigmaZ.toEuclideanLin (β - SigmaZ⁻¹.toEuclideanLin c)⟫ = 0 := by linarith
    by_contra hne
    have hdiff_ne : (β - SigmaZ⁻¹.toEuclideanLin c).ofLp ≠ 0 := by
      intro h0
      exact hne (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0))
    have hpos : 0 < ⟪β - SigmaZ⁻¹.toEuclideanLin c,
        SigmaZ.toEuclideanLin (β - SigmaZ⁻¹.toEuclideanLin c)⟫ := by
      have hmul : (SigmaZ.toEuclideanLin (β - SigmaZ⁻¹.toEuclideanLin c)).ofLp =
          SigmaZ.mulVec (β - SigmaZ⁻¹.toEuclideanLin c).ofLp := by
        simpa only [Matrix.toLin'_apply] using
          Matrix.ofLp_toLpLin (p := 2) (q := 2) SigmaZ (β - SigmaZ⁻¹.toEuclideanLin c)
      rw [PiLp.inner_apply, hmul]
      simpa [dotProduct, mul_comm] using hSigma.dotProduct_mulVec_pos hdiff_ne
    linarith
  · rintro rfl
    exact integral_sub_inner_sq_minimizer hZ hSigma_eq hSigma hY

end LeastSquaresProjection

/-! ### 3. Population Second Moments and Limiting Blocks -/

section PopulationLimits

variable {d : ℕ}

/-- Population parent Gram matrix `𝔼[P_j(S, X) P_j(S, X)ᵀ]` under `semLaw A_star σ`. -/
@[expose] def popParentGram (D : CausalDAG d) (A_star : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (j : Fin d) : Matrix (D.ParentIdx j) (D.ParentIdx j) ℝ :=
  Matrix.of fun p q ↦ semCov A_star σ p.1 q.1

lemma popParentGram_def (D : CausalDAG d) (A_star : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) (j : Fin d) :
    popParentGram D A_star σ j = Matrix.of fun p q ↦ semCov A_star σ p.1 q.1 := rfl

@[simp, grind =]
theorem popParentGram_apply (D : CausalDAG d) (A_star : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (j : Fin d) (p q : D.ParentIdx j) :
    popParentGram D A_star σ j p q = semCov A_star σ p.1 q.1 := rfl

/-- Population cross-covariance vector `𝔼[X(j) P_j(S, X)]` under `semLaw A_star σ`. -/
@[expose] def popCrossCov (D : CausalDAG d) (A_star : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (j : Fin d) : EuclideanSpace ℝ (D.ParentIdx j) :=
  WithLp.toLp 2 fun p ↦ semCov A_star σ j p.1

lemma popCrossCov_def (D : CausalDAG d) (A_star : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) (j : Fin d) :
    popCrossCov D A_star σ j = WithLp.toLp 2 fun p ↦ semCov A_star σ j p.1 := rfl

@[simp, grind =]
theorem popCrossCov_apply (D : CausalDAG d) (A_star : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (j : Fin d) (p : D.ParentIdx j) :
    popCrossCov D A_star σ j p = semCov A_star σ j p.1 := rfl

/-- Limiting scaled posterior covariance block `Σ_∞^{(j)}(S) = σ^2 𝔼[P_j(S, X) P_j(S, X)ᵀ]⁻¹`. -/
@[expose] def limitSigmaBlock (D : CausalDAG d) (A_star : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (j : Fin d) : Matrix (D.ParentIdx j) (D.ParentIdx j) ℝ :=
  (σ ^ 2) • (popParentGram D A_star σ j)⁻¹

lemma limitSigmaBlock_def (D : CausalDAG d) (A_star : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (j : Fin d) :
    limitSigmaBlock D A_star σ j = (σ ^ 2) • (popParentGram D A_star σ j)⁻¹ := rfl

/-- Limiting posterior mean block `μ_∞^{(j)}(S) = 𝔼[P_j(S, X) P_j(S, X)ᵀ]⁻¹ 𝔼[X(j) P_j(S, X)]`. -/
@[expose] def limitMuBlock (D : CausalDAG d) (A_star : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (j : Fin d) : EuclideanSpace ℝ (D.ParentIdx j) :=
  (popParentGram D A_star σ j)⁻¹.toEuclideanLin (popCrossCov D A_star σ j)

lemma limitMuBlock_def (D : CausalDAG d) (A_star : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) (j : Fin d) :
    limitMuBlock D A_star σ j =
      (popParentGram D A_star σ j)⁻¹.toEuclideanLin (popCrossCov D A_star σ j) := rfl

/-- Limiting normalized exponent block
`T_∞^{(j)}(S) = σ⁻² ⟪𝔼[X(j) P_j(S, X)], 𝔼[P_j(S, X) P_j(S, X)ᵀ]⁻¹ 𝔼[X(j) P_j(S, X)]⟫`. -/
@[expose] def limitTBlock (D : CausalDAG d) (A_star : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (j : Fin d) : ℝ :=
  (σ ^ 2)⁻¹ *
    ⟪popCrossCov D A_star σ j,
      (popParentGram D A_star σ j)⁻¹.toEuclideanLin (popCrossCov D A_star σ j)⟫

lemma limitTBlock_def (D : CausalDAG d) (A_star : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) (j : Fin d) :
    limitTBlock D A_star σ j =
      (σ ^ 2)⁻¹ *
        ⟪popCrossCov D A_star σ j,
          (popParentGram D A_star σ j)⁻¹.toEuclideanLin (popCrossCov D A_star σ j)⟫ := rfl

/-- Limiting edge weight assignment `μ_∞(S)` assembled across all nodes `j : Fin d`. -/
@[expose] def limitWeights (D : CausalDAG d) (A_star : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    ∀ j : Fin d, D.ParentIdx j → ℝ :=
  fun j p ↦ limitMuBlock D A_star σ j p

lemma limitWeights_def (D : CausalDAG d) (A_star : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    limitWeights D A_star σ = fun j p ↦ limitMuBlock D A_star σ j p := rfl

@[simp, grind =]
theorem limitWeights_apply (D : CausalDAG d) (A_star : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (j : Fin d) (p : D.ParentIdx j) :
    limitWeights D A_star σ j p = limitMuBlock D A_star σ j p := rfl

/-- Limiting projected structural equation matrix `A(S) = m(S, μ_∞(S))`. -/
@[expose] def limitSemMatrix (D : CausalDAG d) (A_star : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  D.semMatrix (limitWeights D A_star σ)

lemma limitSemMatrix_def (D : CausalDAG d) (A_star : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    limitSemMatrix D A_star σ = D.semMatrix (limitWeights D A_star σ) := rfl

/-- Whenever `A_star` is DAG-supported and `0 < σ`, `popParentGram D A_star σ j` is positive
definite. -/
theorem posDef_popParentGram {D_star : CausalDAG d} {A_star : Matrix (Fin d) (Fin d) ℝ}
    (hA_star : ∀ j i, A_star j i ≠ 0 → D_star.1.Adj i j) {σ : ℝ} (hσ : 0 < σ)
    (D : CausalDAG d) (j : Fin d) : (popParentGram D A_star σ j).PosDef := by
  have hsub : popParentGram D A_star σ j = (semCov A_star σ).submatrix Subtype.val Subtype.val := by
    ext p q; rfl
  rw [hsub]
  exact (posDef_semCov hA_star hσ).submatrix Subtype.val_injective

/-- Under `semLaw A_star σ`, the second-moment entry `𝔼[X(a) X(b)]` equals `semCov A_star σ a b`. -/
theorem integral_coord_mul_eq_semCov {D_star : CausalDAG d} {A_star : Matrix (Fin d) (Fin d) ℝ}
    (hA_star : ∀ j i, A_star j i ≠ 0 → D_star.1.Adj i j) {σ : ℝ} (hσ : 0 < σ) (a b : Fin d) :
    ∫ x, x a * x b ∂semLaw A_star σ = semCov A_star σ a b := by
  have hS : (semCov A_star σ).PosSemidef := (posDef_semCov hA_star hσ).posSemidef
  have hcov := congrFun (congrFun (covMatrix_multivariateGaussian 0 hS) a) b
  rw [covMatrix_apply, covariance, integral_eval_multivariateGaussian,
    integral_eval_multivariateGaussian] at hcov
  simpa only [Pi.zero_apply, WithLp.ofLp_zero, sub_zero, ← semLaw_def] using hcov

private lemma memLp_parentVec_semLaw (D : CausalDAG d) (A_star : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (j : Fin d) : MemLp (D.parentVec j) 2 (semLaw A_star σ) := by
  have hid : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
      (semLaw A_star σ) := by rw [semLaw_def]; exact IsGaussian.memLp_id _ 2 (by simp)
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (D.ParentIdx j) :=
    LinearMap.toContinuousLinearMap
      { toFun := D.parentVec j, map_add' := fun _ _ ↦ by ext p; simp,
        map_smul' := fun _ _ ↦ by ext p; simp }
  exact L.comp_memLp' hid

private lemma memLp_coord_semLaw (A_star : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) (j : Fin d) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) 2 (semLaw A_star σ) := by
  have hid : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
      (semLaw A_star σ) := by rw [semLaw_def]; exact IsGaussian.memLp_id _ 2 (by simp)
  exact (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hid

/-- Quadratic form representation of `popParentGram D A_star σ j` under `semLaw A_star σ`. -/
theorem integral_parentVec_outer_eq_popParentGram {D_star : CausalDAG d}
    {A_star : Matrix (Fin d) (Fin d) ℝ} (hA_star : ∀ j i, A_star j i ≠ 0 → D_star.1.Adj i j)
    {σ : ℝ} (hσ : 0 < σ) (D : CausalDAG d) (j : Fin d)
    (u v : EuclideanSpace ℝ (D.ParentIdx j)) :
    ⟪u, (popParentGram D A_star σ j).toEuclideanLin v⟫ =
      ∫ x, ⟪u, D.parentVec j x⟫ * ⟪v, D.parentVec j x⟫ ∂semLaw A_star σ := by
  have hcoord : ∀ a : Fin d, MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x a) 2 (semLaw A_star σ) :=
    memLp_coord_semLaw A_star σ
  have hsum_fn : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪u, D.parentVec j x⟫ * ⟪v, D.parentVec j x⟫) =
      fun x ↦ ∑ p : D.ParentIdx j, ∑ q : D.ParentIdx j, (u p * v q) * (x p.1 * x q.1) := by
    ext x; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, CausalDAG.parentVec_apply]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hint_inner : ∀ p : D.ParentIdx j,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∑ q : D.ParentIdx j, (u p * v q) * (x p.1 * x q.1)) (semLaw A_star σ) := fun p ↦
    integrable_finsetSum Finset.univ fun q _ ↦
      ((hcoord p.1).integrable_mul (hcoord q.1)).const_mul _
  have hint_eq : ∫ x, ⟪u, D.parentVec j x⟫ * ⟪v, D.parentVec j x⟫ ∂semLaw A_star σ =
      ∫ x, ∑ p : D.ParentIdx j, ∑ q : D.ParentIdx j,
        (u p * v q) * (x p.1 * x q.1) ∂semLaw A_star σ :=
    integral_congr_ae (Eventually.of_forall fun x ↦ congrFun hsum_fn x)
  rw [hint_eq, integral_finsetSum Finset.univ fun p _ ↦ hint_inner p]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, popParentGram_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun q _ ↦
    ((hcoord p.1).integrable_mul (hcoord q.1)).const_mul _]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [integral_const_mul, integral_coord_mul_eq_semCov hA_star hσ]; ring

/-- Cross-covariance vector identity for `popCrossCov D A_star σ j` under `semLaw A_star σ`. -/
theorem integral_coord_mul_parentVec_eq_popCrossCov {D_star : CausalDAG d}
    {A_star : Matrix (Fin d) (Fin d) ℝ} (hA_star : ∀ j i, A_star j i ≠ 0 → D_star.1.Adj i j)
    {σ : ℝ} (hσ : 0 < σ) (D : CausalDAG d) (j : Fin d) :
    (WithLp.toLp 2 fun p : D.ParentIdx j ↦ ∫ x, x j * D.parentVec j x p ∂semLaw A_star σ) =
      popCrossCov D A_star σ j := by
  ext p
  simp only [CausalDAG.parentVec_apply, popCrossCov_apply]
  exact integral_coord_mul_eq_semCov hA_star hσ j p.1

/-- Residual characterization of `limitTBlock`:
`T_∞^{(j)}(S) = σ⁻² (𝔼[X(j)^2] - 𝔼[(X(j) - ⟪μ_∞^{(j)}(S), P_j(S, X)⟫)^2])`. -/
theorem limitTBlock_eq_sub_min_residual {D_star : CausalDAG d} {A_star : Matrix (Fin d) (Fin d) ℝ}
    (hA_star : ∀ j i, A_star j i ≠ 0 → D_star.1.Adj i j) {σ : ℝ} (hσ : 0 < σ)
    (D : CausalDAG d) (j : Fin d) :
    limitTBlock D A_star σ j =
      (σ ^ 2)⁻¹ * (semCov A_star σ j j -
        ∫ x, (x j - ⟪limitMuBlock D A_star σ j, D.parentVec j x⟫) ^ 2 ∂semLaw A_star σ) := by
  let _ : IsProbabilityMeasure (semLaw A_star σ) := by rw [semLaw_def]; infer_instance
  have hmin := integral_sub_inner_sq_minimizer (memLp_parentVec_semLaw D A_star σ j)
    (integral_parentVec_outer_eq_popParentGram hA_star hσ D j)
    (posDef_popParentGram hA_star hσ D j) (memLp_coord_semLaw A_star σ j)
  rw [integral_coord_mul_parentVec_eq_popCrossCov hA_star hσ D j] at hmin
  have hj2 : ∫ x, x j ^ 2 ∂semLaw A_star σ = semCov A_star σ j j := by
    have hsq : (fun x : EuclideanSpace ℝ (Fin d) ↦ x j ^ 2) = fun x ↦ x j * x j := by ext x; ring
    rw [hsq, integral_coord_mul_eq_semCov hA_star hσ j j]
  rw [limitTBlock_def, limitMuBlock_def, hmin, hj2]; ring

/-- **Unique argmin characterization of `μ_∞^{(j)}(S)`** (Proposition 2):
`limitMuBlock D A_star σ j` is the unique minimizer of
`η ↦ 𝔼[(X(j) - ⟪η, P_j(S, X)⟫)^2]` under `semLaw A_star σ`. -/
theorem isLeast_and_unique_limitMuBlock {D_star : CausalDAG d}
    {A_star : Matrix (Fin d) (Fin d) ℝ}
    (hA_star : ∀ j i, A_star j i ≠ 0 → D_star.1.Adj i j) {σ : ℝ} (hσ : 0 < σ)
    (D : CausalDAG d) (j : Fin d) :
    (∀ η : EuclideanSpace ℝ (D.ParentIdx j),
      ∫ x, (x j - ⟪limitMuBlock D A_star σ j, D.parentVec j x⟫) ^ 2 ∂semLaw A_star σ ≤
        ∫ x, (x j - ⟪η, D.parentVec j x⟫) ^ 2 ∂semLaw A_star σ) ∧
    (∀ η : EuclideanSpace ℝ (D.ParentIdx j),
      ∫ x, (x j - ⟪η, D.parentVec j x⟫) ^ 2 ∂semLaw A_star σ =
        ∫ x, (x j - ⟪limitMuBlock D A_star σ j, D.parentVec j x⟫) ^ 2 ∂semLaw A_star σ ↔
        η = limitMuBlock D A_star σ j) := by
  have hmin := integral_sub_inner_sq_minimizer (memLp_parentVec_semLaw D A_star σ j)
    (integral_parentVec_outer_eq_popParentGram hA_star hσ D j)
    (posDef_popParentGram hA_star hσ D j) (memLp_coord_semLaw A_star σ j)
  rw [integral_coord_mul_parentVec_eq_popCrossCov hA_star hσ D j] at hmin
  dsimp only at hmin
  refine ⟨fun η ↦ ?_, fun η ↦ ?_⟩
  · have hge := integral_sub_inner_sq_ge (memLp_parentVec_semLaw D A_star σ j)
      (integral_parentVec_outer_eq_popParentGram hA_star hσ D j)
      (posDef_popParentGram hA_star hσ D j) (memLp_coord_semLaw A_star σ j) η
    rw [integral_coord_mul_parentVec_eq_popCrossCov hA_star hσ D j] at hge
    dsimp only at hge
    rw [limitMuBlock_def, hmin]
    exact hge
  · have hiff := integral_sub_inner_sq_eq_min_iff (memLp_parentVec_semLaw D A_star σ j)
      (integral_parentVec_outer_eq_popParentGram hA_star hσ D j)
      (posDef_popParentGram hA_star hσ D j) (memLp_coord_semLaw A_star σ j) η
    rw [integral_coord_mul_parentVec_eq_popCrossCov hA_star hσ D j] at hiff
    dsimp only at hiff
    rw [limitMuBlock_def, hmin]
    exact hiff

end PopulationLimits

/-! ### 4. Almost-Sure LIL Asymptotics and True-Model Self-Consistency -/

section BlockAsymptotics

variable {d : ℕ}

private lemma exists_ae_eventually_abs_sum_mul_sub_semCov_le_all
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D_star : CausalDAG d} {A_star : Matrix (Fin d) (Fin d) ℝ}
    (hA_star : ∀ j i, A_star j i ≠ 0 → D_star.1.Adj i j) {σ : ℝ} (hσ : 0 < σ)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (semLaw A_star σ) P) :
    ∃ C₀ > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ a b : Fin d,
      |∑ i ∈ Finset.range n, (X i ω a * X i ω b - semCov A_star σ a b)| ≤
        C₀ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have hS : (semCov A_star σ).PosSemidef := (posDef_semCov hA_star hσ).posSemidef
  choose C hC_pos hae using fun p : Fin d × Fin d ↦
    hind.exists_ae_eventually_abs_sum_mul_sub_cov_le_multivariateGaussian hX hS p.1 p.2
  let C₀ : ℝ := 1 + ∑ p : Fin d × Fin d, C p
  have hC₀_pos : 0 < C₀ := by
    have hsum : 0 ≤ ∑ p : Fin d × Fin d, C p := Finset.sum_nonneg fun p _ ↦ (hC_pos p).le
    linarith
  refine ⟨C₀, hC₀_pos, ?_⟩
  rw [← eventually_all] at hae
  filter_upwards [hae] with ω hω
  rw [← eventually_all] at hω
  filter_upwards [hω] with n hn a b
  have hle : C (a, b) ≤ C₀ := by
    have hmem := Finset.single_le_sum (fun p _ ↦ (hC_pos p).le) (Finset.mem_univ (a, b))
    linarith
  exact (hn (a, b)).trans (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))

private lemma semPosteriorSigmaBlock_expansion {D : CausalDAG d} {j : Fin d}
    (G : Matrix (D.ParentIdx j) (D.ParentIdx j) ℝ) (hG : G.PosDef) {σ σw : ℝ} (hσ : 0 < σ)
    {n : ℕ} (hn : 1 ≤ n) (xs : Fin n → EuclideanSpace ℝ (Fin d)) :
    let L_n : Matrix (D.ParentIdx j) (D.ParentIdx j) ℝ :=
      (σ ^ 2)⁻¹ • ∑ i : Fin n,
        (Matrix.vecMulVec (D.parentVec j (xs i)).ofLp (D.parentVec j (xs i)).ofLp - G)
    let Q_n : Matrix (D.ParentIdx j) (D.ParentIdx j) ℝ :=
      -(((σ ^ 2) / (n : ℝ)) • (G⁻¹ * ((σw ^ 2)⁻¹ • 1 + L_n)))
    ‖Q_n‖ < 1 →
      semPosteriorSigmaBlock D σ σw xs j = ((σ ^ 2) / (n : ℝ)) • ((1 - Q_n)⁻¹ * G⁻¹) := by
  intro L_n Q_n hQn
  have hGGinv : G * G⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne')
  have hQQinv : (1 - Q_n) * (1 - Q_n)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_opNorm_lt_one hQn))
  have hscale : ((n : ℝ) * (σ ^ 2)⁻¹) * ((σ ^ 2) / (n : ℝ)) = 1 := by
    field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0), pow_ne_zero 2 hσ.ne']
  have hprec : semPosteriorPrecisionBlock D σ σw xs j =
      (((n : ℝ) * (σ ^ 2)⁻¹) • G) * (1 - Q_n) := by
    rw [sub_neg_eq_add, Matrix.mul_add, Matrix.mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
      hscale, one_smul, ← Matrix.mul_assoc, hGGinv, Matrix.one_mul, semPosteriorPrecisionBlock_def]
    dsimp only [L_n]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_sub, smul_smul, mul_comm (σ ^ 2)⁻¹]
    abel
  rw [semPosteriorSigmaBlock_def]
  apply Matrix.inv_eq_right_inv
  rw [hprec]
  calc ((((n : ℝ) * (σ ^ 2)⁻¹) • G) * (1 - Q_n)) * (((σ ^ 2) / (n : ℝ)) • ((1 - Q_n)⁻¹ * G⁻¹))
      = (((n : ℝ) * (σ ^ 2)⁻¹) * ((σ ^ 2) / (n : ℝ))) •
          (G * ((1 - Q_n) * (1 - Q_n)⁻¹) * G⁻¹) := by
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.mul_assoc]; congr 1; ring
    _ = 1 := by rw [hscale, one_smul, hQQinv, Matrix.mul_one, hGGinv]

private lemma semPosteriorBBlock_expansion (D : CausalDAG d) (A_star : Matrix (Fin d) (Fin d) ℝ)
    {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) (xs : Fin n → EuclideanSpace ℝ (Fin d))
    (j : Fin d) :
    let ell_n : EuclideanSpace ℝ (D.ParentIdx j) :=
      WithLp.toLp 2 fun p : D.ParentIdx j ↦
        ∑ i : Fin n, (xs i j * xs i p.1 - semCov A_star σ j p.1)
    semPosteriorBBlock D σ xs j =
      (n : ℝ) • ((σ ^ 2)⁻¹ • (popCrossCov D A_star σ j + (n : ℝ)⁻¹ • ell_n)) := by
  intro ell_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  ext p
  rw [semPosteriorBBlock_def]
  change (σ ^ 2)⁻¹ *
      (EuclideanSpace.proj (𝕜 := ℝ) p (∑ i : Fin n, xs i j • D.parentVec j (xs i))) =
    (n : ℝ) * ((σ ^ 2)⁻¹ * (semCov A_star σ j p.1 +
      (n : ℝ)⁻¹ * ∑ i : Fin n, (xs i j * xs i p.1 - semCov A_star σ j p.1)))
  rw [map_sum]
  simp only [map_smul, EuclideanSpace.coe_proj, CausalDAG.parentVec_apply, smul_eq_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hn_pos.ne']; ring

private lemma dc_norm_bound_of_lil (D : CausalDAG d) (A_star : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (j : Fin d) {C₀ : ℝ} (hC₀ : 0 < C₀) {n : ℕ} (hn1 : 1 ≤ n)
    (xseq : ℕ → EuclideanSpace ℝ (Fin d))
    (hlil : ∀ a b : Fin d,
      |∑ i ∈ Finset.range n, (xseq i a * xseq i b - semCov A_star σ a b)| ≤
        C₀ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) :
    let ell_n : EuclideanSpace ℝ (D.ParentIdx j) :=
      WithLp.toLp 2 fun p : D.ParentIdx j ↦
        ∑ i : Fin n, (xseq i j * xseq i p.1 - semCov A_star σ j p.1)
    ‖(n : ℝ)⁻¹ • ell_n‖ ≤
      ((Fintype.card (D.ParentIdx j) : ℝ) * C₀) *
        (Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ)) := by
  intro ell_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hell : ‖ell_n‖ ≤
      (Fintype.card (D.ParentIdx j) : ℝ) *
        (C₀ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
    euclidean_norm_le_card_mul_of_abs_le (by positivity) fun p ↦ by
      change |∑ i : Fin n, (xseq i j * xseq i p.1 - semCov A_star σ j p.1)| ≤ _
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ xseq i j * xseq i p.1 - semCov A_star σ j p.1) n]
      exact hlil j p.1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos), inv_mul_eq_div]
  calc ‖ell_n‖ / (n : ℝ)
      ≤ ((Fintype.card (D.ParentIdx j) : ℝ) *
          (C₀ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))))) / (n : ℝ) :=
        div_le_div_of_nonneg_right hell hn_pos.le
    _ = ((Fintype.card (D.ParentIdx j) : ℝ) * C₀) *
          (Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ)) := by ring

/-- **Posterior covariance block LIL rate**: almost surely eventually,
`‖n Σ_w^{(j)}(S, X^n) - Σ_∞^{(j)}(S)‖ ≤ C √(log log n / n)`. -/
theorem exists_norm_nsmul_semPosteriorSigmaBlock_sub_le_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D_star : CausalDAG d} {A_star : Matrix (Fin d) (Fin d) ℝ}
    (hA_star : ∀ j i, A_star j i ≠ 0 → D_star.1.Adj i j) {σ σw : ℝ} (hσ : 0 < σ) (hσw : 0 < σw)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (semLaw A_star σ) P) (D : CausalDAG d) (j : Fin d) :
    ∃ C > 0, ∀ᵐ ω ∂P, ∀ᶠ (n : ℕ) in atTop,
      ‖(n : ℝ) • semPosteriorSigmaBlock D σ σw (fun i : Fin n ↦ X i ω) j -
          limitSigmaBlock D A_star σ j‖ ≤
        C * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
  let G := popParentGram D A_star σ j
  have hG : G.PosDef := posDef_popParentGram hA_star hσ D j
  obtain ⟨C₀, hC₀_pos, hae⟩ := exists_ae_eventually_abs_sum_mul_sub_semCov_le_all hA_star hσ hind hX
  let m : ℝ := Fintype.card (D.ParentIdx j)
  let K_Q : ℝ := (σ ^ 2) * ‖G⁻¹‖ * ((σw ^ 2)⁻¹ + m * ((σ ^ 2)⁻¹ * C₀)) + 1
  let C_sig : ℝ := σ ^ 2 * (2 * K_Q) * ‖G⁻¹‖ + 1
  have hK_Q_pos : 0 < K_Q := by positivity
  have hlim : Tendsto (fun n : ℕ ↦
      K_Q * (Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_sqrt_mul_log_log_div_atTop.const_mul K_Q
  have hev_half : ∀ᶠ n : ℕ in atTop,
      K_Q * (Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ)) ≤ 1 / 2 :=
    ((tendsto_order.mp hlim).2 (1 / 2) (by norm_num)).mono fun _ h ↦ h.le
  refine ⟨C_sig, by positivity, ?_⟩
  filter_upwards [hae] with ω hω
  filter_upwards [hω, eventually_ge_atTop 16, hev_half] with n hn hn16 hhalf
  have hn1 : 1 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hlog_ge : 1 ≤ Real.log (Real.log (n : ℝ)) := (one_lt_log_log_of_sixteen_le hn16).le
  have hrad_ge : 1 ≤ Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
  let xs : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ X i ω
  let L_n : Matrix (D.ParentIdx j) (D.ParentIdx j) ℝ :=
    (σ ^ 2)⁻¹ • ∑ i : Fin n,
      (Matrix.vecMulVec (D.parentVec j (xs i)).ofLp (D.parentVec j (xs i)).ofLp - G)
  let Q_n : Matrix (D.ParentIdx j) (D.ParentIdx j) ℝ :=
    -(((σ ^ 2) / (n : ℝ)) • (G⁻¹ * ((σw ^ 2)⁻¹ • 1 + L_n)))
  have hL_norm : ‖L_n‖ ≤ m * ((σ ^ 2)⁻¹ * C₀ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
    l2_opNorm_le_card_mul_of_abs_le (by positivity) fun p q ↦ by
      have hent : L_n p q =
          (σ ^ 2)⁻¹ * ∑ i ∈ Finset.range n, (X i ω p.1 * X i ω q.1 - semCov A_star σ p.1 q.1) := by
        simp only [L_n, Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply,
          Matrix.vecMulVec_apply, CausalDAG.parentVec_apply, popParentGram_apply, smul_eq_mul,
          G, xs]
        rw [Fin.sum_univ_eq_sum_range
          (fun i : ℕ ↦ X i ω p.1 * X i ω q.1 - semCov A_star σ p.1 q.1) n]
      rw [hent, abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hσ)), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hn p.1 q.1) (inv_nonneg.mpr (sq_nonneg σ))
  have hQ_bound : ‖Q_n‖ ≤ K_Q * (Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ)) := by
    have h1 : ‖(σw ^ 2)⁻¹ • (1 : Matrix (D.ParentIdx j) (D.ParentIdx j) ℝ) + L_n‖ ≤
        ((σw ^ 2)⁻¹ + m * ((σ ^ 2)⁻¹ * C₀)) *
          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
      calc ‖(σw ^ 2)⁻¹ • (1 : Matrix (D.ParentIdx j) (D.ParentIdx j) ℝ) + L_n‖
          ≤ ‖(σw ^ 2)⁻¹ • (1 : Matrix (D.ParentIdx j) (D.ParentIdx j) ℝ)‖ + ‖L_n‖ := norm_add_le _ _
        _ ≤ (σw ^ 2)⁻¹ * 1 +
              m * ((σ ^ 2)⁻¹ * C₀ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
            refine add_le_add ?_ hL_norm
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hσw))]
            exact mul_le_mul_of_nonneg_left l2_opNorm_one_le (inv_nonneg.mpr (sq_nonneg σw))
        _ ≤ (σw ^ 2)⁻¹ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) +
              m * ((σ ^ 2)⁻¹ * C₀ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) := by gcongr
        _ = ((σw ^ 2)⁻¹ + m * ((σ ^ 2)⁻¹ * C₀)) *
              Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring
    have hr_nonneg : 0 ≤ Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ) :=
      div_nonneg (Real.sqrt_nonneg _) hn_pos.le
    calc ‖Q_n‖ = ((σ ^ 2) / (n : ℝ)) * ‖G⁻¹ * ((σw ^ 2)⁻¹ • 1 + L_n)‖ := by
          dsimp only [Q_n]; rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      _ ≤ ((σ ^ 2) / (n : ℝ)) * (‖G⁻¹‖ *
            ‖(σw ^ 2)⁻¹ • (1 : Matrix (D.ParentIdx j) (D.ParentIdx j) ℝ) + L_n‖) := by
          gcongr; exact norm_mul_le _ _
      _ ≤ ((σ ^ 2) * ‖G⁻¹‖ * ((σw ^ 2)⁻¹ + m * ((σ ^ 2)⁻¹ * C₀))) *
            (Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ)) := by
          calc ((σ ^ 2) / (n : ℝ)) * (‖G⁻¹‖ *
                ‖(σw ^ 2)⁻¹ • (1 : Matrix (D.ParentIdx j) (D.ParentIdx j) ℝ) + L_n‖)
              ≤ ((σ ^ 2) / (n : ℝ)) * (‖G⁻¹‖ * (((σw ^ 2)⁻¹ + m * ((σ ^ 2)⁻¹ * C₀)) *
                  Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))))) := by gcongr
            _ = _ := by ring
      _ ≤ K_Q * (Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ)) := by
          have hsub_le : (σ ^ 2) * ‖G⁻¹‖ * ((σw ^ 2)⁻¹ + m * ((σ ^ 2)⁻¹ * C₀)) ≤ K_Q := by
            dsimp only [K_Q]; linarith
          exact mul_le_mul_of_nonneg_right hsub_le hr_nonneg
  have hQ_lt : ‖Q_n‖ < 1 := lt_of_le_of_lt (hQ_bound.trans hhalf) (by norm_num)
  have hdiff : (n : ℝ) • semPosteriorSigmaBlock D σ σw xs j - limitSigmaBlock D A_star σ j =
      (σ ^ 2) • (((1 - Q_n)⁻¹ - 1) * G⁻¹) := by
    rw [semPosteriorSigmaBlock_expansion G hG hσ hn1 xs hQ_lt, limitSigmaBlock_def, smul_smul,
      mul_div_cancel₀ _ hn_pos.ne', ← smul_sub, sub_mul, one_mul]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hσ),
    ← sqrt_mul_log_log_div_eq hn3]
  have hpert : ‖(1 - Q_n)⁻¹ - 1‖ ≤ 2 * ‖Q_n‖ := by
    have hdenom : (1 : ℝ) / 2 ≤ 1 - ‖Q_n‖ := by linarith [hQ_bound.trans hhalf]
    calc ‖(1 - Q_n)⁻¹ - 1‖ ≤ ‖Q_n‖ / (1 - ‖Q_n‖) := opNorm_inv_one_sub_sub_one_le hQ_lt
      _ ≤ ‖Q_n‖ / (1 / 2) := div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hdenom
      _ = 2 * ‖Q_n‖ := by ring
  have hr_nonneg : 0 ≤ Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ) :=
    div_nonneg (Real.sqrt_nonneg _) hn_pos.le
  calc σ ^ 2 * ‖((1 - Q_n)⁻¹ - 1) * G⁻¹‖
      ≤ σ ^ 2 * (‖(1 - Q_n)⁻¹ - 1‖ * ‖G⁻¹‖) := by gcongr; exact norm_mul_le _ _
    _ ≤ σ ^ 2 * ((2 * ‖Q_n‖) * ‖G⁻¹‖) := by gcongr
    _ ≤ (σ ^ 2 * (2 * K_Q) * ‖G⁻¹‖) *
          (Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ)) := by
        calc σ ^ 2 * ((2 * ‖Q_n‖) * ‖G⁻¹‖)
            ≤ σ ^ 2 * ((2 * (K_Q *
                (Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ)))) * ‖G⁻¹‖) := by
              gcongr
          _ = _ := by ring
    _ ≤ C_sig * (Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ)) := by
        have hC_le : σ ^ 2 * (2 * K_Q) * ‖G⁻¹‖ ≤ C_sig := by dsimp only [C_sig]; linarith
        exact mul_le_mul_of_nonneg_right hC_le hr_nonneg

/-- **First-order convergence of `n Σ_w^{(j)}(S, X^n)`**: almost surely,
`(n : ℝ) • semPosteriorSigmaBlock D σ σw (fun i : Fin n ↦ X i ω) j → limitSigmaBlock D A_star σ j`.
-/
theorem tendsto_nsmul_semPosteriorSigmaBlock_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D_star : CausalDAG d} {A_star : Matrix (Fin d) (Fin d) ℝ}
    (hA_star : ∀ j i, A_star j i ≠ 0 → D_star.1.Adj i j) {σ σw : ℝ} (hσ : 0 < σ) (hσw : 0 < σw)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (semLaw A_star σ) P) (D : CausalDAG d) (j : Fin d) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        (n : ℝ) • semPosteriorSigmaBlock D σ σw (fun i : Fin n ↦ X i ω) j)
      atTop (𝓝 (limitSigmaBlock D A_star σ j)) := by
  obtain ⟨C, _, hae⟩ :=
    exists_norm_nsmul_semPosteriorSigmaBlock_sub_le_ae hA_star hσ hσw hind hX D j
  have hlim : Tendsto (fun n : ℕ ↦
      C * (Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_sqrt_mul_log_log_div_atTop.const_mul C
  filter_upwards [hae] with ω hω
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' ?_ ?_ hlim)
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · filter_upwards [hω, eventually_ge_atTop 3] with n hn hn3
    rwa [sqrt_mul_log_log_div_eq hn3]

/-- **Posterior mean block LIL rate** (Proposition 2): almost
surely eventually, `‖μ_w^{(j)}(S, X^n) - μ_∞^{(j)}(S)‖ ≤ C √(log log n / n)`. -/
theorem exists_norm_semPosteriorMuBlock_sub_le_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D_star : CausalDAG d} {A_star : Matrix (Fin d) (Fin d) ℝ}
    (hA_star : ∀ j i, A_star j i ≠ 0 → D_star.1.Adj i j) {σ σw : ℝ} (hσ : 0 < σ) (hσw : 0 < σw)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (semLaw A_star σ) P) (D : CausalDAG d) (j : Fin d) :
    ∃ C > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ‖semPosteriorMuBlock D σ σw (fun i : Fin n ↦ X i ω) j - limitMuBlock D A_star σ j‖ ≤
        C * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hae_lil⟩ :=
    exists_ae_eventually_abs_sum_mul_sub_semCov_le_all hA_star hσ hind hX
  obtain ⟨C_sig, hC_sig_pos, hae_sig⟩ :=
    exists_norm_nsmul_semPosteriorSigmaBlock_sub_le_ae hA_star hσ hσw hind hX D j
  let Sigma_inf := limitSigmaBlock D A_star σ j
  let c := popCrossCov D A_star σ j
  let C_ell : ℝ := (Fintype.card (D.ParentIdx j) : ℝ) * C₀
  let C_mu : ℝ := (σ ^ 2)⁻¹ * (‖Sigma_inf‖ * C_ell + C_sig * ‖c‖ + C_sig * C_ell) + 1
  have hev_r1 : ∀ᶠ n : ℕ in atTop,
      Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ) ≤ 1 :=
    ((tendsto_order.mp tendsto_sqrt_mul_log_log_div_atTop).2 1 zero_lt_one).mono fun _ h ↦ h.le
  refine ⟨C_mu, by positivity, ?_⟩
  filter_upwards [hae_lil, hae_sig] with ω hω_lil hω_sig
  filter_upwards [hω_lil, hω_sig, eventually_ge_atTop 3, hev_r1] with n hn_lil hn_sig hn3 hr1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let xs : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ X i ω
  let r_n : ℝ := Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ)
  let ell_n : EuclideanSpace ℝ (D.ParentIdx j) :=
    WithLp.toLp 2 fun p : D.ParentIdx j ↦
      ∑ i : Fin n, (X i ω j * X i ω p.1 - semCov A_star σ j p.1)
  let dc_n : EuclideanSpace ℝ (D.ParentIdx j) := (n : ℝ)⁻¹ • ell_n
  let dSigma_n : Matrix (D.ParentIdx j) (D.ParentIdx j) ℝ :=
    (n : ℝ) • semPosteriorSigmaBlock D σ σw xs j - Sigma_inf
  have hdc_norm : ‖dc_n‖ ≤ C_ell * r_n :=
    dc_norm_bound_of_lil D A_star σ j hC₀_pos (by omega) (fun i ↦ X i ω) hn_lil
  have hdSigma_norm : ‖dSigma_n‖ ≤ C_sig * r_n := by
    dsimp only [dSigma_n, Sigma_inf, r_n]; rwa [← sqrt_mul_log_log_div_eq hn3] at hn_sig
  have hb_eq : semPosteriorBBlock D σ xs j = (n : ℝ) • ((σ ^ 2)⁻¹ • (c + dc_n)) :=
    semPosteriorBBlock_expansion D A_star hσ (by omega) xs j
  have hmu_limit : Sigma_inf.toEuclideanLin ((σ ^ 2)⁻¹ • c) = limitMuBlock D A_star σ j := by
    dsimp only [Sigma_inf, c]
    rw [limitSigmaBlock_def, limitMuBlock_def, map_smul,
      map_smul (Matrix.toLpLin 2 2) (σ ^ 2) (popParentGram D A_star σ j)⁻¹,
      LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hσ.ne'), one_smul]
  have hmu_diff : semPosteriorMuBlock D σ σw xs j - limitMuBlock D A_star σ j =
      (σ ^ 2)⁻¹ • (Sigma_inf.toEuclideanLin dc_n + dSigma_n.toEuclideanLin c +
        dSigma_n.toEuclideanLin dc_n) := by
    have hdecomp : semPosteriorSigmaBlock D σ σw xs j = (n : ℝ)⁻¹ • (Sigma_inf + dSigma_n) := by
      dsimp only [dSigma_n]; rw [add_sub_cancel, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
    rw [semPosteriorMuBlock_def, hb_eq, hdecomp, ← hmu_limit, map_smul,
      map_smul (Matrix.toLpLin 2 2) (n : ℝ)⁻¹ (Sigma_inf + dSigma_n),
      LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul,
      map_add (Matrix.toLpLin 2 2) Sigma_inf dSigma_n, LinearMap.add_apply, map_smul, map_smul,
      map_add, map_add, map_smul ((Matrix.toLpLin 2 2) Sigma_inf) (σ ^ 2)⁻¹ c, ← smul_add,
      ← smul_sub]
    congr 1; abel
  rw [hmu_diff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hσ)),
    ← sqrt_mul_log_log_div_eq hn3]
  have hdSigma_le1 : ‖dSigma_n‖ ≤ C_sig * 1 :=
    hdSigma_norm.trans (mul_le_mul_of_nonneg_left hr1 hC_sig_pos.le)
  have htri : ‖Sigma_inf.toEuclideanLin dc_n + dSigma_n.toEuclideanLin c +
      dSigma_n.toEuclideanLin dc_n‖ ≤
      ‖Sigma_inf‖ * (C_ell * r_n) + (C_sig * r_n) * ‖c‖ + (C_sig * 1) * (C_ell * r_n) := by
    have h1 := norm_add_le (Sigma_inf.toEuclideanLin dc_n + dSigma_n.toEuclideanLin c)
      (dSigma_n.toEuclideanLin dc_n)
    have h2 := norm_add_le (Sigma_inf.toEuclideanLin dc_n) (dSigma_n.toEuclideanLin c)
    have h3 := (l2_opNorm_toEuclideanLin_le Sigma_inf dc_n).trans
      (mul_le_mul_of_nonneg_left hdc_norm (norm_nonneg _))
    have h4 := (l2_opNorm_toEuclideanLin_le dSigma_n c).trans
      (mul_le_mul_of_nonneg_right hdSigma_norm (norm_nonneg _))
    have h5 := (l2_opNorm_toEuclideanLin_le dSigma_n dc_n).trans
      (mul_le_mul hdSigma_le1 hdc_norm (norm_nonneg _) (by positivity))
    linarith
  calc (σ ^ 2)⁻¹ * ‖Sigma_inf.toEuclideanLin dc_n + dSigma_n.toEuclideanLin c +
        dSigma_n.toEuclideanLin dc_n‖
      ≤ ((σ ^ 2)⁻¹ * (‖Sigma_inf‖ * C_ell + C_sig * ‖c‖ + C_sig * C_ell)) * r_n := by
        calc (σ ^ 2)⁻¹ * ‖Sigma_inf.toEuclideanLin dc_n + dSigma_n.toEuclideanLin c +
              dSigma_n.toEuclideanLin dc_n‖
            ≤ (σ ^ 2)⁻¹ * (‖Sigma_inf‖ * (C_ell * r_n) + (C_sig * r_n) * ‖c‖ +
                (C_sig * 1) * (C_ell * r_n)) :=
              mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (sq_nonneg σ))
          _ = _ := by ring
    _ ≤ C_mu * r_n := by
        have hC_le : (σ ^ 2)⁻¹ * (‖Sigma_inf‖ * C_ell + C_sig * ‖c‖ + C_sig * C_ell) ≤ C_mu := by
          dsimp only [C_mu]; linarith
        exact mul_le_mul_of_nonneg_right hC_le (div_nonneg (Real.sqrt_nonneg _) hn_pos.le)

/-- **Strong consistency of `μ_w^{(j)}(S, X^n)`** (Proposition 2):
almost surely, `semPosteriorMuBlock D σ σw (fun i : Fin n ↦ X i ω) j → limitMuBlock D A_star σ j`.
-/
theorem tendsto_semPosteriorMuBlock_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D_star : CausalDAG d} {A_star : Matrix (Fin d) (Fin d) ℝ}
    (hA_star : ∀ j i, A_star j i ≠ 0 → D_star.1.Adj i j) {σ σw : ℝ} (hσ : 0 < σ) (hσw : 0 < σw)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (semLaw A_star σ) P) (D : CausalDAG d) (j : Fin d) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        semPosteriorMuBlock D σ σw (fun i : Fin n ↦ X i ω) j)
      atTop (𝓝 (limitMuBlock D A_star σ j)) := by
  obtain ⟨C, _, hae⟩ := exists_norm_semPosteriorMuBlock_sub_le_ae hA_star hσ hσw hind hX D j
  have hlim : Tendsto (fun n : ℕ ↦
      C * (Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_sqrt_mul_log_log_div_atTop.const_mul C
  filter_upwards [hae] with ω hω
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' ?_ ?_ hlim)
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · filter_upwards [hω, eventually_ge_atTop 3] with n hn hn3
    rwa [sqrt_mul_log_log_div_eq hn3]

/-- **Posterior exponent block LIL approximation** (Proposition 1): almost surely eventually,
`|T^{(j)}(S, X^n) - n T_∞^{(j)}(S)| ≤ C √(n log log n)`. -/
theorem exists_abs_semPosteriorTBlock_sub_le_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D_star : CausalDAG d} {A_star : Matrix (Fin d) (Fin d) ℝ}
    (hA_star : ∀ j i, A_star j i ≠ 0 → D_star.1.Adj i j) {σ σw : ℝ} (hσ : 0 < σ) (hσw : 0 < σw)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (semLaw A_star σ) P) (D : CausalDAG d) (j : Fin d) :
    ∃ C > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      |semPosteriorTBlock D σ σw (fun i : Fin n ↦ X i ω) j -
          (n : ℝ) * limitTBlock D A_star σ j| ≤
        C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  obtain ⟨C₀, hC₀_pos, hae_lil⟩ :=
    exists_ae_eventually_abs_sum_mul_sub_semCov_le_all hA_star hσ hind hX
  obtain ⟨C_mu, hC_mu_pos, hae_mu⟩ :=
    exists_norm_semPosteriorMuBlock_sub_le_ae hA_star hσ hσw hind hX D j
  let c := popCrossCov D A_star σ j
  let mu_inf := limitMuBlock D A_star σ j
  let C_ell : ℝ := (Fintype.card (D.ParentIdx j) : ℝ) * C₀
  let C_T : ℝ := (σ ^ 2)⁻¹ * (‖c‖ * C_mu + C_ell * ‖mu_inf‖ + C_ell * C_mu) + 1
  have hev_r1 : ∀ᶠ n : ℕ in atTop,
      Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ) ≤ 1 :=
    ((tendsto_order.mp tendsto_sqrt_mul_log_log_div_atTop).2 1 zero_lt_one).mono fun _ h ↦ h.le
  refine ⟨C_T, by positivity, ?_⟩
  filter_upwards [hae_lil, hae_mu] with ω hω_lil hω_mu
  filter_upwards [hω_lil, hω_mu, eventually_ge_atTop 3, hev_r1] with n hn_lil hn_mu hn3 hr1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let xs : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ X i ω
  let r_n : ℝ := Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ)
  let ell_n : EuclideanSpace ℝ (D.ParentIdx j) :=
    WithLp.toLp 2 fun p : D.ParentIdx j ↦
      ∑ i : Fin n, (X i ω j * X i ω p.1 - semCov A_star σ j p.1)
  let dc_n : EuclideanSpace ℝ (D.ParentIdx j) := (n : ℝ)⁻¹ • ell_n
  let dMu_n : EuclideanSpace ℝ (D.ParentIdx j) := semPosteriorMuBlock D σ σw xs j - mu_inf
  have hdc_norm : ‖dc_n‖ ≤ C_ell * r_n :=
    dc_norm_bound_of_lil D A_star σ j hC₀_pos (by omega) (fun i ↦ X i ω) hn_lil
  have hdMu_norm : ‖dMu_n‖ ≤ C_mu * r_n := by
    dsimp only [dMu_n, mu_inf, r_n]; rwa [← sqrt_mul_log_log_div_eq hn3] at hn_mu
  have hb_eq : semPosteriorBBlock D σ xs j = (n : ℝ) • ((σ ^ 2)⁻¹ • (c + dc_n)) :=
    semPosteriorBBlock_expansion D A_star hσ (by omega) xs j
  have hT_diff : semPosteriorTBlock D σ σw xs j - (n : ℝ) * limitTBlock D A_star σ j =
      ((n : ℝ) * (σ ^ 2)⁻¹) * (⟪c, dMu_n⟫ + ⟪dc_n, mu_inf⟫ + ⟪dc_n, dMu_n⟫) := by
    have hmu_split : semPosteriorMuBlock D σ σw xs j = mu_inf + dMu_n := (add_sub_cancel _ _).symm
    rw [semPosteriorTBlock_def, ← semPosteriorMuBlock_def, hb_eq, hmu_split, limitTBlock_def]
    dsimp only [c, mu_inf]
    rw [limitMuBlock_def, inner_smul_left, inner_smul_left, inner_add_left, inner_add_right,
      inner_add_right]
    simp only [conj_trivial]; ring
  rw [hT_diff, abs_mul, abs_of_pos (by positivity)]
  have hdc_le1 : ‖dc_n‖ ≤ C_ell * 1 :=
    hdc_norm.trans (mul_le_mul_of_nonneg_left hr1 (by positivity))
  have hinner_bound : |⟪c, dMu_n⟫ + ⟪dc_n, mu_inf⟫ + ⟪dc_n, dMu_n⟫| ≤
      ‖c‖ * (C_mu * r_n) + (C_ell * r_n) * ‖mu_inf‖ + (C_ell * 1) * (C_mu * r_n) := by
    have h1 := abs_add_le (⟪c, dMu_n⟫ + ⟪dc_n, mu_inf⟫) ⟪dc_n, dMu_n⟫
    have h2 := abs_add_le ⟪c, dMu_n⟫ ⟪dc_n, mu_inf⟫
    have h3 := (abs_real_inner_le_norm c dMu_n).trans
      (mul_le_mul_of_nonneg_left hdMu_norm (norm_nonneg _))
    have h4 := (abs_real_inner_le_norm dc_n mu_inf).trans
      (mul_le_mul_of_nonneg_right hdc_norm (norm_nonneg _))
    have h5 := (abs_real_inner_le_norm dc_n dMu_n).trans
      (mul_le_mul hdc_le1 hdMu_norm (norm_nonneg _) (by positivity))
    linarith
  have hnr : (n : ℝ) * r_n = Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) :=
    mul_div_cancel₀ _ hn_pos.ne'
  calc (n : ℝ) * (σ ^ 2)⁻¹ * |⟪c, dMu_n⟫ + ⟪dc_n, mu_inf⟫ + ⟪dc_n, dMu_n⟫|
      ≤ ((σ ^ 2)⁻¹ * (‖c‖ * C_mu + C_ell * ‖mu_inf‖ + C_ell * C_mu)) * ((n : ℝ) * r_n) := by
        calc (n : ℝ) * (σ ^ 2)⁻¹ * |⟪c, dMu_n⟫ + ⟪dc_n, mu_inf⟫ + ⟪dc_n, dMu_n⟫|
            ≤ (n : ℝ) * (σ ^ 2)⁻¹ *
                (‖c‖ * (C_mu * r_n) + (C_ell * r_n) * ‖mu_inf‖ + (C_ell * 1) * (C_mu * r_n)) :=
              mul_le_mul_of_nonneg_left hinner_bound (by positivity)
          _ = _ := by ring
    _ ≤ C_T * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
        rw [hnr]
        have hC_le : (σ ^ 2)⁻¹ * (‖c‖ * C_mu + C_ell * ‖mu_inf‖ + C_ell * C_mu) ≤ C_T := by
          dsimp only [C_T]; linarith
        exact mul_le_mul_of_nonneg_right hC_le (Real.sqrt_nonneg _)

private lemma pow_semMatrix_ne_zero_imp_reflTransGen (D : CausalDAG d)
    (w : ∀ j : Fin d, D.ParentIdx j → ℝ) :
    ∀ (k : ℕ) (a b : Fin d), ((D.semMatrix w ^ k) a b ≠ 0) → Relation.ReflTransGen D.1.Adj b a := by
  intro k
  induction k with
  | zero =>
    intro a b hne; by_cases hab : a = b
    · subst hab; exact .refl
    · exact False.elim (hne (Matrix.one_apply_ne hab))
  | succ k ih =>
    intro a b hne; rw [pow_succ, Matrix.mul_apply] at hne
    obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact .head (D.semMatrix_supported w (right_ne_zero_of_mul hc))
      (ih a c (left_ne_zero_of_mul hc))

private lemma one_sub_mul_semCov_eq (D : CausalDAG d) (w : ∀ j : Fin d, D.ParentIdx j → ℝ)
    (σ : ℝ) :
    (1 - D.semMatrix w) * semCov (D.semMatrix w) σ = (σ ^ 2) • ((1 - D.semMatrix w)⁻¹)ᵀ := by
  have hdet : IsUnit (1 - D.semMatrix w).det := by rw [D.det_one_sub_semMatrix w]; exact isUnit_one
  rw [semCov_def, mul_smul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mul]

private lemma one_sub_mul_semCov_entry (D : CausalDAG d) (w : ∀ j : Fin d, D.ParentIdx j → ℝ)
    (σ : ℝ) (j k : Fin d) :
    ((1 - D.semMatrix w) * semCov (D.semMatrix w) σ) j k =
      semCov (D.semMatrix w) σ j k -
        ∑ q : D.ParentIdx j, w j q * semCov (D.semMatrix w) σ q.1 k := by
  rw [Matrix.mul_apply]
  have hsplit : ∑ i : Fin d,
      ((1 : Matrix (Fin d) (Fin d) ℝ) - D.semMatrix w) j i * semCov (D.semMatrix w) σ i k =
      semCov (D.semMatrix w) σ j k -
        ∑ i : Fin d, D.semMatrix w j i * semCov (D.semMatrix w) σ i k := by
    simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hsplit]; congr 1; classical
  rw [← Finset.sum_subset
    (Finset.subset_univ (Finset.univ.filter fun i : Fin d ↦ D.1.Adj i j))]
  · refine Finset.sum_bij (fun i hi ↦ (⟨i, (Finset.mem_filter.mp hi).2⟩ : D.ParentIdx j))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun q _ ↦ ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩)
      fun i hi ↦ ?_
    rw [CausalDAG.semMatrix_apply_of_adj w (Finset.mem_filter.mp hi).2]
  · intro i _ hi
    rw [Finset.mem_filter, not_and] at hi
    rw [CausalDAG.semMatrix_apply_of_not_adj w (hi (Finset.mem_univ i)), zero_mul]

private lemma semCov_symm (A : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) (a b : Fin d) :
    semCov A σ a b = semCov A σ b a := by
  simp only [semCov_def, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **True-model consistency of `μ_∞^{(j)}(S^*)`** (Proposition 2):
under the true DAG `D_star` with true weights `w_star`, `μ_∞^{(j)}(S^*) = w^*_{(j)}`. -/
theorem limitMuBlock_eq_true_weights (D_star : CausalDAG d)
    (w_star : ∀ j : Fin d, D_star.ParentIdx j → ℝ) {σ : ℝ} (hσ : 0 < σ) (j : Fin d) :
    limitMuBlock D_star (D_star.semMatrix w_star) σ j = WithLp.toLp 2 (w_star j) := by
  let A_star := D_star.semMatrix w_star
  let G := popParentGram D_star A_star σ j
  have hG : G.PosDef := posDef_popParentGram (fun _ _ h ↦ D_star.semMatrix_supported w_star h) hσ
    D_star j
  have hGinvG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne')
  have hlin : G.toEuclideanLin (WithLp.toLp 2 (w_star j)) = popCrossCov D_star A_star σ j := by
    ext p
    have hno_reach : ¬ Relation.ReflTransGen D_star.1.Adj j p.1 := fun hr ↦ by
      have heq : p.1 = j := D_star.2.eq_of_reflTransGen (.single p.2) hr
      have hp2 : D_star.1.Adj p.1 j := p.2; rw [heq] at hp2
      exact D_star.2.isLoopless.not_adj_self j hp2
    have hinv_zero : ((1 - A_star)⁻¹) p.1 j = 0 := by
      dsimp only [A_star]; rw [D_star.inv_one_sub_semMatrix w_star, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_; by_contra hne
      exact hno_reach (pow_semMatrix_ne_zero_imp_reflTransGen D_star w_star k p.1 j hne)
    have hprod_zero : ((1 - A_star) * semCov A_star σ) j p.1 = 0 := by
      dsimp only [A_star]
      rw [one_sub_mul_semCov_eq, Matrix.smul_apply, Matrix.transpose_apply, hinv_zero, smul_zero]
    have hrow_expand := one_sub_mul_semCov_entry D_star w_star σ j p.1
    have hmul : (G.toEuclideanLin (WithLp.toLp 2 (w_star j))).ofLp =
        G.mulVec (WithLp.toLp 2 (w_star j)).ofLp := by
      simpa only [Matrix.toLin'_apply] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2) G (WithLp.toLp 2 (w_star j))
    change (G.toEuclideanLin (WithLp.toLp 2 (w_star j))).ofLp p = semCov A_star σ j p.1
    rw [hmul, Matrix.mulVec, dotProduct]
    have hsum_eq : ∑ q : D_star.ParentIdx j, G p q * w_star j q =
        ∑ q : D_star.ParentIdx j, w_star j q * semCov A_star σ q.1 p.1 :=
      Finset.sum_congr rfl fun q _ ↦ by
        simp only [G, popParentGram_apply]; rw [semCov_symm A_star σ p.1 q.1, mul_comm]
    rw [hsum_eq]; linarith [hprod_zero, hrow_expand]
  rw [limitMuBlock_def, ← hlin]; dsimp only [G]
  change ((Matrix.toLpLin 2 2 (popParentGram D_star (D_star.semMatrix w_star) σ j)⁻¹).comp
    (Matrix.toLpLin 2 2 (popParentGram D_star (D_star.semMatrix w_star) σ j)))
    (WithLp.toLp 2 (w_star j)) = WithLp.toLp 2 (w_star j)
  rw [← Matrix.toLpLin_mul_same, hGinvG, Matrix.toLpLin_one, LinearMap.id_apply]

/-- Under the true DAG `D_star`, `limitSemMatrix D_star (D_star.semMatrix w_star) σ` recovers
`D_star.semMatrix w_star`. -/
theorem limitSemMatrix_self_eq (D_star : CausalDAG d)
    (w_star : ∀ j : Fin d, D_star.ParentIdx j → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    limitSemMatrix D_star (D_star.semMatrix w_star) σ = D_star.semMatrix w_star := by
  rw [limitSemMatrix_def]; congr 1; funext j p
  rw [limitWeights_apply, limitMuBlock_eq_true_weights D_star w_star hσ j]

/-- Under the true DAG `D_star`, `limitTBlock D_star (D_star.semMatrix w_star) σ j` equals
`(σ ^ 2)⁻¹ * semCov (D_star.semMatrix w_star) σ j j - 1`. -/
theorem limitTBlock_self_eq (D_star : CausalDAG d)
    (w_star : ∀ j : Fin d, D_star.ParentIdx j → ℝ) {σ : ℝ} (hσ : 0 < σ) (j : Fin d) :
    limitTBlock D_star (D_star.semMatrix w_star) σ j =
      (σ ^ 2)⁻¹ * semCov (D_star.semMatrix w_star) σ j j - 1 := by
  let A_star := D_star.semMatrix w_star
  have hinv_diag : ((1 - A_star)⁻¹) j j = 1 := by
    dsimp only [A_star]; rw [D_star.inv_one_sub_semMatrix w_star, Matrix.sum_apply]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact Fin.elim0 j
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        by_contra hne; rw [pow_succ, Matrix.mul_apply] at hne
        obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        have h1 := pow_semMatrix_ne_zero_imp_reflTransGen D_star w_star k' j c
          (left_ne_zero_of_mul hc)
        have h2 := D_star.semMatrix_supported w_star (right_ne_zero_of_mul hc)
        have heq : j = c := D_star.2.eq_of_reflTransGen (.single h2) h1
        subst heq; exact D_star.2.isLoopless.not_adj_self j h2
      · intro h0; exact False.elim (h0 (Finset.mem_range.mpr hd))
  have hprod_diag : ((1 - A_star) * semCov A_star σ) j j = σ ^ 2 := by
    dsimp only [A_star]
    rw [one_sub_mul_semCov_eq, Matrix.smul_apply, Matrix.transpose_apply, hinv_diag, smul_eq_mul,
      mul_one]
  have hrow_expand := one_sub_mul_semCov_entry D_star w_star σ j j
  have hinner_eq :
      ⟪popCrossCov D_star A_star σ j,
        (popParentGram D_star A_star σ j)⁻¹.toEuclideanLin (popCrossCov D_star A_star σ j)⟫ =
      semCov A_star σ j j - σ ^ 2 := by
    rw [← limitMuBlock_def, limitMuBlock_eq_true_weights D_star w_star hσ j]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, popCrossCov_apply]
    have hsum_eq : ∑ q : D_star.ParentIdx j, w_star j q * semCov A_star σ j q.1 =
        ∑ q : D_star.ParentIdx j, w_star j q * semCov A_star σ q.1 j :=
      Finset.sum_congr rfl fun q _ ↦ by rw [semCov_symm A_star σ j q.1]
    rw [hsum_eq]; linarith [hprod_diag, hrow_expand]
  rw [limitTBlock_def, hinner_eq, mul_sub, inv_mul_cancel₀ (pow_ne_zero 2 hσ.ne')]

/-- Difference identity between `limitTBlock D` and `limitTBlock D_star` under the true model:
`T_∞^{(j)}(S) - T_∞^{(j)}(S^*) = 1 - σ⁻² 𝔼[(X(j) - ⟪μ_∞^{(j)}(S), P_j(S, X)⟫)^2]`. -/
theorem limitTBlock_sub_self_eq (D_star : CausalDAG d)
    (w_star : ∀ j : Fin d, D_star.ParentIdx j → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (D : CausalDAG d) (j : Fin d) :
    limitTBlock D (D_star.semMatrix w_star) σ j -
        limitTBlock D_star (D_star.semMatrix w_star) σ j =
      1 - (σ ^ 2)⁻¹ *
        ∫ x, (x j - ⟪limitMuBlock D (D_star.semMatrix w_star) σ j, D.parentVec j x⟫) ^ 2
          ∂semLaw (D_star.semMatrix w_star) σ := by
  have hA_star : ∀ k i, (D_star.semMatrix w_star) k i ≠ 0 → D_star.1.Adj i k :=
    fun _ _ h ↦ D_star.semMatrix_supported w_star h
  rw [limitTBlock_eq_sub_min_residual hA_star hσ D j, limitTBlock_self_eq D_star w_star hσ j]
  ring

end BlockAsymptotics

end

end Papers.arxiv_2507_16529
