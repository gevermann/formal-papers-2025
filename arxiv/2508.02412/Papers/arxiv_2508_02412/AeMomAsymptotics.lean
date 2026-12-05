module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Una Radojicic, Klaus Nordhausen, Joni
   Virta, "Unsupervised linear discrimination using skewness", arXiv:2508.02412,
   https://arxiv.org/abs/2508.02412, DOI: https://doi.org/10.1016/j.jmva.2025.105524. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02412.SignAlignedTransfer
public import Papers.arxiv_2508_02412.ThirdMomentSliceLinearization

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Asymptotic Normality of the Affine Equivariant Method-of-Moments Estimator

This module formalizes Section 4 and its Appendix A proof
of Una Radojičić, Klaus Nordhausen, and Joni Virta, *Unsupervised linear discrimination using
skewness*, `arXiv:2508.02412v1`:

1. `measurable_aeMomSampleEstimator` and `aeMomSampleEstimator_isSampleAffineEquivariant`:
   Borel measurability and global sample affine equivariance of `aeMomSampleEstimator`.
2. `aeMom_std_linearization`: standardized asymptotic `O_P(n^{-1/2})` rate and exact
   orthogonal-complement CLT linearization of $\hat{\boldsymbol{\theta}}_{\mathrm{R}}$.
3. `limiting_aeMomEstimator`: multivariate asymptotic
   normality of $\hat{\boldsymbol{\theta}}_{\mathrm{R}} /
   \|\hat{\boldsymbol{\theta}}_{\mathrm{R}}\|$ with limiting covariance
   $C(\tau/\|\boldsymbol{\theta}\|^2)\mathbf{Q}_{\boldsymbol{\theta}}\boldsymbol{\Sigma}^{-1}
   \mathbf{Q}_{\boldsymbol{\theta}}$.

## Source correspondence

Formalizes Section 4 (`\label{theo:limiting_st_moment}`, `main.tex` lines 288–309) and
Appendix A (`main.tex` lines 1383–1466) of `main.tex`
(`arXiv:2508.02412v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_02412

open Finset Filter Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped BigOperators ENNReal Matrix.Norms.Frobenius MatrixOrder NNReal RealInnerProductSpace

/-! ### 1. Measurability, Equivariance, and Sylvester Identities -/

section Helpers

private lemma toEuclideanLin_ofLp_am {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (v : EuclideanSpace ℝ (Fin q)) : (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v

private lemma toEuclideanLin_one_am {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin v = v := by
  simp [Matrix.toEuclideanLin]

private lemma inner_eq_dotProduct_am {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- Borel measurability of `aeMomSampleEstimator`. -/
theorem measurable_aeMomSampleEstimator {p n : ℕ} :
    Measurable (aeMomSampleEstimator :
      (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)) :=
  measurable_whiteningEstimator measurable_sampleThirdMomentVec

/-- Global sample affine equivariance of `aeMomSampleEstimator` (totalized cleanly to `0` on
degenerate samples via `posDefInvSqrt_eq_zero_of_posSemidef_not_posDef`). -/
theorem aeMomSampleEstimator_isSampleAffineEquivariant {p n : ℕ} :
    IsSampleAffineEquivariant
      (aeMomSampleEstimator : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)) :=
  whiteningEstimator_isSampleAffineEquivariant fun y _ hO ↦ sampleThirdMomentVec_orthogonal y hO

/-- First-order derivative of `C ↦ C⁻¹` at `C₂ = 1 + β • m mᵀ`: `Y ↦ -(A₀ ^ 2 * Y * A₀ ^ 2)`. -/
theorem sylvesterLinA2_one_add_smul_vecMulVec {p : ℕ} (m : EuclideanSpace ℝ (Fin p))
    {β : ℝ} (hβ : 0 ≤ β) (Y : Matrix (Fin p) (Fin p) ℝ) :
    let Δ := (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹
    let C₂ := (1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp
    let A₀ := posDefInvSqrt C₂
    sylvesterLinA2 A₀ Δ Y = -(A₀ ^ 2 * Y * A₀ ^ 2) := by
  dsimp only
  set Δ := (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹
  set C₂ := (1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp
  set A₀ := posDefInvSqrt C₂
  set S₀ := covSqrt C₂
  have hC₂_pd : C₂.PosDef := posDef_one_add_smul_vecMulVec m hβ
  have hAS : A₀ * S₀ = 1 := hC₂_pd.posDefInvSqrt_mul_covSqrt
  have h1βτ : 0 < 1 + β * ‖m‖ ^ 2 := by positivity
  have hΔ : 0 < Δ := inv_pos.mpr (Real.sqrt_pos.mpr h1βτ)
  have hS₀A₀_sum : S₀ + Δ⁻¹ • A₀ = (1 + Δ⁻¹) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    have hS₀_eq : S₀ = 1 + (Δ⁻¹ - 1) • lineProjMatrix m := by
      dsimp only [S₀, Δ]; rw [covSqrt_one_add_smul_vecMulVec m hβ, inv_inv]
    have hA₀_eq : A₀ = 1 + (Δ - 1) • lineProjMatrix m :=
      posDefInvSqrt_one_add_smul_vecMulVec m hβ
    rw [hS₀_eq, hA₀_eq, smul_add, smul_smul]
    have hcoef : Δ⁻¹ - 1 + Δ⁻¹ * (Δ - 1) = 0 := by field_simp [hΔ.ne']; ring
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    linear_combination lineProjMatrix m i j * hcoef
  have hA₀2 : A₀ ^ 2 = A₀ * A₀ := sq A₀
  have hA₀3 : A₀ ^ 3 = A₀ * A₀ * A₀ := by rw [pow_succ, sq]
  have hA₀_id : A₀ + Δ⁻¹ • A₀ ^ 3 = (1 + Δ⁻¹) • A₀ ^ 2 := by
    calc A₀ + Δ⁻¹ • A₀ ^ 3
        = A₀ ^ 2 * S₀ + Δ⁻¹ • (A₀ ^ 2 * A₀) := by
          congr 1
          rw [sq, Matrix.mul_assoc, hAS, Matrix.mul_one]
      _ = A₀ ^ 2 * (S₀ + Δ⁻¹ • A₀) := by rw [Matrix.mul_add, Matrix.mul_smul]
      _ = A₀ ^ 2 * ((1 + Δ⁻¹) • (1 : Matrix (Fin p) (Fin p) ℝ)) := by rw [hS₀A₀_sum]
      _ = (1 + Δ⁻¹) • A₀ ^ 2 := by rw [Matrix.mul_smul, Matrix.mul_one]
  set Z := A₀ * Y * A₀
  have hL : A₀ * (Z + Δ⁻¹ • (A₀ * Z * A₀)) =
      A₀ ^ 2 * Y * A₀ + Δ⁻¹ • (A₀ ^ 3 * Y * A₀ ^ 2) := by
    simp only [Z, hA₀2, hA₀3, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
  have hR : (Z + Δ⁻¹ • (A₀ * Z * A₀)) * A₀ =
      A₀ * Y * A₀ ^ 2 + Δ⁻¹ • (A₀ ^ 2 * Y * A₀ ^ 3) := by
    simp only [Z, hA₀2, hA₀3, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]
  have hsum_inner : A₀ * (Z + Δ⁻¹ • (A₀ * Z * A₀)) + (Z + Δ⁻¹ • (A₀ * Z * A₀)) * A₀ =
      (2 * (Δ⁻¹ + 1)) • (A₀ ^ 2 * Y * A₀ ^ 2) := by
    rw [hL, hR]
    calc (A₀ ^ 2 * Y * A₀ + Δ⁻¹ • (A₀ ^ 3 * Y * A₀ ^ 2)) +
          (A₀ * Y * A₀ ^ 2 + Δ⁻¹ • (A₀ ^ 2 * Y * A₀ ^ 3))
        = (A₀ ^ 2 * Y * A₀ + Δ⁻¹ • (A₀ ^ 2 * Y * A₀ ^ 3)) +
          (A₀ * Y * A₀ ^ 2 + Δ⁻¹ • (A₀ ^ 3 * Y * A₀ ^ 2)) := by abel
      _ = A₀ ^ 2 * Y * (A₀ + Δ⁻¹ • A₀ ^ 3) + (A₀ + Δ⁻¹ • A₀ ^ 3) * Y * A₀ ^ 2 := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = ((1 + Δ⁻¹) • (A₀ ^ 2 * Y * A₀ ^ 2)) + ((1 + Δ⁻¹) • (A₀ ^ 2 * Y * A₀ ^ 2)) := by
          rw [hA₀_id, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
      _ = (2 * (Δ⁻¹ + 1)) • (A₀ ^ 2 * Y * A₀ ^ 2) := by
          rw [← add_smul]; congr 1; ring
  have hden : 2 * (Δ⁻¹ + 1) ≠ 0 := by positivity
  rw [sylvesterLinA2_apply, sylvesterLinA_apply, sylvesterInvRankOne_apply]
  change A₀ * -((2 * (Δ⁻¹ + 1))⁻¹ • (Z + Δ⁻¹ • (A₀ * Z * A₀))) +
      -((2 * (Δ⁻¹ + 1))⁻¹ • (Z + Δ⁻¹ • (A₀ * Z * A₀))) * A₀ = _
  rw [Matrix.mul_neg, Matrix.neg_mul, ← neg_add, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
    hsum_inner, smul_smul, inv_mul_cancel₀ hden, one_smul]

private lemma dotProduct_posDefInvSqrt_sq_std {p : ℕ} {m : EuclideanSpace ℝ (Fin p)}
    (_hm : m ≠ 0) {β : ℝ} (hβ : 0 ≤ β) (z : EuclideanSpace ℝ (Fin p)) :
    let Δ := (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹
    let A₀ := posDefInvSqrt ((1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp)
    z.ofLp ⬝ᵥ ((A₀ ^ 2) *ᵥ z.ofLp) =
      Δ ^ 2 * ⟪‖m‖⁻¹ • m, z⟫ ^ 2 + ‖(orthComplProjMatrix m).toEuclideanLin z‖ ^ 2 := by
  dsimp only
  set Δ := (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹
  set A₀ := posDefInvSqrt ((1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp)
  set P := lineProjMatrix m
  set Q := orthComplProjMatrix m
  have hA₀_eq : A₀ = 1 + (Δ - 1) • P := posDefInvSqrt_one_add_smul_vecMulVec m hβ
  have hPP : P * P = P := lineProjMatrix_mul_self m
  have hA₀2_eq : A₀ ^ 2 = Q + Δ ^ 2 • P := by
    simp only [sq, hA₀_eq, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hPP]
    dsimp only [Q]; rw [orthComplProjMatrix_def m]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hzPz : z.ofLp ⬝ᵥ (P *ᵥ z.ofLp) = ⟪‖m‖⁻¹ • m, z⟫ ^ 2 := by
    simp only [P, lineProjMatrix_def, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_smul,
      smul_eq_mul, op_smul_eq_smul, inner_smul_left, starRingEnd_apply, star_trivial,
      ← inner_eq_dotProduct_am]
    rw [real_inner_comm m z]; ring
  have hQQ : Q * Q = Q := by
    simp only [Q, orthComplProjMatrix_def m, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, lineProjMatrix_mul_self m]
    abel
  have hzQz : z.ofLp ⬝ᵥ (Q *ᵥ z.ofLp) = ‖Q.toEuclideanLin z‖ ^ 2 := by
    have h1 : z.ofLp ⬝ᵥ (Q *ᵥ z.ofLp) = ⟪z, Q.toEuclideanLin z⟫ := by
      rw [inner_eq_dotProduct_am, toEuclideanLin_ofLp_am]
    have h2 : Q = Qᵀ * Q := by rw [(isSymm_orthComplProjMatrix m).eq, hQQ]
    rw [h1]
    nth_rw 1 [h2]
    rw [toEuclideanLin_mul_apply, ← inner_toEuclideanLin_left, real_inner_self_eq_norm_sq]
  rw [hA₀2_eq, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, hzPz, hzQz, add_comm]

end Helpers

/-! ### 2. Standardized Linearization of `aeMomSampleEstimator` -/

section StandardizedLinearization

private lemma rawSampleThird_matrix_eq {p n : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (M : Matrix (Fin p) (Fin p) ℝ) :
    (n : ℝ)⁻¹ • ∑ i : Fin n,
        ((x i - sampleMeanVec x).ofLp ⬝ᵥ (M *ᵥ (x i - sampleMeanVec x).ofLp)) •
          (x i - sampleMeanVec x) =
      ((n : ℝ)⁻¹ • ∑ i : Fin n, ((x i).ofLp ⬝ᵥ (M *ᵥ (x i).ofLp)) • x i) -
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i).ofLp ⬝ᵥ (M *ᵥ (x i).ofLp)) • sampleMeanVec x -
        ((n : ℝ)⁻¹ • ∑ i : Fin n,
          ((x i).ofLp ⬝ᵥ (M *ᵥ (sampleMeanVec x).ofLp) +
            (sampleMeanVec x).ofLp ⬝ᵥ (M *ᵥ (x i).ofLp)) • x i) +
        (2 * ((sampleMeanVec x).ofLp ⬝ᵥ (M *ᵥ (sampleMeanVec x).ofLp))) • sampleMeanVec x := by
  have hn₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set xb := sampleMeanVec x
  have hsum_x : ∑ i : Fin n, x i = (n : ℝ) • xb := by
    have h := congrArg ((n : ℝ) • ·) (sampleMeanVec_def x).symm
    simpa only [smul_smul, mul_inv_cancel₀ hn₀, one_smul] using h
  have hsum_coord (c : Fin p) : ∑ i : Fin n, (x i).ofLp c = (n : ℝ) * xb.ofLp c := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v.ofLp c) hsum_x
    simpa only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul] using h
  have hq (i : Fin n) : (x i - xb).ofLp ⬝ᵥ (M *ᵥ (x i - xb).ofLp) =
      (x i).ofLp ⬝ᵥ (M *ᵥ (x i).ofLp) -
        ((x i).ofLp ⬝ᵥ (M *ᵥ xb.ofLp) + xb.ofLp ⬝ᵥ (M *ᵥ (x i).ofLp)) +
        xb.ofLp ⬝ᵥ (M *ᵥ xb.ofLp) := by
    simp only [dotProduct, Matrix.mulVec, WithLp.ofLp_sub, Pi.sub_apply, sub_mul, mul_sub,
      Finset.sum_sub_distrib]
    ring
  have hterm (i : Fin n) :
      ((x i - xb).ofLp ⬝ᵥ (M *ᵥ (x i - xb).ofLp)) • (x i - xb) =
        ((x i).ofLp ⬝ᵥ (M *ᵥ (x i).ofLp)) • x i -
          ((x i).ofLp ⬝ᵥ (M *ᵥ (x i).ofLp)) • xb -
          ((x i).ofLp ⬝ᵥ (M *ᵥ xb.ofLp) + xb.ofLp ⬝ᵥ (M *ᵥ (x i).ofLp)) • x i +
          (((x i).ofLp ⬝ᵥ (M *ᵥ xb.ofLp) + xb.ofLp ⬝ᵥ (M *ᵥ (x i).ofLp)) • xb +
            (xb.ofLp ⬝ᵥ (M *ᵥ xb.ofLp)) • x i -
            (xb.ofLp ⬝ᵥ (M *ᵥ xb.ofLp)) • xb) := by
    rw [hq i]; simp only [sub_smul, add_smul, smul_sub]; abel
  have hl : ∑ i : Fin n, (x i).ofLp ⬝ᵥ (M *ᵥ xb.ofLp) =
      (n : ℝ) * (xb.ofLp ⬝ᵥ (M *ᵥ xb.ofLp)) := by
    simp only [dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hsum_coord, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hr : ∑ i : Fin n, xb.ofLp ⬝ᵥ (M *ᵥ (x i).ofLp) =
      (n : ℝ) * (xb.ofLp ⬝ᵥ (M *ᵥ xb.ofLp)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ r : Fin p, ∑ i : Fin n, ∑ s : Fin p, xb.ofLp r * (M r s * (x i).ofLp s)
        = ∑ r : Fin p, ∑ s : Fin p, ∑ i : Fin n, xb.ofLp r * (M r s * (x i).ofLp s) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r : Fin p, ∑ s : Fin p, xb.ofLp r * (M r s * ((n : ℝ) * xb.ofLp s)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            simp_rw [← Finset.mul_sum, hsum_coord]
      _ = ∑ r : Fin p, ∑ s : Fin p, (n : ℝ) * (xb.ofLp r * (M r s * xb.ofLp s)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  ext r
  simp_rw [hterm]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hrhs1 : ∑ i : Fin n, ((x i).ofLp ⬝ᵥ (M *ᵥ (x i).ofLp)) * xb.ofLp r =
      (∑ i : Fin n, (x i).ofLp ⬝ᵥ (M *ᵥ (x i).ofLp)) * xb.ofLp r := (Finset.sum_mul _ _ _).symm
  have hrhs2 : ∑ i : Fin n,
        ((x i).ofLp ⬝ᵥ (M *ᵥ xb.ofLp) + xb.ofLp ⬝ᵥ (M *ᵥ (x i).ofLp)) * xb.ofLp r =
      2 * (n : ℝ) * (xb.ofLp ⬝ᵥ (M *ᵥ xb.ofLp)) * xb.ofLp r := by
    rw [← Finset.sum_mul, Finset.sum_add_distrib, hl, hr]; ring
  have hrhs3 : ∑ i : Fin n, (xb.ofLp ⬝ᵥ (M *ᵥ xb.ofLp)) * (x i).ofLp r =
      (n : ℝ) * (xb.ofLp ⬝ᵥ (M *ᵥ xb.ofLp)) * xb.ofLp r := by
    rw [← Finset.mul_sum, hsum_coord]; ring
  have hrhs4 : ∑ _i : Fin n, (xb.ofLp ⬝ᵥ (M *ᵥ xb.ofLp)) * xb.ofLp r =
      (n : ℝ) * (xb.ofLp ⬝ᵥ (M *ᵥ xb.ofLp)) * xb.ofLp r := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hrhs1, hrhs2, hrhs3, hrhs4]
  field_simp [hn₀]; ring

/-- Unfolding `aeMomSampleEstimator x` via `(posDefInvSqrt (sampleCovMatrix x)) ^ 2`. -/
theorem aeMom_whiten_unfold_formula {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    aeMomSampleEstimator x =
      (posDefInvSqrt (sampleCovMatrix x) ^ 2).toEuclideanLin
        ((n : ℝ)⁻¹ • ∑ i : Fin n,
          ((x i - sampleMeanVec x).ofLp ⬝ᵥ
            ((posDefInvSqrt (sampleCovMatrix x) ^ 2) *ᵥ (x i - sampleMeanVec x).ofLp)) •
          (x i - sampleMeanVec x)) := by
  rw [aeMomSampleEstimator_def, sampleThirdMomentVec_def]
  set A := posDefInvSqrt (sampleCovMatrix x)
  have hA_symm : A.IsSymm := isSymm_posDefInvSqrt_of_posSemidef
  have hn₀ : sampleMeanVec (fun i ↦ A.toEuclideanLin (x i - sampleMeanVec x)) = 0 := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [sampleMeanVec_def]
    · have hsum_x : ∑ i : Fin n, (x i - sampleMeanVec x) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ n, sampleMeanVec_def, smul_smul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul, sub_self]
      rw [sampleMeanVec_def, ← map_sum, hsum_x, map_zero, smul_zero]
  have hnorm (i : Fin n) :
      ‖A.toEuclideanLin (x i - sampleMeanVec x) -
          sampleMeanVec (fun j ↦ A.toEuclideanLin (x j - sampleMeanVec x))‖ ^ 2 =
        (x i - sampleMeanVec x).ofLp ⬝ᵥ ((A ^ 2) *ᵥ (x i - sampleMeanVec x).ofLp) := by
    rw [hn₀, sub_zero, ← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left, hA_symm.eq,
      ← toEuclideanLin_mul_apply, ← sq, inner_eq_dotProduct_am, toEuclideanLin_ofLp_am]
  have hAA (v : EuclideanSpace ℝ (Fin p)) :
      A.toEuclideanLin (A.toEuclideanLin v) = (A ^ 2).toEuclideanLin v := by
    rw [sq, toEuclideanLin_mul_apply]
  change A.toEuclideanLin ((n : ℝ)⁻¹ • ∑ i : Fin n,
    ‖A.toEuclideanLin (x i - sampleMeanVec x) -
        sampleMeanVec (fun j ↦ A.toEuclideanLin (x j - sampleMeanVec x))‖ ^ 2 •
      (A.toEuclideanLin (x i - sampleMeanVec x) -
        sampleMeanVec (fun j ↦ A.toEuclideanLin (x j - sampleMeanVec x)))) = _
  simp_rw [hnorm, hn₀, sub_zero]
  rw [map_smul, map_smul, map_sum, map_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, hAA]

/-- Centered weighted sample third-moment vector
`n⁻¹ • ∑ i, ((x_i - x̄)ᵀ M (x_i - x̄)) • (x_i - x̄)`. -/
@[expose] noncomputable def rawSampleThirdMat {p n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (M : Matrix (Fin p) (Fin p) ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n,
    ((x i - sampleMeanVec x).ofLp ⬝ᵥ (M *ᵥ (x i - sampleMeanVec x).ofLp)) •
      (x i - sampleMeanVec x)

/-- Definitional unfolding of `rawSampleThirdMat`. -/
theorem rawSampleThirdMat_def {p n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (M : Matrix (Fin p) (Fin p) ℝ) :
    rawSampleThirdMat x M =
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        ((x i - sampleMeanVec x).ofLp ⬝ᵥ (M *ᵥ (x i - sampleMeanVec x).ofLp)) •
          (x i - sampleMeanVec x) :=
  rfl

/-- Full-vector standardized first-order linearization and `O_P(1)` bound for `rawSampleThirdMat`.
-/
theorem rawSampleThirdMat_linearization {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (m : EuclideanSpace ℝ (Fin p))
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1 z) :
    let β := mixtureBeta α₁ α₂
    let γ := mixtureGamma α₁ α₂
    let C₂ := popCovMatrix (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1)
    let A₀ := posDefInvSqrt C₂
    let Δ := (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹
    let c₃_raw := (β * γ * (Δ ^ 2 * ‖m‖ ^ 2)) • m
    let zFin : (n : ℕ) → Ω → Fin n → EuclideanSpace ℝ (Fin p) := fun _ ω i ↦ z i.1 ω
    IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        Real.sqrt n • (rawSampleThirdMat (zFin n ω)
            (posDefInvSqrt (sampleCovMatrix (zFin n ω)) ^ 2) - c₃_raw) -
          (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n,
              ((z i.1 ω).ofLp ⬝ᵥ ((A₀ ^ 2) *ᵥ (z i.1 ω).ofLp)) • z i.1 ω - c₃_raw) -
            ((p : ℝ) + 2) • (Real.sqrt n • sampleMeanVec (zFin n ω)) +
            (β * γ) • (((sylvesterLinA2 A₀ Δ (Real.sqrt n •
              (rawSecondMomentMatrix (zFin n ω) - C₂)) *ᵥ m.ofLp) ⬝ᵥ m.ofLp) • m))) ∧
      IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        Real.sqrt n • (rawSampleThirdMat (zFin n ω)
          (posDefInvSqrt (sampleCovMatrix (zFin n ω)) ^ 2) - c₃_raw)) := by
  dsimp only
  set β := mixtureBeta α₁ α₂
  set γ := mixtureGamma α₁ α₂
  set μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
  have hprob := isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum (-α₂ • m) (α₁ • m) 1
  set C₂ := popCovMatrix μ_z
  set A₀ := posDefInvSqrt C₂
  set Δ := (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹
  set c₃_raw := (β * γ * (Δ ^ 2 * ‖m‖ ^ 2)) • m
  set zFin : (n : ℕ) → Ω → Fin n → EuclideanSpace ℝ (Fin p) := fun _ ω i ↦ z i.1 ω
  set A₂_hat : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω ↦ posDefInvSqrt (sampleCovMatrix (zFin n ω)) ^ 2
  set lin_M : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω ↦ sylvesterLinA2 A₀ Δ (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂))
  have hβ : 0 ≤ β := mul_nonneg hα₁ hα₂
  have h1βτ : 0 < 1 + β * ‖m‖ ^ 2 := by positivity
  have hΔ : 0 < Δ := inv_pos.mpr (Real.sqrt_pos.mpr h1βτ)
  have hC₂_eq : C₂ = (1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp :=
    cov_x hα₁ hα₂ hsum m Matrix.PosSemidef.one
  have hC₂_pd : C₂.PosDef := hC₂_eq ▸ posDef_one_add_smul_vecMulVec m hβ
  have hA₀_sq_eq : A₀ ^ 2 = C₂⁻¹ := by rw [sq]; exact hC₂_pd.posDefInvSqrt_mul_self
  have hA₀2_symm : (A₀ ^ 2).IsSymm := by
    rw [hA₀_sq_eq]; exact Matrix.isHermitian_iff_isSymm.mp hC₂_pd.inv.isHermitian
  have hc₃_int : ∫ x, (x.ofLp ⬝ᵥ ((A₀ ^ 2) *ᵥ x.ofLp)) • x ∂μ_z = c₃_raw := by
    have h := integral_mulVec_posDefInvSqrt_sq_mulVec hα₁ hα₂ hsum m
    dsimp only at h
    have hΔ2 : Δ ^ 2 = (1 + β * ‖m‖ ^ 2)⁻¹ := by
      dsimp only [Δ]; rw [inv_pow, Real.sq_sqrt h1βτ.le]
    dsimp only [c₃_raw]; rw [hΔ2]; exact h
  have hzBar := std_sampleMeanVec_orders hα₁ hα₂ hsum m hz
  have hraw := std_rawSecondMomentMatrix_orders hα₁ hα₂ hsum m hz
  have hA2 := posDefInvSqrt_sq_std_linearization hα₁ hα₂ hsum m hz
  have hr : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hA2_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ A₂_hat n ω - A₀ ^ 2) :=
    IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb hr hA2.2
  have hA2_bigO : IsBigOInProb (fun _ : ℕ ↦ P) A₂_hat :=
    isBigOInProb_const_add_of_isLittleOInProb hA2_o
  have ⟨hz_indep, hz_law⟩ := (isIIDGaussianLocationMixture_iff _ _ _ _ _ _ _).mp hz
  have htr_z2_lln : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n,
        (z k ω).ofLp ⬝ᵥ ((A₀ ^ 2) *ᵥ (z k ω).ofLp)) - (p : ℝ)) := by
    let q_fn : EuclideanSpace ℝ (Fin p) → ℝ := fun x ↦ x.ofLp ⬝ᵥ ((A₀ ^ 2) *ᵥ x.ofLp)
    let Y : ℕ → Ω → ℝ := fun k ω ↦ q_fn (z k ω)
    let T_A2_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) (A₀ ^ 2)
    have hmeas_q : Measurable q_fn := by
      have hquad : q_fn = fun x ↦ ⟪x, T_A2_clm x⟫ := by
        ext x; rw [inner_eq_dotProduct_am, Matrix.toEuclideanCLM_apply, toEuclideanLin_ofLp_am]
      rw [hquad]; exact (continuous_id.inner T_A2_clm.continuous).measurable
    have hLp_μ : MemLp q_fn 1 μ_z := by
      refine memLp_of_norm_le_pow_gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1 1
        hmeas_q (C := ‖T_A2_clm‖ + 1) (d := 2) fun x ↦ ?_
      have h1 : q_fn x = ⟪x, T_A2_clm x⟫ := by
        rw [inner_eq_dotProduct_am, Matrix.toEuclideanCLM_apply, toEuclideanLin_ofLp_am]
      rw [Real.norm_eq_abs, h1]
      have hbd := (abs_real_inner_le_norm x (T_A2_clm x)).trans
        (mul_le_mul_of_nonneg_left (T_A2_clm.le_opNorm x) (norm_nonneg x))
      have hx0 := norm_nonneg x; have hA0 := norm_nonneg T_A2_clm
      nlinarith [sq_nonneg ‖x‖]
    have hint_μ : Integrable q_fn μ_z := memLp_one_iff_integrable.mp hLp_μ
    have hint_Y : Integrable (Y 0) P :=
      (integrable_map_measure hmeas_q.aestronglyMeasurable
        (hz_law 0).aemeasurable).mp ((hz_law 0).map_eq.symm ▸ hint_μ)
    have hint_kl (r s : Fin p) :
        Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ x.ofLp r * x.ofLp s) μ_z := by
      refine integrable_gaussianLocationMixture α₁ α₂ ?_ ?_ <;>
        exact integrable_of_eval_mvPolynomial_eq _ 1 (MvPolynomial.X r * MvPolynomial.X s)
          fun _ ↦ by simp
    have hmean_μ : ∫ x : EuclideanSpace ℝ (Fin p), q_fn x ∂μ_z = (p : ℝ) := by
      have hpt (x : EuclideanSpace ℝ (Fin p)) :
          q_fn x = ∑ r : Fin p, ∑ s : Fin p, (A₀ ^ 2) r s * (x.ofLp r * x.ofLp s) := by
        simp only [q_fn, dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hpt]
      have hint_r (r : Fin p) : Integrable
          (fun x : EuclideanSpace ℝ (Fin p) ↦
            ∑ s : Fin p, (A₀ ^ 2) r s * (x.ofLp r * x.ofLp s)) μ_z :=
        integrable_finsetSum Finset.univ fun s _ ↦ (hint_kl r s).const_mul ((A₀ ^ 2) r s)
      rw [integral_finsetSum Finset.univ fun r _ ↦ hint_r r]
      have hmean0 : popMeanVec μ_z = 0 := popMeanVec_gaussianLocationMixture_centered hα₁ hα₂ m 1
      have hint_x (r s : Fin p) :
          ∫ x : EuclideanSpace ℝ (Fin p), x.ofLp r * x.ofLp s ∂μ_z = C₂ r s := by
        have hμ_mem : MemLp id 2 μ_z :=
          memLp_id_gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1 2
        have hcoord (j : Fin p) : MemLp (fun x : EuclideanSpace ℝ (Fin p) ↦ x j) 2 μ_z := by
          simpa only [id_eq, EuclideanSpace.coe_proj] using
            hμ_mem.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj j)
        have hm0 (j : Fin p) : ∫ x : EuclideanSpace ℝ (Fin p), x j ∂μ_z = 0 := by
          have h0 := eval_integral_piLp (q := 2) (fun k ↦ (hcoord k).integrable one_le_two) j
          change (popMeanVec μ_z) j = _ at h0
          rw [hmean0] at h0; exact h0.symm
        change ∫ x : EuclideanSpace ℝ (Fin p), x r * x s ∂μ_z = popCovMatrix μ_z r s
        rw [popCovMatrix_eq_covMatrix μ_z hμ_mem, TauCeti.covMatrix_apply,
          ProbabilityTheory.covariance_eq_sub (hcoord r) (hcoord s),
          hm0 r, hm0 s, mul_zero, sub_zero]
        rfl
      have hC₂_symm : C₂.IsSymm := isSymm_popCovMatrix μ_z
      calc ∑ r : Fin p, ∫ x, ∑ s : Fin p, (A₀ ^ 2) r s * (x.ofLp r * x.ofLp s) ∂μ_z
          = ∑ r : Fin p, ∑ s : Fin p, (A₀ ^ 2) r s * C₂ s r := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [integral_finsetSum _ fun s _ ↦ (hint_kl r s).const_mul _]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [integral_const_mul, hint_x r s, hC₂_symm.apply s r]
        _ = (A₀ ^ 2 * C₂).trace := by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        _ = (1 : Matrix (Fin p) (Fin p) ℝ).trace := by
              rw [hA₀_sq_eq, Matrix.nonsing_inv_mul _
                ((Matrix.isUnit_iff_isUnit_det C₂).mp hC₂_pd.isUnit)]
        _ = (p : ℝ) := by simp
    have hmean_Y : ∫ ω', Y 0 ω' ∂P = (p : ℝ) := by
      have hmap := integral_map (hz_law 0).aemeasurable hmeas_q.aestronglyMeasurable
      rw [(hz_law 0).map_eq] at hmap; exact hmap.symm.trans hmean_μ
    simpa only [Y, q_fn, smul_eq_mul, hmean_Y] using isLittleOInProb_lln_of_integrable hint_Y
      (hz_indep.comp (fun _ ↦ q_fn) (fun _ ↦ hmeas_q))
      (fun k ↦ ((hz_law k).identDistrib (hz_law 0)).comp hmeas_q)
  have hkron_lln (r s t : Fin p) : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n,
        (z k ω).ofLp r * (z k ω).ofLp s * (z k ω).ofLp t) -
          β * γ * (m.ofLp r * m.ofLp s * m.ofLp t)) := by
    let f_y : EuclideanSpace ℝ (Fin p) → ℝ := fun x ↦ x.ofLp r * x.ofLp s * x.ofLp t
    let Y : ℕ → Ω → ℝ := fun k ω ↦ f_y (z k ω)
    have hmeas_y : Measurable f_y :=
      (((EuclideanSpace.proj (𝕜 := ℝ) r).measurable).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) s).measurable)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) t).measurable)
    have hint_μ : Integrable f_y μ_z := by
      refine integrable_gaussianLocationMixture α₁ α₂ ?_ ?_ <;>
        exact integrable_of_eval_mvPolynomial_eq _ 1
          ((MvPolynomial.X r * MvPolynomial.X s) * MvPolynomial.X t) fun _ ↦ by simp [f_y]
    have hint_Y : Integrable (Y 0) P :=
      (integrable_map_measure hmeas_y.aestronglyMeasurable
        (hz_law 0).aemeasurable).mp ((hz_law 0).map_eq.symm ▸ hint_μ)
    have hmean_μ : ∫ x : EuclideanSpace ℝ (Fin p), f_y x ∂μ_z =
        β * γ * (m.ofLp r * m.ofLp s * m.ofLp t) := by
      have hcov_r : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦
          Matrix.vecMulVec x.ofLp (fun kl : Fin p × Fin p ↦ x.ofLp kl.1 * x.ofLp kl.2)) μ_z := by
        refine integrable_matrix_iff.mpr fun i kl ↦ ?_
        refine integrable_gaussianLocationMixture α₁ α₂ ?_ ?_ <;>
          exact integrable_of_eval_mvPolynomial_eq _ 1
            (MvPolynomial.X i * (MvPolynomial.X kl.1 * MvPolynomial.X kl.2))
            fun _ ↦ by simp [Matrix.vecMulVec_apply]
      have h0 := integral_matrix_apply hcov_r r (s, t)
      rw [cov_x_kronecker hα₁ hα₂ hsum m Matrix.PosSemidef.one] at h0
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul] at h0
      calc ∫ x : EuclideanSpace ℝ (Fin p), f_y x ∂μ_z
          = ∫ x : EuclideanSpace ℝ (Fin p), x.ofLp r * (x.ofLp s * x.ofLp t) ∂μ_z :=
              integral_congr_ae (.of_forall fun x ↦ by simp only [f_y, mul_assoc])
        _ = β * γ * (m.ofLp r * m.ofLp s * m.ofLp t) := by rw [← h0]; ring
    have hmean_Y : ∫ ω', Y 0 ω' ∂P = β * γ * (m.ofLp r * m.ofLp s * m.ofLp t) := by
      have hmap := integral_map (hz_law 0).aemeasurable hmeas_y.aestronglyMeasurable
      rw [(hz_law 0).map_eq] at hmap; exact hmap.symm.trans hmean_μ
    simpa only [Y, f_y, smul_eq_mul, hmean_Y] using isLittleOInProb_lln_of_integrable hint_Y
      (hz_indep.comp (fun _ ↦ f_y) (fun _ ↦ hmeas_y))
      (fun k ↦ ((hz_law k).identDistrib (hz_law 0)).comp hmeas_y)
  have htr_mat_lln : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, ((zFin n ω i).ofLp ⬝ᵥ (A₂_hat n ω *ᵥ (zFin n ω i).ofLp)) -
        (p : ℝ)) := by
    have herr_entry (r s : Fin p) : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        (A₂_hat n ω r s - (A₀ ^ 2) r s) * rawSecondMomentMatrix (zFin n ω) r s) := by
      have herr_rs : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ A₂_hat n ω r s - (A₀ ^ 2) r s) :=
        hA2_o.of_norm_le zero_le_one (Eventually.of_forall fun n ω ↦ by
          rw [one_mul, Real.norm_eq_abs]; exact matrix_entry_abs_le_norm (A₂_hat n ω - A₀ ^ 2) r s)
      exact herr_rs.mul_of_isBigOInProb (isBigOInProb_matrix_entry r s hraw.2.2)
    refine (htr_z2_lln.add (isLittleOInProb_sum fun r ↦ isLittleOInProb_sum fun s ↦
      herr_entry r s)).congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
    have hdot (v : Fin p → ℝ) (M : Matrix (Fin p) (Fin p) ℝ) :
        v ⬝ᵥ (M *ᵥ v) = ∑ r : Fin p, ∑ s : Fin p, M r s * (v r * v s) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum_err : (n : ℝ)⁻¹ * ∑ i : Fin n,
          (zFin n ω i).ofLp ⬝ᵥ ((A₂_hat n ω - A₀ ^ 2) *ᵥ (zFin n ω i).ofLp) =
        ∑ r : Fin p, ∑ s : Fin p,
          (A₂_hat n ω r s - (A₀ ^ 2) r s) * rawSecondMomentMatrix (zFin n ω) r s := by
      simp_rw [hdot, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [rawSecondMomentMatrix_apply, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Matrix.sub_apply, zFin]; ring
    rw [← Fin.sum_univ_eq_sum_range, ← hsum_err]
    have hsplit_i (i : Fin n) : (zFin n ω i).ofLp ⬝ᵥ (A₂_hat n ω *ᵥ (zFin n ω i).ofLp) =
        (zFin n ω i).ofLp ⬝ᵥ ((A₀ ^ 2) *ᵥ (zFin n ω i).ofLp) +
          (zFin n ω i).ofLp ⬝ᵥ ((A₂_hat n ω - A₀ ^ 2) *ᵥ (zFin n ω i).ofLp) := by
      have hM : A₂_hat n ω = A₀ ^ 2 + (A₂_hat n ω - A₀ ^ 2) := by abel
      nth_rw 1 [hM, Matrix.add_mulVec, dotProduct_add]
    simp_rw [hsplit_i, Finset.sum_add_distrib, mul_add]
    dsimp only [zFin]; ring
  have htermA_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n,
          ((zFin n ω i).ofLp ⬝ᵥ (A₂_hat n ω *ᵥ (zFin n ω i).ofLp)) • zFin n ω i - c₃_raw) -
        (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n,
            ((z i.1 ω).ofLp ⬝ᵥ ((A₀ ^ 2) *ᵥ (z i.1 ω).ofLp)) • z i.1 ω - c₃_raw) +
          (β * γ) • (((lin_M n ω *ᵥ m.ofLp) ⬝ᵥ m.ofLp) • m))) := by
    have h1 : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        ∑ t : Fin p, (∑ r : Fin p, ∑ s : Fin p,
          (Real.sqrt n * (A₂_hat n ω r s - (A₀ ^ 2) r s) - lin_M n ω r s) *
            ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
              (z k ω).ofLp r * (z k ω).ofLp s * (z k ω).ofLp t)) •
          EuclideanSpace.single t (1 : ℝ)) := by
      refine isLittleOInProb_sum fun t ↦ ?_
      exact (isLittleOInProb_sum fun r ↦ isLittleOInProb_sum fun s ↦ by
        have hl : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
            Real.sqrt n * (A₂_hat n ω r s - (A₀ ^ 2) r s) - lin_M n ω r s) :=
          hA2.1.of_norm_le zero_le_one (Eventually.of_forall fun n ω ↦ by
            rw [one_mul, Real.norm_eq_abs]
            exact matrix_entry_abs_le_norm (Real.sqrt n • (A₂_hat n ω - A₀ ^ 2) - lin_M n ω) r s)
        have hlln_O : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
            (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
              (z k ω).ofLp r * (z k ω).ofLp s * (z k ω).ofLp t) :=
          isBigOInProb_const_add_of_isLittleOInProb (hkron_lln r s t)
        exact hl.mul_of_isBigOInProb hlln_O).smul_of_isBigOInProb
          (IsBigOInProb.const (EuclideanSpace.single t (1 : ℝ)))
    have h2 : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        ∑ t : Fin p, (∑ r : Fin p, ∑ s : Fin p,
          lin_M n ω r s * (((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
            (z k ω).ofLp r * (z k ω).ofLp s * (z k ω).ofLp t) -
              β * γ * (m.ofLp r * m.ofLp s * m.ofLp t))) •
          EuclideanSpace.single t (1 : ℝ)) := by
      have hlin_O : IsBigOInProb (fun _ : ℕ ↦ P) lin_M :=
        hraw.1.of_norm_le (by positivity)
          (Eventually.of_forall fun _ _ ↦ norm_sylvesterLinA2_le _ hΔ _)
      refine isLittleOInProb_sum fun t ↦ ?_
      exact (isLittleOInProb_sum fun r ↦ isLittleOInProb_sum fun s ↦
        (isBigOInProb_matrix_entry r s hlin_O).mul_isLittleOInProb
          (hkron_lln r s t)).smul_of_isBigOInProb
            (IsBigOInProb.const (EuclideanSpace.single t (1 : ℝ)))
    refine (h1.add h2).congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
    ext t
    have hdot (v : Fin p → ℝ) (M : Matrix (Fin p) (Fin p) ℝ) :
        v ⬝ᵥ (M *ᵥ v) = ∑ r : Fin p, ∑ s : Fin p, M r s * (v r * v s) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hlin_m : β * γ * ((lin_M n ω *ᵥ m.ofLp ⬝ᵥ m.ofLp) * m.ofLp t) =
        ∑ r : Fin p, ∑ s : Fin p, lin_M n ω r s * (β * γ * (m.ofLp r * m.ofLp s * m.ofLp t)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hbasis (f : Fin p → ℝ) :
        (∑ x : Fin p, f x • EuclideanSpace.single x (1 : ℝ)).ofLp t = f t := by
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
      simp
    simp only [PiLp.add_apply, PiLp.sub_apply, hbasis]
    simp only [PiLp.smul_apply, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    rw [hlin_m]
    have hsplit_i (i : Fin n) : (zFin n ω i).ofLp ⬝ᵥ (A₂_hat n ω *ᵥ (zFin n ω i).ofLp) =
        (zFin n ω i).ofLp ⬝ᵥ ((A₀ ^ 2) *ᵥ (zFin n ω i).ofLp) +
          (zFin n ω i).ofLp ⬝ᵥ ((A₂_hat n ω - A₀ ^ 2) *ᵥ (zFin n ω i).ofLp) := by
      have hM : A₂_hat n ω = A₀ ^ 2 + (A₂_hat n ω - A₀ ^ 2) := by abel
      nth_rw 1 [hM, Matrix.add_mulVec, dotProduct_add]
    have hsum_err : Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ((zFin n ω i).ofLp ⬝ᵥ ((A₂_hat n ω - A₀ ^ 2) *ᵥ (zFin n ω i).ofLp)) *
            (zFin n ω i).ofLp t) =
        ∑ r : Fin p, ∑ s : Fin p, (Real.sqrt n * (A₂_hat n ω r s - (A₀ ^ 2) r s)) *
          ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (z k ω).ofLp r * (z k ω).ofLp s * (z k ω).ofLp t) := by
      simp_rw [← Fin.sum_univ_eq_sum_range]
      simp_rw [hdot, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun _ _ ↦
        by simp only [Matrix.sub_apply, zFin]; ring
    simp_rw [hsplit_i, add_mul, Finset.sum_add_distrib]
    have hmain : Real.sqrt n * ((n : ℝ)⁻¹ * (∑ i : Fin n,
          ((zFin n ω i).ofLp ⬝ᵥ ((A₀ ^ 2) *ᵥ (zFin n ω i).ofLp)) * (zFin n ω i).ofLp t +
          ∑ i : Fin n, ((zFin n ω i).ofLp ⬝ᵥ ((A₂_hat n ω - A₀ ^ 2) *ᵥ (zFin n ω i).ofLp)) *
            (zFin n ω i).ofLp t) - c₃_raw.ofLp t) =
        Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i : Fin n,
            ((z i.1 ω).ofLp ⬝ᵥ ((A₀ ^ 2) *ᵥ (z i.1 ω).ofLp)) * (z i.1 ω).ofLp t - c₃_raw.ofLp t) +
          ∑ r : Fin p, ∑ s : Fin p, (Real.sqrt n * (A₂_hat n ω r s - (A₀ ^ 2) r s)) *
            ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
              (z k ω).ofLp r * (z k ω).ofLp s * (z k ω).ofLp t) := by
      rw [mul_add, mul_sub, mul_add, ← hsum_err]; dsimp only [zFin]; ring
    rw [hmain]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
  have htermB_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      ((n : ℝ)⁻¹ * ∑ i : Fin n,
          (zFin n ω i).ofLp ⬝ᵥ (A₂_hat n ω *ᵥ (zFin n ω i).ofLp)) •
        (Real.sqrt n • sampleMeanVec (zFin n ω)) -
      (p : ℝ) • (Real.sqrt n • sampleMeanVec (zFin n ω))) := by
    refine (htr_mat_lln.smul_of_isBigOInProb hzBar.1).congr_eventually
      (Eventually.of_forall fun _ _ ↦ by rw [sub_smul])
  have htermC_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n,
        ((zFin n ω i).ofLp ⬝ᵥ (A₂_hat n ω *ᵥ (sampleMeanVec (zFin n ω)).ofLp) +
          (sampleMeanVec (zFin n ω)).ofLp ⬝ᵥ (A₂_hat n ω *ᵥ (zFin n ω i).ofLp)) •
          zFin n ω i) -
      (2 : ℝ) • (Real.sqrt n • sampleMeanVec (zFin n ω))) := by
    have hM2_symm (n : ℕ) (ω : Ω) : (A₂_hat n ω).IsSymm := by
      have hAs : (posDefInvSqrt (sampleCovMatrix (zFin n ω))).IsSymm :=
        isSymm_posDefInvSqrt_of_posSemidef
      rw [Matrix.IsSymm, show A₂_hat n ω = posDefInvSqrt (sampleCovMatrix (zFin n ω)) ^ 2 from rfl,
        sq, Matrix.transpose_mul, hAs.eq]
    let M_s (n : ℕ) (ω : Ω) : Matrix (Fin p) (Fin p) ℝ :=
      rawSecondMomentMatrix (zFin n ω) * A₂_hat n ω
    have hM_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ M_s n ω - C₂ * A₀ ^ 2) := by
      have ht1 : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
          (rawSecondMomentMatrix (zFin n ω) - C₂) * (A₂_hat n ω - A₀ ^ 2)) :=
        ((isLittleOInProb_norm_iff.mpr hraw.2.1).mul_of_isBigOInProb
          (isBigOInProb_norm_iff.mpr
            (IsBigOInProb.of_isLittleOInProb hA2_o))).of_norm_le zero_le_one
            (Eventually.of_forall fun _ _ ↦ by
              rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
              exact Matrix.frobenius_norm_mul _ _)
      have ht2 : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
          (rawSecondMomentMatrix (zFin n ω) - C₂) * A₀ ^ 2) :=
        ((isLittleOInProb_norm_iff.mpr hraw.2.1).mul_of_isBigOInProb
          (IsBigOInProb.const ‖A₀ ^ 2‖)).of_norm_le zero_le_one
            (Eventually.of_forall fun _ _ ↦ by
              rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
              exact Matrix.frobenius_norm_mul _ _)
      have ht3 : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
          C₂ * (A₂_hat n ω - A₀ ^ 2)) :=
        ((IsBigOInProb.const ‖C₂‖).mul_isLittleOInProb
          (isLittleOInProb_norm_iff.mpr hA2_o)).of_norm_le zero_le_one
            (Eventually.of_forall fun _ _ ↦ by
              rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
              exact Matrix.frobenius_norm_mul _ _)
      refine ((ht1.add ht2).add ht3).congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
      simp only [M_s, Matrix.sub_mul, Matrix.mul_sub]; abel
    have hM_vec : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        (2 : ℝ) • ((M_s n ω - C₂ * A₀ ^ 2).toEuclideanLin
          (Real.sqrt n • sampleMeanVec (zFin n ω)))) :=
      (((isLittleOInProb_norm_iff.mpr hM_o).mul_of_isBigOInProb
        (isBigOInProb_norm_iff.mpr hzBar.1)).of_norm_le zero_le_one
          (Eventually.of_forall fun _ _ ↦ by
            rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            exact norm_toEuclideanLin_le _ _)).const_smul 2
    have hCA2 : C₂ * A₀ ^ 2 = 1 := by
      rw [hA₀_sq_eq, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det C₂).mp hC₂_pd.isUnit)]
    refine hM_vec.congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
    have hsub_lin :
        (M_s n ω - C₂ * A₀ ^ 2).toEuclideanLin (Real.sqrt n • sampleMeanVec (zFin n ω)) =
        (M_s n ω).toEuclideanLin (Real.sqrt n • sampleMeanVec (zFin n ω)) -
          Real.sqrt n • sampleMeanVec (zFin n ω) := by
      rw [hCA2]; ext t
      simp only [PiLp.sub_apply, toEuclideanLin_ofLp_am, Matrix.sub_mulVec, Matrix.one_mulVec,
        Pi.sub_apply]
    rw [hsub_lin, smul_sub]
    congr 1
    ext t
    have hdot_eq (i : Fin n) :
        (zFin n ω i).ofLp ⬝ᵥ (A₂_hat n ω *ᵥ (sampleMeanVec (zFin n ω)).ofLp) +
          (sampleMeanVec (zFin n ω)).ofLp ⬝ᵥ (A₂_hat n ω *ᵥ (zFin n ω i).ofLp) =
        2 * ((zFin n ω i).ofLp ⬝ᵥ (A₂_hat n ω *ᵥ (sampleMeanVec (zFin n ω)).ofLp)) := by
      have h1 : (sampleMeanVec (zFin n ω)).ofLp ⬝ᵥ (A₂_hat n ω *ᵥ (zFin n ω i).ofLp) =
          (zFin n ω i).ofLp ⬝ᵥ (A₂_hat n ω *ᵥ (sampleMeanVec (zFin n ω)).ofLp) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (hM2_symm n ω).eq, dotProduct_comm]
      rw [h1]; ring
    simp_rw [hdot_eq]
    simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
      toEuclideanLin_ofLp_am, Matrix.mulVec, dotProduct, M_s, Matrix.mul_apply,
      rawSecondMomentMatrix_apply]
    have hL :
        Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          (2 * ∑ r : Fin p, (zFin n ω i).ofLp r *
            ∑ s : Fin p, A₂_hat n ω r s * (sampleMeanVec (zFin n ω)).ofLp s) *
          (zFin n ω i).ofLp t) =
        2 * ∑ s : Fin p, (∑ r : Fin p, ((n : ℝ)⁻¹ * ∑ i : Fin n,
          (zFin n ω i).ofLp t * (zFin n ω i).ofLp r) * A₂_hat n ω r s) *
          (Real.sqrt n * (sampleMeanVec (zFin n ω)).ofLp s) := by
      calc Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i : Fin n,
            (2 * ∑ r : Fin p, (zFin n ω i).ofLp r *
              ∑ s : Fin p, A₂_hat n ω r s * (sampleMeanVec (zFin n ω)).ofLp s) *
            (zFin n ω i).ofLp t)
          = ∑ i : Fin n, ∑ r : Fin p, ∑ s : Fin p,
              2 * Real.sqrt n * (n : ℝ)⁻¹ * ((zFin n ω i).ofLp t * (zFin n ω i).ofLp r) *
                A₂_hat n ω r s * (sampleMeanVec (zFin n ω)).ofLp s := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦
              Finset.sum_congr rfl fun s _ ↦ by ring
        _ = ∑ r : Fin p, ∑ i : Fin n, ∑ s : Fin p,
              2 * Real.sqrt n * (n : ℝ)⁻¹ * ((zFin n ω i).ofLp t * (zFin n ω i).ofLp r) *
                A₂_hat n ω r s * (sampleMeanVec (zFin n ω)).ofLp s := Finset.sum_comm
        _ = ∑ r : Fin p, ∑ s : Fin p, ∑ i : Fin n,
              2 * Real.sqrt n * (n : ℝ)⁻¹ * ((zFin n ω i).ofLp t * (zFin n ω i).ofLp r) *
                A₂_hat n ω r s * (sampleMeanVec (zFin n ω)).ofLp s :=
            Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
        _ = ∑ s : Fin p, ∑ r : Fin p, ∑ i : Fin n,
              2 * Real.sqrt n * (n : ℝ)⁻¹ * ((zFin n ω i).ofLp t * (zFin n ω i).ofLp r) *
                A₂_hat n ω r s * (sampleMeanVec (zFin n ω)).ofLp s := Finset.sum_comm
        _ = _ := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦
              Finset.sum_congr rfl fun i _ ↦ by ring
    exact hL.symm
  have htermD_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n • ((2 * ((sampleMeanVec (zFin n ω)).ofLp ⬝ᵥ
        (A₂_hat n ω *ᵥ (sampleMeanVec (zFin n ω)).ofLp))) • sampleMeanVec (zFin n ω))) := by
    have hMv_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        A₂_hat n ω |>.toEuclideanLin (sampleMeanVec (zFin n ω))) :=
      ((isBigOInProb_norm_iff.mpr hA2_bigO).mul_isLittleOInProb
        (isLittleOInProb_norm_iff.mpr hzBar.2.1)).of_norm_le zero_le_one
          (Eventually.of_forall fun _ _ ↦ by
            rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            exact norm_toEuclideanLin_le _ _)
    have hinner_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        (sampleMeanVec (zFin n ω)).ofLp ⬝ᵥ (A₂_hat n ω *ᵥ (sampleMeanVec (zFin n ω)).ofLp)) :=
      ((isLittleOInProb_norm_iff.mpr hzBar.2.1).mul_of_isBigOInProb
        (IsBigOInProb.of_isLittleOInProb (isLittleOInProb_norm_iff.mpr hMv_o))).of_norm_le
          zero_le_one (Eventually.of_forall fun n ω ↦ by
            rw [one_mul, Real.norm_eq_abs,
              Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            have h1 : (sampleMeanVec (zFin n ω)).ofLp ⬝ᵥ
                (A₂_hat n ω *ᵥ (sampleMeanVec (zFin n ω)).ofLp) =
                ⟪sampleMeanVec (zFin n ω),
                  (A₂_hat n ω).toEuclideanLin (sampleMeanVec (zFin n ω))⟫ := by
              rw [inner_eq_dotProduct_am, toEuclideanLin_ofLp_am]
            rw [h1]; exact abs_real_inner_le_norm _ _)
    refine ((hinner_o.smul_of_isBigOInProb hzBar.1).const_smul 2).congr_eventually
      (Eventually.of_forall fun n ω ↦ ?_)
    rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
  have hlin_raw : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n • (rawSampleThirdMat (zFin n ω) (A₂_hat n ω) - c₃_raw) -
        (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n,
            ((z i.1 ω).ofLp ⬝ᵥ ((A₀ ^ 2) *ᵥ (z i.1 ω).ofLp)) • z i.1 ω - c₃_raw) -
          ((p : ℝ) + 2) • (Real.sqrt n • sampleMeanVec (zFin n ω)) +
          (β * γ) • (((lin_M n ω *ᵥ m.ofLp) ⬝ᵥ m.ofLp) • m))) := by
    refine (((htermA_o.sub htermB_o).sub htermC_o).add htermD_o).congr_eventually
      ((eventually_ge_atTop 1).mono fun n hn ω ↦ ?_)
    have hraw_eq := rawSampleThird_matrix_eq hn (zFin n ω) (A₂_hat n ω)
    have hsm_add : ((p : ℝ) + 2) • (Real.sqrt n • sampleMeanVec (zFin n ω)) =
        (p : ℝ) • (Real.sqrt n • sampleMeanVec (zFin n ω)) +
          (2 : ℝ) • (Real.sqrt n • sampleMeanVec (zFin n ω)) := add_smul _ _ _
    have hA_mul : Real.sqrt n • (rawSampleThirdMat (zFin n ω) (A₂_hat n ω) - c₃_raw) =
        Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n,
            ((zFin n ω i).ofLp ⬝ᵥ (A₂_hat n ω *ᵥ (zFin n ω i).ofLp)) • zFin n ω i - c₃_raw) -
          ((n : ℝ)⁻¹ * ∑ i : Fin n, (zFin n ω i).ofLp ⬝ᵥ (A₂_hat n ω *ᵥ (zFin n ω i).ofLp)) •
            (Real.sqrt n • sampleMeanVec (zFin n ω)) -
          Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n,
            ((zFin n ω i).ofLp ⬝ᵥ (A₂_hat n ω *ᵥ (sampleMeanVec (zFin n ω)).ofLp) +
              (sampleMeanVec (zFin n ω)).ofLp ⬝ᵥ (A₂_hat n ω *ᵥ (zFin n ω i).ofLp)) •
              zFin n ω i) +
          Real.sqrt n • ((2 * ((sampleMeanVec (zFin n ω)).ofLp ⬝ᵥ
            (A₂_hat n ω *ᵥ (sampleMeanVec (zFin n ω)).ofLp))) • sampleMeanVec (zFin n ω)) := by
      dsimp only [rawSampleThirdMat]
      rw [hraw_eq]
      simp only [smul_sub, smul_add]
      rw [smul_comm (Real.sqrt n)
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (zFin n ω i).ofLp ⬝ᵥ (A₂_hat n ω *ᵥ (zFin n ω i).ofLp))]
      abel
    rw [hA_mul, hsm_add]; abel
  have hr_bigO : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n • (rawSampleThirdMat (zFin n ω) (A₂_hat n ω) - c₃_raw)) := by
    let f_raw : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
      fun x ↦ (x.ofLp ⬝ᵥ ((A₀ ^ 2) *ᵥ x.ofLp)) • x
    let T_A2_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) (A₀ ^ 2)
    have hf_meas : Measurable f_raw := by
      have hq : (fun x : EuclideanSpace ℝ (Fin p) ↦ x.ofLp ⬝ᵥ ((A₀ ^ 2) *ᵥ x.ofLp)) =
          fun x ↦ ⟪x, T_A2_clm x⟫ := by
        ext x; rw [inner_eq_dotProduct_am, Matrix.toEuclideanCLM_apply, toEuclideanLin_ofLp_am]
      have hf_rew : f_raw = fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪x, T_A2_clm x⟫ • x :=
        funext fun x ↦ by dsimp only [f_raw]; rw [congrFun hq x]
      rw [hf_rew]
      have hc : Continuous (fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪x, T_A2_clm x⟫) :=
        continuous_id.inner T_A2_clm.continuous
      exact hc.measurable.smul measurable_id
    have hf_bd : ∀ x, ‖f_raw x‖ ≤ (‖T_A2_clm‖ + 1) * (1 + ‖x‖) ^ 3 := fun x ↦ by
      have hq : |x.ofLp ⬝ᵥ ((A₀ ^ 2) *ᵥ x.ofLp)| ≤ ‖T_A2_clm‖ * ‖x‖ ^ 2 := by
        rw [show x.ofLp ⬝ᵥ ((A₀ ^ 2) *ᵥ x.ofLp) = ⟪x, T_A2_clm x⟫ by
          rw [inner_eq_dotProduct_am, Matrix.toEuclideanCLM_apply, toEuclideanLin_ofLp_am]]
        exact (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left (T_A2_clm.le_opNorm x) (norm_nonneg x)).trans_eq (by ring))
      rw [norm_smul, Real.norm_eq_abs]; have hx0 := norm_nonneg x; have hA0 := norm_nonneg T_A2_clm
      nlinarith [sq_nonneg ‖x‖]
    have ht1_O : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n,
          ((z i.1 ω).ofLp ⬝ᵥ ((A₀ ^ 2) *ᵥ (z i.1 ω).ofLp)) • z i.1 ω - c₃_raw)) := by
      have h0 := iid_mixture_sample_avg_isBigOInProb hα₁ hα₂ hsum m hz f_raw hf_meas hf_bd
      dsimp only [f_raw] at h0; rwa [hc₃_int] at h0
    have ht2_O : IsBigOInProb (fun _ : ℕ ↦ P)
        (fun n ω ↦ ((p : ℝ) + 2) • (Real.sqrt n • sampleMeanVec (zFin n ω))) :=
      hzBar.1.const_smul ((p : ℝ) + 2)
    have hlinM_O : IsBigOInProb (fun _ : ℕ ↦ P) lin_M :=
      hraw.1.of_norm_le (by positivity)
        (Eventually.of_forall fun _ _ ↦ norm_sylvesterLinA2_le _ hΔ _)
    have ht3_O : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        (β * γ) • (((lin_M n ω *ᵥ m.ofLp) ⬝ᵥ m.ofLp) • m)) := by
      have hd_O : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ (lin_M n ω *ᵥ m.ofLp) ⬝ᵥ m.ofLp) :=
        (isBigOInProb_dotProduct_mulVec m m hlinM_O).congr_ae_eventually
          (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ dotProduct_comm _ _)
      exact (hd_O.smul (IsBigOInProb.const m)).const_smul (β * γ)
    exact ((IsBigOInProb.of_isLittleOInProb hlin_raw).add
        ((ht1_O.sub ht2_O).add ht3_O)).congr_ae_eventually
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ sub_add_cancel _ _)
  exact ⟨hlin_raw, hr_bigO⟩

private lemma aeMom_std_alg {E : Type*} [AddCommGroup E]
    (e_diff e_r e_A2 g₁ g₂ qθ gsum : E)
    (hq : qθ = (e_diff + e_r) + e_A2) (hg : g₁ + g₂ = gsum) :
    (e_diff + (e_r - g₁)) + (e_A2 - g₂) = qθ - gsum := by
  subst hq; subst hg; abel

/-- **Standardized $O_P(n^{-1/2})$ rate and orthogonal-complement CLT linearization** for
$\hat{\boldsymbol{\theta}}_{\mathrm{R}}$ (`main.tex` lines 1383–1466). -/
theorem aeMom_std_linearization {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1 z) :
    let β := mixtureBeta α₁ α₂
    let γ := mixtureGamma α₁ α₂
    let τ := ‖m‖ ^ 2
    let Δ := (Real.sqrt (1 + β * τ))⁻¹
    let H := β * γ * Δ ^ 4 * τ
    let w := ‖m‖⁻¹ • m
    let Q := orthComplProjMatrix m
    let G_R : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun y ↦
      (-((p : ℝ) + 2) - H * ‖m‖ * ⟪w, y⟫ + Δ ^ 2 * ⟪w, y⟫ ^ 2 + ‖Q.toEuclideanLin y‖ ^ 2) •
        Q.toEuclideanLin y
    IsBigOInProb (fun _ : ℕ ↦ P)
        (fun n ω ↦ Real.sqrt n • (aeMomSampleEstimator (fun i : Fin n ↦ z i.1 ω) - H • m)) ∧
      IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        Q.toEuclideanLin
            (Real.sqrt n • (aeMomSampleEstimator (fun i : Fin n ↦ z i.1 ω) - H • m)) -
          Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, G_R (z i.1 ω))) := by
  dsimp only
  set β := mixtureBeta α₁ α₂
  set γ := mixtureGamma α₁ α₂
  set τ := ‖m‖ ^ 2
  set Δ := (Real.sqrt (1 + β * τ))⁻¹
  set H := β * γ * Δ ^ 4 * τ
  set w := ‖m‖⁻¹ • m
  set Q := orthComplProjMatrix m
  set μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
  set C₂ := popCovMatrix μ_z
  set A₀ := posDefInvSqrt C₂
  set c₃_raw : EuclideanSpace ℝ (Fin p) := (β * γ * (Δ ^ 2 * ‖m‖ ^ 2)) • m
  set zFin : (n : ℕ) → Ω → Fin n → EuclideanSpace ℝ (Fin p) := fun _ ω i ↦ z i.1 ω
  set A₂_hat : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω ↦ posDefInvSqrt (sampleCovMatrix (zFin n ω)) ^ 2
  set r_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
    fun n ω ↦ rawSampleThirdMat (zFin n ω) (A₂_hat n ω)
  have hβ : 0 ≤ β := mul_nonneg hα₁ hα₂
  have h1βτ : 0 < 1 + β * τ := by positivity
  have hΔ : 0 < Δ := inv_pos.mpr (Real.sqrt_pos.mpr h1βτ)
  have hC₂_eq : C₂ = (1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp :=
    cov_x hα₁ hα₂ hsum m Matrix.PosSemidef.one
  have hQA₀2 : Q * A₀ ^ 2 = Q := by
    rw [show A₀ = posDefInvSqrt C₂ from rfl, hC₂_eq]
    exact orthComplProjMatrix_mul_posDefInvSqrt_sq_eq m hβ
  have hQA₀2_lin (v : EuclideanSpace ℝ (Fin p)) :
      Q.toEuclideanLin ((A₀ ^ 2).toEuclideanLin v) = Q.toEuclideanLin v := by
    rw [← toEuclideanLin_mul_apply, hQA₀2]
  have hA₀2_m : (A₀ ^ 2).toEuclideanLin m = Δ ^ 2 • m := by
    have hAm : A₀.toEuclideanLin m = Δ • m := by
      rw [show A₀ = posDefInvSqrt C₂ from rfl, hC₂_eq]
      exact toEuclideanLin_posDefInvSqrt_one_add_smul_vecMulVec_self m hβ
    rw [sq, toEuclideanLin_mul_apply, hAm, map_smul, hAm, smul_smul, sq]
  have hA₀2_c₃ : (A₀ ^ 2).toEuclideanLin c₃_raw = H • m := by
    dsimp only [c₃_raw, H, τ]
    rw [map_smul, hA₀2_m, smul_smul]; congr 1; ring
  have hθ_eq (n : ℕ) (ω : Ω) :
      aeMomSampleEstimator (zFin n ω) = (A₂_hat n ω).toEuclideanLin (r_hat n ω) :=
    aeMom_whiten_unfold_formula (zFin n ω)
  have hθ_split (n : ℕ) (ω : Ω) :
      Real.sqrt n • (aeMomSampleEstimator (zFin n ω) - H • m) =
        (A₂_hat n ω).toEuclideanLin (Real.sqrt n • (r_hat n ω - c₃_raw)) +
          (Real.sqrt n • (A₂_hat n ω - A₀ ^ 2)).toEuclideanLin c₃_raw := by
    rw [hθ_eq, ← hA₀2_c₃]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, toEuclideanLin_ofLp_am,
      WithLp.ofLp_smul, WithLp.ofLp_sub, Matrix.mulVec_smul, Matrix.mulVec_sub,
      Matrix.smul_mulVec, Matrix.sub_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have ⟨hr_lin, hr_bigO⟩ := rawSampleThirdMat_linearization hα₁ hα₂ hsum m hz
  have hA2 := posDefInvSqrt_sq_std_linearization hα₁ hα₂ hsum m hz
  have hA2_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ A₂_hat n ω - A₀ ^ 2) :=
    IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hA2.2
  have hA2_bigO : IsBigOInProb (fun _ : ℕ ↦ P) A₂_hat :=
    isBigOInProb_const_add_of_isLittleOInProb hA2_o
  have hfirst_O : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      (A₂_hat n ω).toEuclideanLin (Real.sqrt n • (r_hat n ω - c₃_raw))) :=
    ((isBigOInProb_norm_iff.mpr hA2_bigO).mul
      (isBigOInProb_norm_iff.mpr hr_bigO)).of_norm_le zero_le_one
        (Eventually.of_forall fun _ _ ↦ by
          rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact norm_toEuclideanLin_le _ _)
  have hsecond_O : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      (Real.sqrt n • (A₂_hat n ω - A₀ ^ 2)).toEuclideanLin c₃_raw) :=
    isBigOInProb_toEuclideanLin c₃_raw hA2.2
  have hbigO : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n • (aeMomSampleEstimator (zFin n ω) - H • m)) :=
    (hfirst_O.add hsecond_O).congr_ae_eventually
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ (hθ_split n ω).symm)
  refine ⟨hbigO, ?_⟩
  have herr_diff_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Q.toEuclideanLin ((A₂_hat n ω - A₀ ^ 2).toEuclideanLin
        (Real.sqrt n • (r_hat n ω - c₃_raw)))) := by
    have hv_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        (A₂_hat n ω - A₀ ^ 2).toEuclideanLin (Real.sqrt n • (r_hat n ω - c₃_raw))) :=
      ((isLittleOInProb_norm_iff.mpr hA2_o).mul_of_isBigOInProb
        (isBigOInProb_norm_iff.mpr hr_bigO)).of_norm_le zero_le_one
          (Eventually.of_forall fun _ _ ↦ by
            rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            exact norm_toEuclideanLin_le _ _)
    exact hv_o.of_norm_le (norm_nonneg Q)
      (Eventually.of_forall fun _ _ ↦ norm_toEuclideanLin_le _ _)
  have hQ_r_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Q.toEuclideanLin (Real.sqrt n • (r_hat n ω - c₃_raw)) -
        Q.toEuclideanLin (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n,
            ((z i.1 ω).ofLp ⬝ᵥ ((A₀ ^ 2) *ᵥ (z i.1 ω).ofLp)) • z i.1 ω - c₃_raw) -
          ((p : ℝ) + 2) • (Real.sqrt n • sampleMeanVec (zFin n ω)) +
          (β * γ) • (((sylvesterLinA2 A₀ Δ (Real.sqrt n •
            (rawSecondMomentMatrix (zFin n ω) - C₂)) *ᵥ m.ofLp) ⬝ᵥ m.ofLp) • m))) := by
    refine (hr_lin.of_norm_le (norm_nonneg Q)
      (Eventually.of_forall fun _ _ ↦ norm_toEuclideanLin_le _ _)).congr_eventually
      (Eventually.of_forall fun _ _ ↦ by rw [map_sub])
  have hQ_A2_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Q.toEuclideanLin ((Real.sqrt n • (A₂_hat n ω - A₀ ^ 2)).toEuclideanLin c₃_raw) -
        Q.toEuclideanLin ((sylvesterLinA2 A₀ Δ (Real.sqrt n •
          (rawSecondMomentMatrix (zFin n ω) - C₂))).toEuclideanLin c₃_raw)) := by
    have hv_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        (Real.sqrt n • (A₂_hat n ω - A₀ ^ 2) -
          sylvesterLinA2 A₀ Δ (Real.sqrt n •
            (rawSecondMomentMatrix (zFin n ω) - C₂))).toEuclideanLin c₃_raw) :=
      isLittleOInProb_toEuclideanLin c₃_raw hA2.1
    refine (hv_o.of_norm_le (norm_nonneg Q)
      (Eventually.of_forall fun _ _ ↦ norm_toEuclideanLin_le _ _)).congr_eventually
      (Eventually.of_forall fun n ω ↦ ?_)
    rw [← map_sub]; congr 1; ext i
    simp only [PiLp.sub_apply, toEuclideanLin_ofLp_am, Matrix.sub_mulVec, Pi.sub_apply]
  have hQ_m : Q.toEuclideanLin m = 0 := toEuclideanLin_orthComplProjMatrix_self m
  have hC₂_m : C₂.toEuclideanLin m = (1 + β * τ) • m := by
    ext i; rw [toEuclideanLin_ofLp_am, hC₂_eq, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
    have hm2 : m.ofLp ⬝ᵥ m.ofLp = τ := by
      rw [← inner_eq_dotProduct_am, real_inner_self_eq_norm_sq]
    rw [hm2]
    simp only [WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_smul]; ring
  have hdot_sq (y : EuclideanSpace ℝ (Fin p)) :
      y.ofLp ⬝ᵥ ((A₀ ^ 2) *ᵥ y.ofLp) = Δ ^ 2 * ⟪w, y⟫ ^ 2 + ‖Q.toEuclideanLin y‖ ^ 2 := by
    rw [show A₀ = posDefInvSqrt C₂ from rfl, hC₂_eq]
    exact dotProduct_posDefInvSqrt_sq_std hm hβ y
  refine ((herr_diff_o.add hQ_r_o).add hQ_A2_o).congr_eventually
    ((eventually_ge_atTop 1).mono fun n _ ω ↦ ?_)
  have hQ_first :
      Q.toEuclideanLin ((A₂_hat n ω).toEuclideanLin (Real.sqrt n • (r_hat n ω - c₃_raw))) =
      Q.toEuclideanLin ((A₂_hat n ω - A₀ ^ 2).toEuclideanLin (Real.sqrt n • (r_hat n ω - c₃_raw))) +
        Q.toEuclideanLin (Real.sqrt n • (r_hat n ω - c₃_raw)) := by
    have hsplit : (A₂_hat n ω).toEuclideanLin (Real.sqrt n • (r_hat n ω - c₃_raw)) =
        (A₂_hat n ω - A₀ ^ 2).toEuclideanLin (Real.sqrt n • (r_hat n ω - c₃_raw)) +
          (A₀ ^ 2).toEuclideanLin (Real.sqrt n • (r_hat n ω - c₃_raw)) := by
      ext i; simp only [PiLp.add_apply, toEuclideanLin_ofLp_am, Matrix.sub_mulVec, Pi.sub_apply]
      ring
    rw [hsplit, map_add, hQA₀2_lin]
  have hQ_lin_r :
      Q.toEuclideanLin (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n,
          ((z i.1 ω).ofLp ⬝ᵥ ((A₀ ^ 2) *ᵥ (z i.1 ω).ofLp)) • z i.1 ω - c₃_raw) -
        ((p : ℝ) + 2) • (Real.sqrt n • sampleMeanVec (zFin n ω)) +
        (β * γ) • (((sylvesterLinA2 A₀ Δ (Real.sqrt n •
          (rawSecondMomentMatrix (zFin n ω) - C₂)) *ᵥ m.ofLp) ⬝ᵥ m.ofLp) • m)) =
      Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n,
        (-((p : ℝ) + 2) + Δ ^ 2 * ⟪w, z i.1 ω⟫ ^ 2 + ‖Q.toEuclideanLin (z i.1 ω)‖ ^ 2) •
          Q.toEuclideanLin (z i.1 ω)) := by
    have hQc₃ : Q.toEuclideanLin c₃_raw = 0 := by
      dsimp only [c₃_raw]; rw [map_smul, hQ_m, smul_zero]
    rw [map_add, map_sub, map_smul, map_smul, map_smul, map_smul, map_smul, map_sub, hQc₃,
      sub_zero, map_smul, map_sum, hQ_m, smul_zero, smul_zero, add_zero, sampleMeanVec_def,
      map_smul, map_sum]
    simp_rw [map_smul, hdot_sq]
    rw [smul_comm ((p : ℝ) + 2) (Real.sqrt n), ← smul_sub,
      smul_comm ((p : ℝ) + 2) (n : ℝ)⁻¹, ← smul_sub]
    congr 2; rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul]; congr 1; ring
  have hQ_lin_A2 :
      Q.toEuclideanLin ((sylvesterLinA2 A₀ Δ (Real.sqrt n •
          (rawSecondMomentMatrix (zFin n ω) - C₂))).toEuclideanLin c₃_raw) =
      Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n,
        (-(H * ‖m‖ * ⟪w, z i.1 ω⟫)) • Q.toEuclideanLin (z i.1 ω)) := by
    have hsyl : sylvesterLinA2 A₀ Δ (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂)) =
        -(A₀ ^ 2 * (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂)) * A₀ ^ 2) := by
      rw [show A₀ = posDefInvSqrt C₂ from rfl, hC₂_eq]
      exact sylvesterLinA2_one_add_smul_vecMulVec m hβ _
    rw [hsyl, show (-(A₀ ^ 2 * (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂)) *
        A₀ ^ 2)).toEuclideanLin c₃_raw =
        -((A₀ ^ 2).toEuclideanLin
          ((Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂)).toEuclideanLin
            ((A₀ ^ 2).toEuclideanLin c₃_raw))) from by
        ext i; simp only [PiLp.neg_apply, toEuclideanLin_ofLp_am, Matrix.neg_mulVec,
          ← Matrix.mulVec_mulVec, Matrix.mul_assoc, Pi.neg_apply],
      map_neg, hQA₀2_lin, hA₀2_c₃, map_smul, map_smul]
    have hraw_diff : (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂)).toEuclideanLin m =
        Real.sqrt n •
          ((rawSecondMomentMatrix (zFin n ω)).toEuclideanLin m - C₂.toEuclideanLin m) := by
      ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, toEuclideanLin_ofLp_am,
        Matrix.smul_mulVec, Matrix.sub_mulVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have hQ_raw_diff : Q.toEuclideanLin (Real.sqrt n •
        ((rawSecondMomentMatrix (zFin n ω)).toEuclideanLin m - C₂.toEuclideanLin m)) =
        Real.sqrt n • Q.toEuclideanLin ((rawSecondMomentMatrix (zFin n ω)).toEuclideanLin m) := by
      rw [map_smul, map_sub, hC₂_m, map_smul, hQ_m, smul_zero, sub_zero]
    rw [hraw_diff, hQ_raw_diff]
    have hraw_vec : (rawSecondMomentMatrix (zFin n ω)).toEuclideanLin m =
        (n : ℝ)⁻¹ • ∑ i : Fin n, (‖m‖ * ⟪w, z i.1 ω⟫) • z i.1 ω := by
      ext r
      have hinner_w (i : Fin n) :
          ‖m‖ * ⟪w, z i.1 ω⟫ = ∑ s : Fin p, m.ofLp s * (z i.1 ω).ofLp s := by
        dsimp only [w]
        rw [inner_smul_left, starRingEnd_apply, star_trivial, inner_eq_dotProduct_am,
          ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hm), one_mul]
        rfl
      simp only [toEuclideanLin_ofLp_am, Matrix.mulVec, dotProduct, rawSecondMomentMatrix_apply,
        PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, hinner_w, zFin]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hraw_vec, LinearMap.map_smul, map_sum]
    simp_rw [LinearMap.map_smul]
    rw [smul_comm H (Real.sqrt n), smul_comm H (n : ℝ)⁻¹, ← smul_neg, ← smul_neg, ← neg_smul,
      Finset.smul_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]; congr 1; ring
  have hcomb :
      Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n,
          (-((p : ℝ) + 2) + Δ ^ 2 * ⟪w, z i.1 ω⟫ ^ 2 + ‖Q.toEuclideanLin (z i.1 ω)‖ ^ 2) •
            Q.toEuclideanLin (z i.1 ω)) +
        Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n,
          (-(H * ‖m‖ * ⟪w, z i.1 ω⟫)) • Q.toEuclideanLin (z i.1 ω)) =
      Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n,
        (-((p : ℝ) + 2) - H * ‖m‖ * ⟪w, z i.1 ω⟫ + Δ ^ 2 * ⟪w, z i.1 ω⟫ ^ 2 +
            ‖Q.toEuclideanLin (z i.1 ω)‖ ^ 2) • Q.toEuclideanLin (z i.1 ω)) := by
    rw [← smul_add, ← smul_add, ← Finset.sum_add_distrib]
    congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← add_smul]; congr 1; ring
  rw [hQ_lin_r, hQ_lin_A2]
  exact aeMom_std_alg _ _ _ _ _ _ _
    (by rw [hθ_split n ω, map_add, hQ_first]) hcomb

end StandardizedLinearization

/-! ### 3. Main Theorem: Limiting Distribution of $\hat{\boldsymbol{\theta}}_{\mathrm{R}}$ -/

section MainTheorem

/-- **Limiting distribution of the affine equivariant method-of-moments estimator
(`\label{theo:limiting_st_moment}`, `main.tex` lines 292–302)**:
for an i.i.d. sample $\mathbf{X}_i \sim \alpha_1 \mathcal{N}_p(\boldsymbol{\mu}_1,
\boldsymbol{\Sigma}) + \alpha_2 \mathcal{N}_p(\boldsymbol{\mu}_2, \boldsymbol{\Sigma})$ with
$0 < \alpha_2 < \alpha_1$, $\alpha_1 + \alpha_2 = 1$, $\boldsymbol{\mu}_1 \ne \boldsymbol{\mu}_2$,
and $\boldsymbol{\Sigma} > \mathbf{0}$,
$$\sqrt{n}\left(
  \frac{\hat{\boldsymbol{\theta}}_{\mathrm{R}}(\mathbf{X}_i)}
    {\|\hat{\boldsymbol{\theta}}_{\mathrm{R}}(\mathbf{X}_i)\|} -
  \frac{\boldsymbol{\theta}}{\|\boldsymbol{\theta}\|}\right)
\rightsquigarrow \mathcal{N}_p\!\left(\mathbf{0},\, C \frac{\tau}{\|\boldsymbol{\theta}\|^2}
  \mathbf{Q}_{\boldsymbol{\theta}} \boldsymbol{\Sigma}^{-1}
  \mathbf{Q}_{\boldsymbol{\theta}}\right),$$
where $C = C_0(\beta, \tau) + \frac{2(p + 1)(1 + \beta \tau)^4}{\beta^2 (1 - 4\beta) \tau^3} =
`aeMomLimitingConst p β τ` strictly exceeds $C_0(\beta, \tau)$. -/
theorem limiting_aeMomEstimator {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ}
    (hα₂ : 0 < α₂) (hα : α₂ < α₁) (hsum : α₁ + α₂ = 1)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} (hμ : μ₁ ≠ μ₂)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hX : IsIIDGaussianLocationMixture P α₁ α₂ μ₁ μ₂ S X) :
    let h := μ₂ - μ₁
    let β := mixtureBeta α₁ α₂
    let τ := mahalanobisTau h S
    let θ := discriminantDir h S
    let C := aeMomLimitingConst p β τ
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        Real.sqrt n • (‖aeMomSampleEstimator (fun i : Fin n ↦ X i.1 ω)‖⁻¹ •
          aeMomSampleEstimator (fun i : Fin n ↦ X i.1 ω) - ‖θ‖⁻¹ • θ))
      atTop id (fun _ : ℕ ↦ P)
      (multivariateGaussian 0
        ((C * (τ / ‖θ‖ ^ 2)) • (orthComplProjMatrix θ * S⁻¹ * orthComplProjMatrix θ))) := by
  dsimp only
  have hα₁ : 0 ≤ α₁ := (alpha_one_pos hα₂ hα).le
  set h := μ₂ - μ₁
  set m := (posDefInvSqrt S).toEuclideanLin h
  set β := mixtureBeta α₁ α₂
  set γ := mixtureGamma α₁ α₂
  set τ := mahalanobisTau h S
  set Δ := (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹
  set H := β * γ * Δ ^ 4 * ‖m‖ ^ 2
  have hh : h ≠ 0 := sub_ne_zero.mpr hμ.symm
  have hm : m ≠ 0 := by
    intro h0
    have hmul : posDefInvSqrt S *ᵥ h.ofLp = 0 := congrArg WithLp.ofLp h0
    have hcov : h.ofLp = 0 := by
      calc h.ofLp = (covSqrt S * posDefInvSqrt S) *ᵥ h.ofLp := by
            rw [hS.covSqrt_mul_posDefInvSqrt, Matrix.one_mulVec]
        _ = covSqrt S *ᵥ (posDefInvSqrt S *ᵥ h.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hmul, Matrix.mulVec_zero]
    exact hh (WithLp.ofLp_injective 2 hcov)
  have hm_sq : ‖m‖ ^ 2 = τ := by
    dsimp only [τ]
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left, hS.isSymm_posDefInvSqrt.eq,
      ← toEuclideanLin_mul_apply, hS.posDefInvSqrt_mul_self,
      mahalanobisTau_eq_inner_discriminantDir, discriminantDir_def]
  have hβ_pos : 0 < β := mixtureBeta_pos hα₂ hα
  have hγ_pos : 0 < γ := mixtureGamma_pos hα
  have hτ_pos : 0 < τ := mahalanobisTau_pos hh hS
  have hΔ_pos : 0 < Δ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hH_pos : 0 < H := by dsimp only [H]; rw [hm_sq]; positivity
  obtain ⟨hz, hX_eq⟩ := hX.whiten hsum hS
  have hΔ_eq : Δ = (Real.sqrt (1 + β * τ))⁻¹ := by dsimp only [Δ]; rw [hm_sq]
  have hH_eq : H = β * γ * Δ ^ 4 * τ := by dsimp only [H]; rw [hm_sq]
  have hcov_R := aeMom_orthCompl_cov_eq hα₂ hα hsum hm
  have hlin_R := aeMom_std_linearization hα₁ hα₂.le hsum hm hz
  dsimp only at hcov_R hlin_R
  set μ_z : Measure (EuclideanSpace ℝ (Fin p)) :=
    gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
  let G_lin : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun y ↦
    (-((p : ℝ) + 2) + -(H * ‖m‖) * ⟪‖m‖⁻¹ • m, y⟫ + Δ ^ 2 * ⟪‖m‖⁻¹ • m, y⟫ ^ 2 +
        (1 : ℝ) * ‖(orthComplProjMatrix m).toEuclideanLin y‖ ^ 2) •
      (orthComplProjMatrix m).toEuclideanLin y
  have hG_eq : G_lin = fun y ↦
      (-((p : ℝ) + 2) - H * ‖m‖ * ⟪‖m‖⁻¹ • m, y⟫ + Δ ^ 2 * ⟪‖m‖⁻¹ • m, y⟫ ^ 2 +
        ‖(orthComplProjMatrix m).toEuclideanLin y‖ ^ 2) •
      (orthComplProjMatrix m).toEuclideanLin y := by
    ext y i; simp only [G_lin, PiLp.smul_apply, smul_eq_mul]; ring
  have hcov : ∫ y, G_lin y ∂μ_z = 0 ∧
      TauCeti.covMatrix (μ_z.map G_lin) =
        ((H * ‖m‖) ^ 2 * aeMomLimitingConst p β τ) • orthComplProjMatrix m := by
    rw [hG_eq]
    dsimp only [β, γ, Δ, H]
    simpa only [hm_sq] using hcov_R
  have hlin : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      (orthComplProjMatrix m).toEuclideanLin (Real.sqrt n • (aeMomSampleEstimator
        (fun i : Fin n ↦ (posDefInvSqrt S).toEuclideanLin (X i.1 ω - (α₁ • μ₁ + α₂ • μ₂))) -
          H • m)) -
      Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, G_lin
        ((posDefInvSqrt S).toEuclideanLin (X i.1 ω - (α₁ • μ₁ + α₂ • μ₂))))) := by
    refine hlin_R.2.congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
    rw [hG_eq]
  obtain ⟨_, hX_law⟩ := (isIIDGaussianLocationMixture_iff _ _ _ _ _ _ _).mp hX
  let θ_X_raw : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
    fun n ω ↦ aeMomSampleEstimator (fun i : Fin n ↦ X i.1 ω)
  have hθ_X_aemeas (n : ℕ) : AEMeasurable (θ_X_raw n) P :=
    measurable_aeMomSampleEstimator.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ (hX_law i.1).aemeasurable)
  let θ_X : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ↦ (hθ_X_aemeas n).mk (θ_X_raw n)
  have hmeas_n (n : ℕ) : Measurable (θ_X n) := (hθ_X_aemeas n).measurable_mk
  have hAE_as : ∀ᶠ n in atTop, ∀ᵐ ω ∂P,
      θ_X n ω = (posDefInvSqrt S).toEuclideanLin (aeMomSampleEstimator
        (fun i : Fin n ↦ (posDefInvSqrt S).toEuclideanLin
          (X i.1 ω - (α₁ • μ₁ + α₂ • μ₂)))) := by
    refine Eventually.of_forall fun n ↦ ?_
    filter_upwards [(hθ_X_aemeas n).ae_eq_mk] with ω hω_mk
    have hX_fn : (fun i : Fin n ↦ X i.1 ω) = fun i ↦
        (covSqrt S).toEuclideanLin
          ((posDefInvSqrt S).toEuclideanLin (X i.1 ω - (α₁ • μ₁ + α₂ • μ₂))) +
          (α₁ • μ₁ + α₂ • μ₂) := funext fun i ↦ hX_eq i.1 ω
    have hae := aeMomSampleEstimator_isSampleAffineEquivariant
      (fun i : Fin n ↦ (posDefInvSqrt S).toEuclideanLin (X i.1 ω - (α₁ • μ₁ + α₂ • μ₂)))
      (covSqrt S) hS.posDef_covSqrt.isUnit (α₁ • μ₁ + α₂ • μ₂)
    have hS_symm : (covSqrt S)ᵀ = covSqrt S := isSymm_covSqrt S
    have hS_inv : (covSqrt S)⁻¹ = posDefInvSqrt S := by rw [posDefInvSqrt_def]
    rw [hS_symm] at hae
    change (hθ_X_aemeas n).mk (θ_X_raw n) ω = _
    rw [← hω_mk]
    dsimp only [θ_X_raw]
    rw [hX_fn]
    simpa only [hS_inv] using hae
  have htr := unsigned_orthCompl_clt_transfer hα₁ hα₂.le hsum hμ hS hX hmeas_n hAE_as hH_pos
    (a₀ := -((p : ℝ) + 2)) (a₁ := -(H * ‖m‖)) (a₂ := Δ ^ 2) (c := 1)
    (V_C := (H * ‖m‖) ^ 2 * aeMomLimitingConst p β τ) hlin_R.1 hcov hlin
  have hC_eq : ((H * ‖m‖) ^ 2 * aeMomLimitingConst p β τ) / (H ^ 2 * τ) =
      aeMomLimitingConst p β τ := by
    rw [← hm_sq]; field_simp [hH_pos.ne', norm_ne_zero_iff.mpr hm]
  dsimp only at htr ⊢
  rw [hC_eq] at htr
  have hfin_aemeas (n : ℕ) : AEMeasurable (fun ω ↦ Real.sqrt n •
      (‖θ_X_raw n ω‖⁻¹ • θ_X_raw n ω - ‖discriminantDir h S‖⁻¹ • discriminantDir h S)) P :=
    (((continuous_norm.measurable.comp_aemeasurable (hθ_X_aemeas n)).inv.smul
      (hθ_X_aemeas n)).sub aemeasurable_const).const_smul (Real.sqrt n)
  have hfin_diff : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n • (‖θ_X_raw n ω‖⁻¹ • θ_X_raw n ω -
        ‖discriminantDir h S‖⁻¹ • discriminantDir h S) -
      Real.sqrt n • (‖θ_X n ω‖⁻¹ • θ_X n ω -
        ‖discriminantDir h S‖⁻¹ • discriminantDir h S)) := by
    refine IsLittleOInProb.of_tendsto_ae (fun n ↦ (hfin_aemeas n).sub ?_) ?_
    · exact (((continuous_norm.measurable.comp (hmeas_n n)).inv.smul
        (hmeas_n n)).sub measurable_const).const_smul (Real.sqrt n) |>.aemeasurable
    · have h_all : ∀ᵐ ω ∂P, ∀ n, θ_X_raw n ω = θ_X n ω :=
        ae_all_iff.mpr fun n ↦ (hθ_X_aemeas n).ae_eq_mk
      filter_upwards [h_all] with ω hω
      have h_eq : (fun (n : ℕ) ↦ Real.sqrt n • (‖θ_X_raw n ω‖⁻¹ • θ_X_raw n ω -
          ‖discriminantDir h S‖⁻¹ • discriminantDir h S) -
          Real.sqrt n • (‖θ_X n ω‖⁻¹ • θ_X n ω -
          ‖discriminantDir h S‖⁻¹ • discriminantDir h S)) = fun _ ↦ 0 := by
        funext (n : ℕ); rw [hω n, sub_self]
      rw [h_eq]
      exact tendsto_const_nhds
  exact TendstoInDistribution.of_isLittleOInProb_sub htr hfin_aemeas hfin_diff

end MainTheorem

end Papers.arxiv_2508_02412
