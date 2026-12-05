module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvendu Kar, Murugesan Venkatapathi, "A
   fast solver for ill-conditioned linear systems using randomized stable solutions of its
   blocks", arXiv:2510.02156, https://arxiv.org/abs/2510.02156. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02156.SpectralErrorCore

import PaperLib.Analysis.Matrix.PrincipalPivot.Basic
import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm
import TauCeti.Analysis.InnerProductSpace.RangeProjection

/-!
# Zero-Damping Limit, Two-Sided Spectral Error Sandwiches, and Greedy Acceleration

This module formalizes under standard Lean axioms the small-damping asymptotic analysis,
two-sided spectral error-reduction sandwiches, and greedy top-residual acceleration
(`\label{thm:convergence_boost}`, `\label{eq:errbound4}`, `\label{eq:errbound5}`) for ROR-BK:

1. **Zero-damping limit (`tendsto_regBlockStep_nhdsWithin_zero`)**: as `lam → 0⁺`,
   `regBlockStep B b_B lam x` converges to `blockKaczmarzProjStep B b_B x = x + B⁺ (b_B - B x)`.
2. **Exact squared-error drop and two-sided spectral error sandwiches**:
   - Exact Pythagorean drop `‖blockKaczmarzProjStep B b_B x - x_star‖ ^ 2 =
     ‖x - x_star‖ ^ 2 - ‖B⁺ (B x - b_B)‖ ^ 2`.
   - Unregularized two-sided sandwich (`norm_blockKaczmarzProjStep_sub_sq_sandwich`):
     `‖x - x_star‖ ^ 2 - (minPosEigenvalue (Bᵀ * B))⁻¹ * ‖B x - b_B‖ ^ 2 ≤
       ‖blockKaczmarzProjStep B b_B x - x_star‖ ^ 2 ≤
       ‖x - x_star‖ ^ 2 - (maxPosEigenvalue (Bᵀ * B))⁻¹ * ‖B x - b_B‖ ^ 2`.
   - Finite-damping two-sided sandwich (`norm_regBlockStep_sub_sq_sandwich`) with exact damped
     coefficients `(2 * lam + μ) / (μ + lam) ^ 2` for `μ ∈ {minPosEigenvalue, maxPosEigenvalue}`.
3. **Greedy residual block acceleration (`\label{thm:convergence_boost}`)**:
   - Simultaneous `IsLeast` optimization of both the unregularized and damped spectral error-bound
     expressions over all `s`-row blocks `J : Finset m` (`J.card = s`) by any top-`s` residual
     block `IsTopResidualBlock A b x s I`
     (`isLeast_projStep_errBounds_of_isTopResidualBlock`,
      `isLeast_regStep_errBounds_of_isTopResidualBlock`).
   - Quantitative squared-error reduction (`norm_greedyResidualStep_sub_minNormSol_sq_le`),
     averaging lower bound relative to the global residual `‖A.linearResidual b x‖ ^ 2`, and
     strict contraction (`norm_rorBkOuterStep_sub_minNormSol_lt`) of `rorBkOuterStep`.

## Main declarations

- `Papers.«arxiv-2510.02156».tendsto_regBlockStep_nhdsWithin_zero`.
- `Papers.«arxiv-2510.02156».norm_blockKaczmarzProjStep_sub_sq`,
  `Papers.«arxiv-2510.02156».norm_blockKaczmarzProjStep_sub_sq_sandwich`,
  `Papers.«arxiv-2510.02156».norm_regBlockStep_sub_sq_sandwich`.
- `Papers.«arxiv-2510.02156».isLeast_projStep_errBounds_of_isTopResidualBlock`,
  `Papers.«arxiv-2510.02156».isLeast_regStep_errBounds_of_isTopResidualBlock`,
  `Papers.«arxiv-2510.02156».norm_greedyResidualStep_sub_minNormSol_sq_le`,
  `Papers.«arxiv-2510.02156».norm_greedyResidualStep_sub_minNormSol_sq_le_global`,
  `Papers.«arxiv-2510.02156».norm_rorBkOuterStep_sub_minNormSol_lt`.

## Source correspondence

- `manuscript.tex`, Section 2 (`\label{sec:methods}`), Algorithm
  `\label{algo:roar-bk}` (lines 193–211) and Theorem `\label{thm:convergence_boost}`
  (`\label{eq:errbound4}`, `\label{eq:errbound5}`, lines 304–332):
  `tendsto_regBlockStep_nhdsWithin_zero`, `norm_blockKaczmarzProjStep_sub_sq`,
  `norm_blockKaczmarzProjStep_sub_sq_sandwich`, `norm_regBlockStep_sub_sq_sandwich`,
  `isLeast_projStep_errBounds_of_isTopResidualBlock`,
  `isLeast_regStep_errBounds_of_isTopResidualBlock`,
  `norm_greedyResidualStep_sub_minNormSol_sq_le`,
  `norm_greedyResidualStep_sub_minNormSol_sq_le_global`,
  `norm_rorBkOuterStep_sub_minNormSol_lt`.
-/

@[expose] public section

namespace Papers.arxiv_2510_02156

open Filter
open scoped Matrix InnerProductSpace Topology Matrix.Norms.L2Operator

section ZeroDampingLimit

variable {r n : Type*} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]

/-- **Zero-damping limit**: as `lam → 0⁺`, `regBlockStep B b_B lam x` converges to the unregularized
block Kaczmarz projection `blockKaczmarzProjStep B b_B x = x + B⁺ (b_B - B x)`. -/
theorem tendsto_regBlockStep_nhdsWithin_zero (B : Matrix r n ℝ) (b_B : EuclideanSpace ℝ r)
    (x : EuclideanSpace ℝ n) :
    Tendsto (fun lam : ℝ ↦ regBlockStep B b_B lam x) (𝓝[>] 0)
      (𝓝 (blockKaczmarzProjStep B b_B x)) := by
  have hlim := Matrix.tendsto_tikhonovMatrix_toEuclideanLin_nhdsWithin_zero B
    (b_B - B.toEuclideanLin x)
  have heq : ∀ lam ∈ Set.Ioi (0 : ℝ),
      regBlockStep B b_B lam x =
        x + (B.tikhonovMatrix lam).toEuclideanLin (b_B - B.toEuclideanLin x) := by
    intro lam hlam
    rw [regBlockStep_def, ← transpose_mul_inv_eq_tikhonovMatrix B (Set.mem_Ioi.mp hlam)]
  have hconst : Tendsto (fun _ : ℝ ↦ x) (𝓝[>] 0) (𝓝 x) := tendsto_const_nhds
  rw [blockKaczmarzProjStep_def]
  exact (hconst.add hlim).congr' (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall
    fun lam hlam ↦ (heq lam hlam).symm)

end ZeroDampingLimit

section SpectralErrorSandwiches

section PinvProjHelpers

variable {n r : Type*} [Fintype r] [Fintype n] [DecidableEq n]

private lemma toEuclideanLin_pinv_mul_eq_proj_range [DecidableEq r] (B : Matrix r n ℝ) :
    (B.pinv * B).toEuclideanLin =
      ((LinearMap.range Bᵀ.toEuclideanLin).starProjection :
        EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.toEuclideanLin_pinv_mul_eq_starProjection B

private lemma toEuclideanLin_one_sub_pinv_mul_eq_proj_ker (B : Matrix r n ℝ) :
    ((1 : Matrix n n ℝ) - B.pinv * B).toEuclideanLin =
      ((LinearMap.ker B.toEuclideanLin).starProjection :
        EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) := by
  classical
  let S := LinearMap.range Bᵀ.toEuclideanLin
  have hker : LinearMap.ker B.toEuclideanLin = Sᗮ := by
    dsimp [S]; rw [range_transpose_eq_ker_orthogonal, Submodule.orthogonal_orthogonal]
  ext x
  have h1 :
      ((1 : Matrix n n ℝ) - B.pinv * B).toEuclideanLin x = x - (B.pinv * B).toEuclideanLin x := by
    rw [map_sub, LinearMap.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply, ← Matrix.toEuclideanLin]
  rw [h1, toEuclideanLin_pinv_mul_eq_proj_range B]
  have hadd := Submodule.starProjection_add_starProjection_orthogonal (K := S) x
  have hsub : x - S.starProjection x = Sᗮ.starProjection x := (eq_sub_of_add_eq' hadd).symm
  change (x - S.starProjection x).ofLp _ =
    ((LinearMap.ker B.toEuclideanLin).starProjection x).ofLp _
  rw [hsub]
  simp only [hker]

end PinvProjHelpers

variable {m n r τ : Type*} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]

/-- **Exact squared-error drop for unregularized block projection**: when
`B.toEuclideanLin x_star = b_B`,
`‖blockKaczmarzProjStep B b_B x - x_star‖ ^ 2 =
  ‖x - x_star‖ ^ 2 - ‖B.pinv.toEuclideanLin (B.toEuclideanLin x - b_B)‖ ^ 2`. -/
theorem norm_blockKaczmarzProjStep_sub_sq {B : Matrix r n ℝ} {b_B : EuclideanSpace ℝ r}
    (x : EuclideanSpace ℝ n) {x_star : EuclideanSpace ℝ n}
    (hx_star : B.toEuclideanLin x_star = b_B) :
    ‖blockKaczmarzProjStep B b_B x - x_star‖ ^ 2 =
      ‖x - x_star‖ ^ 2 - ‖B.pinv.toEuclideanLin (B.toEuclideanLin x - b_B)‖ ^ 2 := by
  let e := x - x_star
  let S := LinearMap.range Bᵀ.toEuclideanLin
  let P_B := S.starProjection
  let Q_B := (LinearMap.ker B.toEuclideanLin).starProjection
  have hres : B.toEuclideanLin x - b_B = B.toEuclideanLin e := by
    rw [← hx_star, map_sub]
  have herr : blockKaczmarzProjStep B b_B x - x_star = Q_B e := by
    rw [blockKaczmarzProjStep_def]
    have hsub : b_B - B.toEuclideanLin x = -B.toEuclideanLin e := by
      rw [← hres, neg_sub]
    have hlin : x + B.pinv.toEuclideanLin (-B.toEuclideanLin e) - x_star =
        ((1 : Matrix n n ℝ) - B.pinv * B).toEuclideanLin e := by
      apply WithLp.ofLp_injective 2
      change x.ofLp + B.pinv *ᵥ (-(B *ᵥ e.ofLp)) - x_star.ofLp = (1 - B.pinv * B) *ᵥ e.ofLp
      rw [Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
      change x.ofLp - (B.pinv * B) *ᵥ e.ofLp - x_star.ofLp = e.ofLp - (B.pinv * B) *ᵥ e.ofLp
      have he_ofLp : e.ofLp = x.ofLp - x_star.ofLp := rfl
      rw [he_ofLp]; abel
    rw [hsub, hlin, toEuclideanLin_one_sub_pinv_mul_eq_proj_ker B]
    rfl
  have hP_eq : P_B e = B.pinv.toEuclideanLin (B.toEuclideanLin x - b_B) := by
    rw [hres]
    have hpm : S.starProjection e = (B.pinv * B).toEuclideanLin e :=
      congrFun (congrArg DFunLike.coe (toEuclideanLin_pinv_mul_eq_proj_range B).symm) e
    change S.starProjection e = _
    rw [hpm]
    apply WithLp.ofLp_injective 2
    change (B.pinv * B) *ᵥ e.ofLp = B.pinv *ᵥ (B *ᵥ e.ofLp)
    exact (Matrix.mulVec_mulVec e.ofLp B.pinv B).symm
  have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection e S
  have hker : Sᗮ = LinearMap.ker B.toEuclideanLin := by
    dsimp [S]; rw [range_transpose_eq_ker_orthogonal, Submodule.orthogonal_orthogonal]
  have hnormQ : ‖Sᗮ.starProjection e‖ = ‖Q_B e‖ := by
    simp only [Q_B, hker]
  rw [herr, ← hP_eq, ← hnormQ]
  linarith

private lemma norm_pinv_apply_sandwich (B : Matrix r n ℝ) (v : EuclideanSpace ℝ r)
    (hv : v ∈ LinearMap.range B.toEuclideanLin) :
    (maxPosEigenvalue (Bᵀ * B))⁻¹ * ‖v‖ ^ 2 ≤ ‖B.pinv.toEuclideanLin v‖ ^ 2 ∧
      ‖B.pinv.toEuclideanLin v‖ ^ 2 ≤ (minPosEigenvalue (Bᵀ * B))⁻¹ * ‖v‖ ^ 2 := by
  rcases eq_or_ne B 0 with rfl | hB
  · have hv0 : v = 0 := by simpa using hv
    simp [hv0]
  · have hmin_pos : 0 < minPosEigenvalue (Bᵀ * B) :=
      minPosEigenvalue_transpose_mul_self_pos_iff.mpr hB
    have hmax_pos : 0 < maxPosEigenvalue (Bᵀ * B) :=
      maxPosEigenvalue_transpose_mul_self_pos_iff.mpr hB
    let u : EuclideanSpace ℝ n := B.pinv.toEuclideanLin v
    have hu_mem : u ∈ (LinearMap.ker B.toEuclideanLin)ᗮ := by
      rw [← range_transpose_eq_ker_orthogonal]
      have hpinv : B.pinv = Bᵀ * (B.pinvᵀ * B.pinv) := by
        calc B.pinv = (B.pinv * B) * B.pinv := (Matrix.pinv_mul_self_mul_pinv B).symm
          _ = (B.pinv * B)ᴴ * B.pinv := by rw [(Matrix.isHermitian_pinv_mul B).eq]
          _ = Bᴴ * B.pinvᴴ * B.pinv := by rw [Matrix.conjTranspose_mul]
          _ = Bᵀ * (B.pinvᵀ * B.pinv) := by
              simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
      refine ⟨(B.pinvᵀ * B.pinv).toEuclideanLin v, WithLp.ofLp_injective 2 ?_⟩
      change Bᵀ *ᵥ ((B.pinvᵀ * B.pinv) *ᵥ v.ofLp) = B.pinv *ᵥ v.ofLp
      rw [Matrix.mulVec_mulVec, ← hpinv]
    have hBu : B.toEuclideanLin u = v := by
      obtain ⟨z, rfl⟩ := hv
      apply WithLp.ofLp_injective 2
      change B *ᵥ (B.pinv *ᵥ (B *ᵥ z.ofLp)) = B *ᵥ z.ofLp
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (M := B * B.pinv) (N := B),
        Matrix.mul_pinv_mul_self]
    have hlow : minPosEigenvalue (Bᵀ * B) * ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have hu_orth : u ∈ (LinearMap.ker (Bᵀ * B).toEuclideanLin)ᗮ := by
        rwa [ker_transpose_mul_self_toEuclideanLin]
      have hcoerc := minPosEigenvalue_mul_norm_sq_le_inner_of_mem_orthogonal_ker
        (posSemidef_transpose_mul_self_real B) hu_orth
      have hq : ⟪u, (Bᵀ * B).toEuclideanLin u⟫_ℝ = ‖v‖ ^ 2 := by
        have hmul : (Bᵀ * B).toEuclideanLin u = Bᵀ.toEuclideanLin (B.toEuclideanLin u) := by
          apply WithLp.ofLp_injective 2
          exact (Matrix.mulVec_mulVec u.ofLp Bᵀ B).symm
        rw [hmul, ← Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, hBu,
          real_inner_self_eq_norm_sq]
      exact hq ▸ hcoerc
    have hupp : ‖v‖ ^ 2 ≤ maxPosEigenvalue (Bᵀ * B) * ‖u‖ ^ 2 := by
      rw [maxPosEigenvalue_transpose_mul_self B, ← hBu]
      have hop := B.l2_opNorm_mulVec u
      have := pow_le_pow_left₀ (norm_nonneg _) hop 2
      rwa [mul_pow] at this
    refine ⟨?_, ?_⟩
    · calc (maxPosEigenvalue (Bᵀ * B))⁻¹ * ‖v‖ ^ 2
          ≤ (maxPosEigenvalue (Bᵀ * B))⁻¹ * (maxPosEigenvalue (Bᵀ * B) * ‖u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hupp (inv_nonneg.mpr hmax_pos.le)
        _ = ‖u‖ ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hmax_pos.ne', one_mul]
    · calc ‖u‖ ^ 2
          = (minPosEigenvalue (Bᵀ * B))⁻¹ * (minPosEigenvalue (Bᵀ * B) * ‖u‖ ^ 2) := by
            rw [← mul_assoc, inv_mul_cancel₀ hmin_pos.ne', one_mul]
        _ ≤ (minPosEigenvalue (Bᵀ * B))⁻¹ * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hmin_pos.le)

/-- **Unregularized two-sided spectral error sandwich**: when `B.toEuclideanLin x_star = b_B`,
`‖x - x_star‖ ^ 2 - (minPosEigenvalue (Bᵀ * B))⁻¹ * ‖B x - b_B‖ ^ 2 ≤
  ‖blockKaczmarzProjStep B b_B x - x_star‖ ^ 2 ≤
  ‖x - x_star‖ ^ 2 - (maxPosEigenvalue (Bᵀ * B))⁻¹ * ‖B x - b_B‖ ^ 2`. -/
theorem norm_blockKaczmarzProjStep_sub_sq_sandwich {B : Matrix r n ℝ} {b_B : EuclideanSpace ℝ r}
    (x : EuclideanSpace ℝ n) {x_star : EuclideanSpace ℝ n}
    (hx_star : B.toEuclideanLin x_star = b_B) :
    ‖x - x_star‖ ^ 2 - (minPosEigenvalue (Bᵀ * B))⁻¹ * ‖B.toEuclideanLin x - b_B‖ ^ 2 ≤
        ‖blockKaczmarzProjStep B b_B x - x_star‖ ^ 2 ∧
      ‖blockKaczmarzProjStep B b_B x - x_star‖ ^ 2 ≤
        ‖x - x_star‖ ^ 2 -
          (maxPosEigenvalue (Bᵀ * B))⁻¹ * ‖B.toEuclideanLin x - b_B‖ ^ 2 := by
  have hmem : B.toEuclideanLin x - b_B ∈ LinearMap.range B.toEuclideanLin :=
    ⟨x - x_star, by rw [map_sub, hx_star]⟩
  have hs := norm_pinv_apply_sandwich B (B.toEuclideanLin x - b_B) hmem
  have hsq := norm_blockKaczmarzProjStep_sub_sq x hx_star
  exact ⟨by linarith, by linarith⟩

/-- **Finite-damping two-sided spectral error sandwich**: when `B.toEuclideanLin x_star = b_B` and
`0 < lam`,
`‖x - x_star‖ ^ 2 -
    ((2 * lam + minPosEigenvalue (Bᵀ * B)) / (minPosEigenvalue (Bᵀ * B) + lam) ^ 2) *
      ‖B x - b_B‖ ^ 2 ≤
  ‖regBlockStep B b_B lam x - x_star‖ ^ 2 ≤
  ‖x - x_star‖ ^ 2 -
    ((2 * lam + maxPosEigenvalue (Bᵀ * B)) / (maxPosEigenvalue (Bᵀ * B) + lam) ^ 2) *
      ‖B x - b_B‖ ^ 2`. -/
theorem norm_regBlockStep_sub_sq_sandwich {B : Matrix r n ℝ} {b_B : EuclideanSpace ℝ r}
    {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ n) {x_star : EuclideanSpace ℝ n}
    (hx_star : B.toEuclideanLin x_star = b_B) :
    let μ_min := minPosEigenvalue (Bᵀ * B)
    let μ_max := maxPosEigenvalue (Bᵀ * B)
    ‖x - x_star‖ ^ 2 - ((2 * lam + μ_min) / (μ_min + lam) ^ 2) * ‖B.toEuclideanLin x - b_B‖ ^ 2 ≤
        ‖regBlockStep B b_B lam x - x_star‖ ^ 2 ∧
      ‖regBlockStep B b_B lam x - x_star‖ ^ 2 ≤
        ‖x - x_star‖ ^ 2 -
          ((2 * lam + μ_max) / (μ_max + lam) ^ 2) * ‖B.toEuclideanLin x - b_B‖ ^ 2 := by
  intro μ_min μ_max
  let e := x - x_star
  let H := Bᵀ * B
  have hH := posSemidef_transpose_mul_self_real B
  let w := hH.isHermitian.eigenvectorBasis
  let μ := hH.isHermitian.eigenvalues
  have hres_eq : ‖B.toEuclideanLin x - b_B‖ ^ 2 = ∑ k : n, μ k * ((w.repr e).ofLp k) ^ 2 := by
    have hBe : B.toEuclideanLin x - b_B = B.toEuclideanLin e := by
      rw [← hx_star, map_sub]
    have hL : ∀ j : n, H.toEuclideanLin (w j) = (μ j) • w j :=
      toEuclideanLin_eigenvectorBasis_of_isHermitian hH.isHermitian
    have hq : ⟪e, H.toEuclideanLin e⟫_ℝ = ‖B.toEuclideanLin e‖ ^ 2 := by
      have hmul : H.toEuclideanLin e = Bᵀ.toEuclideanLin (B.toEuclideanLin e) := by
        apply WithLp.ofLp_injective 2
        exact (Matrix.mulVec_mulVec e.ofLp Bᵀ B).symm
      rw [hmul, ← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
        real_inner_self_eq_norm_sq]
    rw [hBe, ← hq, eigenbasis_diag_inner hL e]
  have hnext_eq : ‖regBlockStep B b_B lam x - x_star‖ ^ 2 =
      ∑ k : n, (lam / (μ k + lam)) ^ 2 * ((w.repr e).ofLp k) ^ 2 := by
    rw [regBlockStep_sub_eq_smul_gram_inv hlam x hx_star]
    let L : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n :=
      lam • (H + lam • (1 : Matrix n n ℝ))⁻¹.toEuclideanLin
    have hL : ∀ j : n, L (w j) = (lam / (μ j + lam)) • w j := fun j ↦ by
      change lam • (H + lam • (1 : Matrix n n ℝ))⁻¹.toEuclideanLin (w j) = _
      rw [inv_add_smul_one_toEuclideanLin_eigenvectorBasis hH hlam j, smul_smul, div_eq_mul_inv]
    change ‖L e‖ ^ 2 = _
    exact eigenbasis_diag_norm_sq hL e
  have he_eq : ‖e‖ ^ 2 = ∑ k : n, ((w.repr e).ofLp k) ^ 2 := eigenbasis_norm_sq w e
  have hdiff_eq : ‖e‖ ^ 2 - ‖regBlockStep B b_B lam x - x_star‖ ^ 2 =
      ∑ k : n, ((2 * lam + μ k) / (μ k + lam) ^ 2) * (μ k * ((w.repr e).ofLp k) ^ 2) := by
    rw [he_eq, hnext_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpos : μ k + lam ≠ 0 := (add_pos_of_nonneg_of_pos (hH.eigenvalues_nonneg k) hlam).ne'
    field_simp [hpos]; ring
  rcases eq_or_ne B 0 with rfl | hB
  · have hbx0 : b_B = 0 := by simpa using hx_star.symm
    have he_next : regBlockStep (0 : Matrix r n ℝ) b_B lam x - x_star = e := by
      simp [e]
    rw [he_next, hbx0]; simp [e]
  · have hHne : H ≠ 0 := (transpose_mul_self_ne_zero_iff B).mpr hB
    have hLeast := isLeast_minPosEigenvalue_of_posSemidef hH hHne
    have hGreat := isGreatest_maxPosEigenvalue_of_posSemidef hH hHne
    have hmin_pos : 0 < μ_min := minPosEigenvalue_transpose_mul_self_pos_iff.mpr hB
    have hdrop_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
        (2 * lam + b) / (b + lam) ^ 2 ≤ (2 * lam + a) / (a + lam) ^ 2 := by
      have ha_pos : 0 < a + lam := by linarith
      have hb_pos : 0 < b + lam := by linarith
      rw [div_le_div_iff₀ (sq_pos_of_pos hb_pos) (sq_pos_of_pos ha_pos)]
      have hdiff : (2 * lam + a) * (b + lam) ^ 2 - (2 * lam + b) * (a + lam) ^ 2 =
          (b - a) * (a * b + 2 * lam * (a + b) + 3 * lam ^ 2) := by ring
      have hba : 0 ≤ b - a := sub_nonneg.mpr hab
      have hquad : 0 ≤ a * b + 2 * lam * (a + b) + 3 * lam ^ 2 := by
        have hbn : 0 ≤ b := le_trans ha hab
        nlinarith [mul_nonneg ha hbn, sq_nonneg lam]
      linarith [mul_nonneg hba hquad]
    have hlow : ((2 * lam + μ_max) / (μ_max + lam) ^ 2) * ‖B.toEuclideanLin x - b_B‖ ^ 2 ≤
        ‖e‖ ^ 2 - ‖regBlockStep B b_B lam x - x_star‖ ^ 2 := by
      rw [hdiff_eq, hres_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rcases eq_or_ne (μ k) 0 with hk0 | hkne
      · simp [hk0]
      · have hk_eig : Module.End.HasEigenvalue H.toEuclideanLin (μ k) :=
          (hasEigenvalue_toEuclideanLin_iff_of_isHermitian hH.isHermitian).mpr ⟨k, rfl⟩
        have hk_le : μ k ≤ μ_max := hGreat.2 ⟨hk_eig, hkne⟩
        exact mul_le_mul_of_nonneg_right (hdrop_anti (hH.eigenvalues_nonneg k) hk_le)
          (mul_nonneg (hH.eigenvalues_nonneg k) (sq_nonneg _))
    have hupp : ‖e‖ ^ 2 - ‖regBlockStep B b_B lam x - x_star‖ ^ 2 ≤
        ((2 * lam + μ_min) / (μ_min + lam) ^ 2) * ‖B.toEuclideanLin x - b_B‖ ^ 2 := by
      rw [hdiff_eq, hres_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rcases eq_or_ne (μ k) 0 with hk0 | hkne
      · simp [hk0]
      · have hk_eig : Module.End.HasEigenvalue H.toEuclideanLin (μ k) :=
          (hasEigenvalue_toEuclideanLin_iff_of_isHermitian hH.isHermitian).mpr ⟨k, rfl⟩
        have hmin_le : μ_min ≤ μ k := hLeast.2 ⟨hk_eig, hkne⟩
        exact mul_le_mul_of_nonneg_right (hdrop_anti hmin_pos.le hmin_le)
          (mul_nonneg (hH.eigenvalues_nonneg k) (sq_nonneg _))
    exact ⟨by linarith, by linarith⟩

/-- **Simultaneous `IsLeast` optimization of the unregularized upper and lower error bounds across
all `s`-row blocks**: whenever `IsTopResidualBlock A b x s I`, and `0 ≤ μ_min, μ_max`, the subset
`I` simultaneously minimizes both `‖x - x_star‖ ^ 2 - μ_max⁻¹ * ∑ i ∈ J, (r_i) ^ 2` and
`‖x - x_star‖ ^ 2 - μ_min⁻¹ * ∑ i ∈ J, (r_i) ^ 2` over all `J : {J : Finset m // J.card = s}`. -/
theorem isLeast_projStep_errBounds_of_isTopResidualBlock [Fintype m] [DecidableEq m]
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n} {s : ℕ} {I : Finset m}
    (hI : IsTopResidualBlock A b x s I) {μ_min μ_max : ℝ} (hmin_nn : 0 ≤ μ_min)
    (hmax_nn : 0 ≤ μ_max) (x_star : EuclideanSpace ℝ n) :
    IsLeast
      (Set.range fun J : {J : Finset m // J.card = s} ↦
        ‖x - x_star‖ ^ 2 - μ_max⁻¹ * ‖rowSubvec (A.linearResidual b x)
          (Function.Embedding.subtype (· ∈ J.1))‖ ^ 2)
      (‖x - x_star‖ ^ 2 - μ_max⁻¹ * ‖rowSubvec (A.linearResidual b x)
        (Function.Embedding.subtype (· ∈ I))‖ ^ 2) ∧
    IsLeast
      (Set.range fun J : {J : Finset m // J.card = s} ↦
        ‖x - x_star‖ ^ 2 - μ_min⁻¹ * ‖rowSubvec (A.linearResidual b x)
          (Function.Embedding.subtype (· ∈ J.1))‖ ^ 2)
      (‖x - x_star‖ ^ 2 - μ_min⁻¹ * ‖rowSubvec (A.linearResidual b x)
        (Function.Embedding.subtype (· ∈ I))‖ ^ 2) := by
  have hsq (J : {J : Finset m // J.card = s}) :
      ‖rowSubvec (A.linearResidual b x) (Function.Embedding.subtype (· ∈ J.1))‖ ^ 2 ≤
        ‖rowSubvec (A.linearResidual b x) (Function.Embedding.subtype (· ∈ I))‖ ^ 2 := by
    rw [norm_rowSubvec_linearResidual_subtype_sq, norm_rowSubvec_linearResidual_subtype_sq]
    exact hI.2 J.1 J.2
  have hmax_inv : 0 ≤ μ_max⁻¹ := inv_nonneg.mpr hmax_nn
  have hmin_inv : 0 ≤ μ_min⁻¹ := inv_nonneg.mpr hmin_nn
  refine ⟨⟨⟨⟨I, hI.1⟩, rfl⟩, ?_⟩, ⟨⟨⟨I, hI.1⟩, rfl⟩, ?_⟩⟩ <;>
    · rintro _ ⟨J, rfl⟩; nlinarith [hsq J]

/-- **Simultaneous `IsLeast` optimization of the damped upper and lower error bounds across all
`s`-row blocks**: whenever `IsTopResidualBlock A b x s I`, `0 < lam`, and `0 ≤ μ_min, μ_max`,
block `I` simultaneously minimizes both damped spectral bounds over all
`J : {J : Finset m // J.card = s}`. -/
theorem isLeast_regStep_errBounds_of_isTopResidualBlock [Fintype m] [DecidableEq m]
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n} {s : ℕ} {I : Finset m}
    (hI : IsTopResidualBlock A b x s I) {lam : ℝ} (hlam : 0 < lam) {μ_min μ_max : ℝ}
    (hmin_nn : 0 ≤ μ_min) (hmax_nn : 0 ≤ μ_max) (x_star : EuclideanSpace ℝ n) :
    IsLeast
      (Set.range fun J : {J : Finset m // J.card = s} ↦
        ‖x - x_star‖ ^ 2 - ((2 * lam + μ_max) / (μ_max + lam) ^ 2) *
          ‖rowSubvec (A.linearResidual b x) (Function.Embedding.subtype (· ∈ J.1))‖ ^ 2)
      (‖x - x_star‖ ^ 2 - ((2 * lam + μ_max) / (μ_max + lam) ^ 2) *
        ‖rowSubvec (A.linearResidual b x) (Function.Embedding.subtype (· ∈ I))‖ ^ 2) ∧
    IsLeast
      (Set.range fun J : {J : Finset m // J.card = s} ↦
        ‖x - x_star‖ ^ 2 - ((2 * lam + μ_min) / (μ_min + lam) ^ 2) *
          ‖rowSubvec (A.linearResidual b x) (Function.Embedding.subtype (· ∈ J.1))‖ ^ 2)
      (‖x - x_star‖ ^ 2 - ((2 * lam + μ_min) / (μ_min + lam) ^ 2) *
        ‖rowSubvec (A.linearResidual b x) (Function.Embedding.subtype (· ∈ I))‖ ^ 2) := by
  have hmax_c : 0 ≤ (2 * lam + μ_max) / (μ_max + lam) ^ 2 :=
    div_nonneg (by linarith) (sq_nonneg _)
  have hmin_c : 0 ≤ (2 * lam + μ_min) / (μ_min + lam) ^ 2 :=
    div_nonneg (by linarith) (sq_nonneg _)
  have hsq (J : {J : Finset m // J.card = s}) :
      ‖rowSubvec (A.linearResidual b x) (Function.Embedding.subtype (· ∈ J.1))‖ ^ 2 ≤
        ‖rowSubvec (A.linearResidual b x) (Function.Embedding.subtype (· ∈ I))‖ ^ 2 := by
    rw [norm_rowSubvec_linearResidual_subtype_sq, norm_rowSubvec_linearResidual_subtype_sq]
    exact hI.2 J.1 J.2
  refine ⟨⟨⟨⟨I, hI.1⟩, rfl⟩, ?_⟩, ⟨⟨⟨I, hI.1⟩, rfl⟩, ?_⟩⟩ <;>
    · rintro _ ⟨J, rfl⟩; nlinarith [hsq J]

/-- **Quantitative squared-error reduction of `greedyResidualStep`**: on a consistent system
`b ∈ LinearMap.range A.toEuclideanLin` with `0 < lam`,
`‖greedyResidualStep A b lam s x - minNormSol A b‖ ^ 2 ≤
  ‖x - minNormSol A b‖ ^ 2 - ((2 * lam + μ_max) / (μ_max + lam) ^ 2) * ‖B x - b_B‖ ^ 2`
where `B = A.rowSubmatrix (topResidualEmbed A b x s)` and `μ_max = maxPosEigenvalue (Bᵀ * B)`. -/
theorem norm_greedyResidualStep_sub_minNormSol_sq_le [Fintype m] [DecidableEq m]
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} (hb : b ∈ LinearMap.range A.toEuclideanLin)
    (lam : ℝ) (hlam : 0 < lam) (s : ℕ) (x : EuclideanSpace ℝ n) :
    let B := A.rowSubmatrix (topResidualEmbed A b x s)
    let μ_max := maxPosEigenvalue (Bᵀ * B)
    ‖greedyResidualStep A b lam s x - minNormSol A b‖ ^ 2 ≤
      ‖x - minNormSol A b‖ ^ 2 -
        ((2 * lam + μ_max) / (μ_max + lam) ^ 2) *
          ‖B.toEuclideanLin x - rowSubvec b (topResidualEmbed A b x s)‖ ^ 2 := by
  have hx_star : (A.rowSubmatrix (topResidualEmbed A b x s)).toEuclideanLin (minNormSol A b) =
      rowSubvec b (topResidualEmbed A b x s) := by
    rw [toEuclideanLin_rowSubmatrix, toEuclideanLin_minNormSol_of_consistent hb]
  rw [greedyResidualStep_def]
  exact (norm_regBlockStep_sub_sq_sandwich hlam x hx_star).2

/-- **Global residual lower-bound reduction of `greedyResidualStep`**: when `b ∈ range A`,
`0 < lam`, `s ≤ Fintype.card m`, and `m` is nonempty,
`‖greedyResidualStep A b lam s x - minNormSol A b‖ ^ 2 ≤
  ‖x - minNormSol A b‖ ^ 2 -
    ((2 * lam + ‖A‖ ^ 2) / (‖A‖ ^ 2 + lam) ^ 2) *
      ((s : ℝ) / (Fintype.card m : ℝ)) * ‖A.linearResidual b x‖ ^ 2`. -/
theorem norm_greedyResidualStep_sub_minNormSol_sq_le_global [Fintype m] [DecidableEq m]
    [Nonempty m] {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    (hb : b ∈ LinearMap.range A.toEuclideanLin) {lam : ℝ} (hlam : 0 < lam) {s : ℕ}
    (hs : s ≤ Fintype.card m) (x : EuclideanSpace ℝ n) :
    ‖greedyResidualStep A b lam s x - minNormSol A b‖ ^ 2 ≤
      ‖x - minNormSol A b‖ ^ 2 -
        ((2 * lam + ‖A‖ ^ 2) / (‖A‖ ^ 2 + lam) ^ 2) *
          ((s : ℝ) / (Fintype.card m : ℝ)) * ‖A.linearResidual b x‖ ^ 2 := by
  let ι := topResidualEmbed A b x s
  let B := A.rowSubmatrix ι
  have hbase := norm_greedyResidualStep_sub_minNormSol_sq_le hb lam hlam s x
  dsimp only at hbase
  have hnorm_B : ‖B‖ ≤ ‖A‖ := by
    have hmul : B = rowSelectMatrix m ι * A := (rowSelectMatrix_mul_eq_rowSubmatrix A ι).symm
    have hsel_norm : ‖rowSelectMatrix m ι‖ ≤ 1 := by
      have hsel_sq : ‖rowSelectMatrix m ι‖ ^ 2 ≤ 1 := by
        rw [← maxPosEigenvalue_transpose_mul_self (rowSelectMatrix m ι)]
        rcases eq_or_ne (rowSelectMatrix m ι) 0 with h0 | hne
        · simp [h0]
        · have hGreat := isGreatest_maxPosEigenvalue_of_posSemidef
            (posSemidef_transpose_mul_self_real (rowSelectMatrix m ι))
            ((transpose_mul_self_ne_zero_iff _).mpr hne)
          obtain ⟨v, hv_mem, hv_ne⟩ := hGreat.1.1.exists_hasEigenvector
          rw [Module.End.mem_eigenspace_iff] at hv_mem
          have hq : ⟪v, ((rowSelectMatrix m ι)ᵀ * rowSelectMatrix m ι).toEuclideanLin v⟫_ℝ =
              maxPosEigenvalue ((rowSelectMatrix m ι)ᵀ * rowSelectMatrix m ι) * ‖v‖ ^ 2 := by
            rw [hv_mem, real_inner_smul_right, real_inner_self_eq_norm_sq]
          have hle_v : ⟪v, ((rowSelectMatrix m ι)ᵀ * rowSelectMatrix m ι).toEuclideanLin v⟫_ℝ ≤
              ‖v‖ ^ 2 := by
            rw [transpose_mul_rowSelectMatrix]
            have hmul_proj : (Matrix.rowBlockProj m (Finset.univ.map ι)).toEuclideanLin v =
                WithLp.toLp 2 (fun i ↦
                  if i ∈ Finset.univ.map ι then v.ofLp i else 0) := by
              apply WithLp.ofLp_injective 2
              ext i
              change (Matrix.rowBlockProj m (Finset.univ.map ι) *ᵥ v.ofLp) i = _
              rw [Matrix.rowBlockProj_def, Matrix.mulVec_diagonal]
              simp
            rw [hmul_proj, PiLp.inner_apply, EuclideanSpace.norm_sq_eq]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            change (if i ∈ Finset.univ.map ι then v.ofLp i else 0) * v.ofLp i ≤ ‖v.ofLp i‖ ^ 2
            split_ifs
            · rw [← sq, Real.norm_eq_abs, sq_abs]
            · rw [zero_mul]; exact sq_nonneg _
          have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
          nlinarith
      exact (sq_le_one_iff₀ (norm_nonneg _)).mp hsel_sq
    calc ‖B‖ = ‖rowSelectMatrix m ι * A‖ := by rw [hmul]
      _ ≤ ‖rowSelectMatrix m ι‖ * ‖A‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ‖A‖ := mul_le_mul_of_nonneg_right hsel_norm (norm_nonneg _)
      _ = ‖A‖ := one_mul _
  have hμ_le : maxPosEigenvalue (Bᵀ * B) ≤ ‖A‖ ^ 2 := by
    rw [maxPosEigenvalue_transpose_mul_self]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_B 2
  have hdrop_anti :
      (2 * lam + ‖A‖ ^ 2) / (‖A‖ ^ 2 + lam) ^ 2 ≤
        (2 * lam + maxPosEigenvalue (Bᵀ * B)) / (maxPosEigenvalue (Bᵀ * B) + lam) ^ 2 := by
    have ha : 0 ≤ maxPosEigenvalue (Bᵀ * B) :=
      maxPosEigenvalue_nonneg_of_posSemidef (posSemidef_transpose_mul_self_real B)
    have ha_pos : 0 < maxPosEigenvalue (Bᵀ * B) + lam := by linarith
    have hb_pos : 0 < ‖A‖ ^ 2 + lam := by positivity
    rw [div_le_div_iff₀ (sq_pos_of_pos hb_pos) (sq_pos_of_pos ha_pos)]
    have hdiff :
        (2 * lam + maxPosEigenvalue (Bᵀ * B)) * (‖A‖ ^ 2 + lam) ^ 2 -
          (2 * lam + ‖A‖ ^ 2) * (maxPosEigenvalue (Bᵀ * B) + lam) ^ 2 =
          (‖A‖ ^ 2 - maxPosEigenvalue (Bᵀ * B)) *
            (maxPosEigenvalue (Bᵀ * B) * ‖A‖ ^ 2 +
              2 * lam * (maxPosEigenvalue (Bᵀ * B) + ‖A‖ ^ 2) + 3 * lam ^ 2) := by ring
    have h1 : 0 ≤ ‖A‖ ^ 2 - maxPosEigenvalue (Bᵀ * B) := sub_nonneg.mpr hμ_le
    have h2 : 0 ≤ maxPosEigenvalue (Bᵀ * B) * ‖A‖ ^ 2 +
        2 * lam * (maxPosEigenvalue (Bᵀ * B) + ‖A‖ ^ 2) + 3 * lam ^ 2 := by positivity
    linarith [mul_nonneg h1 h2]
  have hres_eq :
      ‖B.toEuclideanLin x - rowSubvec b ι‖ ^ 2 =
        ∑ i ∈ topResidualBlock A b x s, ((A.linearResidual b x).ofLp i) ^ 2 := by
    have hsub : B.toEuclideanLin x - rowSubvec b ι =
        -rowSubvec (A.linearResidual b x) (Function.Embedding.subtype
          (· ∈ topResidualBlock A b x s)) := by
      apply WithLp.ofLp_injective 2
      ext j
      simp [B, ι, topResidualEmbed_apply, toEuclideanLin_rowSubmatrix, rowSubvec_apply,
        Matrix.linearResidual_apply]
    rw [hsub, norm_neg, norm_rowSubvec_linearResidual_subtype_sq]
  have havg := card_mul_norm_linearResidual_sq_le_of_isTopResidualBlock
    (topResidualBlock_spec A b x hs)
  have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hres_ge : ((s : ℝ) / (Fintype.card m : ℝ)) * ‖A.linearResidual b x‖ ^ 2 ≤
      ‖B.toEuclideanLin x - rowSubvec b ι‖ ^ 2 := by
    rw [hres_eq, div_mul_eq_mul_div, div_le_iff₀ hm_pos]
    linarith
  have hmul_le :
      ((2 * lam + ‖A‖ ^ 2) / (‖A‖ ^ 2 + lam) ^ 2) *
          (((s : ℝ) / (Fintype.card m : ℝ)) * ‖A.linearResidual b x‖ ^ 2) ≤
        ((2 * lam + maxPosEigenvalue (Bᵀ * B)) / (maxPosEigenvalue (Bᵀ * B) + lam) ^ 2) *
          ‖B.toEuclideanLin x - rowSubvec b ι‖ ^ 2 :=
    mul_le_mul hdrop_anti hres_ge (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hm_pos.le)
      (sq_nonneg _)) (div_nonneg (by
        have ha := maxPosEigenvalue_nonneg_of_posSemidef (posSemidef_transpose_mul_self_real B)
        linarith) (sq_nonneg _))
  linarith

/-- **Strict contraction of the outer ROR-BK step `rorBkOuterStep`**: whenever
`b ∈ LinearMap.range A.toEuclideanLin`, `0 < lam`, `0 < Fintype.card τ`,
`Fintype.card τ ≤ Fintype.card m`, and the intermediate inner iterate
`y = regBlockInnerLoop A b ι lam τs x` is not yet a solution (`A y ≠ b`), the greedy outer
residual update strictly decreases distance to `minNormSol A b`. -/
theorem norm_rorBkOuterStep_sub_minNormSol_lt [Fintype m] [DecidableEq m] [Fintype τ]
    [Nonempty m] {r_fam : τ → Type*} [∀ t, Fintype (r_fam t)] [∀ t, DecidableEq (r_fam t)]
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} (hb : b ∈ LinearMap.range A.toEuclideanLin)
    (ι : ∀ t, r_fam t ↪ m) {lam : ℝ} (hlam : 0 < lam) (hτ_pos : 0 < Fintype.card τ)
    (hτ_le : Fintype.card τ ≤ Fintype.card m) {l : ℕ} (τs : Fin l → τ)
    (x : EuclideanSpace ℝ n) (hne : A.toEuclideanLin (regBlockInnerLoop A b ι lam τs x) ≠ b) :
    ‖rorBkOuterStep A b ι lam τs x - minNormSol A b‖ < ‖x - minNormSol A b‖ := by
  let y := regBlockInnerLoop A b ι lam τs x
  let s := Fintype.card m / Fintype.card τ
  have hs_pos : 0 < s := Nat.div_pos hτ_le hτ_pos
  have hs_le : s ≤ Fintype.card m := Nat.div_le_self _ _
  have hy_nonexp : ∀ {k : ℕ} (σs : Fin k → τ),
      ‖regBlockInnerLoop A b ι lam σs x - minNormSol A b‖ ≤ ‖x - minNormSol A b‖ := by
    intro k σs
    induction k with
    | zero => rw [regBlockInnerLoop_zero]
    | succ k ih =>
        rw [regBlockInnerLoop_succ]
        let prev := regBlockInnerLoop A b ι lam (fun j ↦ σs j.castSucc) x
        let B_k := A.rowSubmatrix (ι (σs (Fin.last k)))
        have hx_star : B_k.toEuclideanLin (minNormSol A b) =
            rowSubvec b (ι (σs (Fin.last k))) := by
          rw [toEuclideanLin_rowSubmatrix, toEuclideanLin_minNormSol_of_consistent hb]
        have hstep := (norm_regBlockStep_sub_sq_sandwich hlam prev hx_star).2
        have hmax_nn : 0 ≤ maxPosEigenvalue (B_kᵀ * B_k) :=
          maxPosEigenvalue_nonneg_of_posSemidef (posSemidef_transpose_mul_self_real B_k)
        have hc_nn :
            0 ≤ (2 * lam + maxPosEigenvalue (B_kᵀ * B_k)) /
              (maxPosEigenvalue (B_kᵀ * B_k) + lam) ^ 2 := by positivity
        have hdrop_nn :
            0 ≤ ((2 * lam + maxPosEigenvalue (B_kᵀ * B_k)) /
              (maxPosEigenvalue (B_kᵀ * B_k) + lam) ^ 2) *
                ‖B_k.toEuclideanLin prev - rowSubvec b (ι (σs (Fin.last k)))‖ ^ 2 :=
          mul_nonneg hc_nn (sq_nonneg _)
        have hle_sq :
            ‖regBlockStep B_k (rowSubvec b (ι (σs (Fin.last k)))) lam prev - minNormSol A b‖ ^ 2 ≤
              ‖prev - minNormSol A b‖ ^ 2 :=
          le_trans hstep (sub_le_self _ hdrop_nn)
        exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle_sq).trans
          (ih (fun j ↦ σs j.castSucc))
  have hres_ne : A.linearResidual b y ≠ 0 := by
    intro h0
    apply hne
    rw [A.linearResidual_def, sub_eq_zero] at h0
    exact h0.symm
  have hglobal := norm_greedyResidualStep_sub_minNormSol_sq_le_global hb hlam hs_le y
  have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hc_pos : 0 < (2 * lam + ‖A‖ ^ 2) / (‖A‖ ^ 2 + lam) ^ 2 := by positivity
  have hs_real_pos : (0 : ℝ) < (s : ℝ) / (Fintype.card m : ℝ) :=
    div_pos (Nat.cast_pos.mpr hs_pos) hm_pos
  have hr_pos : 0 < ‖A.linearResidual b y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hres_ne)
  have hdrop_pos : 0 < ((2 * lam + ‖A‖ ^ 2) / (‖A‖ ^ 2 + lam) ^ 2) *
      ((s : ℝ) / (Fintype.card m : ℝ)) * ‖A.linearResidual b y‖ ^ 2 :=
    mul_pos (mul_pos hc_pos hs_real_pos) hr_pos
  have hlt_sq :
      ‖rorBkOuterStep A b ι lam τs x - minNormSol A b‖ ^ 2 < ‖y - minNormSol A b‖ ^ 2 := by
    rw [rorBkOuterStep_def]
    exact lt_of_le_of_lt hglobal (sub_lt_self _ hdrop_pos)
  have hy_sq : ‖y - minNormSol A b‖ ^ 2 ≤ ‖x - minNormSol A b‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hy_nonexp τs) 2
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (lt_of_lt_of_le hlt_sq hy_sq)

end SpectralErrorSandwiches

end Papers.arxiv_2510_02156

end
