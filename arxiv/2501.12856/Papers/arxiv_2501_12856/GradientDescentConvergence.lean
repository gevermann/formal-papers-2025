module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Syafiie, Aries Subiantoro, Vivi
   Andasari, Fernando Tadeo, "Systems of ODEs Parameters Estimation by Using Stochastic
   Newton-Raphson and Gradient Descent Methods", arXiv:2501.12856,
   https://arxiv.org/abs/2501.12856. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12856.Defs
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Linear Convergence of Adaptive-Step Gradient Descent

Formalization of Section 2.2 (*Gradient Descent Method* and *Convergence analysis*, Theorem 2) of
`arXiv:2501.12856` (*Systems of ODEs Parameters Estimation by Using Stochastic Newton-Raphson and
Gradient Descent Methods* by S. Syafiie, A. Subiantoro, V. Andasari, and F. Tadeo):

1. **Adaptive step-size algebraic and descent identities**: inner-product identity
   `⟪δ, G⟫ = ‖Jᵀ G‖²`, non-negativity `η ≥ 0` of `η = ⟪δ, G⟫ / ‖δ‖²`, exact quadratic linearized
   residual reduction `‖G - η δ‖² = ‖G‖² - ⟪δ, G⟫² / ‖δ‖² ≤ ‖G‖²`, monotonicity of the
   least-squares objective `(1 / 2) ‖G‖²`, and stationarity when `δ = 0`.
2. **Active rank-`b` singular-value Rayleigh bounds**: spectral expansion of `gdDirection` and
   `gdCurvature` along an orthonormal rank-`b` singular system `(u_k, v_k, σ_k)`, Rayleigh bounds
   `σ_min² ∑ ⟪u_k, G⟫² ≤ ⟪δ, G⟫` and `‖δ‖² ≤ σ_max⁴ ∑ ⟪u_k, G⟫²`, step-displacement bound
   `‖gdStep J G a - a‖ ≤ (σ_max³ / σ_min⁴) ‖G‖`, active-subspace linearized contraction factor
   `1 - σ_min⁴ / σ_max⁴`, and nonlinear one-step residual contraction via first-order Taylor
   expansion.
3. **Theorem 2 (`theorem2_gd_linear_convergence` and `theorem2_gd_full_rank_linear_convergence`)**:
   linear convergence `O(ρ^i)` of the residual norm `‖G(a_i)‖` and active-subspace parameter error
   `‖P(a_i - a*)‖` for rank-`b` Jacobians, specializing to full-space parameter convergence
   `a_i → a*` when `b = m` (`P = id`).
4. **Rank-deficient (`b < m`) counterexample (`errata_theorem2_rank_deficient_counterexample`)**:
   explicit smooth rank-`1` system on `ℝ²` (`b = 1 < m = 2`) where adaptive-step gradient descent
   remains stationary at `a₀ = (0, 1)` and does not converge to `a* = (0, 0)` outside the active
   subspace.

## Main declarations

* `Papers.arxiv_2501_12856.inner_gdCurvature_self_eq_norm_sq`,
  `Papers.arxiv_2501_12856.gdAdaptiveStepSize_nonneg`,
  `Papers.arxiv_2501_12856.norm_sub_gdAdaptiveStepSize_smul_gdCurvature_sq`,
  `Papers.arxiv_2501_12856.gdStep_eq_self_of_gdCurvature_eq_zero`: algebraic and descent
  identities for the adaptive gradient descent step size.
* `Papers.arxiv_2501_12856.rayleigh_inner_gdCurvature_ge`,
  `Papers.arxiv_2501_12856.rayleigh_norm_gdCurvature_sq_le`,
  `Papers.arxiv_2501_12856.linearized_gd_active_contraction`,
  `Papers.arxiv_2501_12856.one_step_residual_contraction_of_taylor`: rank-`b` singular-value
  Rayleigh bounds and linearized/nonlinear one-step residual contraction.
* `Papers.arxiv_2501_12856.theorem2_gd_linear_convergence`,
  `Papers.arxiv_2501_12856.theorem2_gd_full_rank_linear_convergence`: Theorem 2 linear
  convergence in the active subspace (general rank `b`) and in the full parameter space (`b = m`).
* `Papers.arxiv_2501_12856.errata_theorem2_rank_deficient_counterexample`: counterexample to
  full-space convergence when `b < m`.

## Source correspondence

`MyArXivFirstArticle.tex` (`arXiv:2501.12856v1`):
* Section 2.2 (Eqs. (28), (30)–(32), labels `GD01`, `GD02`, `l_rate`):
  `inner_gdCurvature_self_eq_norm_sq`, `gdAdaptiveStepSize_nonneg`,
  `norm_sub_gdAdaptiveStepSize_smul_gdCurvature_sq`,
  `norm_sub_gdAdaptiveStepSize_smul_gdCurvature_sq_le`, `gdStep_eq_self_of_gdCurvature_eq_zero`.
* Section 2.2 (*Convergence analysis*, Theorem 2, Eqs. (34)–(41), `.tex` lines 343–381):
  `rayleigh_inner_gdCurvature_ge`, `rayleigh_norm_gdCurvature_sq_le`,
  `linearized_gd_active_contraction`, `one_step_residual_contraction_of_taylor`,
  `theorem2_gd_linear_convergence`, `theorem2_gd_full_rank_linear_convergence`.
* Section 2.2 (Theorem 2 rank-`b` scope, `.tex` line 364):
  `errata_theorem2_rank_deficient_counterexample`.

Note on Theorem 2 rank scope (see `README.md`, Formalization Note 2): when the Jacobian
`∇_a G(a*)` has rank `b < m`, adaptive-step gradient descent updates lie entirely in the
`b`-dimensional active subspace `range(∇_a Gᵀ)`, so `a_i` converges linearly in the active
projection `I_b Vᵀ (a_i - a*)` while components in `ker(∇_a G)` remain invariant; full-space
convergence `a_i → a*` requires full column rank `b = m`
(`errata_theorem2_rank_deficient_counterexample`).
-/

public section

open Filter Topology
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2501_12856

/-! ### 1. Adaptive Step-Size Algebraic and Descent Identities -/

section AdaptiveStepSize

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- Adjoint inner-product identity `⟪δ, G⟫ = ‖Jᵀ G‖²` for `δ = J (Jᵀ G)`. -/
theorem inner_gdCurvature_self_eq_norm_sq (J : Matrix ι (Fin m) ℝ) (G : EuclideanSpace ℝ ι) :
    inner ℝ (gdCurvature J G) G = ‖gdDirection J G‖ ^ 2 := by
  rw [gdCurvature_def, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_eq_transpose_of_trivial,
    ← gdDirection_def, real_inner_self_eq_norm_sq]

/-- Non-negativity `0 ≤ ⟪δ, G⟫` of the directional curvature inner product. -/
theorem inner_gdCurvature_self_nonneg (J : Matrix ι (Fin m) ℝ) (G : EuclideanSpace ℝ ι) :
    0 ≤ inner ℝ (gdCurvature J G) G := by
  rw [inner_gdCurvature_self_eq_norm_sq]
  exact sq_nonneg _

/-- Non-negativity `0 ≤ η` of the adaptive step size `η = ⟪δ, G⟫ / ‖δ‖²`. -/
theorem gdAdaptiveStepSize_nonneg (J : Matrix ι (Fin m) ℝ) (G : EuclideanSpace ℝ ι) :
    0 ≤ gdAdaptiveStepSize J G := by
  rw [gdAdaptiveStepSize_def]
  exact div_nonneg (inner_gdCurvature_self_nonneg J G) (sq_nonneg _)

/-- Exact quadratic reduction of the linearized residual `G - η δ` at a non-stationary point
`δ = gdCurvature J G ≠ 0`: `‖G - η δ‖² = ‖G‖² - ⟪δ, G⟫² / ‖δ‖²`. -/
theorem norm_sub_gdAdaptiveStepSize_smul_gdCurvature_sq
    {J : Matrix ι (Fin m) ℝ} {G : EuclideanSpace ℝ ι} (hδ : gdCurvature J G ≠ 0) :
    ‖G - gdAdaptiveStepSize J G • gdCurvature J G‖ ^ 2 =
      ‖G‖ ^ 2 - (inner ℝ (gdCurvature J G) G) ^ 2 / ‖gdCurvature J G‖ ^ 2 := by
  rw [gdAdaptiveStepSize_def]
  set δ := gdCurvature J G
  have hnorm : ‖δ‖ ≠ 0 := norm_ne_zero_iff.mpr hδ
  rw [norm_sub_sq_real, inner_smul_right, real_inner_comm G δ, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  field_simp [hnorm]
  ring

/-- Non-increase `‖G - η δ‖² ≤ ‖G‖²` of the linearized residual under the adaptive step size. -/
theorem norm_sub_gdAdaptiveStepSize_smul_gdCurvature_sq_le
    (J : Matrix ι (Fin m) ℝ) (G : EuclideanSpace ℝ ι) :
    ‖G - gdAdaptiveStepSize J G • gdCurvature J G‖ ^ 2 ≤ ‖G‖ ^ 2 := by
  by_cases hδ : gdCurvature J G = 0
  · simp [hδ]
  · rw [norm_sub_gdAdaptiveStepSize_smul_gdCurvature_sq hδ]
    exact sub_le_self _ (div_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Monotonicity of the least-squares objective `Φ(G) = (1 / 2) ‖G‖²` along the linearized step. -/
theorem gdObjective_sub_gdAdaptiveStepSize_smul_gdCurvature_le
    (J : Matrix ι (Fin m) ℝ) (G : EuclideanSpace ℝ ι) :
    gdObjective (G - gdAdaptiveStepSize J G • gdCurvature J G) ≤ gdObjective G := by
  rw [gdObjective_def, gdObjective_def]
  exact mul_le_mul_of_nonneg_left
    (norm_sub_gdAdaptiveStepSize_smul_gdCurvature_sq_le J G) (by norm_num)

/-- When `δ = gdCurvature J G = 0`, the adaptive step size is `0` and `gdStep J G a = a`. -/
theorem gdStep_eq_self_of_gdCurvature_eq_zero
    {J : Matrix ι (Fin m) ℝ} {G : EuclideanSpace ℝ ι} (hδ : gdCurvature J G = 0)
    (a : EuclideanSpace ℝ (Fin m)) :
    gdStep J G a = a := by
  rw [gdStep_def, gdAdaptiveStepSize_def, hδ, inner_zero_left, zero_div, zero_smul, sub_zero]

end AdaptiveStepSize

/-! ### 2. Active Rank-`b` Singular-Value Decomposition and Rayleigh Bounds -/

section ActiveSubspaceRayleigh

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m b : ℕ}

omit [DecidableEq ι] in
private lemma residual_sub_activeProj_mem_orthogonal
    {u : Fin b → EuclideanSpace ℝ ι} (hu : Orthonormal ℝ u) (G : EuclideanSpace ℝ ι) :
    G - ∑ k : Fin b, inner ℝ (u k) G • u k ∈ (Submodule.span ℝ (Set.range u))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨j, rfl⟩
      rw [inner_sub_right, hu.inner_right_fintype, sub_self]
  | zero => simp
  | add x y _ _ ihx ihy => rw [inner_add_left, ihx, ihy, add_zero]
  | smul c x _ ihx => rw [inner_smul_left, ihx, mul_zero]

/-- Spectral expansion `gdDirection J G = ∑ k, (σ k * ⟪u k, G⟫) • v k` in an orthonormal singular
system `(u_k, v_k, σ_k)` of rank `b`. -/
theorem gdDirection_eq_sum_singular
    {J : Matrix ι (Fin m) ℝ} {u : Fin b → EuclideanSpace ℝ ι}
    {v : Fin b → EuclideanSpace ℝ (Fin m)} {σ : Fin b → ℝ}
    (hu : Orthonormal ℝ u)
    (hJt_sing : ∀ k : Fin b, Jᵀ.toEuclideanLin (u k) = σ k • v k)
    (hJt_null : ∀ z ∈ (Submodule.span ℝ (Set.range u))ᗮ, Jᵀ.toEuclideanLin z = 0)
    (G : EuclideanSpace ℝ ι) :
    gdDirection J G = ∑ k : Fin b, (σ k * inner ℝ (u k) G) • v k := by
  let G_proj := ∑ k : Fin b, inner ℝ (u k) G • u k
  have hsplit : G = G_proj + (G - G_proj) := (add_sub_cancel G_proj G).symm
  have hnull : Jᵀ.toEuclideanLin (G - G_proj) = 0 :=
    hJt_null _ (residual_sub_activeProj_mem_orthogonal hu G)
  conv_lhs => rw [gdDirection_def, hsplit]
  rw [map_add, hnull, add_zero]
  simp only [G_proj, map_sum, map_smul, hJt_sing, smul_smul, mul_comm]

/-- Spectral expansion `gdCurvature J G = ∑ k, (σ k² * ⟪u k, G⟫) • u k` in an orthonormal singular
system `(u_k, v_k, σ_k)` of rank `b`. -/
theorem gdCurvature_eq_sum_singular
    {J : Matrix ι (Fin m) ℝ} {u : Fin b → EuclideanSpace ℝ ι}
    {v : Fin b → EuclideanSpace ℝ (Fin m)} {σ : Fin b → ℝ}
    (hu : Orthonormal ℝ u)
    (hJ_sing : ∀ k : Fin b, J.toEuclideanLin (v k) = σ k • u k)
    (hJt_sing : ∀ k : Fin b, Jᵀ.toEuclideanLin (u k) = σ k • v k)
    (hJt_null : ∀ z ∈ (Submodule.span ℝ (Set.range u))ᗮ, Jᵀ.toEuclideanLin z = 0)
    (G : EuclideanSpace ℝ ι) :
    gdCurvature J G = ∑ k : Fin b, (σ k ^ 2 * inner ℝ (u k) G) • u k := by
  rw [gdCurvature_def, gdDirection_eq_sum_singular hu hJt_sing hJt_null G, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, hJ_sing, smul_smul]
  ring_nf

/-- Spectral expansion `⟪gdCurvature J G, G⟫ = ∑ k, σ k² * ⟪u k, G⟫²`. -/
theorem inner_gdCurvature_self_eq_sum_singular
    {J : Matrix ι (Fin m) ℝ} {u : Fin b → EuclideanSpace ℝ ι}
    {v : Fin b → EuclideanSpace ℝ (Fin m)} {σ : Fin b → ℝ}
    (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (hJt_sing : ∀ k : Fin b, Jᵀ.toEuclideanLin (u k) = σ k • v k)
    (hJt_null : ∀ z ∈ (Submodule.span ℝ (Set.range u))ᗮ, Jᵀ.toEuclideanLin z = 0)
    (G : EuclideanSpace ℝ ι) :
    inner ℝ (gdCurvature J G) G = ∑ k : Fin b, σ k ^ 2 * (inner ℝ (u k) G) ^ 2 := by
  rw [inner_gdCurvature_self_eq_norm_sq, gdDirection_eq_sum_singular hu hJt_sing hJt_null G,
    ← real_inner_self_eq_norm_sq, hv.inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [starRingEnd_apply, star_trivial]
  ring

/-- Spectral expansion `‖gdCurvature J G‖² = ∑ k, σ k⁴ * ⟪u k, G⟫²`. -/
theorem norm_gdCurvature_sq_eq_sum_singular
    {J : Matrix ι (Fin m) ℝ} {u : Fin b → EuclideanSpace ℝ ι}
    {v : Fin b → EuclideanSpace ℝ (Fin m)} {σ : Fin b → ℝ}
    (hu : Orthonormal ℝ u)
    (hJ_sing : ∀ k : Fin b, J.toEuclideanLin (v k) = σ k • u k)
    (hJt_sing : ∀ k : Fin b, Jᵀ.toEuclideanLin (u k) = σ k • v k)
    (hJt_null : ∀ z ∈ (Submodule.span ℝ (Set.range u))ᗮ, Jᵀ.toEuclideanLin z = 0)
    (G : EuclideanSpace ℝ ι) :
    ‖gdCurvature J G‖ ^ 2 = ∑ k : Fin b, σ k ^ 4 * (inner ℝ (u k) G) ^ 2 := by
  rw [gdCurvature_eq_sum_singular hu hJ_sing hJt_sing hJt_null G, ← real_inner_self_eq_norm_sq,
    hu.inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [starRingEnd_apply, star_trivial]
  ring

/-- Lower Rayleigh bound (Eq. (40)): `σ_min² ∑ k, ⟪u k, G⟫² ≤ ⟪δ, G⟫`. -/
theorem rayleigh_inner_gdCurvature_ge
    {J : Matrix ι (Fin m) ℝ} {u : Fin b → EuclideanSpace ℝ ι}
    {v : Fin b → EuclideanSpace ℝ (Fin m)} {σ : Fin b → ℝ} {σ_min : ℝ}
    (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (hσ_min : 0 < σ_min) (hσ_lb : ∀ k : Fin b, σ_min ≤ σ k)
    (hJt_sing : ∀ k : Fin b, Jᵀ.toEuclideanLin (u k) = σ k • v k)
    (hJt_null : ∀ z ∈ (Submodule.span ℝ (Set.range u))ᗮ, Jᵀ.toEuclideanLin z = 0)
    (G : EuclideanSpace ℝ ι) :
    σ_min ^ 2 * ∑ k : Fin b, (inner ℝ (u k) G) ^ 2 ≤ inner ℝ (gdCurvature J G) G := by
  rw [inner_gdCurvature_self_eq_sum_singular hu hv hJt_sing hJt_null G, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hsq : σ_min ^ 2 ≤ σ k ^ 2 :=
    pow_le_pow_left₀ hσ_min.le (hσ_lb k) 2
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Upper Rayleigh bound (Eq. (40)): `‖δ‖² ≤ σ_max⁴ ∑ k, ⟪u k, G⟫²`. -/
theorem rayleigh_norm_gdCurvature_sq_le
    {J : Matrix ι (Fin m) ℝ} {u : Fin b → EuclideanSpace ℝ ι}
    {v : Fin b → EuclideanSpace ℝ (Fin m)} {σ : Fin b → ℝ} {σ_max : ℝ}
    (hu : Orthonormal ℝ u)
    (hσ_nonneg : ∀ k : Fin b, 0 ≤ σ k) (hσ_ub : ∀ k : Fin b, σ k ≤ σ_max)
    (hJ_sing : ∀ k : Fin b, J.toEuclideanLin (v k) = σ k • u k)
    (hJt_sing : ∀ k : Fin b, Jᵀ.toEuclideanLin (u k) = σ k • v k)
    (hJt_null : ∀ z ∈ (Submodule.span ℝ (Set.range u))ᗮ, Jᵀ.toEuclideanLin z = 0)
    (G : EuclideanSpace ℝ ι) :
    ‖gdCurvature J G‖ ^ 2 ≤ σ_max ^ 4 * ∑ k : Fin b, (inner ℝ (u k) G) ^ 2 := by
  rw [norm_gdCurvature_sq_eq_sum_singular hu hJ_sing hJt_sing hJt_null G, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hpow : σ k ^ 4 ≤ σ_max ^ 4 :=
    pow_le_pow_left₀ (hσ_nonneg k) (hσ_ub k) 4
  exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)

/-- One-step parameter displacement bound `‖gdStep J G a - a‖ ≤ (σ_max³ / σ_min⁴) ‖G‖` from the
rank-`b` singular value bounds. -/
theorem norm_gdStep_sub_self_le
    {J : Matrix ι (Fin m) ℝ} {u : Fin b → EuclideanSpace ℝ ι}
    {v : Fin b → EuclideanSpace ℝ (Fin m)} {σ : Fin b → ℝ} {σ_min σ_max : ℝ}
    (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (hσ_min : 0 < σ_min) (hσ_max : 0 ≤ σ_max)
    (hσ_bounds : ∀ k : Fin b, σ_min ≤ σ k ∧ σ k ≤ σ_max)
    (hJ_sing : ∀ k : Fin b, J.toEuclideanLin (v k) = σ k • u k)
    (hJt_sing : ∀ k : Fin b, Jᵀ.toEuclideanLin (u k) = σ k • v k)
    (hJt_null : ∀ z ∈ (Submodule.span ℝ (Set.range u))ᗮ, Jᵀ.toEuclideanLin z = 0)
    (G : EuclideanSpace ℝ ι) (a : EuclideanSpace ℝ (Fin m)) :
    ‖gdStep J G a - a‖ ≤ (σ_max ^ 3 / σ_min ^ 4) * ‖G‖ := by
  set S : ℝ := ∑ k : Fin b, (inner ℝ (u k) G) ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hS_le_G : S ≤ ‖G‖ ^ 2 := by
    simpa only [S, Real.norm_eq_abs, sq_abs] using
      (hu.sum_inner_products_le (x := G) (s := Finset.univ))
  by_cases hS : S = 0
  · have hdir0 : ‖gdDirection J G‖ ^ 2 = 0 := by
      rw [← inner_gdCurvature_self_eq_norm_sq,
        inner_gdCurvature_self_eq_sum_singular hu hv hJt_sing hJt_null G]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk0 : (inner ℝ (u k) G) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hS k (Finset.mem_univ k)
      rw [hk0, mul_zero]
    have hcurv0 : gdCurvature J G = 0 := by
      rw [gdCurvature_def, norm_eq_zero.mp (sq_eq_zero_iff.mp hdir0), map_zero]
    rw [gdStep_eq_self_of_gdCurvature_eq_zero hcurv0, sub_self, norm_zero]
    positivity
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS)
    have hdir_sq : ‖gdDirection J G‖ ^ 2 ≤ σ_max ^ 2 * S := by
      rw [← inner_gdCurvature_self_eq_norm_sq,
        inner_gdCurvature_self_eq_sum_singular hu hv hJt_sing hJt_null G, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hsq : σ k ^ 2 ≤ σ_max ^ 2 :=
        pow_le_pow_left₀ (hσ_min.le.trans (hσ_bounds k).1) (hσ_bounds k).2 2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have hdir_le : ‖gdDirection J G‖ ≤ σ_max * Real.sqrt S := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt hS_nonneg]
      exact hdir_sq
    have hcurv_sq_ge : σ_min ^ 4 * S ≤ ‖gdCurvature J G‖ ^ 2 := by
      rw [norm_gdCurvature_sq_eq_sum_singular hu hJ_sing hJt_sing hJt_null G, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hpow : σ_min ^ 4 ≤ σ k ^ 4 :=
        pow_le_pow_left₀ hσ_min.le (hσ_bounds k).1 4
      exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    have hcurv_sq_pos : 0 < ‖gdCurvature J G‖ ^ 2 :=
      lt_of_lt_of_le (by positivity) hcurv_sq_ge
    have hstep_le : gdAdaptiveStepSize J G ≤ σ_max ^ 2 / σ_min ^ 4 := by
      rw [gdAdaptiveStepSize_def, inner_gdCurvature_self_eq_norm_sq]
      calc ‖gdDirection J G‖ ^ 2 / ‖gdCurvature J G‖ ^ 2
          ≤ (σ_max ^ 2 * S) / (σ_min ^ 4 * S) :=
            div_le_div₀ (by positivity) hdir_sq (by positivity) hcurv_sq_ge
        _ = σ_max ^ 2 / σ_min ^ 4 := by field_simp [hS_pos.ne']
    have hsqrt_le : Real.sqrt S ≤ ‖G‖ := by
      refine (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp ?_
      rw [Real.sq_sqrt hS_nonneg]
      exact hS_le_G
    rw [gdStep_def, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (gdAdaptiveStepSize_nonneg J G)]
    calc gdAdaptiveStepSize J G * ‖gdDirection J G‖
        ≤ (σ_max ^ 2 / σ_min ^ 4) * (σ_max * Real.sqrt S) :=
          mul_le_mul hstep_le hdir_le (norm_nonneg _) (by positivity)
      _ ≤ (σ_max ^ 2 / σ_min ^ 4) * (σ_max * ‖G‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le hσ_max) (by positivity)
      _ = (σ_max ^ 3 / σ_min ^ 4) * ‖G‖ := by ring

/-- Active-subspace linearized contraction bound (Eq. (41)): when `G ≠ 0` lies in the active
left singular subspace (`‖G‖² = ∑ k, ⟪u k, G⟫²`),
`‖G - η δ‖² ≤ (1 - σ_min⁴ / σ_max⁴) ‖G‖²`. -/
theorem linearized_gd_active_contraction
    {J : Matrix ι (Fin m) ℝ} {u : Fin b → EuclideanSpace ℝ ι}
    {v : Fin b → EuclideanSpace ℝ (Fin m)} {σ : Fin b → ℝ} {σ_min σ_max : ℝ}
    (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (hσ_min : 0 < σ_min) (hσ_bounds : ∀ k : Fin b, σ_min ≤ σ k ∧ σ k ≤ σ_max)
    (hJ_sing : ∀ k : Fin b, J.toEuclideanLin (v k) = σ k • u k)
    (hJt_sing : ∀ k : Fin b, Jᵀ.toEuclideanLin (u k) = σ k • v k)
    (hJt_null : ∀ z ∈ (Submodule.span ℝ (Set.range u))ᗮ, Jᵀ.toEuclideanLin z = 0)
    {G : EuclideanSpace ℝ ι}
    (hG_active : ‖G‖ ^ 2 = ∑ k : Fin b, (inner ℝ (u k) G) ^ 2)
    (hG : G ≠ 0) :
    ‖G - gdAdaptiveStepSize J G • gdCurvature J G‖ ^ 2 ≤
      (1 - σ_min ^ 4 / σ_max ^ 4) * ‖G‖ ^ 2 := by
  have hG_pos : 0 < ‖G‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hG)
  have hsum_pos : 0 < ∑ k : Fin b, (inner ℝ (u k) G) ^ 2 := hG_active ▸ hG_pos
  have hne_b : Nonempty (Fin b) := by
    by_contra hempty
    have : IsEmpty (Fin b) := not_nonempty_iff.mp hempty
    simp at hsum_pos
  obtain ⟨k₀⟩ := hne_b
  have hσ_max_pos : 0 < σ_max :=
    hσ_min.trans_le ((hσ_bounds k₀).1.trans (hσ_bounds k₀).2)
  have h_num : σ_min ^ 2 * ‖G‖ ^ 2 ≤ inner ℝ (gdCurvature J G) G := by
    rw [hG_active]
    exact rayleigh_inner_gdCurvature_ge hu hv hσ_min (fun k ↦ (hσ_bounds k).1)
      hJt_sing hJt_null G
  have h_den : ‖gdCurvature J G‖ ^ 2 ≤ σ_max ^ 4 * ‖G‖ ^ 2 := by
    rw [hG_active]
    exact rayleigh_norm_gdCurvature_sq_le hu (fun k ↦ hσ_min.le.trans (hσ_bounds k).1)
      (fun k ↦ (hσ_bounds k).2) hJ_sing hJt_sing hJt_null G
  have hδ : gdCurvature J G ≠ 0 := by
    intro h0
    have h0' : 0 < σ_min ^ 2 * ‖G‖ ^ 2 := by positivity
    rw [h0, inner_zero_left] at h_num
    linarith
  have h_den_pos : 0 < ‖gdCurvature J G‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hδ)
  have h_num_sq : σ_min ^ 4 * (‖G‖ ^ 2) ^ 2 ≤ (inner ℝ (gdCurvature J G) G) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) h_num 2
    linarith [show (σ_min ^ 2 * ‖G‖ ^ 2) ^ 2 = σ_min ^ 4 * (‖G‖ ^ 2) ^ 2 by ring]
  have h_quot : (σ_min ^ 4 / σ_max ^ 4) * ‖G‖ ^ 2 ≤
      (inner ℝ (gdCurvature J G) G) ^ 2 / ‖gdCurvature J G‖ ^ 2 := by
    have hdiv := div_le_div₀ (by positivity) h_num_sq h_den_pos h_den
    have hrew : (σ_min ^ 4 * (‖G‖ ^ 2) ^ 2) / (σ_max ^ 4 * ‖G‖ ^ 2) =
        (σ_min ^ 4 / σ_max ^ 4) * ‖G‖ ^ 2 := by
      field_simp [hσ_max_pos.ne', hG_pos.ne']
    linarith
  rw [norm_sub_gdAdaptiveStepSize_smul_gdCurvature_sq hδ]
  linarith [show (1 - σ_min ^ 4 / σ_max ^ 4) * ‖G‖ ^ 2 =
    ‖G‖ ^ 2 - (σ_min ^ 4 / σ_max ^ 4) * ‖G‖ ^ 2 by ring]

/-- Nonlinear one-step residual contraction `‖G(gdStep J (G a) a)‖ ≤ ρ ‖G a‖` obtained by
combining `linearized_gd_active_contraction` with a first-order Taylor expansion of `G`. -/
theorem one_step_residual_contraction_of_taylor
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ ι}
    {J : Matrix ι (Fin m) ℝ} {a : EuclideanSpace ℝ (Fin m)}
    {u : Fin b → EuclideanSpace ℝ ι} {v : Fin b → EuclideanSpace ℝ (Fin m)}
    {σ : Fin b → ℝ} {σ_min σ_max L_tay ρ : ℝ}
    (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (hσ_min : 0 < σ_min) (hσ_max : 0 ≤ σ_max)
    (hσ_bounds : ∀ k : Fin b, σ_min ≤ σ k ∧ σ k ≤ σ_max)
    (hJ_sing : ∀ k : Fin b, J.toEuclideanLin (v k) = σ k • u k)
    (hJt_sing : ∀ k : Fin b, Jᵀ.toEuclideanLin (u k) = σ k • v k)
    (hJt_null : ∀ z ∈ (Submodule.span ℝ (Set.range u))ᗮ, Jᵀ.toEuclideanLin z = 0)
    (hG_active : ‖G a‖ ^ 2 = ∑ k : Fin b, (inner ℝ (u k) (G a)) ^ 2)
    (hL_tay : 0 ≤ L_tay)
    (htaylor : ‖G (gdStep J (G a) a) -
      (G a - gdAdaptiveStepSize J (G a) • gdCurvature J (G a))‖ ≤
        L_tay * ‖gdStep J (G a) a - a‖ ^ 2)
    (hρ_thresh : Real.sqrt (1 - σ_min ^ 4 / σ_max ^ 4) +
      L_tay * (σ_max ^ 3 / σ_min ^ 4) ^ 2 * ‖G a‖ ≤ ρ) :
    ‖G (gdStep J (G a) a)‖ ≤ ρ * ‖G a‖ := by
  by_cases hGa : G a = 0
  · have hdir0 : gdDirection J (G a) = 0 := by rw [gdDirection_def, hGa, map_zero]
    have hcurv0 : gdCurvature J (G a) = 0 := by rw [gdCurvature_def, hdir0, map_zero]
    rw [gdStep_eq_self_of_gdCurvature_eq_zero hcurv0, hGa, norm_zero, mul_zero]
  · have hlin_sq := linearized_gd_active_contraction hu hv hσ_min hσ_bounds
      hJ_sing hJt_sing hJt_null hG_active hGa
    have hlin_nn : 0 ≤ 1 - σ_min ^ 4 / σ_max ^ 4 := by
      have hsq_nn : 0 ≤ ‖G a - gdAdaptiveStepSize J (G a) • gdCurvature J (G a)‖ ^ 2 := sq_nonneg _
      have hG_pos : 0 < ‖G a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hGa)
      nlinarith
    have hlin : ‖G a - gdAdaptiveStepSize J (G a) • gdCurvature J (G a)‖ ≤
        Real.sqrt (1 - σ_min ^ 4 / σ_max ^ 4) * ‖G a‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt hlin_nn]
      exact hlin_sq
    have hstep := norm_gdStep_sub_self_le hu hv hσ_min hσ_max hσ_bounds
      hJ_sing hJt_sing hJt_null (G a) a
    have hstep_sq : ‖gdStep J (G a) a - a‖ ^ 2 ≤ ((σ_max ^ 3 / σ_min ^ 4) * ‖G a‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hstep 2
    have hrem : L_tay * ‖gdStep J (G a) a - a‖ ^ 2 ≤
        (L_tay * (σ_max ^ 3 / σ_min ^ 4) ^ 2 * ‖G a‖) * ‖G a‖ := by
      calc L_tay * ‖gdStep J (G a) a - a‖ ^ 2
          ≤ L_tay * ((σ_max ^ 3 / σ_min ^ 4) * ‖G a‖) ^ 2 :=
            mul_le_mul_of_nonneg_left hstep_sq hL_tay
        _ = (L_tay * (σ_max ^ 3 / σ_min ^ 4) ^ 2 * ‖G a‖) * ‖G a‖ := by ring
    calc ‖G (gdStep J (G a) a)‖
        ≤ ‖G a - gdAdaptiveStepSize J (G a) • gdCurvature J (G a)‖ +
            ‖G (gdStep J (G a) a) - (G a - gdAdaptiveStepSize J (G a) • gdCurvature J (G a))‖ :=
          norm_le_insert' _ _
      _ ≤ Real.sqrt (1 - σ_min ^ 4 / σ_max ^ 4) * ‖G a‖ +
            (L_tay * (σ_max ^ 3 / σ_min ^ 4) ^ 2 * ‖G a‖) * ‖G a‖ :=
          add_le_add hlin (htaylor.trans hrem)
      _ = (Real.sqrt (1 - σ_min ^ 4 / σ_max ^ 4) +
            L_tay * (σ_max ^ 3 / σ_min ^ 4) ^ 2 * ‖G a‖) * ‖G a‖ := by ring
      _ ≤ ρ * ‖G a‖ := mul_le_mul_of_nonneg_right hρ_thresh (norm_nonneg _)

end ActiveSubspaceRayleigh

/-! ### 3. Theorem 2: Linear Convergence of Adaptive-Step Gradient Descent -/

section LinearConvergence

variable {m n : ℕ}

private lemma norm_sq_eq_proj_add_orth
    (P : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hP_orth : ∀ x, inner ℝ (P x) (x - P x) = 0) (x : EuclideanSpace ℝ (Fin m)) :
    ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 := by
  have hx : x = P x + (x - P x) := (add_sub_cancel (P x) x).symm
  conv_lhs => rw [hx]
  rw [norm_add_sq_real, hP_orth x]
  ring

/-- **Theorem 2 (Linear convergence of adaptive-step gradient descent in the active subspace).**
When `G(a*) = 0` has local rank-`b` Jacobian around `a*` with orthogonal active-subspace projector
`P` (`P (∇_a Gᵀ G) = ∇_a Gᵀ G`), local residual contraction `‖G(a_next)‖ ≤ ρ ‖G(a)‖` (`0 ≤ ρ < 1`),
and active-subspace coercivity `c₁ ‖P(a - a*)‖ ≤ ‖G(a)‖ ≤ c₂ ‖P(a - a*)‖` on `closedBall a* r₀`,
for any initial guess `a₀` in the invariant neighborhood:
1. `‖G(a_i)‖ ≤ ρ^i ‖G(a₀)‖` for all `i`,
2. `‖P(a_i - a*)‖ ≤ (c₂ / c₁) ρ^i ‖P(a₀ - a*)‖` for all `i`,
3. `P(a_i) → P(a*)` as `i → ∞`. -/
theorem theorem2_gd_linear_convergence
    (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (P : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (aStar a₀ : EuclideanSpace ℝ (Fin m)) {r₀ r_init ρ c₁ c₂ L_step : ℝ}
    (hP_orth : ∀ x, inner ℝ (P x) (x - P x) = 0)
    (hr_init_nonneg : 0 ≤ r_init)
    (hρ_nonneg : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hL_step : 0 ≤ L_step)
    (hP_grad : ∀ a ∈ Metric.closedBall aStar r₀,
      P (gdDirection (jacobianMatrix G a) (G a)) = gdDirection (jacobianMatrix G a) (G a))
    (h_step_bound : ∀ a ∈ Metric.closedBall aStar r₀,
      ‖gdStep (jacobianMatrix G a) (G a) a - a‖ ≤ L_step * ‖G a‖)
    (h_contr : ∀ a ∈ Metric.closedBall aStar r₀,
      ‖G (gdStep (jacobianMatrix G a) (G a) a)‖ ≤ ρ * ‖G a‖)
    (h_bilip : ∀ a ∈ Metric.closedBall aStar r₀,
      c₁ * ‖P (a - aStar)‖ ≤ ‖G a‖ ∧ ‖G a‖ ≤ c₂ * ‖P (a - aStar)‖)
    (hr_init_ball : (1 + L_step * c₂) * r_init ≤ r₀)
    (h_init : ((c₂ / c₁) * ‖P (a₀ - aStar)‖) ^ 2 + ‖(a₀ - aStar) - P (a₀ - aStar)‖ ^ 2 ≤
      r_init ^ 2) :
    (∀ i : ℕ, ‖G (gdIter G (jacobianMatrix G) a₀ i)‖ ≤ ρ ^ i * ‖G a₀‖) ∧
    (∀ i : ℕ, ‖P (gdIter G (jacobianMatrix G) a₀ i - aStar)‖ ≤
      (c₂ / c₁) * ρ ^ i * ‖P (a₀ - aStar)‖) ∧
    Filter.Tendsto (fun i ↦ P (gdIter G (jacobianMatrix G) a₀ i))
      Filter.atTop (nhds (P aStar)) := by
  let a := gdIter G (jacobianMatrix G) a₀
  have hratio_ge_one : 1 ≤ c₂ / c₁ := (one_le_div hc₁).mpr hc₁₂
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₁₂
  have hr_init_le_r₀ : r_init ≤ r₀ := by
    have hmul : 0 ≤ (L_step * c₂) * r_init := by positivity
    linarith
  have hball_of_bound : ∀ x : EuclideanSpace ℝ (Fin m),
      ‖P (x - aStar)‖ ≤ (c₂ / c₁) * ‖P (a₀ - aStar)‖ →
      (x - aStar) - P (x - aStar) = (a₀ - aStar) - P (a₀ - aStar) →
      ‖x - aStar‖ ≤ r_init := by
    intro x hPx horthx
    refine (sq_le_sq₀ (norm_nonneg _) hr_init_nonneg).mp ?_
    rw [norm_sq_eq_proj_add_orth P hP_orth (x - aStar), horthx]
    have hsq : ‖P (x - aStar)‖ ^ 2 ≤ ((c₂ / c₁) * ‖P (a₀ - aStar)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hPx 2
    linarith
  have ha₀_ball : a₀ ∈ Metric.closedBall aStar r₀ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hball_of_bound a₀ (le_mul_of_one_le_left (norm_nonneg _) hratio_ge_one) rfl).trans
      hr_init_le_r₀
  have hind : ∀ i : ℕ,
      (a i - aStar) - P (a i - aStar) = (a₀ - aStar) - P (a₀ - aStar) ∧
      a i ∈ Metric.closedBall aStar r₀ ∧
      ‖G (a i)‖ ≤ ρ ^ i * ‖G a₀‖ ∧
      ‖P (a i - aStar)‖ ≤ (c₂ / c₁) * ρ ^ i * ‖P (a₀ - aStar)‖ := by
    intro i
    induction i with
    | zero =>
        refine ⟨rfl, ?_, by simp [a], ?_⟩
        · simpa only [a, gdIter_zero] using ha₀_ball
        · simp only [a, gdIter_zero, pow_zero, mul_one]
          exact le_mul_of_one_le_left (norm_nonneg _) hratio_ge_one
    | succ i ih =>
        rcases ih with ⟨horth_i, hball_i, hG_i, hP_i⟩
        have hρ_pow_le : ρ ^ i ≤ 1 := pow_le_one₀ hρ_nonneg hρ_lt.le
        have hP_le0 : ‖P (a i - aStar)‖ ≤ (c₂ / c₁) * ‖P (a₀ - aStar)‖ := by
          calc ‖P (a i - aStar)‖
              ≤ ((c₂ / c₁) * ‖P (a₀ - aStar)‖) * ρ ^ i := by
                linarith [show (c₂ / c₁) * ρ ^ i * ‖P (a₀ - aStar)‖ =
                  ((c₂ / c₁) * ‖P (a₀ - aStar)‖) * ρ ^ i by ring]
            _ ≤ (c₂ / c₁) * ‖P (a₀ - aStar)‖ :=
                mul_le_of_le_one_right (by positivity) hρ_pow_le
        have ha_i_rinit : ‖a i - aStar‖ ≤ r_init := hball_of_bound (a i) hP_le0 horth_i
        have hP_i_rinit : ‖P (a i - aStar)‖ ≤ r_init := by
          have h1 : ‖P (a i - aStar)‖ ^ 2 ≤ r_init ^ 2 := by
            have hsq := pow_le_pow_left₀ (norm_nonneg _) ha_i_rinit 2
            rw [norm_sq_eq_proj_add_orth P hP_orth (a i - aStar)] at hsq
            linarith [sq_nonneg ‖(a i - aStar) - P (a i - aStar)‖]
          exact (sq_le_sq₀ (norm_nonneg _) hr_init_nonneg).mp h1
        have hsucc_eq : a (i + 1) =
            gdStep (jacobianMatrix G (a i)) (G (a i)) (a i) :=
          gdIter_succ G (jacobianMatrix G) a₀ i
        have horth_succ : (a (i + 1) - aStar) - P (a (i + 1) - aStar) =
            (a₀ - aStar) - P (a₀ - aStar) := by
          have hstep_sub : a (i + 1) - aStar =
              (a i - aStar) - gdAdaptiveStepSize (jacobianMatrix G (a i)) (G (a i)) •
                gdDirection (jacobianMatrix G (a i)) (G (a i)) := by
            rw [hsucc_eq, gdStep_def]
            abel
          rw [hstep_sub, map_sub, map_smul, hP_grad (a i) hball_i, ← horth_i]
          abel
        have hball_succ : a (i + 1) ∈ Metric.closedBall aStar r₀ := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have htri : ‖a (i + 1) - aStar‖ ≤ ‖a (i + 1) - a i‖ + ‖a i - aStar‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ (a i) _
          have hstep_le : ‖a (i + 1) - a i‖ ≤ L_step * ‖G (a i)‖ := by
            rw [hsucc_eq]
            exact h_step_bound (a i) hball_i
          have hG_bound : ‖G (a i)‖ ≤ c₂ * r_init :=
            (h_bilip (a i) hball_i).2.trans (mul_le_mul_of_nonneg_left hP_i_rinit hc₂_pos.le)
          calc ‖a (i + 1) - aStar‖
              ≤ ‖a (i + 1) - a i‖ + ‖a i - aStar‖ := htri
            _ ≤ L_step * (c₂ * r_init) + r_init :=
                add_le_add (hstep_le.trans (mul_le_mul_of_nonneg_left hG_bound hL_step)) ha_i_rinit
            _ = (1 + L_step * c₂) * r_init := by ring
            _ ≤ r₀ := hr_init_ball
        have hG_succ : ‖G (a (i + 1))‖ ≤ ρ ^ (i + 1) * ‖G a₀‖ := by
          rw [hsucc_eq]
          calc ‖G (gdStep (jacobianMatrix G (a i)) (G (a i)) (a i))‖
              ≤ ρ * ‖G (a i)‖ := h_contr (a i) hball_i
            _ ≤ ρ * (ρ ^ i * ‖G a₀‖) := mul_le_mul_of_nonneg_left hG_i hρ_nonneg
            _ = ρ ^ (i + 1) * ‖G a₀‖ := by ring
        have hP_succ : ‖P (a (i + 1) - aStar)‖ ≤ (c₂ / c₁) * ρ ^ (i + 1) * ‖P (a₀ - aStar)‖ := by
          have hc₁_le := (h_bilip (a (i + 1)) hball_succ).1
          have hG0_le := (h_bilip a₀ ha₀_ball).2
          have hmul : c₁ * ‖P (a (i + 1) - aStar)‖ ≤
              c₁ * ((c₂ / c₁) * ρ ^ (i + 1) * ‖P (a₀ - aStar)‖) := by
            calc c₁ * ‖P (a (i + 1) - aStar)‖
                ≤ ‖G (a (i + 1))‖ := hc₁_le
              _ ≤ ρ ^ (i + 1) * ‖G a₀‖ := hG_succ
              _ ≤ ρ ^ (i + 1) * (c₂ * ‖P (a₀ - aStar)‖) :=
                  mul_le_mul_of_nonneg_left hG0_le (pow_nonneg hρ_nonneg _)
              _ = c₁ * ((c₂ / c₁) * ρ ^ (i + 1) * ‖P (a₀ - aStar)‖) := by
                  field_simp [hc₁.ne']
          exact le_of_mul_le_mul_left hmul hc₁
        exact ⟨horth_succ, hball_succ, hG_succ, hP_succ⟩
  refine ⟨fun i ↦ (hind i).2.2.1, fun i ↦ (hind i).2.2.2, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun i : ℕ ↦ (c₂ / c₁) * ρ ^ i * ‖P (a₀ - aStar)‖)
    (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) ?_
  · rw [← map_sub]
    exact (hind i).2.2.2
  · have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt
    simpa [mul_assoc] using (htend.const_mul (c₂ / c₁)).mul_const ‖P (a₀ - aStar)‖

/-- **Theorem 2 (Full column rank `b = m` specialization).** When `∇_a G(a*)` has full column
rank `m` (`P = id`), adaptive-step gradient descent converges linearly in the full parameter
space: `‖a_i - a*‖ ≤ (c₂ / c₁) ρ^i ‖a₀ - a*‖` and `a_i → a*` as `i → ∞`. -/
theorem theorem2_gd_full_rank_linear_convergence
    (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (aStar a₀ : EuclideanSpace ℝ (Fin m)) {r₀ r_init ρ c₁ c₂ L_step : ℝ}
    (hr_init_nonneg : 0 ≤ r_init)
    (hρ_nonneg : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hL_step : 0 ≤ L_step)
    (h_step_bound : ∀ a ∈ Metric.closedBall aStar r₀,
      ‖gdStep (jacobianMatrix G a) (G a) a - a‖ ≤ L_step * ‖G a‖)
    (h_contr : ∀ a ∈ Metric.closedBall aStar r₀,
      ‖G (gdStep (jacobianMatrix G a) (G a) a)‖ ≤ ρ * ‖G a‖)
    (h_bilip : ∀ a ∈ Metric.closedBall aStar r₀,
      c₁ * ‖a - aStar‖ ≤ ‖G a‖ ∧ ‖G a‖ ≤ c₂ * ‖a - aStar‖)
    (hr_init_ball : (1 + L_step * c₂) * r_init ≤ r₀)
    (h_init : (c₂ / c₁) * ‖a₀ - aStar‖ ≤ r_init) :
    (∀ i : ℕ, ‖gdIter G (jacobianMatrix G) a₀ i - aStar‖ ≤
      (c₂ / c₁) * ρ ^ i * ‖a₀ - aStar‖) ∧
    Filter.Tendsto (gdIter G (jacobianMatrix G) a₀) Filter.atTop (nhds aStar) := by
  have hmain := theorem2_gd_linear_convergence G LinearMap.id aStar a₀
    (fun x ↦ by simp) hr_init_nonneg hρ_nonneg hρ_lt hc₁ hc₁₂ hL_step
    (fun _ _ ↦ rfl) h_step_bound h_contr
    (fun a ha ↦ by simpa using h_bilip a ha) hr_init_ball
    (by
      simp only [LinearMap.id_coe, id_eq, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      exact pow_le_pow_left₀
        (mul_nonneg (div_nonneg (hc₁.trans_le hc₁₂).le hc₁.le) (norm_nonneg _)) h_init 2)
  exact ⟨fun i ↦ by simpa using hmain.2.1 i, by simpa using hmain.2.2⟩

end LinearConvergence

/-! ### 4. Counterexample to Rank-Deficient (`b < m`) Full-Space Convergence -/

section RankDeficientCounterexample

/-- **Rank-deficient (`b < m`) counterexample to full-space parameter convergence.**
On `m = 2`, `ι = Fin 2` with `G(a) = (a_0, 0)` (constant rank `b = 1 < m = 2`), equilibrium
`a* = (0, 0)`, and initial guess `a₀ = (0, 1)`, adaptive-step gradient descent remains stationary
`a_i = a₀` for all `i`, so `‖a_i - a*‖ = 1` and `a_i` does not converge to `a*`. -/
theorem errata_theorem2_rank_deficient_counterexample :
    let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun a ↦ WithLp.toLp 2 ![a 0, 0]
    let aStar : EuclideanSpace ℝ (Fin 2) := 0
    let a₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    G aStar = 0 ∧
    (∀ i : ℕ, gdIter G (jacobianMatrix G) a₀ i = a₀) ∧
    (∀ i : ℕ, ‖gdIter G (jacobianMatrix G) a₀ i - aStar‖ = 1) ∧
    ¬ Filter.Tendsto (gdIter G (jacobianMatrix G) a₀) Filter.atTop (nhds aStar) := by
  intro G aStar a₀
  have hGaStar : G aStar = 0 := by
    ext j
    fin_cases j <;> simp [G, aStar]
  have hGa₀ : G a₀ = 0 := by
    ext j
    fin_cases j <;> simp [G, a₀]
  have hiter : ∀ i : ℕ, gdIter G (jacobianMatrix G) a₀ i = a₀ := by
    intro i
    induction i with
    | zero => exact gdIter_zero G (jacobianMatrix G) a₀
    | succ i ih =>
        rw [gdIter_succ, ih, hGa₀]
        have hdir : gdDirection (jacobianMatrix G a₀) 0 = 0 := by
          rw [gdDirection_def, map_zero]
        have hcurv : gdCurvature (jacobianMatrix G a₀) 0 = 0 := by
          rw [gdCurvature_def, hdir, map_zero]
        exact gdStep_eq_self_of_gdCurvature_eq_zero hcurv a₀
  have ha₀_norm : ‖a₀ - aStar‖ = 1 := by
    have hsq : ‖a₀ - aStar‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [a₀, aStar]
    have hnn : 0 ≤ ‖a₀ - aStar‖ := norm_nonneg _
    nlinarith
  refine ⟨hGaStar, hiter, fun i ↦ by rw [hiter i, ha₀_norm], fun htend ↦ ?_⟩
  have hnorm_tend : Filter.Tendsto (fun i ↦ ‖gdIter G (jacobianMatrix G) a₀ i - aStar‖)
      Filter.atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp htend
  have hconst_tend : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [hiter, ha₀_norm] using hnorm_tend
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hconst_tend)

end RankDeficientCounterexample

end Papers.arxiv_2501_12856
