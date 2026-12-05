module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Pang, Jun Wang, "A new iterated
   Tikhonov regularization method for Fredholm integral equation of first kind",
   arXiv:2504.00209, https://arxiv.org/abs/2504.00209. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00209.SingularSystem

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Source Sets, Worst-Case Error, and Louis's Optimal-Order Criterion

Formalizes source sets $X_{\sigma, E}$ and $X_\sigma$, the worst-case regularization error
$\mathcal{F}(\delta, \sigma, R_\alpha)$, and Louis's sufficient conditions (B1)–(B2) for
order-optimal filter-based regularization from Section 2.2 of Pang & Wang (`arXiv:2504.00209`),
together with elementary power-comparison bounds for $1 - t^r$ on $[0, 1]$.

## Main declarations

- Source sets & worst-case error (`\label{eq:worstcaseerr}`):
  `InSourceSet`, `inSourceSet_def`, `inSourceSet_iff`,
  `InUnionSourceSet`, `inUnionSourceSet_def`, `inUnionSourceSet_iff`,
  `inSourceSet_mem_ker_orthogonal`, `worstCaseError`, `IsOptimalOrder`.
- Spectral action of `(K^* K) ^ s` on singular systems:
  `SingularSystem.gramOp_apply_rightVec`, `SingularSystem.gramOp_rpow_apply_rightVec`,
  `SingularSystem.inner_rightVec_gramOp_rpow`.
- Louis's optimal-order theorem (`\label{eq:B1,eq:B2}`):
  `filterOp_bias_norm_le_of_bound`, `filterOp_error_le_of_bounds`,
  `isOptimalOrder_of_filter_bounds`, `louis_optimal_const_eq`.
- Power comparison bounds on `[0, 1]`:
  `one_sub_rpow_le_max_mul`, `min_mul_le_one_sub_rpow`.

## Source correspondence

From `manuscript.tex` (`arXiv:2504.00209`, Section 2.2):
- `\label{eq:worstcaseerr}`: `InSourceSet`, `InUnionSourceSet`, `worstCaseError`, `IsOptimalOrder`.
- `\label{eq:B1,eq:B2}`: `filterOp_error_le_of_bounds`, `isOptimalOrder_of_filter_bounds`,
  `louis_optimal_const_eq`.

## Formalization notes

- In `manuscript.tex` line 187, the supremum in $\mathcal{F}(\delta, \sigma, R_\alpha)$ prints
  $x \in X_1$ (a typographical slip for $x \in X_{\sigma, E}$), and line 196 prints
  $X_\sigma := \bigcup_{\sigma > 0} X_{\sigma, E}$ (a typographical slip for
  $\bigcup_{E > 0} X_{\sigma, E}$). Both are formalized with their intended domains.
-/

@[expose] public section

open Filter Topology
open scoped Interval InnerProductSpace

namespace Papers.arxiv_2504_00209

/-! ### Source Sets and Spectral Action of `(K^* K) ^ s` -/

section SourceSets

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- A-priori source set `X_{σ, E} = {x ∈ X | ∃ z ∈ X, ‖z‖ ≤ E ∧ x = (K^* K)^(σ/2) z}`
(`\label{eq:worstcaseerr}`). -/
def InSourceSet (K : X →L[ℝ] Y) (σ E : ℝ) (x : X) : Prop :=
  ∃ z : X, ‖z‖ ≤ E ∧ x = (K.gramOp ^ (σ / 2)) z

theorem inSourceSet_def (K : X →L[ℝ] Y) (σ E : ℝ) (x : X) :
    InSourceSet K σ E x = ∃ z : X, ‖z‖ ≤ E ∧ x = (K.gramOp ^ (σ / 2)) z := rfl

@[simp, grind =]
theorem inSourceSet_iff (K : X →L[ℝ] Y) (σ E : ℝ) (x : X) :
    InSourceSet K σ E x ↔ ∃ z : X, ‖z‖ ≤ E ∧ x = (K.gramOp ^ (σ / 2)) z := Iff.rfl

/-- Union source set `X_σ = ⋃_{E > 0} X_{σ, E}` (`\label{eq:worstcaseerr}`). -/
def InUnionSourceSet (K : X →L[ℝ] Y) (σ : ℝ) (x : X) : Prop :=
  ∃ E : ℝ, 0 < E ∧ InSourceSet K σ E x

theorem inUnionSourceSet_def (K : X →L[ℝ] Y) (σ : ℝ) (x : X) :
    InUnionSourceSet K σ x = ∃ E : ℝ, 0 < E ∧ InSourceSet K σ E x := rfl

@[simp, grind =]
theorem inUnionSourceSet_iff (K : X →L[ℝ] Y) (σ : ℝ) (x : X) :
    InUnionSourceSet K σ x ↔ ∃ E : ℝ, 0 < E ∧ InSourceSet K σ E x := Iff.rfl

/-- Every element of `X_{σ, E}` with `σ > 0` lies in `(ker K)ᗮ`. -/
theorem inSourceSet_mem_ker_orthogonal {K : X →L[ℝ] Y} {σ E : ℝ} (hσ : 0 < σ) {x : X}
    (hx : InSourceSet K σ E x) :
    x ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ := by
  obtain ⟨z, _, rfl⟩ := hx
  rw [← Submodule.starProjection_apply_eq_zero_iff]
  exact K.starProjection_ker_gramOp_rpow_eq_zero (by positivity : 0 < σ / 2) z

/-- Eigenvector action of the real continuous functional calculus on `X →L[ℝ] X` when `f` is
continuous on `spectrum ℝ T` and differentiable at the eigenvalue `μ`. -/
theorem cfc_apply_of_differentiableAt_eigenvec {T : X →L[ℝ] X} {f : ℝ → ℝ} {v : X}
    {μ : ℝ} (hv : T v = μ • v) (hf_cont : ContinuousOn f (spectrum ℝ T))
    (hf_diff : DifferentiableAt ℝ f μ) (hT : IsSelfAdjoint T := by cfc_tac) :
    cfc f T v = f μ • v := by
  have hd_cont : ContinuousOn (dslope f μ) (spectrum ℝ T) := by
    intro x hx
    rcases eq_or_ne x μ with rfl | hne
    · exact (continuousAt_dslope_same.mpr hf_diff).continuousWithinAt
    · exact (continuousWithinAt_dslope_of_ne hne).mpr (hf_cont x hx)
  have hf_eq : f = fun x ↦ dslope f μ x * (x - μ) + f μ := by
    funext x
    have hs := sub_smul_dslope f μ x
    rw [smul_eq_mul, mul_comm] at hs
    linarith
  have hcfc : cfc f T - algebraMap ℝ (X →L[ℝ] X) (f μ) =
      cfc (dslope f μ) T * (T - algebraMap ℝ (X →L[ℝ] X) μ) := by
    nth_rw 1 [hf_eq]
    rw [cfc_add .., cfc_const .., cfc_mul .., cfc_sub .., cfc_id' .., cfc_const ..,
      add_sub_cancel_right]
  have hsub : (T - algebraMap ℝ (X →L[ℝ] X) μ) v = 0 := by
    rw [sub_apply, hv, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, sub_self]
  have h0 : (cfc f T - algebraMap ℝ (X →L[ℝ] X) (f μ)) v = 0 := by
    rw [hcfc, mul_apply_eq_comp, hsub, map_zero]
  rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, sub_eq_zero] at h0
  exact h0

namespace SingularSystem

variable {K : X →L[ℝ] Y} (S : SingularSystem K)

/-- Right singular vectors are eigenvectors of `K^* K`: `(K^* K) x_j = μ_j ^ 2 • x_j`. -/
theorem gramOp_apply_rightVec (j : ℕ) :
    K.gramOp (S.rightVec j) = (S.sv j ^ 2) • S.rightVec j := by
  change K.adjoint (K (S.rightVec j)) = (S.sv j ^ 2) • S.rightVec j
  rw [S.apply_right, map_smul, S.adjoint_apply_left, smul_smul, sq]

/-- Fractional power action `(K^* K) ^ s x_j = μ_j ^ (2 * s) • x_j` for `s > 0`. -/
@[simp]
theorem gramOp_rpow_apply_rightVec {s : ℝ} (hs : 0 < s) (j : ℕ) :
    (K.gramOp ^ s) (S.rightVec j) = (S.sv j ^ (2 * s)) • S.rightVec j := by
  rw [CFC.rpow_eq_cfc_real K.nonneg_gramOp,
    cfc_apply_of_differentiableAt_eigenvec (f := fun x : ℝ ↦ x ^ s)
      (S.gramOp_apply_rightVec j)
      (fun x _ ↦ ((continuousAt_id (x := x)).rpow_const (Or.inr hs.le)).continuousWithinAt)
      (Real.hasDerivAt_rpow_const (Or.inl (sq_pos_of_pos (S.sv_pos j)).ne')).differentiableAt
      K.isSelfAdjoint_gramOp]
  congr 1
  rw [← Real.rpow_natCast (S.sv j) 2, ← Real.rpow_mul (S.sv_pos j).le]
  norm_cast

/-- Inner product identity `⟪x_j, (K^* K) ^ s z⟫ = μ_j ^ (2 * s) * ⟪x_j, z⟫` for `s > 0`. -/
@[simp]
theorem inner_rightVec_gramOp_rpow {s : ℝ} (hs : 0 < s) (z : X) (j : ℕ) :
    ⟪S.rightVec j, (K.gramOp ^ s) z⟫_ℝ = S.sv j ^ (2 * s) * ⟪S.rightVec j, z⟫_ℝ := by
  have hsa : IsSelfAdjoint (K.gramOp ^ s) :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (CFC.rpow_nonneg (a := K.gramOp) (y := s))).isSelfAdjoint
  calc ⟪S.rightVec j, (K.gramOp ^ s) z⟫_ℝ
      = ⟪(K.gramOp ^ s) (S.rightVec j), z⟫_ℝ := by
        nth_rw 1 [← hsa.adjoint_eq]; exact ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = S.sv j ^ (2 * s) * ⟪S.rightVec j, z⟫_ℝ := by
        rw [S.gramOp_rpow_apply_rightVec hs j, inner_smul_left, RCLike.conj_to_real]

end SingularSystem

end SourceSets

/-! ### Worst-Case Error and Louis's Optimal-Order Theorem (`\label{eq:B1,eq:B2}`) -/

section OptimalOrderTheorem

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Worst-case regularization error
`ℱ(δ, σ, R_α) = sup {‖x - R_α y^δ‖ : x ∈ X_{σ, E}, ‖K x - y^δ‖ ≤ δ}`
(`\label{eq:worstcaseerr}`). -/
noncomputable def worstCaseError (K : X →L[ℝ] Y) (σ E : ℝ) (R : Y →L[ℝ] X) (δ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (x : X) (yδ : Y), InSourceSet K σ E x ∧ ‖K x - yδ‖ ≤ δ ∧ r = ‖x - R yδ‖}

/-- Optimal-order convergence rate `‖x - R_{α(δ)} y^δ‖ ≤ c δ^(σ/(σ+1)) E^(1/(σ+1))`
under the a-priori source condition `x ∈ X_{σ, E}` (`\label{eq:worstcaseerr}`). -/
def IsOptimalOrder (K : X →L[ℝ] Y) (σ E : ℝ) (R : ℝ → Y →L[ℝ] X) (alpha : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ {δ : ℝ}, 0 < δ → 0 < alpha δ →
    ∀ {x : X} {yδ : Y}, InSourceSet K σ E x → ‖K x - yδ‖ ≤ δ →
      ‖x - R (alpha δ) yδ‖ ≤ c * δ ^ (σ / (σ + 1)) * E ^ (1 / (σ + 1))

/-- Noise-free bias bound under condition (`\label{eq:B2}`):
if `|(1 - q(α, μ_j)) * μ_j ^ σ| ≤ c_σ * α ^ (γ * σ)` and `x ∈ X_{σ, E}`, then
`‖x - R_α (K x)‖ ≤ c_σ * α ^ (γ * σ) * E`. -/
theorem filterOp_bias_norm_le_of_bound {K : X →L[ℝ] Y} (S : SingularSystem K)
    {q : ℝ → ℝ → ℝ} (hq : IsFilterFunction q S.sv) {α σ E c_σ γ : ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hE : 0 < E) (hc_σ : 0 ≤ c_σ)
    (hB2 : ∀ j, |(1 - q α (S.sv j)) * S.sv j ^ σ| ≤ c_σ * α ^ (γ * σ))
    {x : X} (hx : InSourceSet K σ E x) :
    ‖x - filterOp S q hq hα (K x)‖ ≤ c_σ * α ^ (γ * σ) * E := by
  have hx_orth : x ∈ (LinearMap.ker (K : X →ₗ[ℝ] Y))ᗮ := inSourceSet_mem_ker_orthogonal hσ hx
  obtain ⟨z, hzE, rfl⟩ := hx
  have hsq_z := orthonormal_summable_inner_sq S.orthonormal_right z
  have hterm : ∀ j, ((1 - q α (S.sv j)) * ⟪S.rightVec j, (K.gramOp ^ (σ / 2)) z⟫_ℝ) ^ 2 ≤
      (c_σ * α ^ (γ * σ)) ^ 2 * ⟪S.rightVec j, z⟫_ℝ ^ 2 := by
    intro j
    rw [S.inner_rightVec_gramOp_rpow (by positivity : 0 < σ / 2) z j,
      show 2 * (σ / 2) = σ by ring, ← mul_assoc, mul_pow,
      ← sq_abs ((1 - q α (S.sv j)) * S.sv j ^ σ)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (hB2 j) 2) (sq_nonneg _)
  have hsq_lhs : Summable fun j ↦
      ((1 - q α (S.sv j)) * ⟪S.rightVec j, (K.gramOp ^ (σ / 2)) z⟫_ℝ) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm (hsq_z.mul_left _)
  have hnorm_sq : ‖(K.gramOp ^ (σ / 2)) z - filterOp S q hq hα (K ((K.gramOp ^ (σ / 2)) z))‖ ^ 2 ≤
      (c_σ * α ^ (γ * σ) * E) ^ 2 := by
    rw [norm_sq_sub_filterOp_apply S q hq hα hx_orth]
    calc ∑' j, ((1 - q α (S.sv j)) * ⟪S.rightVec j, (K.gramOp ^ (σ / 2)) z⟫_ℝ) ^ 2
        ≤ ∑' j, (c_σ * α ^ (γ * σ)) ^ 2 * ⟪S.rightVec j, z⟫_ℝ ^ 2 :=
          hsq_lhs.tsum_le_tsum hterm (hsq_z.mul_left _)
      _ = (c_σ * α ^ (γ * σ)) ^ 2 * ∑' j, ⟪S.rightVec j, z⟫_ℝ ^ 2 := tsum_mul_left
      _ ≤ (c_σ * α ^ (γ * σ)) ^ 2 * ‖z‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (orthonormal_tsum_inner_sq_le S.orthonormal_right z)
            (sq_nonneg _)
      _ ≤ (c_σ * α ^ (γ * σ)) ^ 2 * E ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg z) hzE 2) (sq_nonneg _)
      _ = (c_σ * α ^ (γ * σ) * E) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_sq

/-- Total error bound under Louis's conditions (`\label{eq:B1,eq:B2}`):
`‖x - R_α y^δ‖ ≤ c α^(-γ) δ + c_σ α^(γ σ) E`. -/
theorem filterOp_error_le_of_bounds {K : X →L[ℝ] Y} (S : SingularSystem K)
    {q : ℝ → ℝ → ℝ} (hq : IsFilterFunction q S.sv) {α σ E δ c c_σ γ : ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hE : 0 < E) (hc : 0 ≤ c) (hc_σ : 0 ≤ c_σ)
    (hB1 : ∀ j, |q α (S.sv j) / S.sv j| ≤ c * α ^ (-γ))
    (hB2 : ∀ j, |(1 - q α (S.sv j)) * S.sv j ^ σ| ≤ c_σ * α ^ (γ * σ))
    {x : X} {yδ : Y} (hx : InSourceSet K σ E x) (hnoise : ‖K x - yδ‖ ≤ δ) :
    ‖x - filterOp S q hq hα yδ‖ ≤ c * α ^ (-γ) * δ + c_σ * α ^ (γ * σ) * E := by
  rw [sub_filterOp_noisy_eq S q hq hα x (K x) yδ]
  have hbias := filterOp_bias_norm_le_of_bound S hq hα hσ hE hc_σ hB2 hx
  have hR_norm : ‖filterOp S q hq hα‖ ≤ c * α ^ (-γ) := by
    rw [opNorm_filterOp_eq]
    exact ciSup_le hB1
  have hnoise_term : ‖filterOp S q hq hα (K x - yδ)‖ ≤ c * α ^ (-γ) * δ :=
    ((filterOp S q hq hα).le_opNorm (K x - yδ)).trans
      (mul_le_mul hR_norm hnoise (norm_nonneg _) (by positivity))
  exact (norm_add_le _ _).trans ((add_le_add hbias hnoise_term).trans_eq (add_comm _ _))

/-- **Louis's Optimal-Order Theorem (`\label{eq:B1,eq:B2}`)**:
if `q` satisfies (B1) and (B2) with exponents `-γ` and `γ σ` (`γ > 0`, `σ > 0`), then choosing
`α(δ) = c_hat * (δ / E) ^ (1 / (γ * (σ + 1)))` (`c_hat > 0`) yields optimal order
`O(δ^(σ/(σ+1)) E^(1/(σ+1)))` on `X_{σ, E}`. -/
theorem isOptimalOrder_of_filter_bounds {K : X →L[ℝ] Y} (S : SingularSystem K)
    {q : ℝ → ℝ → ℝ} (hq : IsFilterFunction q S.sv) {σ E c c_σ γ c_hat : ℝ}
    (hσ : 0 < σ) (hE : 0 < E) (hc : 0 ≤ c) (hc_σ : 0 ≤ c_σ) (hγ : 0 < γ) (hchat : 0 < c_hat)
    (hB1 : ∀ {α : ℝ}, 0 < α → ∀ j, |q α (S.sv j) / S.sv j| ≤ c * α ^ (-γ))
    (hB2 : ∀ {α : ℝ}, 0 < α → ∀ j, |(1 - q α (S.sv j)) * S.sv j ^ σ| ≤ c_σ * α ^ (γ * σ)) :
    IsOptimalOrder K σ E
      (fun α ↦ if hα : 0 < α then filterOp S q hq hα else 0)
      (fun δ ↦ c_hat * (δ / E) ^ (1 / (γ * (σ + 1)))) := by
  refine ⟨c * c_hat ^ (-γ) + c_σ * c_hat ^ (γ * σ), by positivity, ?_⟩
  intro δ hδ hα x yδ hx hnoise
  dsimp only at hα ⊢
  simp only [hα, ↓reduceDIte]
  have herr := filterOp_error_le_of_bounds S hq hα hσ hE hc hc_σ (hB1 hα) (hB2 hα) hx hnoise
  let α : ℝ := c_hat * (δ / E) ^ (1 / (γ * (σ + 1)))
  have hα_eq : α = c_hat * (δ / E) ^ (1 / (γ * (σ + 1))) := rfl
  have hterm1 : α ^ (-γ) * δ = c_hat ^ (-γ) * δ ^ (σ / (σ + 1)) * E ^ (1 / (σ + 1)) := by
    rw [hα_eq, Real.mul_rpow hchat.le (Real.rpow_nonneg (div_nonneg hδ.le hE.le) _),
      ← Real.rpow_mul (div_nonneg hδ.le hE.le),
      show (1 / (γ * (σ + 1))) * (-γ) = -(1 / (σ + 1)) by field_simp,
      Real.div_rpow hδ.le hE.le, div_eq_mul_inv,
      ← Real.rpow_neg hE.le, neg_neg]
    have hδ1 : δ ^ (-(1 / (σ + 1))) * δ = δ ^ (σ / (σ + 1)) := by
      conv_lhs => rhs; rw [← Real.rpow_one δ]
      rw [← Real.rpow_add hδ]
      congr 1; field_simp; ring
    calc c_hat ^ (-γ) * (δ ^ (-(1 / (σ + 1))) * E ^ (1 / (σ + 1))) * δ
        = c_hat ^ (-γ) * (δ ^ (-(1 / (σ + 1))) * δ) * E ^ (1 / (σ + 1)) := by ring
      _ = c_hat ^ (-γ) * δ ^ (σ / (σ + 1)) * E ^ (1 / (σ + 1)) := by rw [hδ1]
  have hterm2 : α ^ (γ * σ) * E = c_hat ^ (γ * σ) * δ ^ (σ / (σ + 1)) * E ^ (1 / (σ + 1)) := by
    rw [hα_eq, Real.mul_rpow hchat.le (Real.rpow_nonneg (div_nonneg hδ.le hE.le) _),
      ← Real.rpow_mul (div_nonneg hδ.le hE.le),
      show (1 / (γ * (σ + 1))) * (γ * σ) = σ / (σ + 1) by field_simp,
      Real.div_rpow hδ.le hE.le, div_eq_mul_inv, ← Real.rpow_neg hE.le]
    have hE1 : E ^ (-(σ / (σ + 1))) * E = E ^ (1 / (σ + 1)) := by
      conv_lhs => rhs; rw [← Real.rpow_one E]
      rw [← Real.rpow_add hE]
      congr 1; field_simp; ring
    calc c_hat ^ (γ * σ) * (δ ^ (σ / (σ + 1)) * E ^ (-(σ / (σ + 1)))) * E
        = c_hat ^ (γ * σ) * δ ^ (σ / (σ + 1)) * (E ^ (-(σ / (σ + 1))) * E) := by ring
      _ = c_hat ^ (γ * σ) * δ ^ (σ / (σ + 1)) * E ^ (1 / (σ + 1)) := by rw [hE1]
  calc ‖x - filterOp S q hq hα yδ‖
      ≤ c * (α ^ (-γ) * δ) + c_σ * (α ^ (γ * σ) * E) := by linarith
    _ = (c * c_hat ^ (-γ) + c_σ * c_hat ^ (γ * σ)) * δ ^ (σ / (σ + 1)) * E ^ (1 / (σ + 1)) := by
        rw [hterm1, hterm2]; ring

/-- Closed-form optimal constant when `c_hat = (c / (σ * c_σ)) ^ (1 / (γ * (σ + 1)))`
(`\label{eq:B1,eq:B2}`). -/
theorem louis_optimal_const_eq {σ c c_σ γ : ℝ} (hσ : 0 < σ) (hc : 0 < c) (hc_σ : 0 < c_σ)
    (hγ : 0 < γ) :
    let c_hat := (c / (σ * c_σ)) ^ (1 / (γ * (σ + 1)))
    c * c_hat ^ (-γ) + c_σ * c_hat ^ (γ * σ) =
      (σ + 1) * σ ^ (-(σ / (σ + 1))) * c ^ (σ / (σ + 1)) * c_σ ^ (1 / (σ + 1)) := by
  intro c_hat
  have h1 : c_hat ^ (-γ) =
      c ^ (-(1 / (σ + 1))) * σ ^ (1 / (σ + 1)) * c_σ ^ (1 / (σ + 1)) := by
    dsimp only [c_hat]
    rw [← Real.rpow_mul (by positivity),
      show (1 / (γ * (σ + 1))) * (-γ) = -(1 / (σ + 1)) by field_simp,
      Real.div_rpow hc.le (by positivity), div_eq_mul_inv,
      ← Real.rpow_neg (by positivity), neg_neg, Real.mul_rpow hσ.le hc_σ.le]
    ring
  have h2 : c_hat ^ (γ * σ) =
      c ^ (σ / (σ + 1)) * σ ^ (-(σ / (σ + 1))) * c_σ ^ (-(σ / (σ + 1))) := by
    dsimp only [c_hat]
    rw [← Real.rpow_mul (by positivity),
      show (1 / (γ * (σ + 1))) * (γ * σ) = σ / (σ + 1) by field_simp,
      Real.div_rpow hc.le (by positivity), div_eq_mul_inv,
      ← Real.rpow_neg (by positivity), Real.mul_rpow hσ.le hc_σ.le]
    ring
  have hc_pow : c * c ^ (-(1 / (σ + 1))) = c ^ (σ / (σ + 1)) := by
    conv_lhs => lhs; rw [← Real.rpow_one c]
    rw [← Real.rpow_add hc]; congr 1; field_simp; ring
  have hcσ_pow : c_σ * c_σ ^ (-(σ / (σ + 1))) = c_σ ^ (1 / (σ + 1)) := by
    conv_lhs => lhs; rw [← Real.rpow_one c_σ]
    rw [← Real.rpow_add hc_σ]; congr 1; field_simp; ring
  have hσ_pow : σ ^ (1 / (σ + 1)) = σ * σ ^ (-(σ / (σ + 1))) := by
    conv_rhs => lhs; rw [← Real.rpow_one σ]
    rw [← Real.rpow_add hσ]; congr 1; field_simp; ring
  rw [h1, h2]
  calc c * (c ^ (-(1 / (σ + 1))) * σ ^ (1 / (σ + 1)) * c_σ ^ (1 / (σ + 1))) +
        c_σ * (c ^ (σ / (σ + 1)) * σ ^ (-(σ / (σ + 1))) * c_σ ^ (-(σ / (σ + 1))))
      = (c * c ^ (-(1 / (σ + 1)))) * σ ^ (1 / (σ + 1)) * c_σ ^ (1 / (σ + 1)) +
        c ^ (σ / (σ + 1)) * σ ^ (-(σ / (σ + 1))) * (c_σ * c_σ ^ (-(σ / (σ + 1)))) := by ring
    _ = c ^ (σ / (σ + 1)) * (σ * σ ^ (-(σ / (σ + 1)))) * c_σ ^ (1 / (σ + 1)) +
        c ^ (σ / (σ + 1)) * σ ^ (-(σ / (σ + 1))) * c_σ ^ (1 / (σ + 1)) := by
        rw [hc_pow, hcσ_pow, hσ_pow]
    _ = (σ + 1) * σ ^ (-(σ / (σ + 1))) * c ^ (σ / (σ + 1)) * c_σ ^ (1 / (σ + 1)) := by ring

end OptimalOrderTheorem

/-! ### Power Comparison Bounds on `[0, 1]` -/

section PowerBounds

/-- Upper comparison `1 - t ^ r ≤ max 1 r * (1 - t)` for `0 ≤ t ≤ 1` and `0 < r`. -/
theorem one_sub_rpow_le_max_mul {t r : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hr : 0 < r) :
    1 - t ^ r ≤ max 1 r * (1 - t) := by
  by_cases hr1 : 1 ≤ r
  · rw [max_eq_right hr1]
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · rw [Real.zero_rpow hr.ne']; linarith
    have hcont : ContinuousOn (fun s : ℝ ↦ r * s ^ (r - 1)) (Set.uIcc t 1) :=
      continuousOn_const.mul
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (sub_nonneg.mpr hr1))
    have hftc : (1 : ℝ) ^ r - t ^ r = (∫ s in t..1, r * s ^ (r - 1)) := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ s ^ r)
        (fun s _ ↦ Real.hasDerivAt_rpow_const (Or.inr hr1)) hcont.intervalIntegrable).symm
    have hint_le : (∫ s in t..1, r * s ^ (r - 1)) ≤ (∫ _s in t..1, r) := by
      refine intervalIntegral.integral_mono_on ht1
        hcont.intervalIntegrable intervalIntegrable_const fun s hs ↦ ?_
      have hs_le : s ^ (r - 1) ≤ 1 :=
        Real.rpow_le_one (ht0.trans hs.1) hs.2 (sub_nonneg.mpr hr1)
      calc r * s ^ (r - 1) ≤ r * 1 := mul_le_mul_of_nonneg_left hs_le hr.le
        _ = r := mul_one r
    rw [Real.one_rpow] at hftc
    rw [← hftc, intervalIntegral.integral_const, smul_eq_mul] at hint_le
    linarith
  · push Not at hr1
    rw [max_eq_left hr1.le, one_mul]
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · rw [Real.zero_rpow hr.ne']
    have h1 : t ^ (1 : ℝ) ≤ t ^ r := Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 hr1.le
    rw [Real.rpow_one] at h1
    linarith

/-- Lower comparison `min 1 r * (1 - t) ≤ 1 - t ^ r` for `0 ≤ t ≤ 1` and `0 < r`. -/
theorem min_mul_le_one_sub_rpow {t r : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hr : 0 < r) :
    min 1 r * (1 - t) ≤ 1 - t ^ r := by
  by_cases hr1 : 1 ≤ r
  · rw [min_eq_left hr1, one_mul]
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · rw [Real.zero_rpow hr.ne']
    have h1 : t ^ r ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 hr1
    rw [Real.rpow_one] at h1
    linarith
  · push Not at hr1
    rw [min_eq_right hr1.le]
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · rw [Real.zero_rpow hr.ne']; linarith
    have hcont : ContinuousOn (fun s : ℝ ↦ r * s ^ (r - 1)) (Set.uIcc t 1) :=
      continuousOn_const.mul
        (continuousOn_id.rpow_const fun s hs ↦ by
          rw [Set.uIcc_of_le ht1] at hs
          exact Or.inl (ht_pos.trans_le hs.1).ne')
    have hftc : (1 : ℝ) ^ r - t ^ r = (∫ s in t..1, r * s ^ (r - 1)) := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ s ^ r)
        (fun s hs ↦ by
          rw [Set.uIcc_of_le ht1] at hs
          exact Real.hasDerivAt_rpow_const (Or.inl (ht_pos.trans_le hs.1).ne'))
        hcont.intervalIntegrable).symm
    have hint_ge : (∫ _s in t..1, r) ≤ (∫ s in t..1, r * s ^ (r - 1)) := by
      refine intervalIntegral.integral_mono_on ht1
        intervalIntegrable_const hcont.intervalIntegrable fun s hs ↦ ?_
      have hs_pos : 0 < s := ht_pos.trans_le hs.1
      have hs_ge : (1 : ℝ) ≤ s ^ (r - 1) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hs_pos hs.2 (sub_nonpos.mpr hr1.le)
      calc r = r * 1 := (mul_one r).symm
        _ ≤ r * s ^ (r - 1) := mul_le_mul_of_nonneg_left hs_ge hr.le
    rw [Real.one_rpow] at hftc
    rw [← hftc, intervalIntegral.integral_const, smul_eq_mul] at hint_ge
    linarith

end PowerBounds

end Papers.arxiv_2504_00209
