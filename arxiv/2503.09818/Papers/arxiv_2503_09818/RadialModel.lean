module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negar Mohammadnejad, "Positive singular
   solutions of a certain elliptic PDE", arXiv:2503.09818, https://arxiv.org/abs/2503.09818,
   DOI: https://doi.org/10.1016/j.jmaa.2025.130033. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09818.Defs
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Explicit Radial Model Family, Linearized Decoupling, and Weak Superharmonic Positivity

This file establishes the analytic properties of the explicit one-parameter family of radial
singular solutions `radialModel N p t` on `B_1 \ {0} ⊂ ℝ^N`, its linearized drift decoupling
into the scalar operators `L_t^±`, its asymptotic behavior near the origin and as `t → ∞`, and
the annular harmonic barrier principle proving strict positivity of weak superharmonic functions
on `B_1 \ {0}`.

## Main declarations

* **Radial calculus on punctured domains** (reusable across `RadialModes.lean`):
  `Papers.arxiv_2503_09818.contDiffOn_comp_norm_compl_zero`,
  `Papers.arxiv_2503_09818.contDiffOn_comp_norm_puncturedBall`,
  `Papers.arxiv_2503_09818.gradient_comp_norm_of_ne`,
  `Papers.arxiv_2503_09818.inner_gradient_comp_norm_of_ne`,
  `Papers.arxiv_2503_09818.norm_gradient_comp_norm_of_ne`,
  `Papers.arxiv_2503_09818.neg_laplacian_comp_norm_of_ne`,
  `Papers.arxiv_2503_09818.gradient_comp_norm_of_mem_puncturedBall`,
  `Papers.arxiv_2503_09818.inner_gradient_comp_norm_of_mem_puncturedBall`,
  `Papers.arxiv_2503_09818.norm_gradient_comp_norm_of_mem_puncturedBall`,
  `Papers.arxiv_2503_09818.neg_laplacian_comp_norm_of_mem_puncturedBall`.
* **Profile and radial model solution**:
  `Papers.arxiv_2503_09818.hasDerivAt_radialModelProfile`,
  `Papers.arxiv_2503_09818.deriv_radialModelProfile`,
  `Papers.arxiv_2503_09818.deriv_deriv_radialModelProfile`,
  `Papers.arxiv_2503_09818.radialModelProfile_ode`,
  `Papers.arxiv_2503_09818.contDiffOn_radialModelProfile`,
  `Papers.arxiv_2503_09818.strictAntiOn_radialModelProfile`,
  `Papers.arxiv_2503_09818.radialModelProfile_pos`,
  `Papers.arxiv_2503_09818.contDiffOn_radialModel_compl_zero`,
  `Papers.arxiv_2503_09818.contDiffOn_radialModel`,
  `Papers.arxiv_2503_09818.continuousOn_radialModel_puncturedClosedBall`,
  `Papers.arxiv_2503_09818.radialModel_pos`,
  `Papers.arxiv_2503_09818.gradient_radialModel`,
  `Papers.arxiv_2503_09818.norm_gradient_radialModel`,
  `Papers.arxiv_2503_09818.neg_laplacian_radialModel`,
  `Papers.arxiv_2503_09818.radialModel_solves_scalar_pde`,
  `Papers.arxiv_2503_09818.radialModel_solvesMainSystem_zero`.
* **Linearized drift identity and `L_t^±` decoupling**:
  `Papers.arxiv_2503_09818.inner_gradient_radialModel_drift`,
  `Papers.arxiv_2503_09818.solvesLinearSystem_of_solvesLt`,
  `Papers.arxiv_2503_09818.solvesLinearSystem_iff_solvesLt`.
* **Origin and large-`t` asymptotics**:
  `Papers.arxiv_2503_09818.rpow_mul_deriv_radialModelProfile`,
  `Papers.arxiv_2503_09818.tendsto_rpow_mul_deriv_radialModelProfile`,
  `Papers.arxiv_2503_09818.tendsto_rpow_mul_radialModelProfile`,
  `Papers.arxiv_2503_09818.exists_tendsto_rpow_mul_radialModelProfile`,
  `Papers.arxiv_2503_09818.tendsto_radialModel_atTop`,
  `Papers.arxiv_2503_09818.rpow_mul_norm_gradient_radialModel`,
  `Papers.arxiv_2503_09818.rpow_mul_norm_gradient_radialModel_le`,
  `Papers.arxiv_2503_09818.rpow_mul_abs_deriv_radialModelProfile_le_min`,
  `Papers.arxiv_2503_09818.norm_gradient_radialModel_le_of_le_norm`,
  `Papers.arxiv_2503_09818.abs_radialModel_le_of_mem_Icc_norm`,
  `Papers.arxiv_2503_09818.tendstoUniformlyOn_radialModel_zero`,
  `Papers.arxiv_2503_09818.tendstoUniformlyOn_gradient_radialModel_zero`,
  `Papers.arxiv_2503_09818.exists_near_origin_lower_bound_radialModelProfile`.
* **Weak superharmonic strict positivity**:
  `Papers.arxiv_2503_09818.subharmonicOn_neg_of_solvesNegLaplacianOn`,
  `Papers.arxiv_2503_09818.pos_on_puncturedBall_of_weak_superharmonic`.

## Source correspondence

* Example 1.2:
  `radialModelProfile_ode`, `radialModel_solves_scalar_pde`,
  `radialModel_solvesMainSystem_zero`.
* Linearized system decoupling: `inner_gradient_radialModel_drift`,
  `solvesLinearSystem_of_solvesLt`,
  `solvesLinearSystem_iff_solvesLt`.
* Radial model asymptotics (`\label{asymp_1}` and Section 3.2):
  `tendsto_rpow_mul_deriv_radialModelProfile`, `tendsto_rpow_mul_radialModelProfile`,
  `exists_tendsto_rpow_mul_radialModelProfile`, `tendsto_radialModel_atTop`,
  `rpow_mul_abs_deriv_radialModelProfile_le_min`, `abs_radialModel_le_of_mem_Icc_norm`,
  `norm_gradient_radialModel_le_of_le_norm`, `exists_near_origin_lower_bound_radialModelProfile`.
* Strict positivity of weak superharmonic solutions on `B_1 \ {0}` (Section 3.3):
  `pos_on_puncturedBall_of_weak_superharmonic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_09818

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Convolution Distributions Gradient RealInnerProductSpace

/-! ### 1. Calculus of Radial Functions on Punctured Domains -/

section RadialCalculus

/-- If `g : ℝ → ℝ` is `C^n` on `(0, ∞)`, then `y ↦ g ‖y‖` is `C^n` on `{0}ᶜ` in `ℝ^N`. -/
theorem contDiffOn_comp_norm_compl_zero {N : ℕ} {n : WithTop ℕ∞} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ n g (Ioi 0)) :
    ContDiffOn ℝ n (fun y : EuclideanSpace ℝ (Fin N) ↦ g ‖y‖) ({0}ᶜ) := by
  intro y hy
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hg_at : ContDiffAt ℝ n g ‖y‖ := hg.contDiffAt (isOpen_Ioi.mem_nhds hy_pos)
  exact (hg_at.comp y (contDiffAt_norm ℝ hy)).contDiffWithinAt

/-- If `g : ℝ → ℝ` is `C^n` on `(0, R)`, then `y ↦ g ‖y‖` is `C^n` on `puncturedBall N R`. -/
theorem contDiffOn_comp_norm_puncturedBall {N : ℕ} {R : ℝ} {n : WithTop ℕ∞} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ n g (Ioo 0 R)) :
    ContDiffOn ℝ n (fun y : EuclideanSpace ℝ (Fin N) ↦ g ‖y‖) (puncturedBall N R) := by
  intro y hy
  obtain ⟨hyR, hy0⟩ := mem_puncturedBall_iff.mp hy
  have hy_mem : ‖y‖ ∈ Ioo 0 R := ⟨norm_pos_iff.mpr hy0, hyR⟩
  have hg_at : ContDiffAt ℝ n g ‖y‖ := hg.contDiffAt (isOpen_Ioo.mem_nhds hy_mem)
  exact (hg_at.comp y (contDiffAt_norm ℝ hy0)).contDiffWithinAt

private lemma hasGradientAt_comp_norm_of_differentiableAt {N : ℕ} {g : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hg : DifferentiableAt ℝ g ‖x‖) (hx : x ≠ 0) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin N) ↦ g ‖y‖) ((deriv g ‖x‖ / ‖x‖) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd := hg.hasDerivAt.comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_of_ne hx)
  refine hd.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, toDual_apply_apply,
    inner_smul_left, RCLike.conj_to_real, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Away from the origin, the gradient of a `C¹` radial function `y ↦ g ‖y‖` is
`(g'(‖x‖) / ‖x‖) • x`. -/
theorem gradient_comp_norm_of_ne {N : ℕ} {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ioi 0))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ∇ (fun y : EuclideanSpace ℝ (Fin N) ↦ g ‖y‖) x = (deriv g ‖x‖ / ‖x‖) • x := by
  have hg_diff : DifferentiableAt ℝ g ‖x‖ :=
    (hg.contDiffAt (isOpen_Ioi.mem_nhds (norm_pos_iff.mpr hx))).differentiableAt one_ne_zero
  exact (hasGradientAt_comp_norm_of_differentiableAt hg_diff hx).gradient

/-- Away from the origin, the radial directional derivative `⟪x, ∇(g ∘ ‖·‖)(x)⟫` equals
`‖x‖ * g'(‖x‖)`. -/
theorem inner_gradient_comp_norm_of_ne {N : ℕ} {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ioi 0))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ⟪x, ∇ (fun y : EuclideanSpace ℝ (Fin N) ↦ g ‖y‖) x⟫_ℝ = ‖x‖ * deriv g ‖x‖ := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [gradient_comp_norm_of_ne hg hx, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp

/-- Away from the origin, the norm of the gradient of `y ↦ g ‖y‖` equals `|g'(‖x‖)|`. -/
theorem norm_gradient_comp_norm_of_ne {N : ℕ} {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ioi 0))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ‖∇ (fun y : EuclideanSpace ℝ (Fin N) ↦ g ‖y‖) x‖ = |deriv g ‖x‖| := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [gradient_comp_norm_of_ne hg hx, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos hnorm, div_mul_cancel₀ _ hnorm.ne']

/-- Away from the origin, the negative Laplacian of a `C²` radial function `y ↦ g ‖y‖` on `ℝ^N` is
`-g''(‖x‖) - ((N - 1) / ‖x‖) * g'(‖x‖)`. -/
theorem neg_laplacian_comp_norm_of_ne {N : ℕ} {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ioi 0))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    -Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ g ‖y‖) x =
      -deriv (deriv g) ‖x‖ - ((N : ℝ) - 1) / ‖x‖ * deriv g ‖x‖ := by
  have hg_at : ContDiffAt ℝ 2 g ‖x‖ :=
    hg.contDiffAt (isOpen_Ioi.mem_nhds (norm_pos_iff.mpr hx))
  rw [hg_at.laplacian_comp_norm hx, finrank_euclideanSpace_fin]
  ring

/-- On `puncturedBall N R`, the gradient of a `C¹` radial function `y ↦ g ‖y‖` is
`(g'(‖x‖) / ‖x‖) • x`. -/
theorem gradient_comp_norm_of_mem_puncturedBall {N : ℕ} {R : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Ioo 0 R)) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ puncturedBall N R) :
    ∇ (fun y : EuclideanSpace ℝ (Fin N) ↦ g ‖y‖) x = (deriv g ‖x‖ / ‖x‖) • x := by
  obtain ⟨hxR, hx0⟩ := mem_puncturedBall_iff.mp hx
  have hg_diff : DifferentiableAt ℝ g ‖x‖ :=
    (hg.contDiffAt (isOpen_Ioo.mem_nhds ⟨norm_pos_iff.mpr hx0, hxR⟩)).differentiableAt one_ne_zero
  exact (hasGradientAt_comp_norm_of_differentiableAt hg_diff hx0).gradient

/-- On `puncturedBall N R`, `⟪x, ∇(g ∘ ‖·‖)(x)⟫ = ‖x‖ * g'(‖x‖)`. -/
theorem inner_gradient_comp_norm_of_mem_puncturedBall {N : ℕ} {R : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Ioo 0 R)) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ puncturedBall N R) :
    ⟪x, ∇ (fun y : EuclideanSpace ℝ (Fin N) ↦ g ‖y‖) x⟫_ℝ = ‖x‖ * deriv g ‖x‖ := by
  have hx0 : x ≠ 0 := (mem_puncturedBall_iff.mp hx).2
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  rw [gradient_comp_norm_of_mem_puncturedBall hg hx, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp

/-- On `puncturedBall N R`, `‖∇(g ∘ ‖·‖)(x)‖ = |g'(‖x‖)|`. -/
theorem norm_gradient_comp_norm_of_mem_puncturedBall {N : ℕ} {R : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Ioo 0 R)) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ puncturedBall N R) :
    ‖∇ (fun y : EuclideanSpace ℝ (Fin N) ↦ g ‖y‖) x‖ = |deriv g ‖x‖| := by
  have hx0 : x ≠ 0 := (mem_puncturedBall_iff.mp hx).2
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  rw [gradient_comp_norm_of_mem_puncturedBall hg hx, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos hnorm, div_mul_cancel₀ _ hnorm.ne']

/-- On `puncturedBall N R`, `-Δ(g ∘ ‖·‖)(x) = -g''(‖x‖) - ((N - 1) / ‖x‖) * g'(‖x‖)`. -/
theorem neg_laplacian_comp_norm_of_mem_puncturedBall {N : ℕ} {R : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Ioo 0 R)) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ puncturedBall N R) :
    -Δ (fun y : EuclideanSpace ℝ (Fin N) ↦ g ‖y‖) x =
      -deriv (deriv g) ‖x‖ - ((N : ℝ) - 1) / ‖x‖ * deriv g ‖x‖ := by
  obtain ⟨hxR, hx0⟩ := mem_puncturedBall_iff.mp hx
  have hg_at : ContDiffAt ℝ 2 g ‖x‖ :=
    hg.contDiffAt (isOpen_Ioo.mem_nhds ⟨norm_pos_iff.mpr hx0, hxR⟩)
  rw [hg_at.laplacian_comp_norm hx0, finrank_euclideanSpace_fin]
  ring

end RadialCalculus

/-! ### 2. The Radial Model Profile and Example 1.2 -/

section RadialModelPDE

private noncomputable def radialModelIntegrand (N : ℕ) (p t y : ℝ) : ℝ :=
  ((t * y ^ xiParam N p + betaParam N p * y) ^ (1 / (p - 1)))⁻¹

private lemma radialModel_base_pos {N : ℕ} {p t y : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (hy : 0 < y) :
    0 < t * y ^ xiParam N p + betaParam N p * y := by
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  have h1 : 0 ≤ t * y ^ xiParam N p := mul_nonneg ht (Real.rpow_nonneg hy.le _)
  linarith [mul_pos hβ hy]

private lemma radialModelIntegrand_pos {N : ℕ} {p t y : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (hy : 0 < y) :
    0 < radialModelIntegrand N p t y :=
  inv_pos.mpr (Real.rpow_pos_of_pos (radialModel_base_pos hN hp_lo ht hy) _)

private lemma radialModelIntegrand_eq_rpow {N : ℕ} {p t y : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (hy : 0 < y) :
    radialModelIntegrand N p t y =
      (t * y ^ xiParam N p + betaParam N p * y) ^ (-(1 / (p - 1))) := by
  rw [radialModelIntegrand, Real.rpow_neg (radialModel_base_pos hN hp_lo ht hy).le]

private lemma contDiffAt_radialModelIntegrand {N : ℕ} {p t y : ℝ} {n : WithTop ℕ∞}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (hy : 0 < y) :
    ContDiffAt ℝ n (radialModelIntegrand N p t) y := by
  have hbase_pos : 0 < t * y ^ xiParam N p + betaParam N p * y :=
    radialModel_base_pos hN hp_lo ht hy
  have hpow_pos : 0 < (t * y ^ xiParam N p + betaParam N p * y) ^ (1 / (p - 1)) :=
    Real.rpow_pos_of_pos hbase_pos _
  have hbase_cd : ContDiffAt ℝ n (fun z : ℝ ↦ t * z ^ xiParam N p + betaParam N p * z) y :=
    (contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne hy.ne')).add
      (contDiffAt_const.mul contDiffAt_id)
  exact (hbase_cd.rpow_const_of_ne hbase_pos.ne').inv hpow_pos.ne'

private lemma continuousOn_radialModelIntegrand {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) :
    ContinuousOn (radialModelIntegrand N p t) (Ioi 0) := fun _ hy ↦
  (contDiffAt_radialModelIntegrand (n := 0) hN hp_lo ht hy).continuousAt.continuousWithinAt

/-- At every `r > 0`, `radialModelProfile N p t` has derivative
`-((t * r ^ xiParam N p + betaParam N p * r) ^ (1 / (p - 1)))⁻¹`. -/
theorem hasDerivAt_radialModelProfile {N : ℕ} {p t r : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (hr : 0 < r) :
    HasDerivAt (radialModelProfile N p t)
      (-((t * r ^ xiParam N p + betaParam N p * r) ^ (1 / (p - 1)))⁻¹) r := by
  have huIcc : uIcc r 1 ⊆ Ioi (0 : ℝ) := fun y hy ↦
    lt_of_lt_of_le (lt_min hr zero_lt_one) hy.1
  have hint : IntervalIntegrable (radialModelIntegrand N p t) volume r 1 :=
    ((continuousOn_radialModelIntegrand hN hp_lo ht).mono huIcc).intervalIntegrable
  have hcont : ContinuousAt (radialModelIntegrand N p t) r :=
    (contDiffAt_radialModelIntegrand (n := 0) hN hp_lo ht hr).continuousAt
  have hmeas : StronglyMeasurableAtFilter (radialModelIntegrand N p t) (𝓝 r) volume :=
    ⟨Ioi 0, isOpen_Ioi.mem_nhds hr,
      (continuousOn_radialModelIntegrand hN hp_lo ht).aestronglyMeasurable measurableSet_Ioi⟩
  have hd := intervalIntegral.integral_hasDerivAt_left hint hmeas hcont
  simpa only [← radialModelProfile_def, radialModelIntegrand] using hd

/-- Exact first derivative of `radialModelProfile N p t` on `(0, ∞)`. -/
theorem deriv_radialModelProfile {N : ℕ} {p t r : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (hr : 0 < r) :
    deriv (radialModelProfile N p t) r =
      -((t * r ^ xiParam N p + betaParam N p * r) ^ (1 / (p - 1)))⁻¹ :=
  (hasDerivAt_radialModelProfile hN hp_lo ht hr).deriv

/-- The radial profile `radialModelProfile N p t` is `C²` on `(0, ∞)`. -/
theorem contDiffOn_radialModelProfile {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) :
    ContDiffOn ℝ 2 (radialModelProfile N p t) (Ioi 0) := by
  refine ContDiffOn.of_le ?_ (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun r hr ↦
      (hasDerivAt_radialModelProfile hN hp_lo ht
        (mem_Ioi.mp hr)).differentiableAt.differentiableWithinAt, ?_⟩
  refine ContDiffOn.congr (f := fun r ↦ -radialModelIntegrand N p t r) ?_ fun r hr ↦
    deriv_radialModelProfile hN hp_lo ht (mem_Ioi.mp hr)
  exact ContDiffOn.neg fun r hr ↦
    (contDiffAt_radialModelIntegrand (n := ∞) hN hp_lo ht (mem_Ioi.mp hr)).contDiffWithinAt

/-- The radial profile `radialModelProfile N p t` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_radialModelProfile {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) :
    StrictAntiOn (radialModelProfile N p t) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (contDiffOn_radialModelProfile hN hp_lo ht).continuousOn fun r hr ↦ ?_
  rw [interior_Ioi] at hr
  rw [deriv_radialModelProfile hN hp_lo ht hr]
  exact neg_lt_zero.mpr (radialModelIntegrand_pos hN hp_lo ht hr)

/-- On `(0, 1)`, `radialModelProfile N p t` is strictly positive. -/
theorem radialModelProfile_pos {N : ℕ} {p t r : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (hr0 : 0 < r) (hr1 : r < 1) :
    0 < radialModelProfile N p t r := by
  simpa only [radialModelProfile_one] using
    strictAntiOn_radialModelProfile hN hp_lo ht hr0 (zero_lt_one : (0 : ℝ) < 1) hr1

/-- Exact second derivative of `radialModelProfile N p t` at `r > 0`. -/
theorem deriv_deriv_radialModelProfile {N : ℕ} {p t r : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (hr : 0 < r) :
    deriv (deriv (radialModelProfile N p t)) r =
      (1 / (p - 1)) * (t * r ^ xiParam N p + betaParam N p * r) ^ (-p / (p - 1)) *
        (t * xiParam N p * r ^ (xiParam N p - 1) + betaParam N p) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr (one_lt_p_of_div_lt hN hp_lo)
  have hev : deriv (radialModelProfile N p t) =ᶠ[𝓝 r]
      fun y ↦ -((t * y ^ xiParam N p + betaParam N p * y) ^ (-(1 / (p - 1)))) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with y hy
    rw [deriv_radialModelProfile hN hp_lo ht hy,
      ← radialModelIntegrand_eq_rpow hN hp_lo ht hy, radialModelIntegrand]
  have hbase_pos : 0 < t * r ^ xiParam N p + betaParam N p * r :=
    radialModel_base_pos hN hp_lo ht hr
  have hbase_d : HasDerivAt (fun y : ℝ ↦ t * y ^ xiParam N p + betaParam N p * y)
      (t * xiParam N p * r ^ (xiParam N p - 1) + betaParam N p) r := by
    have h1 := (Real.hasDerivAt_rpow_const (p := xiParam N p) (Or.inl hr.ne')).const_mul t
    have h2 := (hasDerivAt_id' r).const_mul (betaParam N p)
    exact ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by ring)
  have hrpow_d : HasDerivAt
      (fun y : ℝ ↦ -((t * y ^ xiParam N p + betaParam N p * y) ^ (-(1 / (p - 1)))))
      (-(-(1 / (p - 1)) * (t * r ^ xiParam N p + betaParam N p * r) ^ (-(1 / (p - 1)) - 1) *
        (t * xiParam N p * r ^ (xiParam N p - 1) + betaParam N p))) r :=
    (((Real.hasDerivAt_rpow_const (p := -(1 / (p - 1)))
      (Or.inl hbase_pos.ne')).comp r hbase_d).neg).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
  rw [hev.deriv_eq, hrpow_d.deriv]
  have hexp : -(1 / (p - 1)) - 1 = -p / (p - 1) := by
    have hp1' : p - 1 ≠ 0 := hp1.ne'
    field_simp
    ring
  rw [hexp]
  ring

/-- The radial profile `w = radialModelProfile N p t` solves the one-dimensional radial `p`-ikonal
ODE `-w''(r) - ((N - 1) / r) * w'(r) = |w'(r)| ^ p` for every `r > 0`. -/
theorem radialModelProfile_ode {N : ℕ} {p t r : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (hr : 0 < r) :
    -deriv (deriv (radialModelProfile N p t)) r -
        ((N : ℝ) - 1) / r * deriv (radialModelProfile N p t) r =
      |deriv (radialModelProfile N p t) r| ^ p := by
  have hp1 : 0 < p - 1 := sub_pos.mpr (one_lt_p_of_div_lt hN hp_lo)
  have hxi1 : 0 < xiParam N p - 1 := xiParam_sub_one_pos hN hp_lo
  set q := t * r ^ xiParam N p + betaParam N p * r
  have hq : 0 < q := radialModel_base_pos hN hp_lo ht hr
  have hr_xi : r ^ xiParam N p = r ^ (xiParam N p - 1) * r := by
    rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
  have hq_pow : q ^ (-(1 / (p - 1))) = q ^ (-p / (p - 1)) * q := by
    rw [← Real.rpow_add_one hq.ne']
    congr 1
    have hp1' : p - 1 ≠ 0 := hp1.ne'
    field_simp
    ring
  have habs_p : |deriv (radialModelProfile N p t) r| ^ p = q ^ (-p / (p - 1)) := by
    rw [deriv_radialModelProfile hN hp_lo ht hr, abs_neg]
    change |radialModelIntegrand N p t r| ^ p = q ^ (-p / (p - 1))
    rw [abs_of_pos (radialModelIntegrand_pos hN hp_lo ht hr),
      radialModelIntegrand_eq_rpow hN hp_lo ht hr, ← Real.rpow_mul hq.le]
    congr 1
    ring
  rw [habs_p, deriv_deriv_radialModelProfile hN hp_lo ht hr,
    deriv_radialModelProfile hN hp_lo ht hr]
  change -(1 / (p - 1) * q ^ (-p / (p - 1)) *
      (t * xiParam N p * r ^ (xiParam N p - 1) + betaParam N p)) -
      ((N : ℝ) - 1) / r * -radialModelIntegrand N p t r = q ^ (-p / (p - 1))
  rw [radialModelIntegrand_eq_rpow hN hp_lo ht hr, hq_pow]
  have hcoeff :
      -(1 / (p - 1)) * (t * xiParam N p * r ^ (xiParam N p - 1) + betaParam N p) +
        ((N : ℝ) - 1) / r * q = 1 := by
    have hq_div : ((N : ℝ) - 1) / r * q =
        ((N : ℝ) - 1) * (t * r ^ (xiParam N p - 1) + betaParam N p) := by
      dsimp only [q]
      rw [hr_xi]
      have hr' : r ≠ 0 := hr.ne'
      field_simp
    have hp1' : p - 1 ≠ 0 := hp1.ne'
    have hxi1' : xiParam N p - 1 ≠ 0 := hxi1.ne'
    rw [hq_div, betaParam_def]
    field_simp
    rw [xiParam_def]
    ring
  calc
    -(1 / (p - 1) * q ^ (-p / (p - 1)) *
        (t * xiParam N p * r ^ (xiParam N p - 1) + betaParam N p)) -
        ((N : ℝ) - 1) / r * -(q ^ (-p / (p - 1)) * q) =
      q ^ (-p / (p - 1)) *
        (-(1 / (p - 1)) * (t * xiParam N p * r ^ (xiParam N p - 1) + betaParam N p) +
          ((N : ℝ) - 1) / r * q) := by ring
    _ = q ^ (-p / (p - 1)) := by rw [hcoeff, mul_one]

private lemma radialModel_eq_fun {N : ℕ} (p t : ℝ) :
    radialModel N p t = fun y : EuclideanSpace ℝ (Fin N) ↦ radialModelProfile N p t ‖y‖ :=
  funext (radialModel_def N p t)

/-- `radialModel N p t` is `C²` on `{0}ᶜ`. -/
theorem contDiffOn_radialModel_compl_zero {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) :
    ContDiffOn ℝ 2 (radialModel N p t) ({0}ᶜ) := by
  rw [radialModel_eq_fun]
  exact contDiffOn_comp_norm_compl_zero (contDiffOn_radialModelProfile hN hp_lo ht)

/-- `radialModel N p t` is `C²` on `puncturedBall N 1`. -/
theorem contDiffOn_radialModel {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) :
    ContDiffOn ℝ 2 (radialModel N p t) (puncturedBall N 1) :=
  (contDiffOn_radialModel_compl_zero hN hp_lo ht).mono fun _ hx ↦
    (mem_puncturedBall_iff.mp hx).2

/-- `radialModel N p t` is continuous on `puncturedClosedBall N 1`. -/
theorem continuousOn_radialModel_puncturedClosedBall {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) :
    ContinuousOn (radialModel N p t) (puncturedClosedBall N 1) :=
  (contDiffOn_radialModel_compl_zero hN hp_lo ht).continuousOn.mono fun _ hx ↦
    (mem_puncturedClosedBall_iff.mp hx).2

/-- `radialModel N p t` is strictly positive at every point of `puncturedBall N 1`. -/
theorem radialModel_pos {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ puncturedBall N 1) :
    0 < radialModel N p t x := by
  obtain ⟨hx1, hx0⟩ := mem_puncturedBall_iff.mp hx
  rw [radialModel_def]
  exact radialModelProfile_pos hN hp_lo ht (norm_pos_iff.mpr hx0) hx1

/-- Explicit gradient formula for `radialModel N p t` away from the origin. -/
theorem gradient_radialModel {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ∇ (radialModel N p t) x =
      -(((t * ‖x‖ ^ xiParam N p + betaParam N p * ‖x‖) ^ (1 / (p - 1)))⁻¹ / ‖x‖) • x := by
  have hg1 : ContDiffOn ℝ 1 (radialModelProfile N p t) (Ioi 0) :=
    (contDiffOn_radialModelProfile hN hp_lo ht).of_le one_le_two
  rw [radialModel_eq_fun, gradient_comp_norm_of_ne hg1 hx,
    deriv_radialModelProfile hN hp_lo ht (norm_pos_iff.mpr hx), neg_div, neg_smul]

/-- Explicit norm of the gradient of `radialModel N p t` away from the origin. -/
theorem norm_gradient_radialModel {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ‖∇ (radialModel N p t) x‖ =
      ((t * ‖x‖ ^ xiParam N p + betaParam N p * ‖x‖) ^ (1 / (p - 1)))⁻¹ := by
  have hg1 : ContDiffOn ℝ 1 (radialModelProfile N p t) (Ioi 0) :=
    (contDiffOn_radialModelProfile hN hp_lo ht).of_le one_le_two
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [radialModel_eq_fun, norm_gradient_comp_norm_of_ne hg1 hx,
    deriv_radialModelProfile hN hp_lo ht hr, abs_neg]
  exact abs_of_pos (radialModelIntegrand_pos hN hp_lo ht hr)

/-- Pointwise classical PDE `-Δ w_t(x) = ‖∇ w_t(x)‖ ^ p` away from the origin. -/
theorem neg_laplacian_radialModel {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    -Δ (radialModel N p t) x = ‖∇ (radialModel N p t) x‖ ^ p := by
  have hg2 := contDiffOn_radialModelProfile hN hp_lo ht
  rw [radialModel_eq_fun, neg_laplacian_comp_norm_of_ne hg2 hx,
    radialModelProfile_ode hN hp_lo ht (norm_pos_iff.mpr hx),
    norm_gradient_comp_norm_of_ne (hg2.of_le one_le_two) hx]

/-- `radialModel N p t` solves `-Δ w_t = ‖∇ w_t‖ ^ p` weakly (and classically) on `B_1 \ {0}`. -/
theorem radialModel_solves_scalar_pde {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) :
    solvesNegLaplacianOn (puncturedBallOpens N 1) (radialModel N p t)
      (fun x ↦ ‖∇ (radialModel N p t) x‖ ^ p) := by
  have hp_pos : 0 < p := zero_lt_one.trans (one_lt_p_of_div_lt hN hp_lo)
  have hu2 : ContDiffOn ℝ 2 (radialModel N p t) (puncturedBallOpens N 1) := by
    rw [coe_puncturedBallOpens]
    exact contDiffOn_radialModel hN hp_lo ht
  have hgrad_cont : ContinuousOn (fun x ↦ ‖∇ (radialModel N p t) x‖ ^ p)
      (puncturedBallOpens N 1) := by
    have hfd := hu2.continuousOn_fderiv_of_isOpen (puncturedBallOpens N 1).isOpen one_le_two
    have hg : ContinuousOn (∇ (radialModel N p t)) (puncturedBallOpens N 1) :=
      (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp_continuousOn hfd
    exact (Real.continuous_rpow_const hp_pos.le).comp_continuousOn hg.norm
  rw [solvesNegLaplacianOn_iff_classical hu2 hgrad_cont]
  intro x hx
  rw [mem_puncturedBallOpens_iff] at hx
  exact neg_laplacian_radialModel hN hp_lo ht hx.2

/-- For every `t ≥ 0`, the diagonal pair `(w_t, w_t)` solves the unperturbed singular system
(`a₁ = a₂ = 0`) on `B_1 \ {0}` with homogeneous Dirichlet boundary values on `∂B_1`. -/
theorem radialModel_solvesMainSystem_zero {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) :
    solvesMainSystem N p 0 0 (radialModel N p t) (radialModel N p t) := by
  rw [solvesMainSystem_def]
  have hsol : solvesNegLaplacianOn (puncturedBallOpens N 1) (radialModel N p t)
      (fun x ↦ (1 + (0 : ℝ)) * ‖∇ (radialModel N p t) x‖ ^ p) :=
    (solvesNegLaplacianOn_congr (Set.eqOn_refl _ _) fun _ _ ↦ by ring).mp
      (radialModel_solves_scalar_pde hN hp_lo ht)
  have hcont := continuousOn_radialModel_puncturedClosedBall hN hp_lo ht
  exact ⟨hsol, hsol, hcont, hcont,
    fun _ hx ↦ radialModel_eq_zero_of_mem_sphere hx,
    fun _ hx ↦ radialModel_eq_zero_of_mem_sphere hx⟩

end RadialModelPDE

/-! ### 3. Linearized Drift Term and Decoupling into `L_t^±` -/

section LinearDecoupling

/-- Exact linearized drift identity: away from the origin,
`p * ‖∇ w_t(x)‖^(p - 2) * ⟪∇ w_t(x), v⟫ = -(p / (t * ‖x‖^(ξ - 1) + β)) * (⟪x, v⟫ / ‖x‖²)`. -/
theorem inner_gradient_radialModel_drift {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) (v : EuclideanSpace ℝ (Fin N)) :
    p * ‖∇ (radialModel N p t) x‖ ^ (p - 2) * ⟪∇ (radialModel N p t) x, v⟫_ℝ =
      -(p / (t * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)) * (⟪x, v⟫_ℝ / ‖x‖ ^ 2) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr (one_lt_p_of_div_lt hN hp_lo)
  set r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  set A := t * r ^ (xiParam N p - 1) + betaParam N p
  have hA : 0 < A := by
    have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
    have h1 : 0 ≤ t * r ^ (xiParam N p - 1) := mul_nonneg ht (Real.rpow_nonneg hr.le _)
    linarith
  have hq : t * r ^ xiParam N p + betaParam N p * r = r * A := by
    dsimp only [A]
    have hr_xi : r ^ xiParam N p = r * r ^ (xiParam N p - 1) := by
      rw [mul_comm, ← Real.rpow_add_one hr.ne', sub_add_cancel]
    rw [hr_xi]
    ring
  set G := ((r * A) ^ (1 / (p - 1)))⁻¹
  have hG_pos : 0 < G := inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos hr hA) _)
  have hG_pow : G ^ (p - 2) * G = (r * A)⁻¹ := by
    have hmul : G ^ (p - 2) * G = G ^ (p - 1) := by
      rw [← Real.rpow_add_one hG_pos.ne']
      congr 1
      ring
    rw [hmul]
    dsimp only [G]
    rw [Real.inv_rpow (Real.rpow_nonneg (mul_pos hr hA).le _),
      ← Real.rpow_mul (mul_pos hr hA).le, one_div_mul_cancel hp1.ne', Real.rpow_one]
  rw [norm_gradient_radialModel hN hp_lo ht hx, gradient_radialModel hN hp_lo ht hx]
  change p * (((t * r ^ xiParam N p + betaParam N p * r) ^ (1 / (p - 1)))⁻¹) ^ (p - 2) *
      ⟪-(((t * r ^ xiParam N p + betaParam N p * r) ^ (1 / (p - 1)))⁻¹ / r) • x, v⟫_ℝ =
    -(p / A) * (⟪x, v⟫_ℝ / r ^ 2)
  rw [hq]
  change p * G ^ (p - 2) * ⟪-(G / r) • x, v⟫_ℝ = -(p / A) * (⟪x, v⟫_ℝ / r ^ 2)
  rw [inner_smul_left, RCLike.conj_to_real]
  calc
    p * G ^ (p - 2) * (-(G / r) * ⟪x, v⟫_ℝ) = -p * (G ^ (p - 2) * G) * (⟪x, v⟫_ℝ / r) := by ring
    _ = -p * (r * A)⁻¹ * (⟪x, v⟫_ℝ / r) := by rw [hG_pow]
    _ = -(p / A) * (⟪x, v⟫_ℝ / r ^ 2) := by
      have hr' : r ≠ 0 := hr.ne'
      have hA' : A ≠ 0 := hA.ne'
      field_simp

private lemma gradient_add_on_open {N : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N))}
    {u v : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 1 u Ω) (hv : ContDiffOn ℝ 1 v Ω)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    ∇ (u + v) x = ∇ u x + ∇ v x := by
  have hdu := (hu.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
  have hdv := (hv.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  rw [map_add]
  exact hdu.hasGradientAt.hasFDerivAt.add hdv.hasGradientAt.hasFDerivAt

private lemma gradient_sub_on_open {N : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N))}
    {u v : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 1 u Ω) (hv : ContDiffOn ℝ 1 v Ω)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    ∇ (u - v) x = ∇ u x - ∇ v x := by
  have hdu := (hu.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
  have hdv := (hv.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  rw [map_sub]
  exact hdu.hasGradientAt.hasFDerivAt.sub hdv.hasGradientAt.hasFDerivAt

private lemma gradient_const_smul_on_open {N : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N))} (c : ℝ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 1 u Ω)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    ∇ (c • u) x = c • ∇ u x := by
  have hdu := (hu.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  rw [map_smul]
  exact hdu.hasGradientAt.hasFDerivAt.const_smul c

/-- Reconstructing `(φ, ψ) = ((ζ₁ + ζ₂) / 2, (ζ₁ - ζ₂) / 2)` from decoupled solutions of
`L_t^+ ζ₁ = f + g` and `L_t^- ζ₂ = f - g` yields a solution of `solvesLinearSystem`. -/
theorem solvesLinearSystem_of_solvesLt {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t)
    {ζ₁ ζ₂ f g : EuclideanSpace ℝ (Fin N) → ℝ}
    (h₁ : solvesLt N p t p ζ₁ (f + g))
    (h₂ : solvesLt N p t (-p) ζ₂ (f - g))
    (hζ₁_cont : ContinuousOn ζ₁ (puncturedClosedBall N 1))
    (hζ₂_cont : ContinuousOn ζ₂ (puncturedClosedBall N 1))
    (hζ₁_bdry : ∀ x ∈ sphere 0 1, ζ₁ x = 0)
    (hζ₂_bdry : ∀ x ∈ sphere 0 1, ζ₂ x = 0) :
    solvesLinearSystem N p t ((2⁻¹ : ℝ) • (ζ₁ + ζ₂)) ((2⁻¹ : ℝ) • (ζ₁ - ζ₂)) f g := by
  rw [solvesLt_def] at h₁ h₂
  have hζ₁_c1 : ContDiffOn ℝ 1 ζ₁ (puncturedBallOpens N 1) :=
    ((solvesNegLaplacianOn_def _ _ _).mp h₁).1
  have hζ₂_c1 : ContDiffOn ℝ 1 ζ₂ (puncturedBallOpens N 1) :=
    ((solvesNegLaplacianOn_def _ _ _).mp h₂).1
  rw [solvesLinearSystem_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (solvesNegLaplacianOn_congr (Set.eqOn_refl _ _) fun x hx ↦ ?_).mp
      (solvesNegLaplacianOn_smul (2⁻¹ : ℝ) (solvesNegLaplacianOn_add h₁ h₂))
    have hx0 : x ≠ 0 := (mem_puncturedBallOpens_iff.mp hx).2
    have hgrad_ψ : ∇ ((2⁻¹ : ℝ) • (ζ₁ - ζ₂)) x = (2⁻¹ : ℝ) • (∇ ζ₁ x - ∇ ζ₂ x) := by
      rw [gradient_const_smul_on_open (u := ζ₁ - ζ₂) _ (hζ₁_c1.sub hζ₂_c1) hx,
        gradient_sub_on_open hζ₁_c1 hζ₂_c1 hx]
    dsimp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    rw [inner_gradient_radialModel_drift hN hp_lo ht hx0, hgrad_ψ, inner_smul_right,
      inner_sub_right]
    ring
  · refine (solvesNegLaplacianOn_congr (Set.eqOn_refl _ _) fun x hx ↦ ?_).mp
      (solvesNegLaplacianOn_smul (2⁻¹ : ℝ) (solvesNegLaplacianOn_sub h₁ h₂))
    have hx0 : x ≠ 0 := (mem_puncturedBallOpens_iff.mp hx).2
    have hgrad_φ : ∇ ((2⁻¹ : ℝ) • (ζ₁ + ζ₂)) x = (2⁻¹ : ℝ) • (∇ ζ₁ x + ∇ ζ₂ x) := by
      rw [gradient_const_smul_on_open (u := ζ₁ + ζ₂) _ (hζ₁_c1.add hζ₂_c1) hx,
        gradient_add_on_open hζ₁_c1 hζ₂_c1 hx]
    dsimp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    rw [inner_gradient_radialModel_drift hN hp_lo ht hx0, hgrad_φ, inner_smul_right,
      inner_add_right]
    ring
  · exact (hζ₁_cont.add hζ₂_cont).const_smul (2⁻¹ : ℝ)
  · exact (hζ₁_cont.sub hζ₂_cont).const_smul (2⁻¹ : ℝ)
  · intro x hx
    simp [hζ₁_bdry x hx, hζ₂_bdry x hx]
  · intro x hx
    simp [hζ₁_bdry x hx, hζ₂_bdry x hx]

/-- Exact equivalence between the coupled linearized system for `(φ, ψ)` around `(w_t, w_t)` and
the decoupled scalar operators `L_t^+(φ + ψ) = f + g`, `L_t^-(φ - ψ) = f - g` with homogeneous
Dirichlet boundary conditions. -/
theorem solvesLinearSystem_iff_solvesLt {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t)
    {φ ψ f g : EuclideanSpace ℝ (Fin N) → ℝ} :
    solvesLinearSystem N p t φ ψ f g ↔
      solvesLt N p t p (φ + ψ) (f + g) ∧
      solvesLt N p t (-p) (φ - ψ) (f - g) ∧
      ContinuousOn φ (puncturedClosedBall N 1) ∧
      ContinuousOn ψ (puncturedClosedBall N 1) ∧
      (∀ x ∈ sphere 0 1, φ x = 0) ∧
      (∀ x ∈ sphere 0 1, ψ x = 0) := by
  constructor
  · intro h
    obtain ⟨hφ_eq, hψ_eq, hφ_cont, hψ_cont, hφ_bdry, hψ_bdry⟩ :=
      (solvesLinearSystem_def N p t φ ψ f g).mp h
    have hφ_c1 : ContDiffOn ℝ 1 φ (puncturedBallOpens N 1) :=
      ((solvesNegLaplacianOn_def _ _ _).mp hφ_eq).1
    have hψ_c1 : ContDiffOn ℝ 1 ψ (puncturedBallOpens N 1) :=
      ((solvesNegLaplacianOn_def _ _ _).mp hψ_eq).1
    refine ⟨?_, ?_, hφ_cont, hψ_cont, hφ_bdry, hψ_bdry⟩
    · rw [solvesLt_def]
      refine (solvesNegLaplacianOn_congr (Set.eqOn_refl _ _) fun x hx ↦ ?_).mp
        (solvesNegLaplacianOn_add hφ_eq hψ_eq)
      have hx0 : x ≠ 0 := (mem_puncturedBallOpens_iff.mp hx).2
      dsimp only [Pi.add_apply]
      rw [gradient_add_on_open hφ_c1 hψ_c1 hx, inner_add_right,
        inner_gradient_radialModel_drift hN hp_lo ht hx0,
        inner_gradient_radialModel_drift hN hp_lo ht hx0]
      ring
    · rw [solvesLt_def]
      refine (solvesNegLaplacianOn_congr (Set.eqOn_refl _ _) fun x hx ↦ ?_).mp
        (solvesNegLaplacianOn_sub hφ_eq hψ_eq)
      have hx0 : x ≠ 0 := (mem_puncturedBallOpens_iff.mp hx).2
      dsimp only [Pi.sub_apply]
      rw [gradient_sub_on_open hφ_c1 hψ_c1 hx, inner_sub_right,
        inner_gradient_radialModel_drift hN hp_lo ht hx0,
        inner_gradient_radialModel_drift hN hp_lo ht hx0]
      ring
  · rintro ⟨h₁, h₂, hφ_cont, hψ_cont, hφ_bdry, hψ_bdry⟩
    have hrec := solvesLinearSystem_of_solvesLt hN hp_lo ht h₁ h₂
      (hφ_cont.add hψ_cont) (hφ_cont.sub hψ_cont)
      (fun x hx ↦ by simp [hφ_bdry x hx, hψ_bdry x hx])
      (fun x hx ↦ by simp [hφ_bdry x hx, hψ_bdry x hx])
    have hφ_id : (2⁻¹ : ℝ) • ((φ + ψ) + (φ - ψ)) = φ := by
      ext x; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
    have hψ_id : (2⁻¹ : ℝ) • ((φ + ψ) - (φ - ψ)) = ψ := by
      ext x; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
    rwa [hφ_id, hψ_id] at hrec

end LinearDecoupling

/-! ### 4. Origin and Large-`t` Asymptotics of `radialModelProfile` and `radialModel` -/

section Asymptotics

private lemma tendsto_rpow_nhdsGT_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fun r : ℝ ↦ r ^ α) (𝓝[>] 0) (𝓝 0) := by
  simpa [Real.zero_rpow hα.ne'] using
    (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.mono_left nhdsWithin_le_nhds

/-- Exact weighted derivative formula on `(0, ∞)`:
`r ^ (σ + 1) * w'_t(r) = -((t * r ^ (ξ - 1) + β) ^ (1 / (p - 1)))⁻¹`. -/
theorem rpow_mul_deriv_radialModelProfile {N : ℕ} {p t r : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (hr : 0 < r) :
    r ^ (sigmaParam p + 1) * deriv (radialModelProfile N p t) r =
      -((t * r ^ (xiParam N p - 1) + betaParam N p) ^ (1 / (p - 1)))⁻¹ := by
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  have hA_nonneg : 0 ≤ t * r ^ (xiParam N p - 1) + betaParam N p :=
    add_nonneg (mul_nonneg ht (Real.rpow_nonneg hr.le _)) hβ.le
  have hfact : t * r ^ xiParam N p + betaParam N p * r =
      r * (t * r ^ (xiParam N p - 1) + betaParam N p) := by
    have hr_xi : r ^ xiParam N p = r * r ^ (xiParam N p - 1) := by
      rw [mul_comm, ← Real.rpow_add_one hr.ne', sub_add_cancel]
    rw [hr_xi]
    ring
  have hr_pow : 0 < r ^ (1 / (p - 1)) := Real.rpow_pos_of_pos hr _
  rw [deriv_radialModelProfile hN hp_lo ht hr,
    sigmaParam_add_one_eq (one_lt_p_of_div_lt hN hp_lo).ne', hfact,
    Real.mul_rpow hr.le hA_nonneg, mul_inv]
  have hr_pow' : r ^ (1 / (p - 1)) ≠ 0 := hr_pow.ne'
  field_simp

/-- Near the origin, `r ^ (σ + 1) * w'_t(r) → -C_β` as `r → 0⁺`. -/
theorem tendsto_rpow_mul_deriv_radialModelProfile {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) :
    Tendsto (fun r ↦ r ^ (sigmaParam p + 1) * deriv (radialModelProfile N p t) r)
      (𝓝[>] 0) (𝓝 (-cBetaParam N p)) := by
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  have hbase : Tendsto (fun r : ℝ ↦ t * r ^ (xiParam N p - 1) + betaParam N p)
      (𝓝[>] 0) (𝓝 (betaParam N p)) := by
    simpa using ((tendsto_rpow_nhdsGT_zero (xiParam_sub_one_pos hN hp_lo)).const_mul t).add
      tendsto_const_nhds
  have hlim : Tendsto (fun r : ℝ ↦
      -((t * r ^ (xiParam N p - 1) + betaParam N p) ^ (1 / (p - 1)))⁻¹)
      (𝓝[>] 0) (𝓝 (-cBetaParam N p)) := by
    have hpow := (Real.continuousAt_rpow_const (betaParam N p) (1 / (p - 1))
      (Or.inl hβ.ne')).tendsto.comp hbase
    have hinv := (hpow.inv₀ (Real.rpow_pos_of_pos hβ _).ne').neg
    rwa [← Real.rpow_neg hβ.le, ← cBetaParam_def] at hinv
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (rpow_mul_deriv_radialModelProfile hN hp_lo ht hr).symm

private lemma integral_rpow_neg_sigma_add_one {p r z : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) (hr : 0 < r) (hrz : r ≤ z) :
    ∫ y in r..z, y ^ (-(sigmaParam p + 1)) =
      (r ^ (-sigmaParam p) - z ^ (-sigmaParam p)) / sigmaParam p := by
  have hσ : 0 < sigmaParam p := sigmaParam_pos hp1 hp2
  have huIcc : ∀ y ∈ uIcc r z, 0 < y := fun y hy ↦ by
    rw [uIcc_of_le hrz] at hy
    exact lt_of_lt_of_le hr hy.1
  have hd : ∀ y ∈ uIcc r z,
      HasDerivAt (fun s : ℝ ↦ -(s ^ (-sigmaParam p) / sigmaParam p))
        (y ^ (-(sigmaParam p + 1))) y := by
    intro y hy
    have hy0 : y ≠ 0 := (huIcc y hy).ne'
    have h1 := ((Real.hasDerivAt_rpow_const (p := -sigmaParam p)
      (Or.inl hy0)).div_const (sigmaParam p)).neg
    refine h1.congr_deriv ?_
    have hσ' : sigmaParam p ≠ 0 := hσ.ne'
    have hexp : -sigmaParam p - 1 = -(sigmaParam p + 1) := by ring
    rw [hexp]
    field_simp
  have hint : IntervalIntegrable (fun y : ℝ ↦ y ^ (-(sigmaParam p + 1))) volume r z := by
    refine ContinuousOn.intervalIntegrable fun y hy ↦ ?_
    exact (Real.continuousAt_rpow_const y _ (Or.inl (huIcc y hy).ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

private lemma rpow_sigma_mul_sub_rpow_neg_sigma {σ r z : ℝ} (hr : 0 < r) (hz : 0 < z) :
    r ^ σ * ((r ^ (-σ) - z ^ (-σ)) / σ) = (1 - (r / z) ^ σ) / σ := by
  have hr_cancel : r ^ σ * r ^ (-σ) = 1 := by
    rw [Real.rpow_neg hr.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hr _).ne']
  have hz_div : r ^ σ * z ^ (-σ) = (r / z) ^ σ := by
    rw [Real.rpow_neg hz.le, ← div_eq_mul_inv, Real.div_rpow hr.le hz.le]
  calc
    r ^ σ * ((r ^ (-σ) - z ^ (-σ)) / σ) = (r ^ σ * r ^ (-σ) - r ^ σ * z ^ (-σ)) / σ := by ring
    _ = (1 - (r / z) ^ σ) / σ := by rw [hr_cancel, hz_div]

private lemma rpow_mul_radialModelProfile_bounds {N : ℕ} {p t r δ : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (ht : 0 ≤ t)
    (hr : 0 < r) (hrδ : r ≤ δ) (hδ1 : δ ≤ 1) :
    ((t * δ ^ (xiParam N p - 1) + betaParam N p) ^ (-(1 / (p - 1))) / sigmaParam p) *
        (1 - (r / δ) ^ sigmaParam p) ≤
      r ^ sigmaParam p * radialModelProfile N p t r ∧
    r ^ sigmaParam p * radialModelProfile N p t r ≤
      cBetaParam N p / sigmaParam p + r ^ sigmaParam p * radialModelProfile N p t δ := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hσ : 0 < sigmaParam p := sigmaParam_pos hp1 hp_hi
  have hδ : 0 < δ := lt_of_lt_of_le hr hrδ
  have hxi1 : 0 < xiParam N p - 1 := xiParam_sub_one_pos hN hp_lo
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  have hexp_neg : -(1 / (p - 1)) ≤ 0 :=
    neg_nonpos.mpr (one_div_nonneg.mpr (sub_pos.mpr hp1).le)
  have hint_rδ : IntervalIntegrable (radialModelIntegrand N p t) volume r δ :=
    ((continuousOn_radialModelIntegrand hN hp_lo ht).mono fun y hy ↦ by
      rw [uIcc_of_le hrδ] at hy; exact lt_of_lt_of_le hr hy.1).intervalIntegrable
  have hint_δ1 : IntervalIntegrable (radialModelIntegrand N p t) volume δ 1 :=
    ((continuousOn_radialModelIntegrand hN hp_lo ht).mono fun y hy ↦ by
      rw [uIcc_of_le hδ1] at hy; exact lt_of_lt_of_le hδ hy.1).intervalIntegrable
  have hint_pow : IntervalIntegrable (fun y : ℝ ↦ y ^ (-(sigmaParam p + 1))) volume r δ := by
    refine ContinuousOn.intervalIntegrable fun y hy ↦ ?_
    rw [uIcc_of_le hrδ] at hy
    have hy0 : y ≠ 0 := (lt_of_lt_of_le hr hy.1).ne'
    exact (Real.continuousAt_rpow_const y _ (Or.inl hy0)).continuousWithinAt
  have hsplit : radialModelProfile N p t r =
      (∫ y in r..δ, radialModelIntegrand N p t y) + radialModelProfile N p t δ := by
    rw [radialModelProfile_def, radialModelProfile_def]
    dsimp only [radialModelIntegrand] at hint_rδ hint_δ1 ⊢
    exact (intervalIntegral.integral_add_adjacent_intervals hint_rδ hint_δ1).symm
  have hrem_nonneg : 0 ≤ radialModelProfile N p t δ := by
    rw [radialModelProfile_def]
    exact intervalIntegral.integral_nonneg hδ1 fun y hy ↦
      (radialModelIntegrand_pos hN hp_lo ht (lt_of_lt_of_le hδ hy.1)).le
  set cδ := (t * δ ^ (xiParam N p - 1) + betaParam N p) ^ (-(1 / (p - 1)))
  have hpoint : ∀ y ∈ Icc r δ,
      cδ * y ^ (-(sigmaParam p + 1)) ≤ radialModelIntegrand N p t y ∧
      radialModelIntegrand N p t y ≤ cBetaParam N p * y ^ (-(sigmaParam p + 1)) := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hr hy.1
    have hfact : t * y ^ xiParam N p + betaParam N p * y =
        y * (t * y ^ (xiParam N p - 1) + betaParam N p) := by
      have hy_xi : y ^ xiParam N p = y * y ^ (xiParam N p - 1) := by
        rw [mul_comm, ← Real.rpow_add_one hy_pos.ne', sub_add_cancel]
      rw [hy_xi]; ring
    have hA_lo : betaParam N p ≤ t * y ^ (xiParam N p - 1) + betaParam N p :=
      le_add_of_nonneg_left (mul_nonneg ht (Real.rpow_nonneg hy_pos.le _))
    have hA_hi : t * y ^ (xiParam N p - 1) + betaParam N p ≤
        t * δ ^ (xiParam N p - 1) + betaParam N p := by
      gcongr
      exact hy.2
    have hy_exp : y ^ (-(1 / (p - 1))) = y ^ (-(sigmaParam p + 1)) := by
      rw [sigmaParam_add_one_eq hp1.ne']
    rw [radialModelIntegrand_eq_rpow hN hp_lo ht hy_pos, hfact,
      Real.mul_rpow hy_pos.le (hβ.le.trans hA_lo), hy_exp, mul_comm (y ^ _)]
    have hy_pow_pos : 0 < y ^ (-(sigmaParam p + 1)) := Real.rpow_pos_of_pos hy_pos _
    refine ⟨mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (hβ.trans_le hA_lo) hA_hi hexp_neg) hy_pow_pos.le,
      mul_le_mul_of_nonneg_right ?_ hy_pow_pos.le⟩
    rw [cBetaParam_def]
    exact Real.rpow_le_rpow_of_nonpos hβ hA_lo hexp_neg
  have hlo_int : cδ * ((r ^ (-sigmaParam p) - δ ^ (-sigmaParam p)) / sigmaParam p) ≤
      ∫ y in r..δ, radialModelIntegrand N p t y := by
    rw [← integral_rpow_neg_sigma_add_one hp1 hp_hi hr hrδ,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hrδ (hint_pow.const_mul _) hint_rδ
      fun y hy ↦ (hpoint y hy).1
  have hhi_int : ∫ y in r..δ, radialModelIntegrand N p t y ≤
      cBetaParam N p * ((r ^ (-sigmaParam p) - δ ^ (-sigmaParam p)) / sigmaParam p) := by
    rw [← integral_rpow_neg_sigma_add_one hp1 hp_hi hr hrδ,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hrδ hint_rδ (hint_pow.const_mul _)
      fun y hy ↦ (hpoint y hy).2
  have hr_pow : 0 < r ^ sigmaParam p := Real.rpow_pos_of_pos hr _
  constructor
  · calc
      (cδ / sigmaParam p) * (1 - (r / δ) ^ sigmaParam p) =
          r ^ sigmaParam p *
            (cδ * ((r ^ (-sigmaParam p) - δ ^ (-sigmaParam p)) / sigmaParam p)) := by
        rw [← mul_left_comm cδ, rpow_sigma_mul_sub_rpow_neg_sigma hr hδ]; ring
      _ ≤ r ^ sigmaParam p * radialModelProfile N p t r := by
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left (hlo_int.trans (le_add_of_nonneg_right hrem_nonneg))
          hr_pow.le
  · calc
      r ^ sigmaParam p * radialModelProfile N p t r ≤
          r ^ sigmaParam p *
            (cBetaParam N p * ((r ^ (-sigmaParam p) - δ ^ (-sigmaParam p)) / sigmaParam p) +
              radialModelProfile N p t δ) := by
        rw [hsplit]
        gcongr
      _ = (cBetaParam N p / sigmaParam p) * (1 - (r / δ) ^ sigmaParam p) +
            r ^ sigmaParam p * radialModelProfile N p t δ := by
        rw [mul_add, ← mul_left_comm (cBetaParam N p), rpow_sigma_mul_sub_rpow_neg_sigma hr hδ]
        ring
      _ ≤ cBetaParam N p / sigmaParam p + r ^ sigmaParam p * radialModelProfile N p t δ := by
        have hcβ : 0 ≤ cBetaParam N p / sigmaParam p :=
          div_nonneg (cBetaParam_pos hN hp_lo).le hσ.le
        have hnonneg : 0 ≤ (r / δ) ^ sigmaParam p := Real.rpow_nonneg (by positivity) _
        nlinarith

/-- Near the origin, `r ^ σ * w_t(r) → C_β / σ` as `r → 0⁺`. -/
theorem tendsto_rpow_mul_radialModelProfile {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (ht : 0 ≤ t) :
    Tendsto (fun r ↦ r ^ sigmaParam p * radialModelProfile N p t r)
      (𝓝[>] 0) (𝓝 (cBetaParam N p / sigmaParam p)) := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hσ : 0 < sigmaParam p := sigmaParam_pos hp1 hp_hi
  have hxi1 : 0 < xiParam N p - 1 := xiParam_sub_one_pos hN hp_lo
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  set L := cBetaParam N p / sigmaParam p
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc_tend : Tendsto
      (fun δ : ℝ ↦ (t * δ ^ (xiParam N p - 1) + betaParam N p) ^ (-(1 / (p - 1))) / sigmaParam p)
      (𝓝[>] 0) (𝓝 L) := by
    have hbase : Tendsto (fun δ : ℝ ↦ t * δ ^ (xiParam N p - 1) + betaParam N p)
        (𝓝[>] 0) (𝓝 (betaParam N p)) := by
      simpa using ((tendsto_rpow_nhdsGT_zero hxi1).const_mul t).add tendsto_const_nhds
    have hpow := (Real.continuousAt_rpow_const (betaParam N p) (-(1 / (p - 1)))
      (Or.inl hβ.ne')).tendsto.comp hbase
    simpa [L, cBetaParam_def] using hpow.div_const (sigmaParam p)
  have hev_δ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 1 ∧
      L - ε / 2 <
        (t * δ ^ (xiParam N p - 1) + betaParam N p) ^ (-(1 / (p - 1))) / sigmaParam p := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      hc_tend.eventually (Ioi_mem_nhds (sub_lt_self L (half_pos hε)))] with δ hδ1 hδc
    exact ⟨hδ1, hδc⟩
  obtain ⟨δ, ⟨hδ0, hδ1⟩, hδc⟩ := hev_δ.exists
  set Lδ := (t * δ ^ (xiParam N p - 1) + betaParam N p) ^ (-(1 / (p - 1))) / sigmaParam p
  have hr_σ : Tendsto (fun r : ℝ ↦ r ^ sigmaParam p) (𝓝[>] 0) (𝓝 0) :=
    tendsto_rpow_nhdsGT_zero hσ
  have hlo_tend : Tendsto (fun r : ℝ ↦ Lδ * (1 - (r / δ) ^ sigmaParam p)) (𝓝[>] 0) (𝓝 Lδ) := by
    have hlin : Tendsto (fun r : ℝ ↦ r / δ) (𝓝[>] 0) (𝓝 0) := by
      simpa only [id_eq, zero_div] using
        ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).div_const δ
    have hdiv : Tendsto (fun r : ℝ ↦ (r / δ) ^ sigmaParam p) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 (sigmaParam p) (Or.inr hσ.le)).tendsto.comp hlin
      rwa [Real.zero_rpow hσ.ne'] at hc
    simpa only [sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).const_mul Lδ
  have hhi_tend : Tendsto (fun r : ℝ ↦ L + r ^ sigmaParam p * radialModelProfile N p t δ)
      (𝓝[>] 0) (𝓝 L) := by
    simpa using tendsto_const_nhds.add (hr_σ.mul_const (radialModelProfile N p t δ))
  have hL_lt : L - ε < Lδ := by linarith
  filter_upwards [Ioo_mem_nhdsGT hδ0, hlo_tend.eventually (Ioi_mem_nhds hL_lt),
    hhi_tend.eventually (Iio_mem_nhds (lt_add_of_pos_right L hε))] with r hr hlo hhi
  obtain ⟨hb_lo, hb_hi⟩ := rpow_mul_radialModelProfile_bounds hN hp_lo hp_hi ht hr.1 hr.2.le hδ1.le
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- There exists a positive constant `C > 0` such that `r ^ σ * w_t(r) → C` as `r → 0⁺`. -/
theorem exists_tendsto_rpow_mul_radialModelProfile {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (ht : 0 ≤ t) :
    ∃ C > 0, Tendsto (fun r ↦ r ^ sigmaParam p * radialModelProfile N p t r) (𝓝[>] 0) (𝓝 C) :=
  ⟨cBetaParam N p / sigmaParam p,
    div_pos (cBetaParam_pos hN hp_lo) (sigmaParam_pos (one_lt_p_of_div_lt hN hp_lo) hp_hi),
    tendsto_rpow_mul_radialModelProfile hN hp_lo hp_hi ht⟩

/-- As `x → 0` in `{0}ᶜ`, `radialModel N p t x → +∞`. -/
theorem tendsto_radialModel_atTop {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (ht : 0 ≤ t) :
    Tendsto (radialModel N p t) (𝓝[≠] 0) atTop := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hσ : 0 < sigmaParam p := sigmaParam_pos hp1 hp_hi
  set L := cBetaParam N p / sigmaParam p
  have hL : 0 < L := div_pos (cBetaParam_pos hN hp_lo) hσ
  have hprof : Tendsto (radialModelProfile N p t) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun r : ℝ ↦ (L / 2) * (r⁻¹) ^ sigmaParam p) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop (half_pos hL)
        ((tendsto_rpow_atTop hσ).comp tendsto_inv_nhdsGT_zero)
    refine tendsto_atTop_mono' _ ?_ hinv
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_rpow_mul_radialModelProfile hN hp_lo hp_hi ht).eventually
        (Ioi_mem_nhds (half_lt_self hL))] with r hr hgt
    have hr_pow : 0 < r ^ sigmaParam p := Real.rpow_pos_of_pos hr _
    rw [Real.inv_rpow hr.le]
    calc
      L / 2 * (r ^ sigmaParam p)⁻¹ ≤
          (r ^ sigmaParam p * radialModelProfile N p t r) * (r ^ sigmaParam p)⁻¹ :=
        mul_le_mul_of_nonneg_right hgt.le (inv_nonneg.mpr hr_pow.le)
      _ = radialModelProfile N p t r := by
        rw [mul_comm (r ^ sigmaParam p), mul_inv_cancel_right₀ hr_pow.ne']
  have hnorm : Tendsto (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖) (𝓝[≠] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_norm.tendsto' 0 0 norm_zero).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun _ hx ↦ norm_pos_iff.mpr hx)
  rw [radialModel_eq_fun]
  exact hprof.comp hnorm

/-- Weighted gradient identity away from the origin:
`‖x‖ ^ (σ + 1) * ‖∇ w_t(x)‖ = ((t * ‖x‖ ^ (ξ - 1) + β) ^ (1 / (p - 1)))⁻¹`. -/
theorem rpow_mul_norm_gradient_radialModel {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (radialModel N p t) x‖ =
      ((t * ‖x‖ ^ (xiParam N p - 1) + betaParam N p) ^ (1 / (p - 1)))⁻¹ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hd := rpow_mul_deriv_radialModelProfile hN hp_lo ht hr
  rw [norm_gradient_radialModel hN hp_lo ht hx]
  rw [deriv_radialModelProfile hN hp_lo ht hr, mul_neg, neg_inj] at hd
  exact hd

/-- Uniform weighted gradient upper bound away from the origin:
`‖x‖ ^ (σ + 1) * ‖∇ w_t(x)‖ ≤ C_β`. -/
theorem rpow_mul_norm_gradient_radialModel_le {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (radialModel N p t) x‖ ≤ cBetaParam N p := by
  have hp1 : 0 < p - 1 := sub_pos.mpr (one_lt_p_of_div_lt hN hp_lo)
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  have hlo : betaParam N p ≤ t * ‖x‖ ^ (xiParam N p - 1) + betaParam N p :=
    le_add_of_nonneg_left (mul_nonneg ht (Real.rpow_nonneg (norm_nonneg x) _))
  rw [rpow_mul_norm_gradient_radialModel hN hp_lo ht hx,
    ← Real.rpow_neg (hβ.le.trans hlo), cBetaParam_def]
  exact Real.rpow_le_rpow_of_nonpos hβ hlo (neg_nonpos.mpr (one_div_nonneg.mpr hp1.le))

/-- Two-regime weighted derivative bound for `t > 0` and `r > 0`:
`r ^ (σ + 1) * |w'_t(r)| ≤ min C_β ((t ^ (1 / (p - 1)))⁻¹ * r ^ (-(N - 2 - σ)))`. -/
theorem rpow_mul_abs_deriv_radialModelProfile_le_min {N : ℕ} {p t r : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 < t) (hr : 0 < r) :
    r ^ (sigmaParam p + 1) * |deriv (radialModelProfile N p t) r| ≤
      min (cBetaParam N p)
        ((t ^ (1 / (p - 1)))⁻¹ * r ^ (-((N : ℝ) - 2 - sigmaParam p))) := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  have hexp_neg : -(1 / (p - 1)) ≤ 0 := neg_nonpos.mpr (one_div_nonneg.mpr hp1_pos.le)
  have hlhs : r ^ (sigmaParam p + 1) * |deriv (radialModelProfile N p t) r| =
      (t * r ^ (xiParam N p - 1) + betaParam N p) ^ (-(1 / (p - 1))) := by
    have hd := rpow_mul_deriv_radialModelProfile hN hp_lo ht.le hr
    have habs : |deriv (radialModelProfile N p t) r| = -deriv (radialModelProfile N p t) r := by
      rw [deriv_radialModelProfile hN hp_lo ht.le hr, abs_neg, neg_neg]
      exact abs_of_pos (radialModelIntegrand_pos hN hp_lo ht.le hr)
    have hA_pos : 0 < t * r ^ (xiParam N p - 1) + betaParam N p :=
      add_pos (mul_pos ht (Real.rpow_pos_of_pos hr _)) hβ
    rw [habs, mul_neg, hd, neg_neg, ← Real.rpow_neg hA_pos.le]
  rw [hlhs, le_min_iff]
  constructor
  · rw [cBetaParam_def]
    exact Real.rpow_le_rpow_of_nonpos hβ
      (le_add_of_nonneg_left (mul_nonneg ht.le (Real.rpow_nonneg hr.le _))) hexp_neg
  · have ht_pos : 0 < t * r ^ (xiParam N p - 1) := mul_pos ht (Real.rpow_pos_of_pos hr _)
    have hle := Real.rpow_le_rpow_of_nonpos ht_pos
      (le_add_of_nonneg_right hβ.le :
        t * r ^ (xiParam N p - 1) ≤ t * r ^ (xiParam N p - 1) + betaParam N p) hexp_neg
    refine hle.trans_eq ?_
    rw [Real.mul_rpow ht.le (Real.rpow_nonneg hr.le _), Real.rpow_neg ht.le,
      ← Real.rpow_mul hr.le]
    congr 2
    rw [xiParam_def, sigmaParam_def]
    have hp1' : p - 1 ≠ 0 := hp1_pos.ne'
    field_simp
    ring

/-- Quantitative large-`t` gradient decay away from the origin: for `t > 0`, `ε > 0`, and
`ε ≤ ‖x‖`, `‖∇ w_t(x)‖ ≤ (t * ε ^ ξ) ^ (-(1 / (p - 1)))`. -/
theorem norm_gradient_radialModel_le_of_le_norm {N : ℕ} {p t ε : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 < t) (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin N)} (hεx : ε ≤ ‖x‖) :
    ‖∇ (radialModel N p t) x‖ ≤ (t * ε ^ xiParam N p) ^ (-(1 / (p - 1))) := by
  have hp1_pos : 0 < p - 1 := sub_pos.mpr (one_lt_p_of_div_lt hN hp_lo)
  have hxi_pos : 0 < xiParam N p := zero_lt_one.trans (one_lt_xiParam hN hp_lo)
  have hr_pos : 0 < ‖x‖ := lt_of_lt_of_le hε hεx
  have hx0 : x ≠ 0 := norm_pos_iff.mp hr_pos
  have hβ_pos : 0 < betaParam N p * ‖x‖ := mul_pos (betaParam_pos hN hp_lo) hr_pos
  have htε_pos : 0 < t * ε ^ xiParam N p := mul_pos ht (Real.rpow_pos_of_pos hε _)
  have hbase_le : t * ε ^ xiParam N p ≤ t * ‖x‖ ^ xiParam N p + betaParam N p * ‖x‖ := by
    have h1 : t * ε ^ xiParam N p ≤ t * ‖x‖ ^ xiParam N p :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε.le hεx hxi_pos.le) ht.le
    linarith
  rw [norm_gradient_radialModel hN hp_lo ht.le hx0,
    ← Real.rpow_neg (radialModel_base_pos hN hp_lo ht.le hr_pos).le]
  exact Real.rpow_le_rpow_of_nonpos htε_pos hbase_le
    (neg_nonpos.mpr (one_div_nonneg.mpr hp1_pos.le))

/-- Quantitative large-`t` value decay away from the origin: for `t > 0`, `ε > 0`, and
`ε ≤ ‖x‖ ≤ 1`, `|w_t(x)| ≤ (t * ε ^ ξ) ^ (-(1 / (p - 1)))`. -/
theorem abs_radialModel_le_of_mem_Icc_norm {N : ℕ} {p t ε : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 < t) (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin N)} (hεx : ε ≤ ‖x‖) (hx1 : ‖x‖ ≤ 1) :
    |radialModel N p t x| ≤ (t * ε ^ xiParam N p) ^ (-(1 / (p - 1))) := by
  have hp1_pos : 0 < p - 1 := sub_pos.mpr (one_lt_p_of_div_lt hN hp_lo)
  have hxi_pos : 0 < xiParam N p := zero_lt_one.trans (one_lt_xiParam hN hp_lo)
  set r := ‖x‖
  have hr_pos : 0 < r := lt_of_lt_of_le hε hεx
  set M := (t * ε ^ xiParam N p) ^ (-(1 / (p - 1)))
  have hM_nonneg : 0 ≤ M := Real.rpow_nonneg (mul_pos ht (Real.rpow_pos_of_pos hε _)).le _
  have hint : IntervalIntegrable (radialModelIntegrand N p t) volume r 1 :=
    ((continuousOn_radialModelIntegrand hN hp_lo ht.le).mono fun y hy ↦ by
      rw [uIcc_of_le hx1] at hy; exact lt_of_lt_of_le hr_pos hy.1).intervalIntegrable
  have hnonneg : 0 ≤ radialModel N p t x := by
    rw [radialModel_def, radialModelProfile_def]
    exact intervalIntegral.integral_nonneg hx1 fun y hy ↦
      (radialModelIntegrand_pos hN hp_lo ht.le (lt_of_lt_of_le hr_pos hy.1)).le
  rw [abs_of_nonneg hnonneg, radialModel_def, radialModelProfile_def]
  have hbound : ∀ y ∈ Icc r 1, radialModelIntegrand N p t y ≤ M := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hr_pos hy.1
    have hεy : ε ≤ y := hεx.trans hy.1
    have htε_pos : 0 < t * ε ^ xiParam N p := mul_pos ht (Real.rpow_pos_of_pos hε _)
    have hbase_le : t * ε ^ xiParam N p ≤ t * y ^ xiParam N p + betaParam N p * y := by
      have h1 : t * ε ^ xiParam N p ≤ t * y ^ xiParam N p :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε.le hεy hxi_pos.le) ht.le
      linarith [mul_pos (betaParam_pos hN hp_lo) hy_pos]
    rw [radialModelIntegrand_eq_rpow hN hp_lo ht.le hy_pos]
    exact Real.rpow_le_rpow_of_nonpos htε_pos hbase_le
      (neg_nonpos.mpr (one_div_nonneg.mpr hp1_pos.le))
  calc
    ∫ y in r..1, ((t * y ^ xiParam N p + betaParam N p * y) ^ (1 / (p - 1)))⁻¹ ≤
        ∫ _ in r..1, M :=
      intervalIntegral.integral_mono_on hx1 hint intervalIntegrable_const hbound
    _ = (1 - r) * M := by simp
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right (by linarith) hM_nonneg
    _ = M := one_mul M

private lemma tendsto_rpow_mul_xiParam_atTop {N : ℕ} {p ε : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hε : 0 < ε) :
    Tendsto (fun t : ℝ ↦ (t * ε ^ xiParam N p) ^ (-(1 / (p - 1)))) atTop (𝓝 0) := by
  have hp1_pos : 0 < 1 / (p - 1) := one_div_pos.mpr (sub_pos.mpr (one_lt_p_of_div_lt hN hp_lo))
  have hmul : Tendsto (fun t : ℝ ↦ t * ε ^ xiParam N p) atTop atTop :=
    tendsto_id.atTop_mul_const (Real.rpow_pos_of_pos hε _)
  exact (tendsto_rpow_neg_atTop hp1_pos).comp hmul

/-- Uniform convergence `w_t → 0` as `t → ∞` on every closed annulus `{x | ε ≤ ‖x‖ ≤ 1}`
(`ε > 0`). -/
theorem tendstoUniformlyOn_radialModel_zero {N : ℕ} {p ε : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hε : 0 < ε) :
    TendstoUniformlyOn (fun t x ↦ radialModel N p t x) 0 atTop
      {x : EuclideanSpace ℝ (Fin N) | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_mul_xiParam_atTop hN hp_lo hε).eventually (Iio_mem_nhds hδ)] with t ht hlt x hx
  rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs]
  exact (abs_radialModel_le_of_mem_Icc_norm hN hp_lo ht hε hx.1 hx.2).trans_lt hlt

/-- Uniform convergence `∇ w_t → 0` as `t → ∞` on `{x | ε ≤ ‖x‖}` (`ε > 0`). -/
theorem tendstoUniformlyOn_gradient_radialModel_zero {N : ℕ} {p ε : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hε : 0 < ε) :
    TendstoUniformlyOn (fun t x ↦ ∇ (radialModel N p t) x) 0 atTop
      {x : EuclideanSpace ℝ (Fin N) | ε ≤ ‖x‖} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_mul_xiParam_atTop hN hp_lo hε).eventually (Iio_mem_nhds hδ)] with t ht hlt x hx
  rw [Pi.zero_apply, dist_zero_left]
  exact (norm_gradient_radialModel_le_of_le_norm hN hp_lo ht hε hx).trans_lt hlt

/-- Near-origin lower bound with `t`-independent constant: for `t ≥ 0`, there exists
`z ∈ (0, 1)` such that for all `r ∈ (0, z)`,
`((1 + β) ^ (-(1 / (p - 1))) / σ) * (1 - (r / z) ^ σ) ≤ r ^ σ * w_t(r)`. -/
theorem exists_near_origin_lower_bound_radialModelProfile {N : ℕ} {p t : ℝ} (hN : 3 ≤ N)
    (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (hp_hi : p < 2) (ht : 0 ≤ t) :
    ∃ z ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo 0 z,
      ((1 + betaParam N p) ^ (-(1 / (p - 1))) / sigmaParam p) *
          (1 - (r / z) ^ sigmaParam p) ≤
        r ^ sigmaParam p * radialModelProfile N p t r := by
  have hp1 : 1 < p := one_lt_p_of_div_lt hN hp_lo
  have hσ : 0 < sigmaParam p := sigmaParam_pos hp1 hp_hi
  have hxi1 : 0 < xiParam N p - 1 := xiParam_sub_one_pos hN hp_lo
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  have hexp_neg : -(1 / (p - 1)) ≤ 0 :=
    neg_nonpos.mpr (one_div_nonneg.mpr (sub_pos.mpr hp1).le)
  have htz0 : Tendsto (fun z : ℝ ↦ t * z ^ (xiParam N p - 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_rpow_nhdsGT_zero hxi1).const_mul t
  have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∈ Ioo 0 1 ∧ t * z ^ (xiParam N p - 1) < 1 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      htz0.eventually (Iio_mem_nhds zero_lt_one)] with z hz1 htz
    exact ⟨hz1, htz⟩
  obtain ⟨z, hz, htz⟩ := hev.exists
  refine ⟨z, hz, fun r hr ↦ ?_⟩
  have hlo := (rpow_mul_radialModelProfile_bounds hN hp_lo hp_hi ht hr.1 hr.2.le hz.2.le).1
  have hrz_lt : (r / z) ^ sigmaParam p ≤ 1 := by
    have hdiv_le : r / z ≤ 1 := (div_le_one hz.1).mpr hr.2.le
    calc
      (r / z) ^ sigmaParam p ≤ (1 : ℝ) ^ sigmaParam p :=
        Real.rpow_le_rpow (div_pos hr.1 hz.1).le hdiv_le hσ.le
      _ = 1 := Real.one_rpow _
  have hc_le : (1 + betaParam N p) ^ (-(1 / (p - 1))) ≤
      (t * z ^ (xiParam N p - 1) + betaParam N p) ^ (-(1 / (p - 1))) := by
    have hpos : 0 < t * z ^ (xiParam N p - 1) + betaParam N p :=
      add_pos_of_nonneg_of_pos (mul_nonneg ht (Real.rpow_nonneg hz.1.le _)) hβ
    exact Real.rpow_le_rpow_of_nonpos hpos (by linarith) hexp_neg
  refine le_trans ?_ hlo
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc_le hσ.le) (sub_nonneg.mpr hrz_lt)

end Asymptotics

/-! ### 5. Annular Harmonic Barrier and Weak Superharmonic Strict Positivity -/

section WeakSuperharmonicPositivity

/-- If `u` solves `-Δ u = g` weakly on an open set `Ω ⊆ ℝ^N` with `g ≥ 0` on `Ω`, then `-u` is
continuous subharmonic (`TauCeti.SubharmonicOn (-u) Ω`). -/
theorem subharmonicOn_neg_of_solvesNegLaplacianOn {N : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N))}
    {u g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : solvesNegLaplacianOn Ω u g) (hg : ∀ x ∈ Ω, 0 ≤ g x) :
    TauCeti.SubharmonicOn (-u) Ω := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨hu_c1, hg_loc, -⟩ := (solvesNegLaplacianOn_def Ω u g).mp hu
  have hv_cont : ContinuousOn (-u) Ω := hu_c1.continuousOn.neg
  have htest := (solvesNegLaplacianOn_iff_laplacian_test hu_c1 hg_loc).mp hu
  refine ⟨hv_cont, fun x hx ↦ ?_⟩
  obtain ⟨R₃, hR₃, hR₃Ω⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hx)
  set R₀ := R₃ / 3
  have hR₀ : 0 < R₀ := by positivity
  have hballΩ : closedBall x (3 * R₀) ⊆ Ω := by
    simpa only [R₀, mul_div_cancel₀ _ (three_ne_zero : (3 : ℝ) ≠ 0)] using hR₃Ω
  refine Eventually.frequently ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hR₀)] with r hr
  set B₃ := ball x (3 * R₀)
  set f := B₃.indicator (-u)
  have hf_int : Integrable f volume :=
    (((hv_cont.mono hballΩ).integrableOn_compact (isCompact_closedBall x (3 * R₀))).mono_set
      ball_subset_closedBall).integrable_indicator measurableSet_ball
  set φ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking hR₀
  have hφR : ∀ n, (φ n).rOut ≤ R₀ := fun n ↦ by
    simp only [φ, ContDiffBump.rOut_shrinking]
    exact div_le_self hR₀.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  set U : ℕ → E → ℝ := fun n ↦ (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have hU_smooth : ∀ n, ContDiff ℝ ∞ (U n) := fun n ↦
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed
      hf_int.locallyIntegrable
  have hΔ_nonneg : ∀ n, ∀ y ∈ ball x r, 0 ≤ Δ (U n) y := by
    intro n y hy
    have hy_sub : closedBall y (φ n).rOut ⊆ B₃ := fun t ht ↦ by
      rw [mem_ball] at hy ⊢
      linarith [dist_triangle t y x, mem_closedBall.mp ht, hφR n, hr.2]
    set ρ : E → ℝ := (φ n).normed volume
    set ψ_fun : E → ℝ := fun t ↦ ρ (y - t)
    have hψ_supp : tsupport ψ_fun ⊆ closedBall y (φ n).rOut := by
      refine closure_minimal (fun t ht ↦ ?_) isClosed_closedBall
      have hmem : y - t ∈ Function.support ρ := ht
      rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff, ← dist_eq_norm] at hmem
      exact mem_closedBall'.mpr hmem.le
    let ψ : 𝓓(Ω, ℝ) := ⟨ψ_fun, (φ n).contDiff_normed.comp (contDiff_const.sub contDiff_id),
      (isCompact_closedBall y (φ n).rOut).of_isClosed_subset (isClosed_tsupport _) hψ_supp,
      hψ_supp.trans (hy_sub.trans (ball_subset_closedBall.trans hballΩ))⟩
    have hΔψ : ∀ t, Δ (ψ : E → ℝ) t = Δ ρ (y - t) := by
      have hcomp : (ψ : E → ℝ) =
          (fun s ↦ ρ (s + y)) ∘ (LinearIsometryEquiv.neg ℝ (E := E)) := by
        ext t
        change ρ (y - t) = ρ (-t + y)
        rw [neg_add_eq_sub]
      intro t
      rw [hcomp, laplacian_comp_linearIsometryEquiv_right, laplacian_comp_add_right]
      simp [neg_add_eq_sub]
    have hconv_eq : Δ (U n) y = ∫ t, -Δ (ψ : E → ℝ) t * u t := by
      dsimp only [U]
      rw [← MeasureTheory.convolution_flip,
        HasCompactSupport.laplacian_convolution_right _ (φ n).hasCompactSupport_normed
          hf_int.locallyIntegrable (φ n).contDiff_normed,
        MeasureTheory.convolution_def]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← hΔψ t]
      by_cases ht : t ∈ closedBall y (φ n).rOut
      · have htB : t ∈ B₃ := hy_sub ht
        simp only [f, indicator_of_mem htB, Pi.neg_apply]
        ring
      · have hψ0 : Δ (ψ : E → ℝ) t = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦
            ht (hψ_supp (tsupport_laplacian_subset _ h))
        rw [hψ0, zero_mul, neg_zero, zero_mul]
    rw [hconv_eq, htest ψ]
    refine integral_nonneg fun t ↦ ?_
    dsimp only [Pi.zero_apply]
    by_cases htΩ : t ∈ (Ω : Set E)
    · exact mul_nonneg ((φ n).nonneg_normed (y - t)) (hg t htΩ)
    · have hψ0 : (ψ : E → ℝ) t = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ htΩ (ψ.tsupport_subset h)
      rw [hψ0, zero_mul]
  have hmean_n : ∀ n, U n x ≤ ⨍ z in ball x r, U n z := fun n ↦
    TauCeti.le_setAverage_ball_of_laplacian_nonneg
      ((hU_smooth n).of_le (by simp)).contDiffOn
      (hU_smooth n).continuous.continuousOn (hΔ_nonneg n) hr.1
  have hunif_big := ContDiffBump.tendstoUniformlyOn_convolution_indicator_ball (μ := volume)
    (x := x) (r := 3 * R₀) (by positivity) (V := -u)
    (hv_cont.mono (ball_subset_closedBall.trans hballΩ))
    (ContDiffBump.tendsto_rOut_shrinking hR₀)
  have hball_sub : ball x r ⊆ ball x (3 * R₀ / 2) :=
    ball_subset_ball (by linarith [hr.2])
  have hunif : TendstoUniformlyOn U (-u) atTop (ball x r) := by
    have hunif' := hunif_big.mono hball_sub
    rw [Metric.tendstoUniformlyOn_iff] at hunif' ⊢
    intro ε hε
    filter_upwards [hunif' ε hε] with n hn z hz
    have hzB : z ∈ B₃ := ball_subset_ball (by linarith [hr.2]) hz
    have hUeq : U n z =
        (f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (φ n).normed volume) z := by
      dsimp only [U]
      rw [← MeasureTheory.convolution_flip]
    rw [hUeq, ← indicator_of_mem hzB (-u)]
    exact hn z hz
  have hux : Tendsto (fun n ↦ U n x) atTop (𝓝 (-u x)) :=
    hunif.tendsto_at (mem_ball_self hr.1)
  have havg : Tendsto (fun n ↦ ⨍ z in ball x r, U n z) atTop (𝓝 (⨍ z in ball x r, -u z)) := by
    simp only [setAverage_eq]
    refine Tendsto.const_smul ?_ (volume.real (ball x r))⁻¹
    rw [Metric.tendsto_nhds]
    intro ε hε
    set V_ball := volume.real (ball x r)
    have hV_pos : 0 < V_ball :=
      ENNReal.toReal_pos (measure_ball_pos volume x hr.1).ne' measure_ball_lt_top.ne
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    filter_upwards [hunif (ε / (2 * V_ball)) (by positivity)] with n hn
    have hUn_int : IntegrableOn (U n) (ball x r) volume :=
      ((hU_smooth n).continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall x r)).mono_set ball_subset_closedBall
    have hsub_cb : closedBall x r ⊆ Ω :=
      (closedBall_subset_closedBall (by linarith [hr.2])).trans hballΩ
    have hv_int : IntegrableOn (-u) (ball x r) volume :=
      ((hv_cont.mono hsub_cb).integrableOn_compact
        (isCompact_closedBall x r)).mono_set ball_subset_closedBall
    have hsub_int : (∫ z in ball x r, U n z) - ∫ z in ball x r, -u z =
        ∫ z in ball x r, (U n z - (-u) z) := (integral_sub hUn_int hv_int).symm
    rw [Real.dist_eq, hsub_int, ← Real.norm_eq_abs]
    calc
      ‖∫ z in ball x r, (U n z - (-u) z)‖ ≤ ∫ z in ball x r, ‖U n z - (-u) z‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _ in ball x r, ε / (2 * V_ball) := by
        refine setIntegral_mono_on (hUn_int.sub hv_int).norm
          (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball fun z hz ↦ ?_
        rw [Real.norm_eq_abs, abs_sub_comm, ← Real.dist_eq]
        exact (hn z hz).le
      _ = V_ball * (ε / (2 * V_ball)) := by simp [V_ball]
      _ = ε / 2 := by
        have hV' : V_ball ≠ 0 := hV_pos.ne'
        field_simp
      _ < ε := half_lt_self hε
  exact le_of_tendsto_of_tendsto hux havg (Eventually.of_forall hmean_n)

/-- **Strict positivity of weak superharmonic solutions on `B_1 \ {0}`.**
If `3 ≤ N`, `0 < ε < 1`, `u` solves `-Δ u = g ≥ 0` weakly on `B_1 \ {0}`, `u` is continuous on
`B̄_1 \ {0}`, vanishes on `∂B_1`, and is strictly positive on `{x | 0 < ‖x‖ ≤ ε}`, then `u > 0`
everywhere on `B_1 \ {0}`. -/
theorem pos_on_puncturedBall_of_weak_superharmonic {N : ℕ} {ε : ℝ}
    (hN : 3 ≤ N) (hε0 : 0 < ε) (hε1 : ε < 1)
    {u g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_sol : solvesNegLaplacianOn (puncturedBallOpens N 1) u g)
    (hg_nonneg : ∀ x ∈ puncturedBall N 1, 0 ≤ g x)
    (hu_cont : ContinuousOn u (puncturedClosedBall N 1))
    (hu_bdry : ∀ x ∈ sphere 0 1, u x = 0)
    (hu_inner : ∀ x, 0 < ‖x‖ → ‖x‖ ≤ ε → 0 < u x) :
    ∀ x ∈ puncturedBall N 1, 0 < u x := by
  let E := EuclideanSpace ℝ (Fin N)
  have hfin : 0 < Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin]
    omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hfin
  intro x hx
  obtain ⟨hx1, hx0⟩ := mem_puncturedBall_iff.mp hx
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  rcases le_or_gt ‖x‖ ε with hx_le | hx_gt
  · exact hu_inner x hx_pos hx_le
  -- Attain a strictly positive minimum `δ > 0` of `u` on the compact inner sphere `sphere 0 ε`.
  have hsph_nonempty : (sphere (0 : E) ε).Nonempty := NormedSpace.sphere_nonempty.mpr hε0.le
  have hsph_sub : sphere (0 : E) ε ⊆ puncturedClosedBall N 1 := fun y hy ↦ by
    rw [mem_sphere_zero_iff_norm] at hy
    rw [mem_puncturedClosedBall_iff]
    exact ⟨by linarith, fun h0 ↦ by simp [h0] at hy; linarith⟩
  obtain ⟨x_min, hxmin_sph, hxmin⟩ :=
    (isCompact_sphere (0 : E) ε).exists_isMinOn hsph_nonempty (hu_cont.mono hsph_sub)
  set δ := u x_min
  have hxmin_norm : ‖x_min‖ = ε := mem_sphere_zero_iff_norm.mp hxmin_sph
  have hδ_pos : 0 < δ := hu_inner x_min (hxmin_norm ▸ hε0) hxmin_norm.le
  -- Construct the fundamental-solution annular harmonic barrier `Φ(y) = c * (‖y‖^(2 - N) - 1)`.
  set α : ℝ := 2 - (N : ℝ)
  have hα_neg : α < 0 := by
    have hN' : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    dsimp only [α]
    linarith
  have hε_α : 1 < ε ^ α := by
    calc
      (1 : ℝ) = (1 : ℝ) ^ α := (Real.one_rpow α).symm
      _ < ε ^ α := Real.rpow_lt_rpow_of_neg hε0 hε1 hα_neg
  have hx_α : 1 < ‖x‖ ^ α := by
    calc
      (1 : ℝ) = (1 : ℝ) ^ α := (Real.one_rpow α).symm
      _ < ‖x‖ ^ α := Real.rpow_lt_rpow_of_neg hx_pos hx1 hα_neg
  set c := δ / (ε ^ α - 1)
  have hc_pos : 0 < c := div_pos hδ_pos (sub_pos.mpr hε_α)
  set Φ : E → ℝ := fun y ↦ c * (‖y‖ ^ α - 1)
  -- Compare `Φ` (harmonic) and `u` (weakly superharmonic) on the open annulus `{ε < ‖y‖ < 1}`.
  set U : Set E := {y : E | ε < ‖y‖ ∧ ‖y‖ < 1}
  set K : Set E := {y : E | ε ≤ ‖y‖ ∧ ‖y‖ ≤ 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hU_bdd : Bornology.IsBounded U :=
    (Metric.isBounded_ball (x := (0 : E)) (r := 1)).subset fun _ hy ↦
      mem_ball_zero_iff.mpr hy.2
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hclU_sub_K : closure U ⊆ K :=
    closure_minimal (fun _ hy ↦ ⟨hy.1.le, hy.2.le⟩) hK_closed
  have hK_sub_ne : K ⊆ ({0}ᶜ : Set E) := fun y hy h0 ↦ by
    have hle : ε ≤ ‖y‖ := hy.1
    rw [mem_singleton_iff.mp h0, norm_zero] at hle
    linarith
  have hK_sub_pcb : K ⊆ puncturedClosedBall N 1 := fun y hy ↦
    mem_puncturedClosedBall_iff.mpr ⟨hy.2, hK_sub_ne hy⟩
  have hΦ_sub : TauCeti.SubharmonicOn Φ U := by
    have hpow_harm : HarmonicOnNhd (fun y : E ↦ ‖y‖ ^ α) U := by
      intro y hy
      have hy0 : y ≠ 0 := hK_sub_ne ⟨hy.1.le, hy.2.le⟩
      have hh := TauCeti.harmonicAt_norm_rpow_two_sub_finrank (E := E) hy0
      rwa [finrank_euclideanSpace_fin] at hh
    have hsub_harm : HarmonicOnNhd (fun y : E ↦ ‖y‖ ^ α - 1) U :=
      hpow_harm.sub (harmonicOnNhd_const 1)
    exact (hsub_harm.subharmonicOn).const_smul hc_pos.le
  have hΦ_cont : ContinuousOn Φ (closure U) := by
    refine ContinuousOn.const_smul (ContinuousOn.sub (fun y hy ↦ ?_) continuousOn_const) c
    have hy0 : y ≠ 0 := hK_sub_ne (hclU_sub_K hy)
    exact ((Real.continuousAt_rpow_const ‖y‖ α (Or.inl (norm_ne_zero_iff.mpr hy0))).comp
      continuous_norm.continuousAt).continuousWithinAt
  have hu_sub_neg : TauCeti.SubharmonicOn (-u) U := by
    have hsub_all := subharmonicOn_neg_of_solvesNegLaplacianOn hu_sol fun y hy ↦
      hg_nonneg y (mem_puncturedBall_iff.mpr (mem_puncturedBallOpens_iff.mp hy))
    exact hsub_all.mono fun y hy ↦
      mem_puncturedBallOpens_iff.mpr ⟨hy.2, hK_sub_ne ⟨hy.1.le, hy.2.le⟩⟩
  have hfr : ∀ y ∈ frontier U, Φ y ≤ u y := by
    intro y hy
    rw [hU_open.frontier_eq] at hy
    have hyK : y ∈ K := hclU_sub_K hy.1
    have hy_notU : y ∉ U := hy.2
    rcases eq_or_lt_of_le hyK.1 with h_eq_ε | h_gt_ε
    · have hys : y ∈ sphere (0 : E) ε := mem_sphere_zero_iff_norm.mpr h_eq_ε.symm
      have hΦy : Φ y = δ := by
        dsimp only [Φ, c]
        rw [← h_eq_ε, div_mul_cancel₀ _ (sub_pos.mpr hε_α).ne']
      rw [hΦy]
      exact hxmin hys
    · have h_eq_1 : ‖y‖ = 1 :=
        le_antisymm hyK.2 (not_lt.mp fun hlt ↦ hy_notU ⟨h_gt_ε, hlt⟩)
      have hys : y ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.mpr h_eq_1
      have hΦy : Φ y = 0 := by
        dsimp only [Φ]
        rw [h_eq_1, Real.one_rpow, sub_self, mul_zero]
      rw [hΦy, hu_bdry y hys]
  have hcomp := hΦ_sub.le_of_le_frontier_of_subharmonicOn_neg
    hU_open hU_bdd hΦ_cont hu_sub_neg (hu_cont.mono (hclU_sub_K.trans hK_sub_pcb)) hfr
  have hx_cl : x ∈ closure U := subset_closure ⟨hx_gt, hx1⟩
  have hΦx_pos : 0 < Φ x := mul_pos hc_pos (sub_pos.mpr hx_α)
  exact hΦx_pos.trans_le (hcomp x hx_cl)

end WeakSuperharmonicPositivity

end Papers.arxiv_2503_09818
