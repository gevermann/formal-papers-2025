module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taha El Bakkali El Kadi, Omar Saadi, "On
   the Almost Sure Convergence of the Stochastic Three Points Algorithm", arXiv:2501.13886v5,
   https://arxiv.org/abs/2501.13886v5. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2501_13886.Setup

import Papers.arxiv_2501_13886.SequenceLemmas

/-!
# Convergence Analysis of Stochastic Three Points for Smooth Convex Functions

Formalizes the expectation and almost-sure objective-gap convergence rates of the Stochastic Three
Points (STP) algorithm for smooth convex functions with a global minimizer and a bounded sublevel
set under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_13886.sublevelRadius`,
  `Papers.arxiv_2501_13886.bddAbove_image_dualNorm_sublevelSet`,
  `Papers.arxiv_2501_13886.dualNorm_sub_le_sublevelRadius`,
  `Papers.arxiv_2501_13886.sublevelRadius_nonneg`,
  `Papers.arxiv_2501_13886.sublevelRadius_eq_zero_iff`: dual-norm radius
  $R = \sup_{\theta \in L(\theta^1)} \|\theta - \theta^*\|_{\mathcal{D}}^*$ of the initial sublevel
  set.
* `Papers.arxiv_2501_13886.sub_le_sublevelRadius_mul_gradNorm`,
  `Papers.arxiv_2501_13886.stp_sub_le_sublevelRadius_mul_gradNorm`: sublevel gradient-dominance
  inequality $f(\theta^t) - f(\theta^*) \le R \|\nabla f(\theta^t)\|_{\mathcal{D}}$.
* `Papers.arxiv_2501_13886.condExp_stp_sub_filtration_le`,
  `Papers.arxiv_2501_13886.condExp_stp_sub_theta_le`,
  `Papers.arxiv_2501_13886.integral_stp_sub_succ_le`: one-step conditional and unconditional
  expected objective-gap recursions.
* `Papers.arxiv_2501_13886.convexRateConst`,
  `Papers.arxiv_2501_13886.integral_stp_sub_le_div_of_inv_step`,
  `Papers.arxiv_2501_13886.integral_stp_sub_le_div_of_radius_range`,
  `Papers.arxiv_2501_13886.integral_stp_sub_le_div_of_two_mul_radius`,
  `Papers.arxiv_2501_13886.integral_stp_sub_isBigO_const_mul_dim_div_of_radius_range`,
  `Papers.arxiv_2501_13886.integral_stp_sub_isBigO_dim_div_of_two_mul_radius`: non-asymptotic
  $O(1 / T)$ and $O(d / T)$ expected objective-gap convergence rates under diminishing step sizes
  $\alpha_t = \alpha_0 / t$.
* `Papers.arxiv_2501_13886.ae_stp_sub_isLittleO_rpow`,
  `Papers.arxiv_2501_13886.ae_forall_stp_sub_isLittleO_rpow`,
  `Papers.arxiv_2501_13886.ae_stp_sub_isLittleO_rpow_of_eq`,
  `Papers.arxiv_2501_13886.not_ae_stp_sub_isLittleO_of_bigO_only_thm5`: almost-sure polynomial
  convergence rate $f(\theta^T) - f(\theta^*) = o(1 / T^{1-\varepsilon})$ under
  $\alpha_t = \Theta(1 / t^{1-\beta})$ and sharpness counterexample on $\mathbb{R}^1$ under
  $\alpha_t = O(1 / t^{1-\beta})$ alone.

## Source correspondence

Read against `arXiv:2501.13886v5` (Section 4 and Appendix A):

* Sublevel dual-norm radius $R$ and Section 4, Equation (2): `sublevelRadius`,
  `bddAbove_image_dualNorm_sublevelSet`, `sub_le_sublevelRadius_mul_gradNorm`,
  `stp_sub_le_sublevelRadius_mul_gradNorm`.
* Section 4, Theorem 4 and Appendix A, Equation (5): `convexRateConst`,
  `condExp_stp_sub_filtration_le`, `condExp_stp_sub_theta_le`, `integral_stp_sub_succ_le`,
  `integral_stp_sub_le_div_of_inv_step`, `integral_stp_sub_le_div_of_two_mul_radius`,
  `integral_stp_sub_isBigO_dim_div_of_two_mul_radius`.
* Section 4, Remark 5: `integral_stp_sub_le_div_of_radius_range`,
  `integral_stp_sub_isBigO_const_mul_dim_div_of_radius_range`.
* Section 4, Theorem 5: `ae_stp_sub_isLittleO_rpow`,
  `ae_forall_stp_sub_isLittleO_rpow`, `ae_stp_sub_isLittleO_rpow_of_eq`,
  `not_ae_stp_sub_isLittleO_of_bigO_only_thm5`.

## Formalization notes

* In `arXiv:2501.13886v5` (Section 4, Theorem 5), the step-size condition is written
  $\alpha_t = O(1 / t^{1-\beta})$ (inheriting the upper-bound notation of Appendix A, Lemma 8),
  without a matching lower bound. For summable positive step sizes such as
  $\alpha_t = 2^{-t} = O(1 / t^{1-\beta})$ ($\beta = 1/4$), the STP algorithm on
  $f(x) = \frac{1}{2}\|x\|_2^2$ on $\mathbb{R}^1$ initialized at $\theta^1 = 2 e_0$ with Rademacher
  search directions on $\{\pm e_0\}$ satisfies all standing and local assumptions, yet remains
  bounded away from the minimizer ($\|\theta^T\|_2 \ge 1$ and $f(\theta^T) - f(0) \ge 1/2$ almost
  surely for all $T \ge 1$), violating $f(\theta^T) - f(\theta^*) = o(1 / T^{1-\varepsilon})$ for
  $\varepsilon = 3/4 \in (2\beta, 1)$ (`not_ae_stp_sub_isLittleO_of_bigO_only_thm5`). Repaired
  under $\alpha_t = \Theta(1 / t^{1-\beta})$ in `ae_stp_sub_isLittleO_rpow`.
-/

public section

namespace Papers.arxiv_2501_13886

open Asymptotics Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### Section 1: Dual-norm sublevel radius and convex gradient dominance -/

section SublevelRadius

variable {d : ℕ}

/-- Dual-norm radius `R = sup_{θ ∈ L(θ₁)} ‖θ - θStar‖_D^*` of the initial sublevel set
`sublevelSet f θ₁` around a reference point `θStar`. -/
noncomputable def sublevelRadius (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (θ₁ θStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun θ ↦ dualNorm normD (θ - θStar)) '' sublevelSet f θ₁)

theorem sublevelRadius_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (θ₁ θStar : EuclideanSpace ℝ (Fin d)) :
    sublevelRadius f normD θ₁ θStar =
      sSup ((fun θ ↦ dualNorm normD (θ - θStar)) '' sublevelSet f θ₁) := by rfl

/-- Under `IsConvexWithBoundedSublevel f` and `IsVectorNorm normD` in positive dimension, the dual
distances `θ ↦ dualNorm normD (θ - θStar)` are bounded above on `sublevelSet f θ₁`. -/
theorem bddAbove_image_dualNorm_sublevelSet [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hcvx : IsConvexWithBoundedSublevel f)
    {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} (hN : IsVectorNorm normD)
    (θ₁ θStar : EuclideanSpace ℝ (Fin d)) :
    BddAbove ((fun θ ↦ dualNorm normD (θ - θStar)) '' sublevelSet f θ₁) :=
  ((hcvx.isCompact_sublevelSet θ₁).image
    (hN.continuous_dualNorm.comp (continuous_id.sub continuous_const))).bddAbove

/-- Every point `θ ∈ sublevelSet f θ₁` has dual distance to `θStar` at most
`sublevelRadius f normD θ₁ θStar`. -/
theorem dualNorm_sub_le_sublevelRadius [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hcvx : IsConvexWithBoundedSublevel f)
    {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} (hN : IsVectorNorm normD)
    {θ₁ θ : EuclideanSpace ℝ (Fin d)} (θStar : EuclideanSpace ℝ (Fin d))
    (hθ : θ ∈ sublevelSet f θ₁) :
    dualNorm normD (θ - θStar) ≤ sublevelRadius f normD θ₁ θStar := by
  rw [sublevelRadius_def]
  exact le_csSup (bddAbove_image_dualNorm_sublevelSet hcvx hN θ₁ θStar) ⟨θ, hθ, rfl⟩

/-- Nonnegativity of `sublevelRadius f normD θ₁ θStar` in positive dimension. -/
theorem sublevelRadius_nonneg [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hcvx : IsConvexWithBoundedSublevel f)
    {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} (hN : IsVectorNorm normD)
    (θ₁ θStar : EuclideanSpace ℝ (Fin d)) :
    0 ≤ sublevelRadius f normD θ₁ θStar :=
  (hN.dualNorm_nonneg (θ₁ - θStar)).trans
    (dualNorm_sub_le_sublevelRadius hcvx hN θStar (self_mem_sublevelSet f θ₁))

/-- In positive dimension, `sublevelRadius f normD θ₁ θStar = 0` if and only if the sublevel set
`sublevelSet f θ₁` collapses to the singleton `{θStar}`. -/
theorem sublevelRadius_eq_zero_iff [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hcvx : IsConvexWithBoundedSublevel f)
    {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} (hN : IsVectorNorm normD)
    {θ₁ θStar : EuclideanSpace ℝ (Fin d)} :
    sublevelRadius f normD θ₁ θStar = 0 ↔ sublevelSet f θ₁ = {θStar} := by
  refine ⟨fun hR ↦ ?_, fun hset ↦ ?_⟩
  · have hmem_eq : ∀ θ ∈ sublevelSet f θ₁, θ = θStar := fun θ hθ ↦ by
      have hle := (dualNorm_sub_le_sublevelRadius hcvx hN θStar hθ).trans_eq hR
      have h0 : dualNorm normD (θ - θStar) = 0 :=
        le_antisymm hle (hN.dualNorm_nonneg (θ - θStar))
      exact sub_eq_zero.1 (hN.dualNorm_eq_zero_iff.1 h0)
    have hθ₁ : θ₁ = θStar := hmem_eq θ₁ (self_mem_sublevelSet f θ₁)
    refine Subset.antisymm (fun θ hθ ↦ mem_singleton_iff.2 (hmem_eq θ hθ)) ?_
    rw [singleton_subset_iff, ← hθ₁]
    exact self_mem_sublevelSet f θ₁
  · rw [sublevelRadius_def, hset, image_singleton, sub_self, hN.dualNorm_eq_zero_iff.2 rfl,
      csSup_singleton]

/-- If `sublevelRadius f normD θ₁ θStar = 0`, every `θ ∈ sublevelSet f θ₁` equals `θStar`. -/
theorem eq_of_sublevelRadius_eq_zero [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hcvx : IsConvexWithBoundedSublevel f)
    {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} (hN : IsVectorNorm normD)
    {θ₁ θStar θ : EuclideanSpace ℝ (Fin d)} (hR : sublevelRadius f normD θ₁ θStar = 0)
    (hθ : θ ∈ sublevelSet f θ₁) : θ = θStar := by
  rw [(sublevelRadius_eq_zero_iff hcvx hN).1 hR, mem_singleton_iff] at hθ
  exact hθ

/-- Convex sublevel gradient-dominance inequality: for every `θ ∈ sublevelSet f θ₁`,
`f θ - f θStar ≤ sublevelRadius f normD θ₁ θStar * normD (∇ f θ)`. -/
theorem sub_le_sublevelRadius_mul_gradNorm [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hcvx : IsConvexWithBoundedSublevel f)
    {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} (hN : IsVectorNorm normD)
    {θ₁ θ : EuclideanSpace ℝ (Fin d)} (θStar : EuclideanSpace ℝ (Fin d))
    (hθ : θ ∈ sublevelSet f θ₁) :
    f θ - f θStar ≤ sublevelRadius f normD θ₁ θStar * normD (∇ f θ) := by
  have hsupp : f θ + ⟪∇ f θ, θStar - θ⟫ ≤ f θStar :=
    (isConvexWithBoundedSublevel_iff.1 hcvx).2.1 θ θStar
  have hinner : f θ - f θStar ≤ ⟪∇ f θ, θ - θStar⟫ := by
    have hneg : ⟪∇ f θ, θStar - θ⟫ = -⟪∇ f θ, θ - θStar⟫ := by
      rw [show θStar - θ = -(θ - θStar) by abel, inner_neg_right]
    linarith
  calc f θ - f θStar
      ≤ ⟪∇ f θ, θ - θStar⟫ := hinner
    _ ≤ normD (∇ f θ) * dualNorm normD (θ - θStar) :=
        hN.inner_le_mul_dualNorm (∇ f θ) (θ - θStar)
    _ ≤ normD (∇ f θ) * sublevelRadius f normD θ₁ θStar :=
        mul_le_mul_of_nonneg_left (dualNorm_sub_le_sublevelRadius hcvx hN θStar hθ)
          (apply_nonneg normD (∇ f θ))
    _ = sublevelRadius f normD θ₁ θStar * normD (∇ f θ) := mul_comm _ _

/-- Along any STP trajectory `θ`, every iterate `t ≥ 1` remains in `sublevelSet f θ₁` and satisfies
`f (θ t ω) - f θStar ≤ sublevelRadius f normD θ₁ θStar * normD (∇ f (θ t ω))`. -/
theorem stp_sub_le_sublevelRadius_mul_gradNorm [NeZero d]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hcvx : IsConvexWithBoundedSublevel f)
    {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} (hN : IsVectorNorm normD)
    {θ₁ : EuclideanSpace ℝ (Fin d)} (θStar : EuclideanSpace ℝ (Fin d))
    {α : ℕ → ℝ} {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {hs : ∀ t ≥ 1, Measurable (s t)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    f (θ t ω) - f θStar ≤ sublevelRadius f normD θ₁ θStar * normD (∇ f (θ t ω)) :=
  sub_le_sublevelRadius_mul_gradNorm hcvx hN θStar (hθ.mem_sublevelSet_init ht ω)

end SublevelRadius

/-! ### Section 2: One-step convex objective-gap recursions -/

section ConvexOneStep

variable {d : ℕ} [NeZero d] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {D : Measure (EuclideanSpace ℝ (Fin d))}
  {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {L μD : ℝ}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ₁ θStar : EuclideanSpace ℝ (Fin d)}
  {α : ℕ → ℝ} {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {hs : ∀ t ≥ 1, Measurable (s t)}
  {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

/-- Conditional one-step expected objective-gap decrease with respect to `stpFiltration s hs t` for
smooth convex objectives with bounded sublevel sets:
`P[f(θ^{t+1}) - f(θStar) | ℱ_t] ≤ᵐ[P] (1 - α_t μ_D / R) (f(θ^t) - f(θStar)) + L α_t^2 / 2`. -/
theorem condExp_stp_sub_filtration_le (hf : IsLSmooth L f)
    (hcvx : IsConvexWithBoundedSublevel f) (hD : IsSearchDistribution D normD μD)
    (hB : IsUnitBallSupported D) (hS : IsIIDSample P D s)
    (hθ : IsSTPTrajectory f θ₁ α s hs θ) {t : ℕ} (ht : 1 ≤ t) (hα : 0 ≤ α t) :
    P[fun ω ↦ f (θ (t + 1) ω) - f θStar | stpFiltration s hs t] ≤ᵐ[P]
      fun ω ↦ (1 - α t * (μD / sublevelRadius f normD θ₁ θStar)) * (f (θ t ω) - f θStar) +
        L * (α t) ^ 2 / 2 := by
  have : IsProbabilityMeasure P := (isIIDSample_iff.1 hS).1
  set R := sublevelRadius f normD θ₁ θStar
  have hR_nonneg : 0 ≤ R := sublevelRadius_nonneg hcvx hD.isVectorNorm θ₁ θStar
  rcases eq_or_lt_of_le hR_nonneg with hR0 | hR_pos
  · have hzero_succ : (fun ω ↦ f (θ (t + 1) ω) - f θStar) = 0 := by
      ext ω
      have hω := eq_of_sublevelRadius_eq_zero hcvx hD.isVectorNorm hR0.symm
        (hθ.mem_sublevelSet_init (t := t + 1) (by omega) ω)
      simp [hω]
    rw [hzero_succ, condExp_zero]
    refine Eventually.of_forall fun ω ↦ ?_
    have hω := eq_of_sublevelRadius_eq_zero hcvx hD.isVectorNorm hR0.symm
      (hθ.mem_sublevelSet_init ht ω)
    have hL : 0 ≤ L := hf.nonneg
    simp only [Pi.zero_apply, hω, sub_self, mul_zero, zero_add]
    positivity
  · have hint_succ : Integrable (fun ω ↦ f (θ (t + 1) ω)) P :=
      hθ.integrable_apply hf.continuous hcvx.bddBelow (by omega)
    have hsub := condExp_sub hint_succ (integrable_const (f θStar)) (stpFiltration s hs t)
    have hconst : P[fun _ : Ω ↦ f θStar | stpFiltration s hs t] = fun _ ↦ f θStar :=
      condExp_const ((stpFiltration s hs).le t) (f θStar)
    have hstep := condExp_stp_filtration_le hcvx.bddBelow hf hD hB hS hθ ht hα
    filter_upwards [hsub, hstep] with ω hsubω hstepω
    rw [hconst] at hsubω
    change P[fun ω ↦ f (θ (t + 1) ω) - f θStar | stpFiltration s hs t] ω =
      P[fun ω ↦ f (θ (t + 1) ω) | stpFiltration s hs t] ω - f θStar at hsubω
    have hdom := stp_sub_le_sublevelRadius_mul_gradNorm hcvx hD.isVectorNorm θStar hθ ht ω
    have hdiv : (f (θ t ω) - f θStar) / R ≤ normD (∇ f (θ t ω)) :=
      (div_le_iff₀ hR_pos).2 (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hdiv (mul_nonneg hD.pos.le hα)
    have halg : μD * α t * ((f (θ t ω) - f θStar) / R) =
        α t * (μD / R) * (f (θ t ω) - f θStar) := by ring
    linarith

/-- Conditional one-step expected objective-gap decrease conditioned on the current iterate
σ-algebra `MeasurableSpace.comap (θ t) inferInstance`. -/
theorem condExp_stp_sub_theta_le (hf : IsLSmooth L f)
    (hcvx : IsConvexWithBoundedSublevel f) (hD : IsSearchDistribution D normD μD)
    (hB : IsUnitBallSupported D) (hS : IsIIDSample P D s)
    (hθ : IsSTPTrajectory f θ₁ α s hs θ) {t : ℕ} (ht : 1 ≤ t) (hα : 0 ≤ α t) :
    P[fun ω ↦ f (θ (t + 1) ω) - f θStar | MeasurableSpace.comap (θ t) inferInstance] ≤ᵐ[P]
      fun ω ↦ (1 - α t * (μD / sublevelRadius f normD θ₁ θStar)) * (f (θ t ω) - f θStar) +
        L * (α t) ^ 2 / 2 := by
  have : IsProbabilityMeasure P := (isIIDSample_iff.1 hS).1
  let mθ : MeasurableSpace Ω := MeasurableSpace.comap (θ t) inferInstance
  have hmθ_le_filt : mθ ≤ stpFiltration s hs t := ((isSTPTrajectory_iff.1 hθ).2.1 t ht).comap_le
  have hm_filt : stpFiltration s hs t ≤ mΩ := (stpFiltration s hs).le t
  have hfilt := condExp_stp_sub_filtration_le (θStar := θStar) hf hcvx hD hB hS hθ ht hα
  set R := sublevelRadius f normD θ₁ θStar
  let rhs : Ω → ℝ :=
    fun ω ↦ (1 - α t * (μD / R)) * (f (θ t ω) - f θStar) + L * (α t) ^ 2 / 2
  have hi_curr : Integrable (fun ω ↦ f (θ t ω)) P :=
    hθ.integrable_apply hf.continuous hcvx.bddBelow ht
  have hrhs_int : Integrable rhs P :=
    ((hi_curr.sub (integrable_const (f θStar))).const_mul (1 - α t * (μD / R))).add
      (integrable_const _)
  have hrhs_meas : StronglyMeasurable[mθ] rhs := by
    let φ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ (1 - α t * (μD / R)) * (f x - f θStar) + L * (α t) ^ 2 / 2
    have hφ : Measurable φ :=
      ((measurable_const.mul (hf.continuous.measurable.sub measurable_const)).add measurable_const)
    exact (hφ.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have htower := condExp_condExp_of_le (μ := P)
    (f := fun ω ↦ f (θ (t + 1) ω) - f θStar) hmθ_le_filt hm_filt
  have hmono := condExp_mono (m := mθ) integrable_condExp hrhs_int hfilt
  have hid : P[rhs | mθ] = rhs :=
    condExp_of_stronglyMeasurable (hmθ_le_filt.trans hm_filt) hrhs_meas hrhs_int
  exact htower.symm.trans_le (hmono.trans_eq (EventuallyEq.of_eq hid))

/-- Unconditional one-step expected objective-gap recursion:
`(∫ ω, f(θ^{t+1} ω) ∂P - f(θStar)) ≤ (1 - α_t μ_D / R) (∫ ω, f(θ^t ω) ∂P - f(θStar)) + L α_t^2 / 2`.
-/
theorem integral_stp_sub_succ_le (hf : IsLSmooth L f)
    (hcvx : IsConvexWithBoundedSublevel f) (hD : IsSearchDistribution D normD μD)
    (hB : IsUnitBallSupported D) (hS : IsIIDSample P D s)
    (hθ : IsSTPTrajectory f θ₁ α s hs θ) {t : ℕ} (ht : 1 ≤ t) (hα : 0 ≤ α t) :
    ∫ ω, f (θ (t + 1) ω) ∂P - f θStar ≤
      (1 - α t * (μD / sublevelRadius f normD θ₁ θStar)) *
        (∫ ω, f (θ t ω) ∂P - f θStar) + L * (α t) ^ 2 / 2 := by
  have : IsProbabilityMeasure P := (isIIDSample_iff.1 hS).1
  have hfilt := condExp_stp_sub_filtration_le (θStar := θStar) hf hcvx hD hB hS hθ ht hα
  set R := sublevelRadius f normD θ₁ θStar
  have hi_succ : Integrable (fun ω ↦ f (θ (t + 1) ω)) P :=
    hθ.integrable_apply hf.continuous hcvx.bddBelow (by omega)
  have hi_curr : Integrable (fun ω ↦ f (θ t ω)) P :=
    hθ.integrable_apply hf.continuous hcvx.bddBelow ht
  have hi_gap_curr : Integrable (fun ω ↦ f (θ t ω) - f θStar) P :=
    hi_curr.sub (integrable_const (f θStar))
  have hi_rhs : Integrable
      (fun ω ↦ (1 - α t * (μD / R)) * (f (θ t ω) - f θStar) + L * (α t) ^ 2 / 2) P :=
    (hi_gap_curr.const_mul (1 - α t * (μD / R))).add (integrable_const _)
  have hint_le := integral_mono_ae integrable_condExp hi_rhs hfilt
  rw [integral_condExp ((stpFiltration s hs).le t)] at hint_le
  have hlhs : ∫ ω, (f (θ (t + 1) ω) - f θStar) ∂P = ∫ ω, f (θ (t + 1) ω) ∂P - f θStar := by
    rw [integral_sub hi_succ (integrable_const (f θStar))]; simp
  have hrhs : ∫ ω, ((1 - α t * (μD / R)) * (f (θ t ω) - f θStar) + L * (α t) ^ 2 / 2) ∂P =
      (1 - α t * (μD / R)) * (∫ ω, f (θ t ω) ∂P - f θStar) + L * (α t) ^ 2 / 2 := by
    rw [integral_add (hi_gap_curr.const_mul _) (integrable_const _), integral_const_mul,
      integral_sub hi_curr (integrable_const (f θStar))]
    simp
  linarith

end ConvexOneStep

/-! ### Section 3: Non-asymptotic `O(1 / T)` and `O(d / T)` expected convergence rates -/

section ExpectationRate

/-- Rate constant `a = max (3 α₀ μ_D / R * gap₁) (L α₀^2 / (2 (α₀ μ_D / R - 1)))` governing the
`O(1 / T)` expected objective-gap bound for smooth convex STP with step sizes `α_t = α₀ / t`. -/
noncomputable def convexRateConst (L μD R α₀ gap₁ : ℝ) : ℝ :=
  max (3 * α₀ * μD / R * gap₁) (L * α₀ ^ 2 / (2 * (α₀ * μD / R - 1)))

theorem convexRateConst_def (L μD R α₀ gap₁ : ℝ) :
    convexRateConst L μD R α₀ gap₁ =
      max (3 * α₀ * μD / R * gap₁) (L * α₀ ^ 2 / (2 * (α₀ * μD / R - 1))) := by rfl

private lemma integral_stp_sub_nonneg {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hbdd : BddBelow (Set.range f))
    {θ₁ θStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn f Set.univ θStar)
    {α : ℕ → ℝ} {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {hs : ∀ t ≥ 1, Measurable (s t)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    {t : ℕ} (ht : 1 ≤ t) :
    0 ≤ ∫ ω, f (θ t ω) ∂P - f θStar := by
  have hle : (fun _ : Ω ↦ f θStar) ≤ fun ω ↦ f (θ t ω) :=
    fun ω ↦ isMinOn_univ_iff.1 hmin (θ t ω)
  have hint := integral_mono (μ := P) (integrable_const (f θStar))
    (hθ.integrable_apply hf hbdd ht) hle
  simp only [probReal_univ, one_smul, integral_const] at hint
  linarith

private lemma integral_stp_sub_le_init_gap {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hbdd : BddBelow (Set.range f))
    {θ₁ : EuclideanSpace ℝ (Fin d)} (θStar : EuclideanSpace ℝ (Fin d))
    {α : ℕ → ℝ} {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {hs : ∀ t ≥ 1, Measurable (s t)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, f (θ t ω) ∂P - f θStar ≤ f θ₁ - f θStar := by
  have hint := integral_mono (μ := P) (hθ.integrable_apply hf hbdd ht)
    (integrable_const (f θ₁)) (hθ.apply_le_init ht)
  simp only [probReal_univ, one_smul, integral_const] at hint
  linarith

/-- Non-asymptotic `O(1 / T)` expected objective-gap bound for the STP algorithm on smooth convex
functions with diminishing step sizes `α t = α₀ / t` where `α₀ > R / μ_D`. -/
theorem integral_stp_sub_le_div_of_inv_step {d : ℕ} [NeZero d]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {D : Measure (EuclideanSpace ℝ (Fin d))}
    {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {L μD α₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ₁ θStar : EuclideanSpace ℝ (Fin d)}
    {α : ℕ → ℝ} {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {hs : ∀ t ≥ 1, Measurable (s t)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hf : IsLSmooth L f) (hmin : IsMinOn f Set.univ θStar)
    (hcvx : IsConvexWithBoundedSublevel f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    (hα_param : sublevelRadius f normD θ₁ θStar / μD < α₀)
    (hα : ∀ t ≥ 1, α t = α₀ / (t : ℝ)) {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, f (θ T ω) ∂P - f θStar ≤
      convexRateConst L μD (sublevelRadius f normD θ₁ θStar) α₀ (f θ₁ - f θStar) / (T : ℝ) := by
  have : IsProbabilityMeasure P := (isIIDSample_iff.1 hS).1
  set R := sublevelRadius f normD θ₁ θStar
  set gap₁ := f θ₁ - f θStar
  set a := convexRateConst L μD R α₀ gap₁
  have hR_nonneg : 0 ≤ R := sublevelRadius_nonneg hcvx hD.isVectorNorm θ₁ θStar
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  rcases eq_or_lt_of_le hR_nonneg with hR0 | hR_pos
  · have hθT : ∀ ω, f (θ T ω) = f θStar := fun ω ↦
      congrArg f (eq_of_sublevelRadius_eq_zero hcvx hD.isVectorNorm hR0.symm
        (hθ.mem_sublevelSet_init hT ω))
    have hθ₁ : f θ₁ = f θStar :=
      congrArg f (eq_of_sublevelRadius_eq_zero hcvx hD.isVectorNorm hR0.symm
        (self_mem_sublevelSet f θ₁))
    have hlhs : ∫ ω, f (θ T ω) ∂P - f θStar = 0 := by simp [hθT]
    have ha_nonneg : 0 ≤ a := by
      have hfirst : 3 * α₀ * μD / R * gap₁ = 0 := by simp [gap₁, hθ₁]
      exact hfirst ▸ le_max_left _ _
    rw [hlhs]; exact div_nonneg ha_nonneg hT_pos.le
  · have hμD_pos : 0 < μD := hD.pos
    have hα₀_pos : 0 < α₀ := (div_pos hR_pos hμD_pos).trans hα_param
    set x := α₀ * μD / R
    have hx_gt_one : 1 < x := (one_lt_div hR_pos).2 ((div_lt_iff₀ hμD_pos).1 hα_param)
    have hgap₁_nonneg : 0 ≤ gap₁ := sub_nonneg.2 (isMinOn_univ_iff.1 hmin θ₁)
    have ha_first : 3 * x * gap₁ ≤ a := by
      have heq : 3 * x * gap₁ = 3 * α₀ * μD / R * gap₁ := by dsimp [x]; ring
      rw [heq]; exact le_max_left _ _
    have ha_nonneg : 0 ≤ a := (by positivity : 0 ≤ 3 * x * gap₁).trans ha_first
    have ha_second : L * α₀ ^ 2 / 2 ≤ a * (x - 1) := by
      have hle : L * α₀ ^ 2 / (2 * (x - 1)) ≤ a := le_max_right _ _
      have hmul := (div_le_iff₀ (mul_pos two_pos (sub_pos.2 hx_gt_one))).1 hle
      linarith
    let δ : ℕ → ℝ := fun t ↦ ∫ ω, f (θ t ω) ∂P - f θStar
    let t₀ : ℕ := Nat.floor x + 1
    have ht₀_ge1 : 1 ≤ t₀ := Nat.succ_le_succ (Nat.zero_le _)
    have h_init_regime : ∀ t : ℕ, 1 ≤ t → t ≤ t₀ → δ t ≤ a / (t : ℝ) := by
      intro t ht1 htt₀
      have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht1
      have hfloor_le : (Nat.floor x : ℝ) ≤ x := Nat.floor_le (by linarith)
      have ht_le_3x : (t : ℝ) ≤ 3 * x := by
        have htt₀_r : (t : ℝ) ≤ (t₀ : ℝ) := Nat.cast_le.2 htt₀
        have ht₀_eq : (t₀ : ℝ) = (Nat.floor x : ℝ) + 1 := by push_cast [t₀]; ring
        linarith
      have hδ_le_gap : δ t ≤ gap₁ :=
        integral_stp_sub_le_init_gap hf.continuous hcvx.bddBelow θStar hθ ht1
      refine hδ_le_gap.trans ((le_div_iff₀ ht_pos).2 ?_)
      calc gap₁ * (t : ℝ) = (t : ℝ) * gap₁ := mul_comm _ _
        _ ≤ 3 * x * gap₁ := mul_le_mul_of_nonneg_right ht_le_3x hgap₁_nonneg
        _ ≤ a := ha_first
    have h_ind : ∀ k : ℕ, δ (t₀ + k) ≤ a / ((t₀ + k : ℕ) : ℝ) := by
      intro k
      induction k with
      | zero => simpa using h_init_regime t₀ ht₀_ge1 le_rfl
      | succ k ih =>
        set t := t₀ + k
        have ht1 : 1 ≤ t := by omega
        have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht1
        have htp1_pos : 0 < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hx_lt_t : x < (t : ℝ) := by
          have hlt : x < (t₀ : ℝ) := by dsimp [t₀]; push_cast; exact Nat.lt_floor_add_one x
          exact hlt.trans_le (Nat.cast_le.2 (Nat.le_add_right t₀ k))
        have hcoeff_nonneg : 0 ≤ 1 - x / (t : ℝ) :=
          sub_nonneg.2 ((div_le_one ht_pos).2 hx_lt_t.le)
        have hαt : α t = α₀ / (t : ℝ) := hα t ht1
        have hαt_nonneg : 0 ≤ α t := by rw [hαt]; positivity
        have hrec := integral_stp_sub_succ_le (θStar := θStar) hf hcvx hD hB hS hθ ht1 hαt_nonneg
        have hrw1 : α t * (μD / R) = x / (t : ℝ) := by rw [hαt]; dsimp [x]; ring
        have hrw2 : L * (α t) ^ 2 / 2 = (L * α₀ ^ 2 / 2) / (t : ℝ) ^ 2 := by rw [hαt]; ring
        change δ (t + 1) ≤ (1 - α t * (μD / R)) * δ t + L * (α t) ^ 2 / 2 at hrec
        rw [hrw1, hrw2] at hrec
        calc δ (t + 1)
            ≤ (1 - x / (t : ℝ)) * δ t + (L * α₀ ^ 2 / 2) / (t : ℝ) ^ 2 := hrec
          _ ≤ (1 - x / (t : ℝ)) * (a / (t : ℝ)) + (a * (x - 1)) / (t : ℝ) ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_left ih hcoeff_nonneg)
                (div_le_div_of_nonneg_right ha_second (sq_nonneg _))
          _ = a * ((t : ℝ) - 1) / (t : ℝ) ^ 2 := by field_simp [ht_pos.ne']; ring
          _ ≤ a / ((t + 1 : ℕ) : ℝ) := by
              rw [div_le_div_iff₀ (sq_pos_of_pos ht_pos) htp1_pos]
              have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
              rw [hcast]; nlinarith [ha_nonneg]
    by_cases hTt₀ : T ≤ t₀
    · exact h_init_regime T hT hTt₀
    · have ht₀_le : t₀ ≤ T := (not_le.1 hTt₀).le
      have h := h_ind (T - t₀)
      rwa [Nat.add_sub_of_le ht₀_le] at h

/-- Explicit `O(c d / T)` expected objective-gap bound when `μ_D = K / √d` (`0 < K`) and
`2 R / μ_D ≤ α₀ ≤ c R / μ_D`. -/
theorem integral_stp_sub_le_div_of_radius_range {d : ℕ} [NeZero d]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {D : Measure (EuclideanSpace ℝ (Fin d))}
    {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {L μD K c α₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ₁ θStar : EuclideanSpace ℝ (Fin d)}
    {α : ℕ → ℝ} {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {hs : ∀ t ≥ 1, Measurable (s t)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hf : IsLSmooth L f) (hmin : IsMinOn f Set.univ θStar)
    (hcvx : IsConvexWithBoundedSublevel f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    (hK : 0 < K) (hμD : μD = K / Real.sqrt (d : ℝ))
    (hα_range : 2 * sublevelRadius f normD θ₁ θStar / μD ≤ α₀ ∧
      α₀ ≤ c * sublevelRadius f normD θ₁ θStar / μD)
    (hα : ∀ t ≥ 1, α t = α₀ / (t : ℝ)) {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, f (θ T ω) ∂P - f θStar ≤
      max (3 * c * (f θ₁ - f θStar))
        (L * c * sublevelRadius f normD θ₁ θStar ^ 2 / K ^ 2 * (d : ℝ)) / (T : ℝ) := by
  have : IsProbabilityMeasure P := (isIIDSample_iff.1 hS).1
  set R := sublevelRadius f normD θ₁ θStar
  have hR_nonneg : 0 ≤ R := sublevelRadius_nonneg hcvx hD.isVectorNorm θ₁ θStar
  rcases eq_or_lt_of_le hR_nonneg with hR0 | hR_pos
  · have hθT : ∀ ω, f (θ T ω) = f θStar := fun ω ↦
      congrArg f (eq_of_sublevelRadius_eq_zero hcvx hD.isVectorNorm hR0.symm
        (hθ.mem_sublevelSet_init hT ω))
    have hθ₁ : f θ₁ = f θStar :=
      congrArg f (eq_of_sublevelRadius_eq_zero hcvx hD.isVectorNorm hR0.symm
        (self_mem_sublevelSet f θ₁))
    simp [hθT, hθ₁, ← hR0]
  · have hμD_pos : 0 < μD := hD.pos
    have hR_div_pos : 0 < R / μD := div_pos hR_pos hμD_pos
    have hα_param : R / μD < α₀ := by
      have hlt : R / μD < 2 * R / μD := by rw [mul_div_assoc]; linarith [hR_div_pos]
      exact hlt.trans_le hα_range.1
    have hmain := integral_stp_sub_le_div_of_inv_step hf hmin hcvx hD hB hS hθ hα_param hα hT
    have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
    refine hmain.trans (div_le_div_of_nonneg_right ?_ hT_pos.le)
    rw [convexRateConst_def]
    set u := α₀ * μD / R
    have hu_ge_two : 2 ≤ u := by
      have h1 : 2 * R ≤ α₀ * μD := (div_le_iff₀ hμD_pos).1 hα_range.1
      exact (le_div_iff₀ hR_pos).2 (by linarith)
    have hu_le_c : u ≤ c := by
      have h1 : α₀ * μD ≤ c * R := (le_div_iff₀ hμD_pos).1 hα_range.2
      exact (div_le_iff₀ hR_pos).2 h1
    have hgap₁_nonneg : 0 ≤ f θ₁ - f θStar := sub_nonneg.2 (isMinOn_univ_iff.1 hmin θ₁)
    have hterm1 : 3 * α₀ * μD / R * (f θ₁ - f θStar) ≤ 3 * c * (f θ₁ - f θStar) := by
      have heq : 3 * α₀ * μD / R = 3 * u := by dsimp [u]; ring
      rw [heq]; exact mul_le_mul_of_nonneg_right (by linarith) hgap₁_nonneg
    have hterm2 : L * α₀ ^ 2 / (2 * (α₀ * μD / R - 1)) ≤ L * c * R ^ 2 / K ^ 2 * (d : ℝ) := by
      have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
      have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 hd_pos
      have hsq_sqrt : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
      have hα₀_eq : α₀ = u * R / μD := by dsimp [u]; field_simp [hR_pos.ne', hμD_pos.ne']
      have hum1_pos : 0 < u - 1 := by linarith
      have hu_ratio_le : u ^ 2 / (2 * (u - 1)) ≤ c :=
        ((div_le_iff₀ (mul_pos two_pos hum1_pos)).2 (by nlinarith)).trans hu_le_c
      have hrew : L * α₀ ^ 2 / (2 * (α₀ * μD / R - 1)) =
          (L * R ^ 2 / K ^ 2 * (d : ℝ)) * (u ^ 2 / (2 * (u - 1))) := by
        change L * α₀ ^ 2 / (2 * (u - 1)) = _
        rw [hα₀_eq, hμD]; field_simp [hK.ne', hsqrt_pos.ne', hum1_pos.ne']; rw [hsq_sqrt]
      rw [hrew]
      have hL : 0 ≤ L := hf.nonneg
      calc (L * R ^ 2 / K ^ 2 * (d : ℝ)) * (u ^ 2 / (2 * (u - 1)))
          ≤ (L * R ^ 2 / K ^ 2 * (d : ℝ)) * c :=
            mul_le_mul_of_nonneg_left hu_ratio_le (by positivity)
        _ = L * c * R ^ 2 / K ^ 2 * (d : ℝ) := by ring
    exact max_le_max hterm1 hterm2

/-- Explicit `O(d / T)` expected objective-gap bound when `μ_D = K / √d` (`0 < K`) and
`α₀ = 2 R / μ_D`. -/
theorem integral_stp_sub_le_div_of_two_mul_radius {d : ℕ} [NeZero d]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {D : Measure (EuclideanSpace ℝ (Fin d))}
    {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {L μD K : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ₁ θStar : EuclideanSpace ℝ (Fin d)}
    {α : ℕ → ℝ} {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {hs : ∀ t ≥ 1, Measurable (s t)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hf : IsLSmooth L f) (hmin : IsMinOn f Set.univ θStar)
    (hcvx : IsConvexWithBoundedSublevel f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    (hK : 0 < K) (hμD : μD = K / Real.sqrt (d : ℝ))
    (hα : ∀ t ≥ 1, α t = (2 * sublevelRadius f normD θ₁ θStar / μD) / (t : ℝ))
    {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, f (θ T ω) ∂P - f θStar ≤
      max (6 * (f θ₁ - f θStar))
        (2 * L * sublevelRadius f normD θ₁ θStar ^ 2 / K ^ 2 * (d : ℝ)) / (T : ℝ) := by
  have h := integral_stp_sub_le_div_of_radius_range hf hmin hcvx hD hB hS hθ hK hμD
    (c := 2) (α₀ := 2 * sublevelRadius f normD θ₁ θStar / μD) ⟨le_rfl, le_rfl⟩ hα hT
  refine h.trans_eq ?_; congr 2 <;> ring

/-- Asymptotic `O(c d / T)` expected objective-gap complexity rate when `μ_D = K / √d` (`0 < K`),
`2 ≤ c`, and `2 R / μ_D ≤ α₀ ≤ c R / μ_D`. -/
theorem integral_stp_sub_isBigO_const_mul_dim_div_of_radius_range {d : ℕ} [NeZero d]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {D : Measure (EuclideanSpace ℝ (Fin d))}
    {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {L μD K c α₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ₁ θStar : EuclideanSpace ℝ (Fin d)}
    {α : ℕ → ℝ} {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {hs : ∀ t ≥ 1, Measurable (s t)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hf : IsLSmooth L f) (hmin : IsMinOn f Set.univ θStar)
    (hcvx : IsConvexWithBoundedSublevel f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    (hK : 0 < K) (hμD : μD = K / Real.sqrt (d : ℝ)) (hc : 2 ≤ c)
    (hα_range : 2 * sublevelRadius f normD θ₁ θStar / μD ≤ α₀ ∧
      α₀ ≤ c * sublevelRadius f normD θ₁ θStar / μD)
    (hα : ∀ t ≥ 1, α t = α₀ / (t : ℝ)) :
    (fun T : ℕ ↦ ∫ ω, f (θ T ω) ∂P - f θStar) =O[atTop]
      (fun T : ℕ ↦ c * (d : ℝ) / (T : ℝ)) := by
  have : IsProbabilityMeasure P := (isIIDSample_iff.1 hS).1
  set R := sublevelRadius f normD θ₁ θStar
  set M := max (3 * c * (f θ₁ - f θStar)) (L * c * R ^ 2 / K ^ 2 * (d : ℝ))
  have hc_pos : 0 < c := by linarith
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 (NeZero.pos d)
  refine IsBigO.of_bound (M / c) ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hnonneg : 0 ≤ ∫ ω, f (θ T ω) ∂P - f θStar :=
    integral_stp_sub_nonneg hf.continuous hcvx.bddBelow hmin hθ hT
  have hle : ∫ ω, f (θ T ω) ∂P - f θStar ≤ M / (T : ℝ) :=
    integral_stp_sub_le_div_of_radius_range hf hmin hcvx hD hB hS hθ hK hμD hα_range hα hT
  have hM_nonneg : 0 ≤ M := by
    have h0 := hnonneg.trans hle
    exact nonneg_of_mul_nonneg_left (by rwa [div_eq_mul_inv] at h0) (inv_pos.2 hT_pos)
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity)]
  calc ∫ ω, f (θ T ω) ∂P - f θStar
      ≤ M / (T : ℝ) := hle
    _ = (M / c) * (c * 1 / (T : ℝ)) := by field_simp [hc_pos.ne']
    _ ≤ (M / c) * (c * (d : ℝ) / (T : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hM_nonneg hc_pos.le)
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hd_ge_one hc_pos.le) hT_pos.le

/-- Asymptotic `O(d / T)` expected objective-gap complexity rate when `μ_D = K / √d` (`0 < K`) and
`α₀ = 2 R / μ_D`. -/
theorem integral_stp_sub_isBigO_dim_div_of_two_mul_radius {d : ℕ} [NeZero d]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {D : Measure (EuclideanSpace ℝ (Fin d))}
    {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {L μD K : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ₁ θStar : EuclideanSpace ℝ (Fin d)}
    {α : ℕ → ℝ} {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {hs : ∀ t ≥ 1, Measurable (s t)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hf : IsLSmooth L f) (hmin : IsMinOn f Set.univ θStar)
    (hcvx : IsConvexWithBoundedSublevel f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    (hK : 0 < K) (hμD : μD = K / Real.sqrt (d : ℝ))
    (hα : ∀ t ≥ 1, α t = (2 * sublevelRadius f normD θ₁ θStar / μD) / (t : ℝ)) :
    (fun T : ℕ ↦ ∫ ω, f (θ T ω) ∂P - f θStar) =O[atTop]
      (fun T : ℕ ↦ (d : ℝ) / (T : ℝ)) := by
  have h := integral_stp_sub_isBigO_const_mul_dim_div_of_radius_range hf hmin hcvx hD hB hS hθ
    hK hμD (c := 2) (α₀ := 2 * sublevelRadius f normD θ₁ θStar / μD) le_rfl ⟨le_rfl, le_rfl⟩ hα
  have heq : (fun T : ℕ ↦ (2 : ℝ) * (d : ℝ) / (T : ℝ)) =
      fun T : ℕ ↦ (2 : ℝ) * ((d : ℝ) / (T : ℝ)) := funext fun _ ↦ mul_div_assoc _ _ _
  rw [heq] at h
  exact h.of_const_mul_right

end ExpectationRate

/-! ### Section 4: Almost-sure polynomial convergence rate and `O`-only counterexample -/

section AlmostSureRate

/-- Almost-sure polynomial convergence rate for smooth convex STP: when `β ∈ (0, 1 / 2)`,
`α t ≥ 0` for `t ≥ 1`, and `α =Θ[atTop] (fun t ↦ 1 / t ^ (1 - β))`, every `ε ∈ (2 * β, 1)`
satisfies `(f (θ T ω) - f θStar) =o[atTop] (1 / T ^ (1 - ε))` `P`-almost surely. -/
theorem ae_stp_sub_isLittleO_rpow {d : ℕ} [NeZero d]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {D : Measure (EuclideanSpace ℝ (Fin d))}
    {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {L μD β : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ₁ θStar : EuclideanSpace ℝ (Fin d)}
    {α : ℕ → ℝ} {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {hs : ∀ t ≥ 1, Measurable (s t)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hf : IsLSmooth L f) (hmin : IsMinOn f Set.univ θStar)
    (hcvx : IsConvexWithBoundedSublevel f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    (hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα_nonneg : ∀ t ≥ 1, 0 ≤ α t)
    (hα_theta : α =Θ[atTop] (fun t : ℕ ↦ 1 / (t : ℝ) ^ (1 - β)))
    {ε : ℝ} (hε : ε ∈ Set.Ioo (2 * β) 1) :
    ∀ᵐ ω ∂P, (fun T : ℕ ↦ f (θ T ω) - f θStar) =o[atTop]
      (fun T : ℕ ↦ 1 / (T : ℝ) ^ (1 - ε)) := by
  have : IsProbabilityMeasure P := (isIIDSample_iff.1 hS).1
  set R := sublevelRadius f normD θ₁ θStar
  have hR_nonneg : 0 ≤ R := sublevelRadius_nonneg hcvx hD.isVectorNorm θ₁ θStar
  rcases eq_or_lt_of_le hR_nonneg with hR0 | hR_pos
  · refine Eventually.of_forall fun ω ↦ ?_
    have hev : (fun T : ℕ ↦ f (θ T ω) - f θStar) =ᶠ[atTop] (0 : ℕ → ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with T hT
      have hω := eq_of_sublevelRadius_eq_zero hcvx hD.isVectorNorm hR0.symm
        (hθ.mem_sublevelSet_init hT ω)
      simp [hω]
    exact (isLittleO_zero (fun T : ℕ ↦ 1 / (T : ℝ) ^ (1 - ε)) atTop).congr' hev.symm
      EventuallyEq.rfl
  · let Y : ℕ → Ω → ℝ := fun t ω ↦ f (θ t ω) - f θStar
    have hAdapted : ∀ t ≥ 1, StronglyMeasurable[stpFiltration s hs t] (Y t) := fun t ht ↦
      (((hf.continuous.sub continuous_const).measurable).comp
        ((isSTPTrajectory_iff.1 hθ).2.1 t ht)).stronglyMeasurable
    have hInt : ∀ t ≥ 1, Integrable (Y t) P := fun t ht ↦
      (hθ.integrable_apply hf.continuous hcvx.bddBelow ht).sub (integrable_const (f θStar))
    have hNonneg : ∀ t ≥ 1, 0 ≤ᵐ[P] Y t := fun _ _ ↦
      Eventually.of_forall fun ω ↦ sub_nonneg.2 (isMinOn_univ_iff.1 hmin (θ _ ω))
    have hc₁ : 0 < μD / R := div_pos hD.pos hR_pos
    have hL : 0 ≤ L := hf.nonneg
    have hc₂ : 0 < L / 2 + 1 := by positivity
    have hRec : ∀ t ≥ 1, P[Y (t + 1) | stpFiltration s hs t] ≤ᵐ[P]
        fun ω ↦ (1 - (μD / R) * α t) * Y t ω + (L / 2 + 1) * (α t) ^ 2 := fun t ht ↦ by
      filter_upwards [condExp_stp_sub_filtration_le (θStar := θStar) hf hcvx hD hB hS hθ ht
        (hα_nonneg t ht)] with ω hω
      dsimp only [Y]; linarith [sq_nonneg (α t)]
    exact ae_isLittleO_rpow_of_condExp_rec (stpFiltration s hs) Y α β (μD / R) (L / 2 + 1)
      hAdapted hInt hNonneg hc₁ hc₂ hβ hα_nonneg hα_theta hRec hε

/-- Uniform-in-`ε` almost-sure polynomial convergence rate: on a single `P`-full-measure event,
`(f (θ T ω) - f θStar) =o[atTop] (1 / T ^ (1 - ε))` holds simultaneously for all
`ε ∈ (2 * β, 1)`. -/
theorem ae_forall_stp_sub_isLittleO_rpow {d : ℕ} [NeZero d]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {D : Measure (EuclideanSpace ℝ (Fin d))}
    {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {L μD β : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ₁ θStar : EuclideanSpace ℝ (Fin d)}
    {α : ℕ → ℝ} {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {hs : ∀ t ≥ 1, Measurable (s t)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hf : IsLSmooth L f) (hmin : IsMinOn f Set.univ θStar)
    (hcvx : IsConvexWithBoundedSublevel f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    (hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα_nonneg : ∀ t ≥ 1, 0 ≤ α t)
    (hα_theta : α =Θ[atTop] (fun t : ℕ ↦ 1 / (t : ℝ) ^ (1 - β))) :
    ∀ᵐ ω ∂P, ∀ ε ∈ Set.Ioo (2 * β) 1,
      (fun T : ℕ ↦ f (θ T ω) - f θStar) =o[atTop] (fun T : ℕ ↦ 1 / (T : ℝ) ^ (1 - ε)) := by
  have hae_rat : ∀ᵐ ω ∂P, ∀ q : ℚ, (q : ℝ) ∈ Set.Ioo (2 * β) 1 →
      (fun T : ℕ ↦ f (θ T ω) - f θStar) =o[atTop]
        (fun T : ℕ ↦ 1 / (T : ℝ) ^ (1 - (q : ℝ))) := by
    refine ae_all_iff.mpr fun q : ℚ ↦ ?_
    by_cases hq : (q : ℝ) ∈ Set.Ioo (2 * β) 1
    · exact (ae_stp_sub_isLittleO_rpow hf hmin hcvx hD hB hS hθ hβ hα_nonneg hα_theta hq).mono
        fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ absurd h hq
  filter_upwards [hae_rat] with ω hω ε hε
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hε.1
  have ho_q := hω q ⟨hq_lo, hq_hi.trans hε.2⟩
  have hbigO : (fun T : ℕ ↦ 1 / (T : ℝ) ^ (1 - (q : ℝ))) =O[atTop]
      (fun T : ℕ ↦ 1 / (T : ℝ) ^ (1 - ε)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
    have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
    rw [one_mul, Real.norm_of_nonneg (one_div_nonneg.2 (Real.rpow_nonneg hT_pos.le _)),
      Real.norm_of_nonneg (one_div_nonneg.2 (Real.rpow_nonneg hT_pos.le _))]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hT_pos (1 - ε))
      (Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith))
  exact ho_q.trans_isBigO hbigO

/-- Almost-sure polynomial convergence rate for concrete polynomial step sizes
`α t = α₀ / t ^ (1 - β)` with `0 < α₀` and `β ∈ (0, 1 / 2)`. -/
theorem ae_stp_sub_isLittleO_rpow_of_eq {d : ℕ} [NeZero d]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {D : Measure (EuclideanSpace ℝ (Fin d))}
    {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {L μD α₀ β : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ₁ θStar : EuclideanSpace ℝ (Fin d)}
    {α : ℕ → ℝ} {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {hs : ∀ t ≥ 1, Measurable (s t)}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hf : IsLSmooth L f) (hmin : IsMinOn f Set.univ θStar)
    (hcvx : IsConvexWithBoundedSublevel f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    (hα₀ : 0 < α₀) (hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα : ∀ t ≥ 1, α t = α₀ / (t : ℝ) ^ (1 - β))
    {ε : ℝ} (hε : ε ∈ Set.Ioo (2 * β) 1) :
    ∀ᵐ ω ∂P, (fun T : ℕ ↦ f (θ T ω) - f θStar) =o[atTop]
      (fun T : ℕ ↦ 1 / (T : ℝ) ^ (1 - ε)) := by
  have hα_nonneg : ∀ t ≥ 1, 0 ≤ α t := fun t ht ↦ by
    rw [hα t ht]; exact div_nonneg hα₀.le (Real.rpow_nonneg (Nat.cast_nonneg t) _)
  have hα_theta : α =Θ[atTop] (fun t : ℕ ↦ 1 / (t : ℝ) ^ (1 - β)) := by
    refine ⟨IsBigO.of_bound α₀ ?_, IsBigO.of_bound α₀⁻¹ ?_⟩
    · filter_upwards [eventually_ge_atTop 1] with t ht
      rw [hα t ht, Real.norm_of_nonneg (div_nonneg hα₀.le (Real.rpow_nonneg (Nat.cast_nonneg t) _)),
        Real.norm_of_nonneg (one_div_nonneg.2 (Real.rpow_nonneg (Nat.cast_nonneg t) _)),
        div_eq_mul_inv, one_div]
    · filter_upwards [eventually_ge_atTop 1] with t ht
      rw [hα t ht, Real.norm_of_nonneg (div_nonneg hα₀.le (Real.rpow_nonneg (Nat.cast_nonneg t) _)),
        Real.norm_of_nonneg (one_div_nonneg.2 (Real.rpow_nonneg (Nat.cast_nonneg t) _))]
      exact le_of_eq (by field_simp [hα₀.ne'])
  exact ae_stp_sub_isLittleO_rpow hf hmin hcvx hD hB hS hθ hβ hα_nonneg hα_theta hε

private lemma sum_Ico_inv_two_pow_le_one (T : ℕ) (hT : 1 ≤ T) :
    ∑ j ∈ Finset.Ico 1 T, (2⁻¹ : ℝ) ^ j ≤ 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hT
  have heq : ∀ m : ℕ, ∑ j ∈ Finset.Ico 1 (m + 1), (2⁻¹ : ℝ) ^ j = 1 - (2⁻¹ : ℝ) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_Ico_succ_top (by omega), ih]; ring
  rw [heq k]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) k]

/-- Genuine STP counterexample on `EuclideanSpace ℝ (Fin 1)` showing that under the upper bound
`α =O[atTop] (fun t ↦ 1 / t ^ (1 - β))` alone (without a matching lower bound), a `1`-smooth
strongly convex objective with Rademacher unit-sphere search distribution and summable positive
step sizes `α t = 2⁻¹ ^ t` satisfies all standing and local assumptions while keeping
`f (θ T ω) - f θStar ≥ 1 / 2` almost surely for all `T ≥ 1`, so `o(1 / T ^ (1 - ε))` convergence
fails. -/
theorem not_ae_stp_sub_isLittleO_of_bigO_only_thm5 :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let θStar : EuclideanSpace ℝ (Fin 1) := 0
    let θ₁ : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • e₀
    let D : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac e₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-e₀)
    let normD : Seminorm ℝ (EuclideanSpace ℝ (Fin 1)) :=
      normSeminorm ℝ (EuclideanSpace ℝ (Fin 1))
    let P : Measure (ℕ → EuclideanSpace ℝ (Fin 1)) := canonicalMeasure D
    let s : ℕ → (ℕ → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) :=
      canonicalDirections
    let α : ℕ → ℝ := fun t ↦ (2⁻¹ : ℝ) ^ t
    let θ : ℕ → (ℕ → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) :=
      stpIterate f θ₁ α s
    let β : ℝ := 1 / 4
    let ε : ℝ := 3 / 4
    Differentiable ℝ f ∧ BddBelow (Set.range f) ∧
      IsLSmooth 1 f ∧ IsMinOn f Set.univ θStar ∧ HasGlobalMinimizer f ∧
      IsConvexWithBoundedSublevel f ∧
      IsSearchDistribution D normD 1 ∧ IsUnitBallSupported D ∧
      IsIIDSample P D s ∧ (∃ hs : ∀ t ≥ 1, Measurable (s t), IsSTPTrajectory f θ₁ α s hs θ) ∧
      β ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ ε ∈ Set.Ioo (2 * β) 1 ∧
      (∀ t ≥ 1, 0 < α t) ∧
      α =O[atTop] (fun t : ℕ ↦ 1 / (t : ℝ) ^ (1 - β)) ∧
      (∀ᵐ ω ∂P, ∀ T ≥ 1, (1 / 2 : ℝ) ≤ f (θ T ω) - f θStar) ∧
      ¬ (∀ᵐ ω ∂P, (fun T : ℕ ↦ f (θ T ω) - f θStar) =o[atTop]
        (fun T : ℕ ↦ 1 / (T : ℝ) ^ (1 - ε))) := by
  intro e₀ f θStar θ₁ D normD P s α θ β ε
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hf_eq : f = fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) / 2 * ‖x‖ ^ 2 + 0 := by
    ext x; simp [f]
  have hf_diff : Differentiable ℝ f := by
    rw [hf_eq]
    exact fun x ↦ (TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) 0 x).differentiableAt
  have hf_grad : ∀ x : EuclideanSpace ℝ (Fin 1), ∇ f x = x := fun x ↦ by
    rw [hf_eq, TauCeti.gradient_mul_norm_sq_add (1 : ℝ) 0 x, one_smul]
  have hf_smooth : IsLSmooth 1 f :=
    isLSmooth_iff.mpr ⟨hf_diff, fun x y ↦ by rw [hf_grad x, hf_grad y, one_mul]⟩
  have hf_sconv : IsStronglyConvex 1 f := by
    refine isStronglyConvex_iff.mpr ⟨zero_lt_one, hf_diff, fun x y ↦ ?_⟩
    rw [hf_grad x, inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real,
      real_inner_comm y x]
    dsimp [f]; linarith
  have hf_bdd : BddBelow (Set.range f) := hf_sconv.bddBelow
  have hf_cvx : IsConvexWithBoundedSublevel f := hf_sconv.isConvexWithBoundedSublevel
  have hf_min : IsMinOn f Set.univ θStar :=
    isMinOn_univ_iff.mpr fun x ↦ by dsimp [f, θStar]; simp [sq_nonneg ‖x‖]
  have hf_hasMin : HasGlobalMinimizer f := hasGlobalMinimizer_iff.mpr ⟨θStar, hf_min⟩
  have : IsProbabilityMeasure D := by
    refine ⟨?_⟩
    simp only [D, add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul, mul_one]
    rw [show (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 2⁻¹ * 2 by ring]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hB : IsUnitBallSupported D := by
    rw [isUnitBallSupported_iff]
    have hm : MeasurableSet {u : EuclideanSpace ℝ (Fin 1) | ‖u‖ ≤ 1}ᶜ :=
      (isClosed_le continuous_norm continuous_const).measurableSet.compl
    change D {u : EuclideanSpace ℝ (Fin 1) | ‖u‖ ≤ 1}ᶜ = 0
    simp [D, Measure.dirac_apply' _ hm, he₀_norm]
  have hD : IsSearchDistribution D normD 1 := by
    refine isSearchDistribution_iff.mpr
      ⟨inferInstance, integrable_norm_sq_of_isUnitBallSupported hB, isVectorNorm_normSeminorm 1,
        zero_lt_one, fun v ↦ ?_⟩
    set c := v.ofLp 0
    have hv_eq : v = c • e₀ := by ext i; fin_cases i; simp [c, e₀]
    have hv_norm : ‖v‖ = |c| := by
      rw [hv_eq, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
    have hv_inner : ⟪v, e₀⟫ = c := by
      rw [hv_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, he₀_norm]; ring
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ |⟪v, u⟫|
    have hi_pos : Integrable g ((2⁻¹ : ℝ≥0∞) • Measure.dirac e₀) :=
      (integrable_dirac (by simp [g])).smul_measure (ENNReal.inv_ne_top.2 two_ne_zero)
    have hi_neg : Integrable g ((2⁻¹ : ℝ≥0∞) • Measure.dirac (-e₀)) :=
      (integrable_dirac (by simp [g])).smul_measure (ENNReal.inv_ne_top.2 two_ne_zero)
    have hint_eq : ∫ u, g u ∂D = |c| := by
      dsimp only [D]
      rw [integral_add_measure hi_pos hi_neg, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
      have htoReal : (2⁻¹ : ℝ≥0∞).toReal = 1 / 2 := by norm_num
      simp only [g, htoReal, smul_eq_mul, inner_neg_right, abs_neg, hv_inner]; ring
    change 1 * normD v ≤ ∫ u, g u ∂D
    dsimp only [normD]
    rw [hint_eq, one_mul, coe_normSeminorm, hv_norm]
  have hS : IsIIDSample P D s := isIIDSample_canonical D
  have : IsProbabilityMeasure P := (isIIDSample_iff.1 hS).1
  have hs : ∀ t ≥ 1, Measurable (s t) := (isIIDSample_iff.1 hS).2.2.1
  have hθ : IsSTPTrajectory f θ₁ α s hs θ :=
    isSTPTrajectory_stpIterate hf_smooth.continuous θ₁ α s hs
  have hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 2) := by dsimp [β]; constructor <;> norm_num
  have hε : ε ∈ Set.Ioo (2 * β) 1 := by dsimp [β, ε]; constructor <;> norm_num
  have hα_pos : ∀ t ≥ 1, 0 < α t := fun _ _ ↦ by dsimp [α]; positivity
  have hα_bigO : α =O[atTop] (fun t : ℕ ↦ 1 / (t : ℝ) ^ (1 - β)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
    rw [one_mul, Real.norm_of_nonneg (hα_pos t ht).le,
      Real.norm_of_nonneg (one_div_nonneg.2 (Real.rpow_nonneg ht_pos.le _)),
      show α t = 1 / (2 : ℝ) ^ t by dsimp [α]; rw [inv_pow, one_div]]
    have ht_le_pow : (t : ℝ) ≤ (2 : ℝ) ^ t := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2)).le
    have hrpow_le : (t : ℝ) ^ (1 - β) ≤ (t : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr ht)
        (by dsimp [β]; norm_num : 1 - β ≤ (1 : ℝ))
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos ht_pos _) (hrpow_le.trans ht_le_pow)
  have hae_disp : ∀ᵐ ω ∂P, ∀ T : ℕ, 1 ≤ T → ‖θ T ω - θ₁‖ ≤ ∑ j ∈ Finset.Ico 1 T, |α j| := by
    refine ae_all_iff.mpr fun T : ℕ ↦ ?_
    by_cases hT : 1 ≤ T
    · exact (hθ.ae_norm_sub_init_le hS hB hT).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ absurd h hT
  have hθ₁_norm : ‖θ₁‖ = 2 := by
    dsimp [θ₁]; rw [norm_smul, Real.norm_of_nonneg zero_le_two, he₀_norm, mul_one]
  have hae_lower : ∀ᵐ ω ∂P, ∀ T ≥ 1, (1 / 2 : ℝ) ≤ f (θ T ω) - f θStar := by
    filter_upwards [hae_disp] with ω hω T hT
    have hsum_le : ∑ j ∈ Finset.Ico 1 T, |α j| ≤ 1 := by
      have heq : ∑ j ∈ Finset.Ico 1 T, |α j| = ∑ j ∈ Finset.Ico 1 T, (2⁻¹ : ℝ) ^ j :=
        Finset.sum_congr rfl fun j _ ↦ abs_of_pos (by dsimp [α]; positivity)
      rw [heq]; exact sum_Ico_inv_two_pow_le_one T hT
    have hdisp1 : ‖θ T ω - θ₁‖ ≤ 1 := (hω T hT).trans hsum_le
    have htri : ‖θ₁‖ ≤ ‖θ T ω‖ + ‖θ T ω - θ₁‖ := by
      simpa [sub_sub_cancel] using norm_sub_le (θ T ω) (θ T ω - θ₁)
    have hnorm_ge1 : 1 ≤ ‖θ T ω‖ := by linarith [hθ₁_norm]
    have hsq_ge1 : 1 ≤ ‖θ T ω‖ ^ 2 := by nlinarith
    dsimp [f, θStar]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero]
    linarith
  have hnot_ae_o : ¬ (∀ᵐ ω ∂P, (fun T : ℕ ↦ f (θ T ω) - f θStar) =o[atTop]
      (fun T : ℕ ↦ 1 / (T : ℝ) ^ (1 - ε))) := by
    intro hae_o
    have h_inv_zero : Tendsto (fun T : ℕ ↦ 1 / (T : ℝ) ^ (1 - ε)) atTop (𝓝 0) := by
      have hatTop := (tendsto_rpow_atTop (show 0 < 1 - ε by dsimp [ε]; norm_num)).comp
        tendsto_natCast_atTop_atTop
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hatTop
    have hbot : ∀ᵐ ω ∂P, False := by
      filter_upwards [hae_lower, hae_o] with ω hlow ho
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        ((tendsto_order.mp (ho.trans_tendsto h_inv_zero)).2 (1 / 2) (by norm_num))
      linarith [hN (max N 1) (le_max_left N 1), hlow (max N 1) (le_max_right N 1)]
    rw [eventually_false_iff_eq_bot, ae_eq_bot] at hbot
    exact one_ne_zero ((measure_univ (μ := P)).symm.trans (by simp [hbot]))
  exact ⟨hf_diff, hf_bdd, hf_smooth, hf_min, hf_hasMin, hf_cvx, hD, hB, hS, ⟨hs, hθ⟩,
    hβ, hε, hα_pos, hα_bigO, hae_lower, hnot_ae_o⟩

end AlmostSureRate

end Papers.arxiv_2501_13886
