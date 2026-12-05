module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Elokhin, "Asymptotics for a class of
   singular integrals of quotients with highly degenerate denominators", arXiv:2509.21604 (v1),
   https://arxiv.org/abs/2509.21604. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_21604/README.md.
-/

public import Papers.arxiv_2509_21604.CauchyFourier
public import Papers.arxiv_2509_21604.GradientBarrier
public import Papers.arxiv_2509_21604.GradientFlowBarrier

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Fiberwise Oscillatory Asymptotic Analysis (`Section 3.2`)

Section 3.2 (`\eqref{Yint_def}`–`\eqref{Yint_diff}`) of Alexey Elokhin, *Asymptotics for a class
of singular integrals of quotients with highly degenerate denominators* (`arXiv:2509.21604v1`),
`integrals_en_7_.tex` lines 437–474:

* `Papers.arxiv_2509_21604.fiberOscillatoryIntegral`: the normal-ray oscillatory integral
  `Y_\nu(\xi)` along `(-\Theta, \Theta)` (`Section 3.2`, line 438).
* `Papers.arxiv_2509_21604.exists_ray_deriv_bounds_of_fderiv_bounds`: uniform `C^2` ray
  derivative bounds for `t \mapsto F_g(\pi(x_0, t))` from uniform ambient `C^2` bounds.
* `Papers.arxiv_2509_21604.fiberOscillatoryIntegral_sub_asymptotic_le_of_ray_bounds` and
  `Papers.arxiv_2509_21604.fiberOscillatoryIntegral_sub_asymptotic_le`: fiberwise asymptotic
  approximation `|Y_\nu(\xi) - \nu^{-1} \pi e^{-|\rho|} F_g(x_\xi) \|N_\xi\|^{-1}| \leq
  C \|N_\xi\|^{-3}` (`\eqref{Yint_def}`–`\eqref{Yint_diff}`).
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

noncomputable section

namespace Papers.arxiv_2509_21604

section FiberAsymptotics

variable {d : ℕ}

/-- The fiberwise oscillatory integral `Y_\nu(\xi)` along the normal segment
`(-\Theta, \Theta)` at `x_0 \in \Sigma_0` (`Section 3.2`, line 438). -/
def fiberOscillatoryIntegral (Ω F_g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (Θ ρ ν : ℝ) : ℝ :=
  ∫ θ in (-Θ)..Θ,
    (‖normalVec Ω x₀‖ * (normalJacobianFactor Ω x₀ θ * F_g (normalParamMap Ω (x₀, θ))) *
      Real.cos (ρ * ν⁻¹ * Ω (normalParamMap Ω (x₀, θ)))) /
      (Ω (normalParamMap Ω (x₀, θ)) ^ 2 + ν ^ 2)

/-- Uniform `C^2` ray derivative bound on `[-1, 1]` for any `F_g \in C^2` whose derivatives up to
order `2` are bounded by `B` on `\mathbb{R}^d`. -/
theorem exists_ray_deriv_bounds_of_fderiv_bounds
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) (B : ℝ) :
    ∃ M_F ≥ (1 : ℝ), ∀ {F_g : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ 2 F_g →
      (∀ z, ‖F_g z‖ ≤ B ∧ ‖fderiv ℝ F_g z‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ F_g) z‖ ≤ B) →
      ∀ x₀ ∈ D, ∀ θ ∈ Icc (-1 : ℝ) 1,
        ∀ k ∈ ({0, 1, 2} : Finset ℕ),
          |iteratedDeriv k (fun t : ℝ ↦ F_g (normalParamMap Ω (x₀, t))) θ| ≤ M_F := by
  obtain ⟨R, hR⟩ := hD.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hN_cont : Continuous (normalVec Ω) := by
    have hN_eq : normalVec Ω = gradient Ω := funext fun z ↦ normalVec_def Ω z
    rw [hN_eq]
    unfold gradient
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hΩ.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 5)).continuous
  obtain ⟨M_N, hM_N⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (max R 1)).exists_bound_of_continuousOn
      hN_cont.continuousOn
  let N_max := max M_N 0 + 1
  let B' := max B 0
  let M_F := max (max B' (B' * N_max)) (max (B' * N_max ^ 2) 1)
  refine ⟨M_F, le_trans (le_max_right _ 1) (le_max_right _ _),
    fun {F_g} hFg hB x₀ hx₀ θ _ k hk ↦ ?_⟩
  have hx₀_ball : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (max R 1) :=
    Metric.closedBall_subset_closedBall (le_max_left R 1) (hR hx₀)
  have hN_le : ‖normalVec Ω x₀‖ ≤ N_max := by
    have h1 := hM_N x₀ hx₀_ball
    have h2 : M_N ≤ max M_N 0 := le_max_left _ _
    dsimp only [N_max]; linarith
  let ray : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x₀ + t • normalVec Ω x₀
  have hd_ray : ∀ t : ℝ, HasDerivAt ray (normalVec Ω x₀) t := fun t ↦ by
    simpa [ray] using ((hasDerivAt_id t).smul_const (normalVec Ω x₀)).const_add x₀
  have hd1 : ∀ t : ℝ, deriv (F_g ∘ ray) t = fderiv ℝ F_g (ray t) (normalVec Ω x₀) := by
    intro t
    have h1 :=
      ((hFg.differentiable (by decide)).differentiableAt (x := ray t)).hasFDerivAt.comp_hasDerivAt
        t (hd_ray t)
    exact h1.deriv
  have hB'_nn : 0 ≤ B' := le_max_right B 0
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · rw [iteratedDeriv_zero]
    have h0 : |F_g (normalParamMap Ω (x₀, θ))| ≤ B' := by
      rw [← Real.norm_eq_abs]
      exact le_trans (hB _).1 (le_max_left B 0)
    exact le_trans h0 (le_trans (le_max_left _ _) (le_max_left _ _))
  · rw [iteratedDeriv_one]
    change |deriv (F_g ∘ ray) θ| ≤ M_F
    rw [hd1 θ, ← Real.norm_eq_abs]
    have h1 : ‖fderiv ℝ F_g (ray θ)‖ ≤ B' := le_trans (hB _).2.1 (le_max_left B 0)
    calc ‖fderiv ℝ F_g (ray θ) (normalVec Ω x₀)‖
        ≤ ‖fderiv ℝ F_g (ray θ)‖ * ‖normalVec Ω x₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ B' * N_max := mul_le_mul h1 hN_le (norm_nonneg _) hB'_nn
      _ ≤ M_F := le_trans (le_max_right _ _) (le_max_left _ _)
  · rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfun_eq : deriv (fun t : ℝ ↦ F_g (normalParamMap Ω (x₀, t))) =
        fun t : ℝ ↦ fderiv ℝ F_g (ray t) (normalVec Ω x₀) := funext hd1
    rw [hfun_eq]
    have hf'_cd : ContDiff ℝ 1 (fderiv ℝ F_g) :=
      hFg.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have hd2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ F_g (ray t) (normalVec Ω x₀))
        ((fderiv ℝ (fderiv ℝ F_g) (ray θ) (normalVec Ω x₀)) (normalVec Ω x₀)) θ := by
      have hclm := ((hf'_cd.differentiable (by decide)).differentiableAt (x := ray θ)).hasFDerivAt
      exact ((ContinuousLinearMap.apply ℝ ℝ (normalVec Ω x₀)).hasFDerivAt.comp (ray θ)
        hclm).comp_hasDerivAt θ (hd_ray θ)
    rw [hd2.deriv, ← Real.norm_eq_abs]
    have h2 : ‖fderiv ℝ (fderiv ℝ F_g) (ray θ)‖ ≤ B' := le_trans (hB _).2.2 (le_max_left B 0)
    calc ‖fderiv ℝ (fderiv ℝ F_g) (ray θ) (normalVec Ω x₀) (normalVec Ω x₀)‖
        ≤ ‖fderiv ℝ (fderiv ℝ F_g) (ray θ) (normalVec Ω x₀)‖ * ‖normalVec Ω x₀‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ F_g) (ray θ)‖ * ‖normalVec Ω x₀‖) * ‖normalVec Ω x₀‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖fderiv ℝ (fderiv ℝ F_g) (ray θ)‖ * ‖normalVec Ω x₀‖ ^ 2 := by ring
      _ ≤ B' * N_max ^ 2 :=
          mul_le_mul h2 (pow_le_pow_left₀ (norm_nonneg _) hN_le 2) (sq_nonneg _) hB'_nn
      _ ≤ M_F := le_trans (le_max_left _ _) (le_max_right _ _)

/-- Uniform `C^2` bounds for `θ ↦ F_g (x₀ + θ • normalVec Ω x₀)` on `[-1, 1]` when `x₀` ranges
over a bounded set `D`. -/
private lemma exists_ray_F_g_deriv_bounds
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    {Ω F_g : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) (hFg : ContDiff ℝ 2 F_g) :
    ∃ M_F ≥ (1 : ℝ), ∀ x₀ ∈ D, ∀ θ ∈ Icc (-1 : ℝ) 1,
      ∀ k ∈ ({0, 1, 2} : Finset ℕ),
        |iteratedDeriv k (fun t : ℝ ↦ F_g (normalParamMap Ω (x₀, t))) θ| ≤ M_F := by
  obtain ⟨R, hR⟩ := hD.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hN_cont : Continuous (normalVec Ω) := by
    have hN_eq : normalVec Ω = gradient Ω := funext fun z ↦ normalVec_def Ω z
    rw [hN_eq]
    unfold gradient
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hΩ.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 5)).continuous
  obtain ⟨M_N, hM_N⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (max R 1)).exists_bound_of_continuousOn
      hN_cont.continuousOn
  let R_tot := max R 1 + max M_N 0 + 1
  have hK_ball : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_tot) :=
    isCompact_closedBall _ _
  obtain ⟨B₀, hB₀⟩ := hK_ball.exists_bound_of_continuousOn hFg.continuous.continuousOn
  obtain ⟨B₁, hB₁⟩ := hK_ball.exists_bound_of_continuousOn
    (hFg.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous.continuousOn
  obtain ⟨B₂, hB₂⟩ := hK_ball.exists_bound_of_continuousOn
    (((hFg.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2)).fderiv_right
      (by norm_cast : (0 : WithTop ℕ∞) + 1 ≤ 1))).continuous.continuousOn
  let N_max := max M_N 0 + 1
  let M_F := max (max B₀ (B₁ * N_max)) (max (B₂ * N_max ^ 2) 1)
  refine ⟨M_F, le_trans (le_max_right _ 1) (le_max_right _ _), fun x₀ hx₀ θ hθ k hk ↦ ?_⟩
  have hx₀_ball : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (max R 1) :=
    Metric.closedBall_subset_closedBall (le_max_left R 1) (hR hx₀)
  have hN_le : ‖normalVec Ω x₀‖ ≤ N_max := by
    have h1 := hM_N x₀ hx₀_ball
    have h2 : M_N ≤ max M_N 0 := le_max_left _ _
    dsimp only [N_max]; linarith
  have hpt_ball : normalParamMap Ω (x₀, θ) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_tot := by
    rw [Metric.mem_closedBall, dist_zero_right, normalParamMap_def]
    calc ‖x₀ + θ • normalVec Ω x₀‖ ≤ ‖x₀‖ + |θ| * ‖normalVec Ω x₀‖ := by
          calc ‖x₀ + θ • normalVec Ω x₀‖ ≤ ‖x₀‖ + ‖θ • normalVec Ω x₀‖ := norm_add_le _ _
            _ = ‖x₀‖ + |θ| * ‖normalVec Ω x₀‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ ≤ max R 1 + 1 * N_max := by
          have hx_norm : ‖x₀‖ ≤ max R 1 := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hx₀_ball
          have hθ_abs : |θ| ≤ 1 := abs_le.mpr hθ
          gcongr
      _ ≤ R_tot := by dsimp only [R_tot]; linarith
  let ray : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x₀ + t • normalVec Ω x₀
  have hd_ray : ∀ t : ℝ, HasDerivAt ray (normalVec Ω x₀) t := fun t ↦ by
    simpa [ray] using ((hasDerivAt_id t).smul_const (normalVec Ω x₀)).const_add x₀
  have hd1 : ∀ t : ℝ, deriv (F_g ∘ ray) t = fderiv ℝ F_g (ray t) (normalVec Ω x₀) := by
    intro t
    have h1 :=
      ((hFg.differentiable (by decide)).differentiableAt (x := ray t)).hasFDerivAt.comp_hasDerivAt
        t (hd_ray t)
    exact h1.deriv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · rw [iteratedDeriv_zero]
    have := hB₀ _ hpt_ball
    rw [Real.norm_eq_abs] at this
    exact le_trans this (le_trans (le_max_left _ _) (le_max_left _ _))
  · rw [iteratedDeriv_one]
    change |deriv (F_g ∘ ray) θ| ≤ M_F
    rw [hd1 θ, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ F_g (ray θ) (normalVec Ω x₀)‖
        ≤ ‖fderiv ℝ F_g (ray θ)‖ * ‖normalVec Ω x₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ B₁ * N_max := mul_le_mul (hB₁ _ hpt_ball) hN_le (norm_nonneg _)
          (le_trans (norm_nonneg _) (hB₁ _ hpt_ball))
      _ ≤ M_F := le_trans (le_max_right _ _) (le_max_left _ _)
  · rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfun_eq : deriv (fun t : ℝ ↦ F_g (normalParamMap Ω (x₀, t))) =
        fun t : ℝ ↦ fderiv ℝ F_g (ray t) (normalVec Ω x₀) := funext hd1
    rw [hfun_eq]
    have hf'_cd : ContDiff ℝ 1 (fderiv ℝ F_g) :=
      hFg.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have hd2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ F_g (ray t) (normalVec Ω x₀))
        ((fderiv ℝ (fderiv ℝ F_g) (ray θ) (normalVec Ω x₀)) (normalVec Ω x₀)) θ := by
      have hclm := ((hf'_cd.differentiable (by decide)).differentiableAt (x := ray θ)).hasFDerivAt
      exact ((ContinuousLinearMap.apply ℝ ℝ (normalVec Ω x₀)).hasFDerivAt.comp (ray θ)
        hclm).comp_hasDerivAt θ (hd_ray θ)
    rw [hd2.deriv, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ (fderiv ℝ F_g) (ray θ) (normalVec Ω x₀) (normalVec Ω x₀)‖
        ≤ ‖fderiv ℝ (fderiv ℝ F_g) (ray θ) (normalVec Ω x₀)‖ * ‖normalVec Ω x₀‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ F_g) (ray θ)‖ * ‖normalVec Ω x₀‖) * ‖normalVec Ω x₀‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖fderiv ℝ (fderiv ℝ F_g) (ray θ)‖ * ‖normalVec Ω x₀‖ ^ 2 := by ring
      _ ≤ B₂ * N_max ^ 2 := by
          have hB2_nn : 0 ≤ B₂ := le_trans (norm_nonneg _) (hB₂ _ hpt_ball)
          have hsq : ‖normalVec Ω x₀‖ ^ 2 ≤ N_max ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hN_le 2
          exact mul_le_mul (hB₂ _ hpt_ball) hsq (sq_nonneg _) hB2_nn
      _ ≤ M_F := le_trans (le_max_left _ _) (le_max_right _ _)

/-- Second-order Taylor bound on `[-\Theta, \Theta]` for a `C^2` scalar function `g` with
`|g''(t)| ≤ M₂`: `|g(\theta) - (g(0) + g'(0) \theta)| ≤ (M₂ / 2) \theta^2`. -/
private lemma abs_sub_taylor_two_1d {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {M₂ : ℝ}
    {Θ : ℝ} (hΘ : 0 < Θ)
    (hbound : ∀ t ∈ Icc (-Θ) Θ, |iteratedDeriv 2 g t| ≤ M₂)
    {θ : ℝ} (hθ : θ ∈ Icc (-Θ) Θ) :
    |g θ - (g 0 + deriv g 0 * θ)| ≤ (M₂ / 2) * θ ^ 2 := by
  have hd1 : ∀ t ∈ uIcc (0 : ℝ) θ, HasDerivAt g (deriv g t) t := fun t _ ↦
    ((hg.differentiable (by decide)).differentiableAt (x := t)).hasDerivAt
  have hcont1 : Continuous (deriv g) := hg.continuous_deriv (by decide)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 (hcont1.intervalIntegrable 0 θ)
  have hd_u : ∀ t ∈ uIcc (0 : ℝ) θ, HasDerivAt (fun s : ℝ ↦ s - θ) 1 t := fun t _ ↦
    (hasDerivAt_id t).sub_const θ
  have hd_v : ∀ t ∈ uIcc (0 : ℝ) θ, HasDerivAt (deriv g) (iteratedDeriv 2 g t) t := by
    intro t _
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hg'_cd : ContDiff ℝ 1 (deriv g) :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
        (hg.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2))
    exact ((hg'_cd.differentiable (by decide)).differentiableAt (x := t)).hasDerivAt
  have hcont2 : Continuous (iteratedDeriv 2 g) := by
    have heq : iteratedDeriv 2 g = fun t ↦ fderiv ℝ (fderiv ℝ g) t 1 1 := by
      ext t
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hf'_cd : ContDiff ℝ 1 (fderiv ℝ g) :=
        hg.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2)
      have hd := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp t
        ((hf'_cd.differentiable (by decide)).differentiableAt (x := t)).hasFDerivAt).hasDerivAt
      exact hd.deriv
    rw [heq]
    exact ((((hg.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2)).fderiv_right
      (by norm_cast : (0 : WithTop ℕ∞) + 1 ≤ 1))).continuous.clm_apply
      continuous_const).clm_apply continuous_const
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd_u hd_v
    (continuous_one.intervalIntegrable 0 θ) (hcont2.intervalIntegrable 0 θ)
  simp only [one_mul, sub_self, zero_mul, zero_sub] at hibp
  have hid : g θ - (g 0 + deriv g 0 * θ) =
      ∫ t in (0 : ℝ)..θ, (θ - t) * iteratedDeriv 2 g t := by
    have h1 : g θ - g 0 = ∫ t in (0 : ℝ)..θ, deriv g t := hftc.symm
    have h2 : ∫ t in (0 : ℝ)..θ, (t - θ) * iteratedDeriv 2 g t =
        -(∫ t in (0 : ℝ)..θ, (θ - t) * iteratedDeriv 2 g t) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    linarith
  rw [hid]
  rcases le_or_gt 0 θ with hθ0 | hθ0
  · have hmono := intervalIntegral.integral_mono_on hθ0
      ((by fun_prop : Continuous fun t : ℝ ↦ (θ - t) * iteratedDeriv 2 g t).intervalIntegrable
        (μ := volume) 0 θ)
      ((by fun_prop : Continuous fun t : ℝ ↦ M₂ * (θ - t)).intervalIntegrable (μ := volume) 0 θ)
      (fun t ht ↦ ?_)
    · have hneg := intervalIntegral.integral_mono_on hθ0
        ((by fun_prop : Continuous fun t : ℝ ↦ -((θ - t) * iteratedDeriv 2 g t)).intervalIntegrable
          (μ := volume) 0 θ)
        ((by fun_prop : Continuous fun t : ℝ ↦ M₂ * (θ - t)).intervalIntegrable
          (μ := volume) 0 θ)
        (fun t ht ↦ ?_)
      · rw [intervalIntegral.integral_neg] at hneg
        have hint_lin : ∫ t in (0 : ℝ)..θ, M₂ * (θ - t) = (M₂ / 2) * θ ^ 2 := by
          have hd_ant : ∀ t ∈ uIcc (0 : ℝ) θ,
              HasDerivAt (fun s : ℝ ↦ -(M₂ / 2) * (θ - s) ^ 2) (M₂ * (θ - t)) t := by
            intro t _
            have h0 := (hasDerivAt_const t θ).sub (hasDerivAt_id t)
            convert (h0.mul h0).const_mul (-(M₂ / 2)) using 1
            · ext s; simp [sq]
            · dsimp only [Pi.sub_apply, id_eq]; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_ant
            ((by fun_prop : Continuous fun t : ℝ ↦ M₂ * (θ - t)).intervalIntegrable
              (μ := volume) 0 θ)]
          ring
        rw [hint_lin] at hneg hmono
        exact abs_le.mpr ⟨by linarith only [hneg], hmono⟩
      · have ht_icc : t ∈ Icc (-Θ) Θ :=
          ⟨by linarith only [ht.1, hΘ], le_trans ht.2 hθ.2⟩
        have hsub_nn : 0 ≤ θ - t := sub_nonneg.mpr ht.2
        calc -((θ - t) * iteratedDeriv 2 g t) ≤ (θ - t) * |iteratedDeriv 2 g t| := by
              rw [← mul_neg]
              exact mul_le_mul_of_nonneg_left (neg_le_abs _) hsub_nn
          _ ≤ (θ - t) * M₂ := mul_le_mul_of_nonneg_left (hbound t ht_icc) hsub_nn
          _ = M₂ * (θ - t) := mul_comm _ _
    · have ht_icc : t ∈ Icc (-Θ) Θ :=
        ⟨by linarith only [ht.1, hΘ], le_trans ht.2 hθ.2⟩
      have hsub_nn : 0 ≤ θ - t := sub_nonneg.mpr ht.2
      calc (θ - t) * iteratedDeriv 2 g t ≤ (θ - t) * |iteratedDeriv 2 g t| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hsub_nn
        _ ≤ (θ - t) * M₂ := mul_le_mul_of_nonneg_left (hbound t ht_icc) hsub_nn
        _ = M₂ * (θ - t) := mul_comm _ _
  · rw [intervalIntegral.integral_symm, abs_neg]
    have hmono := intervalIntegral.integral_mono_on hθ0.le
      ((by fun_prop : Continuous fun t : ℝ ↦ (θ - t) * iteratedDeriv 2 g t).intervalIntegrable
        (μ := volume) θ 0)
      ((by fun_prop : Continuous fun t : ℝ ↦ M₂ * (t - θ)).intervalIntegrable (μ := volume) θ 0)
      (fun t ht ↦ ?_)
    · have hneg := intervalIntegral.integral_mono_on hθ0.le
        ((by fun_prop : Continuous fun t : ℝ ↦ -((θ - t) * iteratedDeriv 2 g t)).intervalIntegrable
          (μ := volume) θ 0)
        ((by fun_prop : Continuous fun t : ℝ ↦ M₂ * (t - θ)).intervalIntegrable
          (μ := volume) θ 0)
        (fun t ht ↦ ?_)
      · rw [intervalIntegral.integral_neg] at hneg
        have hint_lin : ∫ t in θ..(0 : ℝ), M₂ * (t - θ) = (M₂ / 2) * θ ^ 2 := by
          have hd_ant : ∀ t ∈ uIcc θ (0 : ℝ),
              HasDerivAt (fun s : ℝ ↦ (M₂ / 2) * (s - θ) ^ 2) (M₂ * (t - θ)) t := by
            intro t _
            have h0 := (hasDerivAt_id t).sub_const θ
            convert (h0.mul h0).const_mul (M₂ / 2) using 1
            · ext s; simp [sq]
            · simp only [id_eq]; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_ant
            ((by fun_prop : Continuous fun t : ℝ ↦ M₂ * (t - θ)).intervalIntegrable
              (μ := volume) θ 0)]
          ring
        rw [hint_lin] at hneg hmono
        exact abs_le.mpr ⟨by linarith only [hneg], hmono⟩
      · have ht_icc : t ∈ Icc (-Θ) Θ :=
          ⟨le_trans hθ.1 ht.1, by linarith only [ht.2, hΘ]⟩
        have hsub_nn : 0 ≤ t - θ := sub_nonneg.mpr ht.1
        calc -((θ - t) * iteratedDeriv 2 g t) = (t - θ) * iteratedDeriv 2 g t := by ring
          _ ≤ (t - θ) * |iteratedDeriv 2 g t| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hsub_nn
          _ ≤ (t - θ) * M₂ := mul_le_mul_of_nonneg_left (hbound t ht_icc) hsub_nn
          _ = M₂ * (t - θ) := mul_comm _ _
    · have ht_icc : t ∈ Icc (-Θ) Θ :=
        ⟨le_trans hθ.1 ht.1, by linarith only [ht.2, hΘ]⟩
      have hsub_nn : 0 ≤ t - θ := sub_nonneg.mpr ht.1
      calc (θ - t) * iteratedDeriv 2 g t = (t - θ) * (-iteratedDeriv 2 g t) := by ring
        _ ≤ (t - θ) * |iteratedDeriv 2 g t| :=
            mul_le_mul_of_nonneg_left (neg_le_abs _) hsub_nn
        _ ≤ (t - θ) * M₂ := mul_le_mul_of_nonneg_left (hbound t ht_icc) hsub_nn
        _ = M₂ * (t - θ) := mul_comm _ _

/-- **Uniform fiberwise asymptotic expansion** (`Section 3.2`,
`\eqref{Yint_def}`–`\eqref{Yint_diff}`): with threshold `\Theta_0` depending only on `(D, \Omega)`
and remainder constant `C` depending only on `(D, \Omega, \Theta, M_F)` across all `F_g \in C^2`
satisfying the ray `C^2` bound `M_F`. -/
theorem fiberOscillatoryIntegral_sub_asymptotic_le_of_ray_bounds
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) :
    ∃ Θ₀ ∈ Ioo (0 : ℝ) 1, ∀ Θ ∈ Ioo 0 Θ₀, ∀ {M_F : ℝ}, (1 : ℝ) ≤ M_F →
      ∃ C > 0, ∀ {F_g : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ 2 F_g →
        (∀ x₀ ∈ D, ∀ θ ∈ Icc (-1 : ℝ) 1, ∀ k ∈ ({0, 1, 2} : Finset ℕ),
          |iteratedDeriv k (fun t : ℝ ↦ F_g (normalParamMap Ω (x₀, t))) θ| ≤ M_F) →
        ∀ x₀ ∈ D, Ω x₀ = 0 → normalVec Ω x₀ ≠ 0 →
          ∀ {ν ρ : ℝ}, 0 < ν →
            |fiberOscillatoryIntegral Ω F_g x₀ Θ ρ ν -
              ν⁻¹ * Real.pi * Real.exp (-|ρ|) * (F_g x₀ / ‖normalVec Ω x₀‖)| ≤
              C * ‖normalVec Ω x₀‖ ^ (-3 : ℝ) := by
  obtain ⟨Θ_h, hΘ_h_mem, hS_mono_all⟩ := normalParamRescale_strictMonoOn hD hΩ
  obtain ⟨C_h, hC_h1, hh_bounds⟩ := normalParamFactor_bounds hD hΩ
  obtain ⟨Θ_μ, hΘ_μ_mem, C_μ, hC_μ1, hμ_bounds⟩ := normalJacobianFactor_bounds hD hΩ
  let Θ₀ : ℝ := min Θ_h (min Θ_μ (1 / (4 * C_h)))
  have hΘ₀_pos : 0 < Θ₀ :=
    lt_min hΘ_h_mem.1 (lt_min hΘ_μ_mem.1 (by positivity))
  have hΘ₀_lt1 : Θ₀ < 1 := lt_of_le_of_lt (min_le_left _ _) hΘ_h_mem.2
  refine ⟨Θ₀, ⟨hΘ₀_pos, hΘ₀_lt1⟩, fun Θ hΘ {M_F} hM_F1 ↦ ?_⟩
  have hΘ_pos : 0 < Θ := hΘ.1
  have hΘ_lt_h : Θ < Θ_h := lt_of_lt_of_le hΘ.2 (min_le_left _ _)
  have hΘ_lt_μ : Θ < Θ_μ := lt_of_lt_of_le hΘ.2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hΘ_lt_Ch : Θ < 1 / (4 * C_h) :=
    lt_of_lt_of_le hΘ.2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have hΘ_lt1 : Θ < 1 := lt_trans hΘ.2 hΘ₀_lt1
  let Θ' : ℝ := (Θ + Θ_μ) / 2
  have hΘ'_mem : Θ' ∈ Ioo 0 Θ_μ := by
    dsimp only [Θ']; exact ⟨by linarith, by linarith⟩
  let M_Φ : ℝ := C_μ * M_F + 2 * C_μ * M_F + C_μ * M_F
  let M_S2 : ℝ := 2 * C_h + C_h
  let M_S3 : ℝ := 3 * C_h + C_h
  let M_G2 : ℝ := M_Φ + 3 * (M_Φ + M_F * M_S2) * 2 * M_S2 +
    (M_F + 2 * (M_Φ + M_F * M_S2)) * M_S3
  let C_tot : ℝ := M_F * (4 / Θ) + (M_Φ + M_F * M_S2) * Real.log 4 + 16 * M_G2 * Θ + 1
  refine ⟨C_tot, by positivity, fun {F_g} hFg hF_bounds x₀ hx₀ hΩx₀ hN_ne {ν ρ} hν ↦ ?_⟩
  have hN_pos : 0 < ‖normalVec Ω x₀‖ := norm_pos_iff.mpr hN_ne
  obtain ⟨_, hS_negΘ, hS_posΘ⟩ := hS_mono_all Θ ⟨hΘ_pos, hΘ_lt_h⟩ x₀ hx₀
  let S : ℝ → ℝ := normalParamRescale Ω x₀
  let h : ℝ → ℝ := normalParamFactor Ω x₀
  let μ : ℝ → ℝ := normalJacobianFactor Ω x₀
  let f_ray : ℝ → ℝ := fun θ ↦ F_g (normalParamMap Ω (x₀, θ))
  let Φ : ℝ → ℝ := fun θ ↦ μ θ * f_ray θ
  have hh_cd : ContDiff ℝ 3 h := normalParamFactor_contDiff hΩ x₀
  have hS_cd : ContDiff ℝ 3 S := contDiff_id.mul hh_cd
  have hμ_cd : ContDiff ℝ 2 μ := by
    classical
    let V := tangentHyperplane Ω x₀
    let b := stdOrthonormalBasis ℝ V
    let A : V →ₗ[ℝ] V := (tangentHyperplane Ω x₀).orthogonalProjectionOnto.toLinearMap.comp
      ((hessianOp Ω x₀).comp (tangentHyperplane Ω x₀).subtype)
    let M : Matrix (Fin (finrank ℝ V)) (Fin (finrank ℝ V)) ℝ :=
      LinearMap.toMatrix b.toBasis b.toBasis A
    have hdet_eq : μ = fun t : ℝ ↦
        ((1 : Matrix (Fin (finrank ℝ V)) (Fin (finrank ℝ V)) ℝ) + t • M).det := by
      ext t
      change LinearMap.det (LinearMap.id + t • A) =
        ((1 : Matrix (Fin (finrank ℝ V)) (Fin (finrank ℝ V)) ℝ) + t • M).det
      rw [← LinearMap.det_toMatrix b.toBasis, map_add, map_smul, LinearMap.toMatrix_id]
    rw [hdet_eq]
    simp_rw [Matrix.det_apply]
    refine ContDiff.sum fun σ _ ↦ ContDiff.const_smul _ ?_
    refine Finset.induction_on (Finset.univ : Finset (Fin (finrank ℝ V)))
      (by simp [contDiff_const]) fun i s hi ih ↦ ?_
    simp only [Finset.prod_insert hi, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (contDiff_const.add (contDiff_id.mul contDiff_const)).mul ih
  have hf_cd : ContDiff ℝ 2 f_ray := by
    have hf_eq : f_ray = fun θ : ℝ ↦ F_g (x₀ + θ • normalVec Ω x₀) := rfl
    rw [hf_eq]
    exact hFg.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hΦ_cd : ContDiff ℝ 2 Φ := hμ_cd.mul hf_cd
  have hS0 : S 0 = 0 := normalParamRescale_zero Ω x₀
  have hS'_eq : ∀ θ : ℝ, deriv S θ = h θ + θ * deriv h θ := by
    intro θ
    have hd1 : HasDerivAt (fun t : ℝ ↦ t * h t) (1 * h θ + θ * deriv h θ) θ :=
      (hasDerivAt_id θ).mul
        (((hh_cd.differentiable (by decide)).differentiableAt (x := θ)).hasDerivAt)
    exact hd1.deriv.trans (by ring)
  have hS'0 : deriv S 0 = 1 := by
    rw [hS'_eq 0, zero_mul, add_zero]
    exact normalParamFactor_zero Ω x₀
  have hS''_eq : ∀ θ : ℝ, iteratedDeriv 2 S θ = 2 * deriv h θ + θ * iteratedDeriv 2 h θ := by
    intro θ
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv S = fun t : ℝ ↦ h t + t * deriv h t := funext hS'_eq
    rw [hfun]
    have hh'_cd : ContDiff ℝ 2 (deriv h) :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
        (hh_cd.fderiv_right (by norm_cast : (2 : WithTop ℕ∞) + 1 ≤ 3))
    have hd1 := ((hh_cd.differentiable (by decide)).differentiableAt (x := θ)).hasDerivAt
    have hd2 := (hasDerivAt_id θ).mul
      (((hh'_cd.differentiable (by decide)).differentiableAt (x := θ)).hasDerivAt)
    refine (hd1.add hd2).deriv.trans ?_
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    simp only [id_eq]
    ring
  have hS'''_eq : ∀ θ : ℝ, iteratedDeriv 3 S θ =
      3 * iteratedDeriv 2 h θ + θ * iteratedDeriv 3 h θ := by
    intro θ
    rw [iteratedDeriv_succ (n := 2)]
    have hfun : iteratedDeriv 2 S = fun t : ℝ ↦ 2 * deriv h t + t * iteratedDeriv 2 h t :=
      funext hS''_eq
    rw [hfun]
    have hh'_cd : ContDiff ℝ 2 (deriv h) :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
        (hh_cd.fderiv_right (by norm_cast : (2 : WithTop ℕ∞) + 1 ≤ 3))
    have hh''_cd : ContDiff ℝ 1 (iteratedDeriv 2 h) := by
      rw [show iteratedDeriv 2 h = deriv (deriv h) by rw [iteratedDeriv_succ, iteratedDeriv_one]]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
        (hh'_cd.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2))
    have hd1 :=
      (((hh'_cd.differentiable (by decide)).differentiableAt (x := θ)).hasDerivAt).const_mul 2
    have hd2 := (hasDerivAt_id θ).mul
      (((hh''_cd.differentiable (by decide)).differentiableAt (x := θ)).hasDerivAt)
    refine (hd1.add hd2).deriv.trans ?_
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, iteratedDeriv_succ (n := 2),
      show iteratedDeriv 2 h = deriv (deriv h) by rw [iteratedDeriv_succ, iteratedDeriv_one]]
    simp only [id_eq]
    ring
  have hS_bounds_icc : ∀ θ ∈ Icc (-Θ) Θ,
      (1 / 2 : ℝ) ≤ h θ ∧ h θ ≤ 3 / 2 ∧
      (1 / 2 : ℝ) ≤ deriv S θ ∧ deriv S θ ≤ 2 ∧
      |iteratedDeriv 2 S θ| ≤ M_S2 ∧ |iteratedDeriv 3 S θ| ≤ M_S3 := by
    intro θ hθ_icc
    have hθ_ioo : θ ∈ Ioo (-1 : ℝ) 1 :=
      ⟨by linarith only [hθ_icc.1, hΘ_lt1], by linarith only [hθ_icc.2, hΘ_lt1]⟩
    obtain ⟨hdev, hder⟩ := hh_bounds x₀ hx₀ θ hθ_ioo
    have habs_θ : |θ| ≤ Θ := abs_le.mpr hθ_icc
    have hCθ : C_h * |θ| ≤ 1 / 4 := by
      have h1 : Θ * (4 * C_h) ≤ 1 := (le_div_iff₀ (by positivity)).mp hΘ_lt_Ch.le
      have h2 : C_h * |θ| ≤ C_h * Θ := mul_le_mul_of_nonneg_left habs_θ (by positivity)
      linarith only [h1, h2]
    have hh_lo : 3 / 4 ≤ h θ := by
      have h1 := (abs_le.mp hdev).1
      change -(C_h * |θ|) ≤ h θ - 1 at h1
      linarith only [h1, hCθ]
    have hh_hi : h θ ≤ 3 / 2 := by
      have h2 := (abs_le.mp hdev).2
      change h θ - 1 ≤ C_h * |θ| at h2
      linarith only [h2, hCθ]
    have hd1 : |deriv h θ| ≤ C_h := by simpa [iteratedDeriv_one] using hder 1 (by simp)
    have hd2 : |iteratedDeriv 2 h θ| ≤ C_h := hder 2 (by simp)
    have hd3 : |iteratedDeriv 3 h θ| ≤ C_h := hder 3 (by simp)
    have hθ1 : |θ| ≤ 1 := le_trans habs_θ hΘ_lt1.le
    refine ⟨by linarith only [hh_lo], hh_hi, ?_, ?_, ?_, ?_⟩
    · rw [hS'_eq θ]
      have hterm : |θ * deriv h θ| ≤ 1 / 4 := by
        rw [abs_mul]
        calc |θ| * |deriv h θ| ≤ |θ| * C_h := mul_le_mul_of_nonneg_left hd1 (abs_nonneg θ)
          _ = C_h * |θ| := mul_comm _ _
          _ ≤ 1 / 4 := hCθ
      linarith only [hh_lo, (abs_le.mp hterm).1]
    · rw [hS'_eq θ]
      have hterm : |θ * deriv h θ| ≤ 1 / 4 := by
        rw [abs_mul]
        calc |θ| * |deriv h θ| ≤ |θ| * C_h := mul_le_mul_of_nonneg_left hd1 (abs_nonneg θ)
          _ = C_h * |θ| := mul_comm _ _
          _ ≤ 1 / 4 := hCθ
      linarith only [hh_hi, (abs_le.mp hterm).2]
    · rw [hS''_eq θ]
      calc |2 * deriv h θ + θ * iteratedDeriv 2 h θ|
          ≤ |2 * deriv h θ| + |θ * iteratedDeriv 2 h θ| := abs_add_le _ _
        _ = 2 * |deriv h θ| + |θ| * |iteratedDeriv 2 h θ| := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * C_h + 1 * C_h := add_le_add
            (mul_le_mul_of_nonneg_left hd1 two_pos.le)
            (mul_le_mul hθ1 hd2 (abs_nonneg _) zero_le_one)
        _ = M_S2 := by dsimp only [M_S2]; ring
    · rw [hS'''_eq θ]
      calc |3 * iteratedDeriv 2 h θ + θ * iteratedDeriv 3 h θ|
          ≤ |3 * iteratedDeriv 2 h θ| + |θ * iteratedDeriv 3 h θ| := abs_add_le _ _
        _ = 3 * |iteratedDeriv 2 h θ| + |θ| * |iteratedDeriv 3 h θ| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        _ ≤ 3 * C_h + 1 * C_h := add_le_add
            (mul_le_mul_of_nonneg_left hd2 (by norm_num))
            (mul_le_mul hθ1 hd3 (abs_nonneg _) zero_le_one)
        _ = M_S3 := by dsimp only [M_S3]; ring
  have hΦ'_eq : ∀ θ : ℝ, deriv Φ θ = deriv μ θ * f_ray θ + μ θ * deriv f_ray θ := by
    intro θ
    have hd1 := ((hμ_cd.differentiable (by decide)).differentiableAt (x := θ)).hasDerivAt
    have hd2 := ((hf_cd.differentiable (by decide)).differentiableAt (x := θ)).hasDerivAt
    exact (hd1.mul hd2).deriv
  have hΦ''_eq : ∀ θ : ℝ, iteratedDeriv 2 Φ θ =
      iteratedDeriv 2 μ θ * f_ray θ + 2 * deriv μ θ * deriv f_ray θ +
        μ θ * iteratedDeriv 2 f_ray θ := by
    intro θ
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv Φ = fun t : ℝ ↦ deriv μ t * f_ray t + μ t * deriv f_ray t := funext hΦ'_eq
    rw [hfun]
    have hμ'_cd : ContDiff ℝ 1 (deriv μ) :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
        (hμ_cd.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2))
    have hf'_cd : ContDiff ℝ 1 (deriv f_ray) :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
        (hf_cd.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2))
    have hd1 := (((hμ'_cd.differentiable (by decide)).differentiableAt (x := θ)).hasDerivAt).mul
      (((hf_cd.differentiable (by decide)).differentiableAt (x := θ)).hasDerivAt)
    have hd2 := (((hμ_cd.differentiable (by decide)).differentiableAt (x := θ)).hasDerivAt).mul
      (((hf'_cd.differentiable (by decide)).differentiableAt (x := θ)).hasDerivAt)
    refine (hd1.add hd2).deriv.trans ?_
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    ring
  have hΦ_bounds_icc : ∀ θ ∈ Icc (-Θ) Θ,
      |Φ θ| ≤ M_Φ ∧ |deriv Φ θ| ≤ M_Φ ∧ |iteratedDeriv 2 Φ θ| ≤ M_Φ := by
    intro θ hθ_icc
    have hΘ_lt_Θ' : Θ < Θ' := by dsimp only [Θ']; linarith only [hΘ_lt_μ]
    have hθ_ioo : θ ∈ Ioo (-Θ') Θ' :=
      ⟨by linarith only [hθ_icc.1, hΘ_lt_Θ'], by linarith only [hθ_icc.2, hΘ_lt_Θ']⟩
    have hθ_1 : θ ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith only [hθ_icc.1, hΘ_lt1], by linarith only [hθ_icc.2, hΘ_lt1]⟩
    obtain ⟨_, hμd⟩ := hμ_bounds Θ' hΘ'_mem x₀ hx₀ θ hθ_ioo
    have hμ0 : |μ θ| ≤ C_μ := by simpa [iteratedDeriv_zero] using hμd 0 (by simp)
    have hμ1 : |deriv μ θ| ≤ C_μ := by simpa [iteratedDeriv_one] using hμd 1 (by simp)
    have hμ2 : |iteratedDeriv 2 μ θ| ≤ C_μ := hμd 2 (by simp)
    have hf0 : |f_ray θ| ≤ M_F := by
      simpa [iteratedDeriv_zero] using hF_bounds x₀ hx₀ θ hθ_1 0 (by simp)
    have hf1 : |deriv f_ray θ| ≤ M_F := by
      simpa [iteratedDeriv_one] using hF_bounds x₀ hx₀ θ hθ_1 1 (by simp)
    have hf2 : |iteratedDeriv 2 f_ray θ| ≤ M_F := hF_bounds x₀ hx₀ θ hθ_1 2 (by simp)
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [Φ]
      rw [abs_mul]
      calc |μ θ| * |f_ray θ| ≤ C_μ * M_F :=
            mul_le_mul hμ0 hf0 (abs_nonneg _) (by positivity)
        _ ≤ M_Φ := by
            dsimp only [M_Φ]
            linarith only [mul_pos (by positivity : (0 : ℝ) < C_μ) (by positivity : (0 : ℝ) < M_F)]
    · rw [hΦ'_eq θ]
      calc |deriv μ θ * f_ray θ + μ θ * deriv f_ray θ|
          ≤ |deriv μ θ| * |f_ray θ| + |μ θ| * |deriv f_ray θ| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ C_μ * M_F + C_μ * M_F := add_le_add
            (mul_le_mul hμ1 hf0 (abs_nonneg _) (by positivity))
            (mul_le_mul hμ0 hf1 (abs_nonneg _) (by positivity))
        _ ≤ M_Φ := by
            dsimp only [M_Φ]
            linarith only [mul_pos (by positivity : (0 : ℝ) < C_μ) (by positivity : (0 : ℝ) < M_F)]
    · rw [hΦ''_eq θ]
      calc |iteratedDeriv 2 μ θ * f_ray θ + 2 * deriv μ θ * deriv f_ray θ +
              μ θ * iteratedDeriv 2 f_ray θ|
          ≤ |iteratedDeriv 2 μ θ * f_ray θ + 2 * deriv μ θ * deriv f_ray θ| +
              |μ θ * iteratedDeriv 2 f_ray θ| := abs_add_le _ _
        _ ≤ |iteratedDeriv 2 μ θ| * |f_ray θ| + 2 * |deriv μ θ| * |deriv f_ray θ| +
              |μ θ| * |iteratedDeriv 2 f_ray θ| := by
              have h1 := abs_add_le (iteratedDeriv 2 μ θ * f_ray θ) (2 * deriv μ θ * deriv f_ray θ)
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h1
              rw [abs_mul]
              linarith only [h1]
        _ ≤ C_μ * M_F + 2 * C_μ * M_F + C_μ * M_F := by
              have hb1 := mul_le_mul hμ2 hf0 (abs_nonneg _) (by positivity)
              have hb2 := mul_le_mul (mul_le_mul_of_nonneg_left hμ1 two_pos.le) hf1
                (abs_nonneg _) (by positivity)
              have hb3 := mul_le_mul hμ0 hf2 (abs_nonneg _) (by positivity)
              linarith only [hb1, hb2, hb3]
        _ = M_Φ := rfl
  have hΦ0 : Φ 0 = F_g x₀ := by
    simp [Φ, μ, f_ray, normalJacobianFactor_zero, normalParamMap_def]
  have hF0_abs : |F_g x₀| ≤ M_F := by
    simpa [f_ray, normalParamMap_def, iteratedDeriv_zero] using
      hF_bounds x₀ hx₀ 0 ⟨by norm_num, by norm_num⟩ 0 (by simp)
  let A₀ : ℝ := deriv Φ 0 - F_g x₀ * iteratedDeriv 2 S 0
  have hA₀_abs : |A₀| ≤ M_Φ + M_F * M_S2 := by
    have h0_icc : (0 : ℝ) ∈ Icc (-Θ) Θ := ⟨by linarith, by linarith⟩
    calc |deriv Φ 0 - F_g x₀ * iteratedDeriv 2 S 0|
        ≤ |deriv Φ 0| + |F_g x₀| * |iteratedDeriv 2 S 0| := by
            rw [← abs_mul]; exact abs_sub _ _
      _ ≤ M_Φ + M_F * M_S2 := add_le_add (hΦ_bounds_icc 0 h0_icc).2.1
          (mul_le_mul hF0_abs (hS_bounds_icc 0 h0_icc).2.2.2.2.1 (abs_nonneg _) (by positivity))
  let G : ℝ → ℝ := fun θ ↦ Φ θ - (F_g x₀ + A₀ * S θ) * deriv S θ
  have hS'_cd : ContDiff ℝ 2 (deriv S) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
      (hS_cd.fderiv_right (by norm_cast : (2 : WithTop ℕ∞) + 1 ≤ 3))
  have hG_cd : ContDiff ℝ 2 G :=
    hΦ_cd.sub ((contDiff_const.add (contDiff_const.mul (hS_cd.of_le (by norm_cast)))).mul hS'_cd)
  have hG0 : G 0 = 0 := by
    simp [G, hΦ0, hS0, hS'0]
  have hG'_eq : ∀ θ : ℝ, deriv G θ =
      deriv Φ θ - (A₀ * deriv S θ * deriv S θ + (F_g x₀ + A₀ * S θ) * iteratedDeriv 2 S θ) := by
    intro θ
    have hdΦ := ((hΦ_cd.differentiable (by decide)).differentiableAt (x := θ)).hasDerivAt
    have hdS := ((hS_cd.differentiable (by decide)).differentiableAt (x := θ)).hasDerivAt
    have hdS' := ((hS'_cd.differentiable (by decide)).differentiableAt (x := θ)).hasDerivAt
    have hd_lin : HasDerivAt (fun t : ℝ ↦ F_g x₀ + A₀ * S t) (A₀ * deriv S θ) θ :=
      (hdS.const_mul A₀).const_add (F_g x₀)
    have hd_prod := hd_lin.mul hdS'
    have hrew : (A₀ * deriv S θ) * deriv S θ + (F_g x₀ + A₀ * S θ) * deriv (deriv S) θ =
        A₀ * deriv S θ * deriv S θ + (F_g x₀ + A₀ * S θ) * iteratedDeriv 2 S θ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [← hrew]
    exact (hdΦ.sub hd_prod).deriv
  have hG'0 : deriv G 0 = 0 := by
    rw [hG'_eq 0, hS0, hS'0]
    dsimp only [A₀]
    ring
  have hG''_eq : ∀ θ : ℝ, iteratedDeriv 2 G θ =
      iteratedDeriv 2 Φ θ -
        (3 * A₀ * deriv S θ * iteratedDeriv 2 S θ +
          (F_g x₀ + A₀ * S θ) * iteratedDeriv 3 S θ) := by
    intro θ
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv G = fun t : ℝ ↦
        deriv Φ t - (A₀ * deriv S t * deriv S t + (F_g x₀ + A₀ * S t) * iteratedDeriv 2 S t) :=
      funext hG'_eq
    rw [hfun]
    have hΦ'_cd : ContDiff ℝ 1 (deriv Φ) :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
        (hΦ_cd.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2))
    have hS''_cd : ContDiff ℝ 1 (iteratedDeriv 2 S) := by
      rw [show iteratedDeriv 2 S = deriv (deriv S) by rw [iteratedDeriv_succ, iteratedDeriv_one]]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
        (hS'_cd.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2))
    have hd1 := ((hΦ'_cd.differentiable (by decide)).differentiableAt (x := θ)).hasDerivAt
    have hdS := ((hS_cd.differentiable (by decide)).differentiableAt (x := θ)).hasDerivAt
    have hdS' := ((hS'_cd.differentiable (by decide)).differentiableAt (x := θ)).hasDerivAt
    have hdS'' := ((hS''_cd.differentiable (by decide)).differentiableAt (x := θ)).hasDerivAt
    have hd_a : HasDerivAt (fun t : ℝ ↦ A₀ * deriv S t * deriv S t)
        ((A₀ * deriv (deriv S) θ) * deriv S θ + (A₀ * deriv S θ) * deriv (deriv S) θ) θ :=
      ((hdS'.const_mul A₀).mul hdS')
    have hd_b : HasDerivAt (fun t : ℝ ↦ (F_g x₀ + A₀ * S t) * iteratedDeriv 2 S t)
        ((A₀ * deriv S θ) * iteratedDeriv 2 S θ +
          (F_g x₀ + A₀ * S θ) * deriv (iteratedDeriv 2 S) θ) θ :=
      ((hdS.const_mul A₀).const_add (F_g x₀)).mul hdS''
    refine (hd1.sub (hd_a.add hd_b)).deriv.trans ?_
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, iteratedDeriv_succ (n := 2),
      show iteratedDeriv 2 S = deriv (deriv S) by rw [iteratedDeriv_succ, iteratedDeriv_one],
      show iteratedDeriv 2 Φ = deriv (deriv Φ) by rw [iteratedDeriv_succ, iteratedDeriv_one]]
    ring
  have hG_bound : ∀ θ ∈ Icc (-Θ) Θ, |G θ| ≤ (M_G2 / 2) * θ ^ 2 := by
    have hG2_icc : ∀ t ∈ Icc (-Θ) Θ, |iteratedDeriv 2 G t| ≤ M_G2 := by
      intro t ht
      obtain ⟨_, hh_hi, _, hS'_hi, hS''_hi, hS'''_hi⟩ := hS_bounds_icc t ht
      have hSt_abs : |S t| ≤ 2 := by
        have ht1 : |t| ≤ 1 := le_trans (abs_le.mpr ht) hΘ_lt1.le
        have hh_nn : 0 ≤ h t := by linarith only [(hS_bounds_icc t ht).1]
        have : |S t| = |t| * h t := by
          change |t * h t| = |t| * h t
          rw [abs_mul, abs_of_nonneg hh_nn]
        rw [this]
        calc |t| * h t ≤ 1 * (3 / 2) := mul_le_mul ht1 hh_hi hh_nn zero_le_one
          _ ≤ 2 := by norm_num
      have hS'_nn : 0 ≤ deriv S t := by linarith only [(hS_bounds_icc t ht).2.2.1]
      rw [hG''_eq t]
      calc |iteratedDeriv 2 Φ t -
              (3 * A₀ * deriv S t * iteratedDeriv 2 S t +
                (F_g x₀ + A₀ * S t) * iteratedDeriv 3 S t)|
          ≤ |iteratedDeriv 2 Φ t| +
              (|3 * A₀ * deriv S t * iteratedDeriv 2 S t| +
                |(F_g x₀ + A₀ * S t) * iteratedDeriv 3 S t|) := by
              calc _ ≤ |iteratedDeriv 2 Φ t| +
                    |3 * A₀ * deriv S t * iteratedDeriv 2 S t +
                      (F_g x₀ + A₀ * S t) * iteratedDeriv 3 S t| := abs_sub _ _
                _ ≤ _ := add_le_add_right
                    (abs_add_le (3 * A₀ * deriv S t * iteratedDeriv 2 S t)
                      ((F_g x₀ + A₀ * S t) * iteratedDeriv 3 S t))
                    |iteratedDeriv 2 Φ t|
        _ ≤ M_Φ + (3 * (M_Φ + M_F * M_S2) * 2 * M_S2 +
              (M_F + 2 * (M_Φ + M_F * M_S2)) * M_S3) := by
              have h1 := (hΦ_bounds_icc t ht).2.2
              have h2 : |3 * A₀ * deriv S t * iteratedDeriv 2 S t| ≤
                  3 * (M_Φ + M_F * M_S2) * 2 * M_S2 := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
                  abs_of_nonneg hS'_nn]
                exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hA₀_abs (by norm_num))
                  hS'_hi hS'_nn (by positivity)) hS''_hi (abs_nonneg _) (by positivity)
              have h3 : |(F_g x₀ + A₀ * S t) * iteratedDeriv 3 S t| ≤
                  (M_F + 2 * (M_Φ + M_F * M_S2)) * M_S3 := by
                rw [abs_mul]
                have hlin_abs : |F_g x₀ + A₀ * S t| ≤ M_F + 2 * (M_Φ + M_F * M_S2) := by
                  calc |F_g x₀ + A₀ * S t| ≤ |F_g x₀| + |A₀| * |S t| := by
                        rw [← abs_mul]; exact abs_add_le _ _
                    _ ≤ M_F + (M_Φ + M_F * M_S2) * 2 :=
                        add_le_add hF0_abs
                          (mul_le_mul hA₀_abs hSt_abs (abs_nonneg _) (by positivity))
                    _ = M_F + 2 * (M_Φ + M_F * M_S2) := by ring
                exact mul_le_mul hlin_abs hS'''_hi (abs_nonneg _) (by positivity)
              linarith only [h1, h2, h3]
        _ = M_G2 := by dsimp only [M_G2]; ring
    intro θ hθ_icc
    have htay := abs_sub_taylor_two_1d hG_cd hΘ_pos hG2_icc hθ_icc
    rw [hG0, hG'0, zero_mul, add_zero, sub_zero] at htay
    exact htay
  let B : ℝ → ℝ := fun θ ↦ if θ = 0 then 0 else G θ / (deriv S θ * S θ ^ 2)
  have hB_meas : Measurable B :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (hG_cd.continuous.measurable.div
        (hS'_cd.continuous.measurable.mul (hS_cd.continuous.measurable.pow_const 2)))
  have hΦ_decomp : ∀ θ ∈ Icc (-Θ) Θ,
      Φ θ = (F_g x₀ + A₀ * S θ + B θ * S θ ^ 2) * deriv S θ := by
    intro θ hθ_icc
    by_cases hθ0 : θ = 0
    · subst hθ0
      simp [B, hΦ0, hS0, hS'0]
    · obtain ⟨hh_lo, _, hS'_lo, _, _, _⟩ := hS_bounds_icc θ hθ_icc
      have hS_ne : S θ ≠ 0 := by
        change θ * h θ ≠ 0
        exact mul_ne_zero hθ0 (by linarith only [hh_lo])
      have hS'_ne : deriv S θ ≠ 0 := by linarith only [hS'_lo]
      simp only [B, hθ0, ↓reduceIte, G]
      field_simp [hS_ne, hS'_ne]
      ring
  have hB_bound : ∀ θ ∈ Icc (-Θ) Θ, |B θ| ≤ 4 * M_G2 := by
    intro θ hθ_icc
    by_cases hθ0 : θ = 0
    · subst hθ0
      simp only [B, ↓reduceIte, abs_zero]
      positivity
    · obtain ⟨hh_lo, _, hS'_lo, _, _, _⟩ := hS_bounds_icc θ hθ_icc
      have hS_sq : θ ^ 2 ≤ 4 * S θ ^ 2 := by
        have h1 : |θ| ≤ 2 * |S θ| := by
          have : |S θ| = |θ| * h θ := by
            change |θ * h θ| = |θ| * h θ
            rw [abs_mul, abs_of_nonneg (by linarith only [hh_lo] : 0 ≤ h θ)]
          rw [this]
          calc |θ| = |θ| * 1 := (mul_one _).symm
            _ ≤ |θ| * (2 * h θ) :=
                mul_le_mul_of_nonneg_left (by linarith only [hh_lo]) (abs_nonneg θ)
            _ = 2 * (|θ| * h θ) := by ring
        calc θ ^ 2 = |θ| ^ 2 := (sq_abs θ).symm
          _ ≤ (2 * |S θ|) ^ 2 := pow_le_pow_left₀ (abs_nonneg θ) h1 2
          _ = 4 * S θ ^ 2 := by rw [mul_pow, sq_abs]; ring
      have hS_pos : 0 < S θ ^ 2 := by
        have hS_ne : S θ ≠ 0 := by
          change θ * h θ ≠ 0
          exact mul_ne_zero hθ0 (by linarith only [hh_lo])
        exact sq_pos_of_ne_zero hS_ne
      have hden_pos : 0 < deriv S θ * S θ ^ 2 := mul_pos (by linarith only [hS'_lo]) hS_pos
      simp only [B, hθ0, ↓reduceIte, abs_div, abs_of_pos hden_pos]
      rw [div_le_iff₀ hden_pos]
      calc |G θ| ≤ (M_G2 / 2) * θ ^ 2 := hG_bound θ hθ_icc
        _ ≤ (M_G2 / 2) * (4 * S θ ^ 2) := mul_le_mul_of_nonneg_left hS_sq (by positivity)
        _ = (4 * M_G2) * ((1 / 2) * S θ ^ 2) := by ring
        _ ≤ (4 * M_G2) * (deriv S θ * S θ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS'_lo hS_pos.le) (by positivity)
  let ε : ℝ := ν / ‖normalVec Ω x₀‖ ^ 2
  have hε_pos : 0 < ε := div_pos hν (sq_pos_of_pos hN_pos)
  let g₀ : ℝ → ℝ := fun u ↦ Real.cos (ρ * ε⁻¹ * u) / (u ^ 2 + ε ^ 2)
  let g₁ : ℝ → ℝ := fun u ↦ u * Real.cos (ρ * ε⁻¹ * u) / (u ^ 2 + ε ^ 2)
  let r₂ : ℝ → ℝ := fun θ ↦
    B θ * (S θ ^ 2 * Real.cos (ρ * ε⁻¹ * S θ) / (S θ ^ 2 + ε ^ 2)) * deriv S θ
  have hg₀_cont : Continuous g₀ :=
    Continuous.div (by fun_prop) (by fun_prop) (fun u ↦ by positivity)
  have hg₁_cont : Continuous g₁ :=
    Continuous.div (by fun_prop) (by fun_prop) (fun u ↦ by positivity)
  have hr₂_int : IntervalIntegrable r₂ volume (-Θ) Θ := by
    have hcont_rest : Continuous (fun θ ↦
        (S θ ^ 2 * Real.cos (ρ * ε⁻¹ * S θ) / (S θ ^ 2 + ε ^ 2)) * deriv S θ) := by
      refine Continuous.mul (Continuous.div ?_ ?_ (fun θ ↦ by positivity))
        (hS'_cd.continuous)
      · exact (hS_cd.continuous.pow 2).mul
          (Real.continuous_cos.comp (continuous_const.mul hS_cd.continuous))
      · exact (hS_cd.continuous.pow 2).add continuous_const
    have hB_int : IntervalIntegrable B volume (-Θ) Θ := by
      refine (intervalIntegrable_const (c := 4 * M_G2)).mono_fun' hB_meas.aestronglyMeasurable ?_
      refine ae_restrict_of_forall_mem measurableSet_uIoc fun θ hθ ↦ ?_
      rw [uIoc_of_le (by linarith only [hΘ_pos])] at hθ
      dsimp only
      rw [Real.norm_eq_abs]
      exact hB_bound θ (Ioc_subset_Icc_self hθ)
    have heq : r₂ = fun θ ↦ B θ *
        ((S θ ^ 2 * Real.cos (ρ * ε⁻¹ * S θ) / (S θ ^ 2 + ε ^ 2)) * deriv S θ) := by
      ext θ; dsimp only [r₂]; ring
    rw [heq]
    exact hB_int.mul_continuousOn hcont_rest.continuousOn
  have hY_split : fiberOscillatoryIntegral Ω F_g x₀ Θ ρ ν =
      ‖normalVec Ω x₀‖ ^ (-3 : ℝ) *
        (F_g x₀ * (∫ θ in (-Θ)..Θ, g₀ (S θ) * deriv S θ) +
          A₀ * (∫ θ in (-Θ)..Θ, g₁ (S θ) * deriv S θ) +
          ∫ θ in (-Θ)..Θ, r₂ θ) := by
    have hpt : EqOn (fun θ ↦
          (‖normalVec Ω x₀‖ * (normalJacobianFactor Ω x₀ θ * F_g (normalParamMap Ω (x₀, θ))) *
            Real.cos (ρ * ν⁻¹ * Ω (normalParamMap Ω (x₀, θ)))) /
            (Ω (normalParamMap Ω (x₀, θ)) ^ 2 + ν ^ 2))
        (fun θ ↦
          ‖normalVec Ω x₀‖ ^ (-3 : ℝ) *
            ((F_g x₀ * (g₀ (S θ) * deriv S θ) + A₀ * (g₁ (S θ) * deriv S θ)) + r₂ θ))
        (uIcc (-Θ) Θ) := by
      intro θ hθ
      dsimp only
      rw [uIcc_of_le (by linarith only [hΘ_pos])] at hθ
      have hΩ_eq : Ω (normalParamMap Ω (x₀, θ)) = ‖normalVec Ω x₀‖ ^ 2 * S θ := by
        have h1 := omega_eq_mul_normalParamFactor Ω (hΩ.of_le (by norm_cast)) hΩx₀ θ
        change Ω (normalParamMap Ω (x₀, θ)) = θ * ‖normalVec Ω x₀‖ ^ 2 * h θ at h1
        rw [h1]
        change θ * ‖normalVec Ω x₀‖ ^ 2 * h θ = ‖normalVec Ω x₀‖ ^ 2 * (θ * h θ)
        ring
      have harg : ρ * ν⁻¹ * Ω (normalParamMap Ω (x₀, θ)) = ρ * ε⁻¹ * S θ := by
        rw [hΩ_eq]
        dsimp only [ε]
        field_simp [hν.ne', hN_pos.ne']
      have hden : Ω (normalParamMap Ω (x₀, θ)) ^ 2 + ν ^ 2 =
          ‖normalVec Ω x₀‖ ^ 4 * (S θ ^ 2 + ε ^ 2) := by
        rw [hΩ_eq]
        dsimp only [ε]
        field_simp [hN_pos.ne']
      have hΦ_eq : normalJacobianFactor Ω x₀ θ * F_g (normalParamMap Ω (x₀, θ)) =
          (F_g x₀ + A₀ * S θ + B θ * S θ ^ 2) * deriv S θ := hΦ_decomp θ hθ
      rw [harg, hden, hΦ_eq, Real.rpow_neg hN_pos.le]
      norm_cast
      dsimp only [g₀, g₁, r₂]
      have hden_ne : S θ ^ 2 + ε ^ 2 ≠ 0 := by positivity
      field_simp [hN_pos.ne', hden_ne]
    have hint_g₀ : IntervalIntegrable
        (fun θ ↦ F_g x₀ * (g₀ (S θ) * deriv S θ)) volume (-Θ) Θ :=
      ((hg₀_cont.comp hS_cd.continuous).mul hS'_cd.continuous).intervalIntegrable (-Θ) Θ
        |>.const_mul (F_g x₀)
    have hint_g₁ : IntervalIntegrable
        (fun θ ↦ A₀ * (g₁ (S θ) * deriv S θ)) volume (-Θ) Θ :=
      ((hg₁_cont.comp hS_cd.continuous).mul hS'_cd.continuous).intervalIntegrable (-Θ) Θ
        |>.const_mul A₀
    rw [fiberOscillatoryIntegral, intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hint_g₀.add hint_g₁) hr₂_int,
      intervalIntegral.integral_add hint_g₀ hint_g₁,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hcov₀ : ∫ θ in (-Θ)..Θ, g₀ (S θ) * deriv S θ = ∫ u in (S (-Θ))..(S Θ), g₀ u :=
    intervalIntegral.integral_comp_mul_deriv
      (fun θ _ ↦ ((hS_cd.differentiable (by decide)).differentiableAt (x := θ)).hasDerivAt)
      (hS'_cd.continuous.continuousOn) hg₀_cont
  have hcov₁ : ∫ θ in (-Θ)..Θ, g₁ (S θ) * deriv S θ = ∫ u in (S (-Θ))..(S Θ), g₁ u :=
    intervalIntegral.integral_comp_mul_deriv
      (fun θ _ ↦ ((hS_cd.differentiable (by decide)).differentiableAt (x := θ)).hasDerivAt)
      (hS'_cd.continuous.continuousOn) hg₁_cont
  have hS_neg_lt : S (-Θ) < 0 := by linarith only [hS_negΘ, hΘ_pos]
  have hS_pos_gt : 0 < S Θ := by linarith only [hS_posΘ, hΘ_pos]
  have hS_neg_bounds : Θ / 2 ≤ |S (-Θ)| ∧ |S (-Θ)| ≤ 2 * Θ := by
    rw [abs_of_neg hS_neg_lt]
    have h_icc : (-Θ) ∈ Icc (-Θ) Θ := ⟨le_rfl, by linarith only [hΘ_pos]⟩
    have hh_hi := (hS_bounds_icc (-Θ) h_icc).2.1
    have hS_eq : S (-Θ) = -Θ * h (-Θ) := rfl
    refine ⟨by linarith only [hS_negΘ], ?_⟩
    rw [hS_eq]
    calc -(-Θ * h (-Θ)) = Θ * h (-Θ) := by ring
      _ ≤ Θ * (3 / 2) := mul_le_mul_of_nonneg_left hh_hi hΘ_pos.le
      _ ≤ 2 * Θ := by linarith only [hΘ_pos]
  have hS_pos_bounds : Θ / 2 ≤ S Θ ∧ S Θ ≤ 2 * Θ := by
    have h_icc : Θ ∈ Icc (-Θ) Θ := ⟨by linarith only [hΘ_pos], le_rfl⟩
    have hh_hi := (hS_bounds_icc Θ h_icc).2.1
    have hS_eq : S Θ = Θ * h Θ := rfl
    refine ⟨hS_posΘ, ?_⟩
    rw [hS_eq]
    calc Θ * h Θ ≤ Θ * (3 / 2) := mul_le_mul_of_nonneg_left hh_hi hΘ_pos.le
      _ ≤ 2 * Θ := by linarith only [hΘ_pos]
  have hb₀ : |(∫ u in (S (-Θ))..(S Θ), g₀ u) - ε⁻¹ * Real.pi * Real.exp (-|ρ|)| ≤ 4 / Θ := by
    have h1 := abs_intervalIntegral_cos_div_sq_add_sq_sub_le (ρ := ρ) hS_neg_lt hS_pos_gt hε_pos
    have hinv1 : |S (-Θ)|⁻¹ ≤ 2 / Θ := by
      rw [inv_le_comm₀ (abs_pos.mpr hS_neg_lt.ne) (by positivity)]
      calc (2 / Θ)⁻¹ = Θ / 2 := by field_simp [hΘ_pos.ne']
        _ ≤ |S (-Θ)| := hS_neg_bounds.1
    have hinv2 : (S Θ)⁻¹ ≤ 2 / Θ := by
      rw [inv_le_comm₀ hS_pos_gt (by positivity)]
      calc (2 / Θ)⁻¹ = Θ / 2 := by field_simp [hΘ_pos.ne']
        _ ≤ S Θ := hS_pos_bounds.1
    calc |(∫ u in (S (-Θ))..(S Θ), g₀ u) - ε⁻¹ * Real.pi * Real.exp (-|ρ|)|
        ≤ |S (-Θ)|⁻¹ + (S Θ)⁻¹ := h1
      _ ≤ 2 / Θ + 2 / Θ := add_le_add hinv1 hinv2
      _ = 4 / Θ := by ring
  have hb₁ : |∫ u in (S (-Θ))..(S Θ), g₁ u| ≤ Real.log 4 := by
    have h1 := abs_intervalIntegral_mul_cos_div_sq_add_sq_le (ρ := ρ) hS_neg_lt hS_pos_gt hε_pos
    have hratio_lo : (1 / 4 : ℝ) ≤ S Θ / |S (-Θ)| := by
      rw [le_div_iff₀ (abs_pos.mpr hS_neg_lt.ne)]
      linarith only [hS_pos_bounds.1, hS_neg_bounds.2]
    have hratio_hi : S Θ / |S (-Θ)| ≤ 4 := by
      rw [div_le_iff₀ (abs_pos.mpr hS_neg_lt.ne)]
      linarith only [hS_pos_bounds.2, hS_neg_bounds.1]
    have hlog_abs : |Real.log (S Θ / |S (-Θ)|)| ≤ Real.log 4 := by
      rw [abs_le]
      refine ⟨?_, Real.log_le_log (by positivity) hratio_hi⟩
      have h4_eq : -Real.log 4 = Real.log ((4 : ℝ)⁻¹) := (Real.log_inv 4).symm
      rw [h4_eq]
      exact Real.log_le_log (by positivity) (by linarith only [hratio_lo])
    exact h1.trans hlog_abs
  have hb₂ : |∫ θ in (-Θ)..Θ, r₂ θ| ≤ 16 * M_G2 * Θ := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 8 * M_G2)
      (a := -Θ) (b := Θ) (f := r₂) fun θ hθ ↦ by
        rw [uIoc_of_le (by linarith only [hΘ_pos])] at hθ
        have hθ_icc : θ ∈ Icc (-Θ) Θ := Ioc_subset_Icc_self hθ
        have hS'_nn : 0 ≤ deriv S θ := by linarith only [(hS_bounds_icc θ hθ_icc).2.2.1]
        have hS'_hi : deriv S θ ≤ 2 := (hS_bounds_icc θ hθ_icc).2.2.2.1
        have hden_pos : 0 < S θ ^ 2 + ε ^ 2 := by positivity
        rw [Real.norm_eq_abs]
        dsimp only [r₂]
        rw [abs_mul, abs_mul, abs_div, abs_mul, abs_sq, abs_of_pos hden_pos,
          abs_of_nonneg hS'_nn]
        have hfrac_le : S θ ^ 2 * |Real.cos (ρ * ε⁻¹ * S θ)| / (S θ ^ 2 + ε ^ 2) ≤ 1 := by
          calc S θ ^ 2 * |Real.cos (ρ * ε⁻¹ * S θ)| / (S θ ^ 2 + ε ^ 2)
              ≤ S θ ^ 2 * 1 / (S θ ^ 2 + ε ^ 2) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (sq_nonneg _)) hden_pos.le
            _ ≤ (S θ ^ 2 + ε ^ 2) / (S θ ^ 2 + ε ^ 2) :=
                div_le_div_of_nonneg_right (by linarith only [sq_nonneg ε]) hden_pos.le
            _ = 1 := div_self hden_pos.ne'
        calc |B θ| * (S θ ^ 2 * |Real.cos (ρ * ε⁻¹ * S θ)| / (S θ ^ 2 + ε ^ 2)) * deriv S θ
            ≤ (4 * M_G2) * 1 * 2 :=
              mul_le_mul (mul_le_mul (hB_bound θ hθ_icc) hfrac_le (by positivity)
                (by positivity)) hS'_hi hS'_nn (by positivity)
          _ = 8 * M_G2 := by ring
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith only [hΘ_pos] : 0 ≤ Θ - -Θ)] at hle
    calc |∫ θ in (-Θ)..Θ, r₂ θ| ≤ 8 * M_G2 * (Θ - -Θ) := hle
      _ = 16 * M_G2 * Θ := by ring
  have hlead_eq : ‖normalVec Ω x₀‖ ^ (-3 : ℝ) * (F_g x₀ * (ε⁻¹ * Real.pi * Real.exp (-|ρ|))) =
      ν⁻¹ * Real.pi * Real.exp (-|ρ|) * (F_g x₀ / ‖normalVec Ω x₀‖) := by
    rw [Real.rpow_neg hN_pos.le]
    norm_cast
    dsimp only [ε]
    field_simp [hν.ne', hN_pos.ne']
  rw [hY_split, hcov₀, hcov₁, ← hlead_eq, ← mul_sub, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hN_pos (-3 : ℝ)), mul_comm (‖normalVec Ω x₀‖ ^ (-3 : ℝ))]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN_pos.le (-3 : ℝ))
  have hsub_eq :
      (F_g x₀ * (∫ u in (S (-Θ))..(S Θ), g₀ u) +
        A₀ * (∫ u in (S (-Θ))..(S Θ), g₁ u) +
        ∫ θ in (-Θ)..Θ, r₂ θ) -
      F_g x₀ * (ε⁻¹ * Real.pi * Real.exp (-|ρ|)) =
      F_g x₀ * ((∫ u in (S (-Θ))..(S Θ), g₀ u) - ε⁻¹ * Real.pi * Real.exp (-|ρ|)) +
        A₀ * (∫ u in (S (-Θ))..(S Θ), g₁ u) +
        ∫ θ in (-Θ)..Θ, r₂ θ := by ring
  rw [hsub_eq]
  calc |F_g x₀ * ((∫ u in (S (-Θ))..(S Θ), g₀ u) - ε⁻¹ * Real.pi * Real.exp (-|ρ|)) +
          A₀ * (∫ u in (S (-Θ))..(S Θ), g₁ u) +
          ∫ θ in (-Θ)..Θ, r₂ θ|
      ≤ |F_g x₀| * |(∫ u in (S (-Θ))..(S Θ), g₀ u) - ε⁻¹ * Real.pi * Real.exp (-|ρ|)| +
          |A₀| * |∫ u in (S (-Θ))..(S Θ), g₁ u| +
          |∫ θ in (-Θ)..Θ, r₂ θ| := by
        calc _ ≤ |F_g x₀ * ((∫ u in (S (-Θ))..(S Θ), g₀ u) - ε⁻¹ * Real.pi * Real.exp (-|ρ|)) +
                  A₀ * (∫ u in (S (-Θ))..(S Θ), g₁ u)| + |∫ θ in (-Θ)..Θ, r₂ θ| := abs_add_le _ _
          _ ≤ (|F_g x₀ * ((∫ u in (S (-Θ))..(S Θ), g₀ u) - ε⁻¹ * Real.pi * Real.exp (-|ρ|))| +
                |A₀ * (∫ u in (S (-Θ))..(S Θ), g₁ u)|) + |∫ θ in (-Θ)..Θ, r₂ θ| :=
              add_le_add_left
                (abs_add_le
                  (F_g x₀ * ((∫ u in (S (-Θ))..(S Θ), g₀ u) - ε⁻¹ * Real.pi * Real.exp (-|ρ|)))
                  (A₀ * ∫ u in (S (-Θ))..(S Θ), g₁ u))
                |∫ θ in (-Θ)..Θ, r₂ θ|
          _ = _ := by rw [abs_mul, abs_mul]
    _ ≤ M_F * (4 / Θ) + (M_Φ + M_F * M_S2) * Real.log 4 + 16 * M_G2 * Θ := by
        refine add_le_add (add_le_add ?_ ?_) hb₂
        · exact mul_le_mul hF0_abs hb₀ (abs_nonneg _) (by positivity)
        · exact mul_le_mul hA₀_abs hb₁ (abs_nonneg _) (by positivity)
    _ ≤ C_tot := by dsimp only [C_tot]; linarith only

/-- **Fiberwise asymptotic expansion (`Section 3.2`, `\eqref{Yint_def}`–`\eqref{Yint_diff}`)**:
for `0 < \Theta < \Theta_0` sufficiently small, uniformly for `x_0 \in D` with `\Omega(x_0) = 0`
and `N_0 = \nabla\Omega(x_0) \neq 0`, and for all `\nu > 0` and `\rho \in \mathbb{R}`,
`\left| Y_\nu(x_0) - \nu^{-1} \pi e^{-|\rho|} \frac{F_g(x_0)}{\|N_0\|} \right|
 \leq C \|N_0\|^{-3}`. -/
theorem fiberOscillatoryIntegral_sub_asymptotic_le
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    {Ω F_g : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) (hFg : ContDiff ℝ 2 F_g) :
    ∃ Θ₀ ∈ Ioo (0 : ℝ) 1, ∀ Θ ∈ Ioo 0 Θ₀, ∃ C > 0,
      ∀ x₀ ∈ D, Ω x₀ = 0 → normalVec Ω x₀ ≠ 0 →
        ∀ {ν ρ : ℝ}, 0 < ν →
          |fiberOscillatoryIntegral Ω F_g x₀ Θ ρ ν -
            ν⁻¹ * Real.pi * Real.exp (-|ρ|) * (F_g x₀ / ‖normalVec Ω x₀‖)| ≤
            C * ‖normalVec Ω x₀‖ ^ (-3 : ℝ) := by
  obtain ⟨Θ₀, hΘ₀_mem, hall⟩ := fiberOscillatoryIntegral_sub_asymptotic_le_of_ray_bounds hD hΩ
  obtain ⟨M_F, hM_F1, hF_bounds⟩ := exists_ray_F_g_deriv_bounds hD hΩ hFg
  refine ⟨Θ₀, hΘ₀_mem, fun Θ hΘ ↦ ?_⟩
  obtain ⟨C, hC_pos, hC⟩ := hall Θ hΘ hM_F1
  exact ⟨C, hC_pos, fun x₀ hx₀ hΩx₀ hN_ne {ν ρ} hν ↦ hC hFg hF_bounds x₀ hx₀ hΩx₀ hN_ne hν⟩

end FiberAsymptotics

end Papers.arxiv_2509_21604
