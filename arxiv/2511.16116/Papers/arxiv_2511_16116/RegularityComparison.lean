module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan-Dat Khuu, Trung-Hieu Huynh, Hoang-Hung
   Vo, "Liouville--Type Results for Infinity Elliptic Equations Involving Gradient and
   Hardy--Hénon Nonlinearities", arXiv:2511.16116, https://arxiv.org/abs/2511.16116. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2511_16116.Defs
public import Papers.arxiv_2511_16116.RadialParameters

import PaperLib.Analysis.Viscosity.ConeComparison
import PaperLib.Analysis.Viscosity.CrandallIshii
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Local Lipschitz Regularity, Weak Maximum Principle, and Comparison Principle

Interior regularity and comparison theory of Section 3 (`\label{sec: 3}`) of Khuu–Huynh–Vo
(`arXiv:2511.16116v1`) on finite-dimensional real inner product spaces under standard Lean axioms:

1. **Local Lipschitz regularity (`\label{lipschitz1}`)**: bounded USC subsolutions (and LSC
   supersolutions) of $\Delta_\infty^\beta v \ge -c_1 \|\nabla v\|^m - c_2 f(\|x\|, v)$
   ($0 \le \beta \le 2$, $0 \le m \le 3 - \beta$) reduce via Young's inequality and convexification
   to sub-quadratic cone comparison, giving explicit interior Lipschitz and continuity estimates.
2. **Weak maximum principle and truncation**: boundary maximum/minimum principles for
   $\Delta_\infty^\beta u \ge 0$ ($\le 0$) and stability under $\max(u, K)$ / $\min(v, K)$.
3. **Comparison principles (`\label{Comp.Prin}`)**: quartic doubling semijet reduction to
   `TauCeti.PDE.crandall_ishii_loewner`, general comparison on bounded open sets, strict-forcing
   comparison for admissible and model Hamiltonians under `IsProperModelCoeff`, and ordered-forcing
   comparison for strictly increasing $r \mapsto F_0(x, r)$ on $[0, \infty)$.

## Main declarations

* `lipschitzOnWith_closedBall_of_fracInftySubsolOn`,
  `lipschitzOnWith_closedBall_of_fracInftySupersolOn`, `locallyLipschitzOn_of_fracInftySubsolOn`,
  `locallyLipschitzOn_of_fracInftySupersolOn`, `continuousOn_of_fracInftySubsolOn`,
  `continuousOn_of_fracInftySupersolOn`
* `le_sup_frontier_of_fracInftySubsolOn_zero`, `inf_frontier_le_of_fracInftySupersolOn_zero`,
  `isFracInftySubsolOn_max_const`, `isFracInftySupersolOn_min_const`
* `IsProperModelCoeff`, `nonneg_mul_modelHamiltonian`, `continuous_mul_modelHamiltonian`,
  `monotone_mul_modelHamiltonian`, `abs_mul_modelHamiltonian_le`
* `comparison_fracInfty_general`, `comparison_of_strict_forcing_admissible`,
  `comparison_of_strict_forcing`, `comparison_of_strictMonoOn_nonneg`,
  `witness_comparison_euclideanPlane`

## Source correspondence

* `\label{sec: 3}`, `\label{lipschitz1}` (Lemma 3):
  `lipschitzOnWith_closedBall_of_fracInftySubsolOn`,
  `lipschitzOnWith_closedBall_of_fracInftySupersolOn`, `locallyLipschitzOn_of_fracInftySubsolOn`,
  `locallyLipschitzOn_of_fracInftySupersolOn`, `continuousOn_of_fracInftySubsolOn`,
  `continuousOn_of_fracInftySupersolOn`.
* `\label{Comp.Prin}` (Theorem 4), `\label{proof_2}`, `\label{proof_3}`, `\label{Cond_M}`:
  `IsProperModelCoeff`, `comparison_fracInfty_general`, `comparison_of_strict_forcing_admissible`,
  `comparison_of_strict_forcing`, `comparison_of_strictMonoOn_nonneg`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Metric Set Topology
open scoped Gradient NNReal

namespace Papers.arxiv_2511_16116

section YoungAndCalculusHelpers

private lemma young_rpow_ineq {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p)
    (hpq : p⁻¹ + q⁻¹ = 1) : a * b ≤ a ^ p / p + b ^ q / q :=
  Real.young_inequality_of_nonneg ha hb
    ⟨by simpa using hpq, zero_lt_one.trans hp, inv_pos.mp (by linarith [inv_lt_one_of_one_lt₀ hp])⟩

private lemma cubic_bound_of_rpow_le {s : ℝ} (hs0 : 0 ≤ s) (hs3 : s ≤ 3) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x : ℝ, 0 ≤ x → ∀ a : ℝ, 0 ≤ a → a ≤ A →
      a * x ^ s ≤ (A + 1) * x ^ 3 + C₂ := by
  refine ⟨A + 1, by positivity, fun x hx _ _ haA ↦ ?_⟩
  rcases le_total x 1 with hx1 | hx1
  · nlinarith [mul_le_mul haA (Real.rpow_le_one hx hx1 hs0) (Real.rpow_nonneg hx s) hA,
      pow_nonneg hx 3]
  · have hxs : x ^ s ≤ x ^ 3 := by
      simpa [Real.rpow_natCast x 3] using Real.rpow_le_rpow_of_exponent_le hx1 hs3
    nlinarith [mul_le_mul haA hxs (Real.rpow_nonneg hx s) hA, pow_nonneg hx 3]

private lemma upperSemicontinuousOn_quad_of_nonneg {X : Type*} [TopologicalSpace X] {S : Set X}
    {g : X → ℝ} {a : ℝ} (hg_usc : UpperSemicontinuousOn g S) (hg0 : ∀ z ∈ S, 0 ≤ g z)
    (ha : 0 ≤ a) : UpperSemicontinuousOn (fun z ↦ g z + a * g z ^ 2) S := by
  set q : ℝ → ℝ := fun t ↦ max t 0 + a * (max t 0) ^ 2
  have hq_cont : Continuous q := (continuous_id.max continuous_const).add
    (continuous_const.mul ((continuous_id.max continuous_const).pow 2))
  have hq_mono : Monotone q := fun s t hst ↦ add_le_add (max_le_max_right 0 hst)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right s 0) (max_le_max_right 0 hst) 2) ha)
  have heq : ∀ z ∈ S, (q ∘ g) z = g z + a * g z ^ 2 := fun z hz ↦ by
    simp [q, max_eq_left (hg0 z hz)]
  intro x hx y hy
  have hy' : (q ∘ g) x < y := by rw [heq x hx]; exact hy
  filter_upwards [hq_cont.comp_upperSemicontinuousOn hg_usc hq_mono x hx y hy',
    self_mem_nhdsWithin] with z (hz : (q ∘ g) z < y) hzs
  rwa [heq z hzs] at hz

private lemma touchesFromAboveOn_jet_of_subsol {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E} {β : ℝ} {F : E → ℝ → E → ℝ} {u : E → ℝ}
    (hu : IsFracInftySubsolOn Ω β F u) {x₀ : E} (hx₀ : x₀ ∈ Ω) {φ : E → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x₀) (ht : TauCeti.PDE.TouchesFromAboveOn Ω u φ x₀) :
    F x₀ (u x₀) (∇ φ x₀) ≤ fracInftyUpperJet β (∇ φ x₀) (TauCeti.hessianOperator φ x₀) := by
  have hns : UpperSemicontinuousOn u Ω ∧ ∀ y₀ ∈ Ω, ∀ ψ : E → ℝ, ContDiffAt ℝ 2 ψ y₀ →
      TauCeti.PDE.TouchesFromAboveOn Ω u ψ y₀ →
      F y₀ (u y₀) (∇ ψ y₀) ≤ fracInftyUpperJet β (∇ ψ y₀) (TauCeti.hessianOperator ψ y₀) :=
    ((isFracInftySubsolOn_tfae Ω β F u).out 1 2).mp hu
  exact hns.2 x₀ hx₀ φ hφ ht

end YoungAndCalculusHelpers

/-! ### Section 1: Local Lipschitz Regularity (Lemma 3, `\label{lipschitz1}`) -/

section LocalLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise change of variables `h(y) = g(y) + (Λ / 2) * g(y)^2` with `g(y) = v(y) + M₀`. -/
private lemma gradient_hessian_quad_inv_comp {v₀ Λ M₀ : ℝ} (hΛ : 0 < Λ)
    (hv_ge : 0 ≤ v₀ + M₀) (hΛ_small : Λ * (v₀ + M₀) < 1) {ψ : E → ℝ} {x₀ : E}
    (hψ : ContDiffAt ℝ 2 ψ x₀) (hc_eq : ψ x₀ = (v₀ + M₀) + (Λ / 2) * (v₀ + M₀) ^ 2) :
    let w : ℝ := 1 + Λ * (v₀ + M₀)
    1 ≤ w ∧ w < 2 ∧
      let φ : E → ℝ := fun y ↦ (Real.sqrt (max (1 + 2 * Λ * ψ y) 0) - 1) / Λ - M₀
      ContDiffAt ℝ 2 φ x₀ ∧ φ x₀ = v₀ ∧ ∇ ψ x₀ = w • ∇ φ x₀ ∧
      TauCeti.PDE.infinityLaplacian ψ x₀ =
        w ^ 3 * TauCeti.PDE.infinityLaplacian φ x₀ + Λ * w ^ 2 * ‖∇ φ x₀‖ ^ 4 := by
  intro w
  have hw1 : 1 ≤ w := by dsimp [w]; nlinarith
  have hw2 : w < 2 := by dsimp [w]; linarith
  have hw_pos : 0 < w := zero_lt_one.trans_le hw1
  set f : ℝ → ℝ := fun s ↦ (Real.sqrt (1 + 2 * Λ * s) - 1) / Λ - M₀
  set s₀ : ℝ := (v₀ + M₀) + (Λ / 2) * (v₀ + M₀) ^ 2
  have hdisc : 1 + 2 * Λ * s₀ = w ^ 2 := by dsimp [s₀, w]; ring
  have hdisc_pos : 0 < 1 + 2 * Λ * s₀ := by rw [hdisc]; exact sq_pos_of_pos hw_pos
  set φ : E → ℝ := fun y ↦ (Real.sqrt (max (1 + 2 * Λ * ψ y) 0) - 1) / Λ - M₀
  have hcont_ψ : ContinuousAt (fun y ↦ 1 + 2 * Λ * ψ y) x₀ :=
    continuousAt_const.add (continuousAt_const.mul hψ.continuousAt)
  have hφ_ev : φ =ᶠ[𝓝 x₀] fun y ↦ f (ψ y) := by
    filter_upwards [hcont_ψ.eventually (Ioi_mem_nhds (by simpa [hc_eq] using hdisc_pos))] with y
      (hy : 0 < 1 + 2 * Λ * ψ y)
    simp only [φ, f, max_eq_left hy.le]
  have hsqrt_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.sqrt (1 + 2 * Λ * t)) s₀ := by
    have hrpow : ContDiffAt ℝ 2 (fun t : ℝ ↦ (1 + 2 * Λ * t) ^ (1 / 2 : ℝ)) s₀ :=
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).rpow_const_of_ne hdisc_pos.ne'
    refine hrpow.congr_of_eventuallyEq ?_
    filter_upwards [(by fun_prop : ContinuousAt (fun t : ℝ ↦ 1 + 2 * Λ * t) s₀).eventually
      (Ioi_mem_nhds hdisc_pos)] with t _ using Real.sqrt_eq_rpow _
  have hφ_cd : ContDiffAt ℝ 2 φ x₀ :=
    ((hc_eq ▸ (((hsqrt_cd.sub contDiffAt_const).div_const Λ).sub contDiffAt_const) :
      ContDiffAt ℝ 2 f (ψ x₀)).fun_comp x₀ hψ).congr_of_eventuallyEq hφ_ev
  have hf_d1 : HasDerivAt f w⁻¹ (ψ x₀) := by
    rw [hc_eq]
    have hinner : HasDerivAt (fun u : ℝ ↦ 1 + 2 * Λ * u) (2 * Λ) s₀ :=
      ((hasDerivAt_id s₀).const_mul (2 * Λ)).const_add (1 : ℝ) |>.congr_deriv (by ring)
    exact ((((Real.hasDerivAt_sqrt hdisc_pos.ne').comp s₀ hinner).sub_const 1).div_const
      Λ).sub_const M₀ |>.congr_deriv (by rw [hdisc, Real.sqrt_sq hw_pos.le]; field_simp [hΛ.ne'])
  have hgrad_ψ : ∇ ψ x₀ = w • ∇ φ x₀ := by
    have hφ_fd : HasFDerivAt φ (w⁻¹ • fderiv ℝ ψ x₀) x₀ :=
      (hf_d1.comp_hasFDerivAt x₀
        (hψ.differentiableAt (by norm_num)).hasFDerivAt).congr_of_eventuallyEq hφ_ev
    rw [show ∇ φ x₀ = w⁻¹ • ∇ ψ x₀ by simp only [gradient, hφ_fd.fderiv, map_smul],
      smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
  have hφ_at_x₀ : φ x₀ = v₀ := by
    dsimp only [φ]; rw [hc_eq, hdisc, max_eq_left (sq_nonneg w), Real.sqrt_sq hw_pos.le]
    dsimp [w]; field_simp [hΛ.ne']; ring
  set g : ℝ → ℝ := fun r ↦ (r + M₀) + (Λ / 2) * (r + M₀) ^ 2
  have hg_d1 : ∀ r : ℝ, HasDerivAt g (1 + Λ * (r + M₀)) r := fun r ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t + M₀) 1 r := by simpa using (hasDerivAt_id r).add_const M₀
    have h2 : HasDerivAt (fun t : ℝ ↦ (t + M₀) ^ 2) (2 * (r + M₀)) r := by
      simpa [Function.comp_def] using ((hasDerivAt_pow 2 (r + M₀)).comp r h1).congr_deriv (by ring)
    convert h1.add (h2.const_mul (Λ / 2)) using 1; ring
  have hψ_comp : ψ =ᶠ[𝓝 x₀] fun y ↦ g (φ y) := by
    filter_upwards [hcont_ψ.eventually (Ioi_mem_nhds (by simpa [hc_eq] using hdisc_pos))] with y hy0
    dsimp [g, φ]; rw [max_eq_left hy0.le]; set s := Real.sqrt (1 + 2 * Λ * ψ y)
    calc ψ y = (s ^ 2 - 1) / (2 * Λ) := by rw [Real.sq_sqrt hy0.le]; field_simp [hΛ.ne']; ring
      _ = ((s - 1) / Λ - M₀ + M₀) + Λ / 2 * ((s - 1) / Λ - M₀ + M₀) ^ 2 := by
        field_simp [hΛ.ne']; ring
  have hgrad_comp : ∇ ψ =ᶠ[𝓝 x₀] fun y ↦ (1 + Λ * (φ y + M₀)) • ∇ φ y := by
    filter_upwards [hφ_cd.eventually (by simp), eventually_eventually_nhds.mpr hψ_comp] with y
      hyφ hyψ
    have hfd := ((hg_d1 (φ y)).comp_hasFDerivAt y
      (hyφ.differentiableAt (by norm_num)).hasFDerivAt).congr_of_eventuallyEq hyψ
    simp only [gradient, hfd.fderiv, map_smul]
  have hfd_prod : HasFDerivAt (fun y ↦ (1 + Λ * (φ y + M₀)) • ∇ φ y)
      ((Λ • fderiv ℝ φ x₀).smulRight (∇ φ x₀) + w • fderiv ℝ (∇ φ) x₀) x₀ := by
    have hsc : HasFDerivAt (fun y ↦ 1 + Λ * (φ y + M₀)) (Λ • fderiv ℝ φ x₀) x₀ := by
      simpa using HasFDerivAt.const_add (1 : ℝ)
        (((hφ_cd.differentiableAt (by norm_num)).hasFDerivAt.add_const M₀).const_smul Λ)
    have hcd1 : ContDiffAt ℝ 1 (∇ φ) x₀ := (toDual ℝ E).symm.contDiff.contDiffAt.comp x₀
      (hφ_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
    convert (hsc.smul (hcd1.differentiableAt one_ne_zero).hasFDerivAt).congr_fderiv
      (by rw [add_comm, hφ_at_x₀]) using 1
  have hhess_ψ : TauCeti.hessianOperator ψ x₀ =
      (Λ • fderiv ℝ φ x₀).smulRight (∇ φ x₀) + w • TauCeti.hessianOperator φ x₀ := by
    rw [← TauCeti.fderiv_gradient, hgrad_comp.fderiv_eq, hfd_prod.fderiv, ← TauCeti.fderiv_gradient]
  refine ⟨hw1, hw2, hφ_cd, hφ_at_x₀, hgrad_ψ, ?_⟩
  rw [TauCeti.PDE.infinityLaplacian_def, TauCeti.PDE.infinityLaplacian_def, hhess_ψ, hgrad_ψ]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, map_smul, inner_add_left,
    real_inner_smul_left, real_inner_smul_right]
  rw [show fderiv ℝ φ x₀ (∇ φ x₀) = ‖∇ φ x₀‖ ^ 2 by
      rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq],
    real_inner_self_eq_norm_sq]; ring

/-- Reduction of a fractional $\infty$-Laplacian subsolution inequality to a cubic inequality. -/
private lemma infLaplacian_cubic_subsol_of_fracInfty {Ω : Set E}
    {β c₁ c₂ m F₀ : ℝ} {f : ℝ → ℝ → ℝ} {v : E → ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hm0 : 0 ≤ m) (hm_le : m ≤ 3 - β) (hF₀ : 0 ≤ F₀)
    (hf_bdd : ∀ x ∈ Ω, f ‖x‖ (v x) ≤ F₀)
    (hv_sub : IsFracInftySubsolOn Ω β (fun x r p ↦ -(c₁ * ‖p‖ ^ m + c₂ * f ‖x‖ r)) v) :
    ∃ c₁' c₂' : ℝ, 0 ≤ c₁' ∧ 0 ≤ c₂' ∧
      ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
        TauCeti.PDE.TouchesFromAboveOn Ω v φ x₀ →
        -(c₁' * ‖∇ φ x₀‖ ^ 3 + c₂') ≤ TauCeti.PDE.infinityLaplacian φ x₀ := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := cubic_bound_of_rpow_le (add_nonneg hβ0 hm0) (by linarith) hc₁
  obtain ⟨C₂, hC₂0, hC₂⟩ := cubic_bound_of_rpow_le hβ0 (by linarith) (mul_nonneg hc₂ hF₀)
  refine ⟨(c₁ + 1) + (c₂ * F₀ + 1), C₁ + C₂, by positivity, by positivity,
    fun x₀ hx₀ φ hφ ht ↦ ?_⟩
  have hjet := touchesFromAboveOn_jet_of_subsol hv_sub hx₀ hφ ht
  by_cases hp0 : ∇ φ x₀ = 0
  · rw [TauCeti.PDE.infinityLaplacian_def, hp0, inner_zero_right, norm_zero, zero_pow three_ne_zero,
      mul_zero, zero_add]; linarith
  · rw [fracInftyUpperJet_eq_fracInftyJet_of_ne_zero β hp0, fracInftyJet_def,
      ← TauCeti.PDE.infinityLaplacian_def] at hjet
    have hp_pos : 0 < ‖∇ φ x₀‖ := norm_pos_iff.mpr hp0
    have hpow_pos : 0 < ‖∇ φ x₀‖ ^ β := Real.rpow_pos_of_pos hp_pos β
    have hmul := mul_le_mul_of_nonneg_left hjet hpow_pos.le
    rw [← mul_assoc, Real.rpow_neg hp_pos.le, mul_inv_cancel₀ hpow_pos.ne', one_mul] at hmul
    have hrhs : -(c₁ * ‖∇ φ x₀‖ ^ (β + m) + c₂ * F₀ * ‖∇ φ x₀‖ ^ β) ≤
        ‖∇ φ x₀‖ ^ β * -(c₁ * ‖∇ φ x₀‖ ^ m + c₂ * f ‖x₀‖ (v x₀)) := by
      rw [mul_neg, mul_add, ← mul_assoc, mul_comm (‖∇ φ x₀‖ ^ β) c₁, mul_assoc c₁,
        ← Real.rpow_add hp_pos, neg_le_neg_iff]
      linarith [mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hf_bdd x₀ hx₀) hc₂) hpow_pos.le,
        show ‖∇ φ x₀‖ ^ β * (c₂ * f ‖x₀‖ (v x₀)) = c₂ * f ‖x₀‖ (v x₀) * ‖∇ φ x₀‖ ^ β by ring]
    linarith [hC₁ ‖∇ φ x₀‖ hp_pos.le c₁ hc₁ le_rfl,
      hC₂ ‖∇ φ x₀‖ hp_pos.le (c₂ * F₀) (mul_nonneg hc₂ hF₀) le_rfl]

private lemma infSuperharmonic_neg_quad_convexify {Ω : Set E}
    {β c₁ c₂ m F₀ M₀ : ℝ} {f : ℝ → ℝ → ℝ} {v : E → ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hm0 : 0 ≤ m) (hm_le : m ≤ 3 - β) (hF₀ : 0 ≤ F₀)
    (hM₀ : 0 < M₀) (hv_bdd : ∀ x ∈ Ω, |v x| ≤ M₀) (hf_bdd : ∀ x ∈ Ω, f ‖x‖ (v x) ≤ F₀)
    (hv_sub : IsFracInftySubsolOn Ω β (fun x r p ↦ -(c₁ * ‖p‖ ^ m + c₂ * f ‖x‖ r)) v) :
    let Λ : ℝ := 1 / (4 * M₀)
    let h : E → ℝ := fun x ↦ (v x + M₀) + (Λ / 2) * (v x + M₀) ^ 2
    ∃ Γ : ℝ, 0 ≤ Γ ∧ ∀ x₀ ∈ Ω, ∀ ψ : E → ℝ, ContDiffAt ℝ 2 ψ x₀ →
      TauCeti.PDE.TouchesFromAboveOn Ω h ψ x₀ → -Γ ≤ TauCeti.PDE.infinityLaplacian ψ x₀ := by
  intro Λ h
  obtain ⟨c₁', c₂', hc₁', hc₂', hcub⟩ :=
    infLaplacian_cubic_subsol_of_fracInfty hβ0 hβ2 hc₁ hc₂ hm0 hm_le hF₀ hf_bdd hv_sub
  have hΛ : 0 < Λ := by dsimp [Λ]; positivity
  set Γ : ℝ := (16 / Λ ^ 3) * c₁' ^ 4 + 8 * c₂'
  refine ⟨Γ, by positivity, fun x₀ hx₀ ψ hψ ht ↦ ?_⟩
  rw [TauCeti.PDE.touchesFromAboveOn_iff] at ht
  have hv_abs := abs_le.mp (hv_bdd x₀ hx₀)
  have hΛ_small : Λ * (v x₀ + M₀) < 1 := by
    have h3 : Λ * (2 * M₀) = 1 / 2 := by dsimp [Λ]; field_simp [hM₀.ne']; ring
    nlinarith [mul_le_mul_of_nonneg_left (show v x₀ + M₀ ≤ 2 * M₀ by linarith) hΛ.le]
  obtain ⟨hw1, hw2, hφ_cd, hφ_at, _, hlap⟩ :=
    gradient_hessian_quad_inv_comp hΛ (by linarith) hΛ_small hψ ht.2.1.symm
  set w : ℝ := 1 + Λ * (v x₀ + M₀); have hw_pos : 0 < w := zero_lt_one.trans_le hw1
  set φ : E → ℝ := fun y ↦ (Real.sqrt (max (1 + 2 * Λ * ψ y) 0) - 1) / Λ - M₀
  have htouch_v : TauCeti.PDE.TouchesFromAboveOn Ω v φ x₀ := by
    refine TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hx₀, hφ_at.symm, ?_⟩
    filter_upwards [ht.2.2, self_mem_nhdsWithin] with y (hy : h y ≤ ψ y) hyΩ
    have hy_ge : 0 ≤ v y + M₀ := by linarith [(abs_le.mp (hv_bdd y hyΩ)).1]
    have h12 : 0 ≤ 1 + 2 * Λ * ψ y := by
      have hψ_ge : 0 ≤ ψ y := (add_nonneg hy_ge (mul_nonneg (by positivity) (sq_nonneg _))).trans hy
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * Λ) hψ_ge]
    have hsq_le : 1 + Λ * (v y + M₀) ≤ Real.sqrt (1 + 2 * Λ * ψ y) := by
      have := Real.sqrt_le_sqrt (show (1 + Λ * (v y + M₀)) ^ 2 ≤ 1 + 2 * Λ * ψ y by
        rw [show (1 + Λ * (v y + M₀)) ^ 2 = 1 + 2 * Λ * h y by dsimp [h]; ring]; nlinarith)
      rwa [Real.sqrt_sq (by positivity : 0 ≤ 1 + Λ * (v y + M₀))] at this
    dsimp [φ]; rw [max_eq_left h12]
    linarith [(le_div_iff₀ hΛ).mpr (by linarith : (v y + M₀) * Λ ≤ Real.sqrt (1 + 2 * Λ * ψ y) - 1)]
  have hcub_φ := hcub x₀ hx₀ φ hφ_cd htouch_v
  have hgrad_le_y : c₁' * ‖∇ φ x₀‖ ^ 3 ≤
      (1 / 4 : ℝ) * c₁' ^ 4 * (w / Λ) ^ 3 + (3 / 4 : ℝ) * (Λ / w) * ‖∇ φ x₀‖ ^ 4 := by
    set A : ℝ := (Λ / w) ^ (3 / 4 : ℝ)
    have hA_pos : 0 < A := Real.rpow_pos_of_pos (div_pos hΛ hw_pos) _
    have h1 := young_rpow_ineq (a := A * ‖∇ φ x₀‖ ^ 3) (b := c₁' / A)
      (mul_nonneg hA_pos.le (pow_nonneg (norm_nonneg _) 3)) (div_nonneg hc₁' hA_pos.le)
      (by norm_num : (1 : ℝ) < 4 / 3) (by norm_num : (4 / 3 : ℝ)⁻¹ + (4 : ℝ)⁻¹ = 1)
    have hlhs : (A * ‖∇ φ x₀‖ ^ 3) * (c₁' / A) = c₁' * ‖∇ φ x₀‖ ^ 3 := by field_simp [hA_pos.ne']
    have ha4 : (A * ‖∇ φ x₀‖ ^ 3) ^ (4 / 3 : ℝ) = (Λ / w) * ‖∇ φ x₀‖ ^ 4 := by
      rw [Real.mul_rpow hA_pos.le (pow_nonneg (norm_nonneg _) 3),
        show A ^ (4 / 3 : ℝ) = Λ / w by
          dsimp [A]; rw [← Real.rpow_mul (div_pos hΛ hw_pos).le]; norm_num,
        ← Real.rpow_natCast ‖∇ φ x₀‖ 3, ← Real.rpow_mul (norm_nonneg _),
        show ((3 : ℕ) : ℝ) * (4 / 3 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hb4 : (c₁' / A) ^ (4 : ℝ) = c₁' ^ 4 * (w / Λ) ^ 3 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow,
        show A ^ 4 = (Λ / w) ^ 3 by
          dsimp [A]; rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (div_pos hΛ hw_pos).le,
            show (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
      field_simp [hΛ.ne', hw_pos.ne']
    rw [hlhs, ha4, hb4] at h1; linarith
  have hw3 : w ^ 3 ≤ 8 := by nlinarith
  have hw6 : w ^ 6 ≤ 64 := by nlinarith [pow_nonneg hw_pos.le 3, show w ^ 6 = w ^ 3 * w ^ 3 by ring]
  have h1 := mul_le_mul_of_nonneg_left hcub_φ (pow_nonneg hw_pos.le 3)
  have h6 := mul_le_mul_of_nonneg_left hgrad_le_y (pow_nonneg hw_pos.le 3)
  have h3 : w ^ 3 * ((3 / 4 : ℝ) * (Λ / w) * ‖∇ φ x₀‖ ^ 4) =
      (3 / 4 : ℝ) * (Λ * w ^ 2 * ‖∇ φ x₀‖ ^ 4) := by field_simp [hw_pos.ne']
  have h4 : w ^ 3 * ((1 / 4 : ℝ) * c₁' ^ 4 * (w / Λ) ^ 3) =
      (1 / 4 : ℝ) * c₁' ^ 4 * (w ^ 6 / Λ ^ 3) := by field_simp [hΛ.ne']
  have h16 : (1 / 4 : ℝ) * c₁' ^ 4 * (w ^ 6 / Λ ^ 3) + w ^ 3 * c₂' ≤ Γ := by
    have hw6_div : w ^ 6 / Λ ^ 3 ≤ 64 / Λ ^ 3 := div_le_div_of_nonneg_right hw6 (pow_nonneg hΛ.le 3)
    have := mul_le_mul_of_nonneg_left hw6_div (show 0 ≤ (1 / 4 : ℝ) * c₁' ^ 4 by positivity)
    dsimp [Γ]; linarith [mul_le_mul_of_nonneg_right hw3 hc₂',
      show (1 / 4 : ℝ) * c₁' ^ 4 * (64 / Λ ^ 3) = (16 / Λ ^ 3) * c₁' ^ 4 by ring]
  change TauCeti.PDE.infinityLaplacian ψ x₀ =
    w ^ 3 * TauCeti.PDE.infinityLaplacian φ x₀ + Λ * w ^ 2 * ‖∇ φ x₀‖ ^ 4 at hlap
  linarith [show 0 ≤ (1 / 4 : ℝ) * (Λ * w ^ 2 * ‖∇ φ x₀‖ ^ 4) by positivity]

private lemma sub_le_linear_mul_norm_of_infLaplacian_ge_neg {c x₀ y : E} {r Γ M : ℝ} {u : E → ℝ}
    (hΓ : 0 ≤ Γ) (hM : 0 ≤ M) (hu_usc : UpperSemicontinuousOn u (ball c r))
    (hu_bdd : ∀ z ∈ ball c r, 0 ≤ u z ∧ u z ≤ M)
    (hu_sub : ∀ z₀ ∈ ball c r, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ z₀ →
      TauCeti.PDE.TouchesFromAboveOn (ball c r) u φ z₀ →
      -Γ ≤ TauCeti.PDE.infinityLaplacian φ z₀)
    (hx₀ : x₀ ∈ ball c r) {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < r - ‖x₀ - c‖)
    (hy : y ∈ closedBall x₀ ρ) :
    u y - u x₀ ≤ (M / ρ + 2 * ρ + Real.sqrt (Γ / 2 + 1) + 1) * ‖y - x₀‖ := by
  have hK_sub : closedBall x₀ ρ ⊆ ball c r := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm]
    linarith [show ‖z - x₀‖ ≤ ρ by simpa only [mem_closedBall, dist_eq_norm] using hz,
      norm_sub_le_norm_sub_add_norm_sub z x₀ c]
  set v : E → ℝ := fun z ↦ M - u z
  have hv_lsc : LowerSemicontinuousOn v (ball c r) := by
    have h1 : LowerSemicontinuousOn (fun z ↦ M + -u z) (ball c r) :=
      (continuousOn_const (c := M)).lowerSemicontinuousOn.add hu_usc.neg
    simpa only [v, sub_eq_add_neg] using h1
  set a : ℝ := M / ρ + 2 * ρ + Real.sqrt (Γ / 2 + 1) + 1
  set ψ : E → ℝ := fun z ↦ v x₀ - a * ‖z - x₀‖ + ‖z - x₀‖ ^ 2
  have hvψ_lsc : LowerSemicontinuousOn (fun z ↦ v z - ψ z) (closedBall x₀ ρ) := by
    have hψ_cont : Continuous (fun z ↦ -ψ z) := by fun_prop
    have h1 : LowerSemicontinuousOn (fun z ↦ v z + -ψ z) (closedBall x₀ ρ) :=
      (hv_lsc.mono hK_sub).add hψ_cont.continuousOn.lowerSemicontinuousOn
    simpa only [sub_eq_add_neg] using h1
  obtain ⟨y₀, hy₀_K, hy₀_min⟩ := hvψ_lsc.exists_isMinOn
    ⟨x₀, mem_closedBall_self hρ_pos.le⟩ (isCompact_closedBall x₀ ρ)
  have hcone_le : ∀ z ∈ closedBall x₀ ρ, ψ z ≤ v z := fun z hz ↦ by
    by_contra hlt; push Not at hlt
    set m : ℝ := v y₀ - ψ y₀
    have hm_neg : m < 0 := lt_of_le_of_lt (hy₀_min hz) (sub_neg.mpr hlt)
    have hy₀_ne : y₀ ≠ x₀ := by
      rintro rfl; simp only [m, ψ, sub_self, norm_zero, mul_zero, sq, sub_zero, add_zero,
        lt_self_iff_false] at hm_neg
    have hy₀_norm_lt : ‖y₀ - x₀‖ < ρ :=
      lt_of_le_of_ne (by simpa only [mem_closedBall, dist_eq_norm] using hy₀_K) fun heq ↦ by
        have hψ_neg : ψ y₀ < 0 := by
          dsimp only [ψ]; rw [heq]
          have ha_eq : a * ρ = M + 2 * ρ ^ 2 + Real.sqrt (Γ / 2 + 1) * ρ + ρ := by
            dsimp [a]; field_simp [hρ_pos.ne']
          nlinarith [show v x₀ ≤ M by linarith [(hu_bdd x₀ hx₀).1], sq_pos_of_pos hρ_pos,
            mul_nonneg (Real.sqrt_nonneg (Γ / 2 + 1)) hρ_pos.le]
        dsimp only [m] at hm_neg; linarith [sub_nonneg.mpr (hu_bdd y₀ (hK_sub hy₀_K)).2]
    set f : ℝ → ℝ := fun t ↦ v x₀ - a * t + t ^ 2 + m
    have hf_d1 : ∀ t : ℝ, deriv f t = -a + 2 * t := fun t ↦ by
      have hd : HasDerivAt f (0 - a * 1 + (2 : ℝ) * t ^ (2 - 1) + 0) t :=
        (((hasDerivAt_const t (v x₀)).sub ((hasDerivAt_id' t).const_mul a)).add
          (hasDerivAt_pow 2 t)).add (hasDerivAt_const t m)
      rw [hd.deriv]; ring
    have hf_d2 : iteratedDeriv 2 f ‖y₀ - x₀‖ = 2 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv f = fun t ↦ -a + 2 * t from funext hf_d1]
      have hd2 : HasDerivAt (fun t : ℝ ↦ -a + 2 * t) (0 + 2 * 1) ‖y₀ - x₀‖ :=
        (hasDerivAt_const ‖y₀ - x₀‖ (-a)).add ((hasDerivAt_id' ‖y₀ - x₀‖).const_mul 2)
      rw [hd2.deriv]; ring
    set φ0 : E → ℝ := fun w ↦ f ‖w - x₀‖
    obtain ⟨hφ_cd, -, hφ_inf⟩ := TauCeti.PDE.radial_gradient_and_infinityLaplacian hy₀_ne
      ((by fun_prop : ContDiff ℝ ⊤ f).contDiffAt.of_le (by simp))
    set φ : E → ℝ := fun w ↦ M - φ0 w
    have hge := hu_sub y₀ (hK_sub hy₀_K) φ (contDiffAt_const.sub hφ_cd) <|
      TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hK_sub hy₀_K, by dsimp [φ, φ0, f, m, ψ, v]; ring, by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds
          (by rwa [mem_ball, dist_eq_norm] : y₀ ∈ ball x₀ ρ))] with w hw
        have hle : m ≤ v w - ψ w := hy₀_min (ball_subset_closedBall hw)
        dsimp only [φ, φ0, f, ψ, v] at hle ⊢; linarith⟩
    rw [show φ = fun w ↦ (-φ0) w + M by ext w; simp [φ]; ring,
      TauCeti.PDE.infinityLaplacian_add_const, TauCeti.PDE.infinityLaplacian_neg,
      hφ_inf, hf_d1, hf_d2] at hge
    have ha_ge : Real.sqrt (Γ / 2 + 1) ≤ a - 2 * ‖y₀ - x₀‖ := by
      dsimp [a]; nlinarith [div_nonneg hM hρ_pos.le]
    have hsq : Γ / 2 + 1 ≤ (-a + 2 * ‖y₀ - x₀‖) ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ Γ / 2 + 1), ← sq_abs (-a + 2 * ‖y₀ - x₀‖)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (by rw [abs_of_nonpos (by linarith [Real.sqrt_nonneg (Γ / 2 + 1)])]; linarith) 2
    linarith
  have h1 := hcone_le y hy; dsimp only [ψ, v] at h1; linarith [sq_nonneg ‖y - x₀‖]

/-- Local Lipschitz regularity on closed balls for bounded viscosity subsolutions
(`\label{lipschitz1}`). -/
theorem lipschitzOnWith_closedBall_of_fracInftySubsolOn {Ω : Set E}
    {β c₁ c₂ m F₀ M₀ : ℝ} {f : ℝ → ℝ → ℝ} {v : E → ℝ}
    (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hm0 : 0 ≤ m) (hm_le : m ≤ 3 - β) (hF₀ : 0 ≤ F₀) (hM₀ : 0 < M₀)
    (hv_bdd : ∀ x ∈ Ω, |v x| ≤ M₀) (hf_bdd : ∀ x ∈ Ω, f ‖x‖ (v x) ≤ F₀)
    (hv_sub : IsFracInftySubsolOn Ω β (fun x r p ↦ -(c₁ * ‖p‖ ^ m + c₂ * f ‖x‖ r)) v)
    {c : E} {r₀ R : ℝ} (hrR : r₀ < R) (hball : ball c R ⊆ Ω) :
    ∃ L : ℝ≥0, LipschitzOnWith L v (closedBall c r₀) := by
  set Λ : ℝ := 1 / (4 * M₀); have hΛ : 0 < Λ := by positivity
  set h : E → ℝ := fun x ↦ (v x + M₀) + (Λ / 2) * (v x + M₀) ^ 2
  obtain ⟨Γ, hΓ, hsub_h⟩ :=
    infSuperharmonic_neg_quad_convexify hβ0 hβ2 hc₁ hc₂ hm0 hm_le hF₀ hM₀ hv_bdd hf_bdd hv_sub
  set M_h : ℝ := 2 * M₀ + (Λ / 2) * (2 * M₀) ^ 2
  have hM_h : 0 ≤ M_h := by positivity
  have hh_usc : UpperSemicontinuousOn h (ball c R) :=
    upperSemicontinuousOn_quad_of_nonneg
      (((isFracInftySubsolOn_iff.mp hv_sub).1.mono hball).add
        continuousOn_const.upperSemicontinuousOn)
      (fun z hz ↦ by linarith [(abs_le.mp (hv_bdd z (hball hz))).1]) (by positivity)
  have hh_bdd : ∀ z ∈ ball c R, 0 ≤ h z ∧ h z ≤ M_h := fun z hz ↦ by
    have hz_abs := abs_le.mp (hv_bdd z (hball hz))
    exact ⟨add_nonneg (by linarith) (mul_nonneg (by positivity) (sq_nonneg _)),
      add_le_add (by linarith) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity))⟩
  set ρ : ℝ := (R - r₀) / 2; have hρ_pos : 0 < ρ := half_pos (sub_pos.mpr hrR)
  set K_h : ℝ := M_h / ρ + 2 * ρ + Real.sqrt (Γ / 2 + 1) + 1
  have hK_h : 0 ≤ K_h := by positivity
  refine ⟨Real.toNNReal K_h, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal K_h hK_h]
  have hsub_h_ball : ∀ z₀ ∈ ball c R, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ z₀ →
      TauCeti.PDE.TouchesFromAboveOn (ball c R) h φ z₀ →
      -Γ ≤ TauCeti.PDE.infinityLaplacian φ z₀ := fun z₀ hz₀ φ hφ ht ↦ by
    rw [TauCeti.PDE.touchesFromAboveOn_iff, isOpen_ball.nhdsWithin_eq hz₀] at ht
    exact hsub_h z₀ (hball hz₀) φ hφ (TauCeti.PDE.touchesFromAboveOn_iff.mpr
      ⟨hball hz₀, ht.2.1, ht.2.2.filter_mono nhdsWithin_le_nhds⟩)
  have hglobal : ∀ a ∈ closedBall c r₀, ∀ b ∈ closedBall c r₀,
      v b - v a ≤ K_h * ‖b - a‖ := fun a ha b hb ↦ by
    have ha_ball : a ∈ ball c R := by
      rw [mem_ball, dist_eq_norm]; exact (mem_closedBall_iff_norm.mp ha).trans_lt hrR
    have hb_ball : b ∈ ball c R := by
      rw [mem_ball, dist_eq_norm]; exact (mem_closedBall_iff_norm.mp hb).trans_lt hrR
    have hva := abs_le.mp (hv_bdd a (hball ha_ball))
    have hvb := abs_le.mp (hv_bdd b (hball hb_ball))
    by_cases hba : ‖b - a‖ ≤ ρ
    · have hle_h := sub_le_linear_mul_norm_of_infLaplacian_ge_neg hΓ hM_h hh_usc hh_bdd
        hsub_h_ball ha_ball hρ_pos
        (by dsimp [ρ]; linarith [mem_closedBall_iff_norm.mp ha]) (mem_closedBall_iff_norm.mpr hba)
      rcases le_total (v b) (v a) with hba_le | hab_le
      · exact (sub_nonpos.mpr hba_le).trans (mul_nonneg hK_h (norm_nonneg _))
      · have hheq : h b - h a = (v b - v a) * (1 + (Λ / 2) * ((v b + M₀) + (v a + M₀))) := by
          dsimp [h]; ring
        have hsum_nn : 0 ≤ (Λ / 2) * ((v b + M₀) + (v a + M₀)) :=
          mul_nonneg (by positivity) (by linarith)
        nlinarith [sub_nonneg.mpr hab_le]
    · push Not at hba
      have hM_le : 2 * M₀ ≤ M_h :=
        le_add_of_nonneg_right (mul_nonneg (half_pos hΛ).le (sq_nonneg _))
      have hdiv_le : 2 * M₀ / ρ ≤ M_h / ρ := div_le_div_of_nonneg_right hM_le hρ_pos.le
      have hK_ge : 2 * M₀ / ρ ≤ K_h := by dsimp only [K_h]; linarith [Real.sqrt_nonneg (Γ / 2 + 1)]
      have hmul : 2 * M₀ ≤ K_h * ‖b - a‖ :=
        (by field_simp [hρ_pos.ne'] : 2 * M₀ = (2 * M₀ / ρ) * ρ).trans_le <|
          (mul_le_mul_of_nonneg_right hK_ge hρ_pos.le).trans (mul_le_mul_of_nonneg_left hba.le hK_h)
      linarith
  have h1 := hglobal x hx y hy; rw [norm_sub_rev] at h1
  exact abs_le.mpr ⟨by linarith, by linarith [hglobal y hy x hx]⟩

/-- Dual local Lipschitz regularity on closed balls for bounded viscosity supersolutions of
$\Delta_\infty^\beta v \le c_1 \|\nabla v\|^m + c_2 f(\|x\|, v)$ (`\label{lipschitz1}`). -/
theorem lipschitzOnWith_closedBall_of_fracInftySupersolOn {Ω : Set E}
    {β c₁ c₂ m F₀ M₀ : ℝ} {f : ℝ → ℝ → ℝ} {v : E → ℝ}
    (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hm0 : 0 ≤ m) (hm_le : m ≤ 3 - β) (hF₀ : 0 ≤ F₀) (hM₀ : 0 < M₀)
    (hv_bdd : ∀ x ∈ Ω, |v x| ≤ M₀) (hf_bdd : ∀ x ∈ Ω, f ‖x‖ (v x) ≤ F₀)
    (hv_sup : IsFracInftySupersolOn Ω β (fun x r p ↦ c₁ * ‖p‖ ^ m + c₂ * f ‖x‖ r) v)
    {c : E} {r₀ R : ℝ} (hrR : r₀ < R) (hball : ball c R ⊆ Ω) :
    ∃ L : ℝ≥0, LipschitzOnWith L v (closedBall c r₀) := by
  have hsub : IsFracInftySubsolOn Ω β (fun x r p ↦ -(c₁ * ‖p‖ ^ m + c₂ * f ‖x‖ (-r))) (-v) := by
    simpa only [norm_neg] using isFracInftySupersolOn_iff_neg.mp hv_sup
  obtain ⟨L, hL⟩ := lipschitzOnWith_closedBall_of_fracInftySubsolOn hβ0 hβ2 hc₁ hc₂ hm0 hm_le
    hF₀ hM₀ (f := fun r u ↦ f r (-u))
    (fun x hx ↦ by simpa only [Pi.neg_apply, abs_neg] using hv_bdd x hx)
    (fun x hx ↦ by simpa only [Pi.neg_apply, neg_neg] using hf_bdd x hx) hsub hrR hball
  exact ⟨L, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ by
    simpa only [Pi.neg_apply, dist_neg_neg] using lipschitzOnWith_iff_dist_le_mul.mp hL x hx y hy⟩

/-- `LocallyLipschitzOn Ω v` for bounded viscosity subsolutions (`\label{lipschitz1}`). -/
theorem locallyLipschitzOn_of_fracInftySubsolOn {Ω : Set E}
    (hΩ : IsOpen Ω) {β c₁ c₂ m F₀ M₀ : ℝ} {f : ℝ → ℝ → ℝ} {v : E → ℝ}
    (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hm0 : 0 ≤ m) (hm_le : m ≤ 3 - β) (hF₀ : 0 ≤ F₀) (hM₀ : 0 < M₀)
    (hv_bdd : ∀ x ∈ Ω, |v x| ≤ M₀) (hf_bdd : ∀ x ∈ Ω, f ‖x‖ (v x) ≤ F₀)
    (hv_sub : IsFracInftySubsolOn Ω β (fun x r p ↦ -(c₁ * ‖p‖ ^ m + c₂ * f ‖x‖ r)) v) :
    LocallyLipschitzOn Ω v := fun x hx ↦ by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
  obtain ⟨L, hL⟩ := lipschitzOnWith_closedBall_of_fracInftySubsolOn hβ0 hβ2 hc₁ hc₂ hm0 hm_le
    hF₀ hM₀ hv_bdd hf_bdd hv_sub (half_lt_self hR) hball
  exact ⟨L, closedBall x (R / 2), mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x (half_pos hR)),
    hL⟩

/-- `LocallyLipschitzOn Ω v` for bounded viscosity supersolutions (`\label{lipschitz1}`). -/
theorem locallyLipschitzOn_of_fracInftySupersolOn {Ω : Set E}
    (hΩ : IsOpen Ω) {β c₁ c₂ m F₀ M₀ : ℝ} {f : ℝ → ℝ → ℝ} {v : E → ℝ}
    (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hm0 : 0 ≤ m) (hm_le : m ≤ 3 - β) (hF₀ : 0 ≤ F₀) (hM₀ : 0 < M₀)
    (hv_bdd : ∀ x ∈ Ω, |v x| ≤ M₀) (hf_bdd : ∀ x ∈ Ω, f ‖x‖ (v x) ≤ F₀)
    (hv_sup : IsFracInftySupersolOn Ω β (fun x r p ↦ c₁ * ‖p‖ ^ m + c₂ * f ‖x‖ r) v) :
    LocallyLipschitzOn Ω v := fun x hx ↦ by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
  obtain ⟨L, hL⟩ := lipschitzOnWith_closedBall_of_fracInftySupersolOn hβ0 hβ2 hc₁ hc₂ hm0 hm_le
    hF₀ hM₀ hv_bdd hf_bdd hv_sup (half_lt_self hR) hball
  exact ⟨L, closedBall x (R / 2), mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x (half_pos hR)),
    hL⟩

/-- Interior continuity `ContinuousOn v Ω` for bounded viscosity subsolutions. -/
theorem continuousOn_of_fracInftySubsolOn {Ω : Set E}
    (hΩ : IsOpen Ω) {β c₁ c₂ m F₀ M₀ : ℝ} {f : ℝ → ℝ → ℝ} {v : E → ℝ}
    (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hm0 : 0 ≤ m) (hm_le : m ≤ 3 - β) (hF₀ : 0 ≤ F₀) (hM₀ : 0 < M₀)
    (hv_bdd : ∀ x ∈ Ω, |v x| ≤ M₀) (hf_bdd : ∀ x ∈ Ω, f ‖x‖ (v x) ≤ F₀)
    (hv_sub : IsFracInftySubsolOn Ω β (fun x r p ↦ -(c₁ * ‖p‖ ^ m + c₂ * f ‖x‖ r)) v) :
    ContinuousOn v Ω :=
  (locallyLipschitzOn_of_fracInftySubsolOn hΩ hβ0 hβ2 hc₁ hc₂ hm0 hm_le hF₀ hM₀
    hv_bdd hf_bdd hv_sub).continuousOn

/-- Interior continuity `ContinuousOn v Ω` for bounded viscosity supersolutions. -/
theorem continuousOn_of_fracInftySupersolOn {Ω : Set E}
    (hΩ : IsOpen Ω) {β c₁ c₂ m F₀ M₀ : ℝ} {f : ℝ → ℝ → ℝ} {v : E → ℝ}
    (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hm0 : 0 ≤ m) (hm_le : m ≤ 3 - β) (hF₀ : 0 ≤ F₀) (hM₀ : 0 < M₀)
    (hv_bdd : ∀ x ∈ Ω, |v x| ≤ M₀) (hf_bdd : ∀ x ∈ Ω, f ‖x‖ (v x) ≤ F₀)
    (hv_sup : IsFracInftySupersolOn Ω β (fun x r p ↦ c₁ * ‖p‖ ^ m + c₂ * f ‖x‖ r) v) :
    ContinuousOn v Ω :=
  (locallyLipschitzOn_of_fracInftySupersolOn hΩ hβ0 hβ2 hc₁ hc₂ hm0 hm_le hF₀ hM₀
    hv_bdd hf_bdd hv_sup).continuousOn

end LocalLipschitz

/-! ### Section 2: Weak Maximum Principle and Constant Truncation -/

section WeakMaxAndTruncation
section WeakMaximumPrinciple

private lemma exp_perturbation_jet_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {e₁ : E} (he₁ : ‖e₁‖ = 1) (c : ℝ) {ε : ℝ} (hε : 0 < ε) (β : ℝ) (x₀ : E) :
    let φ : E → ℝ := fun z ↦ c - ε * Real.exp ⟪e₁, z⟫_ℝ
    ContDiffAt ℝ 2 φ x₀ ∧ fracInftyUpperJet β (∇ φ x₀) (TauCeti.hessianOperator φ x₀) < 0 := by
  intro φ
  have hφ_cd : ContDiff ℝ ⊤ φ :=
    contDiff_const.sub (contDiff_const.mul (Real.contDiff_exp.comp (innerSL ℝ e₁).contDiff))
  have hexp_fd : ∀ z : E, HasFDerivAt (fun y : E ↦ Real.exp ⟪e₁, y⟫_ℝ)
      (Real.exp ⟪e₁, z⟫_ℝ • innerSL ℝ e₁) z := fun z ↦
    (Real.hasDerivAt_exp ⟪e₁, z⟫_ℝ).comp_hasFDerivAt z (innerSL ℝ e₁).hasFDerivAt
  have hgrad_all : ∀ z : E, ∇ φ z = -(ε * Real.exp ⟪e₁, z⟫_ℝ) • e₁ := fun z ↦ by
    have hfd : HasFDerivAt φ (innerSL ℝ (-(ε * Real.exp ⟪e₁, z⟫_ℝ) • e₁)) z :=
      ((hasFDerivAt_const c z).sub ((hexp_fd z).const_mul ε)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by
          simp only [sub_apply, zero_apply, smul_apply, innerSL_apply_apply,
            real_inner_smul_left, smul_eq_mul]; ring)
    exact (hasGradientAt_iff_hasFDerivAt.mpr
      (hfd.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp))).gradient
  set a : ℝ := ε * Real.exp ⟪e₁, x₀⟫_ℝ; have ha : 0 < a := mul_pos hε (Real.exp_pos _)
  have hhess : TauCeti.hessianOperator φ x₀ ((-a) • e₁) = (a ^ 2) • e₁ := by
    have hs : HasFDerivAt (fun z : E ↦ -(ε * Real.exp ⟪e₁, z⟫_ℝ)) ((-a) • innerSL ℝ e₁) x₀ :=
      ((hexp_fd x₀).const_mul ε).neg.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by
        simp only [a, neg_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]; ring)
    have hg_fd : HasFDerivAt (∇ φ) (((-a) • innerSL ℝ e₁).smulRight e₁) x₀ := by
      rw [show ∇ φ = fun z : E ↦ (-(ε * Real.exp ⟪e₁, z⟫_ℝ)) • e₁ from funext hgrad_all]
      exact hs.smul_const e₁
    rw [← TauCeti.fderiv_gradient, hg_fd.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq, he₁, smul_eq_mul]; congr 1; ring
  have hp_eq : ∇ φ x₀ = (-a) • e₁ := by simpa [a, neg_smul] using hgrad_all x₀
  have hp_norm : ‖(-a) • e₁‖ = a := by
    rw [norm_smul, he₁, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos ha]
  have hp_ne : ∇ φ x₀ ≠ 0 := by rw [hp_eq]; exact norm_pos_iff.mp (by rw [hp_norm]; exact ha)
  refine ⟨hφ_cd.contDiffAt.of_le (by simp), ?_⟩
  rw [fracInftyUpperJet_eq_fracInftyJet_of_ne_zero β hp_ne, fracInftyJet_def, hp_eq, hhess, hp_norm,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he₁,
    show a ^ 2 * (-a * 1 ^ 2) = -(a ^ 3) by ring]
  exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos ha (-β)) (neg_neg_iff_pos.mpr (pow_pos ha 3))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Weak maximum principle for fractional $\infty$-subharmonic functions: on a bounded open set `Ω`
in a nontrivial finite-dimensional real inner product space, any upper semicontinuous function `u`
on `closure Ω` satisfying `IsFracInftySubsolOn Ω β 0 u` and `u ≤ M` on `frontier Ω` satisfies
`u ≤ M` throughout `closure Ω`. -/
theorem le_sup_frontier_of_fracInftySubsolOn_zero [Nontrivial E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω) {β M : ℝ} {u : E → ℝ}
    (hu_usc : UpperSemicontinuousOn u (closure Ω))
    (hu_sub : IsFracInftySubsolOn Ω β (fun _ _ _ ↦ 0) u)
    (hbdry : ∀ x ∈ frontier Ω, u x ≤ M) :
    ∀ x ∈ closure Ω, u x ≤ M := fun x hx ↦ by
  obtain ⟨e₁, he₁_mem⟩ := sphere_zero_one_nonempty (E := E)
  have he₁ : ‖e₁‖ = 1 := by simpa [mem_sphere_iff_norm] using he₁_mem
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hΩ_bdd.closure
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε : ℝ := δ / Real.exp R₀; have hε : 0 < ε := div_pos hδ (Real.exp_pos R₀)
  set w : E → ℝ := fun z ↦ u z + ε * Real.exp ⟪e₁, z⟫_ℝ
  have hw_usc : UpperSemicontinuousOn w (closure Ω) := hu_usc.add
    ((continuous_const.mul
      (Real.continuous_exp.comp (innerSL ℝ e₁).continuous)).continuousOn.upperSemicontinuousOn)
  obtain ⟨x₀, hx₀_cl, hx₀_max⟩ := hw_usc.exists_isMaxOn ⟨x, hx⟩ hΩ_bdd.isCompact_closure
  have hx₀_not_Ω : x₀ ∉ Ω := fun hx₀_Ω ↦ by
    obtain ⟨hφ_cd, hjet_neg⟩ := exp_perturbation_jet_neg he₁ (w x₀) hε β x₀
    have htouch : TauCeti.PDE.TouchesFromAboveOn Ω u (fun z ↦ w x₀ - ε * Real.exp ⟪e₁, z⟫_ℝ) x₀ :=
      TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hx₀_Ω, by dsimp [w]; ring, by
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hmax_z : w z ≤ w x₀ := hx₀_max (subset_closure hz)
        dsimp only [w] at hmax_z ⊢; linarith⟩
    linarith [touchesFromAboveOn_jet_of_subsol hu_sub hx₀_Ω hφ_cd htouch]
  have hu_x₀ : u x₀ ≤ M := hbdry x₀
    (by rw [frontier, hΩ_open.interior_eq]; exact ⟨hx₀_cl, hx₀_not_Ω⟩)
  have hexp_le : Real.exp ⟪e₁, x₀⟫_ℝ ≤ Real.exp R₀ := Real.exp_le_exp.mpr <|
    (real_inner_le_norm e₁ x₀).trans (by rw [he₁, one_mul]; exact hR₀ x₀ hx₀_cl)
  have hεR : ε * Real.exp ⟪e₁, x₀⟫_ℝ ≤ δ :=
    (mul_le_mul_of_nonneg_left hexp_le hε.le).trans_eq (div_mul_cancel₀ δ (Real.exp_pos R₀).ne')
  have hwx : w x ≤ w x₀ := hx₀_max hx; dsimp only [w] at hwx
  linarith [mul_pos hε (Real.exp_pos ⟪e₁, x⟫_ℝ)]

/-- Weak minimum principle for fractional $\infty$-superharmonic functions. -/
theorem inf_frontier_le_of_fracInftySupersolOn_zero [Nontrivial E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω) {β m : ℝ} {v : E → ℝ}
    (hv_lsc : LowerSemicontinuousOn v (closure Ω))
    (hv_sup : IsFracInftySupersolOn Ω β (fun _ _ _ ↦ 0) v)
    (hbdry : ∀ x ∈ frontier Ω, m ≤ v x) :
    ∀ x ∈ closure Ω, m ≤ v x := fun x hx ↦ by
  simpa using neg_le_neg (le_sup_frontier_of_fracInftySubsolOn_zero hΩ_open hΩ_bdd hv_lsc.neg
    (by simpa using isFracInftySupersolOn_iff_neg.mp hv_sup) (fun z hz ↦ neg_le_neg (hbdry z hz))
    x hx)

end WeakMaximumPrinciple
section Truncation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Lower constant truncation of viscosity subsolutions. -/
theorem isFracInftySubsolOn_max_const {Ω : Set E} (hΩ : IsOpen Ω) {β C₁ C₂ m K : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) {u : E → ℝ} (hu_usc : UpperSemicontinuousOn u Ω)
    (hu_sub : ∀ x₀ ∈ Ω, K < u x₀ → ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
      TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x₀ →
      -(C₁ * ‖∇ φ x₀‖ ^ m + C₂) ≤ fracInftyUpperJet β (∇ φ x₀) (TauCeti.hessianOperator φ x₀)) :
    IsFracInftySubsolOn Ω β (fun _ _ p ↦ -(C₁ * ‖p‖ ^ m + C₂)) (fun x ↦ max (u x) K) := by
  refine isFracInftySubsolOn_iff.mpr
    ⟨hu_usc.sup continuousOn_const.upperSemicontinuousOn, fun x₀ hx₀ φ hφ ht ↦ ?_⟩
  rcases lt_or_ge K (u x₀) with hK_lt | hu_le_K
  · refine hu_sub x₀ hx₀ hK_lt φ hφ ?_
    rw [TauCeti.PDE.strictTouchesFromAboveOn_iff] at ht ⊢
    exact ⟨hx₀, by simpa [max_eq_left hK_lt.le] using ht.2.1,
      ht.2.2.mono fun y hy hne ↦ (le_max_left (u y) K).trans_lt (hy hne)⟩
  · have ht' := TauCeti.PDE.touchesFromAboveOn_iff.mp ht.touchesFromAboveOn
    obtain ⟨hgrad, hhess⟩ := TauCeti.PDE.eq_gradient_and_le_hessianOperator_of_mem_upperSemijet hΩ
      contDiffAt_const (TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn hφ <|
        TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hx₀, by simpa [max_eq_right hu_le_K] using ht'.2.1,
          ht'.2.2.mono fun y hy ↦ (le_max_right (u y) K).trans hy⟩)
    have hhess0 : TauCeti.hessianOperator (fun _ : E ↦ K) x₀ = 0 := by
      rw [← TauCeti.fderiv_gradient,
        show ∇ (fun _ : E ↦ K) = fun _ ↦ (0 : E) by ext y; simp [gradient], fderiv_const_apply]
    have hjet_ge : 0 ≤ fracInftyUpperJet β (∇ φ x₀) (TauCeti.hessianOperator φ x₀) := by
      rw [hgrad, show ∇ (fun _ : E ↦ K) x₀ = 0 by simp [gradient],
        ← (show fracInftyUpperJet β (0 : E) (0 : E →L[ℝ] E) = 0 by
          rcases eq_or_ne β 2 with rfl | hβ <;> simp [*])]
      exact fracInftyUpperJet_mono β (0 : E) fun v ↦ by
        simpa [hhess0, real_inner_comm] using hhess v
    exact (neg_nonpos.mpr
      (add_nonneg (mul_nonneg hC₁ (Real.rpow_nonneg (norm_nonneg _) m)) hC₂)).trans hjet_ge

/-- Upper constant truncation of viscosity supersolutions. -/
theorem isFracInftySupersolOn_min_const {Ω : Set E} (hΩ : IsOpen Ω) {β C₁ C₂ m K : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) {v : E → ℝ} (hv_lsc : LowerSemicontinuousOn v Ω)
    (hv_sup : ∀ x₀ ∈ Ω, v x₀ < K → ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
      TauCeti.PDE.StrictTouchesFromBelowOn Ω v φ x₀ →
      fracInftyLowerJet β (∇ φ x₀) (TauCeti.hessianOperator φ x₀) ≤ C₁ * ‖∇ φ x₀‖ ^ m + C₂) :
    IsFracInftySupersolOn Ω β (fun _ _ p ↦ C₁ * ‖p‖ ^ m + C₂) (fun x ↦ min (v x) K) := by
  rw [isFracInftySupersolOn_iff_neg,
    show (-(fun x ↦ min (v x) K)) = fun x ↦ max ((-v) x) (-K) by
      ext x; simp [min_def, max_def]; split_ifs <;> linarith]
  simpa only [norm_neg] using isFracInftySubsolOn_max_const hΩ hC₁ hC₂ (m := m) (K := -K) hv_lsc.neg
    fun x₀ hx₀ hlt φ hφ hst ↦ by
      have hres := hv_sup x₀ hx₀ (by simp only [Pi.neg_apply] at hlt; linarith) (-φ) hφ.neg
        (by rw [TauCeti.PDE.strictTouchesFromBelowOn_iff_neg, neg_neg]; exact hst)
      rw [TauCeti.gradient_neg, show TauCeti.hessianOperator (-φ) x₀ =
          -TauCeti.hessianOperator φ x₀ by
        rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
          show ∇ (-φ) = -∇ φ from funext fun _ ↦ TauCeti.gradient_neg, fderiv_neg],
        fracInftyLowerJet_neg_neg, norm_neg] at hres
      linarith
end Truncation
end WeakMaxAndTruncation

/-! ### Section 3: Quartic Doubling Semijet Lemma and Comparison Principles (`\label{Comp.Prin}`) -/

section ComparisonPrinciple
section SemijetHelpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma mem_closedUpperSemijet_of_sub_inner {V : Set E} {u : E → ℝ} {x x₀ p η : E}
    {X : E →L[ℝ] E}
    (h : (p, X) ∈ TauCeti.PDE.closedUpperSemijet V (fun z ↦ u z - ⟪η, z - x₀⟫_ℝ) x) :
    (p + η, X) ∈ TauCeti.PDE.closedUpperSemijet V u x := by
  rw [TauCeti.PDE.mem_closedUpperSemijet_iff] at h ⊢
  rcases h with ⟨hx, hX, xs, ps, Xs, hmem, hxs, hus, hps, hXs⟩
  refine ⟨hx, hX, xs, fun k ↦ ps k + η, Xs, fun k ↦ ?_, hxs,
    by simpa using hus.add (((innerSL ℝ η).continuous.tendsto _).comp (hxs.sub_const x₀)),
    hps.add_const η, hXs⟩
  have hk := TauCeti.PDE.mem_upperSemijet_iff.mp (hmem k); rw [TauCeti.PDE.mem_upperSemijet_iff]
  refine ⟨hk.1, hk.2.1, fun ε hε ↦ (hk.2.2 ε hε).mono fun y hy ↦ ?_⟩
  have hlin : ⟪η, y - x₀⟫_ℝ - ⟪η, xs k - x₀⟫_ℝ = ⟪η, y - xs k⟫_ℝ := by
    rw [← inner_sub_right]; congr 1; abel
  rw [inner_add_left]; linarith

private lemma mem_closedLowerSemijet_of_sub_inner {V : Set E} {w : E → ℝ} {x x₀ p η : E}
    {Y : E →L[ℝ] E}
    (h : (p, Y) ∈ TauCeti.PDE.closedLowerSemijet V (fun z ↦ w z - ⟪η, z - x₀⟫_ℝ) x) :
    (p + η, Y) ∈ TauCeti.PDE.closedLowerSemijet V w x := by
  rw [TauCeti.PDE.mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet] at h ⊢
  rw [show (-(fun z ↦ w z - ⟪η, z - x₀⟫_ℝ)) = fun z ↦ (-w) z - ⟪-η, z - x₀⟫_ℝ by
    ext z; simp [inner_neg_left, sub_eq_add_neg]; ring] at h
  simpa [show -p + -η = -(p + η) by abel] using mem_closedUpperSemijet_of_sub_inner h

private lemma mem_closedLowerSemijet_of_translate_ball {v : E → ℝ} {x₀ w₀ p : E} {r : ℝ}
    {Y : E →L[ℝ] E}
    (h : (p, Y) ∈ TauCeti.PDE.closedLowerSemijet (ball x₀ r) (fun z ↦ v (z - w₀)) x₀) :
    (p, Y) ∈ TauCeti.PDE.closedLowerSemijet (ball (x₀ - w₀) r) v (x₀ - w₀) := by
  rw [TauCeti.PDE.mem_closedLowerSemijet_iff] at h ⊢
  rcases h with ⟨hx, hY, xs, ps, Ys, hmem, hxs, hvs, hps, hYs⟩
  refine ⟨by simpa [mem_ball, dist_eq_norm] using hx, hY, fun k ↦ xs k - w₀, ps, Ys, fun k ↦ ?_,
    hxs.sub_const w₀, hvs, hps, hYs⟩
  have hk := TauCeti.PDE.mem_lowerSemijet_iff.mp (hmem k)
  have hzk : xs k - w₀ ∈ ball (x₀ - w₀) r := by
    simpa [mem_ball, dist_eq_norm, sub_sub_sub_cancel_right] using hk.1
  rw [TauCeti.PDE.mem_lowerSemijet_iff]
  refine ⟨hzk, hk.2.1, fun ε hε ↦ ?_⟩
  rw [isOpen_ball.nhdsWithin_eq hzk]
  have hev := hk.2.2 ε hε; rw [isOpen_ball.nhdsWithin_eq hk.1] at hev
  have htend : Tendsto (fun y : E ↦ y + w₀) (𝓝 (xs k - w₀)) (𝓝 (xs k)) := by
    have hc : Continuous (fun y : E ↦ y + w₀) := continuous_id.add continuous_const
    convert (hc.continuousAt (x := xs k - w₀)).tendsto using 2
    exact (sub_add_cancel (xs k) w₀).symm
  filter_upwards [htend.eventually hev] with y hy
  rwa [add_sub_cancel_right, show y + w₀ - xs k = y - (xs k - w₀) by abel] at hy

private lemma closedUpperSemijet_mono_open {V U : Set E} (hV : IsOpen V) (hU : IsOpen U)
    (hsub : V ⊆ U) {u : E → ℝ} {x p : E} {X : E →L[ℝ] E}
    (h : (p, X) ∈ TauCeti.PDE.closedUpperSemijet V u x) :
    (p, X) ∈ TauCeti.PDE.closedUpperSemijet U u x := by
  rw [TauCeti.PDE.mem_closedUpperSemijet_iff] at h ⊢
  rcases h with ⟨hx, hX, xs, ps, Xs, hmem, hxs, hus, hps, hXs⟩
  refine ⟨hsub hx, hX, xs, ps, Xs, fun k ↦ ?_, hxs, hus, hps, hXs⟩
  have hk := TauCeti.PDE.mem_upperSemijet_iff.mp (hmem k); rw [TauCeti.PDE.mem_upperSemijet_iff]
  refine ⟨hsub hk.1, hk.2.1, fun ε hε ↦ ?_⟩
  have hev := hk.2.2 ε hε; rwa [hV.nhdsWithin_eq hk.1, ← hU.nhdsWithin_eq (hsub hk.1)] at hev

private lemma closedLowerSemijet_mono_open {V U : Set E} (hV : IsOpen V) (hU : IsOpen U)
    (hsub : V ⊆ U) {v : E → ℝ} {x p : E} {Y : E →L[ℝ] E}
    (h : (p, Y) ∈ TauCeti.PDE.closedLowerSemijet V v x) :
    (p, Y) ∈ TauCeti.PDE.closedLowerSemijet U v x := by
  rw [TauCeti.PDE.mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet] at h ⊢
  exact closedUpperSemijet_mono_open hV hU hsub h
end SemijetHelpers
section QuarticDoubling
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Quartic variable-doubling semijet reduction to `TauCeti.PDE.crandall_ishii_loewner`. -/
private lemma quartic_doubling_closedSemijet {U : Set E} (hU : IsOpen U) {u v : E → ℝ}
    (hu : ContinuousOn u U) (hv : ContinuousOn v U) {ε : ℝ} (hε : 0 < ε) (β : ℝ) {x₀ y₀ : E}
    (hx₀ : x₀ ∈ U) (hy₀ : y₀ ∈ U) (hmax : ∀ x ∈ U, ∀ y ∈ U,
      u x - v y - ‖x - y‖ ^ 4 / (4 * ε) ≤ u x₀ - v y₀ - ‖x₀ - y₀‖ ^ 4 / (4 * ε)) :
    let η : E := (‖x₀ - y₀‖ ^ 2 / ε) • (x₀ - y₀)
    ∃ X Y : E →L[ℝ] E, (η, X) ∈ TauCeti.PDE.closedUpperSemijet U u x₀ ∧
      (η, Y) ∈ TauCeti.PDE.closedLowerSemijet U v y₀ ∧
      fracInftyUpperJet β η X ≤ fracInftyLowerJet β η Y := by
  intro η; by_cases hxy : x₀ = y₀
  · subst hxy; rw [show η = 0 by simp [η]]
    have hsym0 : (0 : E →L[ℝ] E).IsSymmetric := fun _ _ ↦ by simp
    have hquart_o : ∀ δ > 0, ∀ᶠ z in 𝓝 x₀, ‖z - x₀‖ ^ 4 / (4 * ε) ≤ δ * ‖z - x₀‖ ^ 2 :=
      fun δ hδ ↦ by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (Real.sqrt_pos.mpr (by positivity) :
          0 < Real.sqrt (4 * ε * δ)))] with z hz
        have hsq : ‖z - x₀‖ ^ 2 ≤ 4 * ε * δ := (pow_le_pow_left₀ (norm_nonneg _)
          (by simpa [mem_ball, dist_eq_norm] using (mem_ball.mp hz).le) 2).trans_eq
          (Real.sq_sqrt (by positivity))
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg ‖z - x₀‖, show ‖z - x₀‖ ^ 4 = ‖z - x₀‖ ^ 2 * ‖z - x₀‖ ^ 2 by ring]
    have hu_jet : ((0 : E), (0 : E →L[ℝ] E)) ∈ TauCeti.PDE.upperSemijet U u x₀ := by
      rw [TauCeti.PDE.mem_upperSemijet_iff, hU.nhdsWithin_eq hx₀]
      refine ⟨hx₀, hsym0, fun δ hδ ↦ ?_⟩
      filter_upwards [hU.mem_nhds hx₀, hquart_o δ hδ] with x hxU hq
      have hm := hmax x hxU x₀ hx₀
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, sub_zero] at hm
      simp only [inner_zero_left, zero_apply, mul_zero, add_zero]; linarith
    have hv_jet : ((0 : E), (0 : E →L[ℝ] E)) ∈ TauCeti.PDE.lowerSemijet U v x₀ := by
      rw [TauCeti.PDE.mem_lowerSemijet_iff, hU.nhdsWithin_eq hx₀]
      refine ⟨hx₀, hsym0, fun δ hδ ↦ ?_⟩
      filter_upwards [hU.mem_nhds hx₀, hquart_o δ hδ] with y hyU hq
      have hm := hmax x₀ hx₀ y hyU
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, sub_zero] at hm; rw [norm_sub_rev] at hm
      simp only [inner_zero_left, zero_apply, mul_zero, add_zero]; linarith
    refine ⟨0, 0, TauCeti.PDE.upperSemijet_subset_closedUpperSemijet U u x₀ hu_jet,
      TauCeti.PDE.lowerSemijet_subset_closedLowerSemijet U v x₀ hv_jet, ?_⟩
    rcases eq_or_ne β 2 with rfl | hβ <;> simp [*]
  · set w₀ : E := x₀ - y₀; have hw₀_ne : w₀ ≠ 0 := sub_ne_zero.mpr hxy
    have hη_ne : η ≠ 0 :=
      smul_ne_zero (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hw₀_ne)) hε).ne' hw₀_ne
    obtain ⟨R₁, hR₁, hB₁⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
    obtain ⟨R₂, hR₂, hB₂⟩ := Metric.isOpen_iff.mp hU y₀ hy₀
    set r : ℝ := min 1 (min (R₁ / 3) (R₂ / 3))
    have hr : 0 < r := lt_min one_pos (lt_min (by positivity) (by positivity))
    have hr1 : r ≤ 1 := min_le_left _ _
    have hrR₁ : r ≤ R₁ / 3 := (min_le_right _ _).trans (min_le_left _ _)
    have hrR₂ : r ≤ R₂ / 3 := (min_le_right _ _).trans (min_le_right _ _)
    have hV_sub_U : ball x₀ (2 * r) ⊆ U := (ball_subset_ball (by linarith)).trans hB₁
    have hVy_sub_U : ball y₀ (2 * r) ⊆ U := (ball_subset_ball (by linarith)).trans hB₂
    have hK_sub_V : closedBall x₀ r ⊆ ball x₀ (2 * r) := closedBall_subset_ball (by linarith)
    set u₁ : E → ℝ := fun x ↦ u x - ⟪η, x - x₀⟫_ℝ
    set v₁ : E → ℝ := fun z ↦ v (z - w₀) - ⟪η, z - x₀⟫_ℝ
    have hlin_cont : ContinuousOn (fun z : E ↦ ⟪η, z - x₀⟫_ℝ) (ball x₀ (2 * r)) :=
      ((innerSL ℝ η).continuous.comp (continuous_id.sub continuous_const)).continuousOn
    have hu₁ : ContinuousOn u₁ (ball x₀ (2 * r)) := (hu.mono hV_sub_U).sub hlin_cont
    have hv₁ : ContinuousOn v₁ (ball x₀ (2 * r)) :=
      (hv.comp (f := fun z : E ↦ z - w₀) (continuous_id.sub continuous_const).continuousOn
        fun z hz ↦ hVy_sub_U <| by
          rw [mem_ball, dist_eq_norm, show z - w₀ - y₀ = z - x₀ by dsimp [w₀]; abel]
          exact mem_ball_iff_norm.mp hz).sub hlin_cont
    set M : ℝ := 6 * ‖w₀‖ ^ 2 + 8 * ‖w₀‖ + 5; have hM : 0 < M := by positivity
    set ε' : ℝ := 2 * ε / M; have hε' : 0 < ε' := div_pos (by positivity) hM
    have hmax_quad : ∀ x ∈ closedBall x₀ r, ∀ z ∈ closedBall x₀ r,
        u₁ x - v₁ z - ‖x - z‖ ^ 2 / (2 * ε') ≤
          u₁ x₀ - v₁ x₀ - ‖x₀ - x₀‖ ^ 2 / (2 * ε') := fun x hx z hz ↦ by
      set y : E := z - w₀; set d : E := x - z
      have hxU : x ∈ U := hV_sub_U (hK_sub_V hx)
      have hyU : y ∈ U := hVy_sub_U <| by
        rw [mem_ball, dist_eq_norm, show y - y₀ = z - x₀ by dsimp [y, w₀]; abel]
        linarith [mem_closedBall_iff_norm.mp hz]
      have hd_le : ‖d‖ ≤ 2 := by
        rw [show d = (x - x₀) - (z - x₀) by dsimp [d]; abel]
        linarith [norm_sub_le (x - x₀) (z - x₀), mem_closedBall_iff_norm.mp hx,
          mem_closedBall_iff_norm.mp hz]
      have hsq_exp : ‖x - y‖ ^ 2 = ‖w₀‖ ^ 2 + 2 * ⟪w₀, d⟫_ℝ + ‖d‖ ^ 2 := by
        rw [show x - y = w₀ + d by dsimp [y, w₀, d]; abel, norm_add_sq_real]
      have hcs1 : ⟪w₀, d⟫_ℝ ^ 2 ≤ ‖w₀‖ ^ 2 * ‖d‖ ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w₀ d) 2
        rw [sq_abs, mul_pow] at h; exact h
      have hcs2 : ⟪w₀, d⟫_ℝ * ‖d‖ ^ 2 ≤ 2 * ‖w₀‖ * ‖d‖ ^ 2 :=
        mul_le_mul_of_nonneg_right ((real_inner_le_norm w₀ d).trans (by nlinarith [norm_nonneg w₀]))
          (sq_nonneg _)
      have hd4 : ‖d‖ ^ 4 ≤ 4 * ‖d‖ ^ 2 := by
        have hd2 : ‖d‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg d) hd_le 2
        nlinarith [mul_le_mul_of_nonneg_right hd2 (sq_nonneg ‖d‖)]
      have hquart_le : ‖x - y‖ ^ 4 - ‖w₀‖ ^ 4 ≤ 4 * ‖w₀‖ ^ 2 * ⟪w₀, d⟫_ℝ + M * ‖d‖ ^ 2 := by
        have hexp : ‖x - y‖ ^ 4 - ‖w₀‖ ^ 4 =
            (‖w₀‖ ^ 2 + 2 * ⟪w₀, d⟫_ℝ + ‖d‖ ^ 2) ^ 2 - ‖w₀‖ ^ 4 := by rw [← hsq_exp]; ring
        dsimp [M]; rw [hexp]; nlinarith [sq_nonneg ‖d‖]
      have hdiv_le : (‖x - y‖ ^ 4 - ‖w₀‖ ^ 4) / (4 * ε) ≤
          ⟪η, x - x₀⟫_ℝ - ⟪η, z - x₀⟫_ℝ + ‖x - z‖ ^ 2 / (2 * ε') := by
        rw [show ⟪η, x - x₀⟫_ℝ - ⟪η, z - x₀⟫_ℝ = (4 * ‖w₀‖ ^ 2 * ⟪w₀, d⟫_ℝ) / (4 * ε) by
            rw [← inner_sub_right, show (x - x₀) - (z - x₀) = d by dsimp [d]; abel]
            dsimp [η, w₀]; rw [real_inner_smul_left]; field_simp [hε.ne'],
          show ‖x - z‖ ^ 2 / (2 * ε') = (M * ‖d‖ ^ 2) / (4 * ε) by
            dsimp [ε', d]; field_simp [hε.ne', hM.ne']; ring, ← add_div]
        exact div_le_div_of_nonneg_right hquart_le (by positivity)
      have hm := hmax x hxU y hyU
      have hsplit : (‖x - y‖ ^ 4 - ‖w₀‖ ^ 4) / (4 * ε) =
          ‖x - y‖ ^ 4 / (4 * ε) - ‖x₀ - y₀‖ ^ 4 / (4 * ε) := by dsimp [w₀]; ring
      dsimp only [u₁, v₁]
      simp only [sub_self, inner_zero_right, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div]
      rw [show x₀ - w₀ = y₀ by dsimp [w₀]; abel]
      change (u x - ⟪η, x - x₀⟫_ℝ) - (v y - ⟪η, z - x₀⟫_ℝ) - ‖x - z‖ ^ 2 / (2 * ε') ≤ u x₀ - v y₀
      linarith
    obtain ⟨X, Y, hX, hY, hXY⟩ := TauCeti.PDE.crandall_ishii_loewner isOpen_ball hu₁ hv₁ hε' hr
      hK_sub_V hK_sub_V hmax_quad
    simp only [sub_self, smul_zero] at hX hY
    have hY2 := mem_closedLowerSemijet_of_translate_ball (v := v) (w₀ := w₀)
      ((zero_add η) ▸ mem_closedLowerSemijet_of_sub_inner hY)
    rw [show x₀ - w₀ = y₀ by dsimp [w₀]; abel] at hY2
    refine ⟨X, Y, closedUpperSemijet_mono_open isOpen_ball hU hV_sub_U
        ((zero_add η) ▸ mem_closedUpperSemijet_of_sub_inner hX),
      closedLowerSemijet_mono_open isOpen_ball hU hVy_sub_U hY2, ?_⟩
    rw [fracInftyUpperJet_eq_fracInftyJet_of_ne_zero β hη_ne,
      fracInftyLowerJet_eq_fracInftyJet_of_ne_zero β hη_ne]
    exact fracInftyJet_mono β η (hXY η)

end QuarticDoubling
section ModelHamiltonianProperness

/-- Standing sign and exponent condition on `(kind, c)` for `modelHamiltonian`. -/
def IsProperModelCoeff (kind : HamiltonianKind) (c : ℝ) : Prop :=
  match kind with
  | .gradPower => True
  | .negValueGrad q => 0 ≤ q ∧ c ≤ 0
  | .posValueGrad q => 0 ≤ q ∧ 0 ≤ c

theorem isProperModelCoeff_def (kind : HamiltonianKind) (c : ℝ) :
    IsProperModelCoeff kind c =
      match kind with
      | .gradPower => True
      | .negValueGrad q => 0 ≤ q ∧ c ≤ 0
      | .posValueGrad q => 0 ≤ q ∧ 0 ≤ c := by cases kind <;> simp [IsProperModelCoeff]

@[simp] theorem isProperModelCoeff_gradPower (c : ℝ) : IsProperModelCoeff .gradPower c := by
  simp [IsProperModelCoeff]

@[simp] theorem isProperModelCoeff_negValueGrad (q c : ℝ) :
    IsProperModelCoeff (.negValueGrad q) c ↔ 0 ≤ q ∧ c ≤ 0 := by simp [IsProperModelCoeff]

@[simp] theorem isProperModelCoeff_posValueGrad (q c : ℝ) :
    IsProperModelCoeff (.posValueGrad q) c ↔ 0 ≤ q ∧ 0 ≤ c := by simp [IsProperModelCoeff]

/-- Nonnegativity of `c * modelHamiltonian kind m r p` under `IsProperModelCoeff kind c` (with
`0 ≤ c` in the `.gradPower` case). -/
theorem nonneg_mul_modelHamiltonian {E : Type*} [NormedAddCommGroup E] {kind : HamiltonianKind}
    {c : ℝ} (hc : IsProperModelCoeff kind c) (hgrad : kind = .gradPower → 0 ≤ c)
    (m r : ℝ) (p : E) : 0 ≤ c * modelHamiltonian kind m r p := by
  have hp0 : 0 ≤ ‖p‖ ^ m := Real.rpow_nonneg (norm_nonneg p) m
  cases kind with
  | gradPower => simpa [gradPowerHamiltonian_def] using mul_nonneg (hgrad rfl) hp0
  | negValueGrad q =>
    simp only [modelHamiltonian_negValueGrad, negValueGradHamiltonian_def]
    linarith [mul_nonneg
      (mul_nonneg (neg_nonneg.mpr hc.2) (Real.rpow_nonneg (le_max_right r 0) q)) hp0]
  | posValueGrad q =>
    simpa [posValueGradHamiltonian_def] using
      mul_nonneg hc.2 (mul_nonneg (Real.rpow_nonneg (le_max_right r 0) q) hp0)

/-- Joint continuity of `(r, p) ↦ c * modelHamiltonian kind m r p` for `0 ≤ m` under
`IsProperModelCoeff kind c`. -/
theorem continuous_mul_modelHamiltonian {E : Type*} [NormedAddCommGroup E]
    {kind : HamiltonianKind} {c m : ℝ} (hc : IsProperModelCoeff kind c) (hm : 0 ≤ m) :
    Continuous (fun z : ℝ × E ↦ c * modelHamiltonian kind m z.1 z.2) := by
  have hp : Continuous (fun z : ℝ × E ↦ ‖z.2‖ ^ m) :=
    (continuous_norm.comp continuous_snd).rpow_const fun _ ↦ Or.inr hm
  cases kind with
  | gradPower =>
    simp only [modelHamiltonian_gradPower, gradPowerHamiltonian_def]
    exact continuous_const.mul hp
  | negValueGrad q =>
    simp only [modelHamiltonian_negValueGrad, negValueGradHamiltonian_def]
    exact continuous_const.mul
      (((continuous_fst.max continuous_const).rpow_const fun _ ↦ Or.inr hc.1).neg.mul hp)
  | posValueGrad q =>
    simp only [modelHamiltonian_posValueGrad, posValueGradHamiltonian_def]
    exact continuous_const.mul
      (((continuous_fst.max continuous_const).rpow_const fun _ ↦ Or.inr hc.1).mul hp)

/-- Monotonicity of `r ↦ c * modelHamiltonian kind m r p` under `IsProperModelCoeff kind c`. -/
theorem monotone_mul_modelHamiltonian {E : Type*} [NormedAddCommGroup E] {kind : HamiltonianKind}
    {c : ℝ} (hc : IsProperModelCoeff kind c) (m : ℝ) (p : E) :
    Monotone (fun r ↦ c * modelHamiltonian kind m r p) := by
  have hp0 : 0 ≤ ‖p‖ ^ m := Real.rpow_nonneg (norm_nonneg p) m
  cases kind with
  | gradPower => simpa [gradPowerHamiltonian_def] using monotone_const
  | negValueGrad q =>
    intro r₁ r₂ hr; simp only [modelHamiltonian_negValueGrad, negValueGradHamiltonian_def]
    linarith [mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_max_right r₁ 0) (max_le_max_right 0 hr) hc.1)
      (mul_nonneg (neg_nonneg.mpr hc.2) hp0)]
  | posValueGrad q =>
    intro r₁ r₂ hr; simp only [modelHamiltonian_posValueGrad, posValueGradHamiltonian_def]
    linarith [mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_max_right r₁ 0) (max_le_max_right 0 hr) hc.1) (mul_nonneg hc.2 hp0)]

/-- Compact-interval gradient growth bound `|c * modelHamiltonian kind m r p| ≤ C * (1 + ‖p‖ ^ m)`
under `IsProperModelCoeff kind c`. -/
theorem abs_mul_modelHamiltonian_le {E : Type*} [NormedAddCommGroup E] {kind : HamiltonianKind}
    {c : ℝ} (hc : IsProperModelCoeff kind c) (m a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc a b, ∀ p : E,
      |c * modelHamiltonian kind m r p| ≤ C * (1 + ‖p‖ ^ m) := by
  have hval : ∀ {q : ℝ}, 0 ≤ q → ∀ r ∈ Icc a b, ∀ p : E,
      |c| * ((max r 0) ^ q * ‖p‖ ^ m) ≤ |c| * (max b 0) ^ q * (1 + ‖p‖ ^ m) :=
    fun {q} hq r hr p ↦ by
      have hpow := Real.rpow_le_rpow (le_max_right r 0) (max_le_max_right 0 hr.2) hq
      nlinarith [abs_nonneg c, Real.rpow_nonneg (norm_nonneg p) m,
        Real.rpow_nonneg (le_max_right b 0) q, mul_le_mul hpow (le_add_of_nonneg_left zero_le_one)
          (Real.rpow_nonneg (norm_nonneg p) m) (Real.rpow_nonneg (le_max_right b 0) q)]
  cases kind with
  | gradPower =>
    refine ⟨|c|, abs_nonneg c, fun _ _ p ↦ ?_⟩
    simpa [gradPowerHamiltonian_def, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg p) m)] using
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (abs_nonneg c)
  | negValueGrad q =>
    refine ⟨|c| * (max b 0) ^ q,
      mul_nonneg (abs_nonneg c) (Real.rpow_nonneg (le_max_right b 0) q), fun r hr p ↦ ?_⟩
    simpa [negValueGradHamiltonian_def, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (le_max_right r 0) q),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg p) m), mul_assoc] using hval hc.1 r hr p
  | posValueGrad q =>
    refine ⟨|c| * (max b 0) ^ q,
      mul_nonneg (abs_nonneg c) (Real.rpow_nonneg (le_max_right b 0) q), fun r hr p ↦ ?_⟩
    simpa [posValueGradHamiltonian_def, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (le_max_right r 0) q),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg p) m), mul_assoc] using hval hc.1 r hr p

end ModelHamiltonianProperness

section ComparisonTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Quartic variable-doubling limit on a compact set `K` (`\label{proof_2}`). -/
private lemma doubling_penalized_subseq {K : Set E} (hK : IsCompact K) {u v : E → ℝ}
    (hu_usc : UpperSemicontinuousOn u K) (hv_lsc : LowerSemicontinuousOn v K)
    {z_star : E} (hz_star : z_star ∈ K) (hlt_star : v z_star < u z_star) :
    ∃ (xs ys : ℕ → E) (φ : ℕ → ℕ) (z₀ : E),
      StrictMono φ ∧ z₀ ∈ K ∧ v z₀ < u z₀ ∧
      (∀ k : ℕ, xs k ∈ K ∧ ys k ∈ K ∧ ∀ x ∈ K, ∀ y ∈ K,
        u x - v y - ‖x - y‖ ^ 4 / (4 * (1 / ((k : ℝ) + 1))) ≤
          u (xs k) - v (ys k) - ‖xs k - ys k‖ ^ 4 / (4 * (1 / ((k : ℝ) + 1)))) ∧
      Tendsto (fun j ↦ xs (φ j)) atTop (𝓝 z₀) ∧ Tendsto (fun j ↦ ys (φ j)) atTop (𝓝 z₀) ∧
      Tendsto (fun j ↦ u (xs (φ j))) atTop (𝓝 (u z₀)) ∧
      Tendsto (fun j ↦ v (ys (φ j))) atTop (𝓝 (v z₀)) := by
  have hK_ne : K.Nonempty := ⟨z_star, hz_star⟩
  have huv_usc : UpperSemicontinuousOn (fun x ↦ u x - v x) K := by
    simpa [sub_eq_add_neg] using hu_usc.add hv_lsc.neg
  obtain ⟨z_max, hz_max, hA_max⟩ := huv_usc.exists_isMaxOn hK_ne hK
  set A : ℝ := u z_max - v z_max
  have hA_pos : 0 < A := (sub_pos.mpr hlt_star).trans_le (hA_max hz_star)
  obtain ⟨x_top, _, hx_top⟩ := hu_usc.exists_isMaxOn hK_ne hK
  obtain ⟨y_bot, _, hy_bot⟩ := hv_lsc.exists_isMinOn hK_ne hK
  set M_u : ℝ := u x_top; set m_v : ℝ := v y_bot; set εs : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hu_fst : UpperSemicontinuousOn (fun q : E × E ↦ u q.1) (K ×ˢ K) := fun q hq c hc ↦ by
    obtain ⟨U, hU_open, hqU, hsub⟩ := mem_nhdsWithin.mp (hu_usc q.1 hq.1 c hc)
    exact mem_nhdsWithin.mpr ⟨Prod.fst ⁻¹' U, hU_open.preimage continuous_fst, hqU,
      fun _ hz ↦ hsub ⟨hz.1, hz.2.1⟩⟩
  have hv_snd : UpperSemicontinuousOn (fun q : E × E ↦ (-v) q.2) (K ×ˢ K) := fun q hq c hc ↦ by
    obtain ⟨V, hV_open, hqV, hsub⟩ := mem_nhdsWithin.mp (hv_lsc.neg q.2 hq.2 c hc)
    exact mem_nhdsWithin.mpr ⟨Prod.snd ⁻¹' V, hV_open.preimage continuous_snd, hqV,
      fun _ hz ↦ hsub ⟨hz.1, hz.2.2⟩⟩
  have hex_k : ∀ k : ℕ, ∃ p : E × E, p ∈ K ×ˢ K ∧ ∀ q ∈ K ×ˢ K,
      u q.1 - v q.2 - ‖q.1 - q.2‖ ^ 4 / (4 * εs k) ≤
        u p.1 - v p.2 - ‖p.1 - p.2‖ ^ 4 / (4 * εs k) := fun k ↦ by
    have husc_prod : UpperSemicontinuousOn
        (fun q : E × E ↦ u q.1 - v q.2 - ‖q.1 - q.2‖ ^ 4 / (4 * εs k)) (K ×ˢ K) := by
      have hpen : Continuous (fun q : E × E ↦ -(‖q.1 - q.2‖ ^ 4 / (4 * εs k))) :=
        (((continuous_fst.sub continuous_snd).norm.pow 4).div_const (4 * εs k)).neg
      simpa [sub_eq_add_neg] using (hu_fst.add hv_snd).add hpen.continuousOn.upperSemicontinuousOn
    obtain ⟨p, hp, hpmax⟩ := husc_prod.exists_isMaxOn (hK_ne.prod hK_ne) (hK.prod hK)
    exact ⟨p, hp, fun _ hq ↦ hpmax hq⟩
  choose ps hps_mem hps_max using hex_k
  set xs : ℕ → E := fun k ↦ (ps k).1; set ys : ℕ → E := fun k ↦ (ps k).2
  obtain ⟨⟨z₁, z₂⟩, hz_mem, φ, hφ_mono, hφ_lim⟩ := (hK.prod hK).tendsto_subseq hps_mem
  have hxs_lim : Tendsto (fun j ↦ xs (φ j)) atTop (𝓝 z₁) := (continuous_fst.tendsto _).comp hφ_lim
  have hys_lim : Tendsto (fun j ↦ ys (φ j)) atTop (𝓝 z₂) := (continuous_snd.tendsto _).comp hφ_lim
  have hA_le_k : ∀ k : ℕ, A ≤ u (xs k) - v (ys k) - ‖xs k - ys k‖ ^ 4 / (4 * εs k) := fun k ↦ by
    simpa [A, xs, ys] using hps_max k (z_max, z_max) ⟨hz_max, hz_max⟩
  have hnorm4_le : ∀ k : ℕ, ‖xs k - ys k‖ ^ 4 ≤ (M_u - m_v - A) * (4 * εs k) := fun k ↦ by
    have htop_k : u (xs k) ≤ M_u := hx_top (hps_mem k).1
    have hbot_k : m_v ≤ v (ys k) := hy_bot (hps_mem k).2
    exact (div_le_iff₀ (by dsimp [εs]; positivity : 0 < 4 * εs k)).mp (by linarith [hA_le_k k])
  have hlim_rhs : Tendsto (fun j ↦ (M_u - m_v - A) * (4 * εs (φ j))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun j ↦ εs (φ j)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    simpa using (h0.const_mul 4).const_mul (M_u - m_v - A)
  have hz_eq : z₁ = z₂ := sub_eq_zero.mp <| norm_eq_zero.mp <| eq_zero_of_pow_eq_zero <|
    tendsto_nhds_unique (((hxs_lim.sub hys_lim).norm).pow 4) <|
      squeeze_zero (fun _ ↦ pow_nonneg (norm_nonneg _) 4) (fun j ↦ hnorm4_le (φ j)) hlim_rhs
  subst hz_eq
  have hz₀_K : z₁ ∈ K := hz_mem.1
  have hxs_nhdsK : Tendsto (fun j ↦ xs (φ j)) atTop (𝓝[K] z₁) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxs_lim
      (.of_forall fun j ↦ (hps_mem (φ j)).1)
  have hys_nhdsK : Tendsto (fun j ↦ ys (φ j)) atTop (𝓝[K] z₁) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hys_lim
      (.of_forall fun j ↦ (hps_mem (φ j)).2)
  have hdiff_ge : ∀ j : ℕ, A ≤ u (xs (φ j)) - v (ys (φ j)) := fun j ↦ by
    linarith [hA_le_k (φ j),
      div_nonneg (pow_nonneg (norm_nonneg (xs (φ j) - ys (φ j))) 4)
        (by dsimp [εs]; positivity : 0 ≤ 4 * εs (φ j))]
  have hA_eq : u z₁ - v z₁ = A := by
    refine le_antisymm (hA_max hz₀_K) (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
    obtain ⟨j, hju, hjv⟩ :=
      ((hxs_nhdsK.eventually (hu_usc z₁ hz₀_K (u z₁ + δ / 2) (by linarith))).and
        (hys_nhdsK.eventually (hv_lsc z₁ hz₀_K (v z₁ - δ / 2) (by linarith)))).exists
    linarith [hdiff_ge j]
  have hu_lim : Tendsto (fun j ↦ u (xs (φ j))) atTop (𝓝 (u z₁)) :=
    tendsto_order.mpr ⟨fun a ha ↦ by
      filter_upwards [hys_nhdsK.eventually (hv_lsc z₁ hz₀_K (v z₁ - (u z₁ - a)) (by linarith))]
        with j hjv; linarith [hdiff_ge j, hA_eq],
      fun b hb ↦ hxs_nhdsK.eventually (hu_usc z₁ hz₀_K b hb)⟩
  have hv_lim : Tendsto (fun j ↦ v (ys (φ j))) atTop (𝓝 (v z₁)) :=
    tendsto_order.mpr ⟨fun a ha ↦ hys_nhdsK.eventually (hv_lsc z₁ hz₀_K a ha), fun b hb ↦ by
      filter_upwards [hxs_nhdsK.eventually (hu_usc z₁ hz₀_K (u z₁ + (b - v z₁)) (by linarith))]
        with j hju; linarith [hdiff_ge j, hA_eq]⟩
  exact ⟨xs, ys, φ, z₁, hφ_mono, hz₀_K, by linarith [hA_eq, hA_pos],
    fun k ↦ ⟨(hps_mem k).1, (hps_mem k).2, fun x hx y hy ↦ hps_max k (x, y) ⟨hx, hy⟩⟩,
    hxs_lim, hys_lim, hu_lim, hv_lim⟩

/-- Interior truncation and local Lipschitz regularity around a violation `z₀ ∈ Ω`. -/
private lemma local_lipschitz_around_violation {Ω : Set E} (hΩ : IsOpen Ω)
    {β m M_u m_v : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hm0 : 0 ≤ m) (hm_le : m ≤ 3 - β)
    {H₀ : E → ℝ → E → ℝ} {F₀ : E → ℝ → ℝ} {h₁ h₂ u v : E → ℝ}
    (hH₀_growth : ∀ K ⊆ Ω, IsCompact K → ∀ a b : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ K, ∀ r ∈ Icc a b, ∀ p : E, |H₀ x r p| ≤ C * (1 + ‖p‖ ^ m))
    (hF₀_cont : ContinuousOn (Function.uncurry F₀) (Ω ×ˢ Set.univ))
    (hh₁_cont : ContinuousOn h₁ Ω) (hh₂_cont : ContinuousOn h₂ Ω)
    (hu_top : ∀ x ∈ Ω, u x ≤ M_u) (hv_bot : ∀ x ∈ Ω, m_v ≤ v x)
    (hu_sub : IsFracInftySubsolOn Ω β (fun x r p ↦ H₀ x r p + F₀ x r + h₁ x) u)
    (hv_sup : IsFracInftySupersolOn Ω β (fun x r p ↦ H₀ x r p + F₀ x r + h₂ x) v)
    {z₀ : E} (hz₀ : z₀ ∈ Ω) (hlt : v z₀ < u z₀) :
    ∃ r > 0, ∃ L : ℝ≥0, ball z₀ r ⊆ Ω ∧
      LipschitzOnWith L u (ball z₀ r) ∧ LipschitzOnWith L v (ball z₀ r) := by
  obtain ⟨R₀, hR₀, hB₀⟩ := Metric.isOpen_iff.mp hΩ z₀ hz₀
  set R : ℝ := R₀ / 2; have hR : 0 < R := half_pos hR₀
  have hKB_sub : closedBall z₀ R ⊆ Ω := (closedBall_subset_ball (half_lt_self hR₀)).trans hB₀
  have hB_sub : ball z₀ R ⊆ Ω := ball_subset_closedBall.trans hKB_sub
  set K_u : ℝ := m_v - 1; set K_v : ℝ := M_u + 1
  have hKu_lt : K_u < u z₀ := by linarith [hv_bot z₀ hz₀]
  have hKv_gt : v z₀ < K_v := by linarith [hu_top z₀ hz₀]
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    hH₀_growth (closedBall z₀ R) hKB_sub (isCompact_closedBall z₀ R) K_u K_v
  set K_rect : Set (E × ℝ) := closedBall z₀ R ×ˢ Icc K_u K_v
  have hK_rect_sub : K_rect ⊆ Ω ×ˢ Set.univ := fun _ hq ↦ ⟨hKB_sub hq.1, mem_univ _⟩
  obtain ⟨B₁, hB₁⟩ := ((isCompact_closedBall z₀ R).prod isCompact_Icc).bddAbove_image <|
    ((hF₀_cont.mono hK_rect_sub).add (hh₁_cont.comp continuous_fst.continuousOn
      fun _ hq ↦ hKB_sub hq.1)).abs
  obtain ⟨B₂, hB₂⟩ := ((isCompact_closedBall z₀ R).prod isCompact_Icc).bddAbove_image <|
    ((hF₀_cont.mono hK_rect_sub).add (hh₂_cont.comp continuous_fst.continuousOn
      fun _ hq ↦ hKB_sub hq.1)).abs
  set B : ℝ := max 0 (max B₁ B₂); set C₂ : ℝ := C₁ + B
  have hC₂0 : 0 ≤ C₂ := add_nonneg hC₁0 (le_max_left _ _)
  set uT : E → ℝ := fun x ↦ max (u x) K_u; set vT : E → ℝ := fun x ↦ min (v x) K_v
  have hu_ball := hu_sub.mono isOpen_ball hB_sub; have hv_ball := hv_sup.mono isOpen_ball hB_sub
  have huT_sub : IsFracInftySubsolOn (ball z₀ R) β (fun _ _ p ↦ -(C₁ * ‖p‖ ^ m + 1 * C₂)) uT := by
    simpa only [one_mul] using isFracInftySubsolOn_max_const isOpen_ball hC₁0 hC₂0
      (isFracInftySubsolOn_iff.mp hu_ball).1 fun x hx hKu_x φ hφ hst ↦ by
        have hux : u x ∈ Icc K_u K_v := ⟨hKu_x.le, (hu_top x (hB_sub hx)).trans (by linarith)⟩
        have hH := abs_le.mp (hC₁ x (ball_subset_closedBall hx) (u x) hux (∇ φ x))
        have hF := abs_le.mp ((hB₁ ⟨(x, u x), ⟨ball_subset_closedBall hx, hux⟩, rfl⟩).trans
          ((le_max_left B₁ B₂).trans (le_max_right 0 _)))
        have hjet := (isFracInftySubsolOn_iff.mp hu_ball).2 x hx φ hφ hst
        rw [mul_add, mul_one] at hH
        simp only [Pi.add_apply, Function.uncurry_apply_pair, Function.comp_apply] at hF
        dsimp only [C₂, B]; linarith
  have hvT_sup : IsFracInftySupersolOn (ball z₀ R) β (fun _ _ p ↦ C₁ * ‖p‖ ^ m + 1 * C₂) vT := by
    simpa only [one_mul] using isFracInftySupersolOn_min_const isOpen_ball hC₁0 hC₂0
      (isFracInftySupersolOn_iff.mp hv_ball).1 fun x hx hKv_x φ hφ hst ↦ by
        have hvx : v x ∈ Icc K_u K_v := ⟨by linarith [hv_bot x (hB_sub hx)], hKv_x.le⟩
        have hH := abs_le.mp (hC₁ x (ball_subset_closedBall hx) (v x) hvx (∇ φ x))
        have hF := abs_le.mp ((hB₂ ⟨(x, v x), ⟨ball_subset_closedBall hx, hvx⟩, rfl⟩).trans
          ((le_max_right B₁ B₂).trans (le_max_right 0 _)))
        have hjet := (isFracInftySupersolOn_iff.mp hv_ball).2 x hx φ hφ hst
        rw [mul_add, mul_one] at hH
        simp only [Pi.add_apply, Function.uncurry_apply_pair, Function.comp_apply] at hF
        dsimp only [C₂, B]; linarith
  set M₀ : ℝ := max |K_u| |K_v| + 1; have hM₀_pos : 0 < M₀ := by positivity
  have hKu_le_Kv : K_u ≤ K_v := hKu_lt.le.trans ((hu_top z₀ hz₀).trans (by linarith))
  obtain ⟨L₁, hLip₁⟩ := lipschitzOnWith_closedBall_of_fracInftySubsolOn hβ0 hβ2 hC₁0 zero_le_one
    hm0 hm_le hC₂0 hM₀_pos (fun x hx ↦ abs_le.mpr
      ⟨by linarith [le_max_right (u x) K_u, neg_abs_le K_u, le_max_left |K_u| |K_v|],
       by linarith [max_le ((hu_top x (hB_sub hx)).trans (by linarith : M_u ≤ K_v)) hKu_le_Kv,
         le_abs_self K_v, le_max_right |K_u| |K_v|]⟩)
    (f := fun _ _ ↦ C₂) (fun _ _ ↦ le_rfl) huT_sub (half_lt_self hR) Subset.rfl
  obtain ⟨L₂, hLip₂⟩ := lipschitzOnWith_closedBall_of_fracInftySupersolOn hβ0 hβ2 hC₁0 zero_le_one
    hm0 hm_le hC₂0 hM₀_pos (fun x hx ↦ abs_le.mpr
      ⟨by linarith [le_min (by linarith [hv_bot x (hB_sub hx)] : K_u ≤ v x) hKu_le_Kv,
         neg_abs_le K_u, le_max_left |K_u| |K_v|],
       by linarith [min_le_right (v x) K_v, le_abs_self K_v, le_max_right |K_u| |K_v|]⟩)
    (f := fun _ _ ↦ C₂) (fun _ _ ↦ le_rfl) hvT_sup (half_lt_self hR) Subset.rfl
  obtain ⟨r₁, hr₁, hball_eq⟩ := Metric.eventually_nhds_iff.mp <|
    ((hLip₁.continuousOn.continuousAt (closedBall_mem_nhds z₀ (half_pos hR))).eventually
      (Ioi_mem_nhds (hKu_lt.trans_le (le_max_left _ _)))).and
      ((hLip₂.continuousOn.continuousAt (closedBall_mem_nhds z₀ (half_pos hR))).eventually
        (Iio_mem_nhds ((min_le_left _ _).trans_lt hKv_gt)))
  set r : ℝ := min (R / 2) r₁; have hr : 0 < r := lt_min (half_pos hR) hr₁
  have hr_sub_cb : ball z₀ r ⊆ closedBall z₀ (R / 2) :=
    (ball_subset_ball (min_le_left _ _)).trans ball_subset_closedBall
  have hu_eq : EqOn uT u (ball z₀ r) := fun x hx ↦ max_eq_left <| by
    have hgt : K_u < max (u x) K_u :=
      (hball_eq (lt_of_lt_of_le (mem_ball.mp hx) (min_le_right _ _))).1
    by_contra h; push Not at h; rw [max_eq_right h.le] at hgt; exact hgt.false
  have hv_eq : EqOn vT v (ball z₀ r) := fun x hx ↦ min_eq_left <| by
    have hlt' : min (v x) K_v < K_v :=
      (hball_eq (lt_of_lt_of_le (mem_ball.mp hx) (min_le_right _ _))).2
    by_contra h; push Not at h; rw [min_eq_right h.le] at hlt'; exact hlt'.false
  exact ⟨r, hr, max L₁ L₂,
    (hr_sub_cb.trans (closedBall_subset_ball (half_lt_self hR))).trans hB_sub,
    fun x hx y hy ↦ by
      rw [← hu_eq hx, ← hu_eq hy]
      exact ((hLip₁.mono hr_sub_cb).weaken (le_max_left _ _)) hx hy,
    fun x hx y hy ↦ by
      rw [← hv_eq hx, ← hv_eq hy]
      exact ((hLip₂.mono hr_sub_cb).weaken (le_max_right _ _)) hx hy⟩

/-- **General Fractional $\infty$-Laplacian Comparison Principle**: on a bounded open set
`Ω ⊆ E` (`0 ≤ β ≤ 2`, `0 ≤ m ≤ 3 - β`), let `u` be an upper semicontinuous viscosity subsolution
of $\Delta_\infty^\beta u \ge H_0(x, u, \nabla u) + F_0(x, u) + h_1(x)$ and `v` a lower
semicontinuous viscosity supersolution of $\Delta_\infty^\beta v \le H_0(x, v, \nabla v) +
F_0(x, v) + h_2(x)$ with `u ≤ v` on `frontier Ω`. If `r ↦ H₀ x r p` is nondecreasing, `H₀` has
order-`m` gradient growth on compact subsets of `Ω`, and `F₀ z₀ (v z₀) + h₂ z₀ < F₀ z₀ (u z₀) +
h₁ z₀` at any interior point `z₀ ∈ Ω` with `v z₀ < u z₀`, then `u ≤ v` throughout `closure Ω`. -/
theorem comparison_fracInfty_general {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    {β m : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hm0 : 0 ≤ m) (hm_le : m ≤ 3 - β)
    {H₀ : E → ℝ → E → ℝ} {F₀ : E → ℝ → ℝ} {h₁ h₂ u v : E → ℝ}
    (hH₀_cont : ContinuousOn (fun q : E × ℝ × E ↦ H₀ q.1 q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ Set.univ))
    (hH₀_growth : ∀ K ⊆ Ω, IsCompact K → ∀ a b : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ K, ∀ r ∈ Icc a b, ∀ p : E, |H₀ x r p| ≤ C * (1 + ‖p‖ ^ m))
    (hH₀_mono : ∀ x ∈ Ω, ∀ p : E, Monotone (fun r ↦ H₀ x r p))
    (hF₀_cont : ContinuousOn (Function.uncurry F₀) (Ω ×ˢ Set.univ))
    (hh₁_cont : ContinuousOn h₁ Ω) (hh₂_cont : ContinuousOn h₂ Ω)
    (hu_usc : UpperSemicontinuousOn u (closure Ω))
    (hv_lsc : LowerSemicontinuousOn v (closure Ω))
    (hu_sub : IsFracInftySubsolOn Ω β (fun x r p ↦ H₀ x r p + F₀ x r + h₁ x) u)
    (hv_sup : IsFracInftySupersolOn Ω β (fun x r p ↦ H₀ x r p + F₀ x r + h₂ x) v)
    (hbdry : ∀ x ∈ frontier Ω, u x ≤ v x)
    (hgap : ∀ z₀ ∈ Ω, v z₀ < u z₀ → F₀ z₀ (v z₀) + h₂ z₀ < F₀ z₀ (u z₀) + h₁ z₀) :
    ∀ x ∈ closure Ω, u x ≤ v x := by
  by_contra hnot; push Not at hnot; rcases hnot with ⟨z_star, hz_star, hlt_star⟩
  obtain ⟨xs, ys, φ, z₀, hφ_mono, hz₀_cl, hvz₀_lt, hmax_k, hxs_lim, hys_lim, hu_lim, hv_lim⟩ :=
    doubling_penalized_subseq hΩ_bdd.isCompact_closure hu_usc hv_lsc hz_star hlt_star
  have hz₀_Ω : z₀ ∈ Ω := by
    by_contra hz₀_not
    linarith [hbdry z₀ (by rw [frontier, hΩ_open.interior_eq]; exact ⟨hz₀_cl, hz₀_not⟩)]
  obtain ⟨x_top, _, hx_top⟩ := hu_usc.exists_isMaxOn ⟨z₀, hz₀_cl⟩ hΩ_bdd.isCompact_closure
  obtain ⟨y_bot, _, hy_bot⟩ := hv_lsc.exists_isMinOn ⟨z₀, hz₀_cl⟩ hΩ_bdd.isCompact_closure
  obtain ⟨r, hr, L, hball_Ω, hLip_u, hLip_v⟩ := local_lipschitz_around_violation hΩ_open hβ0 hβ2
    hm0 hm_le hH₀_growth hF₀_cont hh₁_cont hh₂_cont
    (fun x hx ↦ hx_top (subset_closure hx)) (fun x hx ↦ hy_bot (subset_closure hx))
    hu_sub hv_sup hz₀_Ω hvz₀_lt
  obtain ⟨J, hJ⟩ := eventually_atTop.mp <|
    (hxs_lim.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))).and
      (hys_lim.eventually (isOpen_ball.mem_nhds (mem_ball_self hr)))
  set idx : ℕ → ℕ := fun j ↦ φ (j + J)
  set xj : ℕ → E := fun j ↦ xs (idx j); set yj : ℕ → E := fun j ↦ ys (idx j)
  set εj : ℕ → ℝ := fun j ↦ 1 / ((idx j : ℝ) + 1)
  set ηj : ℕ → E := fun j ↦ (‖xj j - yj j‖ ^ 2 / εj j) • (xj j - yj j)
  have hεj_pos : ∀ j : ℕ, 0 < εj j := fun _ ↦ by dsimp [εj]; positivity
  have hxj_ball : ∀ j : ℕ, xj j ∈ ball z₀ r := fun j ↦ (hJ (j + J) (Nat.le_add_left J j)).1
  have hyj_ball : ∀ j : ℕ, yj j ∈ ball z₀ r := fun j ↦ (hJ (j + J) (Nat.le_add_left J j)).2
  have hηj_bdd : ∀ j : ℕ, ηj j ∈ closedBall (0 : E) (4 * (L : ℝ)) := fun j ↦ by
    rw [mem_closedBall, dist_zero_right]
    by_cases hxy : xj j = yj j
    · simp [ηj, hxy]
    · have hdn_pos : 0 < ‖xj j - yj j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hm := (hmax_k (idx j)).2.2 (xj j) (hmax_k (idx j)).1 (xj j) (hmax_k (idx j)).1
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, sub_zero] at hm
      have hlip := lipschitzOnWith_iff_dist_le_mul.mp hLip_v (xj j) (hxj_ball j) (yj j) (hyj_ball j)
      rw [Real.dist_eq, dist_eq_norm] at hlip
      change u (xj j) - v (xj j) ≤
        u (xj j) - v (yj j) - ‖xj j - yj j‖ ^ 4 / (4 * εj j) at hm
      have h4_le : ‖xj j - yj j‖ ^ 3 * ‖xj j - yj j‖ ≤
          (4 * εj j * (L : ℝ)) * ‖xj j - yj j‖ := by
        have h1 : ‖xj j - yj j‖ ^ 4 ≤ (v (xj j) - v (yj j)) * (4 * εj j) :=
          (div_le_iff₀ (by positivity : 0 < 4 * εj j)).mp (by linarith)
        have h2 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hlip)
          (by positivity : 0 ≤ 4 * εj j)
        nlinarith [show ‖xj j - yj j‖ ^ 4 = ‖xj j - yj j‖ ^ 3 * ‖xj j - yj j‖ by ring]
      have hcube : ‖xj j - yj j‖ ^ 3 ≤ 4 * εj j * (L : ℝ) :=
        le_of_mul_le_mul_right h4_le hdn_pos
      dsimp [ηj]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hεj_pos j).le)]
      calc (‖xj j - yj j‖ ^ 2 / εj j) * ‖xj j - yj j‖ = ‖xj j - yj j‖ ^ 3 / εj j := by ring
        _ ≤ (4 * εj j * (L : ℝ)) / εj j := div_le_div_of_nonneg_right hcube (hεj_pos j).le
        _ = 4 * (L : ℝ) := by field_simp [(hεj_pos j).ne']
  have hF' : ContinuousOn (fun q : E × ℝ × E ↦ F₀ q.1 q.2.1) (Ω ×ˢ Set.univ ×ˢ Set.univ) :=
    hF₀_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
      fun _ hq ↦ ⟨hq.1, mem_univ _⟩
  have hG₁_cont : ContinuousOn (fun q : E × ℝ × E ↦ H₀ q.1 q.2.1 q.2.2 + F₀ q.1 q.2.1 + h₁ q.1)
      (Ω ×ˢ Set.univ ×ˢ Set.univ) :=
    (hH₀_cont.add hF').add (hh₁_cont.comp continuous_fst.continuousOn fun _ hq ↦ hq.1)
  have hG₂_cont : ContinuousOn (fun q : E × ℝ × E ↦ H₀ q.1 q.2.1 q.2.2 + F₀ q.1 q.2.1 + h₂ q.1)
      (Ω ×ˢ Set.univ ×ˢ Set.univ) :=
    (hH₀_cont.add hF').add (hh₂_cont.comp continuous_fst.continuousOn fun _ hq ↦ hq.1)
  have hstep : ∀ j : ℕ, H₀ (xj j) (u (xj j)) (ηj j) + F₀ (xj j) (u (xj j)) + h₁ (xj j) ≤
      H₀ (yj j) (v (yj j)) (ηj j) + F₀ (yj j) (v (yj j)) + h₂ (yj j) := fun j ↦ by
    obtain ⟨X, Y, hX, hY, hjet_le⟩ := quartic_doubling_closedSemijet isOpen_ball
      hLip_u.continuousOn hLip_v.continuousOn (hεj_pos j) β (hxj_ball j) (hyj_ball j)
      fun x hx y hy ↦ (hmax_k (idx j)).2.2 x (subset_closure (hball_Ω hx)) y
        (subset_closure (hball_Ω hy))
    exact (((isFracInftySubsolOn_iff_closedUpperSemijet hβ2 hG₁_cont).mp hu_sub).2 (xj j)
        (hball_Ω (hxj_ball j)) (ηj j) X
        (closedUpperSemijet_mono_open isOpen_ball hΩ_open hball_Ω hX)).trans <|
      hjet_le.trans <| ((isFracInftySupersolOn_iff_closedLowerSemijet hβ2 hG₂_cont).mp hv_sup).2
        (yj j) (hball_Ω (hyj_ball j)) (ηj j) Y
        (closedLowerSemijet_mono_open isOpen_ball hΩ_open hball_Ω hY)
  obtain ⟨η₀, _, ψ, hψ_mono, hη_lim⟩ :=
    (isCompact_closedBall (0 : E) (4 * (L : ℝ))).tendsto_subseq hηj_bdd
  have hsh_lim : Tendsto (fun i : ℕ ↦ ψ i + J) atTop atTop :=
    (tendsto_add_atTop_nat J).comp hψ_mono.tendsto_atTop
  have hlim_le := le_of_tendsto_of_tendsto
    ((hG₁_cont (z₀, u z₀, η₀) ⟨hz₀_Ω, mem_univ _, mem_univ _⟩).tendsto.comp <|
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hxs_lim.comp hsh_lim).prodMk_nhds ((hu_lim.comp hsh_lim).prodMk_nhds hη_lim))
        (.of_forall fun i ↦ ⟨hball_Ω (hxj_ball (ψ i)), mem_univ _, mem_univ _⟩))
    ((hG₂_cont (z₀, v z₀, η₀) ⟨hz₀_Ω, mem_univ _, mem_univ _⟩).tendsto.comp <|
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hys_lim.comp hsh_lim).prodMk_nhds ((hv_lim.comp hsh_lim).prodMk_nhds hη_lim))
        (.of_forall fun i ↦ ⟨hball_Ω (hyj_ball (ψ i)), mem_univ _, mem_univ _⟩))
    (.of_forall fun i ↦ hstep (ψ i))
  linarith [hH₀_mono z₀ hz₀_Ω η₀ hvz₀_lt.le, hgap z₀ hz₀_Ω hvz₀_lt]

/-- Comparison principle under strict forcing `h₂ < h₁` for an admissible $u$-independent
Hamiltonian `IsAdmissibleHamiltonian Ω β m H` (`0 ≤ β ≤ 2`, `0 < lam`). -/
theorem comparison_of_strict_forcing_admissible {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : IsBounded Ω) {β m lam : ℝ} {H : E → E → ℝ} {f : ℝ → ℝ → ℝ}
    {h₁ h₂ u v : E → ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hlam : 0 < lam)
    (hH : IsAdmissibleHamiltonian Ω β m H)
    (hf_cont : ContinuousOn (fun q : E × ℝ ↦ f ‖q.1‖ q.2) (Ω ×ˢ Set.univ))
    (hf_mono : ∀ x ∈ Ω, Monotone (f ‖x‖)) (hh₁_cont : ContinuousOn h₁ Ω)
    (hh₂_cont : ContinuousOn h₂ Ω) (hh_lt : ∀ x ∈ Ω, h₂ x < h₁ x)
    (hu_usc : UpperSemicontinuousOn u (closure Ω)) (hv_lsc : LowerSemicontinuousOn v (closure Ω))
    (hu_sub : IsFracInftySubsolOn Ω β (fun x r p ↦ H x p + lam * f ‖x‖ r + h₁ x) u)
    (hv_sup : IsFracInftySupersolOn Ω β (fun x r p ↦ H x p + lam * f ‖x‖ r + h₂ x) v)
    (hbdry : ∀ x ∈ frontier Ω, u x ≤ v x) : ∀ x ∈ closure Ω, u x ≤ v x := by
  rcases isAdmissibleHamiltonian_iff.mp hH with ⟨hH_cont, ⟨hm0, hm_lt⟩, ⟨C, hC0, hC⟩, _⟩
  exact comparison_fracInfty_general hΩ_open hΩ_bdd hβ0 hβ2 hm0 hm_lt.le
    (H₀ := fun x _ p ↦ H x p) (F₀ := fun x r ↦ lam * f ‖x‖ r)
    (hH_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
      fun _ hq ↦ ⟨subset_closure hq.1, mem_univ _⟩)
    (fun _ hK _ _ _ ↦ ⟨C, hC0, fun x hx _ _ p ↦ hC x (subset_closure (hK hx)) p⟩)
    (fun _ _ _ ↦ monotone_const) (continuousOn_const.mul hf_cont) hh₁_cont hh₂_cont
    hu_usc hv_lsc hu_sub hv_sup hbdry fun z₀ hz₀ hlt ↦ by
      linarith [mul_le_mul_of_nonneg_left (hf_mono z₀ hz₀ hlt.le) hlam.le, hh_lt z₀ hz₀]

/-- **Comparison Principle for the Model Hamiltonians (`\label{Comp.Prin}`)**: on a bounded open
set `Ω ⊆ E` (`0 ≤ β ≤ 2`, `0 ≤ m < 3 - β`, `0 < lam`) under `IsProperModelCoeff kind c`, strict
forcing `h₂ < h₁` on `Ω` and `u ≤ v` on `frontier Ω` imply `u ≤ v` on `closure Ω`. -/
theorem comparison_of_strict_forcing {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    {kind : HamiltonianKind} {β c m lam : ℝ} (hc : IsProperModelCoeff kind c)
    (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hm0 : 0 ≤ m) (hm_lt : m < 3 - β) (hlam : 0 < lam)
    {f : ℝ → ℝ → ℝ} {h₁ h₂ u v : E → ℝ}
    (hf_cont : ContinuousOn (fun q : E × ℝ ↦ f ‖q.1‖ q.2) (Ω ×ˢ Set.univ))
    (hf_mono : ∀ x ∈ Ω, Monotone (f ‖x‖)) (hh₁_cont : ContinuousOn h₁ Ω)
    (hh₂_cont : ContinuousOn h₂ Ω) (hh_lt : ∀ x ∈ Ω, h₂ x < h₁ x)
    (hu_usc : UpperSemicontinuousOn u (closure Ω)) (hv_lsc : LowerSemicontinuousOn v (closure Ω))
    (hu_sub : IsFracInftySubsolOn Ω β
      (fun x r p ↦ c * modelHamiltonian kind m r p + lam * f ‖x‖ r + h₁ x) u)
    (hv_sup : IsFracInftySupersolOn Ω β
      (fun x r p ↦ c * modelHamiltonian kind m r p + lam * f ‖x‖ r + h₂ x) v)
    (hbdry : ∀ x ∈ frontier Ω, u x ≤ v x) : ∀ x ∈ closure Ω, u x ≤ v x :=
  comparison_fracInfty_general hΩ_open hΩ_bdd hβ0 hβ2 hm0 hm_lt.le
    (H₀ := fun _ r p ↦ c * modelHamiltonian kind m r p) (F₀ := fun x r ↦ lam * f ‖x‖ r)
    (((continuous_mul_modelHamiltonian hc hm0).comp continuous_snd).continuousOn)
    (fun _ _ _ a b ↦ let ⟨C, hC0, hC⟩ := abs_mul_modelHamiltonian_le (E := E) hc m a b
      ⟨C, hC0, fun _ _ r hr p ↦ hC r hr p⟩)
    (fun _ _ p ↦ monotone_mul_modelHamiltonian hc m p)
    (continuousOn_const.mul hf_cont) hh₁_cont hh₂_cont hu_usc hv_lsc hu_sub hv_sup hbdry
    fun z₀ hz₀ hlt ↦ by
      linarith [mul_le_mul_of_nonneg_left (hf_mono z₀ hz₀ hlt.le) hlam.le, hh_lt z₀ hz₀]

/-- **Ordered-Forcing Comparison Principle on Nonnegative Supersolutions**: on a bounded open set
`Ω ⊆ E` (`0 ≤ β ≤ 2`, `0 ≤ m < 3 - β`) under `IsProperModelCoeff kind c`, if `F₀ x` is strictly
increasing on `[0, ∞)`, `h₂ ≤ h₁` and `0 ≤ v` on `Ω`, and `u ≤ v` on `frontier Ω`, then `u ≤ v` on
`closure Ω`. -/
theorem comparison_of_strictMonoOn_nonneg {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    {kind : HamiltonianKind} {β c m : ℝ} (hc : IsProperModelCoeff kind c)
    (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2) (hm0 : 0 ≤ m) (hm_lt : m < 3 - β)
    {F₀ : E → ℝ → ℝ} {h₁ h₂ u v : E → ℝ}
    (hF₀_cont : ContinuousOn (Function.uncurry F₀) (Ω ×ˢ Set.univ))
    (hF₀_strict : ∀ x ∈ Ω, StrictMonoOn (F₀ x) (Ici 0)) (hh₁_cont : ContinuousOn h₁ Ω)
    (hh₂_cont : ContinuousOn h₂ Ω) (hh_le : ∀ x ∈ Ω, h₂ x ≤ h₁ x)
    (hu_usc : UpperSemicontinuousOn u (closure Ω)) (hv_lsc : LowerSemicontinuousOn v (closure Ω))
    (hu_sub : IsFracInftySubsolOn Ω β
      (fun x r p ↦ c * modelHamiltonian kind m r p + F₀ x r + h₁ x) u)
    (hv_sup : IsFracInftySupersolOn Ω β
      (fun x r p ↦ c * modelHamiltonian kind m r p + F₀ x r + h₂ x) v)
    (hv_nonneg : ∀ x ∈ Ω, 0 ≤ v x) (hbdry : ∀ x ∈ frontier Ω, u x ≤ v x) :
    ∀ x ∈ closure Ω, u x ≤ v x :=
  comparison_fracInfty_general hΩ_open hΩ_bdd hβ0 hβ2 hm0 hm_lt.le
    (H₀ := fun _ r p ↦ c * modelHamiltonian kind m r p) (F₀ := F₀)
    (((continuous_mul_modelHamiltonian hc hm0).comp continuous_snd).continuousOn)
    (fun _ _ _ a b ↦ let ⟨C, hC0, hC⟩ := abs_mul_modelHamiltonian_le (E := E) hc m a b
      ⟨C, hC0, fun _ _ r hr p ↦ hC r hr p⟩)
    (fun _ _ p ↦ monotone_mul_modelHamiltonian hc m p)
    hF₀_cont hh₁_cont hh₂_cont hu_usc hv_lsc hu_sub hv_sup hbdry fun z₀ hz₀ hlt ↦ by
      have hv0 : v z₀ ∈ Ici (0 : ℝ) := hv_nonneg z₀ hz₀
      linarith [hF₀_strict z₀ hz₀ hv0 (hv0.trans hlt.le) hlt, hh_le z₀ hz₀]

end ComparisonTheorems
end ComparisonPrinciple

/-! ### Section 4: Non-Vacuity Witness on the Euclidean Plane -/
section Witnesses

/-- Non-vacuity witness on `ball 0 1 ⊆ EuclideanSpace ℝ (Fin 2)` instantiating both
`comparison_of_strict_forcing` and `comparison_of_strictMonoOn_nonneg` for non-constant radial
sub- and supersolutions with `β = 1`, `m = 1`, and `.posValueGrad 1`. -/
theorem witness_comparison_euclideanPlane :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - 1 / 2
    let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - (1 / 2 : ℝ) * ‖x‖ ^ 2
    IsFracInftySubsolOn Ω 1
      (fun _ r p ↦ 1 * modelHamiltonian (.posValueGrad 1) 1 r p + 1 * max r 0 + 0) u ∧
    IsFracInftySupersolOn Ω 1
      (fun _ r p ↦ 1 * modelHamiltonian (.posValueGrad 1) 1 r p + 1 * max r 0 + (-1 / 4 : ℝ)) v ∧
    IsFracInftySubsolOn Ω 1
      (fun _ r p ↦ 1 * modelHamiltonian (.posValueGrad 1) 1 r p + r + 0) u ∧
    (∀ x ∈ closure Ω, u x ≤ v x) := by
  intro Ω u v
  set φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hφ₀_eq : φ₀ = fun x ↦ (1 / 2 : ℝ) * ⟪x, x⟫_ℝ := by ext x; simp [φ₀]
  have hφ₀_cd : ContDiff ℝ ⊤ φ₀ := by
    rw [hφ₀_eq]; exact contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)
  have hφ₀_grad : ∀ x, ∇ φ₀ x = x := fun x ↦ by
    have hfd : HasFDerivAt φ₀ (innerSL ℝ x) x := by
      rw [hφ₀_eq]
      exact (((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ)).congr_fderiv
        (ContinuousLinearMap.ext fun y ↦ by
          simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, id_eq,
            smul_eq_mul, real_inner_comm y x]; ring)
    exact (hasGradientAt_iff_hasFDerivAt.mpr
      (hfd.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp))).gradient
  have hu_cd : ContDiff ℝ ⊤ u := hφ₀_cd.sub contDiff_const
  have hv_cd : ContDiff ℝ ⊤ v := contDiff_const.sub hφ₀_cd
  have hu_grad : ∀ x, ∇ u x = x := fun x ↦ by
    have h1 : ∇ (fun y ↦ φ₀ y + (-1 / 2 : ℝ)) x = ∇ φ₀ x := by simp [gradient, fderiv_add_const]
    rw [show u = fun y ↦ φ₀ y + (-1 / 2 : ℝ) by ext y; dsimp [u, φ₀]; ring, h1, hφ₀_grad x]
  have hv_grad : ∀ x, ∇ v x = -x := fun x ↦ by
    have h1 : ∇ (fun y ↦ -φ₀ y + 1) x = -∇ φ₀ x := by simp [gradient, fderiv_add_const]
    rw [show v = fun y ↦ -φ₀ y + 1 by ext y; dsimp [v, φ₀]; ring, h1, hφ₀_grad x]
  have hu_hess : ∀ x, TauCeti.hessianOperator u x = ContinuousLinearMap.id ℝ _ := fun x ↦ by
    rw [← TauCeti.fderiv_gradient, show ∇ u = fun y ↦ y from funext hu_grad]; exact fderiv_fun_id
  have hv_hess : ∀ x, TauCeti.hessianOperator v x = -ContinuousLinearMap.id ℝ _ := fun x ↦ by
    rw [← TauCeti.fderiv_gradient, show ∇ v = -(fun y ↦ y) from funext hv_grad, fderiv_neg,
      fderiv_fun_id]
  have hu_jet : ∀ x, 0 ≤ fracInftyUpperJet 1 (∇ u x) (TauCeti.hessianOperator u x) := fun x ↦ by
    rw [hu_grad x, hu_hess x, fracInftyUpperJet_eq_fracInftyJet_of_ne (by norm_num),
      fracInftyJet_def, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (sq_nonneg ‖x‖)
  have hv_jet : ∀ x, fracInftyLowerJet 1 (∇ v x) (TauCeti.hessianOperator v x) ≤ 0 := fun x ↦ by
    rw [hv_grad x, hv_hess x, fracInftyLowerJet_eq_fracInftyJet_of_ne (by norm_num),
      fracInftyJet_def, norm_neg, neg_apply, ContinuousLinearMap.id_apply,
      neg_neg, inner_neg_right, real_inner_self_eq_norm_sq, mul_neg, neg_nonpos]
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (sq_nonneg ‖x‖)
  have hprop : IsProperModelCoeff (.posValueGrad 1) 1 := ⟨zero_le_one, zero_le_one⟩
  have hu_le0 : ∀ x ∈ Ω, u x ≤ 0 := fun x hx ↦ by
    have hx1 : ‖x‖ < 1 := by simpa [Ω, mem_ball, dist_zero_right] using hx
    dsimp [u]; nlinarith [norm_nonneg x]
  have hv_ge : ∀ x ∈ Ω, (1 / 2 : ℝ) ≤ v x := fun x hx ↦ by
    have hx1 : ‖x‖ < 1 := by simpa [Ω, mem_ball, dist_zero_right] using hx
    dsimp [v]; nlinarith [norm_nonneg x]
  have hu_sub : IsFracInftySubsolOn Ω 1
      (fun _ r p ↦ 1 * modelHamiltonian (.posValueGrad 1) 1 r p + 1 * max r 0 + 0) u :=
    isFracInftySubsolOn_of_contDiffOn isOpen_ball (hu_cd.contDiffOn.of_le (by simp)) fun x hx ↦ by
      simp only [modelHamiltonian_posValueGrad, posValueGradHamiltonian_def,
        max_eq_right (hu_le0 x hx), Real.zero_rpow one_ne_zero, zero_mul, mul_zero, add_zero]
      exact hu_jet x
  have hv_sup : IsFracInftySupersolOn Ω 1
      (fun _ r p ↦ 1 * modelHamiltonian (.posValueGrad 1) 1 r p + 1 * max r 0 + (-1 / 4 : ℝ)) v :=
    isFracInftySupersolOn_of_contDiffOn isOpen_ball (hv_cd.contDiffOn.of_le (by simp)) fun x hx ↦ by
      have hmod := nonneg_mul_modelHamiltonian hprop (fun h ↦ by cases h) 1 (v x) (∇ v x)
      have hvx := hv_ge x hx
      rw [one_mul, max_eq_left (by linarith)]; exact (hv_jet x).trans (by linarith)
  have hu_sub_lin : IsFracInftySubsolOn Ω 1
      (fun _ r p ↦ 1 * modelHamiltonian (.posValueGrad 1) 1 r p + r + 0) u :=
    isFracInftySubsolOn_of_contDiffOn isOpen_ball (hu_cd.contDiffOn.of_le (by simp)) fun x hx ↦ by
      simp only [modelHamiltonian_posValueGrad, posValueGradHamiltonian_def,
        max_eq_right (hu_le0 x hx), Real.zero_rpow one_ne_zero, zero_mul, mul_zero, zero_add,
        add_zero]
      exact (hu_le0 x hx).trans (hu_jet x)
  have hbdry : ∀ x ∈ frontier Ω, u x ≤ v x := fun x hx ↦ by
    have hx1 : ‖x‖ ≤ 1 := by
      simpa [mem_closedBall, dist_zero_right] using
        (frontier_subset_closure.trans closure_ball_subset_closedBall) hx
    dsimp [u, v]; nlinarith [norm_nonneg x]
  have hcomp_mono : ∀ x ∈ closure Ω, u x ≤ v x :=
    comparison_of_strictMonoOn_nonneg isOpen_ball isBounded_ball hprop zero_le_one (by norm_num)
      zero_le_one (by norm_num) (F₀ := fun _ r ↦ r) continuous_snd.continuousOn
      (fun _ _ ↦ strictMonoOn_id) (h₁ := fun _ ↦ 0) (h₂ := fun _ ↦ 0) continuousOn_const
      continuousOn_const (fun _ _ ↦ le_rfl) hu_cd.continuous.continuousOn.upperSemicontinuousOn
      hv_cd.continuous.continuousOn.lowerSemicontinuousOn hu_sub_lin
      (isFracInftySupersolOn_of_contDiffOn isOpen_ball (hv_cd.contDiffOn.of_le (by simp))
        fun x hx ↦ (hv_jet x).trans <| by
          have hmod := nonneg_mul_modelHamiltonian hprop (fun h ↦ by cases h) 1 (v x) (∇ v x)
          linarith [hv_ge x hx])
      (fun x hx ↦ by linarith [hv_ge x hx]) hbdry
  exact ⟨hu_sub, hv_sup, hu_sub_lin, hcomp_mono⟩

end Witnesses

end Papers.arxiv_2511_16116
